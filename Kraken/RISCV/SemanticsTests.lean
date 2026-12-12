module

import Kraken.RISCV.Semantics
meta import Kraken.RISCV.Semantics

namespace Kraken.RISCV.SemanticsTests

open Kraken (Labels)

@[instance_reducible] private def emptyLabels : Labels := ⟨fun _ => none⟩

@[instance_reducible] private def knownLabels : Labels :=
  ⟨fun l =>
    if l == "known" then some 0x20000
    else if l == "sym" then some 0x60001234
    else none⟩

private def evalOp (cfg : Config) (op : Operation) (s : MachineData cfg.bits)
    (p : Std.Rco Int64 := ⟨0x10000, 0x10004⟩) (L : Labels := emptyLabels) :
    Effects cfg.bits :=
  letI := L
  Operation.interp cfg op p s
    (fun st => .done ⟨st, p.upper⟩)
    (fun a st => .done ⟨st, a⟩)

private def runOp (cfg : Config) (op : Operation) (s : MachineData cfg.bits)
    (p : Std.Rco Int64 := ⟨0x10000, 0x10004⟩) (L : Labels := emptyLabels) :
    Option (MachineState cfg.bits) :=
  ((evalOp cfg op s p L).run 0).toOption

private def runProg (cfg : Config) (ops : List Operation) (data : MachineData cfg.bits)
    (start : Int64 := 0x10000) : Option (MachineData cfg.bits) :=
  let prog : Program := .label "main" :: ops.map (fun op => .instr ⟨op⟩)
  let exe := Program.fakeLayout prog start
  letI := exe.labels
  let pc := Kraken.label! "main"
  let done (st : MachineState cfg.bits) := st.pc == exe.addrOf prog.length
  ((Executable.eval cfg exe { data, pc } done).map (·.data)).toOption

private def isUnimpl {w : Nat} : Effects w → Bool
  | .unimplemented _ => true
  | _ => false

private def isUnaligned {w : Nat} (expectedAddr : BitVec w) (expectedBytes : Nat) :
    Effects w → Bool
  | .gp_unaligned a b => a == expectedAddr && b == expectedBytes
  | _ => false

private partial def accessChecks {w : Nat} :
    Effects w → Option (List (Nat × Nat) × List (Nat × Nat))
  | .done _ => some ([], [])
  | .require_read_access p ok =>
    (accessChecks (ok ())).map fun (rs, ws) => ((p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok =>
    (accessChecks (ok ())).map fun (rs, ws) => (rs, (p.lower.val, p.upper.val) :: ws)
  | _ => none

/-! ## 1. Hardwired-zero `x0`: read as 0, writes silently dropped (RV32 & RV64) -/

private def initX0_32 : MachineData 32 := {
  regs := { X1 := 0x1235#32, X2 := 0x1000#32, X3 := 0x7#32 },
  dmem := Mem.storeInt {} 0x1000#32 4 0xdeadbeef
}

private def initX0_64 : MachineData 64 := {
  regs := { X1 := 0x1235#64, X2 := 0x1000#64, X3 := 0x7#64 },
  dmem := Mem.storeInt {} 0x1000#64 8 0x0123456789abcdef
}

#guard initX0_32.regs.get .x0 == 0#32
#guard initX0_64.regs.get .x0 == 0#64

-- ADDI x0, MUL x0, LW x0, JAL x0, JALR x0 on RV32
#guard match runOp .rv32im (.ADDI .x0 .x1 42) initX0_32 with
  | some st => st.data.regs == initX0_32.regs && st.data.regs.get .x0 == 0#32 && st.pc == 0x10004
  | none => false

#guard match runOp .rv32im (.MUL .x0 .x1 .x3) initX0_32 with
  | some st => st.data.regs == initX0_32.regs && st.pc == 0x10004
  | none => false

#guard match runOp .rv32im (.LW .x0 { base := .x2, offset := 0 }) initX0_32 with
  | some st => st.data.regs == initX0_32.regs && st.pc == 0x10004
  | none => false

#guard match runOp .rv32im (.JAL .x0 (.int64 16)) initX0_32 with
  | some st => st.data.regs == initX0_32.regs && st.pc == 0x10010
  | none => false

#guard match runOp .rv32im (.JALR .x0 .x1 0) initX0_32 with
  | some st => st.data.regs == initX0_32.regs && st.pc == 0x1234
  | none => false

-- Misaligned load to x0 still raises gp_unaligned
#guard isUnaligned 0x1001#32 4 (evalOp .rv32im (.LW .x0 { base := .x2, offset := 1 }) initX0_32)

-- ADDI x0, MUL x0, LW x0, LD x0, JAL x0, JALR x0 on RV64
#guard match runOp .rv64im (.ADDI .x0 .x1 42) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.data.regs.get .x0 == 0#64 && st.pc == 0x10004
  | none => false

#guard match runOp .rv64im (.MUL .x0 .x1 .x3) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.pc == 0x10004
  | none => false

#guard match runOp .rv64im (.LW .x0 { base := .x2, offset := 0 }) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.pc == 0x10004
  | none => false

#guard match runOp .rv64im (.LD .x0 { base := .x2, offset := 0 }) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.pc == 0x10004
  | none => false

#guard match runOp .rv64im (.JAL .x0 (.int64 16)) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.pc == 0x10010
  | none => false

#guard match runOp .rv64im (.JALR .x0 .x1 0) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.pc == 0x1234
  | none => false

/-! ## 2. `LUI` and `AUIPC` bit-31 sign-extension (RV64 & RV32) -/

-- RV64 sign-extension from bit 31
#guard match runOp .rv64im (.LUI .x1 0x80000) {} with
  | some st => st.data.regs.X1 == 0xffff_ffff_8000_0000#64
  | none => false

#guard match runOp .rv64im (.LUI .x1 0x7ffff) {} with
  | some st => st.data.regs.X1 == 0x0000_0000_7fff_f000#64
  | none => false

#guard match runOp .rv64im (.LUI .x1 0xfffff) {} with
  | some st => st.data.regs.X1 == 0xffff_ffff_ffff_f000#64
  | none => false

#guard match runOp .rv64im (.AUIPC .x1 0x80000) {} ⟨0x10000, 0x10004⟩ with
  | some st => st.data.regs.X1 == 0xffff_ffff_8001_0000#64
  | none => false

#guard match runOp .rv64im (.AUIPC .x1 0x7ffff) {} ⟨0x10000, 0x10004⟩ with
  | some st => st.data.regs.X1 == 0x0000_0000_8000_f000#64
  | none => false

#guard match runOp .rv64im (.AUIPC .x1 0xfffff) {} ⟨0x10000, 0x10004⟩ with
  | some st => st.data.regs.X1 == 0x0000_0000_0000_f000#64
  | none => false

-- RV32
#guard match runOp .rv32im (.LUI .x1 0x80000) {} with
  | some st => st.data.regs.X1 == 0x8000_0000#32
  | none => false

#guard match runOp .rv32im (.LUI .x1 0x12345) {} with
  | some st => st.data.regs.X1 == 0x1234_5000#32
  | none => false

#guard match runOp .rv32im (.AUIPC .x1 0x80000) {} ⟨0x10000, 0x10004⟩ with
  | some st => st.data.regs.X1 == 0x8001_0000#32
  | none => false

#guard match runOp .rv32im (.AUIPC .x1 0xfffff) {} ⟨0x10000, 0x10004⟩ with
  | some st => st.data.regs.X1 == 0x0000_f000#32
  | none => false

/-! ## 3. `%hi`/`%lo` reconstruction at boundary values (RV32 & RV64) -/

private def hiLoMat32 (v : Int64) : Option (BitVec 32) :=
  (runProg .rv32im [.LUI .a0 (.hi20 (.int64 v)), .ADDI .a0 .a0 (.lo12 (.int64 v))] {}).map
    (·.regs.X10)

private def hiLoMat64 (v : Int64) : Option (BitVec 64) :=
  (runProg .rv64im [.LUI .a0 (.hi20 (.int64 v)), .ADDI .a0 .a0 (.lo12 (.int64 v))] {}).map
    (·.regs.X10)

-- RV32: exact modulo 2^32 at all boundary points
#guard hiLoMat32 0x7ffff7ff == some 0x7fff_f7ff#32
#guard hiLoMat32 0x7ffff800 == some 0x7fff_f800#32
#guard hiLoMat32 0x80000000 == some 0x8000_0000#32
#guard hiLoMat32 (-1)       == some 0xffff_ffff#32
#guard hiLoMat32 0          == some 0x0000_0000#32
#guard hiLoMat32 0x60001234 == some 0x6000_1234#32
#guard hiLoMat32 0x60001800 == some 0x6000_1800#32

-- RV64: exact in signed-32 range [-2^31, 2^31 - 2^11)
#guard hiLoMat64 0x7ffff7ff    == some 0x0000_0000_7fff_f7ff#64
#guard hiLoMat64 (-0x80000000) == some 0xffff_ffff_8000_0000#64
#guard hiLoMat64 0x80000000    == some 0xffff_ffff_8000_0000#64
#guard hiLoMat64 (-1)          == some 0xffff_ffff_ffff_ffff#64
#guard hiLoMat64 0             == some 0x0000_0000_0000_0000#64
#guard hiLoMat64 0x60001234    == some 0x0000_0000_6000_1234#64
#guard hiLoMat64 0x60001800    == some 0x0000_0000_6000_1800#64

-- RV64 boundary at 0x7ffff800: LUI sign-extends 0x80000 << 12 to -2^31, ADDI adds -0x800;
-- ADDIW truncates back to positive 32-bit sign-extended 0x7ffff800.
#guard hiLoMat64 0x7ffff800 == some 0xffff_ffff_7fff_f800#64
#guard (runProg .rv64im
  [.LUI .a0 (.hi20 (.int64 0x7ffff800)), .ADDIW .a0 .a0 (.lo12 (.int64 0x7ffff800))] {}).map
    (·.regs.X10) == some 0x0000_0000_7fff_f800#64

-- Label resolution in ConstExpr.interp! (including %hi/%lo)
#guard (letI := knownLabels; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 4⟩) == 0x20004
#guard (letI := knownLabels; ConstExpr.interp! (.hi20 (.label "sym")) ⟨0, 4⟩) == 0x60001
#guard (letI := knownLabels; ConstExpr.interp! (.lo12 (.label "sym")) ⟨0, 4⟩) == 0x234

/-! ## 4. `JAL` and `JALR`: clearing bit 0 and `rd == rs1` ordering (RV32 & RV64) -/

-- JAL with label and PC-relative offset
#guard match runOp .rv32im (.JAL .x1 (.label "known")) {} ⟨0x10000, 0x10004⟩ knownLabels with
  | some st => st.pc == 0x20000 && st.data.regs.X1 == 0x10004#32
  | none => false

#guard match runOp .rv64im (.JAL .x1 (.int64 (-8))) {} ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0xfff8 && st.data.regs.X1 == 0x10004#64
  | none => false

-- JALR clears bit 0 (distinct rd, rs1)
#guard match runOp .rv32im (.JALR .x1 .x2 0) { regs := { X2 := 0x20005#32 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20004 && st.data.regs.X1 == 0x10004#32
  | none => false

#guard match runOp .rv32im (.JALR .x1 .x2 3) { regs := { X2 := 0x20002#32 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20004 && st.data.regs.X1 == 0x10004#32
  | none => false

#guard match runOp .rv64im (.JALR .x1 .x2 0) { regs := { X2 := 0x20005#64 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20004 && st.data.regs.X1 == 0x10004#64
  | none => false

-- JALR with rd == rs1: MUST read OLD x1 before writing return address into x1!
#guard match runOp .rv32im (.JALR .x1 .x1 0) { regs := { X1 := 0x20005#32 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20004 && st.data.regs.X1 == 0x10004#32
  | none => false

#guard match runOp .rv32im (.JALR .x1 .x1 (.int64 (-4))) { regs := { X1 := 0x20004#32 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20000 && st.data.regs.X1 == 0x10004#32
  | none => false

-- JALR to 2-byte-aligned (not 4-byte-aligned) target faults when `hasC = false` (`IALIGN = 4`),
-- and succeeds when `hasC = true` (`IALIGN = 2`).
#guard isUnaligned 0x20002#32 4 (evalOp .rv32im (.JALR .x1 .x1 (.int64 (-1))) { regs := { X1 := 0x20004#32 } } ⟨0x10000, 0x10004⟩)
#guard match runOp .rv32imc (.JALR .x1 .x1 (.int64 (-1))) { regs := { X1 := 0x20004#32 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20002 && st.data.regs.X1 == 0x10004#32
  | none => false

#guard isUnaligned 0x20002#64 4 (evalOp .rv64im (.JALR .x1 .x1 (.int64 (-1))) { regs := { X1 := 0x20004#64 } } ⟨0x10000, 0x10004⟩)

#guard match runOp .rv64im (.JALR .x1 .x1 0) { regs := { X1 := 0x20005#64 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20004 && st.data.regs.X1 == 0x10004#64
  | none => false

#guard match runOp .rv64im (.JALR .x1 .x1 5) { regs := { X1 := 0x20000#64 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0x20004 && st.data.regs.X1 == 0x10004#64
  | none => false

/-! ## 5. All 6 conditional branches: signed vs unsigned (RV32 & RV64) -/

private def branchTaken (cfg : Config) (op : Operation) (a b : BitVec cfg.bits)
    (L : Labels := knownLabels) : Option Bool :=
  (runOp cfg op { regs := { X1 := a, X2 := b } } ⟨0x10000, 0x10004⟩ L).map (·.pc == 0x20000)

-- RV32: equal, unequal, signed (-1 < 1), unsigned (-1 > 1)
#guard branchTaken .rv32im (.BEQ  .x1 .x2 (.label "known")) 5#32    5#32   == some true
#guard branchTaken .rv32im (.BEQ  .x1 .x2 (.label "known")) 5#32    6#32   == some false
#guard branchTaken .rv32im (.BNE  .x1 .x2 (.label "known")) 5#32    6#32   == some true
#guard branchTaken .rv32im (.BNE  .x1 .x2 (.label "known")) 5#32    5#32   == some false
#guard branchTaken .rv32im (.BLT  .x1 .x2 (.label "known")) (-1#32) 1#32   == some true
#guard branchTaken .rv32im (.BLT  .x1 .x2 (.label "known")) 1#32    (-1#32) == some false
#guard branchTaken .rv32im (.BLT  .x1 .x2 (.label "known")) (-1#32) (-1#32) == some false
#guard branchTaken .rv32im (.BGE  .x1 .x2 (.label "known")) (-1#32) 1#32   == some false
#guard branchTaken .rv32im (.BGE  .x1 .x2 (.label "known")) 1#32    (-1#32) == some true
#guard branchTaken .rv32im (.BGE  .x1 .x2 (.label "known")) (-1#32) (-1#32) == some true
#guard branchTaken .rv32im (.BLTU .x1 .x2 (.label "known")) (-1#32) 1#32   == some false
#guard branchTaken .rv32im (.BLTU .x1 .x2 (.label "known")) 1#32    (-1#32) == some true
#guard branchTaken .rv32im (.BLTU .x1 .x2 (.label "known")) 5#32    5#32   == some false
#guard branchTaken .rv32im (.BGEU .x1 .x2 (.label "known")) (-1#32) 1#32   == some true
#guard branchTaken .rv32im (.BGEU .x1 .x2 (.label "known")) 1#32    (-1#32) == some false
#guard branchTaken .rv32im (.BGEU .x1 .x2 (.label "known")) (-1#32) (-1#32) == some true

-- RV64: equal, unequal, signed (-1 < 1), unsigned (-1 > 1)
#guard branchTaken .rv64im (.BEQ  .x1 .x2 (.label "known")) 5#64    5#64   == some true
#guard branchTaken .rv64im (.BEQ  .x1 .x2 (.label "known")) 5#64    6#64   == some false
#guard branchTaken .rv64im (.BNE  .x1 .x2 (.label "known")) 5#64    6#64   == some true
#guard branchTaken .rv64im (.BNE  .x1 .x2 (.label "known")) 5#64    5#64   == some false
#guard branchTaken .rv64im (.BLT  .x1 .x2 (.label "known")) (-1#64) 1#64   == some true
#guard branchTaken .rv64im (.BLT  .x1 .x2 (.label "known")) 1#64    (-1#64) == some false
#guard branchTaken .rv64im (.BLT  .x1 .x2 (.label "known")) (-1#64) (-1#64) == some false
#guard branchTaken .rv64im (.BGE  .x1 .x2 (.label "known")) (-1#64) 1#64   == some false
#guard branchTaken .rv64im (.BGE  .x1 .x2 (.label "known")) 1#64    (-1#64) == some true
#guard branchTaken .rv64im (.BGE  .x1 .x2 (.label "known")) (-1#64) (-1#64) == some true
#guard branchTaken .rv64im (.BLTU .x1 .x2 (.label "known")) (-1#64) 1#64   == some false
#guard branchTaken .rv64im (.BLTU .x1 .x2 (.label "known")) 1#64    (-1#64) == some true
#guard branchTaken .rv64im (.BLTU .x1 .x2 (.label "known")) 5#64    5#64   == some false
#guard branchTaken .rv64im (.BGEU .x1 .x2 (.label "known")) (-1#64) 1#64   == some true
#guard branchTaken .rv64im (.BGEU .x1 .x2 (.label "known")) 1#64    (-1#64) == some false
#guard branchTaken .rv64im (.BGEU .x1 .x2 (.label "known")) (-1#64) (-1#64) == some true

-- Numeric PC-relative branch offset
#guard match runOp .rv32im (.BEQ .x1 .x2 (.int64 (-8))) { regs := { X1 := 1#32, X2 := 1#32 } } ⟨0x10000, 0x10004⟩ with
  | some st => st.pc == 0xfff8
  | none => false

/-! ## 6. All 8 M-extension operations (RV32 & RV64) and `.rv32i` rejection -/

private def runBin (cfg : Config) (mkOp : Reg → Reg → Reg → Operation)
    (a b : BitVec cfg.bits) : Option (BitVec cfg.bits) :=
  (runOp cfg (mkOp .x3 .x1 .x2) { regs := { X1 := a, X2 := b } }).map (·.data.regs.X3)

-- RV32 MUL / MULH / MULHSU / MULHU
#guard runBin .rv32im .MUL    7#32           3#32           == some 21#32
#guard runBin .rv32im .MUL    (-7#32)        2#32           == some (-14#32)
#guard runBin .rv32im .MUL    0x10000#32     0x10000#32     == some 0#32
#guard runBin .rv32im .MULH   0x8000_0000#32 0x8000_0000#32 == some 0x4000_0000#32
#guard runBin .rv32im .MULH   (-1#32)        (-1#32)        == some 0#32
#guard runBin .rv32im .MULH   (-1#32)        1#32           == some (-1#32)
#guard runBin .rv32im .MULH   (-1#32)        0x8000_0000#32 == some 0#32
#guard runBin .rv32im .MULHSU (-1#32)        0x8000_0000#32 == some (-1#32)
#guard runBin .rv32im .MULHSU (-2#32)        0xffff_ffff#32 == some (-2#32)
#guard runBin .rv32im .MULHSU 2#32           0x8000_0000#32 == some 1#32
#guard runBin .rv32im .MULHSU 0x8000_0000#32 0x8000_0000#32 == some 0xc000_0000#32
#guard runBin .rv32im .MULHU  0xffff_ffff#32 0xffff_ffff#32 == some 0xffff_fffe#32
#guard runBin .rv32im .MULHU  0xffff_ffff#32 0x8000_0000#32 == some 0x7fff_ffff#32
#guard runBin .rv32im .MULHU  0x8000_0000#32 0x8000_0000#32 == some 0x4000_0000#32

-- RV64 MUL / MULH / MULHSU / MULHU
#guard runBin .rv64im .MUL    7#64                     3#64                     == some 21#64
#guard runBin .rv64im .MUL    (-7#64)                  2#64                     == some (-14#64)
#guard runBin .rv64im .MUL    0x1_0000_0000#64         0x1_0000_0000#64         == some 0#64
#guard runBin .rv64im .MULH   0x8000_0000_0000_0000#64 0x8000_0000_0000_0000#64 == some 0x4000_0000_0000_0000#64
#guard runBin .rv64im .MULH   (-1#64)                  0x8000_0000_0000_0000#64 == some 0#64
#guard runBin .rv64im .MULHSU (-1#64)                  0x8000_0000_0000_0000#64 == some (-1#64)
#guard runBin .rv64im .MULHSU (-2#64)                  0xffff_ffff_ffff_ffff#64 == some (-2#64)
#guard runBin .rv64im .MULHSU 0x8000_0000_0000_0000#64 0x8000_0000_0000_0000#64 == some 0xc000_0000_0000_0000#64
#guard runBin .rv64im .MULHU  0xffff_ffff_ffff_ffff#64 0xffff_ffff_ffff_ffff#64 == some 0xffff_ffff_ffff_fffe#64
#guard runBin .rv64im .MULHU  0xffff_ffff_ffff_ffff#64 0x8000_0000_0000_0000#64 == some 0x7fff_ffff_ffff_ffff#64

-- RV32 DIV / REM across all 4 sign quadrants + div-by-0 + INT_MIN / -1
#guard runBin .rv32im .DIV  7#32    2#32    == some 3#32
#guard runBin .rv32im .DIV  (-7#32) 2#32    == some (-3#32)
#guard runBin .rv32im .DIV  7#32    (-2#32) == some (-3#32)
#guard runBin .rv32im .DIV  (-7#32) (-2#32) == some 3#32
#guard runBin .rv32im .REM  7#32    2#32    == some 1#32
#guard runBin .rv32im .REM  (-7#32) 2#32    == some (-1#32)
#guard runBin .rv32im .REM  7#32    (-2#32) == some 1#32
#guard runBin .rv32im .REM  (-7#32) (-2#32) == some (-1#32)

#guard runBin .rv32im .DIV  42#32          0#32    == some (-1#32)
#guard runBin .rv32im .DIV  (-42#32)       0#32    == some (-1#32)
#guard runBin .rv32im .REM  42#32          0#32    == some 42#32
#guard runBin .rv32im .REM  (-42#32)       0#32    == some (-42#32)
#guard runBin .rv32im .DIV  0x8000_0000#32 (-1#32) == some 0x8000_0000#32
#guard runBin .rv32im .REM  0x8000_0000#32 (-1#32) == some 0#32

-- RV32 DIVU / REMU
#guard runBin .rv32im .DIVU 7#32           2#32    == some 3#32
#guard runBin .rv32im .REMU 7#32           2#32    == some 1#32
#guard runBin .rv32im .DIVU (-7#32)        2#32    == some 0x7fff_fffc#32
#guard runBin .rv32im .REMU (-7#32)        2#32    == some 1#32
#guard runBin .rv32im .DIVU 7#32           (-2#32) == some 0#32
#guard runBin .rv32im .REMU 7#32           (-2#32) == some 7#32
#guard runBin .rv32im .DIVU 42#32          0#32    == some (-1#32)
#guard runBin .rv32im .REMU 42#32          0#32    == some 42#32
#guard runBin .rv32im .DIVU 0x8000_0000#32 (-1#32) == some 0#32
#guard runBin .rv32im .REMU 0x8000_0000#32 (-1#32) == some 0x8000_0000#32

-- RV64 DIV / REM across all 4 sign quadrants + div-by-0 + INT_MIN / -1
#guard runBin .rv64im .DIV  7#64    2#64    == some 3#64
#guard runBin .rv64im .DIV  (-7#64) 2#64    == some (-3#64)
#guard runBin .rv64im .DIV  7#64    (-2#64) == some (-3#64)
#guard runBin .rv64im .DIV  (-7#64) (-2#64) == some 3#64
#guard runBin .rv64im .REM  7#64    2#64    == some 1#64
#guard runBin .rv64im .REM  (-7#64) 2#64    == some (-1#64)
#guard runBin .rv64im .REM  7#64    (-2#64) == some 1#64
#guard runBin .rv64im .REM  (-7#64) (-2#64) == some (-1#64)

#guard runBin .rv64im .DIV  42#64                    0#64    == some (-1#64)
#guard runBin .rv64im .DIV  (-42#64)                 0#64    == some (-1#64)
#guard runBin .rv64im .REM  42#64                    0#64    == some 42#64
#guard runBin .rv64im .REM  (-42#64)                 0#64    == some (-42#64)
#guard runBin .rv64im .DIV  0x8000_0000_0000_0000#64 (-1#64) == some 0x8000_0000_0000_0000#64
#guard runBin .rv64im .REM  0x8000_0000_0000_0000#64 (-1#64) == some 0#64

-- RV64 DIVU / REMU
#guard runBin .rv64im .DIVU 7#64                     2#64    == some 3#64
#guard runBin .rv64im .REMU 7#64                     2#64    == some 1#64
#guard runBin .rv64im .DIVU (-7#64)                  2#64    == some 0x7fff_ffff_ffff_fffc#64
#guard runBin .rv64im .REMU (-7#64)                  2#64    == some 1#64
#guard runBin .rv64im .DIVU 7#64                     (-2#64) == some 0#64
#guard runBin .rv64im .REMU 7#64                     (-2#64) == some 7#64
#guard runBin .rv64im .DIVU 42#64                    0#64    == some (-1#64)
#guard runBin .rv64im .REMU 42#64                    0#64    == some 42#64
#guard runBin .rv64im .DIVU 0x8000_0000_0000_0000#64 (-1#64) == some 0#64
#guard runBin .rv64im .REMU 0x8000_0000_0000_0000#64 (-1#64) == some 0x8000_0000_0000_0000#64

-- `.rv32i` rejects all M-extension ops as `.unimplemented`
#guard ([Operation.MUL .x3 .x1 .x2, .MULH .x3 .x1 .x2, .MULHSU .x3 .x1 .x2, .MULHU .x3 .x1 .x2,
         .DIV .x3 .x1 .x2, .DIVU .x3 .x1 .x2, .REM .x3 .x1 .x2, .REMU .x3 .x1 .x2].all fun op =>
  isUnimpl (evalOp .rv32i op {}))

-- RV64I without M also rejects M and *W M ops
#guard ([Operation.MUL .x3 .x1 .x2, .DIV .x3 .x1 .x2, .MULW .x3 .x1 .x2, .DIVW .x3 .x1 .x2,
         .DIVUW .x3 .x1 .x2, .REMW .x3 .x1 .x2, .REMUW .x3 .x1 .x2].all fun op =>
  isUnimpl (evalOp { xlen := .RV64, hasM := false } op {}))

/-! ## 7. RV64 `*W` instructions, shift-amount bounds, and RV32 rejection of RV64-only ops -/

-- All 14 RV64 `*W` instructions sign-extending bit 31 to 64 bits (and ignoring upper 32 input bits)
#guard (runOp .rv64im (.ADDIW .x3 .x1 1)
  { regs := { X1 := 0x1234_0000_7fff_ffff#64 } }).map (·.data.regs.X3) ==
  some 0xffff_ffff_8000_0000#64

#guard (runOp .rv64im (.SLLIW .x3 .x1 31)
  { regs := { X1 := 0xdead_beef_0000_0001#64 } }).map (·.data.regs.X3) ==
  some 0xffff_ffff_8000_0000#64

#guard (runOp .rv64im (.SRLIW .x3 .x1 1)
  { regs := { X1 := 0xdead_beef_8000_0000#64 } }).map (·.data.regs.X3) ==
  some 0x0000_0000_4000_0000#64

#guard (runOp .rv64im (.SRLIW .x3 .x1 0)
  { regs := { X1 := 0x0000_0000_8000_0000#64 } }).map (·.data.regs.X3) ==
  some 0xffff_ffff_8000_0000#64

#guard (runOp .rv64im (.SRAIW .x3 .x1 1)
  { regs := { X1 := 0x0000_0000_8000_0000#64 } }).map (·.data.regs.X3) ==
  some 0xffff_ffff_c000_0000#64

#guard runBin .rv64im .ADDW 0x0000_0001_7fff_ffff#64 0x0000_0002_0000_0001#64 ==
  some 0xffff_ffff_8000_0000#64

#guard runBin .rv64im .SUBW 0x0000_0005_0000_0000#64 0x0000_0009_0000_0001#64 ==
  some 0xffff_ffff_ffff_ffff#64

#guard runBin .rv64im .SUBW 0x0000_0000_8000_0000#64 1#64 ==
  some 0x0000_0000_7fff_ffff#64

-- Shift amount uses low 5 bits (`% 32`)
#guard runBin .rv64im .SLLW 0x0000_0000_4000_0000#64 33#64 == some 0xffff_ffff_8000_0000#64
#guard runBin .rv64im .SRLW 0xdead_beef_8000_0000#64 33#64 == some 0x0000_0000_4000_0000#64
#guard runBin .rv64im .SRLW 0x0000_0000_8000_0000#64 32#64 == some 0xffff_ffff_8000_0000#64
#guard runBin .rv64im .SRAW 0x0000_0000_8000_0000#64 33#64 == some 0xffff_ffff_c000_0000#64

#guard runBin .rv64im .MULW  0x1234_0000_0001_0000#64 0x5678_0000_0000_8000#64 ==
  some 0xffff_ffff_8000_0000#64

#guard runBin .rv64im .DIVW  0x0000_0000_ffff_fff9#64 2#64 == some (-3#64)
#guard runBin .rv64im .DIVW  0x0000_0000_8000_0000#64 (-1#64) == some 0xffff_ffff_8000_0000#64
#guard runBin .rv64im .DIVW  7#64 0#64 == some (-1#64)

#guard runBin .rv64im .DIVUW 0x0000_0000_8000_0000#64 1#64 == some 0xffff_ffff_8000_0000#64
#guard runBin .rv64im .DIVUW 7#64 0#64 == some (-1#64)

#guard runBin .rv64im .REMW  0x0000_0000_ffff_fff9#64 2#64 == some (-1#64)
#guard runBin .rv64im .REMW  0x0000_0000_8000_0000#64 (-1#64) == some 0#64
#guard runBin .rv64im .REMW  0x0000_0000_8000_0000#64 0#64 == some 0xffff_ffff_8000_0000#64

#guard runBin .rv64im .REMUW 0x0000_0000_8000_0000#64 0xffff_ffff#64 == some 0xffff_ffff_8000_0000#64
#guard runBin .rv64im .REMUW 0x0000_0000_8000_0000#64 0#64 == some 0xffff_ffff_8000_0000#64

-- Shift-amount >= 32 rejected on RV32 SLLI/SRLI/SRAI and RV64 SLLIW/SRLIW/SRAIW
#guard isUnimpl (evalOp .rv32im (.SLLI .x1 .x2 32) {})
#guard isUnimpl (evalOp .rv32im (.SRLI .x1 .x2 32) {})
#guard isUnimpl (evalOp .rv32im (.SRAI .x1 .x2 32) {})
#guard isUnimpl (evalOp .rv64im (.SLLIW .x1 .x2 32) {})
#guard isUnimpl (evalOp .rv64im (.SRLIW .x1 .x2 32) {})
#guard isUnimpl (evalOp .rv64im (.SRAIW .x1 .x2 32) {})

-- RV64 SLLI accepts 32..63, rejects >= 64
#guard (runOp .rv64im (.SLLI .x1 .x2 32) { regs := { X2 := 1#64 } }).map (·.data.regs.X1) ==
  some 0x0000_0001_0000_0000#64
#guard isUnimpl (evalOp .rv64im (.SLLI .x1 .x2 64) {})
#guard isUnimpl (evalOp .rv64im (.SRLI .x1 .x2 64) {})
#guard isUnimpl (evalOp .rv64im (.SRAI .x1 .x2 64) {})

-- RV64-only ops rejected as `.unimplemented` on `.rv32im`
#guard ([
    Operation.LD .x1 { base := .x2, offset := 0 },
    .LWU .x1 { base := .x2, offset := 0 },
    .SD .x1 { base := .x2, offset := 0 },
    .ADDIW .x1 .x2 1,
    .SLLIW .x1 .x2 1,
    .SRLIW .x1 .x2 1,
    .SRAIW .x1 .x2 1,
    .ADDW .x1 .x2 .x3,
    .SUBW .x1 .x2 .x3,
    .SLLW .x1 .x2 .x3,
    .SRLW .x1 .x2 .x3,
    .SRAW .x1 .x2 .x3,
    .MULW .x1 .x2 .x3,
    .DIVW .x1 .x2 .x3,
    .DIVUW .x1 .x2 .x3,
    .REMW .x1 .x2 .x3,
    .REMUW .x1 .x2 .x3
  ].all fun op => isUnimpl (evalOp .rv32im op {}))

/-! ## 8. Loads, stores, little-endian order, sign/zero extension, alignment, access spans -/

private def mem32 : MachineData 32 := {
  regs := { X2 := 0x1000#32, X5 := 0x8090_a0b0#32 },
  dmem := (List.replicate 64 0).At 0x1000#32
}

private def mem64 : MachineData 64 := {
  regs := { X2 := 0x1000#64, X5 := 0x8182_8384_8586_8788#64 },
  dmem := (List.replicate 64 0).At 0x1000#64
}

-- Little-endian SW -> LBU/LB/LHU/LH/LW on RV32
#guard match runProg .rv32im [
    .SW  .x5 { base := .x2, offset := 0 },
    .LBU .x10 { base := .x2, offset := 0 },
    .LBU .x11 { base := .x2, offset := 1 },
    .LBU .x12 { base := .x2, offset := 2 },
    .LBU .x13 { base := .x2, offset := 3 },
    .LB  .x14 { base := .x2, offset := 0 },
    .LHU .x15 { base := .x2, offset := 0 },
    .LH  .x16 { base := .x2, offset := 0 },
    .LW  .x17 { base := .x2, offset := 0 }
  ] mem32 with
  | some d =>
    d.regs.X10 == 0x0000_00b0#32 &&
    d.regs.X11 == 0x0000_00a0#32 &&
    d.regs.X12 == 0x0000_0090#32 &&
    d.regs.X13 == 0x0000_0080#32 &&
    d.regs.X14 == 0xffff_ffb0#32 &&
    d.regs.X15 == 0x0000_a0b0#32 &&
    d.regs.X16 == 0xffff_a0b0#32 &&
    d.regs.X17 == 0x8090_a0b0#32
  | none => false

-- SB and SH preserve neighboring bytes on RV32
#guard match runProg .rv32im [
    .SW .x5 { base := .x2, offset := 0 },
    .ADDI .x6 .x0 0x12,
    .SB .x6 { base := .x2, offset := 1 },
    .LW .x10 { base := .x2, offset := 0 },
    .ADDI .x7 .x0 0x345,
    .SH .x7 { base := .x2, offset := 2 },
    .LW .x11 { base := .x2, offset := 0 }
  ] mem32 with
  | some d =>
    d.regs.X10 == 0x8090_12b0#32 &&
    d.regs.X11 == 0x0345_12b0#32
  | none => false

-- Little-endian SD -> LB/LBU/LH/LHU/LW/LWU/LD on RV64 (sign vs zero extension!)
#guard match runProg .rv64im [
    .SD  .x5  { base := .x2, offset := 0 },
    .LBU .x10 { base := .x2, offset := 0 },
    .LB  .x11 { base := .x2, offset := 0 },
    .LHU .x12 { base := .x2, offset := 0 },
    .LH  .x13 { base := .x2, offset := 0 },
    .LWU .x14 { base := .x2, offset := 0 },
    .LW  .x15 { base := .x2, offset := 0 },
    .LD  .x16 { base := .x2, offset := 0 },
    .LWU .x17 { base := .x2, offset := 4 }
  ] mem64 with
  | some d =>
    d.regs.X10 == 0x0000_0000_0000_0088#64 &&
    d.regs.X11 == 0xffff_ffff_ffff_ff88#64 &&
    d.regs.X12 == 0x0000_0000_0000_8788#64 &&
    d.regs.X13 == 0xffff_ffff_ffff_8788#64 &&
    d.regs.X14 == 0x0000_0000_8586_8788#64 &&
    d.regs.X15 == 0xffff_ffff_8586_8788#64 &&
    d.regs.X16 == 0x8182_8384_8586_8788#64 &&
    d.regs.X17 == 0x0000_0000_8182_8384#64
  | none => false

-- Natural alignment faults (`.gp_unaligned`) on misaligned LH/LW/LD/SH/SW/SD (RV32 & RV64)
#guard isUnaligned 0x1001#32 2 (evalOp .rv32im (.LH .x1 { base := .x2, offset := 1 }) mem32)
#guard isUnaligned 0x1001#32 2 (evalOp .rv32im (.LHU .x1 { base := .x2, offset := 1 }) mem32)
#guard isUnaligned 0x1001#32 2 (evalOp .rv32im (.SH .x5 { base := .x2, offset := 1 }) mem32)
#guard isUnaligned 0x1001#32 4 (evalOp .rv32im (.LW .x1 { base := .x2, offset := 1 }) mem32)
#guard isUnaligned 0x1002#32 4 (evalOp .rv32im (.LW .x1 { base := .x2, offset := 2 }) mem32)
#guard isUnaligned 0x1003#32 4 (evalOp .rv32im (.SW .x5 { base := .x2, offset := 3 }) mem32)

#guard isUnaligned 0x1001#64 2 (evalOp .rv64im (.LH .x1 { base := .x2, offset := 1 }) mem64)
#guard isUnaligned 0x1002#64 4 (evalOp .rv64im (.LW .x1 { base := .x2, offset := 2 }) mem64)
#guard isUnaligned 0x1002#64 4 (evalOp .rv64im (.LWU .x1 { base := .x2, offset := 2 }) mem64)
#guard isUnaligned 0x1002#64 4 (evalOp .rv64im (.SW .x5 { base := .x2, offset := 2 }) mem64)
#guard isUnaligned 0x1004#64 8 (evalOp .rv64im (.LD .x1 { base := .x2, offset := 4 }) mem64)
#guard isUnaligned 0x1004#64 8 (evalOp .rv64im (.SD .x5 { base := .x2, offset := 4 }) mem64)

-- Byte accesses at odd addresses succeed
#guard (runOp .rv32im (.SB .x5 { base := .x2, offset := 1 }) mem32).isSome
#guard (runOp .rv32im (.LB .x1 { base := .x2, offset := 1 }) mem32).isSome
#guard (runOp .rv64im (.SB .x5 { base := .x2, offset := 1 }) mem64).isSome
#guard (runOp .rv64im (.LBU .x1 { base := .x2, offset := 1 }) mem64).isSome

-- `require_read_access` / `require_write_access` spans (non-wrapping)
#guard ([MemWidth.W8, .W16, .W32].all fun mw =>
  accessChecks (mem32.load 0x1000#32 mw fun _ s => .done ⟨s, 0⟩) ==
    some ([(0x1000, 0x1000 + mw.bytes)], []) &&
  accessChecks (mem32.store (mw := mw) 0x1000#32 0 fun s => .done ⟨s, 0⟩) ==
    some ([], [(0x1000, 0x1000 + mw.bytes)]))

#guard ([MemWidth.W8, .W16, .W32, .W64].all fun mw =>
  accessChecks (mem64.load 0x1000#64 mw fun _ s => .done ⟨s, 0⟩) ==
    some ([(0x1000, 0x1000 + mw.bytes)], []) &&
  accessChecks (mem64.store (mw := mw) 0x1000#64 0 fun s => .done ⟨s, 0⟩) ==
    some ([], [(0x1000, 0x1000 + mw.bytes)]))

-- Top-of-address-space aligned boundary spans (RV32 at 2^32, RV64 at 2^64)
private def top32 : MachineData 32 := { dmem := (List.replicate 8 0).At 0xffff_fff8#32 }
private def top64 : MachineData 64 := { dmem := (List.replicate 16 0).At 0xffff_ffff_ffff_fff0#64 }

#guard accessChecks (top32.load 0xffff_fffc#32 .W32 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xffff_fffc, 2 ^ 32)], [])
#guard accessChecks (top32.store (mw := .W32) 0xffff_fffc#32 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0xffff_fffc, 2 ^ 32)])
#guard accessChecks (top64.load 0xffff_ffff_ffff_fff8#64 .W64 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xffff_ffff_ffff_fff8, 2 ^ 64)], [])
#guard accessChecks (top64.store (mw := .W64) 0xffff_ffff_ffff_fff8#64 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0xffff_ffff_ffff_fff8, 2 ^ 64)])

-- Wrapping spans in `require_read_access` / `require_write_access` at BOTH 2^32 (RV32) and 2^64 (RV64)
#guard accessChecks (Kraken.require_access (Data := MachineData 32) (addrW := 32)
    .require_read_access 0xffff_fffe#32 4#32 fun _ => .done ⟨{}, 0⟩) ==
  some ([(0xffff_fffe, 2 ^ 32), (0, 2)], [])
#guard accessChecks (Kraken.require_access (Data := MachineData 32) (addrW := 32)
    .require_write_access 0xffff_fffe#32 4#32 fun _ => .done ⟨{}, 0⟩) ==
  some ([], [(0xffff_fffe, 2 ^ 32), (0, 2)])

#guard accessChecks (Kraken.require_access (Data := MachineData 64) (addrW := 64)
    .require_read_access 0xffff_ffff_ffff_fffc#64 8#64 fun _ => .done ⟨{}, 0⟩) ==
  some ([(0xffff_ffff_ffff_fffc, 2 ^ 64), (0, 4)], [])
#guard accessChecks (Kraken.require_access (Data := MachineData 64) (addrW := 64)
    .require_write_access 0xffff_ffff_ffff_fffc#64 8#64 fun _ => .done ⟨{}, 0⟩) ==
  some ([], [(0xffff_ffff_ffff_fffc, 2 ^ 64), (0, 4)])

/-! ## 9. `FENCE` / `FENCE_I` no-op and `ECALL` / `EBREAK` unimplemented (RV32 & RV64) -/

#guard runProg .rv32im [.FENCE 0xF#4 0xF#4, .FENCE 0x3#4 0x3#4, .FENCE_I] initX0_32 == some initX0_32
#guard runProg .rv64im [.FENCE 0xF#4 0xF#4, .FENCE 0x3#4 0x3#4, .FENCE_I] initX0_64 == some initX0_64

#guard isUnimpl (evalOp .rv32im .ECALL  initX0_32)
#guard isUnimpl (evalOp .rv32im .EBREAK initX0_32)
#guard isUnimpl (evalOp .rv64im .ECALL  initX0_64)
#guard isUnimpl (evalOp .rv64im .EBREAK initX0_64)

/-! ## 10. Base R-type ALU, Immediate ALU, Shift Masking, Division Edge Cases, Wrap-Around, & `x0` `LUI`/`AUIPC` -/

-- All 10 base R-type ALU ops (ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND) on RV32
#guard runBin .rv32im .ADD  0x7fff_ffff#32 0x0000_0002#32 == some 0x8000_0001#32
#guard runBin .rv32im .SUB  0x0000_0003#32 0x0000_0005#32 == some 0xffff_fffe#32
#guard runBin .rv32im .SLL  0x0000_0001#32 5#32           == some 0x0000_0020#32
#guard runBin .rv32im .SLT  (-1#32)        1#32           == some 1#32
#guard runBin .rv32im .SLT  1#32           (-1#32)        == some 0#32
#guard runBin .rv32im .SLTU (-1#32)        1#32           == some 0#32
#guard runBin .rv32im .SLTU 1#32           (-1#32)        == some 1#32
#guard runBin .rv32im .XOR  0xaaaa_5555#32 0xffff_0000#32 == some 0x5555_5555#32
#guard runBin .rv32im .SRL  0x8000_0000#32 4#32           == some 0x0800_0000#32
#guard runBin .rv32im .SRA  0x8000_0000#32 4#32           == some 0xf800_0000#32
#guard runBin .rv32im .SRA  0x4000_0000#32 4#32           == some 0x0400_0000#32
#guard runBin .rv32im .OR   0x0f0f_0000#32 0x00ff_00ff#32 == some 0x0fff_00ff#32
#guard runBin .rv32im .AND  0x0f0f_00ff#32 0x00ff_0f0f#32 == some 0x000f_000f#32

-- All 10 base R-type ALU ops on RV64
#guard runBin .rv64im .ADD  0x7fff_ffff_ffff_ffff#64 2#64                     == some 0x8000_0000_0000_0001#64
#guard runBin .rv64im .SUB  3#64                     5#64                     == some 0xffff_ffff_ffff_fffe#64
#guard runBin .rv64im .SLL  1#64                     37#64                    == some 0x0000_0020_0000_0000#64
#guard runBin .rv64im .SLT  (-1#64)                  1#64                     == some 1#64
#guard runBin .rv64im .SLT  1#64                     (-1#64)                  == some 0#64
#guard runBin .rv64im .SLTU (-1#64)                  1#64                     == some 0#64
#guard runBin .rv64im .SLTU 1#64                     (-1#64)                  == some 1#64
#guard runBin .rv64im .XOR  0xaaaa_5555_aaaa_5555#64 0xffff_0000_ffff_0000#64 == some 0x5555_5555_5555_5555#64
#guard runBin .rv64im .SRL  0x8000_0000_0000_0000#64 4#64                     == some 0x0800_0000_0000_0000#64
#guard runBin .rv64im .SRA  0x8000_0000_0000_0000#64 4#64                     == some 0xf800_0000_0000_0000#64
#guard runBin .rv64im .SRA  0x4000_0000_0000_0000#64 4#64                     == some 0x0400_0000_0000_0000#64
#guard runBin .rv64im .OR   0x0f0f_0000_0000_0000#64 0x00ff_00ff_0000_00ff#64 == some 0x0fff_00ff_0000_00ff#64
#guard runBin .rv64im .AND  0x0f0f_00ff_ffff_00ff#64 0x00ff_0f0f_0f0f_0f0f#64 == some 0x000f_000f_0f0f_000f#64

-- Shift masking: RV32 uses rs2[4:0] (rs2 >= 32), RV64 uses rs2[5:0] (rs2 >= 64)
#guard runBin .rv32im .SLL 0x0000_0001#32 33#32 == some 0x0000_0002#32
#guard runBin .rv32im .SRL 0x8000_0000#32 33#32 == some 0x4000_0000#32
#guard runBin .rv32im .SRA 0x8000_0000#32 33#32 == some 0xc000_0000#32
#guard runBin .rv32im .SLL 0x0000_0007#32 32#32 == some 0x0000_0007#32

#guard runBin .rv64im .SLL 1#64                     65#64 == some 2#64
#guard runBin .rv64im .SRL 0x8000_0000_0000_0000#64 65#64 == some 0x4000_0000_0000_0000#64
#guard runBin .rv64im .SRA 0x8000_0000_0000_0000#64 65#64 == some 0xc000_0000_0000_0000#64
#guard runBin .rv64im .SLL 7#64                     64#64 == some 7#64

-- All immediate ALU ops (SLTI, SLTIU, XORI, ORI, ANDI, positive SLLI/SRLI/SRAI) on RV32 & RV64
private def runImm32 (op : Operation) (a : BitVec 32) : Option (BitVec 32) :=
  (runOp .rv32im op { regs := { X1 := a } }).map (·.data.regs.X3)

private def runImm64 (op : Operation) (a : BitVec 64) : Option (BitVec 64) :=
  (runOp .rv64im op { regs := { X1 := a } }).map (·.data.regs.X3)

#guard runImm32 (.SLTI  .x3 .x1 0)              (-1#32)          == some 1#32
#guard runImm32 (.SLTI  .x3 .x1 (.int64 (-2)))  (-1#32)          == some 0#32
#guard runImm32 (.SLTIU .x3 .x1 1)              0#32             == some 1#32
#guard runImm32 (.SLTIU .x3 .x1 (.int64 (-1)))  0xffff_fffe#32   == some 1#32
#guard runImm32 (.SLTIU .x3 .x1 (.int64 (-1)))  (-1#32)          == some 0#32
#guard runImm32 (.XORI  .x3 .x1 (.int64 (-1)))  0x1234_5678#32   == some 0xedcba987#32
#guard runImm32 (.ORI   .x3 .x1 0x0f0)          0x1234_5005#32   == some 0x1234_50f5#32
#guard runImm32 (.ANDI  .x3 .x1 0x0ff)          0x1234_5678#32   == some 0x0000_0078#32
#guard runImm32 (.SLLI  .x3 .x1 4)              0x0123_4567#32   == some 0x1234_5670#32
#guard runImm32 (.SRLI  .x3 .x1 4)              0x8000_0010#32   == some 0x0800_0001#32
#guard runImm32 (.SRAI  .x3 .x1 4)              0x8000_0010#32   == some 0xf800_0001#32
#guard runImm32 (.SRAI  .x3 .x1 4)              0x4000_0010#32   == some 0x0400_0001#32

#guard runImm64 (.SLTI  .x3 .x1 0)              (-1#64)                    == some 1#64
#guard runImm64 (.SLTI  .x3 .x1 (.int64 (-2)))  (-1#64)                    == some 0#64
#guard runImm64 (.SLTIU .x3 .x1 1)              0#64                       == some 1#64
#guard runImm64 (.SLTIU .x3 .x1 (.int64 (-1)))  0xffff_ffff_ffff_fffe#64   == some 1#64
#guard runImm64 (.SLTIU .x3 .x1 (.int64 (-1)))  (-1#64)                    == some 0#64
#guard runImm64 (.XORI  .x3 .x1 (.int64 (-1)))  0x0123_4567_89ab_cdef#64   == some 0xfedc_ba98_7654_3210#64
#guard runImm64 (.ORI   .x3 .x1 0x0f0)          0x1234_0000_0000_5005#64   == some 0x1234_0000_0000_50f5#64
#guard runImm64 (.ANDI  .x3 .x1 0x0ff)          0x1234_5678_9abc_def0#64   == some 0x0000_0000_0000_00f0#64
#guard runImm64 (.SLLI  .x3 .x1 40)             0x0000_0000_0000_00ab#64   == some 0x0000_ab00_0000_0000#64
#guard runImm64 (.SRLI  .x3 .x1 36)             0x8000_0000_0000_0000#64   == some 0x0000_0000_0800_0000#64
#guard runImm64 (.SRAI  .x3 .x1 36)             0x8000_0000_0000_0000#64   == some 0xffff_ffff_f800_0000#64
#guard runImm64 (.SRAI  .x3 .x1 36)             0x4000_0000_0000_0000#64   == some 0x0000_0000_0400_0000#64

-- Division/remainder edge cases: 0 / 0, 0 % 0, and (-1) / 2 truncation toward zero
#guard runBin .rv32im .DIV  0#32    0#32 == some (-1#32)
#guard runBin .rv32im .REM  0#32    0#32 == some 0#32
#guard runBin .rv32im .DIVU 0#32    0#32 == some (-1#32)
#guard runBin .rv32im .REMU 0#32    0#32 == some 0#32
#guard runBin .rv32im .DIV  (-1#32) 2#32 == some 0#32
#guard runBin .rv32im .REM  (-1#32) 2#32 == some (-1#32)

#guard runBin .rv64im .DIV  0#64    0#64 == some (-1#64)
#guard runBin .rv64im .REM  0#64    0#64 == some 0#64
#guard runBin .rv64im .DIVU 0#64    0#64 == some (-1#64)
#guard runBin .rv64im .REMU 0#64    0#64 == some 0#64
#guard runBin .rv64im .DIV  (-1#64) 2#64 == some 0#64
#guard runBin .rv64im .REM  (-1#64) 2#64 == some (-1#64)

-- AUIPC & MemExpr 32-bit address wrap-around on RV32
#guard (runOp .rv32im (.AUIPC .x1 1) {} ⟨0xfffff000, 0xfffff004⟩).map (·.data.regs.X1) == some 0#32
#guard (runOp .rv32im (.AUIPC .x1 2) {} ⟨0xfffff004, 0xfffff008⟩).map (·.data.regs.X1) == some 0x1004#32
#guard (letI := emptyLabels;
  MemExpr.eval (w := 32) { base := .x2, offset := 8 } { X2 := 0xffff_fffc#32 } ⟨0, 4⟩) == 4#32
#guard (letI := emptyLabels;
  MemExpr.eval (w := 32) { base := .x2, offset := .int64 (-4) } { X2 := 0#32 } ⟨0, 4⟩) == 0xffff_fffc#32

-- LUI and AUIPC with rd = x0 discard their result (RV32 & RV64)
#guard match runOp .rv32im (.LUI .x0 0x12345) initX0_32 with
  | some st => st.data.regs == initX0_32.regs && st.data.regs.get .x0 == 0#32
  | none => false
#guard match runOp .rv32im (.AUIPC .x0 0x12345) initX0_32 with
  | some st => st.data.regs == initX0_32.regs && st.data.regs.get .x0 == 0#32
  | none => false
#guard match runOp .rv64im (.LUI .x0 0x80000) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.data.regs.get .x0 == 0#64
  | none => false
#guard match runOp .rv64im (.AUIPC .x0 0x80000) initX0_64 with
  | some st => st.data.regs == initX0_64.regs && st.data.regs.get .x0 == 0#64
  | none => false

/-! ## 11. `Zbb 1.0` Bit-Manipulation Extension (RV32 & RV64) -/

private def runZbbUn32 (op : Operation) (a : BitVec 32) : Option (BitVec 32) :=
  (runOp .rv32imczbb op { regs := { X1 := a } }).map (·.data.regs.X3)

private def runZbbUn64 (op : Operation) (a : BitVec 64) : Option (BitVec 64) :=
  (runOp .rv64imzbb op { regs := { X1 := a } }).map (·.data.regs.X3)

#guard runBin .rv32imczbb .ANDN 0x0f0f_f0f0#32 0x00ff_00ff#32 == some 0x0f00_f000#32
#guard runBin .rv32imczbb .ORN  0x0f0f_0000#32 0x00ff_ff00#32 == some 0xff0f_00ff#32
#guard runBin .rv32imczbb .XNOR 0xaaaa_5555#32 0xffff_0000#32 == some 0xaaaa_aaaa#32
#guard runBin .rv32imczbb .MIN  (-5#32)        3#32           == some (-5#32)
#guard runBin .rv32imczbb .MAX  (-5#32)        3#32           == some 3#32
#guard runBin .rv32imczbb .MINU (-5#32)        3#32           == some 3#32
#guard runBin .rv32imczbb .MAXU (-5#32)        3#32           == some (-5#32)
#guard runBin .rv32imczbb .ROL  0x8000_0001#32 1#32           == some 0x0000_0003#32
#guard runBin .rv32imczbb .ROR  0x8000_0001#32 1#32           == some 0xc000_0000#32
#guard runBin .rv32imczbb .ROL  0x1234_5678#32 36#32          == some 0x2345_6781#32
#guard runZbbUn32 (.RORI   .x3 .x1 8)  0x1234_5678#32 == some 0x7812_3456#32
#guard runZbbUn32 (.CLZ    .x3 .x1)    0#32           == some 32#32
#guard runZbbUn32 (.CLZ    .x3 .x1)    0x0080_0000#32 == some 8#32
#guard runZbbUn32 (.CTZ    .x3 .x1)    0#32           == some 32#32
#guard runZbbUn32 (.CTZ    .x3 .x1)    0x0080_0000#32 == some 23#32
#guard runZbbUn32 (.CPOP   .x3 .x1)    0xa5a5_0f01#32 == some 13#32
#guard runZbbUn32 (.SEXT_B .x3 .x1)    0x1234_5680#32 == some 0xffff_ff80#32
#guard runZbbUn32 (.SEXT_H .x3 .x1)    0x1234_8001#32 == some 0xffff_8001#32
#guard runZbbUn32 (.ZEXT_H .x3 .x1)    0x1234_8001#32 == some 0x0000_8001#32
#guard runZbbUn32 (.ORC_B  .x3 .x1)    0x0001_8000#32 == some 0x00ff_ff00#32
#guard runZbbUn32 (.REV8   .x3 .x1)    0x1234_5678#32 == some 0x7856_3412#32

-- RV64 Zbb checks & disabled-flag guard
#guard runZbbUn64 (.CLZ   .x3 .x1) 0#64                     == some 64#64
#guard runZbbUn64 (.CTZ   .x3 .x1) 0#64                     == some 64#64
#guard runZbbUn64 (.REV8  .x3 .x1) 0x0123_4567_89ab_cdef#64 == some 0xefcd_ab89_6745_2301#64
#guard runZbbUn64 (.ORC_B .x3 .x1) 0x0001_0000_8000_00ff#64 == some 0x00ff_0000_ff00_00ff#64
#guard isUnimpl (evalOp .rv32im (.ANDN .x3 .x1 .x2) {})
#guard isUnimpl (evalOp .rv32imczbb (.RORI .x3 .x1 32) {})

/-! ## 12. `Zba`, `Zbs`, `Zbkb`, `Zbkc`, `Zicond` Semantics Tests (RV32) -/

private def runExtUn32 (op : Operation) (a : BitVec 32) : Option (BitVec 32) :=
  (runOp .rv32imcbkc op { regs := { X1 := a } }).map (·.data.regs.X3)

-- Zba
#guard runBin .rv32imcbkc .SH1ADD 0x0000_0005#32 0x0000_0010#32 == some 0x0000_001a#32
#guard runBin .rv32imcbkc .SH2ADD 0x0000_0005#32 0x0000_0010#32 == some 0x0000_0024#32
#guard runBin .rv32imcbkc .SH3ADD 0x0000_0005#32 0x0000_0010#32 == some 0x0000_0038#32

-- Zbs
#guard runBin .rv32imcbkc .BSET 0x0000_0000#32 37#32 == some 0x0000_0020#32
#guard runBin .rv32imcbkc .BCLR 0xffff_ffff#32 37#32 == some 0xffff_ffdf#32
#guard runBin .rv32imcbkc .BINV 0x0000_0021#32 5#32  == some 0x0000_0001#32
#guard runBin .rv32imcbkc .BEXT 0x0000_0020#32 5#32  == some 1#32
#guard runBin .rv32imcbkc .BEXT 0x0000_0020#32 4#32  == some 0#32
#guard runExtUn32 (.BSETI .x3 .x1 31) 0#32           == some 0x8000_0000#32
#guard runExtUn32 (.BCLRI .x3 .x1 31) 0x8000_0001#32 == some 0x0000_0001#32
#guard runExtUn32 (.BINVI .x3 .x1 0)  0x0000_0000#32 == some 0x0000_0001#32
#guard runExtUn32 (.BEXTI .x3 .x1 31) 0x8000_0000#32 == some 1#32

-- Zbkb
#guard runExtUn32 (.BREV8 .x3 .x1) 0x8142_2418#32 == some 0x8142_2418#32
#guard runExtUn32 (.BREV8 .x3 .x1) 0x0102_80f0#32 == some 0x8040_010f#32
#guard runExtUn32 (.ZIP   .x3 .x1) 0x0001_0000#32 == some 0x0000_0002#32
#guard runExtUn32 (.ZIP   .x3 .x1) 0x0000_ffff#32 == some 0x5555_5555#32
#guard runExtUn32 (.UNZIP .x3 .x1) 0x5555_5555#32 == some 0x0000_ffff#32
#guard runExtUn32 (.UNZIP .x3 .x1) 0xaaaa_aaaa#32 == some 0xffff_0000#32
#guard runBin .rv32imcbkc .PACK  0x1234_5678#32 0x9abc_def0#32 == some 0xdef0_5678#32
#guard runBin .rv32imcbkc .PACKH 0x1234_5678#32 0x9abc_def0#32 == some 0x0000_f078#32

-- Zbkc (carryless multiply: (x + 1)*(x + 1) = x^2 + 1 in GF(2)[x], MSB*MSB -> bit 62 = bit 30 of clmulh)
#guard runBin .rv32imcbkc .CLMUL  0x0000_0003#32 0x0000_0003#32 == some 0x0000_0005#32
#guard runBin .rv32imcbkc .CLMULH 0x0000_0003#32 0x0000_0003#32 == some 0x0000_0000#32
#guard runBin .rv32imcbkc .CLMUL  0x8000_0000#32 0x8000_0000#32 == some 0x0000_0000#32
#guard runBin .rv32imcbkc .CLMULH 0x8000_0000#32 0x8000_0000#32 == some 0x4000_0000#32
#guard runBin .rv32imcbkc .CLMUL  0xffff_ffff#32 0x0000_0003#32 == some 0x0000_0001#32
#guard runBin .rv32imcbkc .CLMULH 0xffff_ffff#32 0x0000_0003#32 == some 0x0000_0001#32

-- Zicond
#guard runBin .rv32imcbkc .CZERO_EQZ 0xdead_beef#32 0#32 == some 0#32
#guard runBin .rv32imcbkc .CZERO_EQZ 0xdead_beef#32 1#32 == some 0xdead_beef#32
#guard runBin .rv32imcbkc .CZERO_NEZ 0xdead_beef#32 0#32 == some 0xdead_beef#32
#guard runBin .rv32imcbkc .CZERO_NEZ 0xdead_beef#32 1#32 == some 0#32

-- Disabled extension guards
#guard isUnimpl (evalOp .rv32imczbb (.SH1ADD .x3 .x1 .x2) {})
#guard isUnimpl (evalOp .rv32imczbb (.BSET .x3 .x1 .x2) {})
#guard isUnimpl (evalOp .rv32imczbb (.BREV8 .x3 .x1) {})
#guard isUnimpl (evalOp .rv32imczbb (.CLMUL .x3 .x1 .x2) {})
#guard isUnimpl (evalOp .rv32imczbb (.CZERO_EQZ .x3 .x1 .x2) {})

end Kraken.RISCV.SemanticsTests
