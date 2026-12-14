module

import Kraken.RISCV.CT
meta import Kraken.RISCV.CT
import Kraken.RISCV.CTByteSem
meta import Kraken.RISCV.CTByteSem

/-!
# Exhaustive Constant-Time Semantics Tests (`Kraken.RISCV.CTTests`)

Zero public exports (every helper definition and theorem is `private`).
Covers RV32IM / RV32IMC / RV64IM across the 3-bit capability lattice `CtProfile`
(`.serialShiftEarlyOutMul`, `.zkt`, `.bao1x`):
1. All 35 official `Zkt` instructions produce identical leakage traces across distinct secrets
   (and all 43 ALU + multiply + divide/rem ops are silent under `.bao1x`).
2. All 8 `DIV`/`REM`/`*W` instructions DO leak full-XLEN operands under `.zkt` (including distinct
   upper 32-bit halves on RV64 `*W` ops!) and are silent under `.bao1x`
   (`div_not_constant_time_zkt`, `div_constant_time_bao1x`).
3. `MUL*` (including RV64 `MULW` full-XLEN) and variable shifts (`SLL*`/`SRL*`/`SRA*`) leak under
   `.serialShiftEarlyOutMul` (`mul_not_constant_time_serialShiftEarlyOutMul`,
   `sll_not_constant_time_serialShiftEarlyOutMul`) and do NOT leak under `.zkt`
   (`mul_constant_time_zkt`, `sll_constant_time_zkt`).
4. All 11 `LOAD`/`STORE` ops (`LB`, `LH`, `LW`, `LD`, `LBU`, `LHU`, `LWU`, `SB`, `SH`, `SW`, `SD`)
   leak `(addr, mw)` and NEVER loaded or stored data values.
5. All 6 conditional branches (`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`) leak `taken : Bool`
   only; `JAL` emits `[.jump]`; `JALR` leaks masked target `(rs1 + offset) & ~1` (including odd
   offsets and 2-byte misaligned trap under RV32IM vs acceptance under RV32IMC); `FENCE`/`FENCE_I`
   emit structural events; `ECALL`/`EBREAK` trap; `rd = x0` still leaks operands/addresses/targets.
6. Byte-level `stepBCTRun` / `evalBCT`, `stepBCTRun_sound`, `byteStepCT_of_fetch16`/`32`,
   `eventually_byteStepCT_frame_mem`, `ByteIsConstantTimeAt.frame_mem`,
   `byteStepCT_project_profile` (`serialShiftEarlyOutMul → zkt → bao1x`), and
   `byteStepsCT_lockstep_deltas`.
7. Generic `ct.pdf` theory tests: `AdmitsLeakTransformRel.preserves_ct` / `.comp` and
   `AdmitsOracleTransform.preserves_oracle_ct` on `serialShiftEarlyOutMul → zkt` and
   `zkt → bao1x`, plus `Predicts` + `corollary_5_4` + `theorem_4_3` on `stackSwapPredictor`.
-/

set_option autoImplicit false

namespace Kraken.RISCV.CT

open Kraken (Labels WellFormedLayout)

private def runSingleOp {w : Nat} (cfg : Config) (prof : CtProfile) (op : Operation)
    (data : MachineData w) : Option (LeakTrace w) :=
  if hw : cfg.bits = w then
    let prog : Program := [.instr ⟨op⟩]
    let exe := Program.fakeLayout prog 0x10000
    match stepCTRun cfg prof exe ⟨⟨hw ▸ data, 0x10000⟩, []⟩ with
    | .ok st' => some (hw ▸ st'.leak)
    | .error _ => none
  else none

private def state32 (a b : BitVec 32) (memVal : Int := 0) (addr : BitVec 32 := 0x2000#32) :
    MachineData 32 :=
  { regs := { X10 := a, X11 := b, X12 := addr },
    dmem := Mem.storeInt {} addr 4 memVal }

private def state64 (a b : BitVec 64) (memVal : Int := 0) (addr : BitVec 64 := 0x2000#64) :
    MachineData 64 :=
  { regs := { X10 := a, X11 := b, X12 := addr },
    dmem := Mem.storeInt {} addr 8 memVal }

/-! ## 1. All 35 Official `Zkt` Instructions: Zero Operand Leakage Across Distinct Secrets -/

private def zktOpsRV32 : List Operation := [
  .LUI .a0 0x12345, .AUIPC .a0 0x10,
  .ADDI .a3 .a0 7, .SLTI .a3 .a0 7, .SLTIU .a3 .a0 7,
  .XORI .a3 .a0 7, .ORI .a3 .a0 7, .ANDI .a3 .a0 7,
  .SLLI .a3 .a0 3, .SRLI .a3 .a0 3, .SRAI .a3 .a0 3,
  .ADD .a3 .a0 .a1, .SUB .a3 .a0 .a1, .SLL .a3 .a0 .a1,
  .SLT .a3 .a0 .a1, .SLTU .a3 .a0 .a1, .XOR .a3 .a0 .a1,
  .SRL .a3 .a0 .a1, .SRA .a3 .a0 .a1, .OR .a3 .a0 .a1, .AND .a3 .a0 .a1,
  .MUL .a3 .a0 .a1, .MULH .a3 .a0 .a1, .MULHSU .a3 .a0 .a1, .MULHU .a3 .a0 .a1
]

private def zktOpsRV64W : List Operation := [
  .ADDIW .a3 .a0 7, .SLLIW .a3 .a0 3, .SRLIW .a3 .a0 3, .SRAIW .a3 .a0 3,
  .ADDW .a3 .a0 .a1, .SUBW .a3 .a0 .a1,
  .SLLW .a3 .a0 .a1, .SRLW .a3 .a0 .a1, .SRAW .a3 .a0 .a1,
  .MULW .a3 .a0 .a1
]

#guard zktOpsRV32.length + zktOpsRV64W.length == 35
#guard zktOpsRV32.all (·.isZktDataIndep)
#guard zktOpsRV64W.all (·.isZktDataIndep)

-- Every RV32 Zkt instruction emits identical `[.execPc 0x10000]` across distinct secrets
#guard zktOpsRV32.all fun op =>
  let s1 := state32 0x12345678#32 0x00000005#32
  let s2 := state32 0xdeadbeef#32 0x0000001b#32
  runSingleOp .rv32im .zkt op s1 == some [.execPc 0x10000] &&
  runSingleOp .rv32im .zkt op s1 == runSingleOp .rv32im .zkt op s2

-- Single-cycle Zba/Zbb/Zbs/Zbkb/Zbkc/Zicond bitmanip ops classify as silent `.baseAlu`
#guard
  let zOps : List Operation := [
    .ANDN .a3 .a0 .a1, .CLZ .a3 .a0, .RORI .a3 .a0 5, .SH2ADD .a3 .a0 .a1,
    .BSET .a3 .a0 .a1, .BCLRI .a3 .a0 3, .PACK .a3 .a0 .a1, .ZIP .a3 .a0,
    .CLMUL .a3 .a0 .a1, .CZERO_EQZ .a3 .a0 .a1
  ]
  zOps.all (fun op => op.isSingleCycleBitmanip && op.isZktDataIndep) &&
  !(Operation.ADD .a3 .a0 .a1).isSingleCycleBitmanip

-- Every RV64 Zkt instruction (including all 10 `*W` + `MULW`) emits identical trace across secrets
#guard (zktOpsRV32 ++ zktOpsRV64W).all fun op =>
  let s1 := state64 0x0123456789abcdef#64 0x0000000000000007#64
  let s2 := state64 0xfedcba9876543210#64 0x000000000000002d#64
  runSingleOp .rv64im .zkt op s1 == some [.execPc 0x10000] &&
  runSingleOp .rv64im .zkt op s1 == runSingleOp .rv64im .zkt op s2

/-! ## 2. Non-Zkt `DIV`/`REM`/`*W`: Full-XLEN Leakage Under `.zkt`, Silent Under `.bao1x` -/

private def divOpsXLEN : List Operation := [
  .DIV .a3 .a0 .a1, .DIVU .a3 .a0 .a1, .REM .a3 .a0 .a1, .REMU .a3 .a0 .a1
]

private def divOpsRV64W : List Operation := [
  .DIVW .a3 .a0 .a1, .DIVUW .a3 .a0 .a1, .REMW .a3 .a0 .a1, .REMUW .a3 .a0 .a1
]

#guard divOpsXLEN.all (fun op => !op.isZktDataIndep && op.isSilent .bao1x)
#guard divOpsRV64W.all (fun op => !op.isZktDataIndep && op.isSilent .bao1x)

-- Distinct operands produce DISTINCT traces under `.zkt` / `.serialShiftEarlyOutMul`,
-- and IDENTICAL `[.execPc 0x10000]` under `.bao1x`
#guard divOpsXLEN.all fun op =>
  let s1 := state32 100#32 7#32
  let s2 := state32 100#32 9#32
  runSingleOp .rv32im .zkt op s1 != runSingleOp .rv32im .zkt op s2 &&
  runSingleOp .rv32im .serialShiftEarlyOutMul op s1 == runSingleOp .rv32im .zkt op s1 &&
  runSingleOp .rv32im .bao1x op s1 == some [.execPc 0x10000] &&
  runSingleOp .rv32im .bao1x op s1 == runSingleOp .rv32im .bao1x op s2

#guard divOpsXLEN.all fun op =>
  let s1 := state64 100#64 7#64
  let s2 := state64 200#64 7#64
  runSingleOp .rv64im .zkt op s1 != runSingleOp .rv64im .zkt op s2 &&
  runSingleOp .rv64im .bao1x op s1 == some [.execPc 0x10000]

-- RV64 `*W` div/rem ops leak FULL-XLEN 64-bit operands (distinct upper halves -> `!=`!)
#guard divOpsRV64W.all fun op =>
  let s1 := state64 0x0000000000000064#64 0x0000000000000007#64
  let s2 := state64 0x0000000000000064#64 0x0000000000000009#64
  let s3 := state64 0xdeadbeef00000064#64 0xcafebabe00000007#64
  runSingleOp .rv64im .zkt op s1 != runSingleOp .rv64im .zkt op s2 &&
  runSingleOp .rv64im .zkt op s1 != runSingleOp .rv64im .zkt op s3 &&
  runSingleOp .rv64im .bao1x op s1 == some [.execPc 0x10000] &&
  runSingleOp .rv64im .bao1x op s1 == runSingleOp .rv64im .bao1x op s3

/-! ## 3. `.serialShiftEarlyOutMul` vs `.zkt`: `MUL*` (Full-XLEN) & Variable Shifts -/

private def zktOnlyOps32 : List Operation := [
  .MUL .a3 .a0 .a1, .MULH .a3 .a0 .a1, .MULHSU .a3 .a0 .a1, .MULHU .a3 .a0 .a1,
  .SLL .a3 .a0 .a1, .SRL .a3 .a0 .a1, .SRA .a3 .a0 .a1
]

private def zktOnlyOps64W : List Operation := [
  .MULW .a3 .a0 .a1, .SLLW .a3 .a0 .a1, .SRLW .a3 .a0 .a1, .SRAW .a3 .a0 .a1
]

-- Under `.serialShiftEarlyOutMul`, distinct `rs2` produces distinct traces; under `.zkt`, identical
#guard zktOnlyOps32.all fun op =>
  let s1 := state32 0x1234#32 3#32
  let s2 := state32 0x1234#32 11#32
  runSingleOp .rv32im .serialShiftEarlyOutMul op s1 !=
    runSingleOp .rv32im .serialShiftEarlyOutMul op s2 &&
  runSingleOp .rv32im .zkt op s1 == runSingleOp .rv32im .zkt op s2

#guard zktOnlyOps64W.all fun op =>
  let s1 := state64 0x1234#64 3#64
  let s2 := state64 0x1234#64 11#64
  runSingleOp .rv64im .serialShiftEarlyOutMul op s1 !=
    runSingleOp .rv64im .serialShiftEarlyOutMul op s2 &&
  runSingleOp .rv64im .zkt op s1 == runSingleOp .rv64im .zkt op s2

-- RV64 `MULW` under `.serialShiftEarlyOutMul` leaks FULL-XLEN 64-bit operands (upper halves `!=`)
#guard
  let s1 := state64 0x0000000000001234#64 0x0000000000000003#64
  let s3 := state64 0xdeadbeef00001234#64 0xcafebabe00000003#64
  runSingleOp .rv64im .serialShiftEarlyOutMul (.MULW .a3 .a0 .a1) s1 !=
    runSingleOp .rv64im .serialShiftEarlyOutMul (.MULW .a3 .a0 .a1) s3 &&
  runSingleOp .rv64im .zkt (.MULW .a3 .a0 .a1) s1 ==
    runSingleOp .rv64im .zkt (.MULW .a3 .a0 .a1) s3

-- Under `.serialShiftEarlyOutMul`, variable shift `SLL` leaks `rs2 % 32` only (NOT `rs1`!)
#guard
  let s1 := state32 0x11111111#32 5#32
  let s2 := state32 0x99999999#32 5#32
  runSingleOp .rv32im .serialShiftEarlyOutMul (.SLL .a3 .a0 .a1) s1 ==
    runSingleOp .rv32im .serialShiftEarlyOutMul (.SLL .a3 .a0 .a1) s2

/-! ## 4. All 11 Memory Loads & Stores: Address + Width Only (Never Loaded or Stored Data) -/

-- RV32 loads: `LB`, `LH`, `LW`, `LBU`, `LHU`
#guard
  let s1 := state32 0#32 0#32 0x11223344 0x2000#32
  let s2 := state32 0#32 0#32 0x55667788 0x2000#32
  let sDiff := state32 0#32 0#32 0x11223344 0x2004#32
  let checkLoad (op : Operation) (mw : MemWidth) : Bool :=
    runSingleOp .rv32im .zkt op s1 == some [.execPc 0x10000, .load 0x2000#32 mw] &&
    runSingleOp .rv32im .zkt op s1 == runSingleOp .rv32im .zkt op s2 &&
    runSingleOp .rv32im .zkt op s1 != runSingleOp .rv32im .zkt op sDiff
  checkLoad (.LB .a3 { base := .a2, offset := 0 }) .W8 &&
  checkLoad (.LH .a3 { base := .a2, offset := 0 }) .W16 &&
  checkLoad (.LW .a3 { base := .a2, offset := 0 }) .W32 &&
  checkLoad (.LBU .a3 { base := .a2, offset := 0 }) .W8 &&
  checkLoad (.LHU .a3 { base := .a2, offset := 0 }) .W16

-- RV32 stores: `SB`, `SH`, `SW`
#guard
  let s1 := state32 0xaaaaaaaa#32 0#32 0 0x2000#32
  let s2 := state32 0xbbbbbbbb#32 0#32 0 0x2000#32
  let sDiff := state32 0xaaaaaaaa#32 0#32 0 0x2004#32
  let checkStore (op : Operation) (mw : MemWidth) : Bool :=
    runSingleOp .rv32im .zkt op s1 == some [.execPc 0x10000, .store 0x2000#32 mw] &&
    runSingleOp .rv32im .zkt op s1 == runSingleOp .rv32im .zkt op s2 &&
    runSingleOp .rv32im .zkt op s1 != runSingleOp .rv32im .zkt op sDiff
  checkStore (.SB .a0 { base := .a2, offset := 0 }) .W8 &&
  checkStore (.SH .a0 { base := .a2, offset := 0 }) .W16 &&
  checkStore (.SW .a0 { base := .a2, offset := 0 }) .W32

-- RV64-only `LWU`, `LD`, `SD` (and trapping under RV32)
#guard
  let s1 := state64 0x123#64 0#64 0x111 0x2000#64
  let s2 := state64 0x456#64 0#64 0x222 0x2000#64
  let sDiff := state64 0x123#64 0#64 0x111 0x2008#64
  let s32 := state32 0x123#32 0#32 0x111 0x2000#32
  runSingleOp .rv64im .zkt (.LWU .a3 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .load 0x2000#64 .W32] &&
  runSingleOp .rv64im .zkt (.LWU .a3 { base := .a2, offset := 0 }) s1 ==
    runSingleOp .rv64im .zkt (.LWU .a3 { base := .a2, offset := 0 }) s2 &&
  runSingleOp .rv64im .zkt (.LWU .a3 { base := .a2, offset := 0 }) s1 !=
    runSingleOp .rv64im .zkt (.LWU .a3 { base := .a2, offset := 0 }) sDiff &&
  runSingleOp .rv32im .zkt (.LWU .a3 { base := .a2, offset := 0 }) s32 == none &&
  runSingleOp .rv64im .zkt (.LD .a3 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .load 0x2000#64 .W64] &&
  runSingleOp .rv64im .zkt (.LD .a3 { base := .a2, offset := 0 }) s1 ==
    runSingleOp .rv64im .zkt (.LD .a3 { base := .a2, offset := 0 }) s2 &&
  runSingleOp .rv32im .zkt (.LD .a3 { base := .a2, offset := 0 }) s32 == none &&
  runSingleOp .rv64im .zkt (.SD .a0 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .store 0x2000#64 .W64] &&
  runSingleOp .rv64im .zkt (.SD .a0 { base := .a2, offset := 0 }) s1 ==
    runSingleOp .rv64im .zkt (.SD .a0 { base := .a2, offset := 0 }) s2 &&
  runSingleOp .rv32im .zkt (.SD .a0 { base := .a2, offset := 0 }) s32 == none

/-! ## 5. All 6 Branches, `JAL`/`JALR` Edge Cases, Traps (`ECALL`/`EBREAK`), & `rd = x0` -/

-- All 6 conditional branches: `BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`
#guard
  let checkBr (op : Operation) (t1 t2 f1 : MachineData 32) : Bool :=
    runSingleOp .rv32im .zkt op t1 == some [.execPc 0x10000, .branch true] &&
    runSingleOp .rv32im .zkt op t1 == runSingleOp .rv32im .zkt op t2 &&
    runSingleOp .rv32im .zkt op f1 == some [.execPc 0x10000, .branch false] &&
    runSingleOp .rv32im .zkt op t1 != runSingleOp .rv32im .zkt op f1
  -- BEQ
  checkBr (.BEQ .a0 .a1 (.int64 8)) (state32 7#32 7#32) (state32 99#32 99#32) (state32 7#32 8#32) &&
  -- BNE
  checkBr (.BNE .a0 .a1 (.int64 8)) (state32 7#32 8#32) (state32 1#32 99#32) (state32 7#32 7#32) &&
  -- BLT (signed: -1 < 1, -256 < 5, !(5 < 1))
  checkBr (.BLT .a0 .a1 (.int64 8))
    (state32 0xffffffff#32 1#32) (state32 0xffffff00#32 5#32) (state32 5#32 1#32) &&
  -- BGE (signed: 5 >= 1, 7 >= 7, !(-1 >= 1))
  checkBr (.BGE .a0 .a1 (.int64 8))
    (state32 5#32 1#32) (state32 7#32 7#32) (state32 0xffffffff#32 1#32) &&
  -- BLTU (unsigned: 1 <u 0xffffffff, 0 <u 5, !(0xffffffff <u 1))
  checkBr (.BLTU .a0 .a1 (.int64 8))
    (state32 1#32 0xffffffff#32) (state32 0#32 5#32) (state32 0xffffffff#32 1#32) &&
  -- BGEU (unsigned: 0xffffffff >=u 1, 7 >=u 7, !(1 >=u 0xffffffff))
  checkBr (.BGEU .a0 .a1 (.int64 8))
    (state32 0xffffffff#32 1#32) (state32 7#32 7#32) (state32 1#32 0xffffffff#32)

-- `JAL`, `JALR` normal, `JALR` odd-offset, and `JALR` 2-byte misaligned trap (RV32IM vs RV32IMC)
#guard
  let s := state32 0x2005#32 0#32
  let sOddBase := state32 0x2000#32 0#32
  let sMis := state32 0x2001#32 0#32
  runSingleOp .rv32im .zkt (.JAL .ra (.int64 16)) s ==
    some [.execPc 0x10000, .jump] &&
  runSingleOp .rv32im .zkt (.JALR .ra .a0 0) s ==
    some [.execPc 0x10000, .jalr 0x2004#32] &&
  -- Odd offset: (0x2000 + 5) & ~1 = 0x2004 (4-byte aligned, succeeds on both RV32IM and RV32IMC)
  runSingleOp .rv32im .zkt (.JALR .ra .a0 (.int64 5)) sOddBase ==
    some [.execPc 0x10000, .jalr 0x2004#32] &&
  runSingleOp .rv32imc .zkt (.JALR .ra .a0 (.int64 5)) sOddBase ==
    some [.execPc 0x10000, .jalr 0x2004#32] &&
  -- Misaligned target: (0x2001 + 2) & ~1 = 0x2002 (2-byte aligned, traps on RV32IM, ok on RV32IMC)
  runSingleOp .rv32im .zkt (.JALR .ra .a0 (.int64 2)) sMis == none &&
  runSingleOp .rv32imc .zkt (.JALR .ra .a0 (.int64 2)) sMis ==
    some [.execPc 0x10000, .jalr 0x2002#32]

-- `FENCE`, `FENCE_I`, and traps `ECALL`, `EBREAK`
#guard
  let s1 := state32 1#32 2#32
  let s2 := state32 3#32 4#32
  let s64 := state64 1#64 2#64
  runSingleOp .rv32im .zkt (.FENCE 0xF#4 0xF#4) s1 == some [.execPc 0x10000, .fence] &&
  runSingleOp .rv32im .zkt (.FENCE 0xF#4 0xF#4) s1 ==
    runSingleOp .rv32im .zkt (.FENCE 0xF#4 0xF#4) s2 &&
  runSingleOp .rv32im .zkt .FENCE_I s1 == some [.execPc 0x10000, .fenceI] &&
  !Operation.ECALL.isEnabled .rv32im && !Operation.EBREAK.isEnabled .rv32im &&
  !Operation.ECALL.isEnabled .rv64im && !Operation.EBREAK.isEnabled .rv64im &&
  runSingleOp .rv32im .zkt .ECALL s1 == none &&
  runSingleOp .rv32im .zkt .EBREAK s1 == none &&
  runSingleOp .rv64im .zkt .ECALL s64 == none &&
  runSingleOp .rv64im .zkt .EBREAK s64 == none

-- `rd = x0` MUST STILL LEAK operands/addresses/targets (`DIV x0`, `MUL x0`, `LW x0`, `JALR x0`)
#guard
  let s1 := state32 100#32 7#32 0x1111 0x2000#32
  let s2 := state32 100#32 9#32 0x2222 0x2004#32
  let sJ1 := state32 0x2000#32 0#32
  let sJ2 := state32 0x2008#32 0#32
  -- DIV x0 leaks under .zkt, silent under .bao1x
  runSingleOp .rv32im .zkt (.DIV .x0 .a0 .a1) s1 ==
    some [.execPc 0x10000, .varOp .div 100#32 7#32] &&
  runSingleOp .rv32im .zkt (.DIV .x0 .a0 .a1) s1 !=
    runSingleOp .rv32im .zkt (.DIV .x0 .a0 .a1) s2 &&
  runSingleOp .rv32im .bao1x (.DIV .x0 .a0 .a1) s1 == some [.execPc 0x10000] &&
  -- MUL x0 leaks under .serialShiftEarlyOutMul, silent under .zkt
  runSingleOp .rv32im .serialShiftEarlyOutMul (.MUL .x0 .a0 .a1) s1 ==
    some [.execPc 0x10000, .varOp .mul 100#32 7#32] &&
  runSingleOp .rv32im .serialShiftEarlyOutMul (.MUL .x0 .a0 .a1) s1 !=
    runSingleOp .rv32im .serialShiftEarlyOutMul (.MUL .x0 .a0 .a1) s2 &&
  runSingleOp .rv32im .zkt (.MUL .x0 .a0 .a1) s1 == some [.execPc 0x10000] &&
  -- LW x0 leaks effective address
  runSingleOp .rv32im .zkt (.LW .x0 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .load 0x2000#32 .W32] &&
  runSingleOp .rv32im .zkt (.LW .x0 { base := .a2, offset := 0 }) s1 !=
    runSingleOp .rv32im .zkt (.LW .x0 { base := .a2, offset := 0 }) s2 &&
  -- JALR x0 leaks masked target
  runSingleOp .rv32im .zkt (.JALR .x0 .a0 0) sJ1 ==
    some [.execPc 0x10000, .jalr 0x2000#32] &&
  runSingleOp .rv32im .zkt (.JALR .x0 .a0 0) sJ1 !=
    runSingleOp .rv32im .zkt (.JALR .x0 .a0 0) sJ2

/-! ## 6. Byte-Level `stepBCTRun` / `evalBCT`, Soundness, Framing, Projection & Lockstep -/

/-- Mixed image: `c.addi a0, 5` (2B at 0x1000), `addi a0, a0, 1` (4B at 0x1002),
`c.jr ra` (2B at 0x1006). -/
private def mixedImg : ByteArray :=
  ByteArray.mk #[
    0x15, 0x05,             -- 0x0515: c.addi a0, 5   (2 bytes)
    0x13, 0x05, 0x15, 0x00, -- 0x00150513: addi a0, a0, 1 (4 bytes)
    0x82, 0x80              -- 0x8082: c.jr ra        (2 bytes)
  ]

#guard
  let st0 : MachineStateCT 32 :=
    ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 10#32 } }, 0x1000⟩, []⟩
  match evalBCT .rv32imc .zkt mixedImg 0x1000#32 10 st0 (fun st => st.ms.pc == 0x2000) with
  | .ok st' =>
    st'.ms.data.regs.X10 == 16#32 &&
    st'.leak == [
      .fetch 0x1000#32 2,
      .fetch 0x1002#32 4,
      .fetch 0x1006#32 2,
      .jalr 0x2000#32
    ]
  | .error _ => false

/-- Exercises `stepBCTRun_sound` and `stepBCTRun_iff_byteStepRelCT` directly on `mixedImg`. -/
private theorem test_stepBCTRun_sound :
    let st0 : MachineStateCT 32 := ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 10#32 } }, 0x1000⟩, []⟩
    let st1 : MachineStateCT 32 :=
      ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 15#32 } }, 0x1002⟩, [.fetch 0x1000#32 2]⟩
    byteStepCT .rv32imc .zkt mixedImg 0x1000#32 st0 (· = st1) ∧
    byteStepRelCT .rv32imc .zkt mixedImg 0x1000#32 st0 st1 := by
  have hrun :
      stepBCTRun .rv32imc .zkt mixedImg 0x1000#32
        ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 10#32 } }, 0x1000⟩, []⟩ =
      .ok ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 15#32 } }, 0x1002⟩, [.fetch 0x1000#32 2]⟩ :=
    rfl
  exact ⟨stepBCTRun_sound hrun rfl, stepBCTRun_iff_byteStepRelCT.mp hrun⟩

/-- Exercises `byteStepCT_of_fetch16`, `byteStepCT_of_fetch32`,
`execDecodedCT_zkt_of_isZktDataIndep`, and `eventually_byteStepCT_frame_mem`. -/
private theorem test_byteStepCT_fetch16_fetch32_frame :
    let img := ByteArray.mk #[0x15, 0x05, 0x13, 0x05, 0x15, 0x00] -- c.addi a0, 5; addi a0, a0, 1
    ∀ (s : MachineData 32) (h : Mem 32), s.dmem.inter h = ∅ →
      Eventually (byteStepCT .rv32imc .zkt img 0x1000#32)
        (fun st' => ∃ d' : Mem 32, st'.ms.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
          st'.ms.pc = 0x1006 ∧ st'.ms.data.regs.X10 = s.regs.X10 + 6#32 ∧
          st'.leak = [.fetch 0x1000#32 2, .fetch 0x1002#32 4])
        ⟨⟨{ s with dmem := s.dmem.union h }, 0x1000⟩, []⟩ := by
  intro img s h hdisj
  have hbase : Eventually (byteStepCT .rv32imc .zkt img 0x1000#32)
      (fun st' => st'.ms.pc = 0x1006 ∧ st'.ms.data.regs.X10 = s.regs.X10 + 6#32 ∧
        st'.leak = [.fetch 0x1000#32 2, .fetch 0x1002#32 4])
      ⟨⟨s, 0x1000⟩, []⟩ := by
    refine byteStepCT_fetch16_step (ins := ⟨.ADDI .x10 .x10 5⟩) rfl
      (by dsimp [img]; decide) (by decide) (by dsimp [img]; decide)
      (by dsimp [img]; decide) ?_
    rw [execDecodedCT_zkt_of_isZktDataIndep rfl]
    dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, RegFile.get, RegFile.set, Kraken.Effects.All, List.nil_append]
    change Eventually _ _ (⟨⟨_, 0x1002⟩, [.fetch 0x1000#32 2]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch32_step (ins := ⟨.ADDI .x10 .x10 1⟩)
      (by dsimp [img]; decide) (by decide) (by dsimp [img]; decide)
      (by dsimp [img]; decide) ?_
    rw [execDecodedCT_zkt_of_isZktDataIndep rfl]
    dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, RegFile.get, RegFile.set, Kraken.Effects.All,
      List.cons_append, List.nil_append]
    change Eventually _ _
      (⟨⟨_, 0x1006⟩, [.fetch 0x1000#32 2, .fetch 0x1002#32 4]⟩ : MachineStateCT 32)
    refine Eventually.done _ ⟨rfl, ?_, rfl⟩
    dsimp only [RegFile.get, RegFile.set]
    change s.regs.X10 + 5#32 + 1#32 = s.regs.X10 + 6#32
    rw [BitVec.add_assoc]; rfl
  exact eventually_byteStepCT_frame_mem hdisj hbase

/-- Exercises `byteStepCT_project_profile` on BOTH `serialShiftEarlyOutMul → zkt` and
`zkt → bao1x`, plus `ByteIsConstantTimeAt.of_refines`, `ByteIsConstantTimeAt.frame_mem`,
`ByteIsConstantTimeAt.mono_config`, `ByteIsConstantTimeAt.to_functional`, and
`ByteIsConstantTimeAt.noninterference`. -/
private theorem test_byte_profile_refines_and_ct_combinators :
    let img := ByteArray.mk #[0x13, 0x05, 0x15, 0x00] -- addi a0, a0, 1 (4B at 0x1000)
    (∀ st Q, byteStepCT .rv32im .serialShiftEarlyOutMul img 0x1000#32 st Q →
      byteStepCT .rv32im .zkt img 0x1000#32 ⟨st.ms, LeakTrace.project .zkt st.leak⟩
        (fun st' => ∃ k₁, LeakTrace.project .zkt k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩)) ∧
    (∀ st Q, byteStepCT .rv32im .zkt img 0x1000#32 st Q →
      byteStepCT .rv32im .bao1x img 0x1000#32 ⟨st.ms, LeakTrace.project .bao1x st.leak⟩
        (fun st' => ∃ k₁, LeakTrace.project .bao1x k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩)) ∧
    ByteIsConstantTimeAt (Pub := Unit) (Sec := MachineData 32 × Mem 32) .rv32imc .bao1x
      img 0x1000#32 (fun _ => 0x1004)
      (fun _ (s, h) => ⟨{ s with dmem := s.dmem.union h }, 0x1000⟩)
      (fun _ (s, h) => s.dmem.inter h = ∅)
      (fun _ (s, h) ms' => ∃ d' : Mem 32, ms'.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
        ms'.data.regs.X10 = s.regs.X10 + 1#32) := by
  intro img
  have hbase : ByteIsConstantTimeAt (Pub := Unit) (Sec := MachineData 32)
      .rv32im .serialShiftEarlyOutMul img 0x1000#32 (fun _ => 0x1004)
      (fun _ s => ⟨s, 0x1000⟩) (fun _ _ => True)
      (fun _ s ms' => ms'.data.regs.X10 = s.regs.X10 + 1#32) := by
    refine ⟨fun _ => [.fetch 0x1000#32 4],
      ByteHasPubLeakAt.of_nil (fun _ => by dsimp [img]; decide) fun _ s _ => ?_⟩
    refine byteStepCT_fetch32_step (ins := ⟨.ADDI .x10 .x10 1⟩)
      (by dsimp [img]; decide) (by decide) (by dsimp [img]; decide)
      (by dsimp [img]; decide) ?_
    dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
      ConstExpr.interp!, RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass,
      Kraken.Effects.All, List.nil_append]
    change Eventually _ _ (⟨⟨_, 0x1004⟩, [.fetch 0x1000#32 4]⟩ : MachineStateCT 32)
    exact Eventually.done _ ⟨rfl, rfl, rfl⟩
  have h1 := hbase.of_refines CtProfile.serialShiftEarlyOutMul_refines_zkt
  have h2 := h1.of_refines CtProfile.zkt_refines_bao1x
  have hsub : Config.rv32im.SubConfig .rv32imc :=
    ⟨rfl, id, fun hc => Bool.noConfusion hc, id, id,
      fun hp => PrivMode.noConfusion hp, id, id, id, id, id, id, id⟩
  have h3 := ByteIsConstantTimeAt.mono_config hsub h2
  have _hfn := h3.to_functional (pub := ()) (sec := ({} : MachineData 32)) trivial
  have _hni := h3.noninterference (pub := ())
    (sec₁ := ({} : MachineData 32)) (sec₂ := ({ regs := { X10 := 9#32 } } : MachineData 32))
    trivial trivial
  have h4 := h3.frame_mem
  refine ⟨fun st Q h => byteStepCT_project_profile .rv32im
      CtProfile.serialShiftEarlyOutMul_refines_zkt img 0x1000#32 st.ms st.leak Q h,
    fun st Q h => byteStepCT_project_profile .rv32im
      CtProfile.zkt_refines_bao1x img 0x1000#32 st.ms st.leak Q h, ?_⟩
  obtain ⟨pubLeak, hra, hpub⟩ := h4
  exact ⟨pubLeak, hra, fun pub ⟨s, h⟩ k₀ hdisj => hpub pub (s, h) k₀ ⟨trivial, hdisj⟩⟩

/-- Exercises `byteStepsCT_lockstep_deltas`, `byteStepRel_det`, `byteStepRelCT_det`,
`byteStepsCTN_det`, and `byteStepDelta_split_inj` on two distinct-secret runs of `mixedImg`! -/
private theorem test_byteStepsCT_lockstep_deltas :
    let st₁₀ : MachineStateCT 32 :=
      ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 10#32 } }, 0x1000⟩, []⟩
    let st₂₀ : MachineStateCT 32 :=
      ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 42#32 } }, 0x1000⟩, []⟩
    ∃ st₁' st₂' n,
      ByteStepsCTN .rv32imc .zkt mixedImg 0x1000#32 n st₁₀ st₁' ∧
      ByteStepsCTN .rv32imc .zkt mixedImg 0x1000#32 n st₂₀ st₂' ∧
      n = 3 ∧
      ∀ i, i < n →
        ∃ s₁ s₂,
          ByteStepsCTN .rv32imc .zkt mixedImg 0x1000#32 i st₁₀ s₁ ∧
          ByteStepsCTN .rv32imc .zkt mixedImg 0x1000#32 i st₂₀ s₂ ∧
          s₁.ms.pc = s₂.ms.pc ∧
          byteStepDelta .rv32imc .zkt mixedImg 0x1000#32 s₁.ms =
            byteStepDelta .rv32imc .zkt mixedImg 0x1000#32 s₂.ms := by
  intro st₁₀ st₂₀
  let st₁₁ : MachineStateCT 32 :=
    ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 15#32 } }, 0x1002⟩, [.fetch 0x1000#32 2]⟩
  let st₁₂ : MachineStateCT 32 :=
    ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 16#32 } }, 0x1006⟩,
     [.fetch 0x1000#32 2, .fetch 0x1002#32 4]⟩
  let st₁₃ : MachineStateCT 32 :=
    ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 16#32 } }, 0x2000⟩,
     [.fetch 0x1000#32 2, .fetch 0x1002#32 4, .fetch 0x1006#32 2, .jalr 0x2000#32]⟩
  let st₂₁ : MachineStateCT 32 :=
    ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 47#32 } }, 0x1002⟩, [.fetch 0x1000#32 2]⟩
  let st₂₂ : MachineStateCT 32 :=
    ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 48#32 } }, 0x1006⟩,
     [.fetch 0x1000#32 2, .fetch 0x1002#32 4]⟩
  let st₂₃ : MachineStateCT 32 :=
    ⟨⟨{ regs := { X1 := 0x2000#32, X10 := 48#32 } }, 0x2000⟩,
     [.fetch 0x1000#32 2, .fetch 0x1002#32 4, .fetch 0x1006#32 2, .jalr 0x2000#32]⟩
  have h1a : byteStepRelCT .rv32imc .zkt mixedImg 0x1000#32 st₁₀ st₁₁ :=
    stepBCTRun_iff_byteStepRelCT.mp (by dsimp only [st₁₀, st₁₁]; rfl)
  have h1b : byteStepRelCT .rv32imc .zkt mixedImg 0x1000#32 st₁₁ st₁₂ :=
    stepBCTRun_iff_byteStepRelCT.mp (by dsimp only [st₁₁, st₁₂]; rfl)
  have h1c : byteStepRelCT .rv32imc .zkt mixedImg 0x1000#32 st₁₂ st₁₃ :=
    stepBCTRun_iff_byteStepRelCT.mp (by dsimp only [st₁₂, st₁₃]; rfl)
  have h2a : byteStepRelCT .rv32imc .zkt mixedImg 0x1000#32 st₂₀ st₂₁ :=
    stepBCTRun_iff_byteStepRelCT.mp (by dsimp only [st₂₀, st₂₁]; rfl)
  have h2b : byteStepRelCT .rv32imc .zkt mixedImg 0x1000#32 st₂₁ st₂₂ :=
    stepBCTRun_iff_byteStepRelCT.mp (by dsimp only [st₂₁, st₂₂]; rfl)
  have h2c : byteStepRelCT .rv32imc .zkt mixedImg 0x1000#32 st₂₂ st₂₃ :=
    stepBCTRun_iff_byteStepRelCT.mp (by dsimp only [st₂₂, st₂₃]; rfl)
  have hsteps₁ : ByteStepsCT .rv32imc .zkt mixedImg 0x1000#32 st₁₀ st₁₃ :=
    .step h1a (.step h1b (.step h1c (.refl (cfg := .rv32imc) st₁₃)))
  have hsteps₂ : ByteStepsCT .rv32imc .zkt mixedImg 0x1000#32 st₂₀ st₂₃ :=
    .step h2a (.step h2b (.step h2c (.refl (cfg := .rv32imc) st₂₃)))
  obtain ⟨n, hn₁, hn₂, hlock⟩ := byteStepsCT_lockstep_deltas hsteps₁ hsteps₂ rfl rfl
  have hn3 : ByteStepsCTN .rv32imc .zkt mixedImg 0x1000#32 3 st₁₀ st₁₃ :=
    .succ (by dsimp [mixedImg]; decide) h1a
      (.succ (by dsimp [mixedImg]; decide) h1b
        (.succ (by dsimp [mixedImg]; decide) h1c (.zero (cfg := .rv32imc) st₁₃)))
  obtain ⟨hnEq, _⟩ := byteStepsCTN_lockstep_deltas hn₁ hn3 rfl rfl
  have _hdet := byteStepsCTN_det hn₁ (hnEq ▸ hn3)
  refine ⟨st₁₃, st₂₃, n, hn₁, hn₂, hnEq, fun i hi => ?_⟩
  obtain ⟨s₁, s₂, hs₁, _, hs₂, _, _, _, hpc, _, hΔ⟩ := hlock i hi
  exact ⟨s₁, s₂, hs₁, hs₂, hpc, hΔ⟩

/-! ## 7. Formal Negative & Profile-Separation Theorems (`<= std3`, all `private`) -/

private abbrev singleProg (op : Operation) : Program := [.instr ⟨op⟩]

private abbrev divProg : Program := singleProg (.DIV .a0 .a0 .a1)
private abbrev mulProg : Program := singleProg (.MUL .a0 .a0 .a1)
private abbrev sllProg : Program := singleProg (.SLL .a0 .a0 .a1)

private theorem singleProg_exit_nil {op : Operation} [l : WellFormedLayout (singleProg op)] :
    (singleProg op).toExecutable.directivesAtAddress
      ((singleProg op).toExecutable.addrOf 1) = [] :=
  directivesAtAddress_addrOf_length (p := singleProg op) (by simp [singleProg]) (by
    unfold Kraken.Layout.size
    change 0 < l.size 0
    unfold Kraken.Layout.size
    exact l.instrSize_pos 0)

/-- **Negative Audit Theorem (`div_not_constant_time_zkt`, `<= std3`):**
`DIV a0, a0, a1` on secret operands is **provably NOT constant-time** under `.zkt` (for ANY
`WellFormedLayout`)! -/
private theorem div_not_constant_time_zkt [WellFormedLayout divProg] :
    ¬ IsConstantTimeAt (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .zkt
      divProg.toExecutable
      (fun _ => divProg.toExecutable.addrOf 1)
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, divProg.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ _ _ => True) := by
  intro hct
  have hrun : ∀ a b : BitVec 32,
      ∃ st', StepsCT .rv32im .zkt divProg.toExecutable
          ⟨⟨{ regs := { X10 := a, X11 := b } }, divProg.toExecutable.addrOf 0⟩, []⟩ st' ∧
        st'.ms.pc = divProg.toExecutable.addrOf 1 ∧
        st'.leak = [.execPc (divProg.toExecutable.addrOf 0), .varOp .div a b] := by
    intro a b
    refine eventually_ct_exists_steps (stepCT_at_instr .rv32im .zkt (p := divProg) (k := 0) rfl ?_)
    dsimp only [Instr.interp, Operation.interp, MachineData.setReg, RegFile.get, RegFile.set,
      Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
      List.nil_append]
    exact Eventually.done _ ⟨rfl, rfl⟩
  obtain ⟨st₁, hs₁, hpc₁, hl₁⟩ := hrun 10#32 3#32
  obtain ⟨st₂, hs₂, hpc₂, hl₂⟩ := hrun 10#32 5#32
  have hni := (hct.noninterference_operational_total (pub := ())
    (sec₁ := (10#32, 3#32)) (sec₂ := (10#32, 5#32)) trivial trivial []).2.2
  have hEq := hl₁.symm.trans ((hni st₁ st₂ hs₁ hpc₁ hs₂ hpc₂).1.trans hl₂)
  injection hEq with _ htl
  injection htl with hhd _
  injection hhd with _ _ h35
  exact absurd h35 (by decide)

/-- Under `.bao1x` (`divDiel = true`), `DIV a0, a0, a1` IS constant-time! -/
private theorem div_constant_time_bao1x [WellFormedLayout divProg] :
    IsConstantTimeAt (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .bao1x
      divProg.toExecutable
      (fun _ => divProg.toExecutable.addrOf 1)
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, divProg.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ _ _ => True) := by
  refine ⟨fun _ => [.execPc (divProg.toExecutable.addrOf 0)],
    HasPubLeakAt.of_nil (fun _ => singleProg_exit_nil) fun _ ⟨a, b⟩ _ => ?_⟩
  refine stepCT_at_instr .rv32im .bao1x (p := divProg) (k := 0) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, RegFile.get, RegFile.set,
    Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All, List.nil_append]
  exact Eventually.done _ ⟨rfl, trivial, rfl⟩

/-- **Profile Separation (`mul_not_constant_time_serialShiftEarlyOutMul` vs `mul_constant_time_zkt`,
`<= std3`):** `MUL a0, a0, a1` is NOT constant-time under `.serialShiftEarlyOutMul`, yet IS
constant-time under `.zkt` (and hence `.bao1x`). -/
private theorem mul_not_constant_time_serialShiftEarlyOutMul [WellFormedLayout mulProg] :
    ¬ IsConstantTimeAt (Pub := Unit) (Sec := BitVec 32 × BitVec 32)
      .rv32im .serialShiftEarlyOutMul mulProg.toExecutable
      (fun _ => mulProg.toExecutable.addrOf 1)
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, mulProg.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ _ _ => True) := by
  intro hct
  have hrun : ∀ a b : BitVec 32,
      ∃ st', StepsCT .rv32im .serialShiftEarlyOutMul mulProg.toExecutable
          ⟨⟨{ regs := { X10 := a, X11 := b } }, mulProg.toExecutable.addrOf 0⟩, []⟩ st' ∧
        st'.ms.pc = mulProg.toExecutable.addrOf 1 ∧
        st'.leak = [.execPc (mulProg.toExecutable.addrOf 0), .varOp .mul a b] := by
    intro a b
    refine eventually_ct_exists_steps
      (stepCT_at_instr .rv32im .serialShiftEarlyOutMul (p := mulProg) (k := 0) rfl ?_)
    dsimp only [Instr.interp, Operation.interp, MachineData.setReg, RegFile.get, RegFile.set,
      Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
      List.nil_append]
    exact Eventually.done _ ⟨rfl, rfl⟩
  obtain ⟨st₁, hs₁, hpc₁, hl₁⟩ := hrun 10#32 3#32
  obtain ⟨st₂, hs₂, hpc₂, hl₂⟩ := hrun 10#32 5#32
  have hni := (hct.noninterference_operational_total (pub := ())
    (sec₁ := (10#32, 3#32)) (sec₂ := (10#32, 5#32)) trivial trivial []).2.2
  have hEq := hl₁.symm.trans ((hni st₁ st₂ hs₁ hpc₁ hs₂ hpc₂).1.trans hl₂)
  injection hEq with _ htl
  injection htl with hhd _
  injection hhd with _ _ h35
  exact absurd h35 (by decide)

private theorem mul_constant_time_zkt [WellFormedLayout mulProg] :
    IsConstantTimeAt (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .zkt
      mulProg.toExecutable
      (fun _ => mulProg.toExecutable.addrOf 1)
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, mulProg.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ (a, b) ms' => ms'.data.regs.X10 = a * b) := by
  refine ⟨fun _ => [.execPc (mulProg.toExecutable.addrOf 0)],
    HasPubLeakAt.of_nil (fun _ => singleProg_exit_nil) fun _ ⟨a, b⟩ _ => ?_⟩
  refine stepCT_at .rv32im .zkt (p := mulProg) (k := 0) rfl ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
    RegFile.get, RegFile.set, Directive.leakEvents, Instr.leakEvents, Operation.leakEvents,
    Operation.ctClass, Kraken.Effects.All, List.nil_append]
  exact Eventually.done _ ⟨rfl, rfl, rfl⟩

/-- **Variable-Shift Profile Separation (`sll_not_constant_time_serialShiftEarlyOutMul` vs
`sll_constant_time_zkt`, `<= std3`).** -/
private theorem sll_not_constant_time_serialShiftEarlyOutMul [WellFormedLayout sllProg] :
    ¬ IsConstantTimeAt (Pub := Unit) (Sec := BitVec 32 × BitVec 32)
      .rv32im .serialShiftEarlyOutMul sllProg.toExecutable
      (fun _ => sllProg.toExecutable.addrOf 1)
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, sllProg.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ _ _ => True) := by
  intro hct
  have hrun : ∀ a b : BitVec 32,
      ∃ st', StepsCT .rv32im .serialShiftEarlyOutMul sllProg.toExecutable
          ⟨⟨{ regs := { X10 := a, X11 := b } }, sllProg.toExecutable.addrOf 0⟩, []⟩ st' ∧
        st'.ms.pc = sllProg.toExecutable.addrOf 1 ∧
        st'.leak = [.execPc (sllProg.toExecutable.addrOf 0), .varShift .sll (b.toNat % 32)] := by
    intro a b
    refine eventually_ct_exists_steps
      (stepCT_at_instr .rv32im .serialShiftEarlyOutMul (p := sllProg) (k := 0) rfl ?_)
    dsimp only [Instr.interp, Operation.interp, MachineData.setReg, RegFile.get, RegFile.set,
      Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
      List.nil_append]
    exact Eventually.done _ ⟨rfl, rfl⟩
  obtain ⟨st₁, hs₁, hpc₁, hl₁⟩ := hrun 10#32 3#32
  obtain ⟨st₂, hs₂, hpc₂, hl₂⟩ := hrun 10#32 5#32
  have hni := (hct.noninterference_operational_total (pub := ())
    (sec₁ := (10#32, 3#32)) (sec₂ := (10#32, 5#32)) trivial trivial []).2.2
  have hEq := hl₁.symm.trans ((hni st₁ st₂ hs₁ hpc₁ hs₂ hpc₂).1.trans hl₂)
  injection hEq with _ htl
  injection htl with hhd _
  injection hhd with _ h35
  exact absurd h35 (by decide)

private theorem sll_constant_time_zkt [WellFormedLayout sllProg] :
    IsConstantTimeAt (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .zkt
      sllProg.toExecutable
      (fun _ => sllProg.toExecutable.addrOf 1)
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, sllProg.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ (a, b) ms' => ms'.data.regs.X10 = a <<< (b.toNat % 32)) := by
  refine ⟨fun _ => [.execPc (sllProg.toExecutable.addrOf 0)],
    HasPubLeakAt.of_nil (fun _ => singleProg_exit_nil) fun _ ⟨a, b⟩ _ => ?_⟩
  refine stepCT_at_instr .rv32im .zkt (p := sllProg) (k := 0) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, RegFile.get, RegFile.set,
    Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All, List.nil_append]
  exact Eventually.done _ ⟨rfl, rfl, rfl⟩

/-- Exercises directive-level combinators (`IsConstantTimeAt.of_refines`, `.mono_config`,
`.to_functional`, `.noninterference`, `stepCTRun_sound`, `stepRelCT_det`,
`stepRelCT_leak_determines_nextPc`, `Eventually.stepCT_mono_of_zeroSizePrefix`,
`LeakTrace.project_idemp`, `LeakTrace.project_project_of_refines`, `CtProfile.refines_refl`,
`CtProfile.refines_trans`, `zkt_op_leak_spec`, and semantic adequacy lemmas). -/
private theorem test_ct_combinators_and_adequacy [WellFormedLayout mulProg] :
    IsConstantTimeAt (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32imc .bao1x
      mulProg.toExecutable
      (fun _ => mulProg.toExecutable.addrOf 1)
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, mulProg.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ (a, b) ms' => ms'.data.regs.X10 = a * b) := by
  have _href := CtProfile.refines_trans
    (CtProfile.refines_refl .serialShiftEarlyOutMul)
    (CtProfile.refines_trans
      CtProfile.serialShiftEarlyOutMul_refines_zkt CtProfile.zkt_refines_bao1x)
  have _hidemp := LeakTrace.project_idemp (w := 32) .zkt [.execPc 0x10000]
  have _hproj := LeakTrace.project_project_of_refines (w := 32)
    CtProfile.serialShiftEarlyOutMul_refines_zkt [.execPc 0x10000]
  have _hrunSound := @stepCTRun_sound .rv32im .zkt mulProg.toExecutable
  have _hdet := @stepRelCT_det .rv32im .zkt mulProg.toExecutable
  have _hnextPc := @stepRelCT_leak_determines_nextPc .rv32im .zkt mulProg _ 0 _ rfl
  have _hmonoZero := @Eventually.stepCT_mono_of_zeroSizePrefix .rv32im .zkt mulProg mulProg _ _
  letI : Labels := ⟨fun _ => none⟩
  have _hspec := zkt_op_leak_spec .rv32im (.MUL .a0 .a0 .a1) ⟨0x10000, 0x10004⟩ {}
  have _hbr := Operation.interp_branch_agrees_with_isTaken .rv32im (.BEQ .a0 .a1 (.int64 8))
    rfl ⟨0x10000, 0x10004⟩ {} (fun d => .done ⟨d, 0x10004⟩) (fun a d => .done ⟨d, a⟩)
  have _hbrL :=
    Operation.interp_branch_agrees_with_leakEvents .rv32im .zkt (.BEQ .a0 .a1 (.int64 8))
    rfl ⟨0x10000, 0x10004⟩ {} (fun d => .done ⟨d, 0x10004⟩) (fun a d => .done ⟨d, a⟩)
  have _hld := Operation.interp_load_agrees_with_leakEvents .rv32im .zkt
    (.LW .a0 { base := .a1, offset := 0 }) rfl rfl ⟨0x10000, 0x10004⟩ {}
    (fun d => .done ⟨d, 0x10004⟩) (fun a d => .done ⟨d, a⟩)
  have _hst := Operation.interp_store_agrees_with_leakEvents .rv32im .zkt
    (.SW .a0 { base := .a1, offset := 0 }) rfl rfl ⟨0x10000, 0x10004⟩ {}
    (fun d => .done ⟨d, 0x10004⟩) (fun a d => .done ⟨d, a⟩)
  have _hjl := Operation.interp_jalr_agrees_with_leakEvents .rv32im .zkt .ra .a0 0
    ⟨0x10000, 0x10004⟩ {} (fun d => .done ⟨d, 0x10004⟩) (fun a d => .done ⟨d, a⟩)
  have _haddr := Operation.leakEvents_determines_addr .rv32im .zkt
    (.LW .a0 { base := .a1, offset := 0 }) ⟨0x10000, 0x10004⟩ {} {} rfl
  have _hfn := mul_constant_time_zkt.to_functional (pub := ()) (sec := (2#32, 3#32)) trivial
  have _hni := mul_constant_time_zkt.noninterference (pub := ())
    (sec₁ := (2#32, 3#32)) (sec₂ := (4#32, 5#32)) trivial trivial
  have hbao := mul_constant_time_zkt.of_refines CtProfile.zkt_refines_bao1x
  have hsub : Config.rv32im.SubConfig .rv32imc :=
    ⟨rfl, id, fun hc => Bool.noConfusion hc, id, id,
      fun hp => PrivMode.noConfusion hp, id, id, id, id, id, id, id⟩
  exact IsConstantTimeAt.mono_config hsub hbao

/-! ## 8. Generic `ct.pdf` Theory Tests: `AdmitsLeakTransformRel.preserves_ct` & `corollary_5_4` -/

private abbrev addiProg : Program := singleProg (.ADDI .a0 .a0 1)

/-- Exercises `AdmitsLeakTransformRel.preserves_ct`, `AdmitsLeakTransformRel.comp`,
`AdmitsOracleTransform.of_leakTransform`, `AdmitsOracleTransform.comp`, and
`AdmitsOracleTransform.preserves_oracle_ct` on BOTH profile refinements:
`.serialShiftEarlyOutMul → .zkt` and `.zkt → .bao1x` (directive-level & byte-level)! -/
private theorem test_admitsLeakTransform_preserves_ct [WellFormedLayout addiProg] :
    let exe := addiProg.toExecutable
    let mk : Unit → BitVec 32 → MachineState 32 :=
      fun _ a => ⟨{ regs := { X10 := a } }, exe.addrOf 0⟩
    (∃ γ : Unit → LeakTrace 32 → LeakTrace 32, ∀ (pub : Unit) (sec : BitVec 32),
      Eventually (stepCT .rv32im .zkt exe)
        (fun st' => (∃ s', s' = st'.ms ∧ s'.pc = exe.addrOf 1) ∧
          st'.leak = γ pub [.execPc (exe.addrOf 0)])
        ⟨mk pub sec, []⟩) ∧
    (∃ γ : Unit → LeakTrace 32 → LeakTrace 32, ∀ (pub : Unit) (sec : BitVec 32),
      Eventually (stepCT .rv32im .bao1x exe)
        (fun st' => (∃ s', s' = st'.ms ∧ s'.pc = exe.addrOf 1) ∧
          st'.leak = γ pub [.execPc (exe.addrOf 0)])
        ⟨mk pub sec, []⟩) ∧
    (∃ γ : Unit → LeakTrace 32 → LeakTrace 32, ∀ (pub : Unit) (sec : BitVec 32),
      Eventually (stepCT .rv32im .bao1x exe)
        (fun st' =>
          (∃ s', (∃ s₂, s' = s₂ ∧ s₂ = st'.ms) ∧ s'.pc = exe.addrOf 1) ∧
            st'.leak = γ pub [.execPc (exe.addrOf 0)])
        ⟨mk pub sec, []⟩) := by
  intro exe mk
  have hMono : ∀ (prof : CtProfile) (ms : MachineState 32)
      (P Q : MachineState 32 → LeakTrace 32 → Prop),
      (∀ s' k, P s' k → Q s' k) →
      Eventually (stepCT .rv32im prof exe) (fun st => P st.ms st.leak) ⟨ms, []⟩ →
      Eventually (stepCT .rv32im prof exe) (fun st => Q st.ms st.leak) ⟨ms, []⟩ :=
    fun _ _ _ _ hPQ h => eventually_weaken _ _ _ _ (fun st hp => hPQ st.ms st.leak hp) h
  have hSrc : ∀ (pub : Unit) (sec : BitVec 32), True →
      Eventually (stepCT .rv32im .serialShiftEarlyOutMul exe)
        (fun st' => st'.ms.pc = exe.addrOf 1 ∧ st'.leak = [.execPc (exe.addrOf 0)])
        ⟨mk pub sec, []⟩ := by
    intro _ a _
    refine stepCT_at_instr .rv32im .serialShiftEarlyOutMul (p := addiProg) (k := 0) rfl ?_
    dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
      RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
      Kraken.Effects.All, List.nil_append]
    exact Eventually.done _ ⟨rfl, rfl⟩
  have hT1 := profile_refines_admitsLeakTransform (Pub := Unit) .rv32im
    CtProfile.serialShiftEarlyOutMul_refines_zkt exe
  have hT2 := profile_refines_admitsLeakTransform (Pub := Unit) .rv32im
    CtProfile.zkt_refines_bao1x exe
  have hT12 := AdmitsLeakTransformRel.comp (hMono .bao1x) hT1 hT2
  -- Exercise AdmitsOracleTransform.of_leakTransform, .comp, and .preserves_oracle_ct
  have hOT1 := AdmitsOracleTransform.of_leakTransform hT1
  have hOT2 := AdmitsOracleTransform.of_leakTransform hT2
  have _hOT12 := AdmitsOracleTransform.comp (fun _ => hMono .bao1x) hOT1 hOT2
  have _hOCT := AdmitsOracleTransform.preserves_oracle_ct (fun _ => hMono .zkt) hOT1
    (mkSrc := mk) (mkTgt := mk) (valid := fun _ _ => True)
    (srcPost := fun _ _ s' => s'.pc = exe.addrOf 1)
    (fH := fun _ _ => some [.execPc (exe.addrOf 0)])
    (fun _ _ _ => rfl) (fun pub sec _ hv =>
      eventually_weaken _ _ _ _ (fun _ ⟨h1, h2⟩ => ⟨h1, congrArg some h2.symm⟩) (hSrc pub sec hv))
  -- Also exercise byte_profile_refines_admitsLeakTransform on both refinements
  have _hBT1 := byte_profile_refines_admitsLeakTransform (Pub := Unit) .rv32im
    CtProfile.serialShiftEarlyOutMul_refines_zkt mixedImg 0x1000#32
  have _hBT2 := byte_profile_refines_admitsLeakTransform (Pub := Unit) .rv32im
    CtProfile.zkt_refines_bao1x mixedImg 0x1000#32
  -- 1. serialShiftEarlyOutMul → zkt via AdmitsLeakTransformRel.preserves_ct
  obtain ⟨γ₁, hγ₁⟩ := AdmitsLeakTransformRel.preserves_ct (hMono .zkt) hT1
    (mkSrc := mk) (mkTgt := mk) (valid := fun _ _ => True)
    (srcPost := fun _ _ s' => s'.pc = exe.addrOf 1) (pubLeak := fun _ => [.execPc (exe.addrOf 0)])
    (fun _ _ _ => rfl) hSrc
  -- 2. zkt → bao1x via AdmitsLeakTransformRel.preserves_ct
  have hZktSrc : ∀ (pub : Unit) (sec : BitVec 32), True →
      Eventually (stepCT .rv32im .zkt exe)
        (fun st' => st'.ms.pc = exe.addrOf 1 ∧ st'.leak = γ₁ pub [.execPc (exe.addrOf 0)])
        ⟨mk pub sec, []⟩ := by
    intro pub sec hv
    refine eventually_weaken _ _ _ _ ?_ (hγ₁ pub sec hv)
    rintro st' ⟨⟨s', rfl, hpc⟩, hl⟩
    exact ⟨hpc, hl⟩
  obtain ⟨γ₂, hγ₂⟩ := AdmitsLeakTransformRel.preserves_ct (hMono .bao1x) hT2
    (mkSrc := mk) (mkTgt := mk) (valid := fun _ _ => True)
    (srcPost := fun _ _ s' => s'.pc = exe.addrOf 1)
    (pubLeak := fun pub => γ₁ pub [.execPc (exe.addrOf 0)])
    (fun _ _ _ => rfl) hZktSrc
  -- 3. Composed serialShiftEarlyOutMul → bao1x via AdmitsLeakTransformRel.comp + preserves_ct
  obtain ⟨γ₁₂, hγ₁₂⟩ := AdmitsLeakTransformRel.preserves_ct (hMono .bao1x) hT12
    (mkSrc := mk) (mkTgt := mk) (valid := fun _ _ => True)
    (srcPost := fun _ _ s' => s'.pc = exe.addrOf 1) (pubLeak := fun _ => [.execPc (exe.addrOf 0)])
    (fun _ _ _ => ⟨_, rfl, rfl⟩) hSrc
  exact ⟨⟨γ₁, fun pub sec => hγ₁ pub sec trivial⟩,
    ⟨fun pub k => γ₂ pub (γ₁ pub k), fun pub sec => hγ₂ pub sec trivial⟩,
    ⟨γ₁₂, fun pub sec => hγ₁₂ pub sec trivial⟩⟩

/-! ### `ct.pdf` Appendix C.5 Predictor Execution + `Predicts` + `corollary_5_4` (`stack_swap`) -/

private def stackSwapPredictor : Theory.Predictor (BitVec 32) (BitVec 32)
  | [] => .compNonDet
  | [.compNonDet x] => .leak x
  | [.compNonDet x, .leak _] => .leak (x + 4#32)
  | [.compNonDet x, .leak _, .leak _] => .leak x
  | [.compNonDet x, .leak _, .leak _, .leak _] => .leak (x + 4#32)
  | _ => .end_

#guard
  let A : Theory.Oracle (BitVec 32) (BitVec 32) := fun _ => 0x8000#32
  Theory.runPredictorFuel stackSwapPredictor A 10 [] ==
    some [.compNonDet 0x8000#32, .leak 0x8000#32, .leak 0x8004#32,
      .leak 0x8000#32, .leak 0x8004#32]

/-- Concrete 5-step `Theory.StepKind` automaton modeling `stack_swap` (`ct.pdf` Appendix C.5):
compiler-resolved stack allocation chooses `x : BitVec 32`, followed by 4 memory-address leaks
`x`, `x + 4`, `x`, `x + 4`. -/
private def stackSwapStep : Option (Nat × BitVec 32) →
    Theory.StepKind (Option (Nat × BitVec 32)) (BitVec 32) (BitVec 32)
  | none => .compChoice (fun x s' => s' = some (0, x))
  | some (0, x) => .leakStep x (fun s' => s' = some (1, x))
  | some (1, x) => .leakStep (x + 4#32) (fun s' => s' = some (2, x))
  | some (2, x) => .leakStep x (fun s' => s' = some (3, x))
  | some (3, x) => .leakStep (x + 4#32) (fun s' => s' = some (4, x))
  | some (_, _) => .done

private theorem stackSwap_predicts (x : BitVec 32) :
    Theory.Predicts stackSwapPredictor
      [.compNonDet x, .leak x, .leak (x + 4#32), .leak x, .leak (x + 4#32)] := by
  refine ⟨?_, ?_, rfl⟩
  · intro k₁ e k₂ h
    cases k₁ with
    | nil => cases h
    | cons a k₁ =>
      injection h with ha h1
      subst ha
      cases k₁ with
      | nil => injection h1 with he _; injection he with hEq; subst hEq; rfl
      | cons b k₁ =>
        injection h1 with hb h2
        subst hb
        cases k₁ with
        | nil => injection h2 with he _; injection he with hEq; subst hEq; rfl
        | cons c k₁ =>
          injection h2 with hc h3
          subst hc
          cases k₁ with
          | nil => injection h3 with he _; injection he with hEq; subst hEq; rfl
          | cons d k₁ =>
            injection h3 with hd h4
            subst hd
            cases k₁ with
            | nil => injection h4 with he _; injection he with hEq; subst hEq; rfl
            | cons _ _ =>
              have hlen := congrArg List.length h4
              simp at hlen
  · intro k₁ y k₂ h
    cases k₁ with
    | nil => rfl
    | cons _ k₁ =>
      injection h with _ h1
      cases k₁ with
      | nil => cases h1
      | cons _ k₁ =>
        injection h1 with _ h2
        cases k₁ with
        | nil => cases h2
        | cons _ k₁ =>
          injection h2 with _ h3
          cases k₁ with
          | nil => cases h3
          | cons _ k₁ =>
            injection h3 with _ h4
            cases k₁ with
            | nil => cases h4
            | cons _ _ =>
              have hlen := congrArg List.length h4
              simp at hlen

/-- Exercises `Predicts`, `EvalNondet`, `corollary_5_4`, `theorem_4_3`, and `corollary_B_2`
end-to-end on `stackSwapPredictor`: predictor CT ⇒ oracle-star CT ⇒ oracle-determinized CT! -/
private theorem test_stackSwap_corollary_5_4 :
    (∀ A : Theory.Oracle (BitVec 32) (BitVec 32),
      Theory.EvalOracleStar stackSwapStep A
        (fun _ k' => Theory.predictorToOracleFn stackSwapPredictor A = some k') none []) ∧
    (∀ A : Theory.Oracle (BitVec 32) (BitVec 32),
      Theory.EvalOracle stackSwapStep A
        (fun _ k' => Theory.predictorToOracleFn stackSwapPredictor A = some k') none []) := by
  have hpred : Theory.EvalNondet stackSwapStep
      (fun _ k' => Theory.Predicts stackSwapPredictor k') none [] := by
    refine .choice (by rfl) fun x s' hs => ?_
    subst hs
    refine .leak (by rfl) fun s' hs => ?_
    subst hs
    refine .leak (by rfl) fun s' hs => ?_
    subst hs
    refine .leak (by rfl) fun s' hs => ?_
    subst hs
    refine .leak (by rfl) fun s' hs => ?_
    subst hs
    exact .done (by rfl) (stackSwap_predicts x)
  have _hB2 := (Theory.corollary_B_2 stackSwapStep
    (fun _ k' => Theory.Predicts stackSwapPredictor k') none).mpr hpred
  have hstar := (Theory.corollary_5_4 stackSwapStep (fun _ => stackSwapPredictor) none).mp hpred
  have horacle := (Theory.theorem_4_3 stackSwapStep
    (fun A _ k' => Theory.predictorToOracleFn stackSwapPredictor A = some k') none).mpr hstar
  exact ⟨hstar, horacle⟩

/-! ## 9. Axiom Hygiene Audit (`<= std3`) -/

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.div_not_constant_time_zkt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms div_not_constant_time_zkt

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.div_constant_time_bao1x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms div_constant_time_bao1x

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.mul_not_constant_time_serialShiftEarlyOutMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mul_not_constant_time_serialShiftEarlyOutMul

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.mul_constant_time_zkt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mul_constant_time_zkt

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.sll_not_constant_time_serialShiftEarlyOutMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sll_not_constant_time_serialShiftEarlyOutMul

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.sll_constant_time_zkt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sll_constant_time_zkt

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.test_stepBCTRun_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_stepBCTRun_sound

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.test_byteStepsCT_lockstep_deltas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_byteStepsCT_lockstep_deltas

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.test_admitsLeakTransform_preserves_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_admitsLeakTransform_preserves_ct

/-- info: '_private.Kraken.RISCV.CTTests.0.Kraken.RISCV.CT.test_stackSwap_corollary_5_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms test_stackSwap_corollary_5_4

end Kraken.RISCV.CT
