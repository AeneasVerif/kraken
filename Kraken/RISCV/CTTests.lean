module

public import Kraken.RISCV.CT
meta import Kraken.RISCV.CT
import Kraken.RISCV.CTByteSem
meta import Kraken.RISCV.CTByteSem

/-!
# Exhaustive Constant-Time Semantics Tests (`Kraken.RISCV.CTTests`)

Covers RV32IM / RV32IMC / RV64IM across both `.zkt` and `.noZkt` profiles:
1. All 35 official `Zkt` instructions produce identical leakage traces across distinct secrets.
2. All 8 `DIV`/`REM`/`*W` instructions DO leak distinct operands under `.zkt` (plus formal theorem
   `div_not_constant_time_zkt`).
3. `MUL*` and variable shifts (`SLL*`/`SRL*`/`SRA*`) leak under `.noZkt` (`mul_not_ct_noZkt`,
   `sll_not_ct_noZkt`) and do NOT leak under `.zkt` (`mul_ct_zkt`, `sll_ct_zkt`).
4. `LOAD`/`STORE` leak `(addr, mw)` and NOT loaded/stored data values.
5. Conditional branches leak `taken : Bool` only (taken vs not-taken differs; same taken decision
   with distinct operands produces identical traces).
6. `JAL` emits `[.jump]`, `JALR` leaks masked target `(rs1 + offset) & ~1`, `FENCE`/`FENCE_I`
   emit structural events.
7. Byte-level `stepBCTRun` / `evalBCT`: RV32C compressed instructions emit `.fetch pc 2` vs 32-bit
   instructions emitting `.fetch pc 4`.
8. Generic `ct.pdf` §5 predictor execution test (`stack_swap` from Appendix C.5).
-/

set_option autoImplicit false

namespace Kraken.RISCV.CTTests

open Kraken (Labels)

@[instance_reducible] private def emptyLabels : Labels := ⟨fun _ => none⟩

private def leakOf (cfg : Config) (prof : CtProfile) (op : Operation)
    (s : MachineData cfg.bits) (p : Std.Rco Int64 := ⟨0x10000, 0x10004⟩) :
    LeakTrace cfg.bits :=
  letI := emptyLabels
  op.leakEvents cfg prof p s

private def runSingleOp (cfg : Config) (prof : CtProfile) (op : Operation)
    (data : MachineData cfg.bits) : Option (LeakTrace cfg.bits) :=
  let prog : Program := [.instr ⟨op⟩]
  let exe := Program.fakeLayout prog 0x10000
  match exe.stepCTRun cfg prof ⟨⟨data, 0x10000⟩, []⟩ with
  | .ok st' => some st'.leak
  | .error _ => none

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

-- Every RV64 Zkt instruction (including all 10 `*W` + `MULW`) emits identical trace across secrets
#guard (zktOpsRV32 ++ zktOpsRV64W).all fun op =>
  let s1 := state64 0x0123456789abcdef#64 0x0000000000000007#64
  let s2 := state64 0xfedcba9876543210#64 0x000000000000002d#64
  runSingleOp .rv64im .zkt op s1 == some [.execPc 0x10000] &&
  runSingleOp .rv64im .zkt op s1 == runSingleOp .rv64im .zkt op s2

/-! ## 2. Non-Zkt `DIV`/`REM` Instructions Leak Operands Under Both `.zkt` and `.noZkt` -/

private def divOpsXLEN : List Operation := [
  .DIV .a3 .a0 .a1, .DIVU .a3 .a0 .a1, .REM .a3 .a0 .a1, .REMU .a3 .a0 .a1
]

private def divOpsRV64W : List Operation := [
  .DIVW .a3 .a0 .a1, .DIVUW .a3 .a0 .a1, .REMW .a3 .a0 .a1, .REMUW .a3 .a0 .a1
]

#guard divOpsXLEN.all (fun op => !op.isZktDataIndep)
#guard divOpsRV64W.all (fun op => !op.isZktDataIndep)

-- Distinct operands produce DISTINCT traces for all 4 XLEN div/rem ops on RV32 & RV64
#guard divOpsXLEN.all fun op =>
  let s1 := state32 100#32 7#32
  let s2 := state32 100#32 9#32
  runSingleOp .rv32im .zkt op s1 != runSingleOp .rv32im .zkt op s2 &&
  runSingleOp .rv32im .noZkt op s1 == runSingleOp .rv32im .zkt op s1

#guard divOpsXLEN.all fun op =>
  let s1 := state64 100#64 7#64
  let s2 := state64 200#64 7#64
  runSingleOp .rv64im .zkt op s1 != runSingleOp .rv64im .zkt op s2

-- RV64 `*W` div/rem ops leak low 32-bit architectural operands (upper 32 bits ignored!)
#guard divOpsRV64W.all fun op =>
  let s1 := state64 0x0000000000000064#64 0x0000000000000007#64
  let s2 := state64 0x0000000000000064#64 0x0000000000000009#64
  let s3 := state64 0xdeadbeef00000064#64 0xcafebabe00000007#64
  runSingleOp .rv64im .zkt op s1 != runSingleOp .rv64im .zkt op s2 &&
  runSingleOp .rv64im .zkt op s1 == runSingleOp .rv64im .zkt op s3

/-! ## 3. `.noZkt` vs `.zkt`: `MUL*` and Variable Shifts Leak Only Under `.noZkt` -/

private def zktOnlyOps32 : List Operation := [
  .MUL .a3 .a0 .a1, .MULH .a3 .a0 .a1, .MULHSU .a3 .a0 .a1, .MULHU .a3 .a0 .a1,
  .SLL .a3 .a0 .a1, .SRL .a3 .a0 .a1, .SRA .a3 .a0 .a1
]

private def zktOnlyOps64W : List Operation := [
  .MULW .a3 .a0 .a1, .SLLW .a3 .a0 .a1, .SRLW .a3 .a0 .a1, .SRAW .a3 .a0 .a1
]

-- Under `.noZkt`, distinct `rs2` produces distinct traces; under `.zkt`, identical traces!
#guard zktOnlyOps32.all fun op =>
  let s1 := state32 0x1234#32 3#32
  let s2 := state32 0x1234#32 11#32
  runSingleOp .rv32im .noZkt op s1 != runSingleOp .rv32im .noZkt op s2 &&
  runSingleOp .rv32im .zkt op s1 == runSingleOp .rv32im .zkt op s2

#guard zktOnlyOps64W.all fun op =>
  let s1 := state64 0x1234#64 3#64
  let s2 := state64 0x1234#64 11#64
  runSingleOp .rv64im .noZkt op s1 != runSingleOp .rv64im .noZkt op s2 &&
  runSingleOp .rv64im .zkt op s1 == runSingleOp .rv64im .zkt op s2

-- Under `.noZkt`, variable shift `SLL` leaks shift amount `rs2 % 32` only (NOT `rs1`!)
#guard
  let s1 := state32 0x11111111#32 5#32
  let s2 := state32 0x99999999#32 5#32
  runSingleOp .rv32im .noZkt (.SLL .a3 .a0 .a1) s1 ==
    runSingleOp .rv32im .noZkt (.SLL .a3 .a0 .a1) s2

/-! ## 4. Memory Loads & Stores: Address + Width Only (Never Loaded or Stored Data) -/

-- Same address, distinct loaded data values -> IDENTICAL trace
#guard
  let s1 := state32 0#32 0#32 0x11223344 0x2000#32
  let s2 := state32 0#32 0#32 0x55667788 0x2000#32
  runSingleOp .rv32im .zkt (.LW .a3 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .load 0x2000#32 .W32] &&
  runSingleOp .rv32im .zkt (.LW .a3 { base := .a2, offset := 0 }) s1 ==
    runSingleOp .rv32im .zkt (.LW .a3 { base := .a2, offset := 0 }) s2

-- Distinct load addresses -> DISTINCT traces
#guard
  let s1 := state32 0#32 0#32 0x11223344 0x2000#32
  let s2 := state32 0#32 0#32 0x11223344 0x2004#32
  runSingleOp .rv32im .zkt (.LW .a3 { base := .a2, offset := 0 }) s1 !=
    runSingleOp .rv32im .zkt (.LW .a3 { base := .a2, offset := 0 }) s2

-- Same address, distinct stored data values -> IDENTICAL trace
#guard
  let s1 := state32 0xaaaaaaaa#32 0#32 0 0x2000#32
  let s2 := state32 0xbbbbbbbb#32 0#32 0 0x2000#32
  runSingleOp .rv32im .zkt (.SW .a0 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .store 0x2000#32 .W32] &&
  runSingleOp .rv32im .zkt (.SW .a0 { base := .a2, offset := 0 }) s1 ==
    runSingleOp .rv32im .zkt (.SW .a0 { base := .a2, offset := 0 }) s2

-- Distinct store addresses -> DISTINCT traces
#guard
  let s1 := state32 0xaaaaaaaa#32 0#32 0 0x2000#32
  let s2 := state32 0xaaaaaaaa#32 0#32 0 0x2004#32
  runSingleOp .rv32im .zkt (.SW .a0 { base := .a2, offset := 0 }) s1 !=
    runSingleOp .rv32im .zkt (.SW .a0 { base := .a2, offset := 0 }) s2

-- RV64 LD / SD widths
#guard
  let s1 := state64 0x123#64 0#64 0x111 0x2000#64
  let s2 := state64 0x456#64 0#64 0x222 0x2000#64
  runSingleOp .rv64im .zkt (.LD .a3 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .load 0x2000#64 .W64] &&
  runSingleOp .rv64im .zkt (.LD .a3 { base := .a2, offset := 0 }) s1 ==
    runSingleOp .rv64im .zkt (.LD .a3 { base := .a2, offset := 0 }) s2 &&
  runSingleOp .rv64im .zkt (.SD .a0 { base := .a2, offset := 0 }) s1 ==
    some [.execPc 0x10000, .store 0x2000#64 .W64] &&
  runSingleOp .rv64im .zkt (.SD .a0 { base := .a2, offset := 0 }) s1 ==
    runSingleOp .rv64im .zkt (.SD .a0 { base := .a2, offset := 0 }) s2

/-! ## 5. Control Flow & Ordering: Branches, `JAL`, `JALR`, `FENCE`, `FENCE_I` -/

-- BEQ: taken vs not-taken differs; same decision with distinct operands is identical
#guard
  let sEq1 := state32 7#32 7#32
  let sEq2 := state32 99#32 99#32
  let sNeq := state32 7#32 8#32
  runSingleOp .rv32im .zkt (.BEQ .a0 .a1 (.int64 8)) sEq1 ==
    some [.execPc 0x10000, .branch true] &&
  runSingleOp .rv32im .zkt (.BEQ .a0 .a1 (.int64 8)) sEq1 ==
    runSingleOp .rv32im .zkt (.BEQ .a0 .a1 (.int64 8)) sEq2 &&
  runSingleOp .rv32im .zkt (.BEQ .a0 .a1 (.int64 8)) sEq1 !=
    runSingleOp .rv32im .zkt (.BEQ .a0 .a1 (.int64 8)) sNeq

-- BLT signed comparison
#guard
  let sLt1 := state32 0xffffffff#32 1#32 -- -1 < 1 (signed)
  let sLt2 := state32 0xffffff00#32 5#32 -- -256 < 5 (signed)
  let sGe := state32 5#32 1#32
  runSingleOp .rv32im .zkt (.BLT .a0 .a1 (.int64 8)) sLt1 ==
    some [.execPc 0x10000, .branch true] &&
  runSingleOp .rv32im .zkt (.BLT .a0 .a1 (.int64 8)) sLt1 ==
    runSingleOp .rv32im .zkt (.BLT .a0 .a1 (.int64 8)) sLt2 &&
  runSingleOp .rv32im .zkt (.BLT .a0 .a1 (.int64 8)) sGe ==
    some [.execPc 0x10000, .branch false]

-- JAL emits structural `.jump`; JALR leaks masked target `(rs1 + off) & ~1`
#guard
  let s := state32 0x2005#32 0#32
  runSingleOp .rv32im .zkt (.JAL .ra (.int64 16)) s ==
    some [.execPc 0x10000, .jump] &&
  runSingleOp .rv32im .zkt (.JALR .x0 .a0 0) s ==
    some [.execPc 0x10000, .jalr 0x2004#32]

-- FENCE and FENCE_I emit structural events independent of register state
#guard
  let s1 := state32 1#32 2#32
  let s2 := state32 3#32 4#32
  runSingleOp .rv32im .zkt (.FENCE 0xF#4 0xF#4) s1 == some [.execPc 0x10000, .fence] &&
  runSingleOp .rv32im .zkt (.FENCE 0xF#4 0xF#4) s1 ==
    runSingleOp .rv32im .zkt (.FENCE 0xF#4 0xF#4) s2 &&
  runSingleOp .rv32im .zkt .FENCE_I s1 == some [.execPc 0x10000, .fenceI]

/-! ## 6. Byte-Level `stepBCTRun` / `evalBCT`: RV32C Compressed (width 2) vs 32-Bit (width 4) -/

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

/-! ## 7. Formal Negative & Profile-Separation Theorems (`<= std3`) -/

@[expose] public section

def singleExe (op : Operation) : Executable :=
  { startAddr := 0x10000, program := [{ directive := .instr ⟨op⟩, size := 4 }] }

def divExe : Executable := singleExe (.DIV .a0 .a0 .a1)
def mulExe : Executable := singleExe (.MUL .a0 .a0 .a1)
def sllExe : Executable := singleExe (.SLL .a0 .a0 .a1)

private theorem singleExe_withAddresses (op : Operation) :
    (singleExe op).withAddresses =
      [{ directive := .instr ⟨op⟩, size := 4, addr := 0x10000 }] := by
  unfold singleExe
  rw [Kraken.Executable.withAddresses]
  dsimp only
  rw [Kraken.Executable.withAddresses]

private theorem singleExe_dirs_start (op : Operation) :
    (singleExe op).directivesAtAddress 0x10000 = [{ directive := .instr ⟨op⟩, size := 4 }] := by
  unfold Kraken.Executable.directivesAtAddress
  rw [singleExe_withAddresses]
  simp [List.dropWhile]

private theorem singleExe_dirs_end (op : Operation) :
    (singleExe op).directivesAtAddress 0x10004 = [] := by
  unfold Kraken.Executable.directivesAtAddress
  rw [singleExe_withAddresses]
  simp [List.dropWhile]

private theorem singleExe_step_stutter (prof : CtProfile) (op : Operation)
    (ms' : MachineState 32) (k' : LeakTrace 32) (Q : MachineStateCT 32 → Prop)
    (hpc' : ms'.pc = 0x10004)
    (h : stepCT .rv32im prof (singleExe op) ⟨ms', k'⟩ Q) :
    Q ⟨ms', k'⟩ := by
  rcases ms' with ⟨d', pc'⟩
  dsimp only at hpc'
  subst hpc'
  unfold stepCT at h
  dsimp only at h
  rw [singleExe_dirs_end] at h
  exact h

private theorem singleExe_trace_eq (prof : CtProfile) (op : Operation)
    (a b : BitVec 32) {L : LeakTrace 32}
    (hev : Eventually (stepCT .rv32im prof (singleExe op))
      (fun st' => st'.ms.pc = 0x10004 ∧ st'.leak = L)
      ⟨⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩, []⟩)
    (hstep_ok : ∀ Q, stepCT .rv32im prof (singleExe op)
      ⟨⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩, []⟩ Q →
      ∃ ms', ms'.pc = 0x10004 ∧
        Q ⟨ms', .execPc 0x10000 ::
          @Operation.leakEvents (singleExe op).labels .rv32im prof op
            ⟨0x10000, 0x10004⟩ { regs := { X10 := a, X11 := b } }⟩) :
    L = .execPc 0x10000 ::
      @Operation.leakEvents (singleExe op).labels .rv32im prof op
        ⟨0x10000, 0x10004⟩ { regs := { X10 := a, X11 := b } } := by
  cases hev with
  | done _ hp =>
    have hpc : (0x10000 : Int64) = 0x10004 := hp.1
    exact absurd hpc (by decide)
  | step _ mid_p hstep hcont =>
    obtain ⟨ms', hpc', hmid⟩ := hstep_ok mid_p hstep
    have hev2 := hcont ⟨ms', _⟩ hmid
    clear hstep hcont hmid hstep_ok
    generalize hst :
      (⟨ms', .execPc 0x10000 ::
        @Operation.leakEvents (singleExe op).labels .rv32im prof op
          ⟨0x10000, 0x10004⟩ { regs := { X10 := a, X11 := b } }⟩ : MachineStateCT 32) = st at hev2
    induction hev2 with
    | done st hp =>
      cases hst
      exact hp.2.symm
    | step st mid₂ hs₂ _ ih =>
      cases hst
      exact ih _ (singleExe_step_stutter prof op ms' _ mid₂ hpc' hs₂) rfl

/-- **Negative Audit Theorem (`div_not_constant_time_zkt`, `<= std3`):**
`DIV a0, a0, a1` on secret operands is **provably NOT constant-time** even under `.zkt`! -/
theorem div_not_constant_time_zkt :
    ¬ IsConstantTime (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .zkt divExe
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩)
      (fun _ _ => True)
      (fun _ _ ms' => ms'.pc = 0x10004) := by
  intro hct
  obtain ⟨L, h1, h2⟩ := hct.noninterference (pub := ())
    (sec₁ := (10#32, 3#32)) (sec₂ := (10#32, 5#32)) trivial trivial []
  simp only [List.nil_append] at h1 h2
  have hstep : ∀ (a b : BitVec 32) Q,
      stepCT .rv32im .zkt divExe ⟨⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩, []⟩ Q →
      ∃ ms', ms'.pc = 0x10004 ∧
        Q ⟨ms', [.execPc 0x10000, .varOp .div a b]⟩ := by
    intro a b Q hq
    unfold stepCT divExe at hq
    dsimp only at hq
    rw [singleExe_dirs_start] at hq
    exact ⟨_, rfl, hq⟩
  have hL1 := singleExe_trace_eq .zkt (.DIV .a0 .a0 .a1) 10#32 3#32 h1 (hstep 10#32 3#32)
  have hL2 := singleExe_trace_eq .zkt (.DIV .a0 .a0 .a1) 10#32 5#32 h2 (hstep 10#32 5#32)
  have heq : ([LeakEvent.execPc 0x10000, LeakEvent.varOp .div 10#32 3#32] : LeakTrace 32) =
      [LeakEvent.execPc 0x10000, LeakEvent.varOp .div 10#32 5#32] := hL1.symm.trans hL2
  exact absurd heq (by decide)

/-- **Profile Separation (`mul_not_constant_time_noZkt` vs `mul_constant_time_zkt`, `<= std3`):**
`MUL a0, a0, a1` on secret operands is NOT constant-time under `.noZkt`, yet IS constant-time
under `.zkt`! -/
theorem mul_not_constant_time_noZkt :
    ¬ IsConstantTime (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .noZkt mulExe
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩)
      (fun _ _ => True)
      (fun _ _ ms' => ms'.pc = 0x10004) := by
  intro hct
  obtain ⟨L, h1, h2⟩ := hct.noninterference (pub := ())
    (sec₁ := (10#32, 3#32)) (sec₂ := (10#32, 5#32)) trivial trivial []
  simp only [List.nil_append] at h1 h2
  have hstep : ∀ (a b : BitVec 32) Q,
      stepCT .rv32im .noZkt mulExe ⟨⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩, []⟩ Q →
      ∃ ms', ms'.pc = 0x10004 ∧
        Q ⟨ms', [.execPc 0x10000, .varOp .mul a b]⟩ := by
    intro a b Q hq
    unfold stepCT mulExe at hq
    dsimp only at hq
    rw [singleExe_dirs_start] at hq
    exact ⟨_, rfl, hq⟩
  have hL1 := singleExe_trace_eq .noZkt (.MUL .a0 .a0 .a1) 10#32 3#32 h1 (hstep 10#32 3#32)
  have hL2 := singleExe_trace_eq .noZkt (.MUL .a0 .a0 .a1) 10#32 5#32 h2 (hstep 10#32 5#32)
  have heq : ([LeakEvent.execPc 0x10000, LeakEvent.varOp .mul 10#32 3#32] : LeakTrace 32) =
      [LeakEvent.execPc 0x10000, LeakEvent.varOp .mul 10#32 5#32] := hL1.symm.trans hL2
  exact absurd heq (by decide)

theorem mul_constant_time_zkt :
    IsConstantTime (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .zkt mulExe
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩)
      (fun _ _ => True)
      (fun _ (a, b) ms' => ms'.pc = 0x10004 ∧ ms'.data.regs.X10 = a * b) := by
  refine ⟨fun _ => [.execPc 0x10000], HasPubLeak.of_nil fun _ ⟨a, b⟩ _ => ?_⟩
  refine Eventually.step (⟨⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩, []⟩ : MachineStateCT 32)
    (fun st' => (st'.ms.pc = 0x10004 ∧ st'.ms.data.regs.X10 = a * b) ∧ st'.leak = [.execPc 0x10000])
    ?_ (fun st' h => Eventually.done st' h)
  unfold stepCT mulExe
  dsimp only
  rw [singleExe_dirs_start]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- **Variable-Shift Profile Separation (`sll_not_constant_time_noZkt` / `sll_constant_time_zkt`):**
`SLL a0, a0, a1` with secret shift amount `a1` is NOT constant-time under `.noZkt`, yet IS
constant-time under `.zkt`! -/
theorem sll_not_constant_time_noZkt :
    ¬ IsConstantTime (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .noZkt sllExe
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩)
      (fun _ _ => True)
      (fun _ _ ms' => ms'.pc = 0x10004) := by
  intro hct
  obtain ⟨L, h1, h2⟩ := hct.noninterference (pub := ())
    (sec₁ := (10#32, 3#32)) (sec₂ := (10#32, 5#32)) trivial trivial []
  simp only [List.nil_append] at h1 h2
  have hstep : ∀ (a b : BitVec 32) Q,
      stepCT .rv32im .noZkt sllExe ⟨⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩, []⟩ Q →
      ∃ ms', ms'.pc = 0x10004 ∧
        Q ⟨ms', [.execPc 0x10000, .varShift .sll (b.toNat % 32)]⟩ := by
    intro a b Q hq
    unfold stepCT sllExe at hq
    dsimp only at hq
    rw [singleExe_dirs_start] at hq
    exact ⟨_, rfl, hq⟩
  have hL1 := singleExe_trace_eq .noZkt (.SLL .a0 .a0 .a1) 10#32 3#32 h1 (hstep 10#32 3#32)
  have hL2 := singleExe_trace_eq .noZkt (.SLL .a0 .a0 .a1) 10#32 5#32 h2 (hstep 10#32 5#32)
  have heq : ([LeakEvent.execPc 0x10000, LeakEvent.varShift .sll 3] : LeakTrace 32) =
      [LeakEvent.execPc 0x10000, LeakEvent.varShift .sll 5] := hL1.symm.trans hL2
  exact absurd heq (by decide)

theorem sll_constant_time_zkt :
    IsConstantTime (Pub := Unit) (Sec := BitVec 32 × BitVec 32) .rv32im .zkt sllExe
      (fun _ (a, b) => ⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩)
      (fun _ _ => True)
      (fun _ (a, b) ms' => ms'.pc = 0x10004 ∧ ms'.data.regs.X10 = a <<< (b.toNat % 32)) := by
  refine ⟨fun _ => [.execPc 0x10000], HasPubLeak.of_nil fun _ ⟨a, b⟩ _ => ?_⟩
  refine Eventually.step (⟨⟨{ regs := { X10 := a, X11 := b } }, 0x10000⟩, []⟩ : MachineStateCT 32)
    (fun st' =>
      (st'.ms.pc = 0x10004 ∧ st'.ms.data.regs.X10 = a <<< (b.toNat % 32)) ∧
      st'.leak = [.execPc 0x10000])
    ?_ (fun st' h => Eventually.done st' h)
  unfold stepCT sllExe
  dsimp only
  rw [singleExe_dirs_start]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

end

/-! ## 8. Generic `ct.pdf` Appendix C.5 Predictor Execution Test (`stack_swap`) -/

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

/-! ## 9. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.CTTests.div_not_constant_time_zkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CTTests.div_not_constant_time_zkt

/-- info: 'Kraken.RISCV.CTTests.mul_not_constant_time_noZkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CTTests.mul_not_constant_time_noZkt

/-- info: 'Kraken.RISCV.CTTests.mul_constant_time_zkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CTTests.mul_constant_time_zkt

/-- info: 'Kraken.RISCV.CTTests.sll_not_constant_time_noZkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CTTests.sll_not_constant_time_noZkt

/-- info: 'Kraken.RISCV.CTTests.sll_constant_time_zkt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CTTests.sll_constant_time_zkt

end Kraken.RISCV.CTTests
