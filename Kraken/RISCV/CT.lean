module

public import Kraken.RISCV.CTTheory
public import Kraken.RISCV.OmniSemantics

/-!
# Constant-Time Omnisemantics for RISC-V (`Kraken.RISCV.CT`)

Directive-level constant-time omnisemantics for RISC-V (RV32IM / RV64IM / RV32IMC) aligned with:
1. The ratified **RISC-V `Zkt` (Data-Independent Execution Latency)** extension
   (RISC-V Cryptography Extensions Volume I: Scalar & Entropy Source Instructions, v1.0.1).
2. **Conoly, Erbsen, and Chlipala (PLDI 2025, arXiv:2504.15550)**:
   *Smooth, Integrated Proofs of Cryptographic Constant Time for Nondeterministic Programs and
   Compilers* (generic nondeterminism / oracle / predictor theory re-exported from
   `Kraken.RISCV.CTTheory`).

## Leakage Model Summary
- `CtProfile.zkt` (ratified RISC-V `Zkt`):
  * All 35 integer computational, shift, and M-extension multiply instructions (`LUI`, `AUIPC`,
    `ADDI`..`SRAI`, `ADDIW`..`SRAIW`, `ADD`..`AND`, `ADDW`..`SRAW`, `MUL`, `MULH`, `MULHSU`,
    `MULHU`, `MULW`) emit **zero** operand leakage (`Operation.leakEvents = []`).
  * All 8 M-extension divide/remainder instructions (`DIV`, `DIVU`, `REM`, `REMU`, `DIVW`,
    `DIVUW`, `REMW`, `REMUW`) are **explicitly excluded from `Zkt`** and leak both operand values
    (`.varOp` at XLEN width; `.varOp32` at architectural 32-bit width for RV64 `*W` variants so
    ignored upper 32 bits do not cause false-positive leaks).
  * All 11 loads/stores (`LB`..`LWU`, `SB`..`SD`) leak only `(effective_addr, width)`, **never**
    loaded or stored data values (`Zkt` excludes memory addresses due to caches/TLBs; `ct.pdf`
    §§1.1, 2.3).
  * All 6 conditional branches (`BEQ`..`BGEU`) leak only `taken : Bool` (`ct.pdf` §2.3 `LeakBlt`).
  * `JAL` emits structural `.jump`; `JALR` emits `.jalr ((rs1 + offset) & ~1)`.
  * `FENCE` / `FENCE_I` emit structural `.fence` / `.fenceI`; `ECALL` / `EBREAK` trap.
- `CtProfile.noZkt` (conservative baseline without `Zkt`):
  * Instructions whose constant-time timing is mandated *only* by `Zkt` — `MUL`, `MULH`,
    `MULHSU`, `MULHU`, `MULW` and variable shifts `SLL`, `SRL`, `SRA`, `SLLW`, `SRLW`, `SRAW` —
    leak operands (`.varOp`/`.varOp32` for multiplies; architectural shift amount `rs2 mod XLEN` /
    `rs2 mod 32` via `.varShift` for variable shifts).
- Instruction fetch leaks `.execPc p.lower` on every directive-level step (`stepCT`) and
  `.fetch pcWord width` (`width ∈ {2, 4}`) on every byte-level step (`Kraken.RISCV.CTByteSem`).
-/

set_option autoImplicit false

@[expose] public section

namespace Kraken.RISCV

open Kraken (Labels Layout WellFormedLayout)

/-! ## 1. Timing Profiles, Zkt Classification, and Leakage Events -/

/-- Hardware timing-guarantee profile for RISC-V constant-time semantics.
- `.zkt`: ratified RISC-V `Zkt` (Data-Independent Execution Latency) extension enabled.
- `.noZkt`: conservative baseline without `Zkt`, where M-extension multiplies (`MUL*`) and
  variable-amount shifts (`SLL`/`SRL`/`SRA`/`SLLW`/`SRLW`/`SRAW`) leak operands/shift amounts. -/
inductive CtProfile where
  | zkt
  | noZkt
  deriving Repr, BEq, DecidableEq, Hashable

/-- Exhaustive 11-way timing-channel classification covering all 66 `Operation` constructors. -/
inductive CtOpClass where
  /-- Data-independent even without `Zkt` (24 ops: `LUI`, `AUIPC`, base ALU & imm shifts). -/
  | baseDataIndep
  /-- Data-independent only under `Zkt` (11 ops: `MUL*` and var shifts `SLL*`/`SRL*`/`SRA*`). -/
  | zktOnlyDataIndep
  /-- Variable-latency even under `Zkt` (8 ops: `DIV`, `DIVU`, `REM`, `REMU`, and `*W` variants). -/
  | varLatencyDiv
  /-- Memory load leaking `(addr, mw)` only (7 ops: `LB`, `LH`, `LW`, `LD`, `LBU`, `LHU`, `LWU`). -/
  | memLoad (mw : MemWidth)
  /-- Memory store leaking `(addr, mw)` only (4 ops: `SB`, `SH`, `SW`, `SD`). -/
  | memStore (mw : MemWidth)
  /-- Conditional branch leaking only `taken : Bool` (6 ops: `BEQ`..`BGEU`). -/
  | condBranch
  /-- Unconditional PC-relative jump leaking no register data (1 op: `JAL`). -/
  | uncondJump
  /-- Indirect jump leaking masked target `(rs1 + offset) & ~1` (1 op: `JALR`). -/
  | indirectJump
  /-- Data memory ordering barrier (1 op: `FENCE`). -/
  | fence
  /-- Instruction-fetch ordering barrier (1 op: `FENCE_I`). -/
  | fenceI
  /-- Environment trap (2 ops: `ECALL`, `EBREAK`). -/
  | trap
  deriving Repr, BEq, DecidableEq, Hashable

/-- Classify every `Operation` constructor into its exact `Zkt` / timing-channel category. -/
def Operation.ctClass : Operation → CtOpClass
  | .LUI _ _ | .AUIPC _ _ => .baseDataIndep
  | .JAL _ _ => .uncondJump
  | .JALR _ _ _ => .indirectJump
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _ => .condBranch
  | .LB _ _ | .LBU _ _ => .memLoad .W8
  | .LH _ _ | .LHU _ _ => .memLoad .W16
  | .LW _ _ | .LWU _ _ => .memLoad .W32
  | .LD _ _ => .memLoad .W64
  | .SB _ _ => .memStore .W8
  | .SH _ _ => .memStore .W16
  | .SW _ _ => .memStore .W32
  | .SD _ _ => .memStore .W64
  | .ADDI _ _ _ | .SLTI _ _ _ | .SLTIU _ _ _
  | .XORI _ _ _ | .ORI _ _ _ | .ANDI _ _ _
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _
  | .ADDIW _ _ _ | .SLLIW _ _ _ | .SRLIW _ _ _ | .SRAIW _ _ _ => .baseDataIndep
  | .ADD _ _ _ | .SUB _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .OR _ _ _ | .AND _ _ _
  | .ADDW _ _ _ | .SUBW _ _ _ => .baseDataIndep
  | .SLL _ _ _ | .SRL _ _ _ | .SRA _ _ _
  | .SLLW _ _ _ | .SRLW _ _ _ | .SRAW _ _ _ => .zktOnlyDataIndep
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _
  | .MULW _ _ _ => .zktOnlyDataIndep
  | .DIV _ _ _ | .DIVU _ _ _ | .REM _ _ _ | .REMU _ _ _
  | .DIVW _ _ _ | .DIVUW _ _ _ | .REMW _ _ _ | .REMUW _ _ _ => .varLatencyDiv
  | .FENCE _ _ => .fence
  | .FENCE_I => .fenceI
  | .ECALL | .EBREAK => .trap

/-- `true` iff `op` is data-independent (emits zero operand/address/control events and is not a
trap) under timing profile `prof`. -/
def Operation.isDataIndep (prof : CtProfile) (op : Operation) : Bool :=
  match prof, op.ctClass with
  | .zkt, .baseDataIndep | .zkt, .zktOnlyDataIndep => true
  | .noZkt, .baseDataIndep => true
  | _, _ => false

/-- `true` iff `op` is in the ratified RISC-V `Zkt` data-independent execution latency class
(all 35 integer computational, shift, and M-extension multiply instructions). -/
def Operation.isZktDataIndep (op : Operation) : Bool :=
  op.isDataIndep .zkt

/-- XLEN-width variable-latency arithmetic operation tag.
`div`/`divu`/`rem`/`remu` leak under both `.zkt` and `.noZkt`; `mul*` leak only under `.noZkt`. -/
inductive VarOpKind where
  | div | divu | rem | remu
  | mul | mulh | mulhsu | mulhu
  deriving Repr, BEq, DecidableEq, Hashable

/-- `true` iff this XLEN variable-latency operation becomes data-independent under `Zkt`. -/
def VarOpKind.isZktDataIndep : VarOpKind → Bool
  | .mul | .mulh | .mulhsu | .mulhu => true
  | .div | .divu | .rem | .remu => false

/-- 32-bit RV64 `*W` variable-latency arithmetic operation tag. -/
inductive VarOpKind32 where
  | divw | divuw | remw | remuw
  | mulw
  deriving Repr, BEq, DecidableEq, Hashable

/-- `true` iff this RV64 `*W` variable-latency operation becomes data-independent under `Zkt`. -/
def VarOpKind32.isZktDataIndep : VarOpKind32 → Bool
  | .mulw => true
  | .divw | .divuw | .remw | .remuw => false

/-- Variable-amount shift operation tag (emitted only under `.noZkt`). -/
inductive ShiftOpKind where
  | sll | srl | sra
  | sllw | srlw | sraw
  deriving Repr, BEq, DecidableEq, Hashable

/-- Architectural and microarchitectural side-channel leakage event for `w`-bit RISC-V (`w = 32`
for RV32, `w = 64` for RV64). -/
inductive LeakEvent (w : Nat) where
  /-- Directive-level instruction fetch at abstract PC `pc`. -/
  | execPc   (pc : Int64)
  /-- Byte-level instruction fetch at `w`-bit address `pc` with instruction byte width `width`
  (`2` for RV32C compressed, `4` for 32-bit standard). -/
  | fetch    (pc : BitVec w) (width : Nat)
  /-- Data memory load at effective address `addr` of width `mw` (never leaks loaded data). -/
  | load     (addr : BitVec w) (mw : MemWidth)
  /-- Data memory store at effective address `addr` of width `mw` (never leaks stored data). -/
  | store    (addr : BitVec w) (mw : MemWidth)
  /-- Conditional branch outcome (`taken : Bool` only, never `rs1`/`rs2`). -/
  | branch   (taken : Bool)
  /-- Unconditional PC-relative jump (`JAL`; zero register data leaked). -/
  | jump
  /-- Indirect jump (`JALR`) leaking masked target `(rs1 + offset) & ~1`. -/
  | jalr     (target : BitVec w)
  /-- XLEN variable-latency arithmetic operation leaking both `w`-bit operands. -/
  | varOp    (op : VarOpKind) (lhs rhs : BitVec w)
  /-- RV64 `*W` variable-latency arithmetic operation leaking both 32-bit architectural operands. -/
  | varOp32  (op : VarOpKind32) (lhs rhs : BitVec 32)
  /-- Variable-amount shift leaking the masked shift amount (`rs2 % XLEN` or `rs2 % 32`) under
  `.noZkt` only. -/
  | varShift (op : ShiftOpKind) (shamt : Nat)
  /-- Structural `FENCE` barrier event (no register operands). -/
  | fence
  /-- Structural `FENCE.I` barrier event (no register operands). -/
  | fenceI
  deriving Repr, BEq, DecidableEq

/-- Chronological leakage trace accumulated along a RISC-V execution. -/
abbrev LeakTrace (w : Nat) := List (LeakEvent w)

/-- `true` iff event `e` can be emitted under `.zkt` (drops `.noZkt`-only mul/shift events). -/
def LeakEvent.emittedUnderZkt {w : Nat} : LeakEvent w → Bool
  | .varOp k _ _ => !k.isZktDataIndep
  | .varOp32 k _ _ => !k.isZktDataIndep
  | .varShift _ _ => false
  | _ => true

/-- Pure leakage-transformation function (`ct.pdf` Def. 6.2) projecting a `.noZkt` trace onto the
exact corresponding `.zkt` trace by filtering out `Zkt`-eliminated multiply/shift events. -/
def LeakTrace.projectToZkt {w : Nat} (tr : LeakTrace w) : LeakTrace w :=
  tr.filter LeakEvent.emittedUnderZkt

theorem LeakTrace.projectToZkt_nil {w : Nat} :
    LeakTrace.projectToZkt ([] : LeakTrace w) = [] := rfl

theorem LeakTrace.projectToZkt_append {w : Nat} (k₁ k₂ : LeakTrace w) :
    LeakTrace.projectToZkt (k₁ ++ k₂) =
      LeakTrace.projectToZkt k₁ ++ LeakTrace.projectToZkt k₂ := by
  simp only [LeakTrace.projectToZkt, List.filter_append]

theorem LeakTrace.projectToZkt_idemp {w : Nat} (k : LeakTrace w) :
    LeakTrace.projectToZkt (LeakTrace.projectToZkt k) = LeakTrace.projectToZkt k := by
  induction k with
  | nil => rfl
  | cons e rest ih =>
    unfold LeakTrace.projectToZkt at ih ⊢
    cases h : e.emittedUnderZkt <;> simp [h, ih]

/-! ## 2. Instruction Leakage Function (`Operation.leakEvents`) & Zkt Audit -/

/-- Exact Boolean control-flow predicate matching `Operation.interp`: `true` iff `op` transfers
control through the `jmp` continuation (`JAL`, `JALR`, or taken conditional branch). -/
def Operation.isTaken {w : Nat} (op : Operation) (regs : RegFile w) : Bool :=
  match op with
  | .JAL _ _ | .JALR _ _ _ => true
  | .BEQ rs1 rs2 _ => regs.get rs1 == regs.get rs2
  | .BNE rs1 rs2 _ => regs.get rs1 != regs.get rs2
  | .BLT rs1 rs2 _ => (regs.get rs1).slt (regs.get rs2)
  | .BGE rs1 rs2 _ => !(regs.get rs1).slt (regs.get rs2)
  | .BLTU rs1 rs2 _ => (regs.get rs1).ult (regs.get rs2)
  | .BGEU rs1 rs2 _ => !(regs.get rs1).ult (regs.get rs2)
  | _ => false

/-- Leakage events emitted by executing `op` in pre-state `s` at instruction span `p` under
configuration `cfg` and timing profile `prof`.
Note:
- `Operation.leakEvents` reads only `s.regs` (never `s.dmem`), so memory data values can never
  appear in any leakage event (`Operation.leakEvents_dmem_indep`).
- Faulting / unimplemented executions fail in `Operation.interp` before any continuation is
  reached, so `stepCT` and `byteStepCT` never emit a post-state or trace for them. -/
def Operation.leakEvents [Labels] (cfg : Config) (prof : CtProfile) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) : LeakTrace cfg.bits :=
  match op with
  | .LUI _ _ | .AUIPC _ _ => []
  | .JAL _ _ => [.jump]
  | .JALR _ rs1 offset =>
    let base := s.regs.get rs1
    let off := (offset.interp! p).toBitVec.setWidth cfg.bits
    [.jalr ((base + off) &&& ~~~1#(cfg.bits))]
  | .BEQ rs1 rs2 _ => [.branch (s.regs.get rs1 == s.regs.get rs2)]
  | .BNE rs1 rs2 _ => [.branch (s.regs.get rs1 != s.regs.get rs2)]
  | .BLT rs1 rs2 _ => [.branch ((s.regs.get rs1).slt (s.regs.get rs2))]
  | .BGE rs1 rs2 _ => [.branch (!(s.regs.get rs1).slt (s.regs.get rs2))]
  | .BLTU rs1 rs2 _ => [.branch ((s.regs.get rs1).ult (s.regs.get rs2))]
  | .BGEU rs1 rs2 _ => [.branch (!(s.regs.get rs1).ult (s.regs.get rs2))]
  | .LB _ src | .LBU _ src => [.load (src.eval s.regs p) .W8]
  | .LH _ src | .LHU _ src => [.load (src.eval s.regs p) .W16]
  | .LW _ src | .LWU _ src => [.load (src.eval s.regs p) .W32]
  | .LD _ src => [.load (src.eval s.regs p) .W64]
  | .SB _ dst => [.store (dst.eval s.regs p) .W8]
  | .SH _ dst => [.store (dst.eval s.regs p) .W16]
  | .SW _ dst => [.store (dst.eval s.regs p) .W32]
  | .SD _ dst => [.store (dst.eval s.regs p) .W64]
  | .ADDI _ _ _ | .SLTI _ _ _ | .SLTIU _ _ _
  | .XORI _ _ _ | .ORI _ _ _ | .ANDI _ _ _
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _
  | .ADDIW _ _ _ | .SLLIW _ _ _ | .SRLIW _ _ _ | .SRAIW _ _ _
  | .ADD _ _ _ | .SUB _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .OR _ _ _ | .AND _ _ _
  | .ADDW _ _ _ | .SUBW _ _ _ => []
  | .SLL _ _ rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varShift .sll ((s.regs.get rs2).toNat % cfg.bits)]
  | .SRL _ _ rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varShift .srl ((s.regs.get rs2).toNat % cfg.bits)]
  | .SRA _ _ rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varShift .sra ((s.regs.get rs2).toNat % cfg.bits)]
  | .SLLW _ _ rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varShift .sllw ((s.regs.get rs2).toNat % 32)]
  | .SRLW _ _ rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varShift .srlw ((s.regs.get rs2).toNat % 32)]
  | .SRAW _ _ rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varShift .sraw ((s.regs.get rs2).toNat % 32)]
  | .MUL _ rs1 rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varOp .mul (s.regs.get rs1) (s.regs.get rs2)]
  | .MULH _ rs1 rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varOp .mulh (s.regs.get rs1) (s.regs.get rs2)]
  | .MULHSU _ rs1 rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varOp .mulhsu (s.regs.get rs1) (s.regs.get rs2)]
  | .MULHU _ rs1 rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varOp .mulhu (s.regs.get rs1) (s.regs.get rs2)]
  | .MULW _ rs1 rs2 =>
    match prof with
    | .zkt => []
    | .noZkt => [.varOp32 .mulw ((s.regs.get rs1).setWidth 32) ((s.regs.get rs2).setWidth 32)]
  | .DIV _ rs1 rs2 => [.varOp .div (s.regs.get rs1) (s.regs.get rs2)]
  | .DIVU _ rs1 rs2 => [.varOp .divu (s.regs.get rs1) (s.regs.get rs2)]
  | .REM _ rs1 rs2 => [.varOp .rem (s.regs.get rs1) (s.regs.get rs2)]
  | .REMU _ rs1 rs2 => [.varOp .remu (s.regs.get rs1) (s.regs.get rs2)]
  | .DIVW _ rs1 rs2 =>
    [.varOp32 .divw ((s.regs.get rs1).setWidth 32) ((s.regs.get rs2).setWidth 32)]
  | .DIVUW _ rs1 rs2 =>
    [.varOp32 .divuw ((s.regs.get rs1).setWidth 32) ((s.regs.get rs2).setWidth 32)]
  | .REMW _ rs1 rs2 =>
    [.varOp32 .remw ((s.regs.get rs1).setWidth 32) ((s.regs.get rs2).setWidth 32)]
  | .REMUW _ rs1 rs2 =>
    [.varOp32 .remuw ((s.regs.get rs1).setWidth 32) ((s.regs.get rs2).setWidth 32)]
  | .FENCE _ _ => [.fence]
  | .FENCE_I => [.fenceI]
  | .ECALL | .EBREAK => []

/-- Directive-level instruction leakage: `.execPc p.lower` followed by `Operation.leakEvents`. -/
def Instr.leakEvents [Labels] (cfg : Config) (prof : CtProfile) (i : Instr)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) : LeakTrace cfg.bits :=
  .execPc p.lower :: i.op.leakEvents cfg prof p s

/-- Memory data contents never affect `Operation.leakEvents`. -/
theorem Operation.leakEvents_dmem_indep [Labels] (cfg : Config) (prof : CtProfile)
    (op : Operation) (p : Std.Rco Int64) (regs : RegFile cfg.bits) (m₁ m₂ : Mem cfg.bits) :
    op.leakEvents cfg prof p ⟨regs, m₁⟩ = op.leakEvents cfg prof p ⟨regs, m₂⟩ := by
  cases op <;> cases prof <;> rfl

/-- Exact profile projection: projecting `.noZkt` leakage via `LeakTrace.projectToZkt` recovers
the exact `.zkt` leakage for every instruction and state. -/
theorem Operation.leakEvents_projectToZkt [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    LeakTrace.projectToZkt (op.leakEvents cfg .noZkt p s) = op.leakEvents cfg .zkt p s := by
  cases op <;> rfl

theorem Instr.leakEvents_projectToZkt [Labels] (cfg : Config) (i : Instr)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    LeakTrace.projectToZkt (i.leakEvents cfg .noZkt p s) = i.leakEvents cfg .zkt p s := by
  unfold Instr.leakEvents LeakTrace.projectToZkt
  simp only [List.filter_cons, LeakEvent.emittedUnderZkt, ↓reduceIte]
  exact congrArg (.execPc p.lower :: ·) (Operation.leakEvents_projectToZkt cfg i.op p s)

/-- `Operation.leakEvents` depends only on `cfg.xlen`, so `Config.SubConfig` preserves it. -/
theorem Operation.leakEvents_mono_config [Labels] {cfg₁ cfg₂ : Config}
    (hcfg : cfg₁.SubConfig cfg₂) (prof : CtProfile) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg₁.bits) :
    hcfg.bits_eq ▸ op.leakEvents cfg₁ prof p s =
      op.leakEvents cfg₂ prof p (hcfg.bits_eq ▸ s) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, _, _⟩ := hcfg
  dsimp only at hx
  cases hx
  cases op <;> cases prof <;> rfl

/-- Label monotonicity for `Operation.leakEvents`. -/
theorem Operation.leakEvents_mono_labels {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
    (cfg : Config) (prof : CtProfile) (op : Operation)
    (hb : ∀ l ∈ op.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    @Operation.leakEvents L₁ cfg prof op p s = @Operation.leakEvents L₂ cfg prof op p s := by
  cases op with
  | JALR _ _ offset =>
    simp only [Operation.leakEvents, ConstExpr.interp!_mono hL offset hb]
  | LB _ m | LH _ m | LW _ m | LD _ m | LBU _ m | LHU _ m | LWU _ m
  | SB _ m | SH _ m | SW _ m | SD _ m =>
    simp only [Operation.leakEvents, MemExpr.eval_mono hL m hb]
  | _ => rfl

/-- Exact soundness and completeness of `Operation.isDataIndep` wrt `Operation.leakEvents`. -/
theorem Operation.isDataIndep_iff [Labels] (cfg : Config) (prof : CtProfile)
    (op : Operation) (p : Std.Rco Int64) :
    op.isDataIndep prof = true ↔
      op.ctClass ≠ .trap ∧ ∀ s : MachineData cfg.bits, op.leakEvents cfg prof p s = [] := by
  constructor
  · intro h
    cases op <;> cases prof <;> dsimp only [Operation.isDataIndep, Operation.ctClass] at h ⊢
    all_goals first | exact ⟨by decide, fun _ => rfl⟩ | cases h
  · rintro ⟨hnotrap, hall⟩
    have h0 := hall {}
    cases op <;> cases prof <;> dsimp only [Operation.isDataIndep, Operation.ctClass] at hnotrap ⊢
    all_goals first | rfl | exact absurd rfl hnotrap | cases h0

/-- Exact characterization of the 35 official `Zkt` data-independent instructions. -/
theorem Operation.isZktDataIndep_iff [Labels] (cfg : Config)
    (op : Operation) (p : Std.Rco Int64) :
    op.isZktDataIndep = true ↔
      op.ctClass ≠ .trap ∧ ∀ s : MachineData cfg.bits, op.leakEvents cfg .zkt p s = [] :=
  Operation.isDataIndep_iff cfg .zkt op p

/-- **Comprehensive RISC-V `Zkt` Leakage Audit Theorem (`zkt_op_leaks_iff`, `<= std3`):**
For every one of the 66 `Operation` constructors, characterizes `Operation.leakEvents cfg .zkt p s`
completely across Zkt zero-data-leakage ops, `DIV`/`REM` operand leakage, `LOAD`/`STORE`
address-only leakage, `BRANCH`/`JAL`/`JALR` control-flow leakage, fences, and traps. -/
theorem zkt_op_leaks_iff [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    match op.ctClass with
    | .baseDataIndep | .zktOnlyDataIndep =>
      op.leakEvents cfg .zkt p s = []
    | .varLatencyDiv =>
      (∃ k a b, k.isZktDataIndep = false ∧ op.leakEvents cfg .zkt p s = [.varOp k a b]) ∨
      (∃ k a b, k.isZktDataIndep = false ∧ op.leakEvents cfg .zkt p s = [.varOp32 k a b])
    | .memLoad mw =>
      ∃ addr, op.leakEvents cfg .zkt p s = [.load addr mw]
    | .memStore mw =>
      ∃ addr, op.leakEvents cfg .zkt p s = [.store addr mw]
    | .condBranch =>
      ∃ taken, op.leakEvents cfg .zkt p s = [.branch taken]
    | .uncondJump =>
      op.leakEvents cfg .zkt p s = [.jump]
    | .indirectJump =>
      ∃ tgt, tgt.getLsbD 0 = false ∧ op.leakEvents cfg .zkt p s = [.jalr tgt]
    | .fence =>
      op.leakEvents cfg .zkt p s = [.fence]
    | .fenceI =>
      op.leakEvents cfg .zkt p s = [.fenceI]
    | .trap =>
      ∀ next jmp post, ¬ (op.interp cfg p s next jmp).All post := by
  cases op with
  | LUI _ _ | AUIPC _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
  | ADDIW _ _ _ | SLLIW _ _ _ | SRLIW _ _ _ | SRAIW _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | MULW _ _ _ =>
    rfl
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _ =>
    exact Or.inl ⟨_, _, _, rfl, rfl⟩
  | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
    exact Or.inr ⟨_, _, _, rfl, rfl⟩
  | LB _ _ | LH _ _ | LW _ _ | LD _ _ | LBU _ _ | LHU _ _ | LWU _ _ =>
    exact ⟨_, rfl⟩
  | SB _ _ | SH _ _ | SW _ _ | SD _ _ =>
    exact ⟨_, rfl⟩
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    exact ⟨_, rfl⟩
  | JAL _ _ =>
    rfl
  | JALR _ rs1 offset =>
    refine ⟨_, ?_, rfl⟩
    have hgt : 0 < cfg.bits := by
      rcases cfg with ⟨x, _, _⟩
      cases x <;> dsimp only [Config.bits, Xlen.bits] <;> decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hgt, decide_true, Bool.true_and,
      BitVec.getLsbD_one, Bool.not_true, Bool.and_false]
  | FENCE _ _ | FENCE_I =>
    rfl
  | ECALL | EBREAK =>
    intro next jmp post h
    exact h

/-! ## 3. Directive-Level Constant-Time Omnisemantics (`MachineStateCT`, `stepCT`) -/

/-- Architectural machine state paired with its accumulated constant-time leakage trace. -/
structure MachineStateCT (w : Nat) where
  ms   : MachineState w
  leak : LeakTrace w

/-- Convenience projections for `MachineStateCT`. -/
def MachineStateCT.data {w : Nat} (st : MachineStateCT w) : MachineData w := st.ms.data
def MachineStateCT.pc {w : Nat} (st : MachineStateCT w) : Int64 := st.ms.pc

/-- Directive-list constant-time weakest precondition, reusing `Instr.interp` / `Operation.interp`
with zero arithmetic duplication. -/
def Directives.stepCT [Labels] (cfg : Config) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    (k : LeakTrace cfg.bits) (ret : Int64 → MachineData cfg.bits → LeakTrace cfg.bits → Prop) :
    Prop :=
  match ds with
  | [] => ret pc s k
  | { directive, size := sz } :: ds =>
    let nextPc : Int64 := pc + Int64.ofNat sz
    let p : Std.Rco Int64 := ⟨pc, nextPc⟩
    match directive with
    | .label _ => Directives.stepCT cfg prof ds s nextPc k ret
    | .byteArray bs =>
      if bs.isEmpty then Directives.stepCT cfg prof ds s nextPc k ret
      else False
    | .word 0 _ => Directives.stepCT cfg prof ds s nextPc k ret
    | .word _ _ => False
    | .instr i =>
      let k' := k ++ i.leakEvents cfg prof p s
      if i.op.isTaken s.regs then
        (i.interp cfg s p (fun _ => .unimplemented "stepCT: unreachable fallthrough")
          (fun tgt s' => .done ⟨s', tgt⟩)).All (fun st' => ret st'.pc st'.data k')
      else
        (i.interp cfg s p (fun s' => .done ⟨s', nextPc⟩)
          (fun _ _ => .unimplemented "stepCT: unreachable jump")).All (fun st' =>
            Directives.stepCT cfg prof ds st'.data nextPc k' ret)

/-- Single-step directive-level constant-time omnisemantics over `exe : Executable`. -/
def stepCT (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) (Q : MachineStateCT cfg.bits → Prop) : Prop :=
  letI := exe.labels
  Directives.stepCT cfg prof (exe.directivesAtAddress st.ms.pc) st.ms.data st.ms.pc st.leak
    (fun pc' s' k' => Q ⟨⟨s', pc'⟩, k'⟩)

/-! ### Internal Helpers Relating `Operation.interp` and `Operation.isTaken` -/

private theorem Effects.All_mono {Data : Type} {addrW : Nat}
    {P Q : Kraken.MachineState Data → Prop} (hPQ : ∀ st, P st → Q st) :
    ∀ (eff : Kraken.Effects Data addrW), eff.All P → eff.All Q
  | .done _, h => hPQ _ h
  | .unimplemented _, h | .gp_unaligned .., h | .divide_error, h | .unaligned_sp _, h
  | .nonmem_load .., h | .nonmem_store .., h => h.elim
  | @Kraken.Effects.undefined _ _ _ _ cont, h => fun v => Effects.All_mono hPQ (cont v) (h v)
  | .require_read_access _ ok, h | .require_write_access _ ok, h
  | .require_exec_access _ ok, h => Effects.All_mono hPQ (ok ()) h

private theorem load_all_iff {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth)
    (ret₁ ret₂ : mw.type → MachineData w → Effects w) (P₁ P₂ : MachineState w → Prop)
    (h : ∀ v s', (ret₁ v s').All P₁ ↔ (ret₂ v s').All P₂) :
    (s.load addr mw ret₁).All P₁ ↔ (s.load addr mw ret₂).All P₂ := by
  unfold MachineData.load
  split
  · exact Iff.rfl
  · simp only [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt s.dmem addr mw.bytes with
    | none => exact Iff.rfl
    | some i => exact h (.ofInt mw.bits i) s

private theorem store_all_iff {w : Nat} (s : MachineData w) (addr : BitVec w) {mw : MemWidth}
    (v : mw.type) (ret₁ ret₂ : MachineData w → Effects w) (P₁ P₂ : MachineState w → Prop)
    (h : ∀ s', (ret₁ s').All P₁ ↔ (ret₂ s').All P₂) :
    (s.store addr v ret₁).All P₁ ↔ (s.store addr v ret₂).All P₂ := by
  unfold MachineData.store
  split
  · exact Iff.rfl
  · simp only [Kraken.Effects.All_require_write_access]
    cases Mem.loadInt s.dmem addr mw.bytes with
    | none => exact Iff.rfl
    | some _ => exact h _

private theorem evalWordOp_all_iff (x : Xlen) (m c : Bool)
    (f : BitVec 32 → BitVec 32 → BitVec 32)
    (rd rs1 rs2 : Reg) (s : MachineData x.bits)
    (next₁ next₂ : MachineData x.bits → Effects x.bits)
    (P₁ P₂ : MachineState x.bits → Prop)
    (h : ∀ s', (next₁ s').All P₁ ↔ (next₂ s').All P₂) :
    (evalWordOp { xlen := x, hasM := m, hasC := c } f rd rs1 rs2 s next₁).All P₁ ↔
      (evalWordOp { xlen := x, hasM := m, hasC := c } f rd rs1 rs2 s next₂).All P₂ := by
  cases x with
  | RV32 => exact Iff.rfl
  | RV64 => exact h _

private theorem operation_interp_all_of_isTaken_true [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    (ht : op.isTaken s.regs = true)
    (next₁ next₂ : MachineData cfg.bits → Effects cfg.bits)
    (jmp₁ jmp₂ : Int64 → MachineData cfg.bits → Effects cfg.bits)
    (P₁ P₂ : MachineState cfg.bits → Prop)
    (hjmp : ∀ tgt s', (jmp₁ tgt s').All P₁ ↔ (jmp₂ tgt s').All P₂) :
    (op.interp cfg p s next₁ jmp₁).All P₁ ↔ (op.interp cfg p s next₂ jmp₂).All P₂ := by
  rcases cfg with ⟨x, m, c⟩
  cases op with
  | JAL _ _ => exact hjmp _ _
  | JALR _ rs1 offset =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases c with
    | true => exact hjmp _ _
    | false =>
      dsimp only
      by_cases hlsb : ((s.regs.get rs1 + (ConstExpr.interp! offset p).toBitVec.setWidth x.bits &&&
          ~~~1#x.bits).getLsbD 1) = true
      · simp only [hlsb, ↓reduceIte]; exact Iff.rfl
      · simp only [hlsb, Bool.false_eq_true, ↓reduceIte]
        exact hjmp _ _
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.isTaken] at ht
    dsimp only [Operation.interp]
    rw [ht]
    simp only [↓reduceIte]
    exact hjmp _ _
  | _ => cases ht

private theorem operation_interp_all_of_isTaken_false [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    (hf : op.isTaken s.regs = false)
    (next₁ next₂ : MachineData cfg.bits → Effects cfg.bits)
    (jmp₁ jmp₂ : Int64 → MachineData cfg.bits → Effects cfg.bits)
    (P₁ P₂ : MachineState cfg.bits → Prop)
    (hnext : ∀ s', (next₁ s').All P₁ ↔ (next₂ s').All P₂) :
    (op.interp cfg p s next₁ jmp₁).All P₁ ↔ (op.interp cfg p s next₂ jmp₂).All P₂ := by
  rcases cfg with ⟨x, m, c⟩
  cases op with
  | JAL _ _ | JALR _ _ _ => cases hf
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.isTaken] at hf
    dsimp only [Operation.interp]
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hnext _
  | LUI _ _ | AUIPC _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | FENCE _ _ | FENCE_I =>
    exact hnext _
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    exact load_all_iff s _ _ _ _ P₁ P₂ (fun _ _ => hnext _)
  | LD _ _ | LWU _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases x with
    | RV32 => exact Iff.rfl
    | RV64 => exact load_all_iff s _ _ _ _ P₁ P₂ (fun _ _ => hnext _)
  | SB _ _ | SH _ _ | SW _ _ =>
    dsimp only [Operation.interp]
    exact store_all_iff s _ _ _ _ P₁ P₂ hnext
  | SD _ _ =>
    dsimp only [Operation.interp]
    cases x with
    | RV32 => exact Iff.rfl
    | RV64 => exact store_all_iff s _ _ _ _ P₁ P₂ hnext
  | SLLI _ _ shamt | SRLI _ _ shamt | SRAI _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases decide (shamt < x.bits) with
    | false => exact Iff.rfl
    | true => exact hnext _
  | ADDIW _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases x with
    | RV32 => exact Iff.rfl
    | RV64 => exact hnext _
  | SLLIW _ _ shamt | SRLIW _ _ shamt | SRAIW _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases x with
    | RV32 => exact Iff.rfl
    | RV64 =>
      cases decide (shamt < 32) with
      | false => exact Iff.rfl
      | true => exact hnext _
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _ =>
    dsimp only [Operation.interp]
    exact evalWordOp_all_iff x m c _ _ _ _ s next₁ next₂ P₁ P₂ hnext
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases m with
    | false => exact Iff.rfl
    | true => exact hnext _
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
    dsimp only [Operation.interp]
    cases m with
    | false => exact Iff.rfl
    | true => exact evalWordOp_all_iff x true c _ _ _ _ s next₁ next₂ P₁ P₂ hnext
  | ECALL | EBREAK =>
    exact Iff.rfl

/-! ## 4. Core Meta-Theorems (`<= std3`) -/

theorem Directives.stepCT_mono [Labels] (cfg : Config) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    (k : LeakTrace cfg.bits)
    {ret₁ ret₂ : Int64 → MachineData cfg.bits → LeakTrace cfg.bits → Prop}
    (hret : ∀ pc' s' k', ret₁ pc' s' k' → ret₂ pc' s' k')
    (h : Directives.stepCT cfg prof ds s pc k ret₁) :
    Directives.stepCT cfg prof ds s pc k ret₂ := by
  induction ds generalizing s pc k with
  | nil => exact hret pc s k h
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s (pc + Int64.ofNat sz) k h
    | byteArray bs =>
      dsimp only [Directives.stepCT] at h ⊢
      split at h <;> rename_i hbs
      · rw [ite_eq_left hbs]; exact ih s (pc + Int64.ofNat sz) k h
      · exact h.elim
    | word n _ =>
      cases n with
      | zero => exact ih s (pc + Int64.ofNat sz) k h
      | succ _ => exact h.elim
    | instr i =>
      dsimp only [Directives.stepCT] at h ⊢
      cases ht : i.op.isTaken s.regs with
      | true =>
        rw [ht] at h
        simp only [↓reduceIte] at h ⊢
        exact Effects.All_mono (fun st' h' => hret st'.pc st'.data _ h') _ h
      | false =>
        rw [ht] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact Effects.All_mono (fun st' h' => ih st'.data (pc + Int64.ofNat sz) _ h') _ h

theorem stepCT_mono {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st : MachineStateCT cfg.bits} {P Q : MachineStateCT cfg.bits → Prop}
    (hPQ : ∀ st', P st' → Q st') (h : stepCT cfg prof exe st P) :
    stepCT cfg prof exe st Q :=
  @Directives.stepCT_mono exe.labels cfg prof (exe.directivesAtAddress st.ms.pc)
    st.ms.data st.ms.pc st.leak _ _ (fun _ _ _ hp => hPQ _ hp) h

/-! ### 4.1 Exact Trace-Erasure Equivalence with `Kraken.RISCV.step1` -/

theorem Directives.stepCT_erasure_iff [Labels] (cfg : Config) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    (k : LeakTrace cfg.bits) (P : MachineState cfg.bits → Prop) :
    Directives.stepCT cfg prof ds s pc k (fun pc' s' _ => P ⟨s', pc'⟩) ↔
      (Directives.interp cfg ds s pc (fun pc' s' => .done ⟨s', pc'⟩)).All P := by
  induction ds generalizing s pc k with
  | nil => exact Iff.rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s (pc + Int64.ofNat sz) k
    | byteArray bs =>
      dsimp only [Directives.stepCT, Directives.interp, Directive.interp]
      split
      · exact ih s (pc + Int64.ofNat sz) k
      · exact Iff.rfl
    | word n _ =>
      cases n with
      | zero => exact ih s (pc + Int64.ofNat sz) k
      | succ _ => exact Iff.rfl
    | instr i =>
      dsimp only [Directives.stepCT, Directives.interp, Directive.interp, Instr.interp,
        Kraken.Effects.All]
      cases ht : i.op.isTaken s.regs with
      | true =>
        simp only [↓reduceIte]
        exact operation_interp_all_of_isTaken_true cfg i.op ⟨pc, pc + Int64.ofNat sz⟩ s ht
          _ _ _ _ _ _ (fun _ _ => Iff.rfl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact operation_interp_all_of_isTaken_false cfg i.op ⟨pc, pc + Int64.ofNat sz⟩ s ht
          _ _ _ _ _ _ (fun s' =>
            ih s' (pc + Int64.ofNat sz) (k ++ i.leakEvents cfg prof ⟨pc, pc + Int64.ofNat sz⟩ s))

/-- **One-Step Trace Erasure (`stepCT_erasure_iff`, `<= std3`):**
erasing the leakage trace from `stepCT` is logically equivalent to `Kraken.RISCV.step1`. -/
theorem stepCT_erasure_iff (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    stepCT cfg prof exe ⟨ms, k⟩ (fun st' => P st'.ms) ↔ step1 cfg exe ms P :=
  @Directives.stepCT_erasure_iff exe.labels cfg prof (exe.directivesAtAddress ms.pc)
    ms.data ms.pc k P

/-- **Multi-Step Trace Erasure (`eventually_stepCT_erasure_iff`, `<= std3`):**
erasing the leakage trace from `Eventually (stepCT cfg prof exe)` is logically equivalent to
`Eventually (step1 cfg exe)`. -/
theorem eventually_stepCT_erasure_iff (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    Eventually (stepCT cfg prof exe) (fun st' => P st'.ms) ⟨ms, k⟩ ↔
      Eventually (step1 cfg exe) P ms := by
  constructor
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hp =>
      cases hst
      exact .done ms hp
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step ms (fun ms' => ∃ k', mid_p ⟨ms', k'⟩) ?_ ?_
      · rw [← stepCT_erasure_iff cfg prof exe ms k]
        exact stepCT_mono (fun st' hm => ⟨st'.leak, hm⟩) hstep
      · rintro ms' ⟨k', hm⟩
        exact ih ⟨ms', k'⟩ hm ms' k' rfl
  · intro hev
    induction hev generalizing k with
    | done ms hp => exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hp
    | step ms mid_p hstep _ ih =>
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p st'.ms) ?_ ?_
      · exact (stepCT_erasure_iff cfg prof exe ms k mid_p).mpr hstep
      · intro st' hmid
        exact ih st'.ms hmid st'.leak

/-! ### 4.2 Trace-Prefix Shift Invariance -/

theorem Directives.stepCT_shift_trace [Labels] (cfg : Config) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    (k₀ k : LeakTrace cfg.bits)
    (ret : Int64 → MachineData cfg.bits → LeakTrace cfg.bits → Prop) :
    Directives.stepCT cfg prof ds s pc (k₀ ++ k) ret ↔
      Directives.stepCT cfg prof ds s pc k (fun pc' s' k' => ret pc' s' (k₀ ++ k')) := by
  induction ds generalizing s pc k with
  | nil => exact Iff.rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s (pc + Int64.ofNat sz) k
    | byteArray bs =>
      dsimp only [Directives.stepCT]
      split
      · exact ih s (pc + Int64.ofNat sz) k
      · exact Iff.rfl
    | word n _ =>
      cases n with
      | zero => exact ih s (pc + Int64.ofNat sz) k
      | succ _ => exact Iff.rfl
    | instr i =>
      dsimp only [Directives.stepCT, Instr.interp, Kraken.Effects.All]
      cases ht : i.op.isTaken s.regs with
      | true =>
        simp only [↓reduceIte, List.append_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
        exact operation_interp_all_of_isTaken_false cfg i.op ⟨pc, pc + Int64.ofNat sz⟩ s ht
          _ _ _ _ _ _ (fun s' =>
            ih s' (pc + Int64.ofNat sz) (k ++ i.leakEvents cfg prof ⟨pc, pc + Int64.ofNat sz⟩ s))

/-- **One-Step Trace-Prefix Shift Invariance (`stepCT_shift_trace`, `<= std3`).** -/
theorem stepCT_shift_trace (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    stepCT cfg prof exe ⟨ms, k₀ ++ k⟩ Q ↔
      stepCT cfg prof exe ⟨ms, k⟩ (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) :=
  @Directives.stepCT_shift_trace exe.labels cfg prof (exe.directivesAtAddress ms.pc)
    ms.data ms.pc k₀ k (fun pc' s' k' => Q ⟨⟨s', pc'⟩, k'⟩)

/-- **Multi-Step Trace-Prefix Shift Invariance (`eventually_stepCT_shift_trace`, `<= std3`).** -/
theorem eventually_stepCT_shift_trace (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    Eventually (stepCT cfg prof exe) Q ⟨ms, k₀ ++ k⟩ ↔
      Eventually (stepCT cfg prof exe) (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) ⟨ms, k⟩ := by
  constructor
  · intro hev
    generalize hst : (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hq =>
      cases hst
      exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p ⟨st'.ms, k₀ ++ st'.leak⟩) ?_ ?_
      · exact (stepCT_shift_trace cfg prof exe ms k₀ k mid_p).mp hstep
      · intro st' hmid
        exact ih ⟨st'.ms, k₀ ++ st'.leak⟩ hmid st'.ms st'.leak rfl
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hq =>
      cases hst
      exact Eventually.done (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => ∃ k', st'.leak = k₀ ++ k' ∧ mid_p ⟨st'.ms, k'⟩) ?_ ?_
      · rw [stepCT_shift_trace cfg prof exe ms k₀ k]
        exact stepCT_mono (fun st' hm => ⟨st'.leak, rfl, hm⟩) hstep
      · rintro st' ⟨k', hk', hm⟩
        rcases st' with ⟨ms', leak'⟩
        dsimp only at hk'
        subst hk'
        exact ih ⟨ms', k'⟩ hm ms' k' rfl

/-! ### 4.3 Profile Projection (`.noZkt → .zkt`) -/

theorem Directives.stepCT_mono_profile [Labels] (cfg : Config)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    (k : LeakTrace cfg.bits)
    (ret : Int64 → MachineData cfg.bits → LeakTrace cfg.bits → Prop)
    (h : Directives.stepCT cfg .noZkt ds s pc k ret) :
    Directives.stepCT cfg .zkt ds s pc (LeakTrace.projectToZkt k)
      (fun pc' s' kZkt => ∃ kNo, LeakTrace.projectToZkt kNo = kZkt ∧ ret pc' s' kNo) := by
  induction ds generalizing s pc k with
  | nil => exact ⟨k, rfl, h⟩
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s (pc + Int64.ofNat sz) k h
    | byteArray bs =>
      dsimp only [Directives.stepCT] at h ⊢
      split at h <;> rename_i hbs
      · rw [ite_eq_left hbs]; exact ih s (pc + Int64.ofNat sz) k h
      · exact h.elim
    | word n _ =>
      cases n with
      | zero => exact ih s (pc + Int64.ofNat sz) k h
      | succ _ => exact h.elim
    | instr i =>
      dsimp only [Directives.stepCT] at h ⊢
      have hproj :
          LeakTrace.projectToZkt (k ++ i.leakEvents cfg .noZkt ⟨pc, pc + Int64.ofNat sz⟩ s) =
            LeakTrace.projectToZkt k ++ i.leakEvents cfg .zkt ⟨pc, pc + Int64.ofNat sz⟩ s := by
        rw [LeakTrace.projectToZkt_append, Instr.leakEvents_projectToZkt]
      cases ht : i.op.isTaken s.regs with
      | true =>
        rw [ht] at h
        simp only [↓reduceIte] at h ⊢
        exact Effects.All_mono (fun st' hr => ⟨_, hproj, hr⟩) _ h
      | false =>
        rw [ht] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        refine Effects.All_mono (fun st' hr => ?_) _ h
        rw [← hproj]
        exact ih st'.data (pc + Int64.ofNat sz) _ hr

/-- **One-Step Profile Projection (`stepCT_mono_profile`, `<= std3`):**
any `.noZkt` step projects onto a `.zkt` step via `LeakTrace.projectToZkt` (`ct.pdf` Def. 6.2). -/
theorem stepCT_mono_profile (cfg : Config) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : stepCT cfg .noZkt exe ⟨ms, k⟩ Q) :
    stepCT cfg .zkt exe ⟨ms, LeakTrace.projectToZkt k⟩
      (fun st' => ∃ kNo, LeakTrace.projectToZkt kNo = st'.leak ∧ Q ⟨st'.ms, kNo⟩) :=
  @Directives.stepCT_mono_profile exe.labels cfg (exe.directivesAtAddress ms.pc)
    ms.data ms.pc k (fun pc' s' k' => Q ⟨⟨s', pc'⟩, k'⟩) h

/-- **Multi-Step Profile Projection (`eventually_stepCT_mono_profile`, `<= std3`).** -/
theorem eventually_stepCT_mono_profile (cfg : Config) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : Eventually (stepCT cfg .noZkt exe) Q ⟨ms, k⟩) :
    Eventually (stepCT cfg .zkt exe)
      (fun st' => ∃ kNo, LeakTrace.projectToZkt kNo = st'.leak ∧ Q ⟨st'.ms, kNo⟩)
      ⟨ms, LeakTrace.projectToZkt k⟩ := by
  generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at h
  induction h generalizing ms k with
  | done st hq =>
    cases hst
    exact Eventually.done (⟨ms, LeakTrace.projectToZkt k⟩ : MachineStateCT cfg.bits) ⟨k, rfl, hq⟩
  | step st mid_p hstep _ ih =>
    cases hst
    refine Eventually.step (⟨ms, LeakTrace.projectToZkt k⟩ : MachineStateCT cfg.bits)
      (fun st' : MachineStateCT cfg.bits =>
        ∃ kNo, LeakTrace.projectToZkt kNo = st'.leak ∧ mid_p ⟨st'.ms, kNo⟩)
      (stepCT_mono_profile cfg exe ms k mid_p hstep) ?_
    rintro st' ⟨kNo, hproj, hmid⟩
    rcases st' with ⟨ms', leak'⟩
    dsimp only at hproj
    subst hproj
    exact ih ⟨ms', kNo⟩ hmid ms' kNo rfl

/-! ### 4.4 Configuration Monotonicity (`Config.SubConfig`) -/

theorem Directives.stepCT_mono_config [Labels] {cfg₁ cfg₂ : Config}
    (hcfg : cfg₁.SubConfig cfg₂) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg₁.bits) (pc : Int64)
    (k : LeakTrace cfg₁.bits)
    (ret : Int64 → MachineData cfg₁.bits → LeakTrace cfg₁.bits → Prop)
    (h : Directives.stepCT cfg₁ prof ds s pc k ret) :
    Directives.stepCT cfg₂ prof ds (hcfg.bits_eq ▸ s) pc (hcfg.bits_eq ▸ k)
      (hcfg.bits_eq ▸ ret) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, hm, hc⟩ := hcfg
  dsimp only at hx hm hc
  cases hx
  induction ds generalizing pc s k with
  | nil => exact h
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih (pc + Int64.ofNat sz) s k h
    | byteArray bs =>
      dsimp only [Directives.stepCT] at h ⊢
      split at h <;> rename_i hbs
      · rw [ite_eq_left hbs]; exact ih (pc + Int64.ofNat sz) s k h
      · exact h.elim
    | word n _ =>
      cases n with
      | zero => exact ih (pc + Int64.ofNat sz) s k h
      | succ _ => exact h.elim
    | instr i =>
      dsimp only [Directives.stepCT] at h ⊢
      have hleak :
          i.leakEvents { xlen := x₁, hasM := m₁, hasC := c₁ } prof ⟨pc, pc + Int64.ofNat sz⟩ s =
            i.leakEvents { xlen := x₁, hasM := m₂, hasC := c₂ } prof
              ⟨pc, pc + Int64.ofNat sz⟩ s := by
        unfold Instr.leakEvents
        exact congrArg (.execPc pc :: ·)
          (Operation.leakEvents_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
            ⟨rfl, hm, hc⟩ prof i.op ⟨pc, pc + Int64.ofNat sz⟩ s)
      rw [← hleak]
      cases ht : i.op.isTaken s.regs with
      | true =>
        rw [ht] at h
        simp only [↓reduceIte] at h ⊢
        exact Instr.interp_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
          ⟨rfl, hm, hc⟩ i s ⟨pc, pc + Int64.ofNat sz⟩ _ _ _ h
      | false =>
        rw [ht] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        have h1 := Instr.interp_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
          ⟨rfl, hm, hc⟩ i s ⟨pc, pc + Int64.ofNat sz⟩ _ _ _ h
        exact Effects.All_mono (fun st' hr => ih (pc + Int64.ofNat sz) st'.data _ hr) _ h1

/-- **One-Step Config Monotonicity (`stepCT_mono_config`, `<= std3`).** -/
theorem stepCT_mono_config {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : stepCT cfg₁ prof exe st Q) :
    stepCT cfg₂ prof exe (hcfg.bits_eq ▸ st) (hcfg.bits_eq ▸ Q) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, hm, hc⟩ := hcfg
  dsimp only at hx hm hc
  cases hx
  exact @Directives.stepCT_mono_config exe.labels ⟨x₁, m₁, c₁⟩ ⟨x₁, m₂, c₂⟩
    ⟨rfl, hm, hc⟩ prof (exe.directivesAtAddress st.ms.pc) st.ms.data st.ms.pc st.leak _ h

/-- **Multi-Step Config Monotonicity (`eventually_stepCT_mono_config`, `<= std3`).** -/
theorem eventually_stepCT_mono_config {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : Eventually (stepCT cfg₁ prof exe) Q st) :
    Eventually (stepCT cfg₂ prof exe) (hcfg.bits_eq ▸ Q) (hcfg.bits_eq ▸ st) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, hm, hc⟩ := hcfg
  dsimp only at hx hm hc
  cases hx
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    refine .step s mid_p ?_ ih
    exact stepCT_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
      ⟨rfl, hm, hc⟩ prof exe s mid_p hstep

/-! ### 4.5 Symbolic Stepping Helpers for `[WellFormedLayout p]` Programs -/

theorem Directives.stepCT_directivesAtAddress_of_zeroSizePrefix [Labels] (cfg : Config)
    (prof : CtProfile) {p : Program} [l : Layout p] {pc : Int64}
    {rest : List (Kraken.Sized Directive)}
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : MachineData cfg.bits) (k : LeakTrace cfg.bits)
    (ret : Int64 → MachineData cfg.bits → LeakTrace cfg.bits → Prop) :
    Directives.stepCT cfg prof (p.toExecutable.directivesAtAddress pc) s pc k ret ↔
      Directives.stepCT cfg prof rest s pc k ret := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Kraken.Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => exact Iff.rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    unfold Kraken.Layout.size at hz0
    rw [hd'] at hz0
    cases d' with
    | instr _ => exact absurd hz0 (Nat.ne_of_gt (l.instrSize_pos m))
    | label _ =>
      simp only [List.cons_append, Directives.stepCT, Int64.reduceOfNat, Int64.add_zero]
      exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | byteArray bs =>
      have hemp : bs.isEmpty = true := by simp [ByteArray.isEmpty, show bs.size = 0 from hz0]
      simp only [List.cons_append, Directives.stepCT, Int64.reduceOfNat, Int64.add_zero,
        hemp, ↓reduceIte]
      exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | word bytes _ =>
      have h0 : bytes = 0 := hz0
      subst h0
      simp only [List.cons_append, Directives.stepCT, Int64.reduceOfNat, Int64.add_zero]
      exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- Symbolic single-instruction stepping rule for `stepCT` on a `[WellFormedLayout p]` program:
steps over `p[k]? = some (.instr i)` by executing `i.interp` and appending `i.leakEvents`. -/
theorem stepCT_at_instr (cfg : Config) (prof : CtProfile) {p : Program} [l : WellFormedLayout p]
    {k : Nat} {i : Instr} (hd : p[k]? = some (.instr i))
    {post : MachineStateCT cfg.bits → Prop} {s : MachineData cfg.bits}
    {tr : LeakTrace cfg.bits}
    (h : letI := p.toExecutable.labels
      let span : Std.Rco Int64 := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
      let tr' := tr ++ i.leakEvents cfg prof span s
      (i.interp cfg s span
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (fun ms' =>
          Eventually (stepCT cfg prof p.toExecutable) post ⟨ms', tr'⟩)) :
    Eventually (stepCT cfg prof p.toExecutable) post ⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ := by
  have hpos : 0 < l.size k := by
    unfold Kraken.Layout.size
    rw [hd]
    exact l.instrSize_pos k
  have hc : p.toExecutable.program[k]? = some { directive := .instr i, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  let span : Std.Rco Int64 := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
  refine Eventually.step (⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ : MachineStateCT cfg.bits)
    (fun st' => Eventually (stepCT cfg prof p.toExecutable) post st') ?_ (fun _ hm => hm)
  unfold stepCT
  dsimp only
  rw [Directives.stepCT_directivesAtAddress_of_zeroSizePrefix cfg prof
    (Kraken.Program.directivesAtAddress_addrOf p hd hpos)]
  dsimp only [Directives.stepCT, Instr.interp, Kraken.Effects.All]
  rw [← hsucc]
  cases ht : i.op.isTaken s.regs with
  | true =>
    simp only [↓reduceIte]
    exact (operation_interp_all_of_isTaken_true cfg i.op span s ht
      (fun _ => .unimplemented "stepCT: unreachable fallthrough")
      (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
      (fun tgt s' => .done ⟨s', tgt⟩)
      (fun a s' => .done ⟨s', a⟩)
      (fun st' => Eventually (stepCT cfg prof p.toExecutable) post
        ⟨⟨st'.data, st'.pc⟩, tr ++ i.leakEvents cfg prof span s⟩)
      (fun ms' => Eventually (stepCT cfg prof p.toExecutable) post
        ⟨ms', tr ++ i.leakEvents cfg prof span s⟩)
      (fun _ _ => Iff.rfl)).mpr h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (operation_interp_all_of_isTaken_false cfg i.op span s ht
      (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
      (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
      (fun _ _ => .unimplemented "stepCT: unreachable jump")
      (fun a s' => .done ⟨s', a⟩)
      (fun st' => Eventually (stepCT cfg prof p.toExecutable) post
        ⟨⟨st'.data, p.toExecutable.addrOf (k + 1)⟩, tr ++ i.leakEvents cfg prof span s⟩)
      (fun ms' => Eventually (stepCT cfg prof p.toExecutable) post
        ⟨ms', tr ++ i.leakEvents cfg prof span s⟩)
      (fun _ => Iff.rfl)).mpr h

/-- Zero-size label address equality helper for stepping across `.label` directives. -/
theorem addrOf_succ_of_label {p : Program} [l : WellFormedLayout p] {k : Nat} {lbl : Label}
    (hd : p[k]? = some (.label lbl)) :
    p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  have hc : p.toExecutable.program[k]? = some { directive := .label lbl, size := 0 } := by
    simp [Kraken.Layout.apply_getElem?, Kraken.Layout.size, hd]
  simpa using p.toExecutable.addrOf_succ hc

/-! ### 4.6 Concrete Single-Step Evaluator for Testing -/

/-- Concrete deterministic single-step runner for directive-level `stepCT` (for `#guard` tests). -/
def Directives.stepCTRun [Labels] (cfg : Config) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    (k : LeakTrace cfg.bits) : Except String (MachineStateCT cfg.bits) :=
  match ds with
  | [] => .ok ⟨⟨s, pc⟩, k⟩
  | { directive, size := sz } :: ds =>
    let nextPc : Int64 := pc + Int64.ofNat sz
    let p : Std.Rco Int64 := ⟨pc, nextPc⟩
    match directive with
    | .label _ => Directives.stepCTRun cfg prof ds s nextPc k
    | .byteArray bs =>
      if bs.isEmpty then Directives.stepCTRun cfg prof ds s nextPc k
      else .error s!"stepCTRun: reached data block at {pc}"
    | .word 0 _ => Directives.stepCTRun cfg prof ds s nextPc k
    | .word _ _ => .error s!"stepCTRun: reached data word at {pc}"
    | .instr i =>
      let k' := k ++ i.leakEvents cfg prof p s
      if i.op.isTaken s.regs then
        let eff := i.interp cfg s p (fun _ => .unimplemented "unreachable")
          (fun tgt s' => .done ⟨s', tgt⟩)
        (eff.run 0).map (fun ms' => ⟨ms', k'⟩)
      else
        let eff := i.interp cfg s p (fun s' => .done ⟨s', nextPc⟩)
          (fun _ _ => .unimplemented "unreachable")
        match eff.run 0 with
        | .error msg => .error msg
        | .ok ms' => Directives.stepCTRun cfg prof ds ms'.data nextPc k'

/-- Concrete single-step runner for `Executable` under `stepCT`. -/
def Executable.stepCTRun (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) : Except String (MachineStateCT cfg.bits) :=
  letI := exe.labels
  Directives.stepCTRun cfg prof (exe.directivesAtAddress st.ms.pc) st.ms.data st.ms.pc st.leak

/-- Concrete multi-step evaluator for `Executable` under `stepCT` (bounded by `fuel`). -/
def Executable.evalCT (cfg : Config) (prof : CtProfile) (exe : Executable)
    (fuel : Nat) (st : MachineStateCT cfg.bits) (done : MachineStateCT cfg.bits → Bool) :
    Except String (MachineStateCT cfg.bits) :=
  match fuel with
  | 0 => if done st then .ok st else .error "evalCT: out of fuel"
  | fuel + 1 =>
    if done st then .ok st
    else do
      let st' ← exe.stepCTRun cfg prof st
      exe.evalCT cfg prof fuel st' done

/-! ## 5. Single-Copy Constant-Time Contract (`IsConstantTime`) & Noninterference -/

/-- Explicit-predictor single-copy constant-time + functional-correctness contract (`ct.pdf` §§1.2,
3.1): for every valid `(pub, sec)` and initial trace prefix `k₀`, execution from `mkInit pub sec`
satisfies `funcPost pub sec` and appends the exact secret-independent trace `pubLeak pub`. -/
def HasPubLeak {Pub Sec : Type} (cfg : Config) (prof : CtProfile) (exe : Executable)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop)
    (pubLeak : Pub → LeakTrace cfg.bits) : Prop :=
  ∀ (pub : Pub) (sec : Sec) (k₀ : LeakTrace cfg.bits), valid pub sec →
    Eventually (stepCT cfg prof exe)
      (fun st' => funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)
      ⟨mkInit pub sec, k₀⟩

/-- Existential single-copy constant-time contract (`ct.pdf` §§1.2, 3.1): there exists a single
leakage predictor `pubLeak : Pub → LeakTrace cfg.bits` (quantified OUTSIDE `sec`!) satisfying
`HasPubLeak`. -/
def IsConstantTime {Pub Sec : Type} (cfg : Config) (prof : CtProfile) (exe : Executable)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop) : Prop :=
  ∃ pubLeak : Pub → LeakTrace cfg.bits,
    HasPubLeak cfg prof exe mkInit valid funcPost pubLeak

/-- By trace-prefix shift invariance, proving `HasPubLeak` from empty initial trace `[]` suffices
for all initial trace prefixes `k₀`. -/
theorem HasPubLeak.of_nil {Pub Sec : Type} {cfg : Config} {prof : CtProfile} {exe : Executable}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    {pubLeak : Pub → LeakTrace cfg.bits}
    (h : ∀ pub sec, valid pub sec →
      Eventually (stepCT cfg prof exe)
        (fun st' => funcPost pub sec st'.ms ∧ st'.leak = pubLeak pub)
        ⟨mkInit pub sec, []⟩) :
    HasPubLeak cfg prof exe mkInit valid funcPost pubLeak := by
  intro pub sec k₀ hv
  have hshift := (eventually_stepCT_shift_trace cfg prof exe (mkInit pub sec) k₀ []
    (fun st' => funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)).mpr
  rw [List.append_nil] at hshift
  refine hshift (eventually_weaken _ _ _ _ ?_ (h pub sec hv))
  intro st' ⟨hf, hl⟩
  exact ⟨hf, congrArg (k₀ ++ ·) hl⟩

/-- **Two-Run Noninterference (`IsConstantTime.noninterference`, `<= std3`):**
single-copy `IsConstantTime` implies that any two valid secret inputs `sec₁, sec₂` sharing the
same public input `pub` emit the exact same leakage delta `L` while each satisfying its functional
postcondition. -/
theorem IsConstantTime.noninterference {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {exe : Executable} {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTime cfg prof exe mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    ∃ L : LeakTrace cfg.bits,
      Eventually (stepCT cfg prof exe)
        (fun st' => funcPost pub sec₁ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₁, k₀⟩ ∧
      Eventually (stepCT cfg prof exe)
        (fun st' => funcPost pub sec₂ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₂, k₀⟩ := by
  obtain ⟨pubLeak, hpub⟩ := hct
  exact ⟨pubLeak pub, hpub pub sec₁ k₀ hv₁, hpub pub sec₂ k₀ hv₂⟩

/-- Project `IsConstantTime` directly to standard functional correctness under `step1`. -/
theorem IsConstantTime.to_functional {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {exe : Executable} {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTime cfg prof exe mkInit valid funcPost)
    {pub : Pub} {sec : Sec} (hv : valid pub sec) :
    Eventually (step1 cfg exe) (funcPost pub sec) (mkInit pub sec) := by
  obtain ⟨pubLeak, hpub⟩ := hct
  rw [← eventually_stepCT_erasure_iff cfg prof exe (mkInit pub sec) []]
  exact eventually_weaken _ _ _ _ (fun _ h => h.1) (hpub pub sec [] hv)

/-- Every `.noZkt`-constant-time program is automatically `.zkt`-constant-time. -/
theorem IsConstantTime.of_noZkt {Pub Sec : Type} {cfg : Config} {exe : Executable}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTime cfg .noZkt exe mkInit valid funcPost) :
    IsConstantTime cfg .zkt exe mkInit valid funcPost := by
  obtain ⟨pubLeak, hpub⟩ := hct
  refine ⟨fun pub => LeakTrace.projectToZkt (pubLeak pub), HasPubLeak.of_nil fun pub sec hv => ?_⟩
  have hproj := eventually_stepCT_mono_profile cfg exe (mkInit pub sec) [] _ (hpub pub sec [] hv)
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨kNo, hkproj, hfp, hkNo⟩
  rw [List.nil_append] at hkNo
  exact ⟨hfp, hkproj.symm.trans (congrArg LeakTrace.projectToZkt hkNo)⟩

/-- `Config.SubConfig` monotonicity preserves `IsConstantTime`. -/
theorem IsConstantTime.mono_config {Pub Sec : Type} {cfg₁ cfg₂ : Config}
    (hcfg : cfg₁.SubConfig cfg₂) {prof : CtProfile} {exe : Executable}
    {mkInit : Pub → Sec → MachineState cfg₁.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg₁.bits → Prop}
    (hct : IsConstantTime cfg₁ prof exe mkInit valid funcPost) :
    IsConstantTime cfg₂ prof exe (hcfg.bits_eq ▸ mkInit) valid (hcfg.bits_eq ▸ funcPost) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, hm, hc⟩ := hcfg
  dsimp only at hx hm hc
  cases hx
  obtain ⟨pubLeak, hpub⟩ := hct
  exact ⟨pubLeak, fun pub sec k₀ hv =>
    eventually_stepCT_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
      ⟨rfl, hm, hc⟩ prof exe _ _ (hpub pub sec k₀ hv)⟩

/-- Instantiation of `AdmitsLeakTransform` (`ct.pdf` Def. 6.2) for RISC-V profile weakening
`.noZkt → .zkt` with `γ := LeakTrace.projectToZkt`. -/
theorem profile_noZkt_to_zkt_admitsLeakTransform (cfg : Config) (exe : Executable) :
    AdmitsLeakTransform
      (fun ms Q => Eventually (stepCT cfg .noZkt exe) (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun ms Q => Eventually (stepCT cfg .zkt exe) (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (Eq : MachineState cfg.bits → MachineState cfg.bits → Prop) := by
  refine ⟨LeakTrace.projectToZkt, fun ms t Q hEq h => ?_⟩
  subst hEq
  have hproj := eventually_stepCT_mono_profile cfg exe ms [] (fun st => Q st.ms st.leak) h
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨kNo, hkproj, hq⟩
  exact ⟨st'.ms, kNo, rfl, hq, hkproj.symm⟩

/-! ## 6. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.zkt_op_leaks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.zkt_op_leaks_iff

/-- info: 'Kraken.RISCV.stepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.stepCT_erasure_iff

/-- info: 'Kraken.RISCV.eventually_stepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.eventually_stepCT_erasure_iff

/-- info: 'Kraken.RISCV.stepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.stepCT_shift_trace

/-- info: 'Kraken.RISCV.eventually_stepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.eventually_stepCT_shift_trace

/-- info: 'Kraken.RISCV.stepCT_mono_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.stepCT_mono_profile

/-- info: 'Kraken.RISCV.stepCT_mono_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.stepCT_mono_config

/-- info: 'Kraken.RISCV.IsConstantTime.noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.IsConstantTime.noninterference

/-- info: 'Kraken.RISCV.profile_noZkt_to_zkt_admitsLeakTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.profile_noZkt_to_zkt_admitsLeakTransform

end Kraken.RISCV
