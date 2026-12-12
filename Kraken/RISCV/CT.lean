module

public import Kraken.RISCV.CTTheory
public import Kraken.RISCV.OmniSemantics

/-!
# Constant-Time Omnisemantics for RISC-V (`Kraken.RISCV.CT`)

Directive-level constant-time omnisemantics for RISC-V (RV32IM / RV64IM / RV32IMC) inside
`namespace Kraken.RISCV.CT`, aligned with:
1. The ratified **RISC-V `Zkt` (Data-Independent Execution Latency)** extension
   (RISC-V Cryptography Extensions Volume I: Scalar & Entropy Source Instructions, v1.0.1).
2. **Conoly, Erbsen, and Chlipala (PLDI 2025, arXiv:2504.15550)**:
   *Smooth, Integrated Proofs of Cryptographic Constant Time for Nondeterministic Programs and
   Compilers* (`Kraken.RISCV.CTTheory`).

## Leakage Model Summary
- `CtProfile` is a 3-bit hardware capability record `{ mulDiel, varShiftDiel, divDiel }`:
  * `CtProfile.zkt` (`{ mulDiel := true, varShiftDiel := true, divDiel := false }`):
    official ratified RISC-V `Zkt` — all 35 integer ALU, shift, and M-extension multiply
    instructions emit zero operand leakage (`Operation.leakEvents = []`), while all 8 `DIV`/`REM`/
    `*W` instructions leak full-XLEN operand values `.varOp k (s.regs.get rs1) (s.regs.get rs2)`.
  * `CtProfile.bao1x` (`{ mulDiel := true, varShiftDiel := true, divDiel := true }`):
    Bao1x `VexRiscvAxi4` microarchitecture (fixed 3-stage `Mul`, barrel shifter, fixed 33-cycle
    non-early-out `Div`).
  * `CtProfile.serialShiftEarlyOutMul` (`{ mulDiel := false, varShiftDiel := false, divDiel := false }`):
    conservative baseline without `Zkt`, where `MUL*` leak full-XLEN operands and variable shifts
    leak the masked shift amount.
- All 11 loads/stores leak ONLY `(effective_addr, width)` — never loaded or stored data values
  (formally bounded by `Operation.leakReads` + `Operation.leakEvents_congr`).
- All 6 conditional branches leak ONLY `taken : Bool`.
- `JAL` emits `.jump`; `JALR` leaks masked target `(rs1 + offset) & ~1` (including `rd = x0`).
- `FENCE` / `FENCE_I` emit structural `.fence` / `.fenceI`; `ECALL` / `EBREAK` trap.
- All RV64 `*W` variable-latency ops (`MULW`, `DIVW`, `DIVUW`, `REMW`, `REMUW`) leak **full-XLEN**
  64-bit register inputs so upper 32 bits are never silently dropped on hardware whose multiplier/
  divider inspects full register operands.
- Instruction fetch leaks `.execPc p.lower` on every directive-level step (`stepCT`) and
  `.fetch pcWord width` (`width ∈ {2, 4}`) on every byte-level step (`Kraken.RISCV.CTByteSem`).

## Hardware Leakage Obligations Beyond `Zkt`
Proving constant time at this ISA model reduces physical timing/cache security to the following
microarchitectural obligations (discharged in CT-2 for the target RTL core):
1. **Value-independent memory subsystem**: no silent-store elision, no data-memory-dependent
   prefetchers (DMP), and no value-dependent cache/bus compression or ECC timing.
2. **Outcome-only branch latency**: conditional branch execution latency and front-end flush cost
   depend only on the Boolean outcome `taken : Bool`, never on operand bit patterns.
3. **Static-timing HINT instructions**: RISC-V HINT encodings (`Zicbop` `ORI x0, ...`,
   `Zihintntl`, `Zihintpause`) execute as fixed-latency NOPs without secret-dependent cache or
   stall side effects.
4. **RVC decompression transparency**: compressed 16-bit instructions (`c.li`, `c.addi16sp`,
   `c.addi4spn`, etc.) exhibit the same operand-independent execution latency as their expanded
   32-bit equivalents (with fetch width `2` recorded in `.fetch pcWord 2`).
5. **No speculative / transient-execution leakage**: the microarchitecture is either in-order and
   non-speculative (e.g., Bao1x `VexRiscvAxi4`) or prevents secret-dependent transient side effects.
6. **MMIO and architectural faults out of scope**: MMIO peripherals and architectural traps
   (`ECALL`, `EBREAK`, misaligned accesses, unmapped memory) are precluded by omnisemantic safety
   (`Effects.All`) and are outside the leakage contract.
-/

set_option autoImplicit false

public section

namespace Kraken.RISCV.CT

open Kraken (Labels Layout WellFormedLayout)

/-! ## 1. Hardware Timing Capabilities, Exhaustive Op Classification, and Leakage Events -/

/-- Hardware data-independent execution latency (DIEL) capability profile:
- `mulDiel`: `MUL`, `MULH`, `MULHSU`, `MULHU`, `MULW` execute in data-independent latency.
- `varShiftDiel`: `SLL`, `SRL`, `SRA`, `SLLW`, `SRLW`, `SRAW` execute in data-independent latency.
- `divDiel`: `DIV`, `DIVU`, `REM`, `REMU`, `DIVW`, `DIVUW`, `REMW`, `REMUW` execute in
  data-independent latency. -/
structure CtProfile where
  mulDiel      : Bool := true
  varShiftDiel : Bool := true
  divDiel      : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace CtProfile

/-- Official ratified RISC-V `Zkt` profile: multiplies and variable shifts are DIEL; divides and
remainders are variable-latency. -/
@[expose] def zkt : CtProfile :=
  { mulDiel := true, varShiftDiel := true, divDiel := false }

/-- Bao1x `VexRiscvAxi4` microarchitectural profile: fixed 3-stage `Mul`, barrel shifter, and
fixed 33-cycle non-early-out `Div`. -/
@[expose] def bao1x : CtProfile :=
  { mulDiel := true, varShiftDiel := true, divDiel := true }

/-- Conservative baseline without `Zkt`: serial shifter, early-out multiplier, and variable-latency
divider all leak operands/shift amounts. -/
@[expose] def serialShiftEarlyOutMul : CtProfile :=
  { mulDiel := false, varShiftDiel := false, divDiel := false }

/-- Profile refinement `p₁ ⊑ p₂`: `p₂` provides at least every DIEL guarantee of `p₁`
(so `p₂` leaks at most a deterministic projection of `p₁`). -/
@[expose] def Refines (p₁ p₂ : CtProfile) : Prop :=
  (p₁.mulDiel = true → p₂.mulDiel = true) ∧
  (p₁.varShiftDiel = true → p₂.varShiftDiel = true) ∧
  (p₁.divDiel = true → p₂.divDiel = true)

theorem refines_refl (p : CtProfile) : p.Refines p :=
  ⟨id, id, id⟩

theorem refines_trans {p₁ p₂ p₃ : CtProfile} (h₁₂ : p₁.Refines p₂) (h₂₃ : p₂.Refines p₃) :
    p₁.Refines p₃ :=
  ⟨fun h => h₂₃.1 (h₁₂.1 h), fun h => h₂₃.2.1 (h₁₂.2.1 h), fun h => h₂₃.2.2 (h₁₂.2.2 h)⟩

theorem serialShiftEarlyOutMul_refines_zkt : serialShiftEarlyOutMul.Refines zkt :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem zkt_refines_bao1x : zkt.Refines bao1x :=
  ⟨fun _ => rfl, fun _ => rfl, fun h => Bool.noConfusion h⟩

end CtProfile

/-- Variable-latency arithmetic operation tag (covering both XLEN and RV64 `*W` operations; all
emit full-XLEN register operands when not DIEL). -/
inductive VarOpKind where
  | div | divu | rem | remu
  | divw | divuw | remw | remuw
  | mul | mulh | mulhsu | mulhu | mulw
  deriving DecidableEq

/-- `true` iff `k` is an M-extension multiply tag (`false` iff divide/remainder). -/
@[expose] def VarOpKind.isMul (k : VarOpKind) : Bool :=
  match k with
  | .div => false   | .divu => false | .rem => false  | .remu => false
  | .divw => false  | .divuw => false | .remw => false | .remuw => false
  | .mul => true    | .mulh => true  | .mulhsu => true | .mulhu => true | .mulw => true

/-- Variable-amount shift operation tag (emitted when `prof.varShiftDiel = false`). -/
inductive ShiftOpKind where
  | sll | srl | sra
  | sllw | srlw | sraw
  deriving DecidableEq

/-- `true` iff `k` is a 32-bit RV64 `*W` variable shift (`shamt = rs2 % 32`). -/
@[expose] def ShiftOpKind.isWord (k : ShiftOpKind) : Bool :=
  match k with
  | .sll => false | .srl => false | .sra => false
  | .sllw => true | .srlw => true | .sraw => true

/-- Exhaustive 12-way timing-channel classification carrying each operation's exact leakage-relevant
syntactic operands (single source of truth for `isSilent`, `leakReads`, `leakEvents`, and
`zkt_op_leak_spec`). -/
inductive CtOpClass where
  /-- Base ALU & immediate shifts (24 ops: always silent under every `CtProfile`). -/
  | baseAlu
  /-- Variable-amount shifts (6 ops: silent iff `prof.varShiftDiel`). -/
  | varShift (k : ShiftOpKind) (rs2 : Reg)
  /-- M-extension multiplies (5 ops: silent iff `prof.mulDiel`). -/
  | mul (k : VarOpKind) (rs1 rs2 : Reg)
  /-- M-extension divides/remainders (8 ops: silent iff `prof.divDiel`). -/
  | div (k : VarOpKind) (rs1 rs2 : Reg)
  /-- Memory load leaking `(src.eval, mw)` only (7 ops). -/
  | memLoad (src : MemExpr) (mw : MemWidth)
  /-- Memory store leaking `(dst.eval, mw)` only (4 ops). -/
  | memStore (dst : MemExpr) (mw : MemWidth)
  /-- Conditional branch leaking `taken : Bool` only (6 ops). -/
  | condBranch (rs1 rs2 : Reg) (target : ConstExpr)
  /-- Unconditional PC-relative jump leaking structural `.jump` (1 op: `JAL`). -/
  | uncondJump
  /-- Indirect jump leaking masked target `(rs1 + offset) & ~1` (1 op: `JALR`). -/
  | indirectJump (rs1 : Reg) (offset : ConstExpr)
  /-- Data memory ordering barrier (1 op: `FENCE`). -/
  | fence
  /-- Instruction-fetch ordering barrier (1 op: `FENCE_I`). -/
  | fenceI
  /-- Architectural environment trap (2 ops: `ECALL`, `EBREAK`). -/
  | trap
  /-- RV32A load-reserved / AMO memory access leaking `rs1` (`LR_W`, `AMO_W`). -/
  | atomic (rs1 : Reg)
  /-- RV32A store-conditional leaking `(rs1, s.csrs.lrRes)` (`SC_W`). -/
  | sc (rs1 : Reg)
  /-- Zicsr read-modify-write leaking CSR address (6 ops: `CSRRW`..`CSRRCI`). -/
  | csr (addr : BitVec 12)
  /-- Machine-mode trap return leaking masked `mepc` (1 op: `MRET`). -/
  | mret
  /-- Wait for interrupt (1 op: `WFI`). -/
  | wfi
  /-- Bao1x L1 data-cache flush (1 op: `CFLUSH_D_L1`). -/
  | cflush

/-- Exact per-constructor timing-channel classification for every one of the 66 `Operation`
constructors (individual constructor arms, zero multi-arity `|` grouping). -/
@[expose] def _root_.Kraken.RISCV.Operation.ctClass (op : Operation) : CtOpClass :=
  match op with
  | .LUI _ _ => .baseAlu           | .AUIPC _ _ => .baseAlu
  | .JAL _ _ => .uncondJump        | .JALR _ rs1 off => .indirectJump rs1 off
  | .BEQ rs1 rs2 tgt => .condBranch rs1 rs2 tgt  | .BNE rs1 rs2 tgt => .condBranch rs1 rs2 tgt
  | .BLT rs1 rs2 tgt => .condBranch rs1 rs2 tgt  | .BGE rs1 rs2 tgt => .condBranch rs1 rs2 tgt
  | .BLTU rs1 rs2 tgt => .condBranch rs1 rs2 tgt | .BGEU rs1 rs2 tgt => .condBranch rs1 rs2 tgt
  | .LB _ src => .memLoad src .W8  | .LH _ src => .memLoad src .W16
  | .LW _ src => .memLoad src .W32 | .LD _ src => .memLoad src .W64
  | .LBU _ src => .memLoad src .W8 | .LHU _ src => .memLoad src .W16
  | .LWU _ src => .memLoad src .W32
  | .SB _ dst => .memStore dst .W8 | .SH _ dst => .memStore dst .W16
  | .SW _ dst => .memStore dst .W32 | .SD _ dst => .memStore dst .W64
  | .ADDI _ _ _ => .baseAlu  | .SLTI _ _ _ => .baseAlu  | .SLTIU _ _ _ => .baseAlu
  | .XORI _ _ _ => .baseAlu  | .ORI _ _ _ => .baseAlu   | .ANDI _ _ _ => .baseAlu
  | .SLLI _ _ _ => .baseAlu  | .SRLI _ _ _ => .baseAlu  | .SRAI _ _ _ => .baseAlu
  | .ADDIW _ _ _ => .baseAlu | .SLLIW _ _ _ => .baseAlu | .SRLIW _ _ _ => .baseAlu
  | .SRAIW _ _ _ => .baseAlu
  | .ADD _ _ _ => .baseAlu   | .SUB _ _ _ => .baseAlu   | .SLL _ _ rs2 => .varShift .sll rs2
  | .SLT _ _ _ => .baseAlu   | .SLTU _ _ _ => .baseAlu  | .XOR _ _ _ => .baseAlu
  | .SRL _ _ rs2 => .varShift .srl rs2 | .SRA _ _ rs2 => .varShift .sra rs2
  | .OR _ _ _ => .baseAlu    | .AND _ _ _ => .baseAlu
  | .ADDW _ _ _ => .baseAlu  | .SUBW _ _ _ => .baseAlu
  | .SLLW _ _ rs2 => .varShift .sllw rs2 | .SRLW _ _ rs2 => .varShift .srlw rs2
  | .SRAW _ _ rs2 => .varShift .sraw rs2
  | .MUL _ rs1 rs2 => .mul .mul rs1 rs2       | .MULH _ rs1 rs2 => .mul .mulh rs1 rs2
  | .MULHSU _ rs1 rs2 => .mul .mulhsu rs1 rs2 | .MULHU _ rs1 rs2 => .mul .mulhu rs1 rs2
  | .DIV _ rs1 rs2 => .div .div rs1 rs2       | .DIVU _ rs1 rs2 => .div .divu rs1 rs2
  | .REM _ rs1 rs2 => .div .rem rs1 rs2       | .REMU _ rs1 rs2 => .div .remu rs1 rs2
  | .MULW _ rs1 rs2 => .mul .mulw rs1 rs2     | .DIVW _ rs1 rs2 => .div .divw rs1 rs2
  | .DIVUW _ rs1 rs2 => .div .divuw rs1 rs2   | .REMW _ rs1 rs2 => .div .remw rs1 rs2
  | .REMUW _ rs1 rs2 => .div .remuw rs1 rs2
  | .FENCE _ _ => .fence | .FENCE_I => .fenceI | .ECALL => .trap | .EBREAK => .trap
  | .LR_W _ rs1 => .atomic rs1 | .SC_W _ rs1 _ => .sc rs1 | .AMO_W _ _ rs1 _ => .atomic rs1
  | .CSRRW _ _ csr => .csr csr | .CSRRS _ _ csr => .csr csr | .CSRRC _ _ csr => .csr csr
  | .CSRRWI _ _ csr => .csr csr | .CSRRSI _ _ csr => .csr csr | .CSRRCI _ _ csr => .csr csr
  | .MRET => .mret | .WFI => .wfi | .CFLUSH_D_L1 => .cflush
  | .ANDN _ _ _ | .ORN _ _ _ | .XNOR _ _ _
  | .CLZ _ _ | .CTZ _ _ | .CPOP _ _
  | .MAX _ _ _ | .MAXU _ _ _ | .MIN _ _ _ | .MINU _ _ _
  | .SEXT_B _ _ | .SEXT_H _ _ | .ZEXT_H _ _
  | .ROL _ _ _ | .ROR _ _ _ | .RORI _ _ _ | .ORC_B _ _ | .REV8 _ _
  | .SH1ADD _ _ _ | .SH2ADD _ _ _ | .SH3ADD _ _ _
  | .BCLR _ _ _ | .BEXT _ _ _ | .BINV _ _ _ | .BSET _ _ _
  | .BCLRI _ _ _ | .BEXTI _ _ _ | .BINVI _ _ _ | .BSETI _ _ _
  | .BREV8 _ _ | .ZIP _ _ | .UNZIP _ _ | .PACK _ _ _ | .PACKH _ _ _
  | .CLMUL _ _ _ | .CLMULH _ _ _
  | .CZERO_EQZ _ _ _ | .CZERO_NEZ _ _ _ => .baseAlu

/-- `true` iff `op` is silent (emits zero non-fetch leakage events and is not a trap) under
timing profile `prof`. Structural non-data-dependent ops (`JAL`, `FENCE`, `FENCE_I`) emit their
structural event and therefore have `isSilent = false`. -/
@[expose] def _root_.Kraken.RISCV.Operation.isSilent (prof : CtProfile) (op : Operation) : Bool :=
  match op.ctClass with
  | .baseAlu => true            | .varShift _ _ => prof.varShiftDiel
  | .mul _ _ _ => prof.mulDiel  | .div _ _ _ => prof.divDiel
  | .memLoad _ _ => false       | .memStore _ _ => false
  | .condBranch _ _ _ => false  | .uncondJump => false
  | .indirectJump _ _ => false  | .fence => false
  | .fenceI => false            | .trap => false
  | .atomic _ => false          | .sc _ => false          | .csr _ => false
  | .mret => false              | .wfi => false
  | .cflush => false

/-- `true` iff `op` belongs to the ratified RISC-V `Zkt` data-independent execution latency class
(all 35 integer computational, shift, and M-extension multiply instructions). -/
@[expose] def _root_.Kraken.RISCV.Operation.isZktDataIndep (op : Operation) : Bool :=
  op.isSilent .zkt

/-- `true` iff `op` is architecturally enabled (and not an unconditional trap) under `cfg`.
Matches the configuration and shift-range checks of `Operation.interp`. -/
@[expose] def _root_.Kraken.RISCV.Operation.isEnabled (cfg : Config) (op : Operation) : Bool :=
  match op with
  | .LUI _ _ => true   | .AUIPC _ _ => true | .JAL _ _ => true   | .JALR _ _ _ => true
  | .BEQ _ _ _ => true | .BNE _ _ _ => true | .BLT _ _ _ => true | .BGE _ _ _ => true
  | .BLTU _ _ _ => true | .BGEU _ _ _ => true
  | .LB _ _ => true    | .LH _ _ => true    | .LW _ _ => true    | .LD _ _ => cfg.xlen == .RV64
  | .LBU _ _ => true   | .LHU _ _ => true   | .LWU _ _ => cfg.xlen == .RV64
  | .SB _ _ => true    | .SH _ _ => true    | .SW _ _ => true    | .SD _ _ => cfg.xlen == .RV64
  | .ADDI _ _ _ => true | .SLTI _ _ _ => true | .SLTIU _ _ _ => true
  | .XORI _ _ _ => true | .ORI _ _ _ => true  | .ANDI _ _ _ => true
  | .SLLI _ _ sh => decide (sh < cfg.bits) | .SRLI _ _ sh => decide (sh < cfg.bits)
  | .SRAI _ _ sh => decide (sh < cfg.bits)
  | .ADDIW _ _ _ => cfg.xlen == .RV64
  | .SLLIW _ _ sh => (cfg.xlen == .RV64) && decide (sh < 32)
  | .SRLIW _ _ sh => (cfg.xlen == .RV64) && decide (sh < 32)
  | .SRAIW _ _ sh => (cfg.xlen == .RV64) && decide (sh < 32)
  | .ADD _ _ _ => true  | .SUB _ _ _ => true  | .SLL _ _ _ => true  | .SLT _ _ _ => true
  | .SLTU _ _ _ => true | .XOR _ _ _ => true  | .SRL _ _ _ => true  | .SRA _ _ _ => true
  | .OR _ _ _ => true   | .AND _ _ _ => true
  | .ADDW _ _ _ => cfg.xlen == .RV64  | .SUBW _ _ _ => cfg.xlen == .RV64
  | .SLLW _ _ _ => cfg.xlen == .RV64  | .SRLW _ _ _ => cfg.xlen == .RV64
  | .SRAW _ _ _ => cfg.xlen == .RV64
  | .MUL _ _ _ => cfg.hasM    | .MULH _ _ _ => cfg.hasM
  | .MULHSU _ _ _ => cfg.hasM | .MULHU _ _ _ => cfg.hasM
  | .DIV _ _ _ => cfg.hasM    | .DIVU _ _ _ => cfg.hasM
  | .REM _ _ _ => cfg.hasM    | .REMU _ _ _ => cfg.hasM
  | .MULW _ _ _ => cfg.hasM && (cfg.xlen == .RV64)
  | .DIVW _ _ _ => cfg.hasM && (cfg.xlen == .RV64)
  | .DIVUW _ _ _ => cfg.hasM && (cfg.xlen == .RV64)
  | .REMW _ _ _ => cfg.hasM && (cfg.xlen == .RV64)
  | .REMUW _ _ _ => cfg.hasM && (cfg.xlen == .RV64)
  | .FENCE _ _ => true | .FENCE_I => true | .ECALL => false | .EBREAK => false
  | .LR_W _ _ => cfg.hasA | .SC_W _ _ _ => cfg.hasA | .AMO_W _ _ _ _ => cfg.hasA
  | .CSRRW _ _ csr => cfg.hasZicsr && csrAccessible cfg.priv csr true
  | .CSRRS _ rs1 csr => cfg.hasZicsr && csrAccessible cfg.priv csr (rs1 != .x0)
  | .CSRRC _ rs1 csr => cfg.hasZicsr && csrAccessible cfg.priv csr (rs1 != .x0)
  | .CSRRWI _ _ csr => cfg.hasZicsr && csrAccessible cfg.priv csr true
  | .CSRRSI _ uimm csr => cfg.hasZicsr && csrAccessible cfg.priv csr (uimm % 32 != 0)
  | .CSRRCI _ uimm csr => cfg.hasZicsr && csrAccessible cfg.priv csr (uimm % 32 != 0)
  | .MRET => cfg.priv == .M | .WFI => cfg.priv == .M | .CFLUSH_D_L1 => cfg.hasCflush
  | .ANDN _ _ _ | .ORN _ _ _ | .XNOR _ _ _
  | .CLZ _ _ | .CTZ _ _ | .CPOP _ _
  | .MAX _ _ _ | .MAXU _ _ _ | .MIN _ _ _ | .MINU _ _ _
  | .SEXT_B _ _ | .SEXT_H _ _
  | .ROL _ _ _ | .ROR _ _ _ | .ORC_B _ _ | .REV8 _ _ => cfg.hasZbb
  | .ZEXT_H _ _ => cfg.hasZbb || cfg.hasZbkb
  | .RORI _ _ sh => cfg.hasZbb && decide (sh < cfg.bits)
  | .SH1ADD _ _ _ | .SH2ADD _ _ _ | .SH3ADD _ _ _ => cfg.hasZba
  | .BCLR _ _ _ | .BEXT _ _ _ | .BINV _ _ _ | .BSET _ _ _ => cfg.hasZbs
  | .BCLRI _ _ sh | .BEXTI _ _ sh | .BINVI _ _ sh | .BSETI _ _ sh =>
    cfg.hasZbs && decide (sh < cfg.bits)
  | .BREV8 _ _ | .PACK _ _ _ | .PACKH _ _ _ => cfg.hasZbkb
  | .ZIP _ _ | .UNZIP _ _ => cfg.hasZbkb && (cfg.xlen == .RV32)
  | .CLMUL _ _ _ | .CLMULH _ _ _ => cfg.hasZbkc
  | .CZERO_EQZ _ _ _ | .CZERO_NEZ _ _ _ => cfg.hasZicond

/-- Exact Boolean control-flow predicate matching `Operation.interp`: `true` iff `op` transfers
control through the `jmp` continuation (`JAL`, `JALR`, or taken conditional branch). -/
@[expose] def _root_.Kraken.RISCV.Operation.isTaken {w : Nat} (op : Operation)
    (regs : RegFile w) : Bool :=
  match op with
  | .LUI _ _ => false  | .AUIPC _ _ => false | .JAL _ _ => true | .JALR _ _ _ => true
  | .BEQ rs1 rs2 _ => regs.get rs1 == regs.get rs2
  | .BNE rs1 rs2 _ => regs.get rs1 != regs.get rs2
  | .BLT rs1 rs2 _ => (regs.get rs1).slt (regs.get rs2)
  | .BGE rs1 rs2 _ => !(regs.get rs1).slt (regs.get rs2)
  | .BLTU rs1 rs2 _ => (regs.get rs1).ult (regs.get rs2)
  | .BGEU rs1 rs2 _ => !(regs.get rs1).ult (regs.get rs2)
  | .LB _ _ => false    | .LH _ _ => false    | .LW _ _ => false    | .LD _ _ => false
  | .LBU _ _ => false   | .LHU _ _ => false   | .LWU _ _ => false
  | .SB _ _ => false    | .SH _ _ => false    | .SW _ _ => false    | .SD _ _ => false
  | .ADDI _ _ _ => false | .SLTI _ _ _ => false | .SLTIU _ _ _ => false
  | .XORI _ _ _ => false | .ORI _ _ _ => false  | .ANDI _ _ _ => false
  | .SLLI _ _ _ => false | .SRLI _ _ _ => false | .SRAI _ _ _ => false
  | .ADDIW _ _ _ => false | .SLLIW _ _ _ => false | .SRLIW _ _ _ => false | .SRAIW _ _ _ => false
  | .ADD _ _ _ => false  | .SUB _ _ _ => false  | .SLL _ _ _ => false  | .SLT _ _ _ => false
  | .SLTU _ _ _ => false | .XOR _ _ _ => false  | .SRL _ _ _ => false  | .SRA _ _ _ => false
  | .OR _ _ _ => false   | .AND _ _ _ => false
  | .ADDW _ _ _ => false | .SUBW _ _ _ => false | .SLLW _ _ _ => false | .SRLW _ _ _ => false
  | .SRAW _ _ _ => false
  | .MUL _ _ _ => false  | .MULH _ _ _ => false | .MULHSU _ _ _ => false | .MULHU _ _ _ => false
  | .DIV _ _ _ => false  | .DIVU _ _ _ => false | .REM _ _ _ => false  | .REMU _ _ _ => false
  | .MULW _ _ _ => false | .DIVW _ _ _ => false | .DIVUW _ _ _ => false | .REMW _ _ _ => false
  | .REMUW _ _ _ => false
  | .FENCE _ _ => false  | .FENCE_I => false    | .ECALL => false      | .EBREAK => false
  | .LR_W _ _ => false   | .SC_W _ _ _ => false | .AMO_W _ _ _ _ => false
  | .CSRRW _ _ _ => false | .CSRRS _ _ _ => false | .CSRRC _ _ _ => false
  | .CSRRWI _ _ _ => false | .CSRRSI _ _ _ => false | .CSRRCI _ _ _ => false
  | .MRET => true        | .WFI => false        | .CFLUSH_D_L1 => false
  | .ANDN _ _ _ | .ORN _ _ _ | .XNOR _ _ _
  | .CLZ _ _ | .CTZ _ _ | .CPOP _ _
  | .MAX _ _ _ | .MAXU _ _ _ | .MIN _ _ _ | .MINU _ _ _
  | .SEXT_B _ _ | .SEXT_H _ _ | .ZEXT_H _ _
  | .ROL _ _ _ | .ROR _ _ _ | .RORI _ _ _ | .ORC_B _ _ | .REV8 _ _
  | .SH1ADD _ _ _ | .SH2ADD _ _ _ | .SH3ADD _ _ _
  | .BCLR _ _ _ | .BEXT _ _ _ | .BINV _ _ _ | .BSET _ _ _
  | .BCLRI _ _ _ | .BEXTI _ _ _ | .BINVI _ _ _ | .BSETI _ _ _
  | .BREV8 _ _ | .ZIP _ _ | .UNZIP _ _ | .PACK _ _ _ | .PACKH _ _ _
  | .CLMUL _ _ _ | .CLMULH _ _ _
  | .CZERO_EQZ _ _ _ | .CZERO_NEZ _ _ _ => false

/-- Branch target expression of a conditional branch instruction (`none` for non-branches). -/
@[expose] def _root_.Kraken.RISCV.Operation.branchTarget? (op : Operation) : Option ConstExpr :=
  match op.ctClass with
  | .condBranch _ _ target => some target
  | .baseAlu => none | .varShift _ _ => none | .mul _ _ _ => none | .div _ _ _ => none
  | .memLoad _ _ => none | .memStore _ _ => none | .uncondJump => none
  | .indirectJump _ _ => none | .fence => none | .fenceI => none | .trap => none
  | .atomic _ => none | .sc _ => none | .csr _ => none | .mret => none | .wfi => none | .cflush => none

/-- Upper bound on registers whose values can affect `Operation.leakEvents` under profile `prof`.
Crucially:
- Loads & stores return `[base]` ONLY — formally certifying stores NEVER leak `rs2` data.
- Conditional branches return `[rs1, rs2]`; `JALR` returns `[rs1]`.
- Variable shifts return `[rs2]` only when `prof.varShiftDiel = false`.
- Multiplies return `[rs1, rs2]` only when `prof.mulDiel = false`.
- Divides/remainders return `[rs1, rs2]` only when `prof.divDiel = false`.
- Base ALU, `JAL`, `FENCE`, `FENCE_I`, traps return `[]`. -/
@[expose] def _root_.Kraken.RISCV.Operation.leakReads (prof : CtProfile)
    (op : Operation) : List Reg :=
  match op.ctClass with
  | .baseAlu => []
  | .varShift _ rs2 => if prof.varShiftDiel then [] else [rs2]
  | .mul _ rs1 rs2 => if prof.mulDiel then [] else [rs1, rs2]
  | .div _ rs1 rs2 => if prof.divDiel then [] else [rs1, rs2]
  | .memLoad src _ => [src.base]
  | .memStore dst _ => [dst.base]
  | .condBranch rs1 rs2 _ => [rs1, rs2]
  | .uncondJump => []
  | .indirectJump rs1 _ => [rs1]
  | .fence => []
  | .fenceI => []
  | .trap => []
  | .atomic rs1 => [rs1]
  | .sc rs1 => [rs1]
  | .csr _ => []
  | .mret => []
  | .wfi => []
  | .cflush => []

/-- Architectural and microarchitectural side-channel leakage event for `w`-bit RISC-V (`w = 32`
for RV32, `w = 64` for RV64). -/
inductive LeakEvent (w : Nat) where
  | execPc   (pc : Int64)
  | fetch    (pc : BitVec w) (width : Nat)
  | load     (addr : BitVec w) (mw : MemWidth)
  | store    (addr : BitVec w) (mw : MemWidth)
  | branch   (taken : Bool)
  | jump
  | jalr     (target : BitVec w)
  | varOp    (op : VarOpKind) (lhs rhs : BitVec w)
  | varShift (op : ShiftOpKind) (shamt : Nat)
  | fence
  | fenceI
  | atomic   (addr : BitVec w)
  | sc       (addr : BitVec w) (reserved : Bool)
  | csr      (addr : BitVec 12)
  | mret     (target : BitVec w)
  | wfi
  | cflush
  deriving DecidableEq

/-- Chronological leakage trace accumulated along a RISC-V execution. -/
abbrev LeakTrace (w : Nat) := List (LeakEvent w)

/-- `true` iff event `e` is a byte-level instruction fetch marker `.fetch pc width`. -/
@[expose] def LeakEvent.isFetch {w : Nat} (e : LeakEvent w) : Bool :=
  match e with
  | .execPc _ => false | .fetch _ _ => true  | .load _ _ => false  | .store _ _ => false
  | .branch _ => false | .jump => false      | .jalr _ => false    | .varOp _ _ _ => false
  | .varShift _ _ => false | .fence => false | .fenceI => false
  | .atomic _ => false | .sc _ _ => false | .csr _ => false | .mret _ => false | .wfi => false | .cflush => false

/-- `true` iff event `e` can be emitted under timing profile `prof`. -/
@[expose] def LeakEvent.emittedUnder {w : Nat} (prof : CtProfile) (e : LeakEvent w) : Bool :=
  match e with
  | .execPc _ => true  | .fetch _ _ => true  | .load _ _ => true   | .store _ _ => true
  | .branch _ => true  | .jump => true       | .jalr _ => true
  | .varOp k _ _ => if k.isMul then !prof.mulDiel else !prof.divDiel
  | .varShift _ _ => !prof.varShiftDiel
  | .fence => true     | .fenceI => true
  | .atomic _ => true  | .sc _ _ => true  | .csr _ => true | .mret _ => true | .wfi => true | .cflush => true

/-- General leakage-transformation projection (`ct.pdf` Def. 6.2) projecting any trace onto a
more-DIEL profile `prof` (`p₁.Refines prof`). -/
@[expose] def LeakTrace.project {w : Nat} (prof : CtProfile) (tr : LeakTrace w) : LeakTrace w :=
  tr.filter (LeakEvent.emittedUnder prof)

theorem LeakTrace.project_nil {w : Nat} (prof : CtProfile) :
    LeakTrace.project prof ([] : LeakTrace w) = [] := rfl

theorem LeakTrace.project_append {w : Nat} (prof : CtProfile) (k₁ k₂ : LeakTrace w) :
    LeakTrace.project prof (k₁ ++ k₂) =
      LeakTrace.project prof k₁ ++ LeakTrace.project prof k₂ := by
  simp only [LeakTrace.project, List.filter_append]

theorem LeakTrace.project_idemp {w : Nat} (prof : CtProfile) (k : LeakTrace w) :
    LeakTrace.project prof (LeakTrace.project prof k) = LeakTrace.project prof k := by
  induction k with
  | nil => rfl
  | cons e rest ih =>
    unfold LeakTrace.project at ih ⊢
    cases h : e.emittedUnder prof <;> simp [h, ih]

theorem LeakEvent.emittedUnder_of_refines {w : Nat} {p₁ p₂ : CtProfile}
    (h : p₁.Refines p₂) (e : LeakEvent w) (he : e.emittedUnder p₂ = true) :
    e.emittedUnder p₁ = true := by
  rcases p₁ with ⟨m₁, s₁, d₁⟩; rcases p₂ with ⟨m₂, s₂, d₂⟩
  obtain ⟨hm, hs, hd⟩ := h; dsimp only at hm hs hd
  cases e with
  | varOp k _ _ =>
    dsimp only [LeakEvent.emittedUnder] at he ⊢
    cases hmul : k.isMul with
    | true => rw [hmul] at he; cases m₁ with | false => rfl | true => rw [hm rfl] at he; cases he
    | false => rw [hmul] at he; cases d₁ with | false => rfl | true => rw [hd rfl] at he; cases he
  | varShift _ _ =>
    dsimp only [LeakEvent.emittedUnder] at he ⊢
    cases s₁ with | false => rfl | true => rw [hs rfl] at he; cases he
  | _ => rfl

theorem LeakTrace.project_project_of_refines {w : Nat} {p₁ p₂ : CtProfile}
    (h : p₁.Refines p₂) (k : LeakTrace w) :
    LeakTrace.project p₂ (LeakTrace.project p₁ k) = LeakTrace.project p₂ k := by
  induction k with
  | nil => rfl
  | cons e rest ih =>
    unfold LeakTrace.project at ih ⊢
    cases h₂ : e.emittedUnder p₂ with
    | true =>
      have h₁ := LeakEvent.emittedUnder_of_refines h e h₂
      simp only [List.filter_cons, h₁, h₂, ↓reduceIte, ih]
    | false =>
      cases h₁ : e.emittedUnder p₁ with
      | true => simp only [List.filter_cons, h₁, h₂, ↓reduceIte, ih]
      | false => simp only [List.filter_cons, h₁, h₂, Bool.false_eq_true, ↓reduceIte, ih]

/-! ## 2. Instruction Leakage (`Operation.leakEvents`) & Semantic-Adequacy Audit Suite -/

/-- Leakage events emitted by executing `op` in pre-state `s` at instruction span `p` under
configuration `cfg` and timing profile `prof`. -/
@[expose] def _root_.Kraken.RISCV.Operation.leakEvents [Labels] (cfg : Config) (prof : CtProfile)
    (op : Operation) (p : Std.Rco Int64) (s : MachineData cfg.bits) : LeakTrace cfg.bits :=
  match op.ctClass with
  | .baseAlu => []
  | .varShift k rs2 =>
    if prof.varShiftDiel then []
    else [.varShift k ((s.regs.get rs2).toNat % (if k.isWord then 32 else cfg.bits))]
  | .mul k rs1 rs2 =>
    if prof.mulDiel then []
    else [.varOp k (s.regs.get rs1) (s.regs.get rs2)]
  | .div k rs1 rs2 =>
    if prof.divDiel then []
    else [.varOp k (s.regs.get rs1) (s.regs.get rs2)]
  | .memLoad src mw => [.load (src.eval s.regs p) mw]
  | .memStore dst mw => [.store (dst.eval s.regs p) mw]
  | .condBranch _ _ _ => [.branch (op.isTaken s.regs)]
  | .uncondJump => [.jump]
  | .indirectJump rs1 offset =>
    let base := s.regs.get rs1
    let off := (offset.interp! p).toBitVec.setWidth cfg.bits
    [.jalr ((base + off) &&& ~~~1#(cfg.bits))]
  | .fence => [.fence]
  | .fenceI => [.fenceI]
  | .trap => []
  | .atomic rs1 => [.atomic (s.regs.get rs1)]
  | .sc rs1 => [.sc (s.regs.get rs1) s.csrs.lrRes]
  | .csr addr => [.csr addr]
  | .mret => [.mret (s.csrs.mepc &&& ~~~1#(cfg.bits))]
  | .wfi => [.wfi]
  | .cflush => [.cflush]

/-- Directive-level instruction leakage: `.execPc p.lower` followed by `Operation.leakEvents`. -/
@[expose] def _root_.Kraken.RISCV.Instr.leakEvents [Labels] (cfg : Config) (prof : CtProfile)
    (i : Instr) (p : Std.Rco Int64) (s : MachineData cfg.bits) : LeakTrace cfg.bits :=
  .execPc p.lower :: i.op.leakEvents cfg prof p s

/-- Directive leakage: `i.leakEvents` for `.instr i`, `[]` for labels and data directives. -/
@[expose] def _root_.Kraken.RISCV.Directive.leakEvents [Labels] (cfg : Config) (prof : CtProfile)
    (d : Directive) (p : Std.Rco Int64) (s : MachineData cfg.bits) : LeakTrace cfg.bits :=
  match d with
  | .instr i => i.leakEvents cfg prof p s
  | .label _ => []
  | .byteArray _ => []
  | .word _ _ => []

/-- **Upper-Bound Register-Read Congruence (`Operation.leakEvents_congr`, `<= std3`):**
`op.leakEvents` depends ONLY on registers listed in `op.leakReads prof` (and NEVER on `dmem`
or unreferenced registers — in particular, stores NEVER leak `rs2`!). -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_congr [Labels] (cfg : Config) (prof : CtProfile)
    (op : Operation) (p : Std.Rco Int64) (s₁ s₂ : MachineData cfg.bits)
    (h : ∀ r ∈ op.leakReads prof, s₁.regs.get r = s₂.regs.get r)
    (hCsr : s₁.csrs = s₂.csrs := by rfl) :
    op.leakEvents cfg prof p s₁ = op.leakEvents cfg prof p s₂ := by
  unfold Operation.leakEvents
  unfold Operation.leakReads at h
  cases hcls : op.ctClass with
  | baseAlu | uncondJump | fence | fenceI | trap | csr _ | wfi | cflush => rfl
  | mret => dsimp only; rw [hCsr]
  | atomic rs1 =>
    rw [hcls] at h
    have hr : s₁.regs.get rs1 = s₂.regs.get rs1 := h rs1 List.mem_cons_self
    dsimp only; rw [hr]
  | sc rs1 =>
    rw [hcls] at h
    have hr : s₁.regs.get rs1 = s₂.regs.get rs1 := h rs1 List.mem_cons_self
    dsimp only; rw [hr, hCsr]
  | varShift k rs2 =>
    rw [hcls] at h
    cases hsh : prof.varShiftDiel with
    | true => rfl
    | false =>
      rw [hsh] at h
      have hr : s₁.regs.get rs2 = s₂.regs.get rs2 := h rs2 List.mem_cons_self
      dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hr]
  | mul k rs1 rs2 =>
    rw [hcls] at h
    cases hm : prof.mulDiel with
    | true => rfl
    | false =>
      rw [hm] at h
      have h1 := h rs1 List.mem_cons_self
      have h2 := h rs2 (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [h1, h2]
  | div k rs1 rs2 =>
    rw [hcls] at h
    cases hd : prof.divDiel with
    | true => rfl
    | false =>
      rw [hd] at h
      have h1 := h rs1 List.mem_cons_self
      have h2 := h rs2 (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [h1, h2]
  | memLoad src mw =>
    rw [hcls] at h
    have hb := h src.base List.mem_cons_self
    dsimp only [MemExpr.eval]; rw [hb]
  | memStore dst mw =>
    rw [hcls] at h
    have hb := h dst.base List.mem_cons_self
    dsimp only [MemExpr.eval]; rw [hb]
  | condBranch rs1 rs2 _ =>
    rw [hcls] at h
    have h1 := h rs1 List.mem_cons_self
    have h2 := h rs2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have ht : op.isTaken s₁.regs = op.isTaken s₂.regs := by
      cases op <;> dsimp only [Operation.ctClass] at hcls
      all_goals try cases hcls
      all_goals dsimp only [Operation.isTaken]; rw [h1, h2]
    dsimp only; rw [ht]
  | indirectJump rs1 offset =>
    rw [hcls] at h
    have h1 := h rs1 List.mem_cons_self
    dsimp only; rw [h1]

/-- Memory data contents (`dmem`) never affect `Operation.leakEvents`. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_dmem_indep [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) (p : Std.Rco Int64)
    (regs : RegFile cfg.bits) (m₁ m₂ : Mem cfg.bits) (csrs : CsrFile cfg.bits := {}) :
    op.leakEvents cfg prof p ⟨regs, m₁, csrs⟩ = op.leakEvents cfg prof p ⟨regs, m₂, csrs⟩ :=
  Operation.leakEvents_congr cfg prof op p ⟨regs, m₁, csrs⟩ ⟨regs, m₂, csrs⟩ (fun _ _ => rfl) rfl

/-- No instruction-execution leakage event is a byte-level `.fetch` marker. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_no_fetch [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    ∀ e ∈ op.leakEvents cfg prof p s, e.isFetch = false := by
  intro e he
  unfold Operation.leakEvents at he
  cases hcls : op.ctClass with
  | baseAlu | trap => rw [hcls] at he; cases he
  | varShift _ _ =>
    rw [hcls] at he
    cases hsh : prof.varShiftDiel with
    | true => rw [hsh] at he; cases he
    | false => rw [hsh] at he; rcases List.mem_singleton.mp he with rfl; rfl
  | mul _ _ _ =>
    rw [hcls] at he
    cases hm : prof.mulDiel with
    | true => rw [hm] at he; cases he
    | false => rw [hm] at he; rcases List.mem_singleton.mp he with rfl; rfl
  | div _ _ _ =>
    rw [hcls] at he
    cases hd : prof.divDiel with
    | true => rw [hd] at he; cases he
    | false => rw [hd] at he; rcases List.mem_singleton.mp he with rfl; rfl
  | memLoad _ _ | memStore _ _ | condBranch _ _ _ | uncondJump | indirectJump _ _
  | fence | fenceI | atomic _ | sc _ | csr _ | mret | wfi | cflush =>
    rw [hcls] at he; rcases List.mem_singleton.mp he with rfl; rfl

private theorem ctClass_mul_isMul {op : Operation} {k : VarOpKind} {rs1 rs2 : Reg}
    (h : op.ctClass = .mul k rs1 rs2) : k.isMul = true := by
  cases op <;> dsimp only [Operation.ctClass] at h <;> first | (cases h; rfl) | cases h

private theorem ctClass_div_isMul {op : Operation} {k : VarOpKind} {rs1 rs2 : Reg}
    (h : op.ctClass = .div k rs1 rs2) : k.isMul = false := by
  cases op <;> dsimp only [Operation.ctClass] at h <;> first | (cases h; rfl) | cases h

/-- **General Profile Projection (`Operation.leakEvents_project`, `<= std3`):**
whenever `p₁.Refines p₂`, projecting `p₁`'s leakage events through `LeakTrace.project p₂`
recovers the exact `p₂` leakage events (covers `serialShiftEarlyOutMul → zkt`, `zkt → bao1x`,
and every other refinement in the 8-point capability lattice). -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_project [Labels] (cfg : Config)
    {p₁ p₂ : CtProfile} (href : p₁.Refines p₂) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    LeakTrace.project p₂ (op.leakEvents cfg p₁ p s) = op.leakEvents cfg p₂ p s := by
  obtain ⟨hm, hs, hd⟩ := href
  unfold Operation.leakEvents LeakTrace.project
  cases hcls : op.ctClass with
  | baseAlu | trap => rfl
  | varShift k rs2 =>
    cases hs₁ : p₁.varShiftDiel with
    | true => rw [hs hs₁]; rfl
    | false =>
      cases hs₂ : p₂.varShiftDiel with
      | true | false =>
        have he : (LeakEvent.varShift k ((s.regs.get rs2).toNat %
            if k.isWord = true then 32 else cfg.bits) : LeakEvent cfg.bits).emittedUnder p₂ =
            !p₂.varShiftDiel := rfl
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, he, hs₂,
          Bool.not_true, Bool.not_false]
  | mul k rs1 rs2 =>
    have hmul : k.isMul = true := ctClass_mul_isMul hcls
    cases hm₁ : p₁.mulDiel with
    | true => rw [hm hm₁]; rfl
    | false =>
      cases hm₂ : p₂.mulDiel with
      | true | false =>
        have he : (LeakEvent.varOp k (s.regs.get rs1) (s.regs.get rs2)).emittedUnder p₂ =
            !p₂.mulDiel := by dsimp only [LeakEvent.emittedUnder]; rw [hmul]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, he, hm₂,
          Bool.not_true, Bool.not_false]
  | div k rs1 rs2 =>
    have hdiv : k.isMul = false := ctClass_div_isMul hcls
    cases hd₁ : p₁.divDiel with
    | true => rw [hd hd₁]; rfl
    | false =>
      cases hd₂ : p₂.divDiel with
      | true | false =>
        have he : (LeakEvent.varOp k (s.regs.get rs1) (s.regs.get rs2)).emittedUnder p₂ =
            !p₂.divDiel := by dsimp only [LeakEvent.emittedUnder]; rw [hdiv]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, he, hd₂,
          Bool.not_true, Bool.not_false]
  | memLoad _ _ | memStore _ _ | condBranch _ _ _ | uncondJump | indirectJump _ _
  | fence | fenceI | atomic _ | sc _ | csr _ | mret | wfi | cflush => rfl

theorem _root_.Kraken.RISCV.Instr.leakEvents_project [Labels] (cfg : Config)
    {p₁ p₂ : CtProfile} (href : p₁.Refines p₂) (i : Instr)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    LeakTrace.project p₂ (i.leakEvents cfg p₁ p s) = i.leakEvents cfg p₂ p s := by
  unfold Instr.leakEvents LeakTrace.project
  have he : (LeakEvent.execPc p.lower : LeakEvent cfg.bits).emittedUnder p₂ = true := rfl
  rw [List.filter_cons, he]
  exact congrArg (LeakEvent.execPc p.lower :: ·) (Operation.leakEvents_project cfg href i.op p s)

/-- `Operation.leakEvents` depends only on `cfg.xlen`, so `Config.SubConfig` preserves it. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_mono_config [Labels] {cfg₁ cfg₂ : Config}
    (hcfg : cfg₁.SubConfig cfg₂) (prof : CtProfile) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg₁.bits) :
    hcfg.bits_eq ▸ op.leakEvents cfg₁ prof p s =
      op.leakEvents cfg₂ prof p (hcfg.bits_eq ▸ s) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hcfg; dsimp only at hx; cases hx
  rfl

/-- Label monotonicity for `Operation.leakEvents` (zero `Operation` `congr_eq`). -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_mono_labels {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
    (cfg : Config) (prof : CtProfile) (op : Operation)
    (hb : ∀ l ∈ op.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    @Operation.leakEvents L₁ cfg prof op p s = @Operation.leakEvents L₂ cfg prof op p s := by
  cases op with
  | JALR _ rs1 offset =>
    dsimp only [Operation.leakEvents, Operation.ctClass]
    rw [ConstExpr.interp!_mono hL offset hb]
  | LB _ m | LH _ m | LW _ m | LD _ m | LBU _ m | LHU _ m | LWU _ m
  | SB _ m | SH _ m | SW _ m | SD _ m =>
    dsimp only [Operation.leakEvents, Operation.ctClass]
    rw [MemExpr.eval_mono hL m hb]
  | _ => rfl

/-- Exact soundness and completeness of `Operation.isSilent` wrt `Operation.leakEvents`. -/
theorem _root_.Kraken.RISCV.Operation.isSilent_iff [Labels] (cfg : Config) (prof : CtProfile)
    (op : Operation) (p : Std.Rco Int64) :
    op.isSilent prof = true ↔
      op.ctClass ≠ .trap ∧ ∀ s : MachineData cfg.bits, op.leakEvents cfg prof p s = [] := by
  unfold Operation.isSilent Operation.leakEvents
  cases hcls : op.ctClass with
  | baseAlu => exact ⟨fun _ => ⟨fun hc => CtOpClass.noConfusion hc, fun _ => rfl⟩, fun _ => rfl⟩
  | varShift _ _ =>
    cases hsh : prof.varShiftDiel with
    | true => exact ⟨fun _ => ⟨fun hc => CtOpClass.noConfusion hc, fun _ => rfl⟩, fun _ => rfl⟩
    | false =>
      refine ⟨fun h => Bool.noConfusion h, fun ⟨_, hall⟩ => ?_⟩
      have h0 := hall {}; dsimp only [Bool.false_eq_true, ↓reduceIte] at h0; cases h0
  | mul _ _ _ =>
    cases hm : prof.mulDiel with
    | true => exact ⟨fun _ => ⟨fun hc => CtOpClass.noConfusion hc, fun _ => rfl⟩, fun _ => rfl⟩
    | false =>
      refine ⟨fun h => Bool.noConfusion h, fun ⟨_, hall⟩ => ?_⟩
      have h0 := hall {}; dsimp only [Bool.false_eq_true, ↓reduceIte] at h0; cases h0
  | div _ _ _ =>
    cases hd : prof.divDiel with
    | true => exact ⟨fun _ => ⟨fun hc => CtOpClass.noConfusion hc, fun _ => rfl⟩, fun _ => rfl⟩
    | false =>
      refine ⟨fun h => Bool.noConfusion h, fun ⟨_, hall⟩ => ?_⟩
      have h0 := hall {}; dsimp only [Bool.false_eq_true, ↓reduceIte] at h0; cases h0
  | memLoad _ _ | memStore _ _ | condBranch _ _ _ | uncondJump | indirectJump _ _
  | fence | fenceI | atomic _ | sc _ | csr _ | mret | wfi | cflush =>
    refine ⟨fun h => Bool.noConfusion h, fun ⟨_, hall⟩ => ?_⟩
    have h0 := hall {}; cases h0
  | trap =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨hnt, _⟩ => absurd rfl hnt⟩

/-- Exact characterization of the 35 official ratified `Zkt` data-independent instructions. -/
theorem _root_.Kraken.RISCV.Operation.isZktDataIndep_iff [Labels] (cfg : Config)
    (op : Operation) (p : Std.Rco Int64) :
    op.isZktDataIndep = true ↔
      op.ctClass ≠ .trap ∧ ∀ s : MachineData cfg.bits, op.leakEvents cfg .zkt p s = [] :=
  Operation.isSilent_iff cfg .zkt op p

/-- Every non-trapping `Operation.interp` execution implies `op.isEnabled cfg = true`
(so disabled RV32I `MUL`/`DIV`/`LD`/etc., out-of-range shifts, and `ECALL`/`EBREAK` always trap). -/
theorem _root_.Kraken.RISCV.Operation.interp_all_implies_isEnabled [Labels] (cfg : Config)
    (op : Operation) (p : Std.Rco Int64) (s : MachineData cfg.bits)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    {post : MachineState cfg.bits → Prop}
    (h : (op.interp cfg p s next jmp).All post) :
    op.isEnabled cfg = true := by
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases op with
  | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ | SB _ _ | SH _ _ | SW _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _ | FENCE _ _ | FENCE_I => rfl
  | ANDN _ _ _ | ORN _ _ _ | XNOR _ _ _ | CLZ _ _ | CTZ _ _ | CPOP _ _
  | MAX _ _ _ | MAXU _ _ _ | MIN _ _ _ | MINU _ _ _ | SEXT_B _ _ | SEXT_H _ _
  | ROL _ _ _ | ROR _ _ _ | ORC_B _ _ | REV8 _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zbb with | false => exact h.elim | true => rfl
  | ZEXT_H _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases hok : (zbb || zbkb) with | false => rw [hok] at h; exact h.elim | true => rfl
  | RORI _ _ shamt =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zbb with
    | false => exact h.elim
    | true =>
      dsimp only at h
      cases hd : decide (shamt < x.bits) with | false => rw [hd] at h; exact h.elim | true => rfl
  | SH1ADD _ _ _ | SH2ADD _ _ _ | SH3ADD _ _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zba with | false => exact h.elim | true => rfl
  | BCLR _ _ _ | BEXT _ _ _ | BINV _ _ _ | BSET _ _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zbs with | false => exact h.elim | true => rfl
  | BCLRI _ _ shamt | BEXTI _ _ shamt | BINVI _ _ shamt | BSETI _ _ shamt =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zbs with
    | false => exact h.elim
    | true =>
      dsimp only at h
      cases hd : decide (shamt < x.bits) with | false => rw [hd] at h; exact h.elim | true => rfl
  | BREV8 _ _ | PACK _ _ _ | PACKH _ _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zbkb with | false => exact h.elim | true => rfl
  | ZIP _ _ | UNZIP _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zbkb with | false => exact h.elim | true => cases x with | RV32 => rfl | RV64 => exact h.elim
  | CLMUL _ _ _ | CLMULH _ _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zbkc with | false => exact h.elim | true => rfl
  | CZERO_EQZ _ _ _ | CZERO_NEZ _ _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases zic with | false => exact h.elim | true => rfl
  | LD _ _ | LWU _ _ | SD _ _ | ADDIW _ _ _
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _ =>
    dsimp only [Operation.interp, evalWordOp] at h
    cases x with | RV32 => exact h.elim | RV64 => rfl
  | SLLI _ _ shamt | SRLI _ _ shamt | SRAI _ _ shamt =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases hd : decide (shamt < x.bits) with | false => rw [hd] at h; exact h.elim | true => rfl
  | SLLIW _ _ shamt | SRLIW _ _ shamt | SRAIW _ _ shamt =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases x with
    | RV32 => exact h.elim
    | RV64 =>
      dsimp only at h
      cases hd : decide (shamt < 32) with | false => rw [hd] at h; exact h.elim | true => rfl
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases m with | false => exact h.elim | true => rfl
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
    dsimp only [Operation.interp, evalWordOp] at h; dsimp only [Operation.isEnabled]
    cases m with | false => exact h.elim | true => cases x with | RV32 => exact h.elim | RV64 => rfl
  | ECALL | EBREAK => exact h.elim
  | LR_W _ _ | SC_W _ _ _ | AMO_W _ _ _ _ =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases a with | false => exact h.elim | true => rfl
  | CSRRW _ _ csr | CSRRWI _ _ csr =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases z with
    | false => exact h.elim
    | true =>
      dsimp only at h
      cases hacc : csrAccessible priv csr true with
      | false => rw [hacc] at h; exact h.elim
      | true => rfl
  | CSRRS _ rs1 csr | CSRRC _ rs1 csr =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases z with
    | false => exact h.elim
    | true =>
      dsimp only at h
      cases hacc : csrAccessible priv csr (rs1 != .x0) with
      | false => rw [hacc] at h; exact h.elim
      | true => rfl
  | CSRRSI _ uimm csr | CSRRCI _ uimm csr =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases z with
    | false => exact h.elim
    | true =>
      dsimp only at h
      cases hacc : csrAccessible priv csr (uimm % 32 != 0) with
      | false => rw [hacc] at h; exact h.elim
      | true => rfl
  | MRET | WFI =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases priv with | U => exact h.elim | M => rfl
  | CFLUSH_D_L1 =>
    dsimp only [Operation.interp] at h; dsimp only [Operation.isEnabled]
    cases cf with | false => exact h.elim | true => rfl

/-- **Two-Sided Config-Gated Exact RISC-V `Zkt` Audit Theorem (`zkt_op_leak_spec`, `<= std3`):**
1. Any operation disabled under `cfg` (including `ECALL`/`EBREAK`, RV64 ops on RV32, M-extension
   ops when `hasM = false`, and out-of-range immediate shifts) provably traps in `Operation.interp`.
2. For every one of the 66 `Operation` constructors, specifies the **exact** payload of
   `Operation.leakEvents cfg .zkt p s` with ZERO unconstrained existentials (including `rd = x0`
   and full-XLEN `*W` register operands). -/
theorem zkt_op_leak_spec [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    (op.isEnabled cfg = false → ∀ next jmp post, ¬ (op.interp cfg p s next jmp).All post) ∧
    match op.ctClass with
    | .baseAlu => op.leakEvents cfg .zkt p s = []
    | .varShift _ _ => op.leakEvents cfg .zkt p s = []
    | .mul _ _ _ => op.leakEvents cfg .zkt p s = []
    | .div k rs1 rs2 =>
      k.isMul = false ∧
      op.leakEvents cfg .zkt p s = [.varOp k (s.regs.get rs1) (s.regs.get rs2)]
    | .memLoad src mw =>
      op.leakEvents cfg .zkt p s = [.load (src.eval s.regs p) mw]
    | .memStore dst mw =>
      op.leakEvents cfg .zkt p s = [.store (dst.eval s.regs p) mw]
    | .condBranch _ _ _ =>
      op.leakEvents cfg .zkt p s = [.branch (op.isTaken s.regs)]
    | .uncondJump =>
      op.leakEvents cfg .zkt p s = [.jump]
    | .indirectJump rs1 off =>
      let tgt := (s.regs.get rs1 + (off.interp! p).toBitVec.setWidth cfg.bits) &&& ~~~1#(cfg.bits)
      tgt.getLsbD 0 = false ∧ op.leakEvents cfg .zkt p s = [.jalr tgt]
    | .fence => op.leakEvents cfg .zkt p s = [.fence]
    | .fenceI => op.leakEvents cfg .zkt p s = [.fenceI]
    | .trap => op.isEnabled cfg = false
    | .atomic rs1 => op.leakEvents cfg .zkt p s = [.atomic (s.regs.get rs1)]
    | .sc rs1 => op.leakEvents cfg .zkt p s = [.sc (s.regs.get rs1) s.csrs.lrRes]
    | .csr addr => op.leakEvents cfg .zkt p s = [.csr addr]
    | .mret => op.leakEvents cfg .zkt p s = [.mret (s.csrs.mepc &&& ~~~1#(cfg.bits))]
    | .wfi => op.leakEvents cfg .zkt p s = [.wfi]
    | .cflush => op.leakEvents cfg .zkt p s = [.cflush] := by
  refine ⟨fun hdis next jmp post hall => ?_, ?_⟩
  · have hen := Operation.interp_all_implies_isEnabled cfg op p s hall
    rw [hdis] at hen; cases hen
  · cases hcls : op.ctClass with
    | baseAlu | memLoad _ _ | memStore _ _
    | condBranch _ _ _ | uncondJump | fence | fenceI
    | atomic _ | sc _ | csr _ | mret | wfi | cflush =>
      unfold Operation.leakEvents; rw [hcls]
    | varShift _ _ | mul _ _ _ =>
      unfold Operation.leakEvents; rw [hcls]; rfl
    | div k rs1 rs2 =>
      refine ⟨ctClass_div_isMul hcls, ?_⟩
      unfold Operation.leakEvents; rw [hcls]; rfl
    | indirectJump rs1 off =>
      refine ⟨?_, ?_⟩
      · have hgt : 0 < cfg.bits := by
          rcases cfg with ⟨x, _, _, _, _, _, _, _, _, _, _, _, _⟩
          cases x <;> dsimp only [Config.bits, Xlen.bits] <;> decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hgt, decide_true, Bool.true_and,
          BitVec.getLsbD_one, Bool.not_true, Bool.and_false]
      · unfold Operation.leakEvents; rw [hcls]
    | trap =>
      cases op <;> dsimp only [Operation.ctClass] at hcls <;> first | rfl | cases hcls

/-! ### 2.1 Semantic Adequacy Against `Operation.interp` -/

/-- Branch-outcome determination: equal `Operation.leakEvents` implies identical `Operation.isTaken`
across ALL 66 instructions and ALL profiles. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_determines_isTaken [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) (p : Std.Rco Int64) (s₁ s₂ : MachineData cfg.bits)
    (h : op.leakEvents cfg prof p s₁ = op.leakEvents cfg prof p s₂) :
    op.isTaken s₁.regs = op.isTaken s₂.regs := by
  cases op with
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.leakEvents, Operation.ctClass] at h
    injection h with hev; injection hev
  | _ => rfl

/-- **Branch Semantic Adequacy (`Operation.interp_branch_agrees_with_isTaken`, `<= std3`):**
for every conditional branch instruction, `Operation.interp` branches on the EXACT Boolean
`op.isTaken s.regs` emitted in `op.leakEvents`. -/
theorem _root_.Kraken.RISCV.Operation.interp_branch_agrees_with_isTaken [Labels] (cfg : Config)
    (op : Operation) {target : ConstExpr} (hbr : op.branchTarget? = some target)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    op.interp cfg p s next jmp =
      if op.isTaken s.regs then jmp (target.evalBranchTarget p) s else next s := by
  cases op <;> dsimp only [Operation.branchTarget?, Operation.ctClass] at hbr
  all_goals try cases hbr
  all_goals rfl

/-- **Branch Leakage-Adequacy Alias (`Operation.interp_branch_agrees_with_leakEvents`, `<= std3`):**
for every conditional branch instruction, `op.leakEvents` emits `[.branch taken]` for the exact
Boolean `taken` controlling `Operation.interp`. -/
theorem _root_.Kraken.RISCV.Operation.interp_branch_agrees_with_leakEvents [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) {target : ConstExpr} (hbr : op.branchTarget? = some target)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    op.leakEvents cfg prof p s = [.branch (op.isTaken s.regs)] ∧
    op.interp cfg p s next jmp =
      if op.isTaken s.regs then jmp (target.evalBranchTarget p) s else next s := by
  refine ⟨?_, Operation.interp_branch_agrees_with_isTaken cfg op hbr p s next jmp⟩
  cases op <;> dsimp only [Operation.branchTarget?, Operation.ctClass] at hbr
  all_goals try cases hbr
  all_goals rfl

/-- Address determination for loads & stores: equal `Operation.leakEvents` implies identical
effective memory address. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_determines_addr [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) (p : Std.Rco Int64) (s₁ s₂ : MachineData cfg.bits)
    (h : op.leakEvents cfg prof p s₁ = op.leakEvents cfg prof p s₂) :
    match op.ctClass with
    | .memLoad src _ => src.eval s₁.regs p = src.eval s₂.regs p
    | .memStore dst _ => dst.eval s₁.regs p = dst.eval s₂.regs p
    | _ => True := by
  unfold Operation.leakEvents at h
  cases hcls : op.ctClass with
  | memLoad src mw => rw [hcls] at h; injection h with hev; injection hev
  | memStore dst mw => rw [hcls] at h; injection h with hev; injection hev
  | _ => trivial

/-- **Load Memory-Access Adequacy (`Operation.interp_load_agrees_with_leakEvents`, `<= std3`):**
for every enabled load instruction, the `(addr, mw)` emitted in `op.leakEvents` is the EXACT
`(addr, mw)` passed to `MachineData.load` by `Operation.interp`. -/
theorem _root_.Kraken.RISCV.Operation.interp_load_agrees_with_leakEvents [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) {src : MemExpr} {mw : MemWidth}
    (hcls : op.ctClass = .memLoad src mw) (hen : op.isEnabled cfg = true)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    ∃ (addr : BitVec cfg.bits) (ret : mw.type → MachineData cfg.bits → Effects cfg.bits),
      op.leakEvents cfg prof p s = [.load addr mw] ∧
      op.interp cfg p s next jmp = s.load addr mw ret := by
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases op with
  | LB rd _ | LH rd _ | LW rd _ =>
    cases hcls
    exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.signExtend x.bits) next, rfl, rfl⟩
  | LD rd _ =>
    cases hcls
    cases x with
    | RV32 => cases hen
    | RV64 =>
      exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.setWidth 64) next, rfl, rfl⟩
  | LBU rd _ | LHU rd _ =>
    cases hcls
    exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.zeroExtend x.bits) next, rfl, rfl⟩
  | LWU rd _ =>
    cases hcls
    cases x with
    | RV32 => cases hen
    | RV64 =>
      exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.zeroExtend 64) next, rfl, rfl⟩
  | _ => cases hcls

/-- **Store Memory-Access Adequacy (`Operation.interp_store_agrees_with_leakEvents`, `<= std3`):**
for every enabled store instruction, the `(addr, mw)` emitted in `op.leakEvents` is the EXACT
`(addr, mw)` passed to `MachineData.store` by `Operation.interp`. -/
theorem _root_.Kraken.RISCV.Operation.interp_store_agrees_with_leakEvents [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) {dst : MemExpr} {mw : MemWidth}
    (hcls : op.ctClass = .memStore dst mw) (hen : op.isEnabled cfg = true)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    ∃ (addr : BitVec cfg.bits) (val : mw.type),
      op.leakEvents cfg prof p s = [.store addr mw] ∧
      op.interp cfg p s next jmp = s.store addr val next := by
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases op with
  | SB _ _ | SH _ _ | SW _ _ => cases hcls; exact ⟨_, _, rfl, rfl⟩
  | SD _ _ =>
    cases hcls
    cases x with | RV32 => cases hen | RV64 => exact ⟨_, _, rfl, rfl⟩
  | _ => cases hcls

/-- **Indirect-Jump Control-Flow Adequacy (`Operation.interp_jalr_agrees_with_leakEvents`,
`<= std3`):** the masked target `tgt` leaked in `[.jalr tgt]` is the exact target alignment-checked
and jumped to by `Operation.interp`. -/
theorem _root_.Kraken.RISCV.Operation.interp_jalr_agrees_with_leakEvents [Labels] (cfg : Config)
    (prof : CtProfile) (rd rs1 : Reg) (offset : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    let tgt : BitVec cfg.bits :=
      (s.regs.get rs1 + (offset.interp! p).toBitVec.setWidth cfg.bits) &&& ~~~1#(cfg.bits)
    (Operation.JALR rd rs1 offset).leakEvents cfg prof p s = [.jalr tgt] ∧
    (Operation.JALR rd rs1 offset).interp cfg p s next jmp =
      if !cfg.hasC && tgt.getLsbD 1 then
        .gp_unaligned tgt 4
      else
        s.setReg rd (p.upper.toBitVec.setWidth cfg.bits)
          (fun s' => jmp (Int64.ofBitVec (tgt.zeroExtend 64)) s') := by
  refine ⟨rfl, ?_⟩
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases c with
  | true => rfl
  | false => dsimp only [Operation.interp, Bool.not_false, Bool.true_and]; rfl

/-! ### 2.2 Determinism of `Kraken.RISCV` Semantics & Next-PC Adequacy -/

/-- Monotonicity of `Kraken.Effects.All` (shared across `CT` and `CTByteSem`). -/
theorem effects_all_mono {Data : Type} {addrW : Nat}
    {P Q : Kraken.MachineState Data → Prop} (hPQ : ∀ st, P st → Q st) :
    ∀ (eff : Kraken.Effects Data addrW), eff.All P → eff.All Q
  | .done _, h => hPQ _ h
  | .unimplemented _, h | .gp_unaligned .., h | .divide_error, h | .unaligned_sp _, h
  | .nonmem_load .., h | .nonmem_store .., h => h.elim
  | @Kraken.Effects.undefined _ _ _ _ cont, h => fun v => effects_all_mono hPQ (cont v) (h v)
  | .require_read_access _ ok, h | .require_write_access _ ok, h
  | .require_exec_access _ ok, h => effects_all_mono hPQ (ok ()) h

/-- Pure total, `Std.Format`-free deterministic evaluator for `Kraken.Effects`: returns `some s`
iff the deterministic effect tree terminates cleanly at `s`, and `none` on any trap or `undefined`
branch (avoids `Effects.run`'s `repr`/`Std.Format.be` partial dependency for strict `audit_axioms`). -/
@[expose] def effectsEval? {Data : Type} {addrW : Nat} :
    Kraken.Effects Data addrW → Option (Kraken.MachineState Data)
  | .done s => some s
  | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _
  | .nonmem_load _ _ _ _ | .nonmem_store _ _ _ _ | @Kraken.Effects.undefined _ _ _ _ _ => none
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effectsEval? (ok ())

/-- For any deterministic `Effects` tree (`eff.deterministic = true`), `eff.All P` is logically
equivalent to `∃ st', effectsEval? eff = some st' ∧ P st'`. -/
theorem effects_all_iff_eval_of_deterministic {Data : Type} {addrW : Nat}
    (eff : Kraken.Effects Data addrW) (hdet : eff.deterministic = true)
    (P : Kraken.MachineState Data → Prop) :
    eff.All P ↔ ∃ st', effectsEval? eff = some st' ∧ P st' := by
  induction eff with
  | done a =>
    constructor
    · intro hp; exact ⟨a, rfl, hp⟩
    · rintro ⟨st', heq, hp⟩; injection heq with ha; exact ha ▸ hp
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ =>
    exact ⟨fun hf => hf.elim, fun ⟨_, heq, _⟩ => nomatch heq⟩
  | undefined _ _ => cases hdet
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hdet

/-- Agreement between pure `effectsEval?` and `Effects.run` on deterministic `Effects` trees. -/
theorem effectsEval?_iff_run_of_deterministic {Data : Type} {addrW : Nat}
    (eff : Kraken.Effects Data addrW) (hdet : eff.deterministic = true)
    (h : UInt64) (st' : Kraken.MachineState Data) :
    effectsEval? eff = some st' ↔ eff.run h = .ok st' := by
  induction eff with
  | done a =>
    constructor
    · intro heq; injection heq with ha; exact congrArg Except.ok ha
    · intro hr; injection hr with ha; exact congrArg some ha
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ =>
    exact ⟨(fun heq => nomatch heq), (fun hr => nomatch hr)⟩
  | undefined _ _ => cases hdet
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hdet

/-- For any deterministic `Effects` tree (`eff.deterministic = true`), `eff.All P` is logically
equivalent to `∃ st', eff.run h = .ok st' ∧ P st'` (for every hash seed `h`). -/
theorem effects_all_iff_run_of_deterministic {Data : Type} {addrW : Nat}
    (eff : Kraken.Effects Data addrW) (hdet : eff.deterministic = true)
    (h : UInt64) (P : Kraken.MachineState Data → Prop) :
    eff.All P ↔ ∃ st', eff.run h = .ok st' ∧ P st' := by
  rw [effects_all_iff_eval_of_deterministic eff hdet P]
  exact exists_congr fun st' =>
    and_congr_left fun _ => effectsEval?_iff_run_of_deterministic eff hdet h st'

private theorem require_access_deterministic {Data : Type} {addrW : Nat}
    (access : Std.Rco (Kraken.AddressBound addrW) → (Unit → Kraken.Effects Data addrW) →
      Kraken.Effects Data addrW)
    (hacc : ∀ sp ok, (access sp ok).deterministic = (ok ()).deterministic)
    (addr bytes : BitVec addrW) {ok : Unit → Kraken.Effects Data addrW}
    (hok : (ok ()).deterministic = true) :
    (Kraken.require_access access addr bytes ok).deterministic = true := by
  unfold Kraken.require_access; dsimp only
  split
  · rw [hacc]; exact hok
  · rw [hacc, hacc]; exact hok

theorem _root_.Kraken.RISCV.MachineData.load_deterministic {w : Nat} (s : MachineData w)
    (addr : BitVec w) (mw : MemWidth) {ret : mw.type → MachineData w → Effects w}
    (hret : ∀ v s', (ret v s').deterministic = true) :
    (s.load addr mw ret).deterministic = true := by
  unfold MachineData.load
  split
  · rfl
  · refine require_access_deterministic .require_read_access (fun _ _ => rfl) _ _ ?_
    cases Mem.loadInt s.dmem addr mw.bytes with | none => rfl | some i => exact hret _ s

theorem _root_.Kraken.RISCV.MachineData.store_deterministic {w : Nat} (s : MachineData w)
    (addr : BitVec w) {mw : MemWidth} (v : mw.type) {ret : MachineData w → Effects w}
    (hret : ∀ s', (ret s').deterministic = true) :
    (s.store addr v ret).deterministic = true := by
  unfold MachineData.store
  split
  · rfl
  · refine require_access_deterministic .require_write_access (fun _ _ => rfl) _ _ ?_
    cases Mem.loadInt s.dmem addr mw.bytes with | none => rfl | some _ => exact hret _

private theorem ite_deterministic {Data : Type} {addrW : Nat} (b : Bool)
    {e₁ e₂ : Kraken.Effects Data addrW}
    (h₁ : e₁.deterministic = true) (h₂ : e₂.deterministic = true) :
    (if b then e₁ else e₂).deterministic = true := by
  cases b <;> assumption

/-- Every RISC-V `Operation.interp` step is 100% deterministic (never uses `Effects.undefined`). -/
theorem _root_.Kraken.RISCV.Operation.interp_deterministic [Labels] (cfg : Config)
    (op : Operation) (p : Std.Rco Int64) (s : MachineData cfg.bits)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    (hnext : ∀ s', (next s').deterministic = true)
    (hjmp : ∀ a s', (jmp a s').deterministic = true) :
    (op.interp cfg p s next jmp).deterministic = true := by
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases op with
  | LUI _ _ | AUIPC _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | FENCE _ _ | FENCE_I => exact hnext _
  | ANDN _ _ _ | ORN _ _ _ | XNOR _ _ _ | CLZ _ _ | CTZ _ _ | CPOP _ _
  | MAX _ _ _ | MAXU _ _ _ | MIN _ _ _ | MINU _ _ _ | SEXT_B _ _ | SEXT_H _ _
  | ROL _ _ _ | ROR _ _ _ | ORC_B _ _ | REV8 _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zbb with | false => rfl | true => exact hnext _
  | ZEXT_H _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases (zbb || zbkb) with | false => rfl | true => exact hnext _
  | RORI _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zbb with
    | false => rfl
    | true => dsimp only; cases decide (shamt < x.bits) with | false => rfl | true => exact hnext _
  | SH1ADD _ _ _ | SH2ADD _ _ _ | SH3ADD _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zba with | false => rfl | true => exact hnext _
  | BCLR _ _ _ | BEXT _ _ _ | BINV _ _ _ | BSET _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zbs with | false => rfl | true => exact hnext _
  | BCLRI _ _ shamt | BEXTI _ _ shamt | BINVI _ _ shamt | BSETI _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zbs with
    | false => rfl
    | true => dsimp only; cases decide (shamt < x.bits) with | false => rfl | true => exact hnext _
  | BREV8 _ _ | PACK _ _ _ | PACKH _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zbkb with | false => rfl | true => exact hnext _
  | ZIP _ _ | UNZIP _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zbkb with | false => rfl | true => cases x with | RV32 => exact hnext _ | RV64 => rfl
  | CLMUL _ _ _ | CLMULH _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zbkc with | false => rfl | true => exact hnext _
  | CZERO_EQZ _ _ _ | CZERO_NEZ _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases zic with | false => rfl | true => exact hnext _
  | JAL _ _ => exact hjmp _ _
  | JALR _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases c with
    | true => exact hjmp _ _
    | false => exact ite_deterministic _ rfl (hjmp _ _)
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.interp]
    exact ite_deterministic _ (hjmp _ _) (hnext _)
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ =>
    dsimp only [Operation.interp]; exact MachineData.load_deterministic _ _ _ (fun _ _ => hnext _)
  | LD _ _ | LWU _ _ =>
    dsimp only [Operation.interp]
    cases x with | RV32 => rfl | RV64 => exact MachineData.load_deterministic _ _ _ (fun _ _ => hnext _)
  | SB _ _ | SH _ _ | SW _ _ =>
    dsimp only [Operation.interp]; exact MachineData.store_deterministic _ _ _ hnext
  | SD _ _ =>
    dsimp only [Operation.interp]
    cases x with | RV32 => rfl | RV64 => exact MachineData.store_deterministic _ _ _ hnext
  | SLLI _ _ shamt | SRLI _ _ shamt | SRAI _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases decide (shamt < x.bits) with | false => rfl | true => exact hnext _
  | ADDIW _ _ _ | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalWordOp]
    cases x with | RV32 => rfl | RV64 => exact hnext _
  | SLLIW _ _ shamt | SRLIW _ _ shamt | SRAIW _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases x with
    | RV32 => rfl
    | RV64 => dsimp only; cases decide (shamt < 32) with | false => rfl | true => exact hnext _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg]
    cases m with | false => rfl | true => exact hnext _
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
    dsimp only [Operation.interp, evalWordOp]
    cases m with | false => rfl | true => cases x with | RV32 => rfl | RV64 => exact hnext _
  | ECALL | EBREAK => rfl
  | LR_W _ _ =>
    dsimp only [Operation.interp]
    cases a with | false => rfl | true => exact MachineData.load_deterministic _ _ _ (fun _ _ => hnext _)
  | SC_W _ _ _ =>
    dsimp only [Operation.interp]
    cases a with
    | false => rfl
    | true =>
      dsimp only
      exact ite_deterministic _ rfl
        (ite_deterministic _ (MachineData.store_deterministic _ _ _ (fun _ => hnext _)) (hnext _))
  | AMO_W _ _ _ _ =>
    dsimp only [Operation.interp]
    cases a with
    | false => rfl
    | true =>
      exact MachineData.load_deterministic _ _ _ (fun _ _ =>
        MachineData.store_deterministic _ _ _ (fun _ => hnext _))
  | CSRRW _ _ csr | CSRRWI _ _ csr =>
    dsimp only [Operation.interp]
    cases z with
    | false => rfl
    | true =>
      dsimp only
      cases csrAccessible priv csr true with | false => rfl | true => exact hnext _
  | CSRRS _ rs1 csr | CSRRC _ rs1 csr =>
    dsimp only [Operation.interp]
    cases z with
    | false => rfl
    | true =>
      dsimp only
      cases csrAccessible priv csr (rs1 != .x0) with | false => rfl | true => exact hnext _
  | CSRRSI _ uimm csr | CSRRCI _ uimm csr =>
    dsimp only [Operation.interp]
    cases z with
    | false => rfl
    | true =>
      dsimp only
      cases csrAccessible priv csr (uimm % 32 != 0) with | false => rfl | true => exact hnext _
  | MRET =>
    dsimp only [Operation.interp]
    cases priv with
    | U => rfl
    | M => dsimp only; split; · rfl
           · exact hjmp _ _
  | WFI =>
    dsimp only [Operation.interp]
    cases priv with | U => rfl | M => exact hnext _
  | CFLUSH_D_L1 =>
    dsimp only [Operation.interp]
    cases cf with | false => rfl | true => exact hnext _

theorem _root_.Kraken.RISCV.Instr.interp_deterministic [Labels] (cfg : Config) (i : Instr)
    (s : MachineData cfg.bits) (p : Std.Rco Int64)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    (hnext : ∀ s', (next s').deterministic = true)
    (hjmp : ∀ a s', (jmp a s').deterministic = true) :
    (i.interp cfg s p next jmp).deterministic = true :=
  Operation.interp_deterministic cfg i.op p s hnext hjmp

theorem _root_.Kraken.RISCV.Directives.interp_deterministic [Labels] (cfg : Config)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    {ret : Int64 → MachineData cfg.bits → Effects cfg.bits}
    (hret : ∀ pc' s', (ret pc' s').deterministic = true) :
    (Directives.interp cfg ds s pc ret).deterministic = true := by
  induction ds generalizing s pc with
  | nil => exact hret pc s
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s _
    | instr i => exact Instr.interp_deterministic cfg i s _ (fun s' => ih s' _) hret
    | byteArray bs => dsimp only [Directives.interp, Directive.interp]; split <;> first | exact ih s _ | rfl
    | word n _ => cases n with | zero => exact ih s _ | succ _ => rfl

theorem _root_.Kraken.RISCV.Executable.step_deterministic (cfg : Config) (e : Executable)
    (s : MachineState cfg.bits) :
    (Executable.step cfg e s .done).deterministic = true :=
  @Directives.interp_deterministic e.labels cfg (e.directivesAtAddress s.pc) s.data s.pc _
    (fun _ _ => rfl)

private theorem require_access_eval_ok {Data : Type} {addrW : Nat}
    (access : Std.Rco (Kraken.AddressBound addrW) → (Unit → Kraken.Effects Data addrW) →
      Kraken.Effects Data addrW)
    (hacc : ∀ sp ok, effectsEval? (access sp ok) = effectsEval? (ok ()))
    (addr bytes : BitVec addrW) (ok : Unit → Kraken.Effects Data addrW) :
    effectsEval? (Kraken.require_access access addr bytes ok) = effectsEval? (ok ()) := by
  unfold Kraken.require_access; dsimp only
  split
  · rw [hacc]
  · rw [hacc, hacc]

private theorem load_eval_pc {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth)
    (rd : Reg) (f : mw.type → BitVec w) (pc' : Int64) {ms' : MachineState w}
    (h : effectsEval? (s.load addr mw (fun val s' => s'.setReg rd (f val) (fun d' => .done ⟨d', pc'⟩))) =
      some ms') : ms'.pc = pc' := by
  unfold MachineData.load at h
  split at h
  · cases h
  · rw [require_access_eval_ok .require_read_access (fun _ _ => rfl)] at h
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; cases h
    | some i => rw [hm] at h; injection h with heq; exact congrArg Kraken.MachineState.pc heq.symm

private theorem store_eval_pc {w : Nat} (s : MachineData w) (addr : BitVec w) {mw : MemWidth}
    (v : mw.type) (pc' : Int64) {ms' : MachineState w}
    (h : effectsEval? (s.store addr v (fun d' => .done ⟨d', pc'⟩)) = some ms') : ms'.pc = pc' := by
  unfold MachineData.store at h
  split at h
  · cases h
  · rw [require_access_eval_ok .require_write_access (fun _ _ => rfl)] at h
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; cases h
    | some _ => rw [hm] at h; injection h with heq; exact congrArg Kraken.MachineState.pc heq.symm

private theorem done_eval_eq_pc {w : Nat} {d₁ d₂ : MachineData w} {pc₁ pc₂ : Int64}
    {ms₁' ms₂' : MachineState w}
    (h₁ : effectsEval? (Kraken.Effects.done ⟨d₁, pc₁⟩ : Effects w) = some ms₁')
    (h₂ : effectsEval? (Kraken.Effects.done ⟨d₂, pc₂⟩ : Effects w) = some ms₂')
    (hpc : pc₁ = pc₂) : ms₁'.pc = ms₂'.pc := by
  injection h₁ with e₁; injection h₂ with e₂; rw [← e₁, ← e₂, hpc]

private theorem ite_done_eval_eq_pc {w : Nat} (b : Bool) {d₁ d₂ : MachineData w}
    {pc₁ pc₂ : Int64} {ms₁' ms₂' : MachineState w}
    (h₁ : effectsEval? (if b then (Kraken.Effects.done ⟨d₁, pc₁⟩ : Effects w) else .done ⟨d₁, pc₂⟩) =
      some ms₁')
    (h₂ : effectsEval? (if b then (Kraken.Effects.done ⟨d₂, pc₁⟩ : Effects w) else .done ⟨d₂, pc₂⟩) =
      some ms₂') : ms₁'.pc = ms₂'.pc := by
  cases b <;> exact done_eval_eq_pc h₁ h₂ rfl

/-- **Control-Flow Next-PC Adequacy (`Operation.leakEvents_determines_nextPc`, `<= std3`):**
across ALL 66 RISC-V instructions and ALL timing profiles, equal `Operation.leakEvents` uniquely
determines the next PC produced by `Operation.interp`. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_determines_nextPc [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) (p : Std.Rco Int64)
    (s₁ s₂ : MachineData cfg.bits) {ms₁' ms₂' : MachineState cfg.bits}
    (hleak : op.leakEvents cfg prof p s₁ = op.leakEvents cfg prof p s₂)
    (h₁ : effectsEval? (op.interp cfg p s₁ (fun d' => .done ⟨d', p.upper⟩)
            (fun a d' => .done ⟨d', a⟩)) = some ms₁')
    (h₂ : effectsEval? (op.interp cfg p s₂ (fun d' => .done ⟨d', p.upper⟩)
            (fun a d' => .done ⟨d', a⟩)) = some ms₂') :
    ms₁'.pc = ms₂'.pc := by
  have htaken := Operation.leakEvents_determines_isTaken cfg prof op p s₁ s₂ hleak
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases op with
  | JAL _ _ => exact done_eval_eq_pc h₁ h₂ rfl
  | ANDN _ _ _ | ORN _ _ _ | XNOR _ _ _ | CLZ _ _ | CTZ _ _ | CPOP _ _
  | MAX _ _ _ | MAXU _ _ _ | MIN _ _ _ | MINU _ _ _ | SEXT_B _ _ | SEXT_H _ _
  | ROL _ _ _ | ROR _ _ _ | ORC_B _ _ | REV8 _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zbb with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | ZEXT_H _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    generalize (zbb || zbkb) = ok at h₁ h₂
    cases ok with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | RORI _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zbb with
    | false => cases h₁
    | true =>
      dsimp only at h₁ h₂; generalize decide (shamt < x.bits) = ok at h₁ h₂
      cases ok with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | SH1ADD _ _ _ | SH2ADD _ _ _ | SH3ADD _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zba with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | BCLR _ _ _ | BEXT _ _ _ | BINV _ _ _ | BSET _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zbs with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | BCLRI _ _ shamt | BEXTI _ _ shamt | BINVI _ _ shamt | BSETI _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zbs with
    | false => cases h₁
    | true =>
      dsimp only at h₁ h₂; generalize decide (shamt < x.bits) = ok at h₁ h₂
      cases ok with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | BREV8 _ _ | PACK _ _ _ | PACKH _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zbkb with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | ZIP _ _ | UNZIP _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zbkb with
    | false => cases h₁
    | true => cases x with | RV32 => exact done_eval_eq_pc h₁ h₂ rfl | RV64 => cases h₁
  | CLMUL _ _ _ | CLMULH _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zbkc with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | CZERO_EQZ _ _ _ | CZERO_NEZ _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases zic with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | JALR _ rs1 offset =>
    dsimp only [Operation.leakEvents, Operation.ctClass] at hleak
    injection hleak with hev; injection hev with htgt
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases c with
    | true => exact done_eval_eq_pc h₁ h₂ (by rw [htgt])
    | false =>
      dsimp only at h₁ h₂; rw [htgt] at h₁
      split at h₁
      · cases h₁
      · rename_i hnot; rw [ite_eq_right hnot] at h₂; exact done_eval_eq_pc h₁ h₂ rfl
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.isTaken] at htaken
    dsimp only [Operation.interp] at h₁ h₂
    rw [htaken] at h₁
    exact ite_done_eval_eq_pc _ h₁ h₂
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ =>
    dsimp only [Operation.interp] at h₁ h₂
    exact (load_eval_pc _ _ _ _ _ p.upper h₁).trans (load_eval_pc _ _ _ _ _ p.upper h₂).symm
  | LD _ _ | LWU _ _ =>
    dsimp only [Operation.interp] at h₁ h₂
    cases x with
    | RV32 => cases h₁
    | RV64 => exact (load_eval_pc _ _ _ _ _ p.upper h₁).trans (load_eval_pc _ _ _ _ _ p.upper h₂).symm
  | SB _ _ | SH _ _ | SW _ _ =>
    dsimp only [Operation.interp] at h₁ h₂
    exact (store_eval_pc _ _ _ p.upper h₁).trans (store_eval_pc _ _ _ p.upper h₂).symm
  | SD _ _ =>
    dsimp only [Operation.interp] at h₁ h₂
    cases x with
    | RV32 => cases h₁
    | RV64 => exact (store_eval_pc _ _ _ p.upper h₁).trans (store_eval_pc _ _ _ p.upper h₂).symm
  | LUI _ _ | AUIPC _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | FENCE _ _ | FENCE_I => exact done_eval_eq_pc h₁ h₂ rfl
  | SLLI _ _ shamt | SRLI _ _ shamt | SRAI _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    generalize decide (shamt < x.bits) = ok at h₁ h₂
    cases ok with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | ADDIW _ _ _ | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalWordOp] at h₁ h₂
    cases x with | RV32 => cases h₁ | RV64 => exact done_eval_eq_pc h₁ h₂ rfl
  | SLLIW _ _ shamt | SRLIW _ _ shamt | SRAIW _ _ shamt =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases x with
    | RV32 => cases h₁
    | RV64 =>
      dsimp only at h₁ h₂; generalize decide (shamt < 32) = ok at h₁ h₂
      cases ok with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases m with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
    dsimp only [Operation.interp, evalWordOp] at h₁ h₂
    cases m with
    | false => cases h₁
    | true => cases x with | RV32 => cases h₁ | RV64 => exact done_eval_eq_pc h₁ h₂ rfl
  | ECALL | EBREAK => cases h₁
  | LR_W rd rs1 =>
    dsimp only [Operation.interp] at h₁ h₂
    cases a with
    | false => cases h₁
    | true =>
      have hpc : ∀ (s : MachineData x.bits) {ms' : MachineState x.bits},
          effectsEval? (s.load (s.regs.get rs1) .W32 fun val s' =>
            ({ s' with csrs := { s'.csrs with lrRes := true } }).setReg rd (val.signExtend x.bits)
              (fun d' => .done ⟨d', p.upper⟩)) = some ms' → ms'.pc = p.upper := by
        intro s ms' h
        unfold MachineData.load at h
        split at h
        · cases h
        · rw [require_access_eval_ok .require_read_access (fun _ _ => rfl)] at h
          cases hm : Mem.loadInt s.dmem _ 4 with
          | none => rw [hm] at h; cases h
          | some i => rw [hm] at h; injection h with heq; exact congrArg Kraken.MachineState.pc heq.symm
      exact (hpc s₁ h₁).trans (hpc s₂ h₂).symm
  | SC_W rd rs1 rs2 =>
    dsimp only [Operation.interp] at h₁ h₂
    cases a with
    | false => cases h₁
    | true =>
      have hpc : ∀ (s : MachineData x.bits) {ms' : MachineState x.bits},
          effectsEval? (if !isAligned .W32 (s.regs.get rs1) then .gp_unaligned (s.regs.get rs1) 4
            else if s.csrs.lrRes then
              s.store (s.regs.get rs1) (mw := .W32) ((s.regs.get rs2).setWidth 32) fun s' =>
                ({ s' with csrs := { s'.csrs with lrRes := false } }).setReg rd 0#(x.bits)
                  (fun d' => .done ⟨d', p.upper⟩)
            else ({ s with csrs := { s.csrs with lrRes := false } }).setReg rd 1#(x.bits)
              (fun d' => .done ⟨d', p.upper⟩)) = some ms' → ms'.pc = p.upper := by
        intro s ms' h
        split at h
        · cases h
        · split at h
          · unfold MachineData.store at h
            split at h
            · cases h
            · rw [require_access_eval_ok .require_write_access (fun _ _ => rfl)] at h
              cases hm : Mem.loadInt s.dmem _ 4 with
              | none => rw [hm] at h; cases h
              | some _ => rw [hm] at h; injection h with heq; exact congrArg Kraken.MachineState.pc heq.symm
          · injection h with heq; exact congrArg Kraken.MachineState.pc heq.symm
      exact (hpc s₁ h₁).trans (hpc s₂ h₂).symm
  | AMO_W amo rd rs1 rs2 =>
    dsimp only [Operation.interp] at h₁ h₂
    cases a with
    | false => cases h₁
    | true =>
      have hpc : ∀ (s : MachineData x.bits) {ms' : MachineState x.bits},
          effectsEval? (s.load (s.regs.get rs1) .W32 fun oldVal s' =>
            s'.store (s.regs.get rs1) (mw := .W32) (amo.eval oldVal ((s.regs.get rs2).setWidth 32)) fun s'' =>
              s''.setReg rd (oldVal.signExtend x.bits) (fun d' => .done ⟨d', p.upper⟩)) = some ms' →
          ms'.pc = p.upper := by
        intro s ms' h
        unfold MachineData.load at h
        split at h
        · cases h
        · rw [require_access_eval_ok .require_read_access (fun _ _ => rfl)] at h
          cases hm : Mem.loadInt s.dmem _ 4 with
          | none => rw [hm] at h; cases h
          | some i =>
            rw [hm] at h
            dsimp only at h
            unfold MachineData.store at h
            split at h
            · cases h
            · rw [require_access_eval_ok .require_write_access (fun _ _ => rfl)] at h
              cases hm2 : Mem.loadInt s.dmem _ 4 with
              | none => rw [hm2] at h; cases h
              | some _ => rw [hm2] at h; injection h with heq; exact congrArg Kraken.MachineState.pc heq.symm
      exact (hpc s₁ h₁).trans (hpc s₂ h₂).symm
  | CSRRW _ _ csr | CSRRWI _ _ csr =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases z with
    | false => cases h₁
    | true =>
      dsimp only at h₁ h₂
      cases hacc : csrAccessible priv csr true with
      | false => rw [hacc] at h₁; cases h₁
      | true => rw [hacc] at h₁ h₂; exact done_eval_eq_pc h₁ h₂ rfl
  | CSRRS _ rs1 csr | CSRRC _ rs1 csr =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases z with
    | false => cases h₁
    | true =>
      dsimp only at h₁ h₂
      cases hacc : csrAccessible priv csr (rs1 != .x0) with
      | false => rw [hacc] at h₁; cases h₁
      | true => rw [hacc] at h₁ h₂; exact done_eval_eq_pc h₁ h₂ rfl
  | CSRRSI _ uimm csr | CSRRCI _ uimm csr =>
    dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
    cases z with
    | false => cases h₁
    | true =>
      dsimp only at h₁ h₂
      cases hacc : csrAccessible priv csr (uimm % 32 != 0) with
      | false => rw [hacc] at h₁; cases h₁
      | true => rw [hacc] at h₁ h₂; exact done_eval_eq_pc h₁ h₂ rfl
  | MRET =>
    dsimp only [Operation.leakEvents, Operation.ctClass] at hleak
    injection hleak with hev; injection hev with htgt
    dsimp only [Operation.interp] at h₁ h₂
    cases priv with
    | U => cases h₁
    | M =>
      dsimp only at h₁ h₂
      split at h₁; · cases h₁
      split at h₂; · cases h₂
      exact done_eval_eq_pc h₁ h₂ (by rw [htgt])
  | WFI =>
    dsimp only [Operation.interp] at h₁ h₂
    cases priv with | U => cases h₁ | M => exact done_eval_eq_pc h₁ h₂ rfl
  | CFLUSH_D_L1 =>
    dsimp only [Operation.interp] at h₁ h₂
    cases cf with | false => cases h₁ | true => exact done_eval_eq_pc h₁ h₂ rfl

/-! ## 3. Directive-Level Constant-Time Omnisemantics (`stepCT`, `stepCTDelta`, `stepRelCT`, `StepsCT`) -/

/-- Architectural machine state paired with its accumulated constant-time leakage trace. -/
structure MachineStateCT (w : Nat) where
  ms   : MachineState w
  leak : LeakTrace w

/-- Pure deterministic single-step directive-list leakage delta (single source of truth for
`stepCT`, `stepRelCT`, and `stepCTRun`). -/
@[expose] def Directives.stepCTDelta [Labels] (cfg : Config) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64) :
    LeakTrace cfg.bits :=
  match ds with
  | [] => []
  | { directive, size := sz } :: ds =>
    let nextPc : Int64 := pc + Int64.ofNat sz
    let p : Std.Rco Int64 := ⟨pc, nextPc⟩
    match directive with
    | .label _ => Directives.stepCTDelta cfg prof ds s nextPc
    | .byteArray bs => if bs.isEmpty then Directives.stepCTDelta cfg prof ds s nextPc else []
    | .word 0 _ => Directives.stepCTDelta cfg prof ds s nextPc
    | .word _ _ => []
    | .instr i =>
      let Δ₁ := i.leakEvents cfg prof p s
      match ds with
      | [] => Δ₁
      | _ :: _ =>
        if i.op.isTaken s.regs then Δ₁
        else
          let eff := i.interp cfg s p (fun s' => .done ⟨s', nextPc⟩) (fun a s' => .done ⟨s', a⟩)
          match effectsEval? eff with
          | some ms' => Δ₁ ++ Directives.stepCTDelta cfg prof ds ms'.data nextPc
          | none => Δ₁

/-- Pure single-step leakage delta of `exe : Executable` at state `ms`. -/
@[expose] def stepCTDelta (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) : LeakTrace cfg.bits :=
  letI := exe.labels
  Directives.stepCTDelta cfg prof (exe.directivesAtAddress ms.pc) ms.data ms.pc

/-- Single-step directive-level constant-time omnisemantics over `exe : Executable`,
defined directly via `step1` and `stepCTDelta` (single source of truth, matching `byteStepCT`). -/
@[expose] def stepCT (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) (Q : MachineStateCT cfg.bits → Prop) : Prop :=
  step1 cfg exe st.ms (fun ms' => Q ⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩)

/-! ## 4. Core Meta-Theorems & Directive-Level Operational Semantics (`<= std3`) -/

/-- **Exact Directive-Level Factorization (`stepCT_iff_step1_delta`, `<= std3`):**
matches `byteStepCT_iff_byteStep1_delta` definitionally. -/
theorem stepCT_iff_step1_delta (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) (Q : MachineStateCT cfg.bits → Prop) :
    stepCT cfg prof exe st Q ↔
      step1 cfg exe st.ms (fun ms' => Q ⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩) :=
  Iff.rfl

theorem stepCT_mono {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st : MachineStateCT cfg.bits} {P Q : MachineStateCT cfg.bits → Prop}
    (hPQ : ∀ st', P st' → Q st') (h : stepCT cfg prof exe st P) :
    stepCT cfg prof exe st Q :=
  effects_all_mono (fun _ hp => hPQ _ hp) _ h

/-! ### 4.1 Exact Trace-Erasure Equivalence with `Kraken.RISCV.step1` -/

/-- **One-Step Trace Erasure (`stepCT_erasure_iff`, `<= std3`).** -/
theorem stepCT_erasure_iff (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    stepCT cfg prof exe ⟨ms, k⟩ (fun st' => P st'.ms) ↔ step1 cfg exe ms P :=
  Iff.rfl

/-- **Multi-Step Trace Erasure (`eventually_stepCT_erasure_iff`, `<= std3`).** -/
theorem eventually_stepCT_erasure_iff (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    Eventually (stepCT cfg prof exe) (fun st' => P st'.ms) ⟨ms, k⟩ ↔
      Eventually (step1 cfg exe) P ms := by
  constructor
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hp => cases hst; exact .done ms hp
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step ms (fun ms' => ∃ k', mid_p ⟨ms', k'⟩) ?_ ?_
      · rw [← stepCT_erasure_iff cfg prof exe ms k]
        exact stepCT_mono (fun st' hm => ⟨st'.leak, hm⟩) hstep
      · rintro ms' ⟨k', hm⟩; exact ih ⟨ms', k'⟩ hm ms' k' rfl
  · intro hev
    induction hev generalizing k with
    | done ms hp => exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hp
    | step ms mid_p hstep _ ih =>
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p st'.ms) hstep ?_
      intro st' hmid; exact ih st'.ms hmid st'.leak

/-! ### 4.2 Trace-Prefix Shift Invariance -/

/-- **One-Step Trace-Prefix Shift Invariance (`stepCT_shift_trace`, `<= std3`).** -/
theorem stepCT_shift_trace (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    stepCT cfg prof exe ⟨ms, k₀ ++ k⟩ Q ↔
      stepCT cfg prof exe ⟨ms, k⟩ (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) := by
  unfold stepCT
  simp only [List.append_assoc]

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
    | done st hq => cases hst; exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p ⟨st'.ms, k₀ ++ st'.leak⟩)
        ((stepCT_shift_trace cfg prof exe ms k₀ k mid_p).mp hstep) ?_
      intro st' hmid; exact ih ⟨st'.ms, k₀ ++ st'.leak⟩ hmid st'.ms st'.leak rfl
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hq => cases hst; exact Eventually.done (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => ∃ k', st'.leak = k₀ ++ k' ∧ mid_p ⟨st'.ms, k'⟩) ?_ ?_
      · rw [stepCT_shift_trace cfg prof exe ms k₀ k]
        exact stepCT_mono (fun st' hm => ⟨st'.leak, rfl, hm⟩) hstep
      · rintro st' ⟨k', hk', hm⟩
        rcases st' with ⟨ms', leak'⟩; dsimp only at hk'; subst hk'
        exact ih ⟨ms', k'⟩ hm ms' k' rfl

/-! ### 4.3 General Profile Projection (`p₁.Refines p₂`) -/

theorem Directives.stepCTDelta_project [Labels] (cfg : Config)
    {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64) :
    LeakTrace.project p₂ (Directives.stepCTDelta cfg p₁ ds s pc) =
      Directives.stepCTDelta cfg p₂ ds s pc := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s (pc + Int64.ofNat sz)
    | byteArray bs =>
      dsimp only [Directives.stepCTDelta]
      split
      · exact ih s (pc + Int64.ofNat sz)
      · rfl
    | word n _ => cases n with | zero => exact ih s (pc + Int64.ofNat sz) | succ _ => rfl
    | instr i =>
      dsimp only [Directives.stepCTDelta]
      cases ds with
      | nil => exact Instr.leakEvents_project cfg href i _ s
      | cons d₂ ds' =>
        dsimp only
        split
        · exact Instr.leakEvents_project cfg href i _ s
        · cases effectsEval? (i.interp cfg s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)) with
          | none => exact Instr.leakEvents_project cfg href i _ s
          | some ms' =>
            rw [LeakTrace.project_append, Instr.leakEvents_project cfg href i _ s,
              ih ms'.data (pc + Int64.ofNat sz)]

/-- **One-Step Profile Projection (`stepCT_project_profile`, `<= std3`):**
for ANY profile refinement `p₁.Refines p₂` (e.g. `serialShiftEarlyOutMul → zkt` or `zkt → bao1x`),
every `p₁` step projects onto a `p₂` step via `LeakTrace.project p₂`. -/
theorem stepCT_project_profile (cfg : Config) {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (exe : Executable) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : stepCT cfg p₁ exe ⟨ms, k⟩ Q) :
    stepCT cfg p₂ exe ⟨ms, LeakTrace.project p₂ k⟩
      (fun st' => ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩) := by
  refine effects_all_mono (fun ms' hq => ?_) _ h
  refine ⟨k ++ stepCTDelta cfg p₁ exe ms, ?_, hq⟩
  rw [LeakTrace.project_append]
  exact congrArg (LeakTrace.project p₂ k ++ ·)
    (@Directives.stepCTDelta_project exe.labels cfg p₁ p₂ href
      (exe.directivesAtAddress ms.pc) ms.data ms.pc)

/-- **Multi-Step Profile Projection (`eventually_stepCT_project_profile`, `<= std3`).** -/
theorem eventually_stepCT_project_profile (cfg : Config) {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (exe : Executable) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : Eventually (stepCT cfg p₁ exe) Q ⟨ms, k⟩) :
    Eventually (stepCT cfg p₂ exe)
      (fun st' => ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩)
      ⟨ms, LeakTrace.project p₂ k⟩ := by
  generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at h
  induction h generalizing ms k with
  | done st hq =>
    cases hst
    exact Eventually.done (⟨ms, LeakTrace.project p₂ k⟩ : MachineStateCT cfg.bits) ⟨k, rfl, hq⟩
  | step st mid_p hstep _ ih =>
    cases hst
    refine Eventually.step (⟨ms, LeakTrace.project p₂ k⟩ : MachineStateCT cfg.bits)
      (fun st' : MachineStateCT cfg.bits =>
        ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ mid_p ⟨st'.ms, k₁⟩)
      (stepCT_project_profile cfg href exe ms k mid_p hstep) ?_
    rintro st' ⟨k₁, hproj, hmid⟩
    rcases st' with ⟨ms', leak'⟩; dsimp only at hproj; subst hproj
    exact ih ⟨ms', k₁⟩ hmid ms' k₁ rfl

/-! ### 4.4 Configuration Monotonicity (`Config.SubConfig`) -/

private theorem load_all_to_done {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth)
    (rd : Reg) (f : mw.type → BitVec w) (pc' : Int64)
    {next : MachineData w → Effects w} {P : MachineState w → Prop}
    (h : (s.load addr mw (fun val s' => s'.setReg rd (f val) next)).All P) :
    (s.load addr mw (fun val s' => s'.setReg rd (f val) (fun d' => .done ⟨d', pc'⟩))).All
      (fun ms' => (next ms'.data).All P) := by
  unfold MachineData.load at h ⊢
  split at h
  · rename_i hc; rw [ite_eq_left hc]; exact h
  · rename_i hc; rw [ite_eq_right hc]
    simp only [Kraken.Effects.All_require_read_access] at h ⊢
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; exact h
    | some i => rw [hm] at h; exact h

private theorem store_all_to_done {w : Nat} (s : MachineData w) (addr : BitVec w) {mw : MemWidth}
    (v : mw.type) (pc' : Int64) {next : MachineData w → Effects w} {P : MachineState w → Prop}
    (h : (s.store addr v next).All P) :
    (s.store addr v (fun d' => .done ⟨d', pc'⟩)).All (fun ms' => (next ms'.data).All P) := by
  unfold MachineData.store at h ⊢
  split at h
  · rename_i hc; rw [ite_eq_left hc]; exact h
  · rename_i hc; rw [ite_eq_right hc]
    simp only [Kraken.Effects.All_require_write_access] at h ⊢
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; exact h
    | some _ => rw [hm] at h; exact h

private theorem operation_interp_not_taken_ok [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) (hf : op.isTaken s.regs = false)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    {P : MachineState cfg.bits → Prop}
    (hall : (op.interp cfg p s next jmp).All P) :
    ∃ ms', effectsEval? (op.interp cfg p s (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)) =
      some ms' ∧ (next ms'.data).All P := by
  have hdet : (op.interp cfg p s (fun s' => .done ⟨s', p.upper⟩)
      (fun a s' => .done ⟨s', a⟩)).deterministic = true :=
    Operation.interp_deterministic cfg op p s (fun _ => rfl) (fun _ _ => rfl)
  rw [← effects_all_iff_eval_of_deterministic _ hdet (fun ms' => (next ms'.data).All P)]
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases op with
  | JAL _ _ | JALR _ _ _ | MRET => cases hf
  | ANDN _ _ _ | ORN _ _ _ | XNOR _ _ _ | CLZ _ _ | CTZ _ _ | CPOP _ _
  | MAX _ _ _ | MAXU _ _ _ | MIN _ _ _ | MINU _ _ _ | SEXT_B _ _ | SEXT_H _ _
  | ROL _ _ _ | ROR _ _ _ | ORC_B _ _ | REV8 _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases zbb with | false => exact hall | true => exact hall
  | ZEXT_H _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    generalize (zbb || zbkb) = ok at hall ⊢
    cases ok with | false => exact hall | true => exact hall
  | RORI _ _ sh =>
    dsimp only [Operation.interp] at hall ⊢
    cases zbb with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢; generalize decide (sh < x.bits) = ok at hall ⊢
      cases ok with | false => exact hall | true => exact hall
  | SH1ADD _ _ _ | SH2ADD _ _ _ | SH3ADD _ _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases zba with | false => exact hall | true => exact hall
  | BCLR _ _ _ | BEXT _ _ _ | BINV _ _ _ | BSET _ _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases zbs with | false => exact hall | true => exact hall
  | BCLRI _ _ sh | BEXTI _ _ sh | BINVI _ _ sh | BSETI _ _ sh =>
    dsimp only [Operation.interp] at hall ⊢
    cases zbs with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢; generalize decide (sh < x.bits) = ok at hall ⊢
      cases ok with | false => exact hall | true => exact hall
  | BREV8 _ _ | PACK _ _ _ | PACKH _ _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases zbkb with | false => exact hall | true => exact hall
  | ZIP _ _ | UNZIP _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases zbkb with | false => exact hall | true => cases x with | RV32 => exact hall | RV64 => exact hall
  | CLMUL _ _ _ | CLMULH _ _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases zbkc with | false => exact hall | true => exact hall
  | CZERO_EQZ _ _ _ | CZERO_NEZ _ _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases zic with | false => exact hall | true => exact hall
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.isTaken] at hf
    dsimp only [Operation.interp] at hall ⊢
    rw [hf] at hall ⊢; exact hall
  | LUI _ _ | AUIPC _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | FENCE _ _ | FENCE_I | ECALL | EBREAK => exact hall
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    exact load_all_to_done _ _ _ _ _ p.upper hall
  | LD _ _ | LWU _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases x with | RV32 => exact hall | RV64 => exact load_all_to_done _ _ _ _ _ p.upper hall
  | SB _ _ | SH _ _ | SW _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    exact store_all_to_done _ _ _ p.upper hall
  | SD _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases x with | RV32 => exact hall | RV64 => exact store_all_to_done _ _ _ p.upper hall
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    dsimp only [Operation.interp] at hall ⊢
    generalize decide (sh < x.bits) = ok at hall ⊢
    cases ok with | false => exact hall | true => exact hall
  | ADDIW _ _ _ | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _ =>
    dsimp only [Operation.interp, evalWordOp] at hall ⊢
    cases x with | RV32 => exact hall | RV64 => exact hall
  | SLLIW _ _ sh | SRLIW _ _ sh | SRAIW _ _ sh =>
    dsimp only [Operation.interp] at hall ⊢
    cases x with
    | RV32 => exact hall
    | RV64 =>
      dsimp only at hall ⊢; generalize decide (sh < 32) = ok at hall ⊢
      cases ok with | false => exact hall | true => exact hall
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _ =>
    dsimp only [Operation.interp] at hall ⊢
    cases m with | false => exact hall | true => exact hall
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
    dsimp only [Operation.interp, evalWordOp] at hall ⊢
    cases m with | false => exact hall | true => cases x with | RV32 => exact hall | RV64 => exact hall
  | LR_W rd rs1 =>
    dsimp only [Operation.interp] at hall ⊢
    cases a with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢
      unfold MachineData.load at hall ⊢
      split at hall
      · rename_i hc; rw [ite_eq_left hc]; exact hall
      · rename_i hc; rw [ite_eq_right hc]
        simp only [Kraken.Effects.All_require_read_access] at hall ⊢
        cases hm : Mem.loadInt s.dmem (s.regs.get rs1) 4 with
        | none => rw [hm] at hall; exact hall
        | some i => rw [hm] at hall; exact hall
  | SC_W rd rs1 rs2 =>
    dsimp only [Operation.interp] at hall ⊢
    cases a with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢
      split at hall
      · rename_i hc; rw [ite_eq_left hc]; exact hall
      · rename_i hc; rw [ite_eq_right hc]
        split at hall
        · rename_i hr; rw [ite_eq_left hr]
          unfold MachineData.store at hall ⊢
          split at hall
          · rename_i hca; rw [ite_eq_left hca]; exact hall
          · rename_i hca; rw [ite_eq_right hca]
            simp only [Kraken.Effects.All_require_write_access] at hall ⊢
            cases hm : Mem.loadInt s.dmem (s.regs.get rs1) 4 with
            | none => rw [hm] at hall; exact hall
            | some _ => rw [hm] at hall; exact hall
        · rename_i hr; rw [ite_eq_right hr]; exact hall
  | AMO_W amo rd rs1 rs2 =>
    dsimp only [Operation.interp] at hall ⊢
    cases a with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢
      unfold MachineData.load at hall ⊢
      split at hall
      · rename_i hc; rw [ite_eq_left hc]; exact hall
      · rename_i hc; rw [ite_eq_right hc]
        simp only [Kraken.Effects.All_require_read_access] at hall ⊢
        cases hm : Mem.loadInt s.dmem (s.regs.get rs1) 4 with
        | none => rw [hm] at hall; exact hall
        | some i =>
          rw [hm] at hall
          dsimp only at hall ⊢
          unfold MachineData.store at hall ⊢
          split at hall
          · rename_i hc2; rw [ite_eq_left hc2]; exact hall
          · rename_i hc2; rw [ite_eq_right hc2]
            simp only [Kraken.Effects.All_require_write_access] at hall ⊢
            cases hm2 : Mem.loadInt s.dmem (s.regs.get rs1) 4 with
            | none => rw [hm2] at hall; exact hall
            | some _ => rw [hm2] at hall; exact hall
  | CSRRW _ _ csr | CSRRWI _ _ csr =>
    dsimp only [Operation.interp] at hall ⊢
    cases z with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢
      cases hacc : csrAccessible priv csr true with
      | false => rw [hacc] at hall; exact hall
      | true => rw [hacc] at hall; exact hall
  | CSRRS _ rs1 csr | CSRRC _ rs1 csr =>
    dsimp only [Operation.interp] at hall ⊢
    cases z with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢
      cases hacc : csrAccessible priv csr (rs1 != .x0) with
      | false => rw [hacc] at hall; exact hall
      | true => rw [hacc] at hall; exact hall
  | CSRRSI _ uimm csr | CSRRCI _ uimm csr =>
    dsimp only [Operation.interp] at hall ⊢
    cases z with
    | false => exact hall
    | true =>
      dsimp only at hall ⊢
      cases hacc : csrAccessible priv csr (uimm % 32 != 0) with
      | false => rw [hacc] at hall; exact hall
      | true => rw [hacc] at hall; exact hall
  | WFI =>
    dsimp only [Operation.interp] at hall ⊢
    cases priv with | U => exact hall | M => exact hall
  | CFLUSH_D_L1 =>
    dsimp only [Operation.interp] at hall ⊢
    cases cf with | false => exact hall | true => exact hall

private theorem directives_stepCTDelta_mono_config [Labels] {x : Xlen}
    {m₁ m₂ c₁ c₂ a₁ a₂ z₁ z₂ cf₁ cf₂ zbb₁ zbb₂ zba₁ zba₂ zbs₁ zbs₂ zbkb₁ zbkb₂ zbkc₁ zbkc₂ zic₁ zic₂ : Bool}
    {p₁ p₂ : PrivMode}
    (hsub : Config.SubConfig
      ⟨x, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
      ⟨x, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩)
    (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData x.bits) (pc : Int64)
    {P : MachineState x.bits → Prop}
    (hsafe : (Directives.interp ⟨x, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
      ds s pc (fun pc' s' => .done ⟨s', pc'⟩)).All P) :
    Directives.stepCTDelta ⟨x, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
      prof ds s pc =
      Directives.stepCTDelta ⟨x, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
      prof ds s pc := by
  let cfg₁ : Config :=
    ⟨x, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  let cfg₂ : Config :=
    ⟨x, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  change (Directives.interp cfg₁ ds s pc (fun pc' s' => .done ⟨s', pc'⟩)).All P at hsafe
  change Directives.stepCTDelta cfg₁ prof ds s pc = Directives.stepCTDelta cfg₂ prof ds s pc
  have hsubCopy : cfg₁.SubConfig cfg₂ := hsub
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s (pc + Int64.ofNat sz) hsafe
    | byteArray bs =>
      dsimp only [Directives.interp, Directive.interp] at hsafe
      dsimp only [Directives.stepCTDelta]
      split at hsafe <;> rename_i hbs
      · rw [ite_eq_left hbs, ite_eq_left hbs]; exact ih s (pc + Int64.ofNat sz) hsafe
      · exact hsafe.elim
    | word n _ =>
      cases n with
      | zero => exact ih s (pc + Int64.ofNat sz) hsafe
      | succ _ => exact hsafe.elim
    | instr i =>
      dsimp only [Directives.stepCTDelta]
      have hleak :
          i.leakEvents cfg₁ prof ⟨pc, pc + Int64.ofNat sz⟩ s =
            i.leakEvents cfg₂ prof ⟨pc, pc + Int64.ofNat sz⟩ s := rfl
      cases ds with
      | nil => exact hleak
      | cons d₂ ds' =>
        dsimp only
        cases ht : i.op.isTaken s.regs with
        | true => simp only [↓reduceIte]; exact hleak
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [Directives.interp, Directive.interp, Instr.interp, Kraken.Effects.All] at hsafe
          obtain ⟨ms', hrun₁, hnext⟩ := operation_interp_not_taken_ok cfg₁ i.op
            ⟨pc, pc + Int64.ofNat sz⟩ s ht hsafe
          have hdet₁ := Instr.interp_deterministic cfg₁ i s ⟨pc, pc + Int64.ofNat sz⟩
            (next := fun s' => .done ⟨s', pc + Int64.ofNat sz⟩)
            (jmp := fun a s' => .done ⟨s', a⟩) (fun _ => rfl) (fun _ _ => rfl)
          have hdet₂ := Instr.interp_deterministic cfg₂ i s ⟨pc, pc + Int64.ofNat sz⟩
            (next := fun s' => .done ⟨s', pc + Int64.ofNat sz⟩)
            (jmp := fun a s' => .done ⟨s', a⟩) (fun _ => rfl) (fun _ _ => rfl)
          have hall₁ : (i.interp cfg₁ s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)).All
              (· = ms') :=
            (effects_all_iff_eval_of_deterministic _ hdet₁ _).mpr ⟨ms', hrun₁, rfl⟩
          have hall₂ := Instr.interp_mono_config (cfg₁ := cfg₁) (cfg₂ := cfg₂)
            hsubCopy i s ⟨pc, pc + Int64.ofNat sz⟩ _ _ _ hall₁
          obtain ⟨ms₂, hrun₂, rfl⟩ := (effects_all_iff_eval_of_deterministic _ hdet₂ _).mp hall₂
          have hrun₁' : effectsEval? (i.interp cfg₁ s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)) =
              some ms₂ := hrun₁
          rw [hrun₁', hrun₂]
          exact congrArg (i.leakEvents cfg₁ prof ⟨pc, pc + Int64.ofNat sz⟩ s ++ ·)
            (ih ms₂.data (pc + Int64.ofNat sz) hnext)

/-- **One-Step Config Monotonicity (`stepCT_mono_config`, `<= std3`).** -/
theorem stepCT_mono_config {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : stepCT cfg₁ prof exe st Q) :
    stepCT cfg₂ prof exe (hcfg.bits_eq ▸ st) (hcfg.bits_eq ▸ Q) := by
  have hsubCopy := hcfg
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hcfg with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx; cases hx
  unfold stepCT at h ⊢
  dsimp only [Config.SubConfig.bits_eq] at hsubCopy ⊢
  have hdelta :
      stepCTDelta ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩ prof exe st.ms =
      stepCTDelta ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩ prof exe st.ms :=
    @directives_stepCTDelta_mono_config exe.labels x₁
      m₁ m₂ c₁ c₂ a₁ a₂ z₁ z₂ cf₁ cf₂ zbb₁ zbb₂ zba₁ zba₂ zbs₁ zbs₂ zbkb₁ zbkb₂ zbkc₁ zbkc₂ zic₁ zic₂
      p₁ p₂ hsubCopy prof (exe.directivesAtAddress st.ms.pc) st.ms.data st.ms.pc _ h
  rw [← hdelta]
  exact @Directives.interp_mono_config exe.labels _ _ hsubCopy
    (exe.directivesAtAddress st.ms.pc) st.ms.data st.ms.pc _ _ h

/-- **Multi-Step Config Monotonicity (`eventually_stepCT_mono_config`, `<= std3`).** -/
theorem eventually_stepCT_mono_config {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : Eventually (stepCT cfg₁ prof exe) Q st) :
    Eventually (stepCT cfg₂ prof exe) (hcfg.bits_eq ▸ Q) (hcfg.bits_eq ▸ st) := by
  have hsubCopy := hcfg
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hcfg with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx; cases hx
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    refine .step s mid_p ?_ ih
    exact stepCT_mono_config hsubCopy prof exe s mid_p hstep

/-! ### 4.5 Symbolic Stepping, Label Monotonicity, and `WellFormedLayout` Helpers -/

theorem Directives.stepCTDelta_mono_labels {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
    (cfg : Config) (prof : CtProfile) (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData cfg.bits) (pc : Int64) :
    @Directives.stepCTDelta L₁ cfg prof ds s pc =
      @Directives.stepCTDelta L₂ cfg prof ds s pc := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    have hb_hd := hb { directive := d, size := sz } List.mem_cons_self
    have hb_tl : ∀ c' ∈ ds, ∀ l ∈ c'.directive.usedLabels, (L₁.label? l).isSome :=
      fun c' hc' => hb c' (List.mem_cons_of_mem _ hc')
    cases d with
    | label _ => exact ih hb_tl s (pc + Int64.ofNat sz)
    | byteArray bs =>
      dsimp only [Directives.stepCTDelta]
      split
      · exact ih hb_tl s (pc + Int64.ofNat sz)
      · rfl
    | word n _ => cases n with | zero => exact ih hb_tl s (pc + Int64.ofNat sz) | succ _ => rfl
    | instr i =>
      dsimp only [Directives.stepCTDelta]
      have hleak :
          @Instr.leakEvents L₁ cfg prof i ⟨pc, pc + Int64.ofNat sz⟩ s =
            @Instr.leakEvents L₂ cfg prof i ⟨pc, pc + Int64.ofNat sz⟩ s := by
        unfold Instr.leakEvents
        exact congrArg (LeakEvent.execPc pc :: ·)
          (Operation.leakEvents_mono_labels hL cfg prof i.op hb_hd ⟨pc, pc + Int64.ofNat sz⟩ s)
      cases ds with
      | nil => exact hleak
      | cons d₂ ds' =>
        dsimp only
        rw [hleak]
        split
        · rfl
        · rw [Instr.interp_mono hL cfg i hb_hd]
          cases effectsEval? (@Instr.interp L₂ cfg i s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)) with
          | none => rfl
          | some ms' => exact congrArg (_ ++ ·) (ih hb_tl ms'.data (pc + Int64.ofNat sz))

theorem Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix [Labels] (cfg : Config)
    (prof : CtProfile) {p : Program} [l : Layout p] {pc : Int64}
    {rest : List (Kraken.Sized Directive)}
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : MachineData cfg.bits) :
    Directives.stepCTDelta cfg prof (p.toExecutable.directivesAtAddress pc) s pc =
      Directives.stepCTDelta cfg prof rest s pc := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Kraken.Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    unfold Kraken.Layout.size at hz0
    rw [hd'] at hz0
    have hadd0 : pc + Int64.ofNat 0 = pc := by simp
    cases d' with
    | instr _ => exact absurd hz0 (Nat.ne_of_gt (l.instrSize_pos m))
    | label _ =>
      dsimp only [List.cons_append, Directives.stepCTDelta]
      rw [hadd0]; exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | byteArray bs =>
      have hemp : bs.isEmpty = true := by simp [ByteArray.isEmpty, show bs.size = 0 from hz0]
      dsimp only [List.cons_append, Directives.stepCTDelta]
      simp only [hemp, hadd0, ↓reduceIte]
      exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | word bytes _ =>
      have h0 : bytes = 0 := hz0; subst h0
      dsimp only [List.cons_append, Directives.stepCTDelta]
      rw [hadd0]; exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- **Fragment-Embedding Monotonicity (`Eventually.stepCT_mono_of_zeroSizePrefix`, `<= std3`):**
wires `Operation.leakEvents_mono_labels` into `Eventually (stepCT ...)` matching
`Kraken.RISCV.Eventually.mono_of_zeroSizePrefix`. -/
theorem Eventually.stepCT_mono_of_zeroSizePrefix (cfg : Config) (prof : CtProfile)
    {p q : Program} [Kraken.Layout p] [Kraken.Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineStateCT cfg.bits → Prop} {init : MachineStateCT cfg.bits}
    (h : Eventually (stepCT cfg prof p.toExecutable) post init) :
    Eventually (stepCT cfg prof q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.ms.pc
    · refine .step s mid_p ?_ ih
      dsimp only [stepCT, step1, Executable.step, stepCTDelta] at hstep ⊢
      have hb : ∀ c ∈ p.toExecutable.directivesAtAddress s.ms.pc,
          ∀ l ∈ Directive.usedLabels c.directive, (p.toExecutable.labels.label? l).isSome := by
        intro c hc l hl
        obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
        exact Kraken.label?_isSome_of_mem
          (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
      letI := q.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg (hdirs s.ms.pc hpc),
        Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof (hdirs s.ms.pc hpc),
        ← Directives.interp_mono hlabels cfg _ hb,
        ← Directives.stepCTDelta_mono_labels hlabels cfg prof _ hb]
      exact hstep
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.ms.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.ms.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc
              (Nat.pos_of_ne_zero hz))⟩
      dsimp only [stepCT, step1, Executable.step, stepCTDelta] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hall0,
        Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hall0] at hstep
      dsimp only [Directives.interp, Directives.stepCTDelta, Kraken.Effects.All] at hstep
      rw [List.append_nil] at hstep
      exact ih s hstep

/-- Symbolic single-instruction stepping rule for `stepCT` on a `[WellFormedLayout p]` program. -/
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
  have hpos : 0 < l.size k := by unfold Kraken.Layout.size; rw [hd]; exact l.instrSize_pos k
  have hc : p.toExecutable.program[k]? = some { directive := .instr i, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  refine Eventually.step (⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ : MachineStateCT cfg.bits)
    (fun st' => Eventually (stepCT cfg prof p.toExecutable) post st') ?_ (fun _ hm => hm)
  unfold stepCT step1 Executable.step stepCTDelta
  dsimp only
  have hz := Kraken.Program.directivesAtAddress_addrOf p hd hpos
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz]
  dsimp only [Directives.interp, Directive.interp, Directives.stepCTDelta]
  rw [← hsucc]
  exact h

/-- Zero-size label address equality helper for stepping across `.label` directives. -/
theorem addrOf_succ_of_label {p : Program} [l : WellFormedLayout p] {k : Nat} {lbl : Label}
    (hd : p[k]? = some (.label lbl)) :
    p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  have hsz : l.size k = 0 := by unfold Kraken.Layout.size; rw [hd]
  have hc : p.toExecutable.program[k]? = some { directive := .label lbl, size := 0 } := by
    rw [← hsz]; simp [Kraken.Layout.apply_getElem?, hd]
  simpa using p.toExecutable.addrOf_succ hc

/-- **Unified Symbolic Directive Stepping (`stepCT_at`, `<= std3`):**
matches `Kraken.RISCV.step_at` — automatically steps across `.label` (and any zero-size directive)
with zero trace change, and steps `.instr` via `stepCT_at_instr`. -/
theorem stepCT_at (cfg : Config) (prof : CtProfile) {p : Program} [l : WellFormedLayout p]
    {k : Nat} {d : Directive} (hd : p[k]? = some d)
    {post : MachineStateCT cfg.bits → Prop} {s : MachineData cfg.bits}
    {tr : LeakTrace cfg.bits}
    (h : letI := p.toExecutable.labels
      let span : Std.Rco Int64 := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
      let tr' := tr ++ d.leakEvents cfg prof span s
      (d.interp cfg s span
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (fun ms' =>
          Eventually (stepCT cfg prof p.toExecutable) post ⟨ms', tr'⟩)) :
    Eventually (stepCT cfg prof p.toExecutable) post ⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ := by
  cases d with
  | instr i => exact stepCT_at_instr cfg prof hd h
  | label lbl =>
    have hsucc := addrOf_succ_of_label hd
    dsimp only [Directive.interp, Directive.leakEvents, Kraken.Effects.All] at h
    rw [hsucc, List.append_nil] at h; exact h
  | byteArray bs =>
    dsimp only [Directive.interp, Directive.leakEvents] at h
    by_cases hemp : bs.isEmpty = true
    · simp only [hemp, ↓reduceIte, Kraken.Effects.All, List.append_nil] at h
      have hsz : l.size k = 0 := by
        unfold Kraken.Layout.size; rw [hd]; simpa [ByteArray.isEmpty] using hemp
      have hc : p.toExecutable.program[k]? = some { directive := .byteArray bs, size := 0 } := by
        simp [Kraken.Layout.apply_getElem?, hd, hsz]
      have hsucc : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
        simpa using p.toExecutable.addrOf_succ hc
      rw [hsucc] at h; exact h
    · have hne : bs.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h; exact h.elim
  | word n e =>
    cases n with
    | zero =>
      dsimp only [Directive.interp, Directive.leakEvents, Kraken.Effects.All] at h
      have hsz : l.size k = 0 := by unfold Kraken.Layout.size; rw [hd]
      have hc : p.toExecutable.program[k]? = some { directive := .word 0 e, size := 0 } := by
        simp [Kraken.Layout.apply_getElem?, hd, hsz]
      have hsucc : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
        simpa using p.toExecutable.addrOf_succ hc
      rw [hsucc, List.append_nil] at h; exact h
    | succ m => exact h.elim

/-- Any non-empty `[WellFormedLayout p]` program whose final directive has positive size (e.g.
an `.instr`) has NO directives at `p.toExecutable.addrOf p.length`, making `addrOf p.length`
an absorbing terminal exit PC for `HasPubLeakAt` / `IsConstantTimeAt`. -/
theorem directivesAtAddress_addrOf_length {p : Program} [l : WellFormedLayout p]
    (hne : 0 < p.length) (hlast : 0 < l.size (p.length - 1)) :
    p.toExecutable.directivesAtAddress (p.toExecutable.addrOf p.length) = [] := by
  cases h : p.toExecutable.directivesAtAddress (p.toExecutable.addrOf p.length) with
  | nil => rfl
  | cons c cs =>
    exfalso
    have hmem : c ∈ p.toExecutable.directivesAtAddress (p.toExecutable.addrOf p.length) := by
      rw [h]; exact List.mem_cons_self
    obtain ⟨i, _, hiAddr⟩ := Kraken.Program.mem_directivesAtAddress p hmem
    have hlast_c : p.toExecutable.program[p.length - 1]? =
        some { directive := p[p.length - 1]'(by omega), size := l.size (p.length - 1) } := by
      simp [Kraken.Layout.apply_getElem?, List.getElem?_eq_getElem (by omega : p.length - 1 < p.length)]
    have hlast_succ : p.toExecutable.sizeBefore p.length =
        p.toExecutable.sizeBefore (p.length - 1) + l.size (p.length - 1) := by
      have h1 := p.toExecutable.sizeBefore_succ hlast_c
      simpa [Nat.sub_add_cancel hne] using h1
    have hmono := p.toExecutable.sizeBefore_mono (by omega : i.val ≤ p.length - 1)
    have hlt_size : p.toExecutable.sizeBefore i.val < p.toExecutable.sizeBefore p.length := by omega
    have hlen_eq : p.toExecutable.sizeBefore p.length = p.size := by
      unfold Kraken.Executable.sizeBefore
      have hlen : p.toExecutable.program.length = p.length := by simp [Kraken.Layout.apply]
      rw [List.take_of_length_le (Nat.le_of_eq hlen)]
      exact Kraken.Program.map_size_toExecutable_eq p
    have hlt64 : p.toExecutable.sizeBefore p.length < 2 ^ 64 := hlen_eq ▸ l.no_overflow
    have hne_ofNat : Int64.ofNat (p.toExecutable.sizeBefore i.val) ≠
        Int64.ofNat (p.toExecutable.sizeBefore p.length) := by
      intro heq
      have hval := congrArg (fun x : Int64 => x.toUInt64.toNat) heq
      have hnat : ∀ n, n < 2 ^ 64 → (Int64.ofNat n).toUInt64.toNat = n := fun n hn => by
        change n % 2 ^ 64 = n; exact Nat.mod_eq_of_lt hn
      rw [hnat _ (by omega), hnat _ hlt64] at hval; omega
    unfold Kraken.Executable.addrOf at hiAddr
    exact hne_ofNat (by have h1 := congrArg (fun x => x - p.toExecutable.startAddr) hiAddr; grind)

/-! ### 4.6 Directive-Level Operational Semantics (`stepRelCT`, `StepsCT`, `stepCTRun`) -/

/-- Operational single-step directive-level constant-time transition relation dual to `stepCT`. -/
@[expose] def stepRelCT (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st st' : MachineStateCT cfg.bits) : Prop :=
  effectsEval? (Executable.step cfg exe st.ms .done) = some st'.ms ∧
    st'.leak = st.leak ++ stepCTDelta cfg prof exe st.ms

/-- Determinism of `stepRelCT`. -/
theorem stepRelCT_det {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st st₁ st₂ : MachineStateCT cfg.bits}
    (h₁ : stepRelCT cfg prof exe st st₁) (h₂ : stepRelCT cfg prof exe st st₂) :
    st₁ = st₂ := by
  rcases st₁ with ⟨ms₁, k₁⟩; rcases st₂ with ⟨ms₂, k₂⟩
  rcases h₁ with ⟨hr₁, hk₁⟩; rcases h₂ with ⟨hr₂, hk₂⟩
  dsimp only at hr₁ hr₂ hk₁ hk₂
  rw [hr₁] at hr₂; injection hr₂ with hms; rw [hms, hk₁, hk₂]

theorem stepRelCT_sound {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st st' : MachineStateCT cfg.bits} {P : MachineStateCT cfg.bits → Prop}
    (hstep : stepCT cfg prof exe st P) (hr : stepRelCT cfg prof exe st st') : P st' := by
  have hdet := Executable.step_deterministic cfg exe st.ms
  obtain ⟨ms, hrun, hp⟩ := (effects_all_iff_eval_of_deterministic _ hdet _).mp hstep
  rcases st' with ⟨ms', leak'⟩; rcases hr with ⟨hrun', hleak'⟩
  dsimp only at hrun' hleak'
  rw [hrun] at hrun'; injection hrun' with hms; subst hms; rw [hleak']; exact hp

theorem stepRelCT_exists {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st : MachineStateCT cfg.bits} {P : MachineStateCT cfg.bits → Prop}
    (hstep : stepCT cfg prof exe st P) :
    ∃ st', stepRelCT cfg prof exe st st' ∧ P st' := by
  have hdet := Executable.step_deterministic cfg exe st.ms
  obtain ⟨ms', hrun, hp⟩ := (effects_all_iff_eval_of_deterministic _ hdet _).mp hstep
  exact ⟨⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩, ⟨hrun, rfl⟩, hp⟩

/-- Multi-step operational directive-level constant-time trace closure (`stepRelCT*`). -/
inductive StepsCT (cfg : Config) (prof : CtProfile) (exe : Executable) :
    MachineStateCT cfg.bits → MachineStateCT cfg.bits → Prop where
  | refl (st : MachineStateCT cfg.bits) : StepsCT cfg prof exe st st
  | step {st st₁ st₂ : MachineStateCT cfg.bits} :
      stepRelCT cfg prof exe st st₁ →
      StepsCT cfg prof exe st₁ st₂ →
      StepsCT cfg prof exe st st₂

/-- **Totality of `Eventually (stepCT ...)` (`eventually_ct_exists_steps`, `<= std3`).** -/
theorem eventually_ct_exists_steps {cfg : Config} {prof : CtProfile} {exe : Executable}
    {P : MachineStateCT cfg.bits → Prop} {st₀ : MachineStateCT cfg.bits}
    (hev : Eventually (stepCT cfg prof exe) P st₀) :
    ∃ st', StepsCT cfg prof exe st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := stepRelCT_exists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

theorem stepRelCT_stutter_of_nil {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Int64} (hexit : exe.directivesAtAddress exit = []) :
    ∀ st st', st.ms.pc = exit → (stepRelCT cfg prof exe st st' ↔ st' = st) := by
  intro st st' hpc
  unfold stepRelCT Executable.step stepCTDelta; dsimp only
  rw [hpc, hexit]
  dsimp only [Directives.interp, Directives.stepCTDelta, effectsEval?]
  rw [List.append_nil]
  rcases st with ⟨⟨d, pc⟩, k⟩; rcases st' with ⟨⟨d', pc'⟩, k'⟩
  dsimp only at hpc ⊢; subst hpc
  constructor
  · rintro ⟨h1, h2⟩; injection h1 with hms; rw [← hms, h2]
  · intro heq; cases heq; exact ⟨rfl, rfl⟩

private theorem stepsCT_stutter_of_pc_eq {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Int64} (hexit : exe.directivesAtAddress exit = [])
    {st st' : MachineStateCT cfg.bits}
    (hsteps : StepsCT cfg prof exe st st') (hpc : st.ms.pc = exit) : st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih =>
    obtain rfl := (stepRelCT_stutter_of_nil hexit _ _ hpc).mp hs
    exact ih hpc

/-- **Operational Constant-Time Soundness at Absorbing Exit (`eventually_ct_sound_at_exit`,
`<= std3`).** -/
theorem eventually_ct_sound_at_exit {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Int64} (hexit : exe.directivesAtAddress exit = [])
    {P : MachineStateCT cfg.bits → Prop} {st₀ st' : MachineStateCT cfg.bits}
    (hev : Eventually (stepCT cfg prof exe) (fun st => st.ms.pc = exit ∧ P st) st₀)
    (hsteps : StepsCT cfg prof exe st₀ st') (hpc : st'.ms.pc = exit) : P st' := by
  induction hev with
  | done s hp => rw [stepsCT_stutter_of_pc_eq hexit hsteps hp.1]; exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl =>
      have hstut : stepRelCT cfg prof exe st' st' :=
        (stepRelCT_stutter_of_nil hexit st' st' hpc).mpr rfl
      exact ih st' (stepRelCT_sound hs hstut) (.refl st')
    | step hsr hrest => exact ih _ (stepRelCT_sound hs hsr) hrest

/-- Concrete deterministic single-step runner for directive-level `stepCT` (linked directly to
`stepRelCT` via `stepCTRun_sound`). -/
@[expose] def stepCTRun (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) : Except String (MachineStateCT cfg.bits) :=
  ((Executable.step cfg exe st.ms .done).run 0).map
    (fun ms' => ⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩)

theorem stepCTRun_sound {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st st' : MachineStateCT cfg.bits}
    (h : stepCTRun cfg prof exe st = .ok st') :
    stepRelCT cfg prof exe st st' := by
  unfold stepCTRun at h
  cases hrun : (Executable.step cfg exe st.ms .done).run 0 with
  | error e => rw [hrun] at h; cases h
  | ok ms' =>
    rw [hrun] at h; injection h with heq; subst heq
    have hdet := Executable.step_deterministic cfg exe st.ms
    exact ⟨(effectsEval?_iff_run_of_deterministic _ hdet 0 ms').mpr hrun, rfl⟩

/-- **Executable-Level Control-Flow Adequacy (`stepRelCT_leak_determines_nextPc`, `<= std3`):**
at any instruction address `addrOf k` in a `[WellFormedLayout p]` program, the tuple
`(cfg, p, addrOf k, stepCTDelta)` uniquely determines the next PC `st'.ms.pc`. -/
theorem stepRelCT_leak_determines_nextPc {cfg : Config} {prof : CtProfile}
    {p : Program} [l : WellFormedLayout p] {k : Nat} {i : Instr}
    (hd : p[k]? = some (.instr i))
    {st₁ st₁' st₂ st₂' : MachineStateCT cfg.bits}
    (hpc₁ : st₁.ms.pc = p.toExecutable.addrOf k)
    (hpc₂ : st₂.ms.pc = p.toExecutable.addrOf k)
    (hr₁ : stepRelCT cfg prof p.toExecutable st₁ st₁')
    (hr₂ : stepRelCT cfg prof p.toExecutable st₂ st₂')
    (hdelta : stepCTDelta cfg prof p.toExecutable st₁.ms =
      stepCTDelta cfg prof p.toExecutable st₂.ms) :
    st₁'.ms.pc = st₂'.ms.pc := by
  have hpos : 0 < l.size k := by unfold Kraken.Layout.size; rw [hd]; exact l.instrSize_pos k
  have hz := Kraken.Program.directivesAtAddress_addrOf p hd hpos
  letI : Labels := p.toExecutable.labels
  unfold stepCTDelta at hdelta
  rw [hpc₁, hpc₂,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz] at hdelta
  dsimp only [Directives.stepCTDelta, Instr.leakEvents] at hdelta
  injection hdelta with _ hopLeak
  have hrun₁ := hr₁.1; have hrun₂ := hr₂.1
  unfold Executable.step at hrun₁ hrun₂
  rw [hpc₁, Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz] at hrun₁
  rw [hpc₂, Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz] at hrun₂
  dsimp only [Directives.interp, Directive.interp, Instr.interp, effectsEval?] at hrun₁ hrun₂
  exact Operation.leakEvents_determines_nextPc cfg prof i.op
    ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf k + Int64.ofNat (l.size k)⟩
    st₁.ms.data st₂.ms.data hopLeak hrun₁ hrun₂

/-! ## 5. Absorbing-Exit Constant-Time Contract (`IsConstantTimeAt`) & Operational Noninterference -/

/-- Explicit-predictor single-copy constant-time + functional-correctness contract with built-in
absorbing terminal PC `exit : Pub → Int64` (`exe.directivesAtAddress (exit pub) = []`), ruling
out early-`Eventually.done` vacuity by construction. -/
@[expose] def HasPubLeakAt {Pub Sec : Type} (cfg : Config) (prof : CtProfile) (exe : Executable)
    (exit : Pub → Int64)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop)
    (pubLeak : Pub → LeakTrace cfg.bits) : Prop :=
  (∀ pub, exe.directivesAtAddress (exit pub) = []) ∧
  ∀ (pub : Pub) (sec : Sec) (k₀ : LeakTrace cfg.bits), valid pub sec →
    Eventually (stepCT cfg prof exe)
      (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)
      ⟨mkInit pub sec, k₀⟩

/-- Existential single-copy constant-time contract with absorbing terminal exit `exit`: there
exists a single secret-independent leakage predictor `pubLeak : Pub → LeakTrace cfg.bits`
(quantified OUTSIDE `sec`!) satisfying `HasPubLeakAt`. -/
@[expose] def IsConstantTimeAt {Pub Sec : Type} (cfg : Config) (prof : CtProfile)
    (exe : Executable) (exit : Pub → Int64)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop) : Prop :=
  ∃ pubLeak : Pub → LeakTrace cfg.bits,
    HasPubLeakAt cfg prof exe exit mkInit valid funcPost pubLeak

theorem HasPubLeakAt.of_nil {Pub Sec : Type} {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    {pubLeak : Pub → LeakTrace cfg.bits}
    (hexit : ∀ pub, exe.directivesAtAddress (exit pub) = [])
    (h : ∀ pub sec, valid pub sec →
      Eventually (stepCT cfg prof exe)
        (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec st'.ms ∧ st'.leak = pubLeak pub)
        ⟨mkInit pub sec, []⟩) :
    HasPubLeakAt cfg prof exe exit mkInit valid funcPost pubLeak := by
  refine ⟨hexit, fun pub sec k₀ hv => ?_⟩
  have hshift := (eventually_stepCT_shift_trace cfg prof exe (mkInit pub sec) k₀ []
    (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)).mpr
  rw [List.append_nil] at hshift
  refine hshift (eventually_weaken _ _ _ _ ?_ (h pub sec hv))
  intro st' ⟨hpc, hf, hl⟩; exact ⟨hpc, hf, congrArg (k₀ ++ ·) hl⟩

/-- **Omnisemantic Two-Run Noninterference (`IsConstantTimeAt.noninterference`, `<= std3`).** -/
theorem IsConstantTimeAt.noninterference {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg prof exe exit mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    ∃ L : LeakTrace cfg.bits,
      Eventually (stepCT cfg prof exe)
        (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec₁ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₁, k₀⟩ ∧
      Eventually (stepCT cfg prof exe)
        (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec₂ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₂, k₀⟩ := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  exact ⟨pubLeak pub, hpub pub sec₁ k₀ hv₁, hpub pub sec₂ k₀ hv₂⟩

/-- **Total Operational Two-Trace Noninterference (`IsConstantTimeAt.noninterference_operational_total`,
`<= std3`):** packages BOTH existence of terminating operational `StepsCT` runs to `exit pub` AND
exact final trace equality `st₁'.leak = st₂'.leak` + functional correctness across ANY two
operational runs reaching `exit pub` from secrets `sec₁, sec₂`. -/
theorem IsConstantTimeAt.noninterference_operational_total
    {Pub Sec : Type} {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg prof exe exit mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    (∃ st₁', StepsCT cfg prof exe ⟨mkInit pub sec₁, k₀⟩ st₁' ∧ st₁'.ms.pc = exit pub) ∧
    (∃ st₂', StepsCT cfg prof exe ⟨mkInit pub sec₂, k₀⟩ st₂' ∧ st₂'.ms.pc = exit pub) ∧
    (∀ st₁' st₂',
      StepsCT cfg prof exe ⟨mkInit pub sec₁, k₀⟩ st₁' → st₁'.ms.pc = exit pub →
      StepsCT cfg prof exe ⟨mkInit pub sec₂, k₀⟩ st₂' → st₂'.ms.pc = exit pub →
      st₁'.leak = st₂'.leak ∧ funcPost pub sec₁ st₁'.ms ∧ funcPost pub sec₂ st₂'.ms) := by
  obtain ⟨pubLeak, hexit, hpub⟩ := hct
  have hev₁ := hpub pub sec₁ k₀ hv₁
  have hev₂ := hpub pub sec₂ k₀ hv₂
  obtain ⟨st₁, hs₁, hpc₁, _, _⟩ := eventually_ct_exists_steps hev₁
  obtain ⟨st₂, hs₂, hpc₂, _, _⟩ := eventually_ct_exists_steps hev₂
  refine ⟨⟨st₁, hs₁, hpc₁⟩, ⟨st₂, hs₂, hpc₂⟩, fun r₁ r₂ hr₁ hrpc₁ hr₂ hrpc₂ => ?_⟩
  have h1 := eventually_ct_sound_at_exit (hexit pub)
    (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = k₀ ++ pubLeak pub) hev₁ hr₁ hrpc₁
  have h2 := eventually_ct_sound_at_exit (hexit pub)
    (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = k₀ ++ pubLeak pub) hev₂ hr₂ hrpc₂
  exact ⟨h1.2.trans h2.2.symm, h1.1, h2.1⟩

/-- Project `IsConstantTimeAt` directly to standard functional correctness under `step1`. -/
theorem IsConstantTimeAt.to_functional {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg prof exe exit mkInit valid funcPost)
    {pub : Pub} {sec : Sec} (hv : valid pub sec) :
    Eventually (step1 cfg exe) (fun ms' => ms'.pc = exit pub ∧ funcPost pub sec ms')
      (mkInit pub sec) := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  rw [← eventually_stepCT_erasure_iff cfg prof exe (mkInit pub sec) []]
  exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) (hpub pub sec [] hv)

/-- Any program constant-time under `p₁` is automatically constant-time under any refined profile
`p₂` (`p₁.Refines p₂`, e.g. `serialShiftEarlyOutMul → zkt` and `zkt → bao1x`). -/
theorem IsConstantTimeAt.of_refines {Pub Sec : Type} {cfg : Config} {p₁ p₂ : CtProfile}
    (href : p₁.Refines p₂) {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg p₁ exe exit mkInit valid funcPost) :
    IsConstantTimeAt cfg p₂ exe exit mkInit valid funcPost := by
  obtain ⟨pubLeak, hexit, hpub⟩ := hct
  refine ⟨fun pub => LeakTrace.project p₂ (pubLeak pub),
    HasPubLeakAt.of_nil hexit fun pub sec hv => ?_⟩
  have hproj := eventually_stepCT_project_profile cfg href exe (mkInit pub sec) [] _
    (hpub pub sec [] hv)
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨k₁, hkproj, hpc, hfp, hk₁⟩
  rw [List.nil_append] at hk₁
  exact ⟨hpc, hfp, hkproj.symm.trans (congrArg (LeakTrace.project p₂) hk₁)⟩

/-- `Config.SubConfig` monotonicity preserves `IsConstantTimeAt`. -/
theorem IsConstantTimeAt.mono_config {Pub Sec : Type} {cfg₁ cfg₂ : Config}
    (hcfg : cfg₁.SubConfig cfg₂) {prof : CtProfile} {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg₁.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg₁.bits → Prop}
    (hct : IsConstantTimeAt cfg₁ prof exe exit mkInit valid funcPost) :
    IsConstantTimeAt cfg₂ prof exe exit (hcfg.bits_eq ▸ mkInit) valid (hcfg.bits_eq ▸ funcPost) := by
  have hsubCopy := hcfg
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hcfg with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx; cases hx
  obtain ⟨pubLeak, hexit, hpub⟩ := hct
  exact ⟨pubLeak, hexit, fun pub sec k₀ hv =>
    eventually_stepCT_mono_config hsubCopy prof exe _ _ (hpub pub sec k₀ hv)⟩

/-- Instantiation of generalized `AdmitsLeakTransformRel` (`ct.pdf` Def. 6.2) for ANY RISC-V
profile refinement `p₁.Refines p₂` with `γ := fun _ => LeakTrace.project p₂`. -/
theorem profile_refines_admitsLeakTransform {Pub : Type} (cfg : Config)
    {p₁ p₂ : CtProfile} (href : p₁.Refines p₂) (exe : Executable) :
    AdmitsLeakTransformRel (Pub := Pub)
      (fun ms Q => Eventually (stepCT cfg p₁ exe) (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun ms Q => Eventually (stepCT cfg p₂ exe) (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun _ => Eq) (fun _ => Eq) := by
  refine ⟨fun _ => LeakTrace.project p₂, fun _ ms t Q hEq h => ?_⟩
  subst hEq
  have hproj := eventually_stepCT_project_profile cfg href exe ms [] (fun st => Q st.ms st.leak) h
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨k₁, hkproj, hq⟩
  exact ⟨st'.ms, k₁, rfl, hq, hkproj.symm⟩

/-! ## 6. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.Operation.leakEvents_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.leakEvents_congr

/-- info: 'Kraken.RISCV.CT.zkt_op_leak_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.zkt_op_leak_spec

/-- info: 'Kraken.RISCV.Operation.interp_branch_agrees_with_isTaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_branch_agrees_with_isTaken

/-- info: 'Kraken.RISCV.Operation.interp_branch_agrees_with_leakEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_branch_agrees_with_leakEvents

/-- info: 'Kraken.RISCV.Operation.interp_load_agrees_with_leakEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_load_agrees_with_leakEvents

/-- info: 'Kraken.RISCV.Operation.interp_store_agrees_with_leakEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_store_agrees_with_leakEvents

/-- info: 'Kraken.RISCV.Operation.leakEvents_determines_nextPc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.leakEvents_determines_nextPc

/-- info: 'Kraken.RISCV.CT.stepCT_iff_step1_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.stepCT_iff_step1_delta

/-- info: 'Kraken.RISCV.CT.eventually_stepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_stepCT_erasure_iff

/-- info: 'Kraken.RISCV.CT.eventually_stepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_stepCT_shift_trace

/-- info: 'Kraken.RISCV.CT.stepCT_project_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.stepCT_project_profile

/-- info: 'Kraken.RISCV.CT.stepCT_mono_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.stepCT_mono_config

/-- info: 'Kraken.RISCV.CT.Eventually.stepCT_mono_of_zeroSizePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.Eventually.stepCT_mono_of_zeroSizePrefix

/-- info: 'Kraken.RISCV.CT.eventually_ct_sound_at_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_ct_sound_at_exit

/--
info: 'Kraken.RISCV.CT.IsConstantTimeAt.noninterference_operational_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Kraken.RISCV.CT.IsConstantTimeAt.noninterference_operational_total

/-- info: 'Kraken.RISCV.CT.profile_refines_admitsLeakTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.profile_refines_admitsLeakTransform

end Kraken.RISCV.CT
