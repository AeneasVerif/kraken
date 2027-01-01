module

public import Kraken.RISCV.CTTheory
public import Kraken.RISCV.OmniSemantics

/-!
# Constant-Time RISC-V Core Classifications & Instruction Leakage (`Kraken.RISCV.CTCore`)

Core timing-capability lattice (`CtProfile`), exhaustive instruction timing classification
(`CtOpClass`, `Operation.isSingleCycleBitmanip`, `Operation.ctClass`, `Operation.isSilent`,
`Operation.isZktDataIndep`, `Operation.isEnabled`, `Operation.isTaken`), leakage events and
projection (`LeakEvent`, `LeakTrace`, `Operation.leakEvents`), single-pass fallthrough eliminator
(`Operation.isFallthroughAluOrSys`, `Operation.interp_of_fallthrough`), and semantic adequacy
theorems against `Operation.interp` (`zkt_op_leak_spec`, branch/load/store/jalr adequacy).
-/

set_option autoImplicit false

public section

namespace Kraken.RISCV.CT

open Kraken (Labels)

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
  | .div => false  | .divu => false  | .rem => false   | .remu => false
  | .divw => false | .divuw => false | .remw => false  | .remuw => false
  | .mul => true   | .mulh => true   | .mulhsu => true | .mulhu => true | .mulw => true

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

/-- Exhaustive 18-way timing-channel classification carrying each operation's exact leakage-relevant
syntactic operands (`isSilent`, `leakReads`, `leakEvents`, `zkt_op_leak_spec`). -/
inductive CtOpClass where
  | baseAlu
  | varShift (k : ShiftOpKind) (rs2 : Reg)
  | mul (k : VarOpKind) (rs1 rs2 : Reg)
  | div (k : VarOpKind) (rs1 rs2 : Reg)
  | memLoad (src : MemExpr) (mw : MemWidth)
  | memStore (dst : MemExpr) (mw : MemWidth)
  | condBranch (rs1 rs2 : Reg) (target : ConstExpr)
  | uncondJump
  | indirectJump (rs1 : Reg) (offset : ConstExpr)
  | fence | fenceI | trap
  | atomic (rs1 : Reg)
  | sc (rs1 : Reg)
  | csr (addr : BitVec 12)
  | mret | wfi | cflush

/-- `true` iff `op` is one of the 38 ratified `Zba`/`Zbb`/`Zbs`/`Zbkb`/`Zbkc`/`Zicond`
single-cycle bit-manipulation or conditional-zero operations. -/
def _root_.Kraken.RISCV.Operation.isSingleCycleBitmanip (op : Operation) : Bool :=
  match op with
  | .LUI _ _ => false   | .AUIPC _ _ => false | .JAL _ _ => false   | .JALR _ _ _ => false
  | .BEQ _ _ _ => false | .BNE _ _ _ => false | .BLT _ _ _ => false | .BGE _ _ _ => false
  | .BLTU _ _ _ => false | .BGEU _ _ _ => false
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
  | .DIV _ _ _ => false  | .DIVU _ _ _ => false | .REM _ _ _ => false    | .REMU _ _ _ => false
  | .MULW _ _ _ => false | .DIVW _ _ _ => false | .DIVUW _ _ _ => false  | .REMW _ _ _ => false
  | .REMUW _ _ _ => false
  | .FENCE _ _ => false  | .FENCE_I => false    | .ECALL => false        | .EBREAK => false
  | .LR_W _ _ => false   | .SC_W _ _ _ => false | .AMO_W _ _ _ _ => false
  | .CSRRW _ _ _ => false  | .CSRRS _ _ _ => false  | .CSRRC _ _ _ => false
  | .CSRRWI _ _ _ => false | .CSRRSI _ _ _ => false | .CSRRCI _ _ _ => false
  | .MRET => false | .WFI => false | .CFLUSH_D_L1 => false
  | .ANDN _ _ _ => true  | .ORN _ _ _ => true   | .XNOR _ _ _ => true
  | .CLZ _ _ => true     | .CTZ _ _ => true     | .CPOP _ _ => true
  | .MAX _ _ _ => true   | .MAXU _ _ _ => true  | .MIN _ _ _ => true   | .MINU _ _ _ => true
  | .SEXT_B _ _ => true  | .SEXT_H _ _ => true  | .ZEXT_H _ _ => true
  | .ROL _ _ _ => true   | .ROR _ _ _ => true   | .RORI _ _ _ => true  | .ORC_B _ _ => true
  | .REV8 _ _ => true
  | .SH1ADD _ _ _ => true | .SH2ADD _ _ _ => true | .SH3ADD _ _ _ => true
  | .BCLR _ _ _ => true  | .BEXT _ _ _ => true  | .BINV _ _ _ => true  | .BSET _ _ _ => true
  | .BCLRI _ _ _ => true | .BEXTI _ _ _ => true | .BINVI _ _ _ => true | .BSETI _ _ _ => true
  | .BREV8 _ _ => true   | .ZIP _ _ => true     | .UNZIP _ _ => true
  | .PACK _ _ _ => true  | .PACKH _ _ _ => true
  | .CLMUL _ _ _ => true | .CLMULH _ _ _ => true
  | .CZERO_EQZ _ _ _ => true | .CZERO_NEZ _ _ _ => true

/-- Exact timing-channel classification for every `Operation` constructor (shares `match_1` with
`isSingleCycleBitmanip`, `isEnabled`, and `isTaken`). -/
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
  | .ANDN _ _ _ => .baseAlu  | .ORN _ _ _ => .baseAlu   | .XNOR _ _ _ => .baseAlu
  | .CLZ _ _ => .baseAlu     | .CTZ _ _ => .baseAlu     | .CPOP _ _ => .baseAlu
  | .MAX _ _ _ => .baseAlu   | .MAXU _ _ _ => .baseAlu  | .MIN _ _ _ => .baseAlu
  | .MINU _ _ _ => .baseAlu  | .SEXT_B _ _ => .baseAlu  | .SEXT_H _ _ => .baseAlu
  | .ZEXT_H _ _ => .baseAlu  | .ROL _ _ _ => .baseAlu   | .ROR _ _ _ => .baseAlu
  | .RORI _ _ _ => .baseAlu  | .ORC_B _ _ => .baseAlu   | .REV8 _ _ => .baseAlu
  | .SH1ADD _ _ _ => .baseAlu | .SH2ADD _ _ _ => .baseAlu | .SH3ADD _ _ _ => .baseAlu
  | .BCLR _ _ _ => .baseAlu  | .BEXT _ _ _ => .baseAlu  | .BINV _ _ _ => .baseAlu
  | .BSET _ _ _ => .baseAlu  | .BCLRI _ _ _ => .baseAlu | .BEXTI _ _ _ => .baseAlu
  | .BINVI _ _ _ => .baseAlu | .BSETI _ _ _ => .baseAlu | .BREV8 _ _ => .baseAlu
  | .ZIP _ _ => .baseAlu     | .UNZIP _ _ => .baseAlu   | .PACK _ _ _ => .baseAlu
  | .PACKH _ _ _ => .baseAlu | .CLMUL _ _ _ => .baseAlu | .CLMULH _ _ _ => .baseAlu
  | .CZERO_EQZ _ _ _ => .baseAlu | .CZERO_NEZ _ _ _ => .baseAlu

theorem _root_.Kraken.RISCV.Operation.ctClass_of_isSingleCycleBitmanip {op : Operation}
    (h : op.isSingleCycleBitmanip = true) : op.ctClass = .baseAlu := by
  cases op <;> first | rfl | cases h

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
  | .mret => false              | .wfi => false           | .cflush => false

/-- `true` iff `op` belongs to the ratified RISC-V `Zkt` data-independent execution latency class
(all integer computational, shift, single-cycle bitmanip, and M-extension multiply instructions). -/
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
  | .ANDN _ _ _ => cfg.hasZbb  | .ORN _ _ _ => cfg.hasZbb   | .XNOR _ _ _ => cfg.hasZbb
  | .CLZ _ _ => cfg.hasZbb     | .CTZ _ _ => cfg.hasZbb     | .CPOP _ _ => cfg.hasZbb
  | .MAX _ _ _ => cfg.hasZbb   | .MAXU _ _ _ => cfg.hasZbb  | .MIN _ _ _ => cfg.hasZbb
  | .MINU _ _ _ => cfg.hasZbb  | .SEXT_B _ _ => cfg.hasZbb  | .SEXT_H _ _ => cfg.hasZbb
  | .ZEXT_H _ _ => cfg.hasZbb || cfg.hasZbkb
  | .ROL _ _ _ => cfg.hasZbb   | .ROR _ _ _ => cfg.hasZbb
  | .RORI _ _ sh => cfg.hasZbb && decide (sh < cfg.bits)
  | .ORC_B _ _ => cfg.hasZbb   | .REV8 _ _ => cfg.hasZbb
  | .SH1ADD _ _ _ => cfg.hasZba | .SH2ADD _ _ _ => cfg.hasZba | .SH3ADD _ _ _ => cfg.hasZba
  | .BCLR _ _ _ => cfg.hasZbs  | .BEXT _ _ _ => cfg.hasZbs
  | .BINV _ _ _ => cfg.hasZbs  | .BSET _ _ _ => cfg.hasZbs
  | .BCLRI _ _ sh => cfg.hasZbs && decide (sh < cfg.bits)
  | .BEXTI _ _ sh => cfg.hasZbs && decide (sh < cfg.bits)
  | .BINVI _ _ sh => cfg.hasZbs && decide (sh < cfg.bits)
  | .BSETI _ _ sh => cfg.hasZbs && decide (sh < cfg.bits)
  | .BREV8 _ _ => cfg.hasZbkb
  | .ZIP _ _ => cfg.hasZbkb && (cfg.xlen == .RV32)
  | .UNZIP _ _ => cfg.hasZbkb && (cfg.xlen == .RV32)
  | .PACK _ _ _ => cfg.hasZbkb | .PACKH _ _ _ => cfg.hasZbkb
  | .CLMUL _ _ _ => cfg.hasZbkc | .CLMULH _ _ _ => cfg.hasZbkc
  | .CZERO_EQZ _ _ _ => cfg.hasZicond | .CZERO_NEZ _ _ _ => cfg.hasZicond

/-- Exact Boolean control-flow predicate matching `Operation.interp`: `true` iff `op` transfers
control through the `jmp` continuation (`JAL`, `JALR`, `MRET`, or taken conditional branch). -/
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
  | .DIV _ _ _ => false  | .DIVU _ _ _ => false | .REM _ _ _ => false    | .REMU _ _ _ => false
  | .MULW _ _ _ => false | .DIVW _ _ _ => false | .DIVUW _ _ _ => false  | .REMW _ _ _ => false
  | .REMUW _ _ _ => false
  | .FENCE _ _ => false  | .FENCE_I => false    | .ECALL => false        | .EBREAK => false
  | .LR_W _ _ => false   | .SC_W _ _ _ => false | .AMO_W _ _ _ _ => false
  | .CSRRW _ _ _ => false  | .CSRRS _ _ _ => false  | .CSRRC _ _ _ => false
  | .CSRRWI _ _ _ => false | .CSRRSI _ _ _ => false | .CSRRCI _ _ _ => false
  | .MRET => true | .WFI => false | .CFLUSH_D_L1 => false
  | .ANDN _ _ _ => false | .ORN _ _ _ => false  | .XNOR _ _ _ => false
  | .CLZ _ _ => false    | .CTZ _ _ => false    | .CPOP _ _ => false
  | .MAX _ _ _ => false  | .MAXU _ _ _ => false | .MIN _ _ _ => false  | .MINU _ _ _ => false
  | .SEXT_B _ _ => false | .SEXT_H _ _ => false | .ZEXT_H _ _ => false
  | .ROL _ _ _ => false  | .ROR _ _ _ => false  | .RORI _ _ _ => false | .ORC_B _ _ => false
  | .REV8 _ _ => false
  | .SH1ADD _ _ _ => false | .SH2ADD _ _ _ => false | .SH3ADD _ _ _ => false
  | .BCLR _ _ _ => false  | .BEXT _ _ _ => false  | .BINV _ _ _ => false  | .BSET _ _ _ => false
  | .BCLRI _ _ _ => false | .BEXTI _ _ _ => false | .BINVI _ _ _ => false | .BSETI _ _ _ => false
  | .BREV8 _ _ => false   | .ZIP _ _ => false     | .UNZIP _ _ => false
  | .PACK _ _ _ => false  | .PACKH _ _ _ => false
  | .CLMUL _ _ _ => false | .CLMULH _ _ _ => false
  | .CZERO_EQZ _ _ _ => false | .CZERO_NEZ _ _ _ => false

/-- Branch target expression of a conditional branch instruction (`none` for non-branches). -/
@[expose] def _root_.Kraken.RISCV.Operation.branchTarget? (op : Operation) : Option ConstExpr :=
  match op.ctClass with
  | .baseAlu => none          | .varShift _ _ => none    | .mul _ _ _ => none
  | .div _ _ _ => none        | .memLoad _ _ => none     | .memStore _ _ => none
  | .condBranch _ _ t => some t | .uncondJump => none    | .indirectJump _ _ => none
  | .fence => none            | .fenceI => none          | .trap => none
  | .atomic _ => none         | .sc _ => none            | .csr _ => none
  | .mret => none             | .wfi => none             | .cflush => none

/-- Upper bound on registers whose values can affect `Operation.leakEvents` under profile `prof`. -/
@[expose] def _root_.Kraken.RISCV.Operation.leakReads (prof : CtProfile)
    (op : Operation) : List Reg :=
  match op.ctClass with
  | .baseAlu => []
  | .varShift _ rs2 => if prof.varShiftDiel then [] else [rs2]
  | .mul _ rs1 rs2 => if prof.mulDiel then [] else [rs1, rs2]
  | .div _ rs1 rs2 => if prof.divDiel then [] else [rs1, rs2]
  | .memLoad src _ => [src.base]    | .memStore dst _ => [dst.base]
  | .condBranch rs1 rs2 _ => [rs1, rs2]
  | .uncondJump => []               | .indirectJump rs1 _ => [rs1]
  | .fence => []                    | .fenceI => []          | .trap => []
  | .atomic rs1 => [rs1]            | .sc rs1 => [rs1]       | .csr _ => []
  | .mret => []                     | .wfi => []             | .cflush => []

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
  | .execPc _ => false   | .fetch _ _ => true  | .load _ _ => false | .store _ _ => false
  | .branch _ => false   | .jump => false      | .jalr _ => false   | .varOp _ _ _ => false
  | .varShift _ _ => false | .fence => false   | .fenceI => false
  | .atomic _ => false   | .sc _ _ => false    | .csr _ => false    | .mret _ => false
  | .wfi => false        | .cflush => false

/-- `true` iff event `e` can be emitted under timing profile `prof`. -/
@[expose] def LeakEvent.emittedUnder {w : Nat} (prof : CtProfile) (e : LeakEvent w) : Bool :=
  match e with
  | .execPc _ => true  | .fetch _ _ => true | .load _ _ => true  | .store _ _ => true
  | .branch _ => true  | .jump => true      | .jalr _ => true
  | .varOp k _ _ => if k.isMul then !prof.mulDiel else !prof.divDiel
  | .varShift _ _ => !prof.varShiftDiel
  | .fence => true     | .fenceI => true    | .atomic _ => true  | .sc _ _ => true
  | .csr _ => true     | .mret _ => true    | .wfi => true       | .cflush => true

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
  | .mret => [.mret (s.csrs.mepc &&& cfg.mepcMask)]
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
  | .label _ | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => []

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
  | atomic rs1 | indirectJump rs1 _ =>
    rw [hcls] at h
    have hr := h rs1 List.mem_cons_self
    dsimp only; rw [hr]
  | sc rs1 =>
    rw [hcls] at h
    have hr := h rs1 List.mem_cons_self
    dsimp only; rw [hr, hCsr]
  | varShift k rs2 =>
    rw [hcls] at h
    cases hsh : prof.varShiftDiel with
    | true => rfl
    | false =>
      rw [hsh] at h
      have hr := h rs2 List.mem_cons_self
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
  | memLoad src _ | memStore src _ =>
    rw [hcls] at h
    have hb := h src.base List.mem_cons_self
    dsimp only [MemExpr.eval]; rw [hb]
  | condBranch rs1 rs2 _ =>
    rw [hcls] at h
    have h1 := h rs1 List.mem_cons_self
    have h2 := h rs2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have ht : op.isTaken s₁.regs = op.isTaken s₂.regs := by
      cases op with
      | BEQ | BNE | BLT | BGE | BLTU | BGEU =>
        injection hcls with hr1 hr2 _; subst hr1 hr2
        dsimp only [Operation.isTaken]; rw [h1, h2]
      | _ => cases hcls
    dsimp only; rw [ht]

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
    cases hsh : prof.varShiftDiel <;> rw [hsh] at he
    · rcases List.mem_singleton.mp he with rfl; rfl
    · cases he
  | mul _ _ _ =>
    rw [hcls] at he
    cases hm : prof.mulDiel <;> rw [hm] at he
    · rcases List.mem_singleton.mp he with rfl; rfl
    · cases he
  | div _ _ _ =>
    rw [hcls] at he
    cases hd : prof.divDiel <;> rw [hd] at he
    · rcases List.mem_singleton.mp he with rfl; rfl
    · cases he
  | memLoad _ _ | memStore _ _ | condBranch _ _ _ | uncondJump | indirectJump _ _
  | fence | fenceI | atomic _ | sc _ | csr _ | mret | wfi | cflush =>
    rw [hcls] at he; rcases List.mem_singleton.mp he with rfl; rfl

private theorem ctClass_mul_isMul {op : Operation} {k : VarOpKind} {rs1 rs2 : Reg}
    (h : op.ctClass = .mul k rs1 rs2) : k.isMul = true := by
  cases op with
  | MUL | MULH | MULHSU | MULHU | MULW => injection h with hk; subst hk; rfl
  | _ => cases h

private theorem ctClass_div_isMul {op : Operation} {k : VarOpKind} {rs1 rs2 : Reg}
    (h : op.ctClass = .div k rs1 rs2) : k.isMul = false := by
  cases op with
  | DIV | DIVU | REM | REMU | DIVW | DIVUW | REMW | REMUW =>
    injection h with hk; subst hk; rfl
  | _ => cases h

/-- **General Profile Projection (`Operation.leakEvents_project`, `<= std3`):**
whenever `p₁.Refines p₂`, projecting `p₁`'s leakage events through `LeakTrace.project p₂`
recovers the exact `p₂` leakage events. -/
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
      cases hs₂ : p₂.varShiftDiel <;>
        (have he : (LeakEvent.varShift k ((s.regs.get rs2).toNat %
            if k.isWord = true then 32 else cfg.bits) : LeakEvent cfg.bits).emittedUnder p₂ =
            !p₂.varShiftDiel := rfl
         simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, he, hs₂,
           Bool.not_true, Bool.not_false])
  | mul k rs1 rs2 =>
    have hmul := ctClass_mul_isMul hcls
    cases hm₁ : p₁.mulDiel with
    | true => rw [hm hm₁]; rfl
    | false =>
      cases hm₂ : p₂.mulDiel <;>
        (have he : (LeakEvent.varOp k (s.regs.get rs1) (s.regs.get rs2)).emittedUnder p₂ =
            !p₂.mulDiel := by dsimp only [LeakEvent.emittedUnder]; rw [hmul]; rfl
         simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, he, hm₂,
           Bool.not_true, Bool.not_false])
  | div k rs1 rs2 =>
    have hdiv := ctClass_div_isMul hcls
    cases hd₁ : p₁.divDiel with
    | true => rw [hd hd₁]; rfl
    | false =>
      cases hd₂ : p₂.divDiel <;>
        (have he : (LeakEvent.varOp k (s.regs.get rs1) (s.regs.get rs2)).emittedUnder p₂ =
            !p₂.divDiel := by dsimp only [LeakEvent.emittedUnder]; rw [hdiv]; rfl
         simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, he, hd₂,
           Bool.not_true, Bool.not_false])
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

/-- `Operation.leakEvents` depends only on `cfg.xlen` (and `cfg.hasC` for `.MRET`, which is fixed
once `cfg₁.priv = .M`), so `Config.SubConfig` preserves it on every enabled instruction. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_mono_config [Labels] {cfg₁ cfg₂ : Config}
    (hcfg : cfg₁.SubConfig cfg₂) (prof : CtProfile) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg₁.bits)
    (hmret : op = .MRET → cfg₁.priv = .M) :
    hcfg.bits_eq ▸ op.leakEvents cfg₁ prof p s =
      op.leakEvents cfg₂ prof p (hcfg.bits_eq ▸ s) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, _, _, _, _, hp, _, _, _, _, _, _, _⟩ := hcfg
  dsimp only at hx hp hmret; subst hx
  dsimp only [Config.SubConfig.bits_eq]
  cases op with
  | MRET =>
    have hc : c₁ = c₂ := (hp (hmret rfl)).2
    subst hc; rfl
  | _ => rfl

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
  unfold Operation.isSilent
  cases hcls : op.ctClass with
  | baseAlu =>
    exact ⟨fun _ => ⟨CtOpClass.noConfusion, fun s => by unfold Operation.leakEvents; rw [hcls]⟩,
      fun _ => rfl⟩
  | varShift _ _ =>
    cases hsh : prof.varShiftDiel with
    | true =>
      refine ⟨fun _ => ⟨CtOpClass.noConfusion, fun s => ?_⟩, fun _ => rfl⟩
      unfold Operation.leakEvents; rw [hcls, hsh]; rfl
    | false =>
      refine ⟨Bool.noConfusion, fun ⟨_, hall⟩ => ?_⟩
      have h0 := hall {}; unfold Operation.leakEvents at h0; rw [hcls, hsh] at h0; cases h0
  | mul _ _ _ =>
    cases hm : prof.mulDiel with
    | true =>
      refine ⟨fun _ => ⟨CtOpClass.noConfusion, fun s => ?_⟩, fun _ => rfl⟩
      unfold Operation.leakEvents; rw [hcls, hm]; rfl
    | false =>
      refine ⟨Bool.noConfusion, fun ⟨_, hall⟩ => ?_⟩
      have h0 := hall {}; unfold Operation.leakEvents at h0; rw [hcls, hm] at h0; cases h0
  | div _ _ _ =>
    cases hd : prof.divDiel with
    | true =>
      refine ⟨fun _ => ⟨CtOpClass.noConfusion, fun s => ?_⟩, fun _ => rfl⟩
      unfold Operation.leakEvents; rw [hcls, hd]; rfl
    | false =>
      refine ⟨Bool.noConfusion, fun ⟨_, hall⟩ => ?_⟩
      have h0 := hall {}; unfold Operation.leakEvents at h0; rw [hcls, hd] at h0; cases h0
  | trap =>
    exact ⟨Bool.noConfusion, fun ⟨hnt, _⟩ => absurd rfl hnt⟩
  | memLoad _ _ | memStore _ _ | condBranch _ _ _ | uncondJump | indirectJump _ _
  | fence | fenceI | atomic _ | sc _ | csr _ | mret | wfi | cflush =>
    refine ⟨Bool.noConfusion, fun ⟨_, hall⟩ => ?_⟩
    have h0 := hall {}; unfold Operation.leakEvents at h0; rw [hcls] at h0; cases h0

/-- Exact characterization of the official ratified `Zkt` data-independent instructions. -/
theorem _root_.Kraken.RISCV.Operation.isZktDataIndep_iff [Labels] (cfg : Config)
    (op : Operation) (p : Std.Rco Int64) :
    op.isZktDataIndep = true ↔
      op.ctClass ≠ .trap ∧ ∀ s : MachineData cfg.bits, op.leakEvents cfg .zkt p s = [] :=
  Operation.isSilent_iff cfg .zkt op p

/-! ### 2.0 Single-Pass Fallthrough / Z-Extension Eliminator (`interp_of_fallthrough`) -/

/-- `true` iff `op` is a pure single-step fallthrough or trap instruction (all 38 `Zba`/`Zbb`/`Zbs`/
`Zbkb`/`Zbkc`/`Zicond` bitmanip ops, all 24 base ALU & immediate-shift ops, all 13 M-extension ops,
`FENCE`/`FENCE_I`, `Zicsr`, `WFI`, `CFLUSH_D_L1`, and `ECALL`/`EBREAK`). -/
@[expose] def _root_.Kraken.RISCV.Operation.isFallthroughAluOrSys (op : Operation) : Bool :=
  match op.ctClass with
  | .baseAlu => true        | .varShift _ _ => true     | .mul _ _ _ => true
  | .div _ _ _ => true      | .memLoad _ _ => false     | .memStore _ _ => false
  | .condBranch _ _ _ => false | .uncondJump => false   | .indirectJump _ _ => false
  | .fence => true          | .fenceI => true           | .trap => true
  | .atomic _ => false      | .sc _ => false            | .csr _ => true
  | .mret => false          | .wfi => true              | .cflush => true

private theorem evalWordOp_fallthrough (cfg : Config) (f : BitVec 32 → BitVec 32 → BitVec 32)
    (rd rs1 rs2 : Reg) (s : MachineData cfg.bits) :
    ((cfg.xlen == .RV64) = false ∧
      ∃ msg, ∀ (next : MachineData cfg.bits → Effects cfg.bits),
        evalWordOp cfg f rd rs1 rs2 s next = .unimplemented msg) ∨
    ((cfg.xlen == .RV64) = true ∧
      ∃ s' : MachineData cfg.bits, ∀ (next : MachineData cfg.bits → Effects cfg.bits),
        evalWordOp cfg f rd rs1 rs2 s next = next s') := by
  unfold evalWordOp
  cases hx : cfg.xlen with
  | RV32 => exact .inl ⟨rfl, _, fun _ => rfl⟩
  | RV64 => exact .inr ⟨rfl, _, fun _ => rfl⟩

private theorem ft_gate1_lem {w : Nat} (c : Bool) (msg : String) (s' : MachineData w) :
    (c = false ∧ ∃ m, ∀ (next : MachineData w → Effects w)
      (_ : Int64 → MachineData w → Effects w),
      (match c with | false => unimplemented msg | true => next s') = unimplemented m) ∨
    (c = true ∧ false = false ∧ ∃ d, ∀ (next : MachineData w → Effects w)
      (_ : Int64 → MachineData w → Effects w),
      (match c with | false => unimplemented msg | true => next s') = next d) := by
  cases c with
  | false => exact .inl ⟨rfl, msg, fun _ _ => rfl⟩
  | true => exact .inr ⟨rfl, rfl, s', fun _ _ => rfl⟩

private theorem ft_gate2_lem {w : Nat} (c1 c2 : Bool) (m1 m2 : String) (s' : MachineData w) :
    ((c1 && c2) = false ∧ ∃ m, ∀ (next : MachineData w → Effects w)
      (_ : Int64 → MachineData w → Effects w),
      (match c1 with
       | false => unimplemented m1
       | true => match c2 with | false => unimplemented m2 | true => next s') =
        unimplemented m) ∨
    ((c1 && c2) = true ∧ false = false ∧ ∃ d, ∀ (next : MachineData w → Effects w)
      (_ : Int64 → MachineData w → Effects w),
      (match c1 with
       | false => unimplemented m1
       | true => match c2 with | false => unimplemented m2 | true => next s') = next d) := by
  cases c1 with
  | false => exact .inl ⟨rfl, m1, fun _ _ => rfl⟩
  | true => exact ft_gate1_lem c2 m2 s'

private theorem interp_of_singleCycleBitmanip [Labels] (cfg : Config)
    (op : Operation) (hbm : op.isSingleCycleBitmanip = true)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    (op.isEnabled cfg = false ∧
      ∃ msg, ∀ (next : MachineData cfg.bits → Effects cfg.bits)
        (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits),
        op.interp cfg p s next jmp = .unimplemented msg) ∨
    (op.isEnabled cfg = true ∧ op.isTaken s.regs = false ∧
      ∃ s' : MachineData cfg.bits, ∀ (next : MachineData cfg.bits → Effects cfg.bits)
        (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits),
        op.interp cfg p s next jmp = next s') := by
  cases op with
  | ANDN | ORN | XNOR | CLZ | CTZ | CPOP | MAX | MAXU | MIN | MINU | SEXT_B | SEXT_H
  | ROL | ROR | ORC_B | REV8 => exact ft_gate1_lem cfg.hasZbb _ _
  | ZEXT_H => exact ft_gate1_lem (cfg.hasZbb || cfg.hasZbkb) _ _
  | RORI _ _ sh => exact ft_gate2_lem cfg.hasZbb (decide (sh < cfg.bits)) _ _ _
  | SH1ADD | SH2ADD | SH3ADD => exact ft_gate1_lem cfg.hasZba _ _
  | BCLR | BEXT | BINV | BSET => exact ft_gate1_lem cfg.hasZbs _ _
  | BCLRI _ _ sh | BEXTI _ _ sh | BINVI _ _ sh | BSETI _ _ sh =>
    exact ft_gate2_lem cfg.hasZbs (decide (sh < cfg.bits)) _ _ _
  | BREV8 | PACK | PACKH => exact ft_gate1_lem cfg.hasZbkb _ _
  | ZIP | UNZIP =>
    dsimp only [Operation.isEnabled, Operation.isTaken, Operation.interp, MachineData.setReg]
    cases cfg.hasZbkb with
    | false => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
    | true =>
      cases cfg.xlen with
      | RV32 => exact .inr ⟨rfl, rfl, _, fun _ _ => rfl⟩
      | RV64 => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
  | CLMUL | CLMULH => exact ft_gate1_lem cfg.hasZbkc _ _
  | CZERO_EQZ | CZERO_NEZ => exact ft_gate1_lem cfg.hasZicond _ _
  | _ => cases hbm

/-- Unified single-pass operational eliminator covering all 92 non-jump, non-branch, non-memory/
atomic instructions (shared across `interp_all_implies_isEnabled`, `interp_deterministic`,
`leakEvents_determines_nextPc`, and `operation_interp_not_taken_ok`). -/
theorem _root_.Kraken.RISCV.Operation.interp_of_fallthrough [Labels] (cfg : Config)
    (op : Operation) (hft : op.isFallthroughAluOrSys = true)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) :
    (op.isEnabled cfg = false ∧
      ∃ msg, ∀ (next : MachineData cfg.bits → Effects cfg.bits)
        (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits),
        op.interp cfg p s next jmp = .unimplemented msg) ∨
    (op.isEnabled cfg = true ∧ op.isTaken s.regs = false ∧
      ∃ s' : MachineData cfg.bits, ∀ (next : MachineData cfg.bits → Effects cfg.bits)
        (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits),
        op.interp cfg p s next jmp = next s') := by
  by_cases hbm : op.isSingleCycleBitmanip = true
  · exact interp_of_singleCycleBitmanip cfg op hbm p s
  · cases op with
    | LUI | AUIPC | ADDI | SLTI | SLTIU | XORI | ORI | ANDI
    | ADD | SUB | SLL | SLT | SLTU | XOR | SRL | SRA | OR | AND
    | FENCE | FENCE_I => exact .inr ⟨rfl, rfl, _, fun _ _ => rfl⟩
    | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh => exact ft_gate1_lem (decide (sh < cfg.bits)) _ _
    | ADDIW =>
      dsimp only [Operation.isEnabled, Operation.isTaken, Operation.interp, MachineData.setReg]
      cases cfg.xlen with
      | RV32 => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
      | RV64 => exact .inr ⟨rfl, rfl, _, fun _ _ => rfl⟩
    | SLLIW _ _ sh | SRLIW _ _ sh | SRAIW _ _ sh =>
      dsimp only [Operation.isEnabled, Operation.isTaken, Operation.interp, MachineData.setReg]
      cases cfg.xlen with
      | RV32 => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
      | RV64 =>
        cases decide (sh < 32) with
        | false => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
        | true => exact .inr ⟨rfl, rfl, _, fun _ _ => rfl⟩
    | ADDW | SUBW | SLLW | SRLW | SRAW =>
      dsimp only [Operation.isEnabled, Operation.isTaken, Operation.interp]
      rcases evalWordOp_fallthrough cfg _ _ _ _ s with ⟨hx, msg, he⟩ | ⟨hx, s', he⟩
      · exact .inl ⟨hx, msg, fun next _ => he next⟩
      · exact .inr ⟨hx, rfl, s', fun next _ => he next⟩
    | MUL | MULH | MULHSU | MULHU | DIV | DIVU | REM | REMU => exact ft_gate1_lem cfg.hasM _ _
    | MULW | DIVW | DIVUW | REMW | REMUW =>
      dsimp only [Operation.isEnabled, Operation.isTaken, Operation.interp]
      cases cfg.hasM with
      | false => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
      | true =>
        dsimp only [Bool.true_and]
        rcases evalWordOp_fallthrough cfg _ _ _ _ s with ⟨hx, msg, he⟩ | ⟨hx, s', he⟩
        · exact .inl ⟨hx, msg, fun next _ => he next⟩
        · exact .inr ⟨hx, rfl, s', fun next _ => he next⟩
    | ECALL | EBREAK => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
    | CSRRW _ _ csr | CSRRWI _ _ csr =>
      exact ft_gate2_lem cfg.hasZicsr (csrAccessible cfg.priv csr true) _ _ _
    | CSRRS _ rs1 csr | CSRRC _ rs1 csr =>
      exact ft_gate2_lem cfg.hasZicsr (csrAccessible cfg.priv csr (rs1 != .x0)) _ _ _
    | CSRRSI _ uimm csr | CSRRCI _ uimm csr =>
      exact ft_gate2_lem cfg.hasZicsr (csrAccessible cfg.priv csr (uimm % 32 != 0)) _ _ _
    | WFI =>
      dsimp only [Operation.isEnabled, Operation.isTaken, Operation.interp]
      cases cfg.priv with
      | U => exact .inl ⟨rfl, _, fun _ _ => rfl⟩
      | M => exact .inr ⟨rfl, rfl, _, fun _ _ => rfl⟩
    | CFLUSH_D_L1 => exact ft_gate1_lem cfg.hasCflush _ _
    | JAL | JALR | BEQ | BNE | BLT | BGE | BLTU | BGEU
    | LB | LH | LW | LD | LBU | LHU | LWU
    | SB | SH | SW | SD | LR_W | SC_W | AMO_W | MRET => cases hft
    | _ => exact absurd rfl hbm

/-- Every non-trapping `Operation.interp` execution implies `op.isEnabled cfg = true`
(so disabled RV32I `MUL`/`DIV`/`LD`/etc., out-of-range shifts, and `ECALL`/`EBREAK` always trap). -/
theorem _root_.Kraken.RISCV.Operation.interp_all_implies_isEnabled [Labels] (cfg : Config)
    (op : Operation) (p : Std.Rco Int64) (s : MachineData cfg.bits)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    {post : MachineState cfg.bits → Prop}
    (h : (op.interp cfg p s next jmp).All post) :
    op.isEnabled cfg = true := by
  by_cases hft : op.isFallthroughAluOrSys = true
  · rcases Operation.interp_of_fallthrough cfg op hft p s with ⟨_, _, heq⟩ | ⟨hen, _⟩
    · rw [heq] at h; exact h.elim
    · exact hen
  · cases op with
    | JAL | JALR | BEQ | BNE | BLT | BGE | BLTU | BGEU
    | LB | LH | LW | LBU | LHU | SB | SH | SW => rfl
    | LD | LWU | SD =>
      dsimp only [Operation.interp, Operation.isEnabled] at h ⊢
      cases hx : cfg.xlen with | RV32 => rw [hx] at h; exact h.elim | RV64 => rfl
    | LR_W | SC_W | AMO_W =>
      dsimp only [Operation.interp, Operation.isEnabled] at h ⊢
      cases ha : cfg.hasA with | false => rw [ha] at h; exact h.elim | true => rfl
    | MRET =>
      dsimp only [Operation.interp, Operation.isEnabled] at h ⊢
      cases hp : cfg.priv with | U => rw [hp] at h; exact h.elim | M => rfl
    | _ => exact absurd rfl hft

/-- **Two-Sided Config-Gated Exact RISC-V `Zkt` Audit Theorem (`zkt_op_leak_spec`, `<= std3`):**
1. Any operation disabled under `cfg` provably traps in `Operation.interp`.
2. For every `Operation` constructor, specifies the **exact** payload of
   `Operation.leakEvents cfg .zkt p s` with ZERO unconstrained existentials. -/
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
    | .mret => op.leakEvents cfg .zkt p s = [.mret (s.csrs.mepc &&& cfg.mepcMask)]
    | .wfi => op.leakEvents cfg .zkt p s = [.wfi]
    | .cflush => op.leakEvents cfg .zkt p s = [.cflush] := by
  refine ⟨fun hdis _ _ _ hall => ?_, ?_⟩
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
      refine ⟨?_, by unfold Operation.leakEvents; rw [hcls]⟩
      have hgt : 0 < cfg.bits := by unfold Config.bits; cases cfg.xlen <;> decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hgt, decide_true, Bool.true_and,
        BitVec.getLsbD_one, Bool.not_true, Bool.and_false]
    | trap =>
      cases op with
      | ECALL | EBREAK => rfl
      | _ => cases hcls

/-! ### 2.1 Semantic Adequacy Against `Operation.interp` -/

/-- Branch-outcome determination: equal `Operation.leakEvents` implies identical `Operation.isTaken`
across ALL instructions and ALL profiles. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_determines_isTaken [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) (p : Std.Rco Int64) (s₁ s₂ : MachineData cfg.bits)
    (h : op.leakEvents cfg prof p s₁ = op.leakEvents cfg prof p s₂) :
    op.isTaken s₁.regs = op.isTaken s₂.regs := by
  cases op with
  | BEQ | BNE | BLT | BGE | BLTU | BGEU =>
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
  cases op with
  | BEQ | BNE | BLT | BGE | BLTU | BGEU => injection hbr with ht; subst ht; rfl
  | _ => cases hbr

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
  cases op with
  | BEQ | BNE | BLT | BGE | BLTU | BGEU => rfl
  | _ => cases hbr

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
  cases op with
  | LB rd _ | LH rd _ | LW rd _ =>
    cases hcls
    exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.signExtend cfg.bits) next, rfl, rfl⟩
  | LD rd _ =>
    cases hcls
    dsimp only [Operation.isEnabled] at hen
    dsimp only [Operation.leakEvents, Operation.ctClass, Operation.interp]
    cases hx : cfg.xlen with
    | RV32 => rw [hx] at hen; cases hen
    | RV64 => exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.setWidth _) next, rfl, rfl⟩
  | LBU rd _ | LHU rd _ =>
    cases hcls
    exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.zeroExtend cfg.bits) next, rfl, rfl⟩
  | LWU rd _ =>
    cases hcls
    dsimp only [Operation.isEnabled] at hen
    dsimp only [Operation.leakEvents, Operation.ctClass, Operation.interp]
    cases hx : cfg.xlen with
    | RV32 => rw [hx] at hen; cases hen
    | RV64 =>
      exact ⟨src.eval s.regs p, fun val s' => s'.setReg rd (val.zeroExtend _) next, rfl, rfl⟩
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
  cases op with
  | SB | SH | SW => cases hcls; exact ⟨_, _, rfl, rfl⟩
  | SD =>
    cases hcls
    dsimp only [Operation.isEnabled] at hen
    dsimp only [Operation.leakEvents, Operation.ctClass, Operation.interp]
    cases hx : cfg.xlen with
    | RV32 => rw [hx] at hen; cases hen
    | RV64 => exact ⟨_, _, rfl, rfl⟩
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
  dsimp only [Operation.interp]
  cases cfg.hasC with
  | true => rfl
  | false => dsimp only [Bool.not_false, Bool.true_and]; rfl

end Kraken.RISCV.CT
