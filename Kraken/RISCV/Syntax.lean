module

import Kraken.Attribute
public import Kraken.Layout
meta import Lean.Elab.Deriving.ToExpr

namespace Kraken.RISCV

@[expose] public section

/--
Base integer ISA width (`XLEN`).
- `RV32`: 32-bit registers and address arithmetic (`XLEN = 32`).
- `RV64`: 64-bit registers and address arithmetic (`XLEN = 64`).
-/
inductive Xlen | RV32 | RV64
  deriving Repr, BEq, DecidableEq, Hashable

instance : ToString Xlen where
  toString | .RV32 => "rv32" | .RV64 => "rv64"

namespace Xlen
@[kstep, simp, reducible] def bits : Xlen → Nat | .RV32 => 32 | .RV64 => 64
end Xlen

/--
Memory access width.
-/
inductive MemWidth | W8 | W16 | W32 | W64
  deriving Repr, BEq, DecidableEq, Hashable

instance : ToString MemWidth where
  toString | .W8 => "w8" | .W16 => "w16" | .W32 => "w32" | .W64 => "w64"

namespace MemWidth
@[kstep, simp, reducible] def bits : MemWidth → Nat | .W8 => 8 | .W16 => 16 | .W32 => 32 | .W64 => 64
@[kstep, simp, reducible] def bytes : MemWidth → Nat | .W8 => 1 | .W16 => 2 | .W32 => 4 | .W64 => 8
@[kstep] abbrev type (w : MemWidth) : Type := BitVec w.bits
end MemWidth

unif_hint (w : MemWidth) where
  w =?= MemWidth.W8 |- MemWidth.type w =?= BitVec 8

unif_hint (w : MemWidth) where
  w =?= MemWidth.W16 |- MemWidth.type w =?= BitVec 16

unif_hint (w : MemWidth) where
  w =?= MemWidth.W32 |- MemWidth.type w =?= BitVec 32

unif_hint (w : MemWidth) where
  w =?= MemWidth.W64 |- MemWidth.type w =?= BitVec 64

/-- Architectural privilege level (`U` user-mode or `M` machine-mode). -/
inductive PrivMode | U | M
  deriving Repr, BEq, DecidableEq, Hashable

instance : ToString PrivMode where
  toString | .U => "u" | .M => "m"

/--
Architectural configuration selecting base integer width, privilege mode, and enabled extensions.
Memory accesses always enforce natural alignment (strict alignment is sound on both
hardware that traps on misaligned accesses, such as Baochip-1x, and lenient EEIs such as QEMU).
-/
structure Config where
  xlen      : Xlen
  hasM      : Bool := true
  hasC      : Bool := false
  hasA      : Bool := false
  hasZicsr  : Bool := false
  priv      : PrivMode := .U
  hasCflush : Bool := false
  hasZbb    : Bool := false
  hasZba    : Bool := false
  hasZbs    : Bool := false
  hasZbkb   : Bool := false
  hasZbkc   : Bool := false
  hasZicond : Bool := false
  deriving Repr, BEq, DecidableEq, Hashable

namespace Config
@[kstep, simp, reducible] def bits (cfg : Config) : Nat := cfg.xlen.bits
@[kstep, simp, reducible] def ialign (cfg : Config) : Nat := if cfg.hasC then 2 else 4

/-- `IALIGN`-dependent WARL `mepc` return mask (RISC-V Privileged Spec §3.1.14):
clears bit `0` when `IALIGN = 16` (`hasC = true`), and bits `[1:0]` when `IALIGN = 32`
(`hasC = false`). -/
@[kstep, simp] abbrev mepcMask (cfg : Config) : BitVec cfg.bits :=
  match cfg.hasC with
  | true  => ~~~1#(cfg.bits)
  | false => ~~~3#(cfg.bits)
@[kstep, simp, reducible] def hasExt32 (cfg : Config) : Bool :=
  cfg.hasZbb || cfg.hasZba || cfg.hasZbs || cfg.hasZbkb || cfg.hasZbkc || cfg.hasZicond

@[kstep, simp] abbrev rv32i      : Config := { xlen := .RV32, hasM := false, hasC := false }
@[kstep, simp] abbrev rv32im     : Config := { xlen := .RV32, hasM := true,  hasC := false }
@[kstep, simp] abbrev rv32imc    : Config := { xlen := .RV32, hasM := true,  hasC := true  }
@[kstep, simp] abbrev rv32imacM  : Config :=
  { xlen := .RV32, hasM := true, hasC := true, hasA := true, hasZicsr := true,
    priv := .M, hasCflush := true }
@[kstep, simp] abbrev rv32imczbb : Config :=
  { xlen := .RV32, hasM := true,  hasC := true,  hasZbb := true }
@[kstep, simp] abbrev rv32imcbkc : Config :=
  { xlen := .RV32, hasM := true, hasC := true, hasZbb := true, hasZba := true,
    hasZbs := true, hasZbkb := true, hasZbkc := true, hasZicond := true }
@[kstep, simp] abbrev rv64im     : Config := { xlen := .RV64, hasM := true,  hasC := false }
@[kstep, simp] abbrev rv64imzbb  : Config :=
  { xlen := .RV64, hasM := true,  hasC := false, hasZbb := true }

/-- `cfg₁ ⊆ cfg₂`: same `xlen`, non-decreasing privilege (`U ≤ M`), and every extension enabled
in `cfg₁` is enabled in `cfg₂`. -/
def SubConfig (cfg₁ cfg₂ : Config) : Prop :=
  cfg₁.xlen = cfg₂.xlen ∧
  (cfg₁.hasM = true → cfg₂.hasM = true) ∧
  (cfg₁.hasC = true → cfg₂.hasC = true) ∧
  (cfg₁.hasA = true → cfg₂.hasA = true) ∧
  (cfg₁.hasZicsr = true → cfg₂.hasZicsr = true) ∧
  (cfg₁.priv = .M → cfg₂.priv = .M ∧ cfg₁.hasC = cfg₂.hasC) ∧
  (cfg₁.hasCflush = true → cfg₂.hasCflush = true) ∧
  (cfg₁.hasZbb = true → cfg₂.hasZbb = true) ∧
  (cfg₁.hasZba = true → cfg₂.hasZba = true) ∧
  (cfg₁.hasZbs = true → cfg₂.hasZbs = true) ∧
  (cfg₁.hasZbkb = true → cfg₂.hasZbkb = true) ∧
  (cfg₁.hasZbkc = true → cfg₂.hasZbkc = true) ∧
  (cfg₁.hasZicond = true → cfg₂.hasZicond = true)

theorem SubConfig.bits_eq {cfg₁ cfg₂ : Config} (h : cfg₁.SubConfig cfg₂) :
    cfg₁.bits = cfg₂.bits :=
  congrArg Xlen.bits h.1
end Config

/--
RISC-V general-purpose registers `x0` through `x31` (`x0` is hardwired to zero).
-/
inductive Reg
  | x0  | x1  | x2  | x3  | x4  | x5  | x6  | x7
  | x8  | x9  | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31
  deriving Repr, BEq, DecidableEq, Hashable

namespace Reg
@[match_pattern] abbrev zero := Reg.x0
@[match_pattern] abbrev ra   := Reg.x1
@[match_pattern] abbrev sp   := Reg.x2
@[match_pattern] abbrev gp   := Reg.x3
@[match_pattern] abbrev tp   := Reg.x4
@[match_pattern] abbrev t0   := Reg.x5
@[match_pattern] abbrev t1   := Reg.x6
@[match_pattern] abbrev t2   := Reg.x7
@[match_pattern] abbrev s0   := Reg.x8
@[match_pattern] abbrev fp   := Reg.x8
@[match_pattern] abbrev s1   := Reg.x9
@[match_pattern] abbrev a0   := Reg.x10
@[match_pattern] abbrev a1   := Reg.x11
@[match_pattern] abbrev a2   := Reg.x12
@[match_pattern] abbrev a3   := Reg.x13
@[match_pattern] abbrev a4   := Reg.x14
@[match_pattern] abbrev a5   := Reg.x15
@[match_pattern] abbrev a6   := Reg.x16
@[match_pattern] abbrev a7   := Reg.x17
@[match_pattern] abbrev s2   := Reg.x18
@[match_pattern] abbrev s3   := Reg.x19
@[match_pattern] abbrev s4   := Reg.x20
@[match_pattern] abbrev s5   := Reg.x21
@[match_pattern] abbrev s6   := Reg.x22
@[match_pattern] abbrev s7   := Reg.x23
@[match_pattern] abbrev s8   := Reg.x24
@[match_pattern] abbrev s9   := Reg.x25
@[match_pattern] abbrev s10  := Reg.x26
@[match_pattern] abbrev s11  := Reg.x27
@[match_pattern] abbrev t3   := Reg.x28
@[match_pattern] abbrev t4   := Reg.x29
@[match_pattern] abbrev t5   := Reg.x30
@[match_pattern] abbrev t6   := Reg.x31

def toNat : Reg → Nat
  | .x0  => 0  | .x1  => 1  | .x2  => 2  | .x3  => 3
  | .x4  => 4  | .x5  => 5  | .x6  => 6  | .x7  => 7
  | .x8  => 8  | .x9  => 9  | .x10 => 10 | .x11 => 11
  | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15
  | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19
  | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23
  | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27
  | .x28 => 28 | .x29 => 29 | .x30 => 30 | .x31 => 31

def toFin (r : Reg) : Fin 32 :=
  ⟨r.toNat, by cases r <;> decide⟩

def toBitVec5 (r : Reg) : BitVec 5 :=
  BitVec.ofNat 5 r.toNat

def ofFin (i : Fin 32) : Reg :=
  match i.val with
  | 0  => .x0  | 1  => .x1  | 2  => .x2  | 3  => .x3
  | 4  => .x4  | 5  => .x5  | 6  => .x6  | 7  => .x7
  | 8  => .x8  | 9  => .x9  | 10 => .x10 | 11 => .x11
  | 12 => .x12 | 13 => .x13 | 14 => .x14 | 15 => .x15
  | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19
  | 20 => .x20 | 21 => .x21 | 22 => .x22 | 23 => .x23
  | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27
  | 28 => .x28 | 29 => .x29 | 30 => .x30 | _  => .x31

def ofBitVec5 (b : BitVec 5) : Reg :=
  ofFin ⟨b.toNat, b.isLt⟩

theorem ofFin_toFin (r : Reg) : ofFin (toFin r) = r := by
  cases r <;> rfl

theorem toFin_ofFin (i : Fin 32) : toFin (ofFin i) = i := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _  | 6, _  | 7, _
  | 8, _  | 9, _  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | _ + 32, hn => omega

theorem ofBitVec5_toBitVec5 (r : Reg) : ofBitVec5 (toBitVec5 r) = r := by
  cases r <;> rfl

theorem toBitVec5_ofBitVec5 (b : BitVec 5) : toBitVec5 (ofBitVec5 b) = b := by
  apply BitVec.eq_of_toNat_eq
  have h : (ofBitVec5 b).toNat = b.toNat := congrArg Fin.val (toFin_ofFin ⟨b.toNat, b.isLt⟩)
  simp only [toBitVec5, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt b.isLt]
end Reg

abbrev Label := Kraken.Label

/--
Constant expressions for RISC-V immediates, branch/jump targets, and relocations.
`hi20` / `lo12` correspond to GNU/LLVM `%hi(e)` / `%lo(e)` so `LUI rd, %hi(e)` + `ADDI rd, rd, %lo(e)`
materializes `e` exactly on RV32 (modulo 2³²) and on RV64 for `e ∈ [-2^31, 2^31 - 2^11)`.
-/
inductive ConstExpr
  | label (_ : Label)
  | int64 (_ : Int64)
  | before_current_instruction
  | after_current_instruction
  | add (_ _ : ConstExpr)
  | sub (_ _ : ConstExpr)
  | hi20 (_ : ConstExpr)
  | lo12 (_ : ConstExpr)
  deriving Repr, BEq, DecidableEq, Hashable

instance : Coe Label ConstExpr where coe := .label
instance : Coe Int64 ConstExpr where coe := .int64
instance {n} [OfNat Int64 n] : OfNat ConstExpr n where ofNat := .int64 (OfNat.ofNat n)
attribute [coe] ConstExpr.label
attribute [coe] ConstExpr.int64

/-- Memory operand `offset(base)` for RISC-V loads and stores. -/
structure MemExpr where
  base : Reg
  offset : ConstExpr := .int64 0
  deriving Repr, BEq, DecidableEq, Hashable

/-- RISC-V A-extension atomic memory operation (32-bit `AMO*.W`). -/
inductive AmoOp
  | swap | add | xor | and | or | min | max | minu | maxu
  deriving Repr, BEq, DecidableEq, Hashable

/--
RISC-V RV32IMAC / RV64IMAC (+ Zicsr, Zifencei, M-mode, Bao1x `cflush.d.l1`) instructions
in a single uniform AST.
Assembly encoding bounds (e.g. 12-bit signed immediate limits) are checked during parsing/encoding,
not in the AST, following Kraken's semantics guidelines.
-/
inductive Operation
  -- Upper immediates
  | LUI   (rd : Reg) (imm : ConstExpr)
  | AUIPC (rd : Reg) (imm : ConstExpr)
  -- Unconditional jumps
  | JAL   (rd : Reg) (target : ConstExpr)
  | JALR  (rd : Reg) (rs1 : Reg) (offset : ConstExpr)
  -- Conditional branches
  | BEQ   (rs1 rs2 : Reg) (target : ConstExpr)
  | BNE   (rs1 rs2 : Reg) (target : ConstExpr)
  | BLT   (rs1 rs2 : Reg) (target : ConstExpr)
  | BGE   (rs1 rs2 : Reg) (target : ConstExpr)
  | BLTU  (rs1 rs2 : Reg) (target : ConstExpr)
  | BGEU  (rs1 rs2 : Reg) (target : ConstExpr)
  -- Loads
  | LB    (rd : Reg) (src : MemExpr)
  | LH    (rd : Reg) (src : MemExpr)
  | LW    (rd : Reg) (src : MemExpr)
  | LD    (rd : Reg) (src : MemExpr)   -- RV64I only
  | LBU   (rd : Reg) (src : MemExpr)
  | LHU   (rd : Reg) (src : MemExpr)
  | LWU   (rd : Reg) (src : MemExpr)   -- RV64I only
  -- Stores
  | SB    (rs2 : Reg) (dst : MemExpr)
  | SH    (rs2 : Reg) (dst : MemExpr)
  | SW    (rs2 : Reg) (dst : MemExpr)
  | SD    (rs2 : Reg) (dst : MemExpr)  -- RV64I only
  -- Integer register-immediate
  | ADDI  (rd rs1 : Reg) (imm : ConstExpr)
  | SLTI  (rd rs1 : Reg) (imm : ConstExpr)
  | SLTIU (rd rs1 : Reg) (imm : ConstExpr)
  | XORI  (rd rs1 : Reg) (imm : ConstExpr)
  | ORI   (rd rs1 : Reg) (imm : ConstExpr)
  | ANDI  (rd rs1 : Reg) (imm : ConstExpr)
  | SLLI  (rd rs1 : Reg) (shamt : Nat)
  | SRLI  (rd rs1 : Reg) (shamt : Nat)
  | SRAI  (rd rs1 : Reg) (shamt : Nat)
  -- Integer register-immediate 32-bit (RV64I only)
  | ADDIW (rd rs1 : Reg) (imm : ConstExpr)
  | SLLIW (rd rs1 : Reg) (shamt : Nat)
  | SRLIW (rd rs1 : Reg) (shamt : Nat)
  | SRAIW (rd rs1 : Reg) (shamt : Nat)
  -- Integer register-register
  | ADD   (rd rs1 rs2 : Reg)
  | SUB   (rd rs1 rs2 : Reg)
  | SLL   (rd rs1 rs2 : Reg)
  | SLT   (rd rs1 rs2 : Reg)
  | SLTU  (rd rs1 rs2 : Reg)
  | XOR   (rd rs1 rs2 : Reg)
  | SRL   (rd rs1 rs2 : Reg)
  | SRA   (rd rs1 rs2 : Reg)
  | OR    (rd rs1 rs2 : Reg)
  | AND   (rd rs1 rs2 : Reg)
  -- Integer register-register 32-bit (RV64I only)
  | ADDW  (rd rs1 rs2 : Reg)
  | SUBW  (rd rs1 rs2 : Reg)
  | SLLW  (rd rs1 rs2 : Reg)
  | SRLW  (rd rs1 rs2 : Reg)
  | SRAW  (rd rs1 rs2 : Reg)
  -- M extension: multiply and divide
  | MUL    (rd rs1 rs2 : Reg)
  | MULH   (rd rs1 rs2 : Reg)
  | MULHSU (rd rs1 rs2 : Reg)
  | MULHU  (rd rs1 rs2 : Reg)
  | DIV    (rd rs1 rs2 : Reg)
  | DIVU   (rd rs1 rs2 : Reg)
  | REM    (rd rs1 rs2 : Reg)
  | REMU   (rd rs1 rs2 : Reg)
  -- M extension 32-bit (RV64M only)
  | MULW   (rd rs1 rs2 : Reg)
  | DIVW   (rd rs1 rs2 : Reg)
  | DIVUW  (rd rs1 rs2 : Reg)
  | REMW   (rd rs1 rs2 : Reg)
  | REMUW  (rd rs1 rs2 : Reg)
  -- Zbb extension: basic bit manipulation (RISC-V Bitmanip Spec v1.0)
  | ANDN   (rd rs1 rs2 : Reg)
  | ORN    (rd rs1 rs2 : Reg)
  | XNOR   (rd rs1 rs2 : Reg)
  | CLZ    (rd rs1 : Reg)
  | CTZ    (rd rs1 : Reg)
  | CPOP   (rd rs1 : Reg)
  | MAX    (rd rs1 rs2 : Reg)
  | MAXU   (rd rs1 rs2 : Reg)
  | MIN    (rd rs1 rs2 : Reg)
  | MINU   (rd rs1 rs2 : Reg)
  | SEXT_B (rd rs1 : Reg)
  | SEXT_H (rd rs1 : Reg)
  | ZEXT_H (rd rs1 : Reg)
  | ROL    (rd rs1 rs2 : Reg)
  | ROR    (rd rs1 rs2 : Reg)
  | RORI   (rd rs1 : Reg) (shamt : Nat)
  | ORC_B  (rd rs1 : Reg)
  | REV8   (rd rs1 : Reg)
  -- Zba extension: address generation (RISC-V Bitmanip Spec v1.0)
  | SH1ADD (rd rs1 rs2 : Reg)
  | SH2ADD (rd rs1 rs2 : Reg)
  | SH3ADD (rd rs1 rs2 : Reg)
  -- Zbs extension: single-bit instructions (RISC-V Bitmanip Spec v1.0)
  | BCLR   (rd rs1 rs2 : Reg)
  | BEXT   (rd rs1 rs2 : Reg)
  | BINV   (rd rs1 rs2 : Reg)
  | BSET   (rd rs1 rs2 : Reg)
  | BCLRI  (rd rs1 : Reg) (shamt : Nat)
  | BEXTI  (rd rs1 : Reg) (shamt : Nat)
  | BINVI  (rd rs1 : Reg) (shamt : Nat)
  | BSETI  (rd rs1 : Reg) (shamt : Nat)
  -- Zbkb extension: scalar crypto bitmanip completion (RISC-V Crypto Spec v1.0)
  | BREV8  (rd rs1 : Reg)
  | ZIP    (rd rs1 : Reg)
  | UNZIP  (rd rs1 : Reg)
  | PACK   (rd rs1 rs2 : Reg)
  | PACKH  (rd rs1 rs2 : Reg)
  -- Zbkc extension: carryless multiply (RISC-V Crypto Spec v1.0)
  | CLMUL  (rd rs1 rs2 : Reg)
  | CLMULH (rd rs1 rs2 : Reg)
  -- Zicond extension: integer conditional operations (RISC-V Zicond Spec v1.0)
  | CZERO_EQZ (rd rs1 rs2 : Reg)
  | CZERO_NEZ (rd rs1 rs2 : Reg)
  -- Memory ordering and environment
  | FENCE   (pred succ : BitVec 4 := 0xF#4)
  | FENCE_I
  | ECALL
  | EBREAK
  -- A extension (32-bit word atomics)
  | LR_W    (rd rs1 : Reg)
  | SC_W    (rd rs1 rs2 : Reg)
  | AMO_W   (amo : AmoOp) (rd rs1 rs2 : Reg)
  -- Zicsr extension
  | CSRRW   (rd rs1 : Reg) (csr : BitVec 12)
  | CSRRS   (rd rs1 : Reg) (csr : BitVec 12)
  | CSRRC   (rd rs1 : Reg) (csr : BitVec 12)
  | CSRRWI  (rd : Reg) (uimm : Nat) (csr : BitVec 12)
  | CSRRSI  (rd : Reg) (uimm : Nat) (csr : BitVec 12)
  | CSRRCI  (rd : Reg) (uimm : Nat) (csr : BitVec 12)
  -- Machine-mode privileged & Bao1x cache-management
  | MRET
  | WFI
  | CFLUSH_D_L1
  deriving Repr, BEq, DecidableEq, Hashable

structure Instr where
  op : Operation
  deriving Repr, BEq, DecidableEq, Hashable

instance : Coe Operation Instr where coe := Instr.mk

abbrev Directive := Kraken.Directive Instr ConstExpr

abbrev Program := Kraken.Program Instr ConstExpr

abbrev Executable := Kraken.Executable Instr ConstExpr

end

public meta section

deriving instance Lean.ToExpr for Xlen
deriving instance Lean.ToExpr for MemWidth
deriving instance Lean.ToExpr for PrivMode
deriving instance Lean.ToExpr for Config
deriving instance Lean.ToExpr for Reg
deriving instance Lean.ToExpr for ConstExpr
deriving instance Lean.ToExpr for MemExpr
deriving instance Lean.ToExpr for AmoOp
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for Instr

end

end Kraken.RISCV
