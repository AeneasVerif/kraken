module

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Jasmin-lang RISC-V Architecture Declaration (`riscv_decl.v`)

Faithful Lean 4 translation of jasmin-lang's `proofs/compiler/riscv_decl.v`,
together with the supporting width/type definitions from `wsize.v` and `arch_decl.v`.
-/

@[expose] public section

namespace JasminRISCV

/-- Machine word sizes (`wsize` in `wsize.v`). -/
inductive WSize
  | u8 | u16 | u32 | u64 | u128 | u256
  deriving DecidableEq, Repr, Inhabited

namespace WSize

/-- Bit width (`wsize_bits` in `word.v`). -/
@[simp, reducible] def bits : WSize → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64 | .u128 => 128 | .u256 => 256

/-- Byte width (`wsize_size` in `wsize.v`). -/
@[simp, reducible] def bytes : WSize → Nat
  | .u8 => 1 | .u16 => 2 | .u32 => 4 | .u64 => 8 | .u128 => 16 | .u256 => 32

/-- Base-2 log of byte width (`wsize_log2` in `word.v`). -/
@[simp] def log2Bytes : WSize → Nat
  | .u8 => 0 | .u16 => 1 | .u32 => 2 | .u64 => 3 | .u128 => 4 | .u256 => 5

/-- Width comparison (`wsize_cmp` in `wsize.v`). -/
@[simp] def cmp (a b : WSize) : Ordering :=
  compare a.log2Bytes b.log2Bytes

@[simp] def le (a b : WSize) : Bool :=
  a.log2Bytes ≤ b.log2Bytes

@[simp] theorem bits_pos (ws : WSize) : 0 < ws.bits := by cases ws <;> decide
@[simp] theorem bytes_pos (ws : WSize) : 0 < ws.bytes := by cases ws <;> decide
theorem bits_eq_eight_mul_bytes (ws : WSize) : ws.bits = 8 * ws.bytes := by
  cases ws <;> rfl

end WSize

unif_hint (ws : WSize) where
  ws =?= WSize.u8 |- WSize.bits ws =?= 8

unif_hint (ws : WSize) where
  ws =?= WSize.u16 |- WSize.bits ws =?= 16

unif_hint (ws : WSize) where
  ws =?= WSize.u32 |- WSize.bits ws =?= 32

unif_hint (ws : WSize) where
  ws =?= WSize.u64 |- WSize.bits ws =?= 64

unif_hint (ws : WSize) where
  ws =?= WSize.u128 |- WSize.bits ws =?= 128

unif_hint (ws : WSize) where
  ws =?= WSize.u256 |- WSize.bits ws =?= 256

/-- Signedness (`signedness` in `wsize.v`). -/
inductive Signedness
  | signed
  | unsigned
  deriving DecidableEq, Repr, Inhabited

/-- Memory alignment requirement (`aligned` in `memory_model.v`). -/
inductive Aligned
  | unaligned
  | aligned
  deriving DecidableEq, Repr, Inhabited

/-- RISC-V register size (`riscv_reg_size := U32` in `riscv_decl.v`). -/
@[simp] abbrev riscvRegSize : WSize := .u32

/-- RISC-V extended register size (`riscv_xreg_size := U64`, unused in `riscv_decl.v`). -/
@[simp] abbrev riscvXRegSize : WSize := .u64

/-- Pointer size (`Uptr := reg_size` in `arch_decl.v`). -/
@[simp] abbrev uptr : WSize := riscvRegSize

/-- Allocatable RISC-V registers (`register` in `riscv_decl.v`).
Note: `x0`, `x3` (`gp`), and `x4` (`tp`) are omitted per `riscv_decl.v`. -/
inductive Register
  | RA  | SP  | X5  | X6  | X7  | X8
  | X9  | X10 | X11 | X12 | X13 | X14 | X15 | X16
  | X17 | X18 | X19 | X20 | X21 | X22 | X23 | X24
  | X25 | X26 | X27 | X28 | X29 | X30 | X31
  deriving DecidableEq, Repr, Inhabited

namespace Register

/-- Canonical enumeration (`registers` in `riscv_decl.v`). -/
def all : List Register :=
  [ .RA,  .SP,  .X5,  .X6,  .X7,  .X8,
    .X9,  .X10, .X11, .X12, .X13, .X14, .X15, .X16,
    .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24,
    .X25, .X26, .X27, .X28, .X29, .X30, .X31 ]

theorem mem_all (r : Register) : r ∈ all := by
  cases r <;> decide

/-- Assembly string representation (`register_to_string` in `riscv_decl.v`). -/
def toString : Register → String
  | .RA  => "ra"  | .SP  => "sp"  | .X5  => "x5"  | .X6  => "x6"
  | .X7  => "x7"  | .X8  => "x8"  | .X9  => "x9"  | .X10 => "x10"
  | .X11 => "x11" | .X12 => "x12" | .X13 => "x13" | .X14 => "x14"
  | .X15 => "x15" | .X16 => "x16" | .X17 => "x17" | .X18 => "x18"
  | .X19 => "x19" | .X20 => "x20" | .X21 => "x21" | .X22 => "x22"
  | .X23 => "x23" | .X24 => "x24" | .X25 => "x25" | .X26 => "x26"
  | .X27 => "x27" | .X28 => "x28" | .X29 => "x29" | .X30 => "x30"
  | .X31 => "x31"

end Register

/-- Condition kind (`condition_kind` in `riscv_decl.v`). -/
inductive ConditionKind
  | eq
  | ne
  | lt (sg : Signedness)
  | ge (sg : Signedness)
  deriving DecidableEq, Repr, Inhabited

/-- Branch condition (`condt` in `riscv_decl.v`). `none` encodes `x0`. -/
structure Condt where
  condKind : ConditionKind
  condFst  : Option Register
  condSnd  : Option Register
  deriving DecidableEq, Repr, Inhabited

/-- Immediate conditions (`riscv_caimm_cond` in `riscv_decl.v`). -/
inductive RiscvCAimmCond
  | bits12Signed
  | bits5Unsigned
  | bits2Unsigned
  deriving DecidableEq, Repr, Inhabited

/-- Immediate checker (`riscv_check_CAimm` in `riscv_decl.v`). -/
def riscvCheckCAimm (checker : RiscvCAimmCond) (ws : WSize) (w : BitVec ws.bits) : Bool :=
  match checker with
  | .bits12Signed =>
    let i := w.toInt
    decide (-2048 ≤ i ∧ i ≤ 2047)
  | .bits5Unsigned =>
    let i := w.toNat
    decide (i ≤ 31)
  | .bits2Unsigned =>
    let i := w.toNat
    decide (i ≤ 3)

/-- Memory-argument conditions (`riscv_camem_cond` in `riscv_decl.v`). -/
inductive RiscvCAmemCond
  | ldst
  | la
  deriving DecidableEq, Repr, Inhabited

/-- Register-based address (`reg_address_` in `arch_decl.v`). -/
structure RegAddress where
  disp   : BitVec riscvRegSize.bits
  base   : Option Register
  scale  : Nat
  offset : Option Register
  deriving DecidableEq, Repr, Inhabited

/-- Address operand (`address_` in `arch_decl.v`). -/
inductive Address
  | reg (ra : RegAddress)
  | rip (ofs : BitVec riscvRegSize.bits)
  deriving DecidableEq, Repr, Inhabited

/-- Load/store address shape check (`is_ldst_reg_address` in `riscv_decl.v`). -/
def isLdstRegAddress (ra : RegAddress) : Bool :=
  ra.base.isSome && !ra.offset.isSome &&
    let d := ra.disp.toInt
    decide (-2048 ≤ d ∧ d ≤ 2047)

/-- Memory operand checker (`riscv_check_CAmem` in `riscv_decl.v`). -/
def riscvCheckCAmem (checker : RiscvCAmemCond) (a : Address) : Bool :=
  match checker, a with
  | .ldst, .rip _ => true
  | .ldst, .reg ra => isLdstRegAddress ra
  | .la, .rip _ => true
  | .la, .reg _ => false

/-- Typed assembly register (`asm_typed_reg` in `arch_decl.v`, empty extensions omitted). -/
inductive AsmTypedReg
  | reg (r : Register)
  deriving DecidableEq, Repr, Inhabited

/-- Calling convention metadata (`riscv_linux_call_conv` in `riscv_decl.v`). -/
structure CallingConvention where
  calleeSaved      : List Register
  syscallPreserved : List Register
  callRegArgs      : List Register
  callRegRet       : List Register
  deriving DecidableEq, Repr

/-- Linux RV32 calling convention (`riscv_linux_call_conv` in `riscv_decl.v`). -/
def riscvLinuxCallConv : CallingConvention :=
  let saved :=
    [ .SP, .X8, .X9, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27 ]
  { calleeSaved      := saved
    syscallPreserved := saved
    callRegArgs      := [ .X10, .X11, .X12, .X13, .X14, .X15, .X16, .X17 ]
    callRegRet       := [ .X10, .X11 ] }

/-- Available extensions (`riscv32_core` in `riscv_decl.v`). -/
structure Riscv32Core where
  hasM    : Bool := true
  hasZknd : Bool := true
  hasZkne : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Default instance with all modeled extensions enabled (`riscv32_core_full`). -/
def Riscv32Core.full : Riscv32Core :=
  { hasM := true, hasZknd := true, hasZkne := true }

end JasminRISCV
