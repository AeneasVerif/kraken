module

public import Kraken.RISCV.Syntax
public meta import Kraken.RISCV.Syntax
public import Kraken.RISCV.Parser.Syntax
public meta import Kraken.RISCV.Parser.Syntax
public import Lean
public meta import Lean

/-!
Elaborators for RISC-V assembly syntax (`Kraken.RISCV.Parser.Syntax`) into `Kraken.RISCV` AST
expressions (`Reg`, `ConstExpr`, `MemExpr`, `Instr`, `Directive`, `Program`).

### Antiquotations
* `❰t❱` denotes `Kraken.RISCV.Reg` in `riscv_reg`, `Kraken.RISCV.Label` in `riscv_label` (label
  declarations `❰lbl❱:` and relocations `%hi(❰lbl❱)`/`%lo(❰lbl❱)`), `Kraken.RISCV.ConstExpr` in
  `riscv_const` (into which `Label` and `Int64` coerce), `Kraken.RISCV.MemExpr` in `riscv_mem`,
  `BitVec 4` in `riscv_fence_bits`, and `Kraken.RISCV.Directive` in `riscv_directive`.
* `#❰t❱` (`riscv_imm`) denotes `Nat` in immediate shift amounts (`slli`, `srli`, `srai`, `slliw`,
  `srliw`, `sraiw`) and `Int64` in `li` and wherever `riscv_imm` stands as a `riscv_const` (wrapped
  as `ConstExpr.int64 t`).

### Validation
* Concrete `li rd, imm` accepts 12-bit signed immediates `[-2048, 2047]` (elaborating to
  `ADDI rd x0 imm`) as well as single-instruction `LUI` immediates (multiples of 4096 in
  `[-2^31, 2^31 - 4096]`, elaborating to `LUI rd ((imm >>> 12) &&& 0xfffff)`). Other immediates
  require a multi-instruction sequence (`lui` + `addi`).
* Concrete shift amounts check `[0, 63]` for `slli`/`srli`/`srai` and `[0, 31]` for
  `slliw`/`srliw`/`sraiw`.
* Concrete `fence` ordering specs check non-empty duplicate-free `iorw` subsets or integers in
  `[0, 15]`.
-/

namespace Kraken.RISCV.Parser

open Lean Meta Elab Kraken.Parser
open Term hiding mkConst

deriving instance Lean.ToExpr for MemWidth
deriving instance Lean.ToExpr for Reg
deriving instance Lean.ToExpr for ConstExpr
deriving instance Lean.ToExpr for MemExpr
deriving instance Lean.ToExpr for AmoOp
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for Instr

public section

-- ============================================================================
-- Validation Helpers
-- ============================================================================

/-- Classify a concrete `li` immediate as either a 12-bit signed `ADDI` immediate (`[-2048, 2047]`)
    or a single-instruction `LUI` immediate (a multiple of 4096 in `[-2^31, 2^31 - 4096]`).
    Returns `.inl imm` for `ADDI` or `.inr imm20` (in `[0, 0xfffff]`) for `LUI`. -/
def classifyLiImmediate (imm : Int64) : Except String (Int64 ⊕ Int64) := do
  let v := imm.toInt
  if -2048 ≤ v && v ≤ 2047 then
    return .inl imm
  else if -(2 ^ 31 : Int) ≤ v && v ≤ (2 ^ 31 - 4096 : Int) && v % 4096 == 0 then
    let imm20 : Nat := (imm.toBitVec.extractLsb' 12 20).toNat
    return .inr (Int64.ofNat imm20)
  else
    throw s!"li immediate {v} requires multiple instructions (must be in [-2048, 2047] or a multiple of 4096 in [-2147483648, 2147479552])"

/-- Validate a non-negative immediate shift amount in `[0, maxShamt]`. -/
def checkShiftAmount (instrName : String) (maxShamt : Nat) (n : Nat) : Except String Unit := do
  unless n ≤ maxShamt do
    throw s!"{instrName} shift amount {n} out of range [0, {maxShamt}]"

/-- Parse a RISC-V `fence` ordering string (non-empty duplicate-free subset of `i`, `o`, `r`, `w`)
    into its 4-bit mask (`i = 8`, `o = 4`, `r = 2`, `w = 1`). -/
def parseFenceBits (s : String) : Except String (BitVec 4) := do
  if s.isEmpty then throw "empty fence ordering specification"
  let mut mask : Nat := 0
  for c in s.toLower.toList do
    let bit ← match c with
      | 'i' => pure 8
      | 'o' => pure 4
      | 'r' => pure 2
      | 'w' => pure 1
      | _   => throw s!"invalid fence bit '{c}' in '{s}' (expected subset of iorw)"
    if (mask &&& bit) != 0 then
      throw s!"duplicate fence bit '{c}' in '{s}'"
    mask := mask ||| bit
  return BitVec.ofNat 4 mask

-- ============================================================================
-- Antiquotation & AST Helpers
-- ============================================================================

/-- Elaborate an antiquotation term `t` at the expected type `ty`, failing immediately on type
    mismatch rather than recovering with `sorry`. -/
def elabAntiquot (t : Term) (ty : Expr) : TermElabM Expr :=
  withoutErrToSorry <| withSynthesize <| elabTermEnsuringType t ty

/-- Wrap an `Operation` expression in `Kraken.RISCV.Instr.mk`. -/
private def mkInstr (op : Expr) : Expr :=
  mkApp (mkConst ``Kraken.RISCV.Instr.mk) op

/-- The `ConstExpr` representing an omitted or zero integer immediate. -/
def zeroOffset : Expr :=
  toExpr (Kraken.RISCV.ConstExpr.int64 0)

-- ============================================================================
-- Register Evaluation & Elaboration
-- ============================================================================

private def xregOfIndex? : String → Option Kraken.RISCV.Reg
  | "0"  => some .x0  | "1"  => some .x1  | "2"  => some .x2  | "3"  => some .x3
  | "4"  => some .x4  | "5"  => some .x5  | "6"  => some .x6  | "7"  => some .x7
  | "8"  => some .x8  | "9"  => some .x9  | "10" => some .x10 | "11" => some .x11
  | "12" => some .x12 | "13" => some .x13 | "14" => some .x14 | "15" => some .x15
  | "16" => some .x16 | "17" => some .x17 | "18" => some .x18 | "19" => some .x19
  | "20" => some .x20 | "21" => some .x21 | "22" => some .x22 | "23" => some .x23
  | "24" => some .x24 | "25" => some .x25 | "26" => some .x26 | "27" => some .x27
  | "28" => some .x28 | "29" => some .x29 | "30" => some .x30 | "31" => some .x31
  | _    => none

private def tregOfIndex? : String → Option Kraken.RISCV.Reg
  | "0" => some .x5  | "1" => some .x6  | "2" => some .x7
  | "3" => some .x28 | "4" => some .x29 | "5" => some .x30 | "6" => some .x31
  | _   => none

private def sregOfIndex? : String → Option Kraken.RISCV.Reg
  | "0"  => some .x8  | "1"  => some .x9
  | "2"  => some .x18 | "3"  => some .x19 | "4"  => some .x20 | "5"  => some .x21
  | "6"  => some .x22 | "7"  => some .x23 | "8"  => some .x24 | "9"  => some .x25
  | "10" => some .x26 | "11" => some .x27
  | _    => none

private def aregOfIndex? : String → Option Kraken.RISCV.Reg
  | "0" => some .x10 | "1" => some .x11 | "2" => some .x12 | "3" => some .x13
  | "4" => some .x14 | "5" => some .x15 | "6" => some .x16 | "7" => some .x17
  | _   => none

/-- Evaluate a concrete `riscv_reg` syntax node into a `Kraken.RISCV.Reg`. -/
def evalReg (stx : TSyntax `riscv_reg) : TermElabM Kraken.RISCV.Reg := withRef stx do
  match stx with
  | `(riscv_reg| zero) => pure .x0
  | `(riscv_reg| ra)   => pure .x1
  | `(riscv_reg| sp)   => pure .x2
  | `(riscv_reg| gp)   => pure .x3
  | `(riscv_reg| tp)   => pure .x4
  | `(riscv_reg| fp)   => pure .x8
  | _ =>
    let (stem, idx) ← splitSuffixed stx
    let r? := match stem with
      | "x" => xregOfIndex? idx
      | "t" => tregOfIndex? idx
      | "s" => sregOfIndex? idx
      | "a" => aregOfIndex? idx
      | _   => none
    let some r := r? | throwError "invalid register '{stem}{idx}'"
    pure r

/-- Elaborate a `riscv_reg` syntax node into an `Expr` of type `Kraken.RISCV.Reg`. -/
def elabReg (stx : TSyntax `riscv_reg) : TermElabM Expr := withRef stx do
  match stx with
  | `(riscv_reg| ❰ $t ❱) => elabAntiquot t (mkConst ``Kraken.RISCV.Reg)
  | _                    => return toExpr (← evalReg stx)

-- ============================================================================
-- Immediate, Constant Expression, Memory & Fence Elaboration
-- ============================================================================

/-- Evaluate a `riscv_int` into a signed integer. -/
def evalInt (stx : TSyntax `riscv_int) : TermElabM Int := withRef stx do
  match stx with
  | `(riscv_int| $n:num)
  | `(riscv_int| +$n:num) => pure (getAsmNat n)
  | `(riscv_int| -$n:num) => pure (-(getAsmNat n))
  | _ => throwError "expected integer literal"

/-- Evaluate a concrete `riscv_imm` into a signed integer. -/
def evalImm (stx : TSyntax `riscv_imm) : TermElabM Int := withRef stx do
  match stx with
  | `(riscv_imm| $i:riscv_int) => evalInt i
  | _ => throwError "expected integer immediate"

/-- Evaluate a concrete `riscv_imm` as a non-negative `Nat`. -/
def evalImmNat (stx : TSyntax `riscv_imm) : TermElabM Nat := withRef stx do
  let v ← evalImm stx
  if v < 0 then throwError "expected non-negative immediate, got {v}"
  pure v.toNat

/-- Evaluate a concrete `riscv_imm` as `Int64`, enforcing 64-bit range. -/
def evalImm64 (stx : TSyntax `riscv_imm) : TermElabM Int64 := withRef stx do
  _root_.Int64.ofIntNoOverflow (← evalImm stx)

/-- Elaborate a `riscv_imm` into an `Expr` of type `Nat`, validating concrete values with `check`. -/
def elabImmNat (stx : TSyntax `riscv_imm) (check : Nat → Except String Unit := fun _ => .ok ()) :
    TermElabM Expr := withRef stx do
  if let `(riscv_imm| #❰ $t ❱) := stx then return ← elabAntiquot t (mkConst ``Nat)
  let n ← evalImmNat stx
  ofExcept (check n)
  return toExpr n

/-- Elaborate a `riscv_imm` into an `Expr` of type `Int64`, validating concrete values with `check`. -/
def elabImm64 (stx : TSyntax `riscv_imm) (check : Int64 → Except String Unit := fun _ => .ok ()) :
    TermElabM Expr := withRef stx do
  if let `(riscv_imm| #❰ $t ❱) := stx then return ← elabAntiquot t (mkConst ``Int64)
  let v ← evalImm64 stx
  ofExcept (check v)
  return toExpr v

/-- Elaborate a `riscv_imm` into an `Expr` of type `Kraken.RISCV.ConstExpr` (`ConstExpr.int64 v`). -/
def elabImmConst (stx : TSyntax `riscv_imm) (check : Int64 → Except String Unit := fun _ => .ok ()) :
    TermElabM Expr :=
  return mkApp (mkConst ``Kraken.RISCV.ConstExpr.int64) (← elabImm64 stx check)

/-- Elaborate a `riscv_label` into an `Expr` of type `Kraken.RISCV.Label`. -/
def elabLabel (stx : TSyntax `riscv_label) : TermElabM Expr := withRef stx do
  match stx with
  | `(riscv_label| ❰ $t ❱)          => elabAntiquot t (mkConst ``Kraken.RISCV.Label)
  | `(riscv_label| $id:riscv_ident) => return toExpr (← getAsmIdent id)
  | _                               => throwError "expected label"

/-- Map a RISC-V relocation modifier (`hi`, `lo`) to its `ConstExpr` constructor. -/
def elabRelocation (stx : TSyntax `riscv_ident) : TermElabM Expr := withRef stx do
  match (← getAsmIdent stx).toLower with
  | "hi" => pure (mkConst ``Kraken.RISCV.ConstExpr.hi20)
  | "lo" => pure (mkConst ``Kraken.RISCV.ConstExpr.lo12)
  | name => throwError "unknown relocation modifier: %{name}"

/-- Elaborate a `riscv_const` into an `Expr` of type `Kraken.RISCV.ConstExpr`. -/
def elabConst (stx : TSyntax `riscv_const) (check : Int64 → Except String Unit := fun _ => .ok ()) :
    TermElabM Expr := withRef stx do
  match stx with
  | `(riscv_const| ❰ $t ❱) =>
    elabAntiquot t (mkConst ``Kraken.RISCV.ConstExpr)
  | `(riscv_const| $i:riscv_imm) =>
    elabImmConst i check
  | `(riscv_const| %$modifier:riscv_ident($sym:riscv_label)) =>
    return mkApp (← elabRelocation modifier)
      (mkApp (mkConst ``Kraken.RISCV.ConstExpr.label) (← elabLabel sym))
  | `(riscv_const| $id:riscv_ident) =>
    return toExpr (Kraken.RISCV.ConstExpr.label (← getAsmIdent id))
  | _ => throwError "invalid constant expression"

/-- Elaborate a `riscv_mem` into an `Expr` of type `Kraken.RISCV.MemExpr`. -/
def elabMem (stx : TSyntax `riscv_mem) : TermElabM Expr := withRef stx do
  match stx with
  | `(riscv_mem| ❰ $t ❱) =>
    elabAntiquot t (mkConst ``Kraken.RISCV.MemExpr)
  | `(riscv_mem| $[$off?:riscv_const]?($base:riscv_reg)) =>
    let baseExpr ← elabReg base
    let offExpr ← match off? with
      | some off => elabConst off
      | none     => pure zeroOffset
    return mkApp2 (mkConst ``Kraken.RISCV.MemExpr.mk) baseExpr offExpr
  | _ => throwError "invalid memory operand"

/-- Elaborate a `riscv_fence_bits` into an `Expr` of type `BitVec 4`. -/
def elabFenceBits (stx : TSyntax `riscv_fence_bits) : TermElabM Expr := withRef stx do
  match stx with
  | `(riscv_fence_bits| ❰ $t ❱) =>
    elabAntiquot t (mkApp (mkConst ``BitVec) (toExpr (4 : Nat)))
  | `(riscv_fence_bits| $id:riscv_ident) =>
    let bv ← ofExcept (parseFenceBits (← getAsmIdent id))
    return toExpr bv
  | `(riscv_fence_bits| $n:num) =>
    let v := getAsmNat n
    if v > 15 then throwError "fence ordering {v} out of range [0, 15]"
    return toExpr (BitVec.ofNat 4 v)
  | _ => throwError "invalid fence ordering specification"

-- ============================================================================
-- Mnemonic Elaboration Helpers
-- ============================================================================

private def elabUOp (op : TSyntax `riscv_u_op) : TermElabM Expr := withRef op do
  match op with
  | `(riscv_u_op| lui)   => pure (mkConst ``Kraken.RISCV.Operation.LUI)
  | `(riscv_u_op| auipc) => pure (mkConst ``Kraken.RISCV.Operation.AUIPC)
  | _ => throwError "unknown upper-immediate instruction"

/-- Map a two-register branch mnemonic to `(Operation ctor, swapOperands)`. -/
private def elabBranchOp (op : TSyntax `riscv_branch_op) : TermElabM (Expr × Bool) := withRef op do
  match op with
  | `(riscv_branch_op| beq)  => pure (mkConst ``Kraken.RISCV.Operation.BEQ,  false)
  | `(riscv_branch_op| bne)  => pure (mkConst ``Kraken.RISCV.Operation.BNE,  false)
  | `(riscv_branch_op| blt)  => pure (mkConst ``Kraken.RISCV.Operation.BLT,  false)
  | `(riscv_branch_op| bge)  => pure (mkConst ``Kraken.RISCV.Operation.BGE,  false)
  | `(riscv_branch_op| bltu) => pure (mkConst ``Kraken.RISCV.Operation.BLTU, false)
  | `(riscv_branch_op| bgeu) => pure (mkConst ``Kraken.RISCV.Operation.BGEU, false)
  | `(riscv_branch_op| bgt)  => pure (mkConst ``Kraken.RISCV.Operation.BLT,  true)
  | `(riscv_branch_op| ble)  => pure (mkConst ``Kraken.RISCV.Operation.BGE,  true)
  | `(riscv_branch_op| bgtu) => pure (mkConst ``Kraken.RISCV.Operation.BLTU, true)
  | `(riscv_branch_op| bleu) => pure (mkConst ``Kraken.RISCV.Operation.BGEU, true)
  | _ => throwError "unknown branch instruction"

/-- Map a zero-comparing branch pseudo-mnemonic to `(Operation ctor, zeroIsFirstOperand)`. -/
private def elabBranchzOp (op : TSyntax `riscv_branchz_op) : TermElabM (Expr × Bool) := withRef op do
  match op with
  | `(riscv_branchz_op| beqz) => pure (mkConst ``Kraken.RISCV.Operation.BEQ, false)
  | `(riscv_branchz_op| bnez) => pure (mkConst ``Kraken.RISCV.Operation.BNE, false)
  | `(riscv_branchz_op| blez) => pure (mkConst ``Kraken.RISCV.Operation.BGE, true)
  | `(riscv_branchz_op| bgez) => pure (mkConst ``Kraken.RISCV.Operation.BGE, false)
  | `(riscv_branchz_op| bltz) => pure (mkConst ``Kraken.RISCV.Operation.BLT, false)
  | `(riscv_branchz_op| bgtz) => pure (mkConst ``Kraken.RISCV.Operation.BLT, true)
  | _ => throwError "unknown zero-branch pseudo-instruction"

private def elabLoadOp (op : TSyntax `riscv_load_op) : TermElabM Expr := withRef op do
  match op with
  | `(riscv_load_op| lb)  => pure (mkConst ``Kraken.RISCV.Operation.LB)
  | `(riscv_load_op| lh)  => pure (mkConst ``Kraken.RISCV.Operation.LH)
  | `(riscv_load_op| lw)  => pure (mkConst ``Kraken.RISCV.Operation.LW)
  | `(riscv_load_op| ld)  => pure (mkConst ``Kraken.RISCV.Operation.LD)
  | `(riscv_load_op| lbu) => pure (mkConst ``Kraken.RISCV.Operation.LBU)
  | `(riscv_load_op| lhu) => pure (mkConst ``Kraken.RISCV.Operation.LHU)
  | `(riscv_load_op| lwu) => pure (mkConst ``Kraken.RISCV.Operation.LWU)
  | _ => throwError "unknown load instruction"

private def elabStoreOp (op : TSyntax `riscv_store_op) : TermElabM Expr := withRef op do
  match op with
  | `(riscv_store_op| sb) => pure (mkConst ``Kraken.RISCV.Operation.SB)
  | `(riscv_store_op| sh) => pure (mkConst ``Kraken.RISCV.Operation.SH)
  | `(riscv_store_op| sw) => pure (mkConst ``Kraken.RISCV.Operation.SW)
  | `(riscv_store_op| sd) => pure (mkConst ``Kraken.RISCV.Operation.SD)
  | _ => throwError "unknown store instruction"

private def elabAluImmOp (op : TSyntax `riscv_alu_imm_op) : TermElabM Expr := withRef op do
  match op with
  | `(riscv_alu_imm_op| addi)  => pure (mkConst ``Kraken.RISCV.Operation.ADDI)
  | `(riscv_alu_imm_op| slti)  => pure (mkConst ``Kraken.RISCV.Operation.SLTI)
  | `(riscv_alu_imm_op| sltiu) => pure (mkConst ``Kraken.RISCV.Operation.SLTIU)
  | `(riscv_alu_imm_op| xori)  => pure (mkConst ``Kraken.RISCV.Operation.XORI)
  | `(riscv_alu_imm_op| ori)   => pure (mkConst ``Kraken.RISCV.Operation.ORI)
  | `(riscv_alu_imm_op| andi)  => pure (mkConst ``Kraken.RISCV.Operation.ANDI)
  | `(riscv_alu_imm_op| addiw) => pure (mkConst ``Kraken.RISCV.Operation.ADDIW)
  | _ => throwError "unknown ALU-immediate instruction"

/-- Map a shift-immediate mnemonic to `(Operation ctor, mnemonicName, maxShiftAmount)`. -/
private def elabShiftImmOp (op : TSyntax `riscv_shift_imm_op) : TermElabM (Expr × String × Nat) :=
  withRef op do
  match op with
  | `(riscv_shift_imm_op| slli)  => pure (mkConst ``Kraken.RISCV.Operation.SLLI,  "slli",  63)
  | `(riscv_shift_imm_op| srli)  => pure (mkConst ``Kraken.RISCV.Operation.SRLI,  "srli",  63)
  | `(riscv_shift_imm_op| srai)  => pure (mkConst ``Kraken.RISCV.Operation.SRAI,  "srai",  63)
  | `(riscv_shift_imm_op| slliw) => pure (mkConst ``Kraken.RISCV.Operation.SLLIW, "slliw", 31)
  | `(riscv_shift_imm_op| srliw) => pure (mkConst ``Kraken.RISCV.Operation.SRLIW, "srliw", 31)
  | `(riscv_shift_imm_op| sraiw) => pure (mkConst ``Kraken.RISCV.Operation.SRAIW, "sraiw", 31)
  | `(riscv_shift_imm_op| rori)  => pure (mkConst ``Kraken.RISCV.Operation.RORI,  "rori",  63)
  | `(riscv_shift_imm_op| bclri) => pure (mkConst ``Kraken.RISCV.Operation.BCLRI, "bclri", 63)
  | `(riscv_shift_imm_op| bexti) => pure (mkConst ``Kraken.RISCV.Operation.BEXTI, "bexti", 63)
  | `(riscv_shift_imm_op| binvi) => pure (mkConst ``Kraken.RISCV.Operation.BINVI, "binvi", 63)
  | `(riscv_shift_imm_op| bseti) => pure (mkConst ``Kraken.RISCV.Operation.BSETI, "bseti", 63)
  | _ => throwError "unknown shift-immediate instruction"

private def elabRrrOp (op : TSyntax `riscv_rrr_op) : TermElabM Expr := withRef op do
  match op with
  | `(riscv_rrr_op| add)    => pure (mkConst ``Kraken.RISCV.Operation.ADD)
  | `(riscv_rrr_op| sub)    => pure (mkConst ``Kraken.RISCV.Operation.SUB)
  | `(riscv_rrr_op| sll)    => pure (mkConst ``Kraken.RISCV.Operation.SLL)
  | `(riscv_rrr_op| slt)    => pure (mkConst ``Kraken.RISCV.Operation.SLT)
  | `(riscv_rrr_op| sltu)   => pure (mkConst ``Kraken.RISCV.Operation.SLTU)
  | `(riscv_rrr_op| xor)    => pure (mkConst ``Kraken.RISCV.Operation.XOR)
  | `(riscv_rrr_op| srl)    => pure (mkConst ``Kraken.RISCV.Operation.SRL)
  | `(riscv_rrr_op| sra)    => pure (mkConst ``Kraken.RISCV.Operation.SRA)
  | `(riscv_rrr_op| or)     => pure (mkConst ``Kraken.RISCV.Operation.OR)
  | `(riscv_rrr_op| and)    => pure (mkConst ``Kraken.RISCV.Operation.AND)
  | `(riscv_rrr_op| addw)   => pure (mkConst ``Kraken.RISCV.Operation.ADDW)
  | `(riscv_rrr_op| subw)   => pure (mkConst ``Kraken.RISCV.Operation.SUBW)
  | `(riscv_rrr_op| sllw)   => pure (mkConst ``Kraken.RISCV.Operation.SLLW)
  | `(riscv_rrr_op| srlw)   => pure (mkConst ``Kraken.RISCV.Operation.SRLW)
  | `(riscv_rrr_op| sraw)   => pure (mkConst ``Kraken.RISCV.Operation.SRAW)
  | `(riscv_rrr_op| mul)    => pure (mkConst ``Kraken.RISCV.Operation.MUL)
  | `(riscv_rrr_op| mulh)   => pure (mkConst ``Kraken.RISCV.Operation.MULH)
  | `(riscv_rrr_op| mulhsu) => pure (mkConst ``Kraken.RISCV.Operation.MULHSU)
  | `(riscv_rrr_op| mulhu)  => pure (mkConst ``Kraken.RISCV.Operation.MULHU)
  | `(riscv_rrr_op| div)    => pure (mkConst ``Kraken.RISCV.Operation.DIV)
  | `(riscv_rrr_op| divu)   => pure (mkConst ``Kraken.RISCV.Operation.DIVU)
  | `(riscv_rrr_op| rem)    => pure (mkConst ``Kraken.RISCV.Operation.REM)
  | `(riscv_rrr_op| remu)   => pure (mkConst ``Kraken.RISCV.Operation.REMU)
  | `(riscv_rrr_op| mulw)   => pure (mkConst ``Kraken.RISCV.Operation.MULW)
  | `(riscv_rrr_op| divw)   => pure (mkConst ``Kraken.RISCV.Operation.DIVW)
  | `(riscv_rrr_op| divuw)  => pure (mkConst ``Kraken.RISCV.Operation.DIVUW)
  | `(riscv_rrr_op| remw)   => pure (mkConst ``Kraken.RISCV.Operation.REMW)
  | `(riscv_rrr_op| remuw)  => pure (mkConst ``Kraken.RISCV.Operation.REMUW)
  | `(riscv_rrr_op| andn)   => pure (mkConst ``Kraken.RISCV.Operation.ANDN)
  | `(riscv_rrr_op| orn)    => pure (mkConst ``Kraken.RISCV.Operation.ORN)
  | `(riscv_rrr_op| xnor)   => pure (mkConst ``Kraken.RISCV.Operation.XNOR)
  | `(riscv_rrr_op| max)    => pure (mkConst ``Kraken.RISCV.Operation.MAX)
  | `(riscv_rrr_op| maxu)   => pure (mkConst ``Kraken.RISCV.Operation.MAXU)
  | `(riscv_rrr_op| min)    => pure (mkConst ``Kraken.RISCV.Operation.MIN)
  | `(riscv_rrr_op| minu)   => pure (mkConst ``Kraken.RISCV.Operation.MINU)
  | `(riscv_rrr_op| rol)    => pure (mkConst ``Kraken.RISCV.Operation.ROL)
  | `(riscv_rrr_op| ror)    => pure (mkConst ``Kraken.RISCV.Operation.ROR)
  | `(riscv_rrr_op| sh1add) => pure (mkConst ``Kraken.RISCV.Operation.SH1ADD)
  | `(riscv_rrr_op| sh2add) => pure (mkConst ``Kraken.RISCV.Operation.SH2ADD)
  | `(riscv_rrr_op| sh3add) => pure (mkConst ``Kraken.RISCV.Operation.SH3ADD)
  | `(riscv_rrr_op| bclr)   => pure (mkConst ``Kraken.RISCV.Operation.BCLR)
  | `(riscv_rrr_op| bext)   => pure (mkConst ``Kraken.RISCV.Operation.BEXT)
  | `(riscv_rrr_op| binv)   => pure (mkConst ``Kraken.RISCV.Operation.BINV)
  | `(riscv_rrr_op| bset)   => pure (mkConst ``Kraken.RISCV.Operation.BSET)
  | `(riscv_rrr_op| pack)   => pure (mkConst ``Kraken.RISCV.Operation.PACK)
  | `(riscv_rrr_op| packh)  => pure (mkConst ``Kraken.RISCV.Operation.PACKH)
  | `(riscv_rrr_op| clmul)  => pure (mkConst ``Kraken.RISCV.Operation.CLMUL)
  | `(riscv_rrr_op| clmulh) => pure (mkConst ``Kraken.RISCV.Operation.CLMULH)
  | _ =>
    match ← getAffixedStem op with
    | "czero.eqz" => pure (mkConst ``Kraken.RISCV.Operation.CZERO_EQZ)
    | "czero.nez" => pure (mkConst ``Kraken.RISCV.Operation.CZERO_NEZ)
    | _ => throwError "unknown three-register instruction"

private def elabRrPseudoOp (op : TSyntax `riscv_rr_pseudo_op) (rd rs : Expr) : TermElabM Expr :=
  withRef op do
  let x0 := toExpr Kraken.RISCV.Reg.x0
  match op with
  | `(riscv_rr_pseudo_op| mv)   =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.ADDI) rd rs zeroOffset)
  | `(riscv_rr_pseudo_op| not)  =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.XORI) rd rs (toExpr (Kraken.RISCV.ConstExpr.int64 (-1))))
  | `(riscv_rr_pseudo_op| neg)  =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.SUB) rd x0 rs)
  | `(riscv_rr_pseudo_op| negw) =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.SUBW) rd x0 rs)
  | `(riscv_rr_pseudo_op| seqz) =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.SLTIU) rd rs (toExpr (Kraken.RISCV.ConstExpr.int64 1)))
  | `(riscv_rr_pseudo_op| snez) =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.SLTU) rd x0 rs)
  | `(riscv_rr_pseudo_op| sltz) =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.SLT) rd rs x0)
  | `(riscv_rr_pseudo_op| sgtz) =>
    pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.SLT) rd x0 rs)
  | `(riscv_rr_pseudo_op| clz)  => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.CLZ) rd rs)
  | `(riscv_rr_pseudo_op| ctz)  => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.CTZ) rd rs)
  | `(riscv_rr_pseudo_op| cpop) => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.CPOP) rd rs)
  | `(riscv_rr_pseudo_op| rev8)  => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.REV8) rd rs)
  | `(riscv_rr_pseudo_op| brev8) => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.BREV8) rd rs)
  | `(riscv_rr_pseudo_op| zip)   => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.ZIP) rd rs)
  | `(riscv_rr_pseudo_op| unzip) => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.UNZIP) rd rs)
  | _ =>
    match ← getAffixedStem op with
    | "sext.w" => pure (mkApp3 (mkConst ``Kraken.RISCV.Operation.ADDIW) rd rs zeroOffset)
    | "sext.b" => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.SEXT_B) rd rs)
    | "sext.h" => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.SEXT_H) rd rs)
    | "zext.h" => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.ZEXT_H) rd rs)
    | "orc.b"  => pure (mkApp2 (mkConst ``Kraken.RISCV.Operation.ORC_B) rd rs)
    | _ => throwError "unknown two-register instruction"

private def elabAmoWOp (op : TSyntax `riscv_amo_w_op) : TermElabM Expr := withRef op do
  match (← getAffixedStem op) with
  | "amoswap.w" => pure (toExpr Kraken.RISCV.AmoOp.swap)
  | "amoadd.w"  => pure (toExpr Kraken.RISCV.AmoOp.add)
  | "amoxor.w"  => pure (toExpr Kraken.RISCV.AmoOp.xor)
  | "amoand.w"  => pure (toExpr Kraken.RISCV.AmoOp.and)
  | "amoor.w"   => pure (toExpr Kraken.RISCV.AmoOp.or)
  | "amomin.w"  => pure (toExpr Kraken.RISCV.AmoOp.min)
  | "amomax.w"  => pure (toExpr Kraken.RISCV.AmoOp.max)
  | "amominu.w" => pure (toExpr Kraken.RISCV.AmoOp.minu)
  | "amomaxu.w" => pure (toExpr Kraken.RISCV.AmoOp.maxu)
  | s           => throwError "unknown AMO word instruction: {s}"

private def elabCsrRegOp (op : TSyntax `riscv_csr_reg_op) : TermElabM Expr := withRef op do
  match op with
  | `(riscv_csr_reg_op| csrrw) => pure (mkConst ``Kraken.RISCV.Operation.CSRRW)
  | `(riscv_csr_reg_op| csrrs) => pure (mkConst ``Kraken.RISCV.Operation.CSRRS)
  | `(riscv_csr_reg_op| csrrc) => pure (mkConst ``Kraken.RISCV.Operation.CSRRC)
  | _ => throwError "unknown CSR register instruction"

private def elabCsrImmOp (op : TSyntax `riscv_csr_imm_op) : TermElabM Expr := withRef op do
  match op with
  | `(riscv_csr_imm_op| csrrwi) => pure (mkConst ``Kraken.RISCV.Operation.CSRRWI)
  | `(riscv_csr_imm_op| csrrsi) => pure (mkConst ``Kraken.RISCV.Operation.CSRRSI)
  | `(riscv_csr_imm_op| csrrci) => pure (mkConst ``Kraken.RISCV.Operation.CSRRCI)
  | _ => throwError "unknown CSR immediate instruction"

private def elabCsrAddr (stx : TSyntax `riscv_imm) : TermElabM Expr := withRef stx do
  if let `(riscv_imm| #❰ $t ❱) := stx then
    return ← elabAntiquot t (mkApp (mkConst ``BitVec) (toExpr (12 : Nat)))
  let n ← evalImmNat stx
  if n ≥ 4096 then throwError "CSR address {n} out of 12-bit range [0, 4095]"
  return toExpr (BitVec.ofNat 12 n)

-- ============================================================================
-- Instruction, Directive & Program Elaboration
-- ============================================================================

/-- Elaborate a `riscv_instr` syntax node into an `Expr` of type `Kraken.RISCV.Instr`. -/
def elabInstr (stx : TSyntax `riscv_instr) : TermElabM Expr := withRef stx do
  match stx with
  -- Upper immediates
  | `(riscv_instr| $op:riscv_u_op $rd:riscv_reg, $imm:riscv_const) =>
    return mkInstr (mkApp2 (← elabUOp op) (← elabReg rd) (← elabConst imm))
  -- Jumps
  | `(riscv_instr| jal $rd:riscv_reg, $target:riscv_const) =>
    return mkInstr (mkApp2 (mkConst ``Kraken.RISCV.Operation.JAL) (← elabReg rd) (← elabConst target))
  | `(riscv_instr| jal $target:riscv_const) =>
    return mkInstr (mkApp2 (mkConst ``Kraken.RISCV.Operation.JAL) (toExpr Kraken.RISCV.Reg.x1) (← elabConst target))
  | `(riscv_instr| jalr $rd:riscv_reg, $off:riscv_const($rs1:riscv_reg)) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (← elabReg rd) (← elabReg rs1) (← elabConst off))
  | `(riscv_instr| jalr $rd:riscv_reg, ($rs1:riscv_reg)) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (← elabReg rd) (← elabReg rs1) zeroOffset)
  | `(riscv_instr| jalr $rd:riscv_reg, $rs1:riscv_reg, $off:riscv_const) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (← elabReg rd) (← elabReg rs1) (← elabConst off))
  | `(riscv_instr| jalr $rd:riscv_reg, $rs1:riscv_reg) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (← elabReg rd) (← elabReg rs1) zeroOffset)
  | `(riscv_instr| jalr $rs1:riscv_reg) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (toExpr Kraken.RISCV.Reg.x1) (← elabReg rs1) zeroOffset)
  | `(riscv_instr| j $target:riscv_const) =>
    return mkInstr (mkApp2 (mkConst ``Kraken.RISCV.Operation.JAL) (toExpr Kraken.RISCV.Reg.x0) (← elabConst target))
  | `(riscv_instr| jr $off:riscv_const($rs1:riscv_reg)) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (toExpr Kraken.RISCV.Reg.x0) (← elabReg rs1) (← elabConst off))
  | `(riscv_instr| jr ($rs1:riscv_reg)) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (toExpr Kraken.RISCV.Reg.x0) (← elabReg rs1) zeroOffset)
  | `(riscv_instr| jr $rs1:riscv_reg) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.JALR) (toExpr Kraken.RISCV.Reg.x0) (← elabReg rs1) zeroOffset)
  | `(riscv_instr| ret) =>
    return toExpr (Kraken.RISCV.Instr.mk (.JALR .x0 .x1 (.int64 0)))
  | `(riscv_instr| call $target:riscv_const) =>
    return mkInstr (mkApp2 (mkConst ``Kraken.RISCV.Operation.JAL) (toExpr Kraken.RISCV.Reg.x1) (← elabConst target))
  -- Branches
  | `(riscv_instr| $op:riscv_branch_op $rs1:riscv_reg, $rs2:riscv_reg, $target:riscv_const) =>
    let (mk, swap) ← elabBranchOp op
    let r1 ← elabReg rs1
    let r2 ← elabReg rs2
    let tgt ← elabConst target
    return mkInstr (if swap then mkApp3 mk r2 r1 tgt else mkApp3 mk r1 r2 tgt)
  | `(riscv_instr| $op:riscv_branchz_op $rs:riscv_reg, $target:riscv_const) =>
    let (mk, zeroFirst) ← elabBranchzOp op
    let r ← elabReg rs
    let x0 := toExpr Kraken.RISCV.Reg.x0
    let tgt ← elabConst target
    return mkInstr (if zeroFirst then mkApp3 mk x0 r tgt else mkApp3 mk r x0 tgt)
  -- Loads & stores
  | `(riscv_instr| $op:riscv_load_op $rd:riscv_reg, $src:riscv_mem) =>
    return mkInstr (mkApp2 (← elabLoadOp op) (← elabReg rd) (← elabMem src))
  | `(riscv_instr| $op:riscv_store_op $rs2:riscv_reg, $dst:riscv_mem) =>
    return mkInstr (mkApp2 (← elabStoreOp op) (← elabReg rs2) (← elabMem dst))
  -- ALU & M extension
  | `(riscv_instr| $op:riscv_alu_imm_op $rd:riscv_reg, $rs1:riscv_reg, $imm:riscv_const) =>
    return mkInstr (mkApp3 (← elabAluImmOp op) (← elabReg rd) (← elabReg rs1) (← elabConst imm))
  | `(riscv_instr| $op:riscv_shift_imm_op $rd:riscv_reg, $rs1:riscv_reg, $shamt:riscv_imm) =>
    let (mk, name, maxShamt) ← elabShiftImmOp op
    let r1 ← elabReg rd
    let r2 ← elabReg rs1
    let sh ← elabImmNat shamt (checkShiftAmount name maxShamt)
    return mkInstr (mkApp3 mk r1 r2 sh)
  | `(riscv_instr| $op:riscv_rrr_op $rd:riscv_reg, $rs1:riscv_reg, $rs2:riscv_reg) =>
    return mkInstr (mkApp3 (← elabRrrOp op) (← elabReg rd) (← elabReg rs1) (← elabReg rs2))
  -- Pseudo-instructions
  | `(riscv_instr| $op:riscv_rr_pseudo_op $rd:riscv_reg, $rs:riscv_reg) =>
    return mkInstr (← elabRrPseudoOp op (← elabReg rd) (← elabReg rs))
  | `(riscv_instr| li $rd:riscv_reg, $imm:riscv_imm) =>
    let r ← elabReg rd
    if let `(riscv_imm| #❰ $t ❱) := imm then
      let v ← elabAntiquot t (mkConst ``Int64)
      let c := mkApp (mkConst ``Kraken.RISCV.ConstExpr.int64) v
      return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.ADDI) r (toExpr Kraken.RISCV.Reg.x0) c)
    else
      let v ← evalImm64 imm
      match ← ofExcept (classifyLiImmediate v) with
      | .inl imm12 =>
        let c := toExpr (Kraken.RISCV.ConstExpr.int64 imm12)
        return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.ADDI) r (toExpr Kraken.RISCV.Reg.x0) c)
      | .inr imm20 =>
        let c := toExpr (Kraken.RISCV.ConstExpr.int64 imm20)
        return mkInstr (mkApp2 (mkConst ``Kraken.RISCV.Operation.LUI) r c)
  | `(riscv_instr| nop) =>
    return toExpr (Kraken.RISCV.Instr.mk (.ADDI .x0 .x0 (.int64 0)))
  -- Memory ordering & environment
  | `(riscv_instr| fence $[$pred?:riscv_fence_bits, $succ?:riscv_fence_bits]?) =>
    match pred?, succ? with
    | some pred, some succ =>
      return mkInstr (mkApp2 (mkConst ``Kraken.RISCV.Operation.FENCE) (← elabFenceBits pred) (← elabFenceBits succ))
    | _, _ =>
      return toExpr (Kraken.RISCV.Instr.mk (.FENCE 0xF#4 0xF#4))
  | `(riscv_instr| $_:riscv_fence_i_op) =>
    return toExpr (Kraken.RISCV.Instr.mk .FENCE_I)
  | `(riscv_instr| $_:riscv_fence_tso_op) =>
    return toExpr (Kraken.RISCV.Instr.mk (.FENCE 0x3#4 0x3#4))
  | `(riscv_instr| pause) =>
    return toExpr (Kraken.RISCV.Instr.mk (.FENCE 0x1#4 0x0#4))
  | `(riscv_instr| ecall) =>
    return toExpr (Kraken.RISCV.Instr.mk .ECALL)
  | `(riscv_instr| ebreak) =>
    return toExpr (Kraken.RISCV.Instr.mk .EBREAK)
  -- A extension (32-bit word atomics)
  | `(riscv_instr| $_:riscv_lr_w_op $rd:riscv_reg, ($rs1:riscv_reg)) =>
    return mkInstr (mkApp2 (mkConst ``Kraken.RISCV.Operation.LR_W) (← elabReg rd) (← elabReg rs1))
  | `(riscv_instr| $_:riscv_sc_w_op $rd:riscv_reg, $rs2:riscv_reg, ($rs1:riscv_reg)) =>
    return mkInstr (mkApp3 (mkConst ``Kraken.RISCV.Operation.SC_W)
      (← elabReg rd) (← elabReg rs1) (← elabReg rs2))
  | `(riscv_instr| $op:riscv_amo_w_op $rd:riscv_reg, $rs2:riscv_reg, ($rs1:riscv_reg)) =>
    return mkInstr (mkApp4 (mkConst ``Kraken.RISCV.Operation.AMO_W)
      (← elabAmoWOp op) (← elabReg rd) (← elabReg rs1) (← elabReg rs2))
  -- Zicsr extension
  | `(riscv_instr| $op:riscv_csr_reg_op $rd:riscv_reg, $csr:riscv_imm, $rs1:riscv_reg) =>
    return mkInstr (mkApp3 (← elabCsrRegOp op)
      (← elabReg rd) (← elabReg rs1) (← elabCsrAddr csr))
  | `(riscv_instr| $op:riscv_csr_imm_op $rd:riscv_reg, $csr:riscv_imm, $uimm:riscv_imm) =>
    let u ← elabImmNat uimm (checkShiftAmount "csr immediate" 31)
    return mkInstr (mkApp3 (← elabCsrImmOp op) (← elabReg rd) u (← elabCsrAddr csr))
  -- Machine-mode privileged & Bao1x cache-management
  | `(riscv_instr| mret) =>
    return toExpr (Kraken.RISCV.Instr.mk .MRET)
  | `(riscv_instr| wfi) =>
    return toExpr (Kraken.RISCV.Instr.mk .WFI)
  | `(riscv_instr| $_:riscv_cflush_op) =>
    return toExpr (Kraken.RISCV.Instr.mk .CFLUSH_D_L1)
  | _ => throwError "invalid RISC-V instruction syntax"

/-- Elaborate a `riscv_directive` syntax node into an `Expr` of type `Kraken.RISCV.Directive`. -/
def elabDirective (stx : TSyntax `riscv_directive) : TermElabM Expr := withRef stx do
  match stx with
  | `(riscv_directive| $lbl:riscv_label : $[;]?) =>
    return mkApp3 (mkConst ``Kraken.Directive.label)
      (mkConst ``Kraken.RISCV.Instr) (mkConst ``Kraken.RISCV.ConstExpr) (← elabLabel lbl)
  | `(riscv_directive| $ins:riscv_instr ;)
  | `(riscv_directive| $ins:riscv_instr) =>
    return mkApp3 (mkConst ``Kraken.Directive.instr)
      (mkConst ``Kraken.RISCV.Instr) (mkConst ``Kraken.RISCV.ConstExpr) (← elabInstr ins)
  | `(riscv_directive| ❰ $t:term ❱ $[;]?) =>
    elabAntiquot t (mkConst ``Kraken.RISCV.Directive)
  | _ => throwError "invalid RISC-V assembly directive"

/-- Elaborate a `riscv_prog` syntax node into an `Expr` of type `Kraken.RISCV.Program`. -/
def elabProgram (stx : TSyntax `riscv_prog) : TermElabM Expr := withRef stx do
  match stx with
  | `(riscv_prog| $dirs:riscv_directive*) =>
    let dirExprs ← dirs.mapM elabDirective
    mkListLit (mkConst ``Kraken.RISCV.Directive) dirExprs.toList
  | _ => throwError "invalid RISC-V assembly program"

-- ============================================================================
-- Public String Parser / Elaborator
-- ============================================================================

/-- Replace RISC-V GNU `as` `# ...` and `// ...` line comments with Lean `--` comments, and
    normalize tabs to spaces so tab-indented compiler output parses cleanly. -/
private def replaceRiscvComments (input : String) : String :=
  replaceLineComments "#" (replaceLineComments "//" (input.replace "\t" " "))

/-- Preprocess RISC-V assembly from GNU/Clang compiler output: normalize tabs to spaces and strip
    assembler directives (lines starting with `.` other than dotted labels such as `.LBB0_1:`,
    including `.ident "..."` lines whose string payload may contain `:`). -/
public def stripRiscvDirectives (content : String) : String :=
  "\n".intercalate <| (content.replace "\t" " ").splitOn "\n" |>.filter fun line =>
    let line := line.trimAsciiStart.toString
    if !line.startsWith "." then
      true
    else
      let firstTok := (line.takeWhile fun c => !c.isWhitespace).toString
      firstTok.endsWith ":"

/-- Parse and elaborate a RISC-V assembly string into an `Expr` representing a
    `Kraken.RISCV.Program`. -/
public def elabRiscv (input : String) : TermElabM Expr :=
  elabCategory `riscv_prog elabProgram (replaceRiscvComments input)

end

private unsafe def parseMetaImpl (input : String) : MetaM Kraken.RISCV.Program := do
  let expr ← (elabRiscv input).run'
  evalExpr Kraken.RISCV.Program
    (mkApp (mkConst ``List [0]) (mkConst ``Kraken.RISCV.Directive)) expr

/-- Parse a RISC-V assembly string into a `Kraken.RISCV.Program` in `MetaM`. -/
@[implemented_by parseMetaImpl]
public protected opaque Meta.parse (input : String) : MetaM Kraken.RISCV.Program

/--
  Parse a `Kraken.RISCV.Program` from a `String`.

  Safety conditions are:
   · Those of `getEnvironmentForElabModule`
     · Function is not called concurrently.
     · `Kraken.RISCV.Parser.Elab` is ABI compatible with the current Lean runtime.
   · Those of `evalExpr`
     · `(mkApp (mkConst ``List [0]) (mkConst ``Kraken.RISCV.Directive)) : Expr` reflects to
       `Kraken.RISCV.Program : Type` (which is definitionally `List Kraken.RISCV.Directive`).
-/
private unsafe def parseImpl (input : String) : IO Kraken.RISCV.Program := do
  let env ← getEnvironmentForElabModule `Kraken.RISCV.Parser.Elab
  (Meta.parse input).run'.toIO' { fileName := "<input>", fileMap := default } { env }

/-- Parse a RISC-V assembly string into a `Kraken.RISCV.Program`. -/
@[implemented_by parseImpl]
public opaque parse (input : String) : IO Kraken.RISCV.Program

end Kraken.RISCV.Parser
