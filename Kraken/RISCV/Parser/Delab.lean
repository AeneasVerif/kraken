module

public import Kraken.RISCV.Parser.Syntax
public meta import Kraken.RISCV.Parser.Syntax
public import Kraken.RISCV.Syntax
public meta import Kraken.RISCV.Syntax
public meta import Lean

/-!
Delaborators for Kraken RISC-V assembly terms into the embedded `⸨prog| ...⸩`, `⸨dir| ... ⸩`,
`⸨instr| ... ⸩`, `⸨mem| ... ⸩`, `⸨reg| ... ⸩`, and `⸨const| ... ⸩` syntax defined in
`Kraken.RISCV.Parser.Syntax`.

Closed directives, instructions, operands, and registers delaborate to their canonical RISC-V
syntax (using standard ABI register names). Open or non-canonical subterms at any position that
admits an antiquotation (`❰t❱` for registers, labels, constants, memory operands, fence bits, and
directives; `#❰t❱` for integer immediates) fall back to Lean's standard delaborator at that
subexpression position.
-/

namespace Kraken.RISCV.Parser

open Lean Meta PrettyPrinter Delaborator SubExpr Kraken.Parser

public meta section

-- ============================================================================
-- Low-Level Syntax & Expression Helpers
-- ============================================================================

/-- Construct an affixed keyword node of category `cat` in `Kraken.RISCV.Parser`. -/
private def mkAffixed (cat : Name) (pre stem sfx : String) : TSyntax cat :=
  Kraken.mkAffixed `Kraken.RISCV.Parser cat pre stem sfx

/-- Construct a suffixed keyword node of category `cat` in `Kraken.RISCV.Parser`. -/
private def mkSuffixed (cat : Name) (stem sfx : String) : TSyntax cat :=
  Kraken.mkSuffixed `Kraken.RISCV.Parser cat stem sfx

/-- Annotate a syntax node of any category with the current `SubExpr` term info. -/
private def annotateStx {cat : Name} (stx : TSyntax cat) : DelabM (TSyntax cat) := do
  return ⟨(← annotateTermInfo ⟨stx.raw⟩).raw⟩

private def evalNat? (e : Expr) : Option Nat :=
  e.nat? <|> e.rawNatLit?

private def evalInt64? (e : Expr) : Option Int :=
  e.int?.map fun i => (Int64.ofInt i).toInt

private def evalBitVec4? (e : Expr) : Option (BitVec 4) :=
  match_expr e with
  | BitVec.ofNat _ n => (BitVec.ofNat 4) <$> evalNat? n
  | OfNat.ofNat _ n _ => (BitVec.ofNat 4) <$> evalNat? n
  | _ => none

private def evalReg? (e : Expr) : Option Kraken.RISCV.Reg :=
  match_expr e with
  | Kraken.RISCV.Reg.x0  => some .x0  | Kraken.RISCV.Reg.x1  => some .x1
  | Kraken.RISCV.Reg.x2  => some .x2  | Kraken.RISCV.Reg.x3  => some .x3
  | Kraken.RISCV.Reg.x4  => some .x4  | Kraken.RISCV.Reg.x5  => some .x5
  | Kraken.RISCV.Reg.x6  => some .x6  | Kraken.RISCV.Reg.x7  => some .x7
  | Kraken.RISCV.Reg.x8  => some .x8  | Kraken.RISCV.Reg.x9  => some .x9
  | Kraken.RISCV.Reg.x10 => some .x10 | Kraken.RISCV.Reg.x11 => some .x11
  | Kraken.RISCV.Reg.x12 => some .x12 | Kraken.RISCV.Reg.x13 => some .x13
  | Kraken.RISCV.Reg.x14 => some .x14 | Kraken.RISCV.Reg.x15 => some .x15
  | Kraken.RISCV.Reg.x16 => some .x16 | Kraken.RISCV.Reg.x17 => some .x17
  | Kraken.RISCV.Reg.x18 => some .x18 | Kraken.RISCV.Reg.x19 => some .x19
  | Kraken.RISCV.Reg.x20 => some .x20 | Kraken.RISCV.Reg.x21 => some .x21
  | Kraken.RISCV.Reg.x22 => some .x22 | Kraken.RISCV.Reg.x23 => some .x23
  | Kraken.RISCV.Reg.x24 => some .x24 | Kraken.RISCV.Reg.x25 => some .x25
  | Kraken.RISCV.Reg.x26 => some .x26 | Kraken.RISCV.Reg.x27 => some .x27
  | Kraken.RISCV.Reg.x28 => some .x28 | Kraken.RISCV.Reg.x29 => some .x29
  | Kraken.RISCV.Reg.x30 => some .x30 | Kraken.RISCV.Reg.x31 => some .x31
  | Kraken.RISCV.Reg.zero => some .x0  | Kraken.RISCV.Reg.ra  => some .x1
  | Kraken.RISCV.Reg.sp   => some .x2  | Kraken.RISCV.Reg.gp  => some .x3
  | Kraken.RISCV.Reg.tp   => some .x4  | Kraken.RISCV.Reg.t0  => some .x5
  | Kraken.RISCV.Reg.t1   => some .x6  | Kraken.RISCV.Reg.t2  => some .x7
  | Kraken.RISCV.Reg.s0   => some .x8  | Kraken.RISCV.Reg.fp  => some .x8
  | Kraken.RISCV.Reg.s1   => some .x9  | Kraken.RISCV.Reg.a0  => some .x10
  | Kraken.RISCV.Reg.a1   => some .x11 | Kraken.RISCV.Reg.a2  => some .x12
  | Kraken.RISCV.Reg.a3   => some .x13 | Kraken.RISCV.Reg.a4  => some .x14
  | Kraken.RISCV.Reg.a5   => some .x15 | Kraken.RISCV.Reg.a6  => some .x16
  | Kraken.RISCV.Reg.a7   => some .x17 | Kraken.RISCV.Reg.s2  => some .x18
  | Kraken.RISCV.Reg.s3   => some .x19 | Kraken.RISCV.Reg.s4  => some .x20
  | Kraken.RISCV.Reg.s5   => some .x21 | Kraken.RISCV.Reg.s6  => some .x22
  | Kraken.RISCV.Reg.s7   => some .x23 | Kraken.RISCV.Reg.s8  => some .x24
  | Kraken.RISCV.Reg.s9   => some .x25 | Kraken.RISCV.Reg.s10 => some .x26
  | Kraken.RISCV.Reg.s11  => some .x27 | Kraken.RISCV.Reg.t3  => some .x28
  | Kraken.RISCV.Reg.t4   => some .x29 | Kraken.RISCV.Reg.t5  => some .x30
  | Kraken.RISCV.Reg.t6   => some .x31
  | _                     => none

-- ============================================================================
-- Identifiers, Labels, Immediates, Constants & Fence Bits
-- ============================================================================

private def hasNumericSuffix (s : String) (pfx : String) (maxIdx : Nat) : Bool :=
  s.startsWith pfx &&
    let idx := (s.drop pfx.length).toString
    match idx.toNat? with
    | some n => n ≤ maxIdx && toString n == idx
    | none   => false

/-- Whether `s` is a concrete register token (`riscv_reg`), which `riscv_ident` excludes via
    `notFollowedBy(riscv_reg)`. -/
private def isRegName : String → Bool
  | "zero" | "ra" | "sp" | "gp" | "tp" | "fp" => true
  | s =>
    hasNumericSuffix s "x" 31 ||
    hasNumericSuffix s "t" 6  ||
    hasNumericSuffix s "s" 11 ||
    hasNumericSuffix s "a" 7

private def mkIdentStx (s : String) : TSyntax `riscv_ident :=
  ⟨Syntax.node .none ``riscv_ident__ #[Syntax.atom .none s]⟩

/-- Delaborate a `String` literal into a `riscv_ident` if it is a valid assembly identifier other
    than a register name. -/
def delabIdent : DelabM (TSyntax `riscv_ident) := do
  let .lit (.strVal s) ← getExpr | failure
  unless isAsmIdent s && !isRegName s do failure
  annotateStx (mkIdentStx s)

/-- Delaborate a `Label` (`String`) into a `riscv_label`, falling back to `❰t❱` for open terms. -/
def delabLabel : DelabM (TSyntax `riscv_label) := do
  try
    let id ← delabIdent
    annotateStx (← `(riscv_label| $id:riscv_ident))
  catch _ =>
    let t ← delab
    annotateStx (← `(riscv_label| ❰ $t ❱))

/-- Construct a `riscv_imm` (`n` or `-n`) from a signed integer `i`. -/
private def mkImmInt (i : Int) : DelabM (TSyntax `riscv_imm) := do
  if i ≥ 0 then
    let n := Syntax.mkNumLit (toString i.toNat)
    `(riscv_imm| $n:num)
  else
    let n := Syntax.mkNumLit (toString (-i).toNat)
    `(riscv_imm| -$n:num)

/-- Delaborate a `Nat` expression into a `riscv_imm`, falling back to `#❰t❱` for open terms. -/
def delabImmNat : DelabM (TSyntax `riscv_imm) := do
  if let some n := evalNat? (← getExpr) then
    annotateStx (← mkImmInt n)
  else
    let t ← delab
    annotateStx (← `(riscv_imm| #❰ $t ❱))

/-- Delaborate an `Int64` expression into a `riscv_imm`, falling back to `#❰t❱` for open terms. -/
def delabImm64 : DelabM (TSyntax `riscv_imm) := do
  if let some i := evalInt64? (← getExpr) then
    annotateStx (← mkImmInt i)
  else
    let t ← delab
    annotateStx (← `(riscv_imm| #❰ $t ❱))

private def evalConstInt64? (e : Expr) : Option Int :=
  match_expr e with
  | Kraken.RISCV.ConstExpr.int64 iExpr => evalInt64? iExpr
  | OfNat.ofNat ty n _ =>
    if ty.isConstOf ``Kraken.RISCV.ConstExpr then
      (evalNat? n).map fun k => (Int64.ofInt k).toInt
    else none
  | _ => none

private def isZeroConst (e : Expr) : Bool :=
  evalConstInt64? e == some 0

/-- Delaborate a `Kraken.RISCV.ConstExpr` into a `riscv_const`, falling back to `❰t❱` for open or
    non-canonical terms. -/
def delabConstExpr : DelabM (TSyntax `riscv_const) := do
  try
    let stx ← match_expr ← getExpr with
      | Kraken.RISCV.ConstExpr.int64 _ =>
        let imm ← withAppArg delabImm64
        `(riscv_const| $imm:riscv_imm)
      | OfNat.ofNat ty n _ =>
        unless ty.isConstOf ``Kraken.RISCV.ConstExpr do failure
        let some k := evalNat? n | failure
        let imm ← mkImmInt (Int64.ofInt k).toInt
        `(riscv_const| $imm:riscv_imm)
      | Kraken.RISCV.ConstExpr.label _ =>
        try
          let id ← withAppArg delabIdent
          `(riscv_const| $id:riscv_ident)
        catch _ =>
          let t ← withAppArg delab
          `(riscv_const| ❰ $t ❱)
      | Kraken.RISCV.ConstExpr.hi20 inner =>
        unless inner.isAppOfArity ``Kraken.RISCV.ConstExpr.label 1 do failure
        let modId := mkIdentStx "hi"
        let lbl ← withAppArg (withAppArg delabLabel)
        `(riscv_const| %$modId:riscv_ident($lbl:riscv_label))
      | Kraken.RISCV.ConstExpr.lo12 inner =>
        unless inner.isAppOfArity ``Kraken.RISCV.ConstExpr.label 1 do failure
        let modId := mkIdentStx "lo"
        let lbl ← withAppArg (withAppArg delabLabel)
        `(riscv_const| %$modId:riscv_ident($lbl:riscv_label))
      | _ => failure
    annotateStx stx
  catch _ =>
    let t ← delab
    annotateStx (← `(riscv_const| ❰ $t ❱))

private def fenceBitsToString (b : BitVec 4) : String :=
  (if b.getLsbD 3 then "i" else "") ++
  (if b.getLsbD 2 then "o" else "") ++
  (if b.getLsbD 1 then "r" else "") ++
  (if b.getLsbD 0 then "w" else "")

/-- Delaborate a `BitVec 4` fence ordering mask into a `riscv_fence_bits`, falling back to `❰t❱`. -/
def delabFenceBits : DelabM (TSyntax `riscv_fence_bits) := do
  if let some b := evalBitVec4? (← getExpr) then
    let stx ←
      if b == 0#4 then
        let n := Syntax.mkNumLit "0"
        `(riscv_fence_bits| $n:num)
      else
        let id := mkIdentStx (fenceBitsToString b)
        `(riscv_fence_bits| $id:riscv_ident)
    annotateStx stx
  else
    let t ← delab
    annotateStx (← `(riscv_fence_bits| ❰ $t ❱))

-- ============================================================================
-- Registers & Memory Operands
-- ============================================================================

/-- Canonical ABI syntax for a concrete `Kraken.RISCV.Reg`. -/
private def mkRegStx : Kraken.RISCV.Reg → DelabM (TSyntax `riscv_reg)
  | .x0  => `(riscv_reg| zero)
  | .x1  => `(riscv_reg| ra)
  | .x2  => `(riscv_reg| sp)
  | .x3  => `(riscv_reg| gp)
  | .x4  => `(riscv_reg| tp)
  | .x5  => pure (mkSuffixed `riscv_reg "t" "0")
  | .x6  => pure (mkSuffixed `riscv_reg "t" "1")
  | .x7  => pure (mkSuffixed `riscv_reg "t" "2")
  | .x8  => pure (mkSuffixed `riscv_reg "s" "0")
  | .x9  => pure (mkSuffixed `riscv_reg "s" "1")
  | .x10 => pure (mkSuffixed `riscv_reg "a" "0")
  | .x11 => pure (mkSuffixed `riscv_reg "a" "1")
  | .x12 => pure (mkSuffixed `riscv_reg "a" "2")
  | .x13 => pure (mkSuffixed `riscv_reg "a" "3")
  | .x14 => pure (mkSuffixed `riscv_reg "a" "4")
  | .x15 => pure (mkSuffixed `riscv_reg "a" "5")
  | .x16 => pure (mkSuffixed `riscv_reg "a" "6")
  | .x17 => pure (mkSuffixed `riscv_reg "a" "7")
  | .x18 => pure (mkSuffixed `riscv_reg "s" "2")
  | .x19 => pure (mkSuffixed `riscv_reg "s" "3")
  | .x20 => pure (mkSuffixed `riscv_reg "s" "4")
  | .x21 => pure (mkSuffixed `riscv_reg "s" "5")
  | .x22 => pure (mkSuffixed `riscv_reg "s" "6")
  | .x23 => pure (mkSuffixed `riscv_reg "s" "7")
  | .x24 => pure (mkSuffixed `riscv_reg "s" "8")
  | .x25 => pure (mkSuffixed `riscv_reg "s" "9")
  | .x26 => pure (mkSuffixed `riscv_reg "s" "10")
  | .x27 => pure (mkSuffixed `riscv_reg "s" "11")
  | .x28 => pure (mkSuffixed `riscv_reg "t" "3")
  | .x29 => pure (mkSuffixed `riscv_reg "t" "4")
  | .x30 => pure (mkSuffixed `riscv_reg "t" "5")
  | .x31 => pure (mkSuffixed `riscv_reg "t" "6")

/-- Delaborate a `Kraken.RISCV.Reg` into a `riscv_reg`, falling back to `❰t❱` for open terms. -/
def delabReg : DelabM (TSyntax `riscv_reg) := do
  if let some r := evalReg? (← getExpr) then
    annotateStx (← mkRegStx r)
  else
    let t ← delab
    annotateStx (← `(riscv_reg| ❰ $t ❱))

/-- Delaborate a `Kraken.RISCV.MemExpr.mk base offset` node into `offset(base)`. -/
private def delabMemExprCore : DelabM (TSyntax `riscv_mem) := do
  match_expr ← getExpr with
  | Kraken.RISCV.MemExpr.mk _ _ =>
    let base ← withNaryArg 0 delabReg
    let off ← withNaryArg 1 delabConstExpr
    annotateStx (← `(riscv_mem| $off:riscv_const($base:riscv_reg)))
  | _ => failure

/-- Delaborate a `Kraken.RISCV.MemExpr` into a `riscv_mem`, falling back to `❰t❱` for open terms. -/
def delabMemExpr : DelabM (TSyntax `riscv_mem) := do
  try
    delabMemExprCore
  catch _ =>
    let t ← delab
    annotateStx (← `(riscv_mem| ❰ $t ❱))

-- ============================================================================
-- Instruction Delaboration
-- ============================================================================

private def delabU (op : TSyntax `riscv_u_op) : DelabM (TSyntax `riscv_instr) := do
  let rd ← withNaryArg 0 delabReg
  let imm ← withNaryArg 1 delabConstExpr
  `(riscv_instr| $op:riscv_u_op $rd:riscv_reg, $imm:riscv_const)

private def delabBranch (op : TSyntax `riscv_branch_op) : DelabM (TSyntax `riscv_instr) := do
  let rs1 ← withNaryArg 0 delabReg
  let rs2 ← withNaryArg 1 delabReg
  let tgt ← withNaryArg 2 delabConstExpr
  `(riscv_instr| $op:riscv_branch_op $rs1:riscv_reg, $rs2:riscv_reg, $tgt:riscv_const)

private def delabLoad (op : TSyntax `riscv_load_op) : DelabM (TSyntax `riscv_instr) := do
  let rd ← withNaryArg 0 delabReg
  let src ← withNaryArg 1 delabMemExpr
  `(riscv_instr| $op:riscv_load_op $rd:riscv_reg, $src:riscv_mem)

private def delabStore (op : TSyntax `riscv_store_op) : DelabM (TSyntax `riscv_instr) := do
  let rs2 ← withNaryArg 0 delabReg
  let dst ← withNaryArg 1 delabMemExpr
  `(riscv_instr| $op:riscv_store_op $rs2:riscv_reg, $dst:riscv_mem)

private def delabAluImm (op : TSyntax `riscv_alu_imm_op) : DelabM (TSyntax `riscv_instr) := do
  let rd ← withNaryArg 0 delabReg
  let rs1 ← withNaryArg 1 delabReg
  let imm ← withNaryArg 2 delabConstExpr
  `(riscv_instr| $op:riscv_alu_imm_op $rd:riscv_reg, $rs1:riscv_reg, $imm:riscv_const)

private def delabShiftImm (op : TSyntax `riscv_shift_imm_op) : DelabM (TSyntax `riscv_instr) := do
  let rd ← withNaryArg 0 delabReg
  let rs1 ← withNaryArg 1 delabReg
  let sh ← withNaryArg 2 delabImmNat
  `(riscv_instr| $op:riscv_shift_imm_op $rd:riscv_reg, $rs1:riscv_reg, $sh:riscv_imm)

private def delabRrr (op : TSyntax `riscv_rrr_op) : DelabM (TSyntax `riscv_instr) := do
  let rd ← withNaryArg 0 delabReg
  let rs1 ← withNaryArg 1 delabReg
  let rs2 ← withNaryArg 2 delabReg
  `(riscv_instr| $op:riscv_rrr_op $rd:riscv_reg, $rs1:riscv_reg, $rs2:riscv_reg)

/-- Delaborate `Zba`, `Zbs`, `Zbkb`, `Zbkc`, `Zicond` extension operations (factored to keep
`match_expr` depth shallow). -/
private def delabExtOperation : DelabM (TSyntax `riscv_instr) := do
  match_expr ← getExpr with
  | Kraken.RISCV.Operation.BCLRI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| bclri))
  | Kraken.RISCV.Operation.BEXTI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| bexti))
  | Kraken.RISCV.Operation.BINVI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| binvi))
  | Kraken.RISCV.Operation.BSETI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| bseti))
  | Kraken.RISCV.Operation.SH1ADD _ _ _ => delabRrr (← `(riscv_rrr_op| sh1add))
  | Kraken.RISCV.Operation.SH2ADD _ _ _ => delabRrr (← `(riscv_rrr_op| sh2add))
  | Kraken.RISCV.Operation.SH3ADD _ _ _ => delabRrr (← `(riscv_rrr_op| sh3add))
  | Kraken.RISCV.Operation.BCLR _ _ _   => delabRrr (← `(riscv_rrr_op| bclr))
  | Kraken.RISCV.Operation.BEXT _ _ _   => delabRrr (← `(riscv_rrr_op| bext))
  | Kraken.RISCV.Operation.BINV _ _ _   => delabRrr (← `(riscv_rrr_op| binv))
  | Kraken.RISCV.Operation.BSET _ _ _   => delabRrr (← `(riscv_rrr_op| bset))
  | Kraken.RISCV.Operation.PACK _ _ _   => delabRrr (← `(riscv_rrr_op| pack))
  | Kraken.RISCV.Operation.PACKH _ _ _  => delabRrr (← `(riscv_rrr_op| packh))
  | Kraken.RISCV.Operation.CLMUL _ _ _  => delabRrr (← `(riscv_rrr_op| clmul))
  | Kraken.RISCV.Operation.CLMULH _ _ _ => delabRrr (← `(riscv_rrr_op| clmulh))
  | Kraken.RISCV.Operation.CZERO_EQZ _ _ _ =>
    delabRrr (mkAffixed `riscv_rrr_op "" "czero.eqz" "")
  | Kraken.RISCV.Operation.CZERO_NEZ _ _ _ =>
    delabRrr (mkAffixed `riscv_rrr_op "" "czero.nez" "")
  | Kraken.RISCV.Operation.BREV8 _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    `(riscv_instr| brev8 $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.ZIP _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    `(riscv_instr| zip $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.UNZIP _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    `(riscv_instr| unzip $rd:riscv_reg, $rs:riscv_reg)
  | _ => failure

/-- Delaborate a `Kraken.RISCV.Operation` inside `Instr.mk op` into a `riscv_instr`. -/
private def delabOperation : DelabM (TSyntax `riscv_instr) := do
  match_expr ← getExpr with
  -- Upper immediates
  | Kraken.RISCV.Operation.LUI _ _   => delabU (← `(riscv_u_op| lui))
  | Kraken.RISCV.Operation.AUIPC _ _ => delabU (← `(riscv_u_op| auipc))
  -- Jumps
  | Kraken.RISCV.Operation.JAL _ _ =>
    let rd ← withNaryArg 0 delabReg
    let tgt ← withNaryArg 1 delabConstExpr
    `(riscv_instr| jal $rd:riscv_reg, $tgt:riscv_const)
  | Kraken.RISCV.Operation.JALR rdExpr rs1Expr offExpr =>
    if evalReg? rdExpr == some .x0 && evalReg? rs1Expr == some .x1 && isZeroConst offExpr then
      `(riscv_instr| ret)
    else
      let rd ← withNaryArg 0 delabReg
      let rs1 ← withNaryArg 1 delabReg
      let off ← withNaryArg 2 delabConstExpr
      `(riscv_instr| jalr $rd:riscv_reg, $off:riscv_const($rs1:riscv_reg))
  -- Branches
  | Kraken.RISCV.Operation.BEQ _ _ _  => delabBranch (← `(riscv_branch_op| beq))
  | Kraken.RISCV.Operation.BNE _ _ _  => delabBranch (← `(riscv_branch_op| bne))
  | Kraken.RISCV.Operation.BLT _ _ _  => delabBranch (← `(riscv_branch_op| blt))
  | Kraken.RISCV.Operation.BGE _ _ _  => delabBranch (← `(riscv_branch_op| bge))
  | Kraken.RISCV.Operation.BLTU _ _ _ => delabBranch (← `(riscv_branch_op| bltu))
  | Kraken.RISCV.Operation.BGEU _ _ _ => delabBranch (← `(riscv_branch_op| bgeu))
  -- Loads
  | Kraken.RISCV.Operation.LB _ _  => delabLoad (← `(riscv_load_op| lb))
  | Kraken.RISCV.Operation.LH _ _  => delabLoad (← `(riscv_load_op| lh))
  | Kraken.RISCV.Operation.LW _ _  => delabLoad (← `(riscv_load_op| lw))
  | Kraken.RISCV.Operation.LD _ _  => delabLoad (← `(riscv_load_op| ld))
  | Kraken.RISCV.Operation.LBU _ _ => delabLoad (← `(riscv_load_op| lbu))
  | Kraken.RISCV.Operation.LHU _ _ => delabLoad (← `(riscv_load_op| lhu))
  | Kraken.RISCV.Operation.LWU _ _ => delabLoad (← `(riscv_load_op| lwu))
  -- Stores
  | Kraken.RISCV.Operation.SB _ _ => delabStore (← `(riscv_store_op| sb))
  | Kraken.RISCV.Operation.SH _ _ => delabStore (← `(riscv_store_op| sh))
  | Kraken.RISCV.Operation.SW _ _ => delabStore (← `(riscv_store_op| sw))
  | Kraken.RISCV.Operation.SD _ _ => delabStore (← `(riscv_store_op| sd))
  -- ALU immediate
  | Kraken.RISCV.Operation.ADDI rdExpr rs1Expr immExpr =>
    if evalReg? rdExpr == some .x0 && evalReg? rs1Expr == some .x0 && isZeroConst immExpr then
      `(riscv_instr| nop)
    else
      delabAluImm (← `(riscv_alu_imm_op| addi))
  | Kraken.RISCV.Operation.SLTI _ _ _  => delabAluImm (← `(riscv_alu_imm_op| slti))
  | Kraken.RISCV.Operation.SLTIU _ _ _ => delabAluImm (← `(riscv_alu_imm_op| sltiu))
  | Kraken.RISCV.Operation.XORI _ _ _  => delabAluImm (← `(riscv_alu_imm_op| xori))
  | Kraken.RISCV.Operation.ORI _ _ _   => delabAluImm (← `(riscv_alu_imm_op| ori))
  | Kraken.RISCV.Operation.ANDI _ _ _  => delabAluImm (← `(riscv_alu_imm_op| andi))
  | Kraken.RISCV.Operation.ADDIW _ _ _ => delabAluImm (← `(riscv_alu_imm_op| addiw))
  -- Shift immediate
  | Kraken.RISCV.Operation.SLLI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| slli))
  | Kraken.RISCV.Operation.SRLI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| srli))
  | Kraken.RISCV.Operation.SRAI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| srai))
  | Kraken.RISCV.Operation.SLLIW _ _ _ => delabShiftImm (← `(riscv_shift_imm_op| slliw))
  | Kraken.RISCV.Operation.SRLIW _ _ _ => delabShiftImm (← `(riscv_shift_imm_op| srliw))
  | Kraken.RISCV.Operation.SRAIW _ _ _ => delabShiftImm (← `(riscv_shift_imm_op| sraiw))
  | Kraken.RISCV.Operation.RORI _ _ _  => delabShiftImm (← `(riscv_shift_imm_op| rori))
  -- ALU register & M extension
  | Kraken.RISCV.Operation.ADD _ _ _    => delabRrr (← `(riscv_rrr_op| add))
  | Kraken.RISCV.Operation.SUB _ _ _    => delabRrr (← `(riscv_rrr_op| sub))
  | Kraken.RISCV.Operation.SLL _ _ _    => delabRrr (← `(riscv_rrr_op| sll))
  | Kraken.RISCV.Operation.SLT _ _ _    => delabRrr (← `(riscv_rrr_op| slt))
  | Kraken.RISCV.Operation.SLTU _ _ _   => delabRrr (← `(riscv_rrr_op| sltu))
  | Kraken.RISCV.Operation.XOR _ _ _    => delabRrr (← `(riscv_rrr_op| xor))
  | Kraken.RISCV.Operation.SRL _ _ _    => delabRrr (← `(riscv_rrr_op| srl))
  | Kraken.RISCV.Operation.SRA _ _ _    => delabRrr (← `(riscv_rrr_op| sra))
  | Kraken.RISCV.Operation.OR _ _ _     => delabRrr (← `(riscv_rrr_op| or))
  | Kraken.RISCV.Operation.AND _ _ _    => delabRrr (← `(riscv_rrr_op| and))
  | Kraken.RISCV.Operation.ADDW _ _ _   => delabRrr (← `(riscv_rrr_op| addw))
  | Kraken.RISCV.Operation.SUBW _ _ _   => delabRrr (← `(riscv_rrr_op| subw))
  | Kraken.RISCV.Operation.SLLW _ _ _   => delabRrr (← `(riscv_rrr_op| sllw))
  | Kraken.RISCV.Operation.SRLW _ _ _   => delabRrr (← `(riscv_rrr_op| srlw))
  | Kraken.RISCV.Operation.SRAW _ _ _   => delabRrr (← `(riscv_rrr_op| sraw))
  | Kraken.RISCV.Operation.MUL _ _ _    => delabRrr (← `(riscv_rrr_op| mul))
  | Kraken.RISCV.Operation.MULH _ _ _   => delabRrr (← `(riscv_rrr_op| mulh))
  | Kraken.RISCV.Operation.MULHSU _ _ _ => delabRrr (← `(riscv_rrr_op| mulhsu))
  | Kraken.RISCV.Operation.MULHU _ _ _  => delabRrr (← `(riscv_rrr_op| mulhu))
  | Kraken.RISCV.Operation.DIV _ _ _    => delabRrr (← `(riscv_rrr_op| div))
  | Kraken.RISCV.Operation.DIVU _ _ _   => delabRrr (← `(riscv_rrr_op| divu))
  | Kraken.RISCV.Operation.REM _ _ _    => delabRrr (← `(riscv_rrr_op| rem))
  | Kraken.RISCV.Operation.REMU _ _ _   => delabRrr (← `(riscv_rrr_op| remu))
  | Kraken.RISCV.Operation.MULW _ _ _   => delabRrr (← `(riscv_rrr_op| mulw))
  | Kraken.RISCV.Operation.DIVW _ _ _   => delabRrr (← `(riscv_rrr_op| divw))
  | Kraken.RISCV.Operation.DIVUW _ _ _  => delabRrr (← `(riscv_rrr_op| divuw))
  | Kraken.RISCV.Operation.REMW _ _ _   => delabRrr (← `(riscv_rrr_op| remw))
  | Kraken.RISCV.Operation.REMUW _ _ _  => delabRrr (← `(riscv_rrr_op| remuw))
  -- Zbb extension
  | Kraken.RISCV.Operation.ANDN _ _ _   => delabRrr (← `(riscv_rrr_op| andn))
  | Kraken.RISCV.Operation.ORN _ _ _    => delabRrr (← `(riscv_rrr_op| orn))
  | Kraken.RISCV.Operation.XNOR _ _ _   => delabRrr (← `(riscv_rrr_op| xnor))
  | Kraken.RISCV.Operation.MAX _ _ _    => delabRrr (← `(riscv_rrr_op| max))
  | Kraken.RISCV.Operation.MAXU _ _ _   => delabRrr (← `(riscv_rrr_op| maxu))
  | Kraken.RISCV.Operation.MIN _ _ _    => delabRrr (← `(riscv_rrr_op| min))
  | Kraken.RISCV.Operation.MINU _ _ _   => delabRrr (← `(riscv_rrr_op| minu))
  | Kraken.RISCV.Operation.ROL _ _ _    => delabRrr (← `(riscv_rrr_op| rol))
  | Kraken.RISCV.Operation.ROR _ _ _    => delabRrr (← `(riscv_rrr_op| ror))
  | Kraken.RISCV.Operation.CLZ _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    `(riscv_instr| clz $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.CTZ _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    `(riscv_instr| ctz $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.CPOP _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    `(riscv_instr| cpop $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.REV8 _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    `(riscv_instr| rev8 $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.SEXT_B _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    let op := mkAffixed `riscv_rr_pseudo_op "" "sext.b" ""
    `(riscv_instr| $op:riscv_rr_pseudo_op $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.SEXT_H _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    let op := mkAffixed `riscv_rr_pseudo_op "" "sext.h" ""
    `(riscv_instr| $op:riscv_rr_pseudo_op $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.ZEXT_H _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    let op := mkAffixed `riscv_rr_pseudo_op "" "zext.h" ""
    `(riscv_instr| $op:riscv_rr_pseudo_op $rd:riscv_reg, $rs:riscv_reg)
  | Kraken.RISCV.Operation.ORC_B _ _ =>
    let rd ← withNaryArg 0 delabReg
    let rs ← withNaryArg 1 delabReg
    let op := mkAffixed `riscv_rr_pseudo_op "" "orc.b" ""
    `(riscv_instr| $op:riscv_rr_pseudo_op $rd:riscv_reg, $rs:riscv_reg)
  -- Memory ordering & environment
  | Kraken.RISCV.Operation.FENCE predExpr succExpr =>
    if evalBitVec4? predExpr == some 0xF#4 && evalBitVec4? succExpr == some 0xF#4 then
      `(riscv_instr| fence)
    else
      let pred ← withNaryArg 0 delabFenceBits
      let succ ← withNaryArg 1 delabFenceBits
      `(riscv_instr| fence $pred:riscv_fence_bits, $succ:riscv_fence_bits)
  | Kraken.RISCV.Operation.FENCE_I =>
    let op := mkAffixed `riscv_fence_i_op "" "fence.i" ""
    `(riscv_instr| $op:riscv_fence_i_op)
  | Kraken.RISCV.Operation.ECALL  => `(riscv_instr| ecall)
  | Kraken.RISCV.Operation.EBREAK => `(riscv_instr| ebreak)
  | _ => delabExtOperation

/-- Delaborate a `Kraken.RISCV.Instr` into a `riscv_instr`. Fails for open or non-canonical
    instructions so the enclosing `delabDirective` falls back to `❰t❱`. -/
def delabInstr : DelabM (TSyntax `riscv_instr) := do
  match_expr ← getExpr with
  | Kraken.RISCV.Instr.mk _ =>
    let stx ← withNaryArg 0 delabOperation
    annotateStx stx
  | _ => failure

-- ============================================================================
-- Directive & Program Delaboration
-- ============================================================================

private def isRiscvDirectiveTypes (instrTy constTy : Expr) : Bool :=
  instrTy.isConstOf ``Kraken.RISCV.Instr && constTy.isConstOf ``Kraken.RISCV.ConstExpr

/-- Delaborate a `Kraken.RISCV.Directive` into concrete assembly syntax, failing on open or
    unsupported terms (and on non-RISC-V `Kraken.Directive` instances). -/
private def delabDirectiveCore : DelabM (TSyntax `riscv_directive) := do
  match_expr ← getExpr with
  | Kraken.Directive.label instrTy constTy _ =>
    unless isRiscvDirectiveTypes instrTy constTy do failure
    let lbl ← withAppArg delabLabel
    annotateStx (← `(riscv_directive| $lbl:riscv_label :))
  | Kraken.Directive.instr instrTy constTy _ =>
    unless isRiscvDirectiveTypes instrTy constTy do failure
    let ins ← withAppArg delabInstr
    annotateStx (← `(riscv_directive| $ins:riscv_instr))
  | _ => failure

/-- Delaborate a `Kraken.RISCV.Directive` into a `riscv_directive`, falling back to `❰t❱` for open
    or non-canonical terms. -/
def delabDirective : DelabM (TSyntax `riscv_directive) := do
  try
    delabDirectiveCore
  catch _ =>
    let t ← delab
    annotateStx (← `(riscv_directive| ❰ $t ❱))

/-- Delaborate the spine of a `List Kraken.RISCV.Directive`, returning its delaborated directives
    and any non-`[]` tail. -/
private partial def delabDirectiveListSpine :
    DelabM (Array (TSyntax `riscv_directive) × Option Term) := do
  match_expr ← getExpr with
  | List.cons _ _ _ =>
    let hd ← withAppFn (withAppArg delabDirective)
    let (tl, tail?) ← withAppArg delabDirectiveListSpine
    return (#[hd] ++ tl, tail?)
  | List.nil _ =>
    return (#[], none)
  | _ =>
    return (#[], some (← delab))

@[app_delab Kraken.Directive.instr, app_delab Kraken.Directive.label]
def delabDirective' : Delab := do
  if ← getPPOption getPPExplicit then failure
  let stx ← delabDirectiveCore
  `(⸨dir| $stx ⸩)

/-- Output-only unexpander syntax for sized RISC-V directives. -/
scoped syntax "⸨dir " term "| " riscv_directive " ⸩" : term

@[app_unexpander Kraken.Sized.mk]
def sizedUnexpander : Unexpander
  | `($_ $dir $sz) => do
    let `(⸨dir| $dir:riscv_directive ⸩) := dir | throw ()
    let i ← match sz with
      | `(Kraken.Layout.size $i) | `(Layout.size $i) | `(size $i) => pure i
      | _ => throw ()
    `(⸨dir $i | $dir ⸩)
  | _ => throw ()

/-- Delaborate a non-empty `List Kraken.RISCV.Directive` (`Kraken.RISCV.Program`) into a
    `⸨prog| ...⸩` block (or `⸨prog| ...⸩ ++ tail` when the list ends in an open tail). -/
@[app_delab List.cons]
def delabProgram : Delab := do
  if ← getPPOption getPPExplicit then failure
  match ← getExpr with
  | mkApp3 (.const ``List.cons _) (.const ``Kraken.RISCV.Directive _) _ _
  | mkApp3 (.const ``List.cons _)
      (mkApp2 (.const ``Kraken.Directive _) (.const ``Kraken.RISCV.Instr _) (.const ``Kraken.RISCV.ConstExpr _)) _ _ =>
    let (dirs, tail?) ← delabDirectiveListSpine
    let prog ← `(riscv_prog| $dirs:riscv_directive*)
    let listing ← annotateTermInfo (← `(⸨prog| $prog:riscv_prog⸩))
    match tail? with
    | none => return listing
    | some tail => `($listing ++ $tail)
  | _ => failure

-- ============================================================================
-- Standalone Embeddings (`⸨instr|`, `⸨mem|`, `⸨reg|`, `⸨const|`)
-- ============================================================================

/-! Values that are not part of a larger directive or program delaborate to their standalone
embedding. These delaborators only fire on canonical heads so that the `❰t❱` fallback of the
inner delaborators is never reached at the root. -/

/-- `⸨instr| ... ⸩` for a `Kraken.RISCV.Instr`. -/
@[app_delab Kraken.RISCV.Instr.mk]
def delabInstrEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  let i ← delabInstr
  annotateTermInfo (← `(⸨instr| $i ⸩))

/-- `⸨mem| ... ⸩` for a `Kraken.RISCV.MemExpr`. -/
@[app_delab Kraken.RISCV.MemExpr.mk]
def delabMemExprEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  let m ← delabMemExprCore
  annotateTermInfo (← `(⸨mem| $m ⸩))

/-- `⸨reg| ... ⸩` for a concrete `Kraken.RISCV.Reg`. -/
@[app_delab Kraken.RISCV.Reg.x0,  app_delab Kraken.RISCV.Reg.x1,  app_delab Kraken.RISCV.Reg.x2,  app_delab Kraken.RISCV.Reg.x3,
  app_delab Kraken.RISCV.Reg.x4,  app_delab Kraken.RISCV.Reg.x5,  app_delab Kraken.RISCV.Reg.x6,  app_delab Kraken.RISCV.Reg.x7,
  app_delab Kraken.RISCV.Reg.x8,  app_delab Kraken.RISCV.Reg.x9,  app_delab Kraken.RISCV.Reg.x10, app_delab Kraken.RISCV.Reg.x11,
  app_delab Kraken.RISCV.Reg.x12, app_delab Kraken.RISCV.Reg.x13, app_delab Kraken.RISCV.Reg.x14, app_delab Kraken.RISCV.Reg.x15,
  app_delab Kraken.RISCV.Reg.x16, app_delab Kraken.RISCV.Reg.x17, app_delab Kraken.RISCV.Reg.x18, app_delab Kraken.RISCV.Reg.x19,
  app_delab Kraken.RISCV.Reg.x20, app_delab Kraken.RISCV.Reg.x21, app_delab Kraken.RISCV.Reg.x22, app_delab Kraken.RISCV.Reg.x23,
  app_delab Kraken.RISCV.Reg.x24, app_delab Kraken.RISCV.Reg.x25, app_delab Kraken.RISCV.Reg.x26, app_delab Kraken.RISCV.Reg.x27,
  app_delab Kraken.RISCV.Reg.x28, app_delab Kraken.RISCV.Reg.x29, app_delab Kraken.RISCV.Reg.x30, app_delab Kraken.RISCV.Reg.x31,
  app_delab Kraken.RISCV.Reg.zero, app_delab Kraken.RISCV.Reg.ra, app_delab Kraken.RISCV.Reg.sp, app_delab Kraken.RISCV.Reg.gp,
  app_delab Kraken.RISCV.Reg.tp,   app_delab Kraken.RISCV.Reg.fp,
  app_delab Kraken.RISCV.Reg.t0,   app_delab Kraken.RISCV.Reg.t1, app_delab Kraken.RISCV.Reg.t2, app_delab Kraken.RISCV.Reg.t3,
  app_delab Kraken.RISCV.Reg.t4,   app_delab Kraken.RISCV.Reg.t5, app_delab Kraken.RISCV.Reg.t6,
  app_delab Kraken.RISCV.Reg.s0,   app_delab Kraken.RISCV.Reg.s1, app_delab Kraken.RISCV.Reg.s2, app_delab Kraken.RISCV.Reg.s3,
  app_delab Kraken.RISCV.Reg.s4,   app_delab Kraken.RISCV.Reg.s5, app_delab Kraken.RISCV.Reg.s6, app_delab Kraken.RISCV.Reg.s7,
  app_delab Kraken.RISCV.Reg.s8,   app_delab Kraken.RISCV.Reg.s9, app_delab Kraken.RISCV.Reg.s10, app_delab Kraken.RISCV.Reg.s11,
  app_delab Kraken.RISCV.Reg.a0,   app_delab Kraken.RISCV.Reg.a1, app_delab Kraken.RISCV.Reg.a2, app_delab Kraken.RISCV.Reg.a3,
  app_delab Kraken.RISCV.Reg.a4,   app_delab Kraken.RISCV.Reg.a5, app_delab Kraken.RISCV.Reg.a6, app_delab Kraken.RISCV.Reg.a7]
def delabRegEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  unless (evalReg? (← getExpr)).isSome do failure
  let r ← delabReg
  annotateTermInfo (← `(⸨reg| $r ⸩))

/-- Whether `delabConstExpr` delaborates `e` without falling back to `❰t❱` at its root. -/
private def isConcreteConstExpr (e : Expr) : Bool :=
  match_expr e with
  | Kraken.RISCV.ConstExpr.int64 i => (evalInt64? i).isSome
  | Kraken.RISCV.ConstExpr.label lbl =>
    if let .lit (.strVal s) := lbl then isAsmIdent s && !isRegName s else false
  | Kraken.RISCV.ConstExpr.hi20 inner => inner.isAppOfArity ``Kraken.RISCV.ConstExpr.label 1
  | Kraken.RISCV.ConstExpr.lo12 inner => inner.isAppOfArity ``Kraken.RISCV.ConstExpr.label 1
  | _ => false

/-- `⸨const| ... ⸩` for a concrete `Kraken.RISCV.ConstExpr`. -/
@[app_delab Kraken.RISCV.ConstExpr.int64, app_delab Kraken.RISCV.ConstExpr.label,
  app_delab Kraken.RISCV.ConstExpr.hi20, app_delab Kraken.RISCV.ConstExpr.lo12]
def delabConstExprEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  unless isConcreteConstExpr (← getExpr) do failure
  let c ← delabConstExpr
  annotateTermInfo (← `(⸨const| $c ⸩))

end

end Kraken.RISCV.Parser
