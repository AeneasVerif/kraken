module

public import Kraken.X64.Syntax
public meta import Kraken.X64.Syntax
public import Kraken.X64.Parser.Syntax
public meta import Kraken.X64.Parser.Syntax
public import Lean
public meta import Lean

/-!
Operands may contain antiquotations (`%❰t❱`, `❰t❱`), whose value is only known as a term, so everything
from operands upwards is elaborated to `Expr`s. The widths of an instruction are kept in the `X64ElabM` state
rather than threaded through the operand elaborators: a register reports its width, which must agree with
what the mnemonic suffix and the other operands determined; immediates and memory operands are valid at any
width and simply use the instruction's. Where bare `❰t❱` matches nested categories, parser priorities choose
the widest type (`Operand w` / `RegOrMem w` / `RelRegOrMem` over `ConstExpr` over `Label`, into which
narrower types coerce).
-/

namespace Kraken.X64.Parser

open Lean Meta Elab Kraken.Parser
open Term hiding mkConst  -- `mkConst` is the pure `Lean.mkConst`, not the environment lookup `Term.mkConst`

public section

-- ============================================================================
-- Elaboration Monad: Operation & Address Widths
-- ============================================================================

structure X64ElabM.State where
  /-- Operand width of the scope being elaborated, of type `Width` (for regular instructions and
      memory address calculations) or `AvxWidth` (for AVX instructions): either a concrete value or
      a metavariable if it has not been inferred yet. Usually, instructions only have one operand
      width, with exceptions such as `.movsx` or `.movzx`. -/
  operandWidth : Expr
  /-- Whether the instruction has a memory operand, and if so, its address width -/
  addressWidth? : Option Expr := none

abbrev X64ElabM := StateRefT X64ElabM.State TermElabM

/-- Run the elaboration of an instruction with operation width type `W` (`Width` or `AvxWidth`),
    initialized to `width?` when already known or a fresh metavariable of type `W` otherwise. -/
nonrec def X64ElabM.run' {W α : Type} [ToExpr W] (x : X64ElabM α) (width? : Option W := none) : TermElabM α := do
  let operandWidth ← (toExpr <$> width?).getDM (mkFreshExprMVar (toTypeExpr W))
  x.run' { operandWidth }

def evalWidth? (wExpr : Expr) : Option Width := [Width.W8, .W16, .W32, .W64].find? (toExpr · == wExpr)

def evalAvxWidth? (wExpr : Expr) : Option AvxWidth := [AvxWidth.W128, .W256, .W512].find? (toExpr · == wExpr)

/-- Print a `Width` or `AvxWidth` expression as values if possible, using its `ToString` instance -/
private def ppWidth (wExpr : Expr) : MetaM MessageData := do
  let wExpr ← instantiateMVars wExpr  -- an assigned metavariable is not syntactically `Width.W64`
  if let some wValue := evalWidth? wExpr then return m!"{wValue}"
  if let some wValue := evalAvxWidth? wExpr then return m!"{wValue}"
  return m!"{wExpr}"

/-- The operation width of the current instruction. May be of type `Width` or `Avx` depending on the instruction -/
def getOperandWidth : X64ElabM Expr :=
  return (← get).operandWidth

/-- Record that the current operand has width `w`, which must agree with the width already determined by
    the already processed part of the instruction. -/
def setOperandWidth (w : Expr) : X64ElabM Unit := do
  let w' ← getOperandWidth
  unless ← isDefEq w' w do throwError "type error: {← ppWidth w'} != {← ppWidth w}"

/-- Apply `f`, whose first argument is a width (a constructor `c {w} ...` or a type `T w`), to the
    instruction's operation width and to `args`. -/
def mkAppWidth (f : Expr) (args : Array Expr := #[]) : X64ElabM Expr :=
  return mkAppN (f.app <| ← getOperandWidth) args

/-- The constructor `c` of an operation whose operands are 128 bits wide. -/
def mkXmmOp (c : Name) : X64ElabM Expr := do
  setOperandWidth (toExpr AvxWidth.W128)
  return mkConst c

/-- Run `body` with its own operation width, initially `w?`, and return the width it determined. -/
private def withOperandWidth {α : Type} (w? : Option Width) (body : X64ElabM α) : X64ElabM (α × Expr) := do
  let saved ← getOperandWidth
  let w ← match w? with
    | some w => pure (toExpr w)
    | none => mkFreshExprMVar (toTypeExpr Width)
  modify ({ · with operandWidth := w })
  try
    let res ← body
    pure (res, ← instantiateMVars w)
  finally
    modify ({ · with operandWidth := saved })

/-- Run `body` at the AVX operation width `w`, for the one operand of a mixed-width instruction. -/
private def withAvxOperandWidth {α : Type} (w : AvxWidth) (body : X64ElabM α) : X64ElabM α := do
  let saved ← getOperandWidth
  modify ({ · with operandWidth := toExpr w })
  try body finally modify ({ · with operandWidth := saved })

/-- Run `body` with its own operation width, initially `w?`, and return the width it determined. -/
private def withOperandWidth' {α : Type} (w? : Option Width) (body : X64ElabM α) : X64ElabM (α × Expr) := do
  let w ← (toExpr <$> w?).getDM (mkFreshExprMVar (toTypeExpr Width))
  let (res, {operandWidth, ..}) ← body.run {operandWidth := w}
  pure (res, operandWidth)

/-- Elaborate a memory operand: the widths its registers report make up the address width of the
    instruction, not its operation width. x86 instructions take at most one memory operand. -/
def computingAddrWidth {α : Type} (body : X64ElabM α) : X64ElabM α := do
  let (res, w) ← withOperandWidth none body
  if (← get).addressWidth?.isSome then throwError "can't have two memory operands"
  modify ({ · with addressWidth? := some w })
  pure res

/-- Elaborate the source operand of an unsuffixed widening move (`movsx`/`movzx`) in its own operation
    width, which must be narrower than the instruction's; checked once both are known. Returns the
    source width. -/
def withOperandWidthUnderCurrent {α : Type} (body : X64ElabM α) : X64ElabM (α × Expr) := do
  let (res, wSrc) ← withOperandWidth none body
  checkUnder wSrc
  pure (res, wSrc)
where
  checkUnder (wSrc) : X64ElabM Unit := do
    let wDst ← instantiateMVars (← getOperandWidth)
    if let (some s, some d) := (evalWidth? wSrc, evalWidth? wDst) then
      unless s.bits < d.bits do throwError "source width {s} must be narrower than destination width {d}"

/-- Elaborate a regular instruction via `body` and build `Instr.regular` from the resulting operation
    and widths. The operation width may be fixed upfront via `width?`; otherwise it must be determined
    by the operands, unless `ifUndetermined` provides a default (`push`/`pop` default to 64 bits). -/
def mkRegularInstr (body : X64ElabM Expr) (width? : Option Width := none)
    (ifUndetermined : Option Width := none) : TermElabM Expr :=
  X64ElabM.run' (width? := width?) do
    let op ← body
    let w ← instantiateMVars (← getOperandWidth)
    if w.isMVar then
      let d ← ifUndetermined.getDM <| throwError "could not infer operand width"
      w.mvarId!.assign (toExpr d)
    let aw := (← get).addressWidth?.getD (toExpr Width.W64)
    instantiateMVars (mkApp3 (mkConst ``Instr.regular) aw w op)

/-- Elaborate an AVX instruction via `body` and build `Instr.avx` from the resulting operation and widths. -/
def mkAvxInstr (body : X64ElabM Expr) (width? : Option AvxWidth := none) : TermElabM Expr :=
  X64ElabM.run' (W := AvxWidth) (width? := width?) do
    let op ← body
    let w ← instantiateMVars (← getOperandWidth)
    if w.isMVar then throwError "could not infer operand width"
    let aw := (← get).addressWidth?.getD (toExpr Width.W64)
    instantiateMVars (mkApp3 (mkConst ``Instr.avx) aw w op)

/-- Elaborate the term `t` of an antiquotation at the type `ty` expected by its position. Elaboration is
    forced to finish here (`withSynthesize`) because the instruction inspects the result right away: the
    unification of `ty` against `t`'s type is what determines the operation width, and `mkRegularInstr`
    rejects a width that is still a metavariable. A postponed `t` would leave a placeholder of type `ty`
    behind, with the width undetermined. A type mismatch aborts the instruction instead of being recovered
    as `sorry`. -/
def elabAntiquot (t : Term) (ty : Expr) : TermElabM Expr :=
  withoutErrToSorry <| withSynthesize <| elabTermEnsuringType t ty

-- ============================================================================
-- Constant Expression Elaboration
-- ============================================================================

/-- Elaborate an `x64_ident` syntax node into an `Expr` of type `Label`. -/
def elabIdent (stx : TSyntax `x64_ident) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_ident| ❰ $t ❱) => elabAntiquot t (mkConst ``Label)
  | _ => return toExpr (← getAsmIdent stx)

def elabConstExprIdent (id : TSyntax `x64_ident) : TermElabM Expr :=
  return (mkApp (mkConst ``ConstExpr.label) <| ← elabIdent id)

/-- Elaborate an `x64_const` syntax node into an `Expr` of type `ConstExpr`. -/
def elabConstExpr (stx : TSyntax `x64_const) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_const| ❰ $t ❱) => elabAntiquot t (mkConst ``ConstExpr)
  | `(x64_const| +$n:num)
  | `(x64_const| $n:num) =>
    let i ← Int64.ofNatNoOverflow (getAsmNat n)
    pure (toExpr (ConstExpr.int64 i))
  | `(x64_const| -$n:num) =>
    let i ← Int64.ofIntNoOverflow (-(Int.ofNat (getAsmNat n)))
    pure (toExpr (ConstExpr.int64 i))
  | `(x64_const| $id:x64_ident + $n:num) =>
    let s ← elabConstExprIdent id
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    pure (mkApp2 (mkConst ``ConstExpr.add) s (toExpr (ConstExpr.int64 i)))
  | `(x64_const| $id:x64_ident - $n:num) =>
    let s ← elabConstExprIdent id
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    pure (mkApp2 (mkConst ``ConstExpr.sub) s (toExpr (ConstExpr.int64 i)))
  | `(x64_const| $a:x64_ident - $b:x64_ident) =>
    pure (mkApp2 (mkConst ``ConstExpr.sub) (← elabConstExprIdent a) (← elabConstExprIdent b))
  | `(x64_const| $id:x64_ident) =>
    elabConstExprIdent id
  | _ => throwError "invalid constant expression"

/-- The constant of an `x64_imm` (`$const`). -/
def getImmConst (stx : TSyntax `x64_imm) : TermElabM (TSyntax `x64_const) := withRef stx do
  match stx with
  | ⟨.node _ _ #[.atom _ "$", c]⟩ => pure ⟨c⟩
  | _ => throwError "invalid immediate operand"

/-- Extract the symbol name of a `$sym` immediate, which Lean parses as an antiquotation node. -/
def getAntiquotSym (stx : Syntax) : TermElabM String := withRef stx do
  unless stx.isAntiquot do throwError "invalid operand"
  let name := stx.getAntiquotTerm.getId
  if name.isAnonymous then throwError "invalid operand"
  pure name.toString

/-- Elaborate an `x64_imm` (`$const` or `$sym` antiquotation) into an `Expr` of type `ConstExpr`. -/
def elabImm (stx : TSyntax `x64_imm) : TermElabM Expr := withRef stx do
  if stx.raw.isAntiquot then
    return toExpr (ConstExpr.label (← getAntiquotSym stx.raw))
  else
    elabConstExpr (← getImmConst stx)

-- ============================================================================
-- Register Evaluation & Elaboration
-- ============================================================================

/-- Evaluate an `x64_reg` syntax node into a general-purpose register and its width. -/
def evalReg (stx : TSyntax `x64_reg) : TermElabM ((w : Width) × Reg w) := withRef stx do
  let `(x64_reg| %$r:x64_reg_name) := stx
    | throwError "expected general-purpose register"
  let (stem, sfx) ← splitSuffixed r
  let legacy64 : String → Option Reg64
    | "ax" | "a" => some .rax | "bx" | "b" => some .rbx
    | "cx" | "c" => some .rcx | "dx" | "d" => some .rdx
    | "si"       => some .rsi | "di"       => some .rdi
    | "sp"       => some .rsp | "bp"       => some .rbp
    | _          => none
  let ext64 : String → Option Reg64
    | "r8"  => some .r8  | "r9"  => some .r9  | "r10" => some .r10 | "r11" => some .r11
    | "r12" => some .r12 | "r13" => some .r13 | "r14" => some .r14 | "r15" => some .r15
    | _     => none
  match stem, sfx with
  -- 64-bit legacy registers (`%rax`..`%rbp`)
  | "r", s =>
    let some reg := legacy64 s | throwError "invalid 64-bit register"
    pure ⟨.W64, .low reg .W64⟩
  -- 32-bit legacy registers (`%eax`..`%ebp`)
  | "e", s =>
    let some reg := legacy64 s | throwError "invalid 32-bit register"
    pure ⟨.W32, .low reg .W32⟩
  -- 8-bit high byte registers (`%ah`, `%bh`, `%ch`, `%dh`)
  | "a", "h" => pure ⟨.W8, .ah⟩
  | "b", "h" => pure ⟨.W8, .bh⟩
  | "c", "h" => pure ⟨.W8, .ch⟩
  | "d", "h" => pure ⟨.W8, .dh⟩
  -- 16-bit accumulator/base/counter/data registers (`%ax`, `%bx`, `%cx`, `%dx`)
  | s, "x" =>
    let some reg := legacy64 s | throwError "invalid 16-bit register"
    pure ⟨.W16, .low reg .W16⟩
  -- 8-bit low legacy registers (`%al`..`%dl`, `%sil`..`%bpl`)
  | s, "l" =>
    let some reg := legacy64 s | throwError "invalid 8-bit register"
    pure ⟨.W8, .low reg .W8⟩
  -- Unsuffixed registers: 64-bit extended (`%r8`..`%r15`) or 16-bit index/pointer (`%si`..`%bp`)
  | s, "" =>
    if let some reg := ext64 s then pure ⟨.W64, .low reg .W64⟩
    else if let some reg := legacy64 s then pure ⟨.W16, .low reg .W16⟩
    else throwError "invalid register"
  -- 32-bit extended registers (`%r8d`..`%r15d`)
  | s, "d" =>
    let some reg := ext64 s | throwError "invalid 32-bit extended register"
    pure ⟨.W32, .low reg .W32⟩
  -- 16-bit extended registers (`%r8w`..`%r15w`)
  | s, "w" =>
    let some reg := ext64 s | throwError "invalid 16-bit extended register"
    pure ⟨.W16, .low reg .W16⟩
  -- 8-bit extended registers (`%r8b`..`%r15b`)
  | s, "b" =>
    let some reg := ext64 s | throwError "invalid 8-bit extended register"
    pure ⟨.W8, .low reg .W8⟩
  | _, _ => throwError "expected general-purpose register"

/-- Elaborate an `x64_reg` into an `Expr` of type `Reg w`, where `w` is the operation width of the
    instruction: a concrete register determines it, an antiquotation `%❰t❱` is elaborated at it. -/
def elabReg (stx : TSyntax `x64_reg) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg| %❰ $t ❱) =>
    elabAntiquot t (← mkAppWidth (mkConst ``Reg))
  | _ =>
    let ⟨w, reg⟩ ← evalReg stx
    setOperandWidth (toExpr w)
    pure (toExpr reg)

/-- Evaluate an `x64_avx_reg` syntax node into an AVX vector register and its width. -/
def evalAvxReg (stx : TSyntax `x64_avx_reg) : TermElabM ((w : AvxWidth) × AvxReg w) := withRef stx do
  let `(x64_avx_reg| %$r:x64_avx_reg_name) := stx
    | throwError "expected AVX register"
  let (stem, sfx) ← splitSuffixed r
  let mm ← match sfx with
    | "0"  => pure RegMm.mm0  | "1"  => pure RegMm.mm1  | "2"  => pure RegMm.mm2  | "3"  => pure RegMm.mm3
    | "4"  => pure RegMm.mm4  | "5"  => pure RegMm.mm5  | "6"  => pure RegMm.mm6  | "7"  => pure RegMm.mm7
    | "8"  => pure RegMm.mm8  | "9"  => pure RegMm.mm9  | "10" => pure RegMm.mm10 | "11" => pure RegMm.mm11
    | "12" => pure RegMm.mm12 | "13" => pure RegMm.mm13 | "14" => pure RegMm.mm14 | "15" => pure RegMm.mm15
    | "16" => pure RegMm.mm16 | "17" => pure RegMm.mm17 | "18" => pure RegMm.mm18 | "19" => pure RegMm.mm19
    | "20" => pure RegMm.mm20 | "21" => pure RegMm.mm21 | "22" => pure RegMm.mm22 | "23" => pure RegMm.mm23
    | "24" => pure RegMm.mm24 | "25" => pure RegMm.mm25 | "26" => pure RegMm.mm26 | "27" => pure RegMm.mm27
    | "28" => pure RegMm.mm28 | "29" => pure RegMm.mm29 | "30" => pure RegMm.mm30 | "31" => pure RegMm.mm31
    | _    => throwError "invalid AVX register index '{sfx}'"
  match stem with
  | "xmm" => pure ⟨.W128, .xmm mm⟩
  | "ymm" => pure ⟨.W256, .ymm mm⟩
  | "zmm" => pure ⟨.W512, .zmm mm⟩
  | _     => throwError "invalid AVX register prefix '{stem}'"

/-- Elaborate an `x64_avx_reg` into an `Expr` of type `AvxReg w`, where `w` is the operation width of the
    instruction. -/
def elabAvxReg (stx : TSyntax `x64_avx_reg) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_reg| %❰ $t ❱) =>
    elabAntiquot t (← mkAppWidth (mkConst ``AvxReg))
  | _ =>
    let ⟨w, reg⟩ ← evalAvxReg stx
    setOperandWidth (toExpr w)
    pure (toExpr reg)

/-- Evaluate a low register for memory addressing (rejecting `%ah`/`%bh`/`%ch`/`%dh`). -/
def evalLowReg (stx : TSyntax `x64_reg) : TermElabM (Width × Reg64) := withRef stx do
  let ⟨w, r⟩ ← evalReg stx
  match r with
  | .low r64 _ => pure (w, r64)
  | _ => throwError "high byte register cannot be used for an addrexpr"

/-- Elaborate a low register for memory addressing into an `Expr` of type `Reg64`, reporting its width
    (the address width, see `computingAddrWidth`); an antiquotation `%❰t❱` is elaborated at `Reg64` and
    denotes a 64-bit address. -/
def elabLowReg (stx : TSyntax `x64_reg) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg| %❰ $t ❱) =>
    setOperandWidth (toExpr Width.W64)
    elabAntiquot t (mkConst ``Reg64)
  | _ =>
    let (w, r) ← evalLowReg stx
    setOperandWidth (toExpr w)
    pure (toExpr r)

/-- Elaborate a base register for memory addressing (`%rip` or a low GPR) into an `Expr` of type
    `RegOrRip`. -/
def elabRegOrRip (stx : TSyntax `x64_reg_or_rip) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg_or_rip| %rip) =>
    setOperandWidth (toExpr Width.W64)
    pure (toExpr RegOrRip.rip)
  | `(x64_reg_or_rip| $r:x64_reg) =>
    return mkApp (mkConst ``RegOrRip.reg) (← elabLowReg r)
  | _ => throwError "expected memory base register"

-- ============================================================================
-- Memory & General Operand Elaboration
-- ============================================================================

/-- Evaluate a numeric memory index scale (`1`, `2`, `4`, or `8`) into its corresponding `Width`. -/
def evalScale (stx : TSyntax `num) : X64ElabM Width := withRef stx do
  match getAsmNat stx with
  | 1 => pure .W8
  | 2 => pure .W16
  | 4 => pure .W32
  | 8 => pure .W64
  | s => throwError "invalid scale {s}, must be 1, 2, 4, or 8"

/-- Elaborate an `x64_mem` syntax node into an `Expr` of type `AddrExpr`, recording the instruction's
    address width. -/
def elabMem (stx : TSyntax `x64_mem) : X64ElabM Expr := withRef stx <| computingAddrWidth do
  match stx with
  | `(x64_mem| $[$disp?:x64_const]?($baseStx:x64_reg_or_rip $[, $idxStx?:x64_reg $[, $scStx??:num]?]?)) =>
    let base ← elabRegOrRip baseStx
    let disp ← match disp? with
      | some disp =>
        let disp ← elabConstExpr disp
        if base.isConstOf ``RegOrRip.rip && !disp.isAppOfArity ``ConstExpr.int64 1 then
          pure <| mkApp2 (mkConst ``ConstExpr.sub) disp (mkConst ``ConstExpr.after_current_instruction)
        else pure disp
      | none => pure <| toExpr (ConstExpr.int64 0)
    let scale ← (evalScale <$> scStx??.join).getD (pure .W8)
    let idx? ← idxStx?.mapM fun idx => do
        let idx ← elabLowReg idx
        pure (mkApp2 (mkConst ``AddrIndex.mk) idx (toExpr scale))
    mkAddrExpr disp (some base) idx?
  | `(x64_mem| $[$disp?:x64_const]?(, $idxStx:x64_reg $[, $scStx?:num]?)) =>
    let disp ← (elabConstExpr <$> disp?).getD (pure <| toExpr (ConstExpr.int64 0))
    let scale ← (evalScale <$> scStx?).getD (pure .W8)
    let idx ← elabLowReg idxStx
    mkAddrExpr disp none (some (mkApp2 (mkConst ``AddrIndex.mk) idx (toExpr scale)))
  | `(x64_mem| $disp:x64_const) =>
    setOperandWidth (toExpr Width.W64)
    let d ← elabConstExpr disp
    mkAddrExpr d
  | _ => throwError "invalid memory operand"
where
  /-- `AddrExpr.mk base? idx? disp`, with `base? : Option RegOrRip` and `idx? : Option AddrIndex`. -/
  mkAddrExpr (disp : Expr) (base? : Option Expr := none) (idx? : Option Expr := none) : Id Expr :=
    let optionify (ty : Name) : Option Expr → Expr
      | some e => mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ty) e
      | none => mkApp (Lean.mkConst ``Option.none [0]) (Lean.mkConst ty)
    return mkApp3 (Lean.mkConst ``AddrExpr.mk) (optionify ``RegOrRip base?) (optionify ``AddrIndex idx?) disp

/-- Elaborate an `x64_reg_or_mem` into an `Expr` of type `RegOrMem w`. -/
def elabRegOrMem (stx : TSyntax `x64_reg_or_mem) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg_or_mem| $r:x64_reg) => mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg r]
  | `(x64_reg_or_mem| $m:x64_mem) => mkAppWidth (mkConst ``RegOrMem.mem) #[← elabMem m]
  | _ => throwError "expected register or memory operand"

/-- Elaborate an `x64_operand` in a position that admits no immediate (a destination) into an `Expr` of
    type `RegOrMem w`. -/
def elabRegOrMemOperand (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_operand| $rm:x64_reg_or_mem) => elabRegOrMem rm
  | `(x64_operand| ❰ $t ❱) => elabAntiquot t (← mkAppWidth (mkConst ``RegOrMem))
  | _ => throwError "expected register or memory operand, got $"

/-- Elaborate an `x64_operand` into an `Expr` of type `Operand w`. -/
def elabOperand (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  let imm (ce : Expr) : X64ElabM Expr := mkAppWidth (mkConst ``Operand.imm) #[ce]
  if stx.raw.isAntiquot then
    imm (toExpr (ConstExpr.label (← getAntiquotSym stx.raw)))
  else match stx with
  | `(x64_operand| $rm:x64_reg_or_mem) => mkAppWidth (mkConst ``Operand.regOrMem) #[← elabRegOrMem rm]
  | `(x64_operand| $i:x64_imm) => imm (← elabImm i)
  | `(x64_operand| ❰ $t ❱) => elabAntiquot t (← mkAppWidth (mkConst ``Operand))
  -- `$sym ± n` / `$sym - b`: the left operand is the `$sym` antiquotation node (see the grammar).
  | `(x64_operand| $sym:x64_operand + $n:num) =>
    let s ← getAntiquotSym sym.raw
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    imm (toExpr (ConstExpr.add (.label s) (.int64 i)))
  | `(x64_operand| $sym:x64_operand - $n:num) =>
    let s ← getAntiquotSym sym.raw
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    imm (toExpr (ConstExpr.sub (.label s) (.int64 i)))
  | `(x64_operand| $sym:x64_operand - $b:x64_ident) =>
    let s := toExpr (ConstExpr.label (← getAntiquotSym sym.raw))
    imm (mkApp2 (mkConst ``ConstExpr.sub) s (← elabConstExprIdent b))
  | _ => throwError "invalid operand"

/-- Elaborate an `x64_avx_operand` into an `Expr` of type `AvxRegOrMem w`. -/
def elabAvxRegOrMem (stx : TSyntax `x64_avx_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_operand| $r:x64_avx_reg) => mkAppWidth (mkConst ``AvxRegOrMem.avx) #[← elabAvxReg r]
  | `(x64_avx_operand| $m:x64_mem) => mkAppWidth (mkConst ``AvxRegOrMem.mem) #[← elabMem m]
  | `(x64_avx_operand| ❰ $t ❱) => elabAntiquot t (← mkAppWidth (mkConst ``AvxRegOrMem))
  | _ => throwError "expected AVX register or memory operand"

/-- Elaborate a relative branch target (`RelRegOrMem`) from an `x64_operand`. -/
def elabRelTarget (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_operand| $r:x64_reg) =>
    let (reg, w) ← withOperandWidth none (elabReg r)
    unless ← isDefEq w (toExpr Width.W64) do
      throwError "expected a 64-bit register in relative addressing position"
    pure (mkApp (mkConst ``RelRegOrMem.reg) reg)
  | `(x64_operand| $id:x64_ident) =>
    let lbl ← elabIdent id
    pure <| mkApp (mkConst ``RelRegOrMem.rel) <|
      mkApp2 (mkConst ``ConstExpr.sub) (mkApp (mkConst ``ConstExpr.label) lbl) (mkConst ``ConstExpr.after_current_instruction)
  | `(x64_operand| $_:x64_const) =>
    -- Labels are handled above.
    throwError "absolute branch targets are not supported"
  | `(x64_operand| $m:x64_mem) =>
    return mkApp (mkConst ``RelRegOrMem.mem) (← elabMem m)
  | `(x64_operand| ❰ $t ❱) =>
    elabAntiquot t (mkConst ``RelRegOrMem)
  | _ => throwError "invalid branch target operand"

/-- Elaborate an `x64_shift_count` (`$imm` or `%cl`) into an `Expr` of type `ShiftCountExpr`. -/
def elabShiftCount (stx : TSyntax `x64_shift_count) : TermElabM Expr := withRef stx do
  if stx.raw.isAntiquot then
    let s ← getAntiquotSym stx.raw
    pure (toExpr (ShiftCountExpr.imm8 (.label s)))
  else match stx with
  | `(x64_shift_count| %cl) => pure (toExpr ShiftCountExpr.cl)
  | `(x64_shift_count| $imm:x64_imm) =>
    return mkApp (mkConst ``ShiftCountExpr.imm8) (← elabImm imm)
  | _ => throwError "expected immediate or %cl shift count"

/-- Elaborate an `x64_avx_shift_count` (`$imm`, or an xmm register or memory) into an `Expr` of type
    `AvxShiftCount`. -/
def elabAvxShiftCount (stx : TSyntax `x64_avx_shift_count) : X64ElabM Expr := withRef stx do
  if stx.raw.isAntiquot then
    let s ← getAntiquotSym stx.raw
    pure (toExpr (AvxShiftCount.imm8 (.label s)))
  else match stx with
  | `(x64_avx_shift_count| $imm:x64_imm) =>
    return mkApp (mkConst ``AvxShiftCount.imm8) (← elabImm imm)
  | `(x64_avx_shift_count| $o:x64_avx_operand) =>
    return mkApp (mkConst ``AvxShiftCount.regOrMem) (← withAvxOperandWidth .W128 (elabAvxRegOrMem o))
  | _ => throwError "expected immediate, xmm register or memory shift count"

/-- Elaborate an immediate `x64_operand` (`$imm`, `$sym`, `$sym ± n`) into an `Expr` of type `ConstExpr`. -/
def elabImmOperand (stx : TSyntax `x64_operand) : TermElabM Expr := withRef stx do
  if stx.raw.isAntiquot then
    return toExpr (ConstExpr.label (← getAntiquotSym stx.raw))
  else match stx with
  | `(x64_operand| $i:x64_imm) => elabImm i
  | `(x64_operand| $sym:x64_operand + $n:num) =>
    let s ← getAntiquotSym sym.raw
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    return toExpr (ConstExpr.add (.label s) (.int64 i))
  | `(x64_operand| $sym:x64_operand - $n:num) =>
    let s ← getAntiquotSym sym.raw
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    return toExpr (ConstExpr.sub (.label s) (.int64 i))
  | `(x64_operand| $sym:x64_operand - $b:x64_ident) =>
    let s := toExpr (ConstExpr.label (← getAntiquotSym sym.raw))
    return mkApp2 (mkConst ``ConstExpr.sub) s (← elabConstExprIdent b)
  | _ => throwError "expected immediate operand"

/-- Elaborate an `x64_operand` that must be a register. -/
def elabRegOperand (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_operand| $r:x64_reg) => elabReg r
  | _ => throwError "expected register operand"

/-- Elaborate an `x64_operand` that must be a memory operand. -/
def elabMemOperand (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_operand| $m:x64_mem) => elabMem m
  | _ => throwError "expected memory operand"

private def regAsRm (r : Expr) : X64ElabM Expr :=
  mkAppWidth (mkConst ``RegOrMem.reg) #[r]

-- ============================================================================
-- Mnemonic Suffixes & Constructors
-- ============================================================================

/-- Evaluate the operand-width suffix of a mnemonic (`""`, `"b"`, `"w"`, `"l"`, `"q"`). -/
def evalWidthSuffix : String → TermElabM (Option Width)
  | ""  => return none
  | "b" => return some .W8
  | "w" => return some .W16
  | "l" => return some .W32
  | "q" => return some .W64
  | sfx => throwError "invalid operand width suffix '{sfx}'"

/-- Split a width-suffixed mnemonic into its `(stem, width?)` pair. -/
def splitWidthSuffixed (stx : Syntax) : TermElabM (String × Option Width) := withRef stx do
  let (stem, sfx) ← splitSuffixed stx
  return (stem, ← evalWidthSuffix sfx)

/-- Evaluate the `(srcWidth, dstWidth)` suffix of an extending move (`movs*`, `movz*`). -/
def evalExtWidthSuffix : String → TermElabM (Width × Width)
  | "bw"        => return (.W8,  .W16)
  | "bl"        => return (.W8,  .W32)
  | "bq"        => return (.W8,  .W64)
  | "wl"        => return (.W16, .W32)
  | "wq"        => return (.W16, .W64)
  | "lq" | "xd" => return (.W32, .W64)
  | sfx         => throwError "invalid extension width suffix '{sfx}'"

/-- Evaluate the condition code of a `CondCode` suffix string (`o`, `no`, `z`, `e`, ...). -/
def evalCondCode? : String → Option CondCode
  | "o"                 => some .o
  | "no"                => some .no
  | "z"  | "e"          => some .z
  | "nz" | "ne"         => some .nz
  | "b"  | "c"  | "nae" => some .b
  | "ae" | "nc" | "nb"  => some .ae
  | "a"  | "nbe"        => some .a
  | "be" | "na"         => some .be
  | "s"                 => some .s
  | "ns"                => some .ns
  | "p"  | "pe"         => some .p
  | "np" | "po"         => some .np
  | "l"  | "nge"        => some .l
  | "ge" | "nl"         => some .ge
  | "le" | "ng"         => some .le
  | "g"  | "nle"        => some .g
  | _                   => none

def evalCondCode (sfx : String) : TermElabM CondCode :=
  (evalCondCode? sfx).getDM <| throwError "invalid condition code '{sfx}'"

/-- Evaluate the condition-code and optional width suffix of a `cmov<cc>{w,l,q}` mnemonic. -/
def evalCmovSuffix (sfx : String) : TermElabM (CondCode × Option Width) := do
  if let some cc := evalCondCode? sfx then return (cc, none)
  return (← evalCondCode (sfx.dropEnd 1).toString, ← evalWidthSuffix (sfx.takeEnd 1).toString)

/-- Evaluate a lane or unpack width suffix (`b`/`bw`, `w`/`wd`, `d`/`dq`, `q`/`qdq`). -/
def evalLaneSuffix : String → TermElabM Width
  | "b" | "bw"  => return .W8
  | "w" | "wd"  => return .W16
  | "d" | "dq"  => return .W32
  | "q" | "qdq" => return .W64
  | sfx         => throwError "invalid lane width suffix '{sfx}'"

/-- Split a lane-suffixed packed mnemonic into its `(stem, laneWidth)` pair. -/
def splitLaneSuffixed (stx : Syntax) : TermElabM (String × Width) := withRef stx do
  let (stem, sfx) ← splitSuffixed stx
  return (stem, ← evalLaneSuffix sfx)

private def mkLaneOp (c : Name) (sfx : String) : X64ElabM Expr := do
  mkAppWidth (mkConst c) #[toExpr (← evalLaneSuffix sfx)]

private def lookupOp (kind stem : String) (tbl : String → Option Name) : TermElabM Expr :=
  (mkConst <$> tbl stem).getDM <| throwError "invalid {kind} mnemonic '{stem}'"

/-- The `AvxOperation` constructor (applied to the vector width and any lane width) of an `x64_avx_op`. -/
def elabAvxOp (stx : TSyntax `x64_avx_op) : X64ElabM Expr := withRef stx do
  let plain (c : Name) := mkAppWidth (mkConst c)
  let xmm (c : Name) := do mkAppWidth (← mkXmmOp c)
  match stx with
  | `(x64_avx_op| movdqu)     => plain ``AvxOperation.movdqu
  | `(x64_avx_op| movdqa)     => plain ``AvxOperation.movdqa
  | `(x64_avx_op| pshufb)     => plain ``AvxOperation.pshufb
  | `(x64_avx_op| pand)       => plain ``AvxOperation.pand
  | `(x64_avx_op| pandn)      => plain ``AvxOperation.pandn
  | `(x64_avx_op| por)        => plain ``AvxOperation.por
  | `(x64_avx_op| pxor)       => plain ``AvxOperation.pxor
  | `(x64_avx_op| sha256rnds2) => xmm ``AvxOperation.sha256rnds2
  | `(x64_avx_op| sha256msg1)  => xmm ``AvxOperation.sha256msg1
  | `(x64_avx_op| sha256msg2)  => xmm ``AvxOperation.sha256msg2
  | _ =>
    match ← splitSuffixed stx with
    | ("movu",    "ps") => plain ``AvxOperation.movups
    | ("vmovu",   "ps") => plain ``AvxOperation.vmovups
    | ("mova",    "ps") => plain ``AvxOperation.movaps
    | ("vmova",   "ps") => plain ``AvxOperation.vmovaps
    | ("add",     "ps") => plain ``AvxOperation.addps
    | ("sub",     "ps") => plain ``AvxOperation.subps
    | ("vmovdqa", "32") => plain ``AvxOperation.vmovdqa32
    | ("vmovdqa", "") | ("vmovdqa", "64") => plain ``AvxOperation.vmovdqa
    | ("vmovdqu", "32") => plain ``AvxOperation.vmovdqu32
    | ("vmovdqu", "") | ("vmovdqu", "8") | ("vmovdqu", "16") | ("vmovdqu", "64") => plain ``AvxOperation.vmovdqu
    | ("padd",    sfx) => mkLaneOp ``AvxOperation.padd sfx
    | ("punpckl", sfx) => mkLaneOp ``AvxOperation.punpckl sfx
    | ("punpckh", sfx) => mkLaneOp ``AvxOperation.punpckh sfx
    | _ => throwError "invalid AVX mnemonic"

/-- The `AvxOperation` constructor (applied to the vector width and any lane width) of an `x64_avx3_op`. -/
def elabAvx3Op (stx : TSyntax `x64_avx3_op) : X64ElabM Expr := withRef stx do
  let plain (c : Name) := mkAppWidth (mkConst c)
  match stx with
  | `(x64_avx3_op| vpshufb) => plain ``AvxOperation.vpshufb
  | `(x64_avx3_op| vpand)   => plain ``AvxOperation.vpand
  | `(x64_avx3_op| vpandn)  => plain ``AvxOperation.vpandn
  | `(x64_avx3_op| vpor)    => plain ``AvxOperation.vpor
  | `(x64_avx3_op| vpxor)   => plain ``AvxOperation.vpxor
  | _ =>
    match ← splitSuffixed stx with
    | ("vpadd",    sfx) => mkLaneOp ``AvxOperation.vpadd sfx
    | ("vpermi2",  sfx) => mkLaneOp ``AvxOperation.vpermi2 sfx
    | ("vpunpckl", sfx) => mkLaneOp ``AvxOperation.vpunpckl sfx
    | ("vpunpckh", sfx) => mkLaneOp ``AvxOperation.vpunpckh sfx
    | _ => throwError "invalid AVX 3-operand mnemonic"

/-- The `AvxOperation` constructor (applied to the vector width and any lane width) of an `x64_avx_imm_op`. -/
def elabAvxImmOp (stx : TSyntax `x64_avx_imm_op) : X64ElabM Expr := withRef stx do
  let plain (c : Name) := mkAppWidth (mkConst c)
  match stx with
  | `(x64_avx_imm_op| pshufd)  => plain ``AvxOperation.pshufd
  | `(x64_avx_imm_op| palignr) => plain ``AvxOperation.palignr
  | `(x64_avx_imm_op| pblendw) => plain ``AvxOperation.pblendw
  | _ =>
    match ← splitSuffixed stx with
    | ("vpror", sfx) => mkLaneOp ``AvxOperation.vpror sfx
    | _ => throwError "invalid AVX immediate mnemonic"

/-- Elaborate the destination and the two sources of a 3-operand `AvxOperation` into `#[dst, src1, src2]`.
    In a mixed-width instruction the second source has width `src2Width?`. -/
def elabAvx3Operands (src2 src1 dst : TSyntax `x64_avx_operand)
    (src2Width? : Option AvxWidth := none) : X64ElabM (Array Expr) := do
  let src2 ← match src2Width? with
    | some w => withAvxOperandWidth w (elabAvxRegOrMem src2)
    | none => elabAvxRegOrMem src2
  let src1 ← elabAvxRegOrMem src1
  let dst ← elabAvxRegOrMem dst
  return #[dst, src1, src2]

/-- The scalar transfer width of `vmovd` (`.W32`) or `vmovq` (`.W64`). -/
def evalVmovGpWidth (stx : TSyntax `x64_vmov_gp_op) : TermElabM Width := withRef stx do
  match stx with
  | `(x64_vmov_gp_op| vmovd) => pure .W32
  | `(x64_vmov_gp_op| vmovq) => pure .W64
  | _                        => throwError "invalid VEX scalar move mnemonic"

-- ============================================================================
-- Instruction Elaboration
-- ============================================================================

/-- Elaborate an `x64_instr` syntax node into a `Lean.Expr` of type `Instr`. Each arm extracts any
    mnemonic stem and width suffix upfront (passing the width to `mkRegularInstr`), so that each
    mnemonic is split at most once and any operand disagreeing with the suffix is reported against it. -/
def elabInstr (stx : TSyntax `x64_instr) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_instr| $op:x64_nullary_op) =>
    match op with
    | `(x64_nullary_op| ret) | `(x64_nullary_op| retq) => mkClosedInstr .ret
    | `(x64_nullary_op| cld)        => mkClosedInstr .cld
    | `(x64_nullary_op| std)        => mkClosedInstr .std
    | `(x64_nullary_op| nop)        => mkClosedInstr .nop
    | `(x64_nullary_op| vzeroupper) => pure (toExpr (Instr.avx .W64 .W128 .vzeroupper))
    | _ => throwErrorAt op "invalid nullary instruction mnemonic"
  | `(x64_instr| $op:x64_unary_op $arg:x64_operand) => elabUnaryInstr op arg
  | `(x64_instr| $_op:x64_nop_op $_arg:x64_reg_or_mem) => mkClosedInstr .nop
  | `(x64_instr| $op:x64_bin_op $src:x64_operand, $dst:x64_operand) => elabBinInstr op src dst
  | `(x64_instr| $op:x64_tern_op $op1:x64_operand, $op2:x64_operand, $dst:x64_reg) => elabTernInstr op op1 op2 dst
  | `(x64_instr| $op:x64_shift_op $dst:x64_operand) => elabShiftInstr op none dst
  | `(x64_instr| $op:x64_shift_op $cnt:x64_shift_count, $dst:x64_operand) => elabShiftInstr op (some cnt) dst
  | `(x64_instr| $op:x64_shd_op $cnt:x64_shift_count, $src:x64_reg, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← lookupOp "double-precision shift" stem fun
        | "shld" => some ``Operation.shld | "shrd" => some ``Operation.shrd | _ => none
      let cnt ← elabShiftCount cnt
      let src ← elabReg src
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, src, cnt]
  | `(x64_instr| $op:x64_string_op) => elabStringInstr op false .W64
  | `(x64_instr| rep $op:x64_string_op) => elabStringInstr op true .W64
  | `(x64_instr| addr32 $op:x64_string_op) => elabStringInstr op false .W32
  | `(x64_instr| addr32 rep $op:x64_string_op) => elabStringInstr op true .W32
  | `(x64_instr| $op:x64_branch_op $lbl:x64_ident) => elabBranchInstr op false lbl
  | `(x64_instr| addr32 $op:x64_branch_op $lbl:x64_ident) => elabBranchInstr op true lbl
  | `(x64_instr| $op:x64_avx_op $src:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← elabAvxOp op
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxRegOrMem dst
      pure (mkApp2 mk dst src)
  | `(x64_instr| $op:x64_avx3_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand) =>
    if op matches `(x64_avx3_op| sha256rnds2) then
      let `(x64_avx_operand| $r0:x64_avx_reg) := src2
        | throwErrorAt src2 "the implicit operand of sha256rnds2 is %xmm0"
      unless (← evalAvxReg r0) == ⟨.W128, .xmm .mm0⟩ do
        throwErrorAt r0 "the implicit operand of sha256rnds2 is %xmm0"
      mkAvxInstr do
        let mk ← mkXmmOp ``AvxOperation.sha256rnds2
        let src ← elabAvxRegOrMem src1
        let dst ← elabAvxRegOrMem dst
        mkAppWidth mk #[dst, src]
    else
      mkAvxInstr do
        let mk ← elabAvx3Op op
        pure (mkAppN mk (← elabAvx3Operands src2 src1 dst))
  | `(x64_instr| $op:x64_avx_imm_op $imm:x64_imm, $src:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← elabAvxImmOp op
      let imm ← elabImm imm
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxRegOrMem dst
      pure (mkApp3 mk dst src imm)
  | `(x64_instr| $op:x64_avx3_imm_op $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand) =>
    let (name, w?, src2W?) ← withRef op do match op with
      | `(x64_avx3_imm_op| vpternlogd)   => pure (``AvxOperation.vpternlogd,   none,       none)
      | `(x64_avx3_imm_op| vshufps)      => pure (``AvxOperation.vshufps,      none,       none)
      | `(x64_avx3_imm_op| vinserti64x4) => pure (``AvxOperation.vinserti64x4, some .W512, some .W256)
      | `(x64_avx3_imm_op| vperm2i128)   => pure (``AvxOperation.vperm2i128,   some .W256, none)
      | _ => throwError "invalid AVX 3-operand immediate mnemonic"
    mkAvxInstr (width? := w?) do
      let imm ← elabImm imm
      mkAppWidth (mkConst name) ((← elabAvx3Operands src2 src1 dst src2W?).push imm)
  | `(x64_instr| $op:x64_sse_shift_op $count:x64_avx_shift_count, $dst:x64_avx_operand) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let mk ← lookupOp "packed shift" stem fun
        | "psll" => some ``AvxOperation.psll | "psrl" => some ``AvxOperation.psrl | _ => none
      let count ← elabAvxShiftCount count
      let dst ← elabAvxRegOrMem dst
      mkAppWidth mk #[toExpr n, dst, count]
  | `(x64_instr| $op:x64_avx_shift_op $count:x64_avx_shift_count, $src:x64_avx_operand, $dst:x64_avx_operand) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let mk ← lookupOp "packed shift" stem fun
        | "vpsll" => some ``AvxOperation.vpsll | "vpsrl" => some ``AvxOperation.vpsrl | _ => none
      let count ← elabAvxShiftCount count
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxRegOrMem dst
      mkAppWidth mk #[toExpr n, dst, src, count]
  | `(x64_instr| $op:x64_vmov_gp_op $src:x64_avx_reg, $dst:x64_avx_reg) =>
    let n ← evalVmovGpWidth op
    if n != .W64 then throwErrorAt op "vmovd takes no two xmm operands"
    mkAvxInstr (width? := some .W128) do
      let src ← elabAvxReg src
      let dst ← elabAvxReg dst
      mkAppWidth (mkConst ``AvxOperation.vmovq) #[dst, src]
  | `(x64_instr| $op:x64_vmov_gp_op $src:x64_avx_reg, $dst:x64_operand) =>
    let n ← evalVmovGpWidth op
    mkAvxInstr (width? := some .W128) do
      let src ← elabAvxReg src
      let (dst, _) ← withOperandWidth (some n) (elabRegOrMemOperand dst)
      mkAppWidth (mkConst ``AvxOperation.vmovOut) #[toExpr n, dst, src]
  | `(x64_instr| $op:x64_vmov_gp_op $src:x64_operand, $dst:x64_avx_reg) =>
    let n ← evalVmovGpWidth op
    mkAvxInstr (width? := some .W128) do
      let (src, _) ← withOperandWidth (some n) (elabRegOrMemOperand src)
      let dst ← elabAvxReg dst
      mkAppWidth (mkConst ``AvxOperation.vmovIn) #[toExpr n, dst, src]
  | _ => throwError "invalid instruction syntax"
where
  elabUnaryInstr (op : TSyntax `x64_unary_op) (arg : TSyntax `x64_operand) : TermElabM Expr := do
    let (stem, sfx) ← splitSuffixed op
    match stem with
    | "set" =>
      let cc ← withRef op <| evalCondCode sfx
      mkRegularInstr (width? := some .W8) do
        mkAppWidth (mkConst ``Operation.setcc) #[toExpr cc, ← elabRegOrMemOperand arg]
    | "call" | "jmp" =>
      let c := if stem == "call" then ``Operation.call else ``Operation.jmp
      mkRegularInstr (width? := some .W64) do mkAppWidth (mkConst c) #[← elabRelTarget arg]
    | "prefetch" =>
      let hint : PrefetchLevel ← withRef op do match sfx with
        | "t0" => pure .t0 | "t1" => pure .t1 | "t2" => pure .t2 | "nta" => pure .nta
        | _ => throwError "invalid prefetch hint '{sfx}'"
      mkRegularInstr (width? := some .W64) do
        mkAppWidth (mkConst ``Operation.prefetch) #[toExpr hint, ← elabMemOperand arg]
    | _ =>
      let width? ← withRef op <| evalWidthSuffix sfx
      let ifUndet := if stem == "push" || stem == "pop" then some Width.W64 else none
      mkRegularInstr (width? := width?) (ifUndetermined := ifUndet) do
        match stem with
        | "push"  => mkAppWidth (mkConst ``Operation.push)  #[← elabOperand arg]
        | "bswap" => mkAppWidth (mkConst ``Operation.bswap) #[← elabRegOperand arg]
        | _ =>
          let mk ← lookupOp "unary instruction" stem fun
            | "mul" => some ``Operation.mul | "div" => some ``Operation.div | "idiv" => some ``Operation.idiv
            | "imul" => some ``Operation.imul1 | "neg" => some ``Operation.neg | "dec" => some ``Operation.dec
            | "inc" => some ``Operation.inc | "not" => some ``Operation.not | "pop" => some ``Operation.pop
            | _ => none
          mkAppWidth mk #[← elabRegOrMemOperand arg]
  elabBinInstr (op : TSyntax `x64_bin_op) (src dst : TSyntax `x64_operand) : TermElabM Expr := do
    match op with
    | `(x64_bin_op| movsx) | `(x64_bin_op| movzx) =>
      let c := if op matches `(x64_bin_op| movsx) then ``Operation.movsx else ``Operation.movzx
      mkRegularInstr do
        let dst ← regAsRm (← elabRegOperand dst)
        let (src, wSrc) ← withOperandWidthUnderCurrent do regAsRm (← elabRegOperand src)
        mkAppWidth (mkConst c) #[wSrc, dst, src]
    | _ =>
      let (stem, sfx) ← splitSuffixed op
      match stem with
      | "movs" | "movz" =>
        let (wSrc, wDst) ← withRef op <| evalExtWidthSuffix sfx
        let c := if stem == "movs" then ``Operation.movsx else ``Operation.movzx
        mkRegularInstr (width? := some wDst) do
          let dst ← regAsRm (← elabRegOperand dst)
          let (src, _) ← withOperandWidth (some wSrc) (elabRegOrMemOperand src)
          mkAppWidth (mkConst c) #[toExpr wSrc, dst, src]
      | "cmov" =>
        let (cc, width?) ← withRef op <| evalCmovSuffix sfx
        mkRegularInstr (width? := width?) do
          let src ← elabRegOrMemOperand src
          let dst ← elabRegOperand dst
          mkAppWidth (mkConst ``Operation.cmovcc) #[toExpr cc, dst, src]
      | _ =>
        let width? ← withRef op <| evalWidthSuffix sfx
        mkRegularInstr (width? := width?) do
          match stem with
          | "lea" =>
            let src ← elabMemOperand src
            let dst ← elabRegOperand dst
            mkAppWidth (mkConst ``Operation.lea) #[dst, src]
          | "xchg" =>
            if let `(x64_operand| $r1:x64_reg) := src then
              let s ← elabReg r1; let d ← elabRegOrMemOperand dst
              mkAppWidth (mkConst ``Operation.xchg) #[d, s]
            else if let `(x64_operand| $r2:x64_reg) := dst then
              let d ← elabRegOrMemOperand src; let s ← elabReg r2
              mkAppWidth (mkConst ``Operation.xchg) #[d, s]
            else throwError "expected at least one register operand for xchg"
          | "imul" =>
            let s ← elabOperand src; let d ← elabRegOrMemOperand dst
            let noDst ← mkNone (← mkAppWidth (mkConst ``RegOrMem))
            mkAppWidth (mkConst ``Operation.imul) #[noDst, d, s]
          | "adcx" | "adox" | "tzcnt" | "lzcnt" | "bsf" | "bsr" | "popcnt" =>
            let mk ← lookupOp "binary instruction" stem fun
              | "adcx" => some ``Operation.adcx | "adox" => some ``Operation.adox
              | "tzcnt" => some ``Operation.tzcnt | "lzcnt" => some ``Operation.lzcnt
              | "bsf" => some ``Operation.bsf | "bsr" => some ``Operation.bsr
              | "popcnt" => some ``Operation.popcnt | _ => none
            let s ← elabRegOrMemOperand src; let d ← elabRegOperand dst
            mkAppWidth mk #[d, s]
          | _ =>
            let mk ← lookupOp "binary instruction" stem fun
              | "add" => some ``Operation.add | "adc" => some ``Operation.adc
              | "sub" => some ``Operation.sub | "sbb" => some ``Operation.sbb
              | "mov" | "movabs" => some ``Operation.mov | "xor" => some ``Operation.xor
              | "and" => some ``Operation.and | "or" => some ``Operation.or
              | "cmp" => some ``Operation.cmp | "test" => some ``Operation.test
              | "bt" => some ``Operation.bt | "bts" => some ``Operation.bts
              | "btr" => some ``Operation.btr | "btc" => some ``Operation.btc | _ => none
            let s ← elabOperand src; let d ← elabRegOrMemOperand dst
            mkAppWidth mk #[d, s]
  elabTernInstr (op : TSyntax `x64_tern_op) (op1 op2 : TSyntax `x64_operand) (dst : TSyntax `x64_reg) :
      TermElabM Expr := do
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      match stem with
      | "imul" =>
        let a1 ← elabOperand op1; let a2 ← elabRegOrMemOperand op2
        let d ← mkSome (← mkAppWidth (mkConst ``RegOrMem)) (← regAsRm (← elabReg dst))
        mkAppWidth (mkConst ``Operation.imul) #[d, a2, a1]
      | "rorx" =>
        let a1 ← elabImmOperand op1; let a2 ← elabRegOrMemOperand op2; let d ← elabReg dst
        mkAppWidth (mkConst ``Operation.rorx) #[d, a2, a1]
      | "mulx" =>
        let a1 ← elabRegOrMemOperand op1; let a2 ← elabRegOperand op2; let d ← elabReg dst
        mkAppWidth (mkConst ``Operation.mulx) #[d, a2, a1]
      | _ =>
        let mk ← lookupOp "ternary instruction" stem fun
          | "shlx" => some ``Operation.shlx | "shrx" => some ``Operation.shrx
          | "sarx" => some ``Operation.sarx | _ => none
        let a1 ← elabRegOperand op1; let a2 ← elabRegOrMemOperand op2; let d ← elabReg dst
        mkAppWidth mk #[d, a2, a1]
  elabShiftInstr (op : TSyntax `x64_shift_op) (cnt? : Option (TSyntax `x64_shift_count))
      (dst : TSyntax `x64_operand) : TermElabM Expr := do
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← lookupOp "shift/rotate" stem fun
        | "shl" | "sal" => some ``Operation.shl | "shr" => some ``Operation.shr
        | "sar" => some ``Operation.sar | "rol" => some ``Operation.rol | "ror" => some ``Operation.ror
        | "rcl" => some ``Operation.rcl | "rcr" => some ``Operation.rcr | _ => none
      let cnt ← match cnt? with
        | some c => elabShiftCount c
        | none => pure (toExpr (ShiftCountExpr.imm8 (.int64 1)))
      mkAppWidth mk #[← elabRegOrMemOperand dst, cnt]
  elabBranchInstr (op : TSyntax `x64_branch_op) (addr32 : Bool) (lbl : TSyntax `x64_ident) :
      TermElabM Expr := do
    let mkAw aw body := pure (mkApp3 (mkConst ``Instr.regular) (toExpr aw) (toExpr Width.W64) body)
    let noAddr32 := do if addr32 then throwErrorAt op "addr32 is only supported on loop instructions"
    match op with
    | `(x64_branch_op| jrcxz) => noAddr32; mkAw .W64 (mkApp2 (mkConst ``Operation.jrcxz) (toExpr Width.W64) (← elabIdent lbl))
    | `(x64_branch_op| jecxz) => noAddr32; mkAw .W32 (mkApp2 (mkConst ``Operation.jrcxz) (toExpr Width.W64) (← elabIdent lbl))
    | `(x64_branch_op| jcxz)  => noAddr32; mkAw .W16 (mkApp2 (mkConst ``Operation.jrcxz) (toExpr Width.W64) (← elabIdent lbl))
    | _ =>
      let (stem, sfx) ← splitSuffixed op
      if stem == "j" then
        noAddr32
        let cc ← withRef op <| evalCondCode sfx
        mkAw .W64 (mkApp3 (mkConst ``Operation.jcc) (toExpr Width.W64) (toExpr cc) (← elabIdent lbl))
      else
        let aw ← match addr32, sfx with
          | true, "" | true, "q" => pure Width.W32
          | true, sfx => throwErrorAt op "cannot combine addr32 with '{sfx}' suffix"
          | false, "" | false, "q" => pure .W64
          | false, "l" => pure .W32
          | false, "w" => pure .W16
          | false, sfx => throwErrorAt op "invalid loop suffix '{sfx}'"
        let cond : Option ZfCond ← match stem with
          | "loop" => pure none
          | "loope" | "loopz" => pure (some .e)
          | "loopne" | "loopnz" => pure (some .ne)
          | _ => throwErrorAt op "invalid loop mnemonic '{stem}'"
        mkAw aw (mkApp3 (mkConst ``Operation.loop) (toExpr Width.W64) (toExpr cond) (← elabIdent lbl))
  /-- A string move or store at the address width `aw`, its width named by its suffix. -/
  elabStringInstr (op : TSyntax `x64_string_op) (rep : Bool) (aw : Width) : TermElabM Expr := do
    let (stem, some w) ← splitWidthSuffixed op | throwErrorAt op "missing width suffix"
    let mk ← lookupOp "string instruction" stem fun
      | "movs" => some ``Operation.movs | "stos" => some ``Operation.stos | _ => none
    pure (mkApp3 (mkConst ``Instr.regular) (toExpr aw) (toExpr w) (mkApp2 mk (toExpr w) (toExpr rep)))
  /-- A 64-bit instruction without operands to infer widths from. -/
  mkClosedInstr (op : Operation .W64) : TermElabM Expr :=
    pure (toExpr (Instr.regular .W64 .W64 op))

-- ============================================================================
-- Directive & Program Elaboration
-- ============================================================================

/-- Elaborate an `x64_directive` syntax node into a `Lean.Expr` of type `Directive`. -/
def elabDirective (stx : TSyntax `x64_directive) : TermElabM Expr := withRef stx do
  let word (n : Nat) (c : TSyntax `x64_const) : TermElabM Expr := do
    return mkApp4 (mkConst ``Kraken.Directive.word) (mkConst ``Instr) (mkConst ``ConstExpr)
      (toExpr n) (← elabConstExpr c)
  match stx with
  | `(x64_directive| $lbl:x64_ident : $[;]?) =>
    return mkApp3 (mkConst ``Kraken.Directive.label) (mkConst ``Instr) (mkConst ``ConstExpr) (← elabIdent lbl)
  | `(x64_directive| $ins:x64_instr ;)
  | `(x64_directive| $ins:x64_instr) =>
    return mkApp3 (mkConst ``Kraken.Directive.instr) (mkConst ``Instr) (mkConst ``ConstExpr) (← elabInstr ins)
  | `(x64_directive| .short $c:x64_const $[;]?) => word 2 c
  | `(x64_directive| .long $c:x64_const $[;]?) => word 4 c
  | `(x64_directive| .quad $c:x64_const $[;]?) => word 8 c
  | `(x64_directive| .align $align:num $[, $pad?:num]? $[;]?) =>
    return mkApp4 (mkConst ``Kraken.Directive.align) (mkConst ``Instr) (mkConst ``ConstExpr)
      (toExpr (getAsmNat align)) (toExpr (pad?.map getAsmNat))
  | `(x64_directive| .nop ;)
  | `(x64_directive| .nop) =>
    return mkApp3 (mkConst ``Kraken.Directive.nop) (mkConst ``Instr) (mkConst ``ConstExpr)
      (toExpr (none : Option Nat))
  | `(x64_directive| .nop $sz:num $[;]?) =>
    return mkApp3 (mkConst ``Kraken.Directive.nop) (mkConst ``Instr) (mkConst ``ConstExpr)
      (toExpr (some (getAsmNat sz)))
  | `(x64_directive| .nops $bytes:num $[;]?) =>
    return mkApp3 (mkConst ``Kraken.Directive.nops) (mkConst ``Instr) (mkConst ``ConstExpr)
      (toExpr (getAsmNat bytes))
  | `(x64_directive| ❰ $t ❱ $[;]?) =>
    elabAntiquot t (mkConst ``_root_.Directive)
  | _ => throwError "invalid assembly directive"

/-- Elaborate an `x64_prog` syntax node into a `Lean.Expr` of type `Program` (`List Directive`). -/
def elabProgram (stx : TSyntax `x64_prog) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_prog| $dirs:x64_directive*) =>
    let dirExprs ← dirs.mapM elabDirective
    mkListLit (mkConst ``_root_.Directive) dirExprs.toList
  | _ => throwError "invalid assembly program"

-- ============================================================================
-- Public String Parser/Elaborator & Macros
-- ============================================================================

/-- Parse and elaborate an X64 assembly string (with `# ...` line comments) into a `Lean.Expr`
    representing a Kraken `Program`. Tabs are read as spaces (see `replaceTabs`). -/
public def elabX64 (s : String) : TermElabM Expr :=
  elabCategory `x64_prog elabProgram (replaceTabs (replaceLineComments "#" s))

-- ============================================================================
-- Standalone Embeddings (`⸨instr|`, `⸨operand|`, `⸨mem|`, `⸨reg|`, `⸨const|`)
-- ============================================================================

/-- Elaborate a standalone operand-level embedding via `body`, against the expected type. When
    `widthIndexed`, the result is indexed by an operation width of type `W` (`Reg w`, `AvxReg w`,
    `Operand w`), determined by its registers, by the type of an antiquotation, or else by the expected
    type; if none of these determines it, elaboration fails. -/
def elabEmbedding (W : Type) [ToExpr W] (body : X64ElabM Expr) (expectedType? : Option Expr)
    (widthIndexed := true) : TermElabM Expr := do
  let w ← mkFreshExprMVar (toTypeExpr W)
  let e ← StateRefT'.run' body { operandWidth := w }
  let e ← ensureHasType expectedType? e
  if widthIndexed && (← instantiateMVars w).isMVar then
    throwError "could not infer operand width, consider adding a type ascription"
  instantiateMVars e

end

private unsafe def parseMetaImpl (input : String) : MetaM _root_.Program := do
  let expr ← (elabX64 input).run'
  evalExpr _root_.Program (mkConst ``_root_.Program) expr

/-- Parse an X64 assembly string (with `# ...` line comments) into a Kraken `Program` in `MetaM`. -/
@[implemented_by parseMetaImpl]
public protected opaque Meta.parse (input : String) : MetaM _root_.Program

/--
  Parse a Kraken X64 `Program` from a `String`.

  Safety conditions are:
   · Those of `getEnvironmentForElabModule`
     · Function is not called concurrently.
     · Kraken.X64.Parser.Elab is ABI compatible with the current Lean runtime
   · Those of `evalExpr`
     · `(mkConst ``_root_.Program) : Expr` reflects to `_root_.Program : Type`.
-/
private unsafe def parseImpl (input : String) : IO _root_.Program := do
  let env ← getEnvironmentForElabModule `Kraken.X64.Parser.Elab
  (Meta.parse input).run'.toIO' { fileName := "<input>", fileMap := default } { env }

/-- Parse an X64 assembly string (with `# ...` line comments) into a Kraken `Program`. -/
@[implemented_by parseImpl]
public opaque parse (input : String) : IO _root_.Program

end Kraken.X64.Parser
