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
  /-- Broadcast source operands whose element width is resolved once their vector width is known. -/
  pendingBcsts : Array (Syntax × Nat × MVarId × Expr) := #[]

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
    for (stx, count, laneWMVar, wExpr) in (← get).pendingBcsts do
      let wExpr ← instantiateMVars wExpr
      let some avxW := evalAvxWidth? wExpr
        | throwErrorAt stx "embedded broadcast requires a concrete vector width"
      let laneW ← match avxW.bits / count with
        | 8  => pure Width.W8
        | 16 => pure Width.W16
        | 32 => pure Width.W32
        | 64 => pure Width.W64
        | _  => throwErrorAt stx s!"invalid broadcast \{1to{count}} for {avxW} operand"
      laneWMVar.assign (toExpr laneW)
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

/-- Evaluate an `x64_kreg` syntax node into an opmask register. -/
def evalKReg (stx : TSyntax `x64_kreg) : TermElabM RegK := withRef stx do
  let `(x64_kreg| %$r:x64_kreg_name) := stx
    | throwError "expected opmask register"
  match ← getAffixedSuffix r with
  | "0" => pure .k0 | "1" => pure .k1 | "2" => pure .k2 | "3" => pure .k3
  | "4" => pure .k4 | "5" => pure .k5 | "6" => pure .k6 | "7" => pure .k7
  | sfx => throwError "invalid opmask register index '{sfx}'"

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

/-- Evaluate an `x64_avx_bcst` decorator (`{1to2}`, `{1to4}`, `{1to8}`, `{1to16}`) into its count. -/
def evalAvxBroadcast (stx : TSyntax `x64_avx_bcst) : TermElabM Nat := withRef stx do
  let `(x64_avx_bcst| {$n:num$to:x64_avx_bcst_to}) := stx
    | throwError "invalid broadcast decorator"
  unless getAsmNat n == 1 do
    throwErrorAt n "broadcast multiplier must be 1"
  match to with
  | `(x64_avx_bcst_to| to2)  => pure 2
  | `(x64_avx_bcst_to| to4)  => pure 4
  | `(x64_avx_bcst_to| to8)  => pure 8
  | `(x64_avx_bcst_to| to16) => pure 16
  | _                        => throwError "invalid broadcast count"

/-- Elaborate an `x64_avx_operand` into an `Expr` of type `AvxRegOrMem w`. -/
def elabAvxRegOrMem (stx : TSyntax `x64_avx_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_operand| $r:x64_avx_reg) => mkAppWidth (mkConst ``AvxRegOrMem.avx) #[← elabAvxReg r]
  | `(x64_avx_operand| $m:x64_mem) => mkAppWidth (mkConst ``AvxRegOrMem.mem) #[← elabMem m]
  | `(x64_avx_operand| $m:x64_mem $b:x64_avx_bcst) =>
    let count ← evalAvxBroadcast b
    let addr ← elabMem m
    let laneWVar ← mkFreshExprMVar (toTypeExpr Width)
    let opW ← getOperandWidth
    modify fun s => { s with pendingBcsts := s.pendingBcsts.push (b.raw, count, laneWVar.mvarId!, opW) }
    mkAppWidth (mkConst ``AvxRegOrMem.bcst) #[laneWVar, addr]
  | `(x64_avx_operand| ❰ $t ❱) => elabAntiquot t (← mkAppWidth (mkConst ``AvxRegOrMem))
  | _ => throwError "expected AVX register or memory operand"

/-- Elaborate an AVX destination operand, rejecting embedded broadcast. -/
def elabAvxDst (stx : TSyntax `x64_avx_operand) : X64ElabM Expr := withRef stx do
  if let `(x64_avx_operand| $_:x64_mem $b:x64_avx_bcst) := stx then
    throwErrorAt b "embedded broadcast cannot be used on a destination operand"
  elabAvxRegOrMem stx

/-- Elaborate a relative branch target (`RelRegOrMem`) from an `x64_target`. -/
def elabRelTarget (stx : TSyntax `x64_target) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_target| *$r:x64_reg) | `(x64_target| $r:x64_reg) =>
    let (reg, w) ← withOperandWidth none (elabReg r)
    unless ← isDefEq w (toExpr Width.W64) do
      throwError "expected a 64-bit register in relative addressing position"
    pure (mkApp (mkConst ``RelRegOrMem.reg) reg)
  | `(x64_target| $id:x64_ident) =>
    let lbl ← elabIdent id
    pure <| mkApp (mkConst ``RelRegOrMem.rel) <|
      mkApp2 (mkConst ``ConstExpr.sub) (mkApp (mkConst ``ConstExpr.label) lbl) (mkConst ``ConstExpr.after_current_instruction)
  | `(x64_target| $_:x64_const) =>
    -- Labels are handled above.
    throwError "absolute branch targets are not supported"
  | `(x64_target| *$m:x64_mem) | `(x64_target| $m:x64_mem) =>
    return mkApp (mkConst ``RelRegOrMem.mem) (← elabMem m)
  | `(x64_target| ❰ $t ❱) =>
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

/-- Elaborate an `x64_koperand` of a `w`-bit opmask move into an `Expr` of type `KOperand`. A
    general-purpose register operand is 64 bits wide in `kmovq`, and 32 bits wide otherwise. -/
def elabKOperand (w : Width) (stx : TSyntax `x64_koperand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_koperand| $k:x64_kreg) => return toExpr (KOperand.k (← evalKReg k))
  | `(x64_koperand| $r:x64_reg) =>
    let (rw, r) ← evalLowReg r
    let expected := if w == .W64 then Width.W64 else .W32
    unless rw == expected do throwError "type error: {rw} != {expected}"
    return toExpr (KOperand.reg r)
  | `(x64_koperand| $m:x64_mem) => return mkApp (mkConst ``KOperand.mem) (← elabMem m)
  | _ => throwError "expected opmask register, general-purpose register or memory operand"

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

-- ============================================================================
-- Mnemonic Suffixes & Constructors
-- ============================================================================

/-- Evaluate the operand-width suffix of a mnemonic (`""`, `"b"`, `"w"`, `"l"`, `"q"`). -/
def evalWidthSuffix : String → TermElabM (Option Width)
  | ""  => return none
  | "b" => return (some .W8)
  | "w" => return (some .W16)
  | "l" => return (some .W32)
  | "q" => return (some .W64)
  | sfx => throwError "invalid operand width suffix '{sfx}'"

/-- Split a width-suffixed mnemonic into its `(stem, width?)` pair. -/
def splitWidthSuffixed (stx : Syntax) : TermElabM (String × Option Width) := withRef stx do
  let (stem, sfx) ← splitSuffixed stx
  return (stem, ← evalWidthSuffix sfx)

/-- Evaluate the operand-width suffix of a single-stem mnemonic (`imul*`, `lea*`, `push*`, ...). -/
def evalSuffixWidth? (stx : Syntax) : TermElabM (Option Width) := withRef stx do
  evalWidthSuffix (← getAffixedSuffix stx)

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

/-- Evaluate the condition-code suffix of a mnemonic (`set<cc>`, `j<cc>`). -/
def evalCondCodeSuffix (stx : Syntax) : TermElabM CondCode := withRef stx do
  let sfx ← getAffixedSuffix stx
  let some cc := evalCondCode? sfx | throwError "invalid condition code '{sfx}'"
  return cc

/-- Evaluate the condition-code and optional width suffix of a `cmov<cc>{w,l,q}` mnemonic. -/
def evalCmovSuffix (stx : Syntax) : TermElabM (CondCode × Option Width) := withRef stx do
  let sfx ← getAffixedSuffix stx
  if let some cc := evalCondCode? sfx then
    return (cc, none)
  let some cc := evalCondCode? (sfx.dropEnd 1).toString
    | throwError "invalid condition code '{sfx}'"
  let w? ← evalWidthSuffix (sfx.takeEnd 1).toString
  return (cc, w?)

/-- The `Operation` constructor for the stem of an `x64_bin_op`. -/
def elabBinOp : String → TermElabM Expr
  | "add"            => pure (mkConst ``Operation.add)
  | "adc"            => pure (mkConst ``Operation.adc)
  | "sub"            => pure (mkConst ``Operation.sub)
  | "sbb"            => pure (mkConst ``Operation.sbb)
  | "mov" | "movabs" => pure (mkConst ``Operation.mov)
  | "movbe"          => pure (mkConst ``Operation.movbe)
  | "xor"            => pure (mkConst ``Operation.xor)
  | "and"            => pure (mkConst ``Operation.and)
  | "or"             => pure (mkConst ``Operation.or)
  | "cmp"            => pure (mkConst ``Operation.cmp)
  | "test"           => pure (mkConst ``Operation.test)
  | "bt"             => pure (mkConst ``Operation.bt)
  | "bts"            => pure (mkConst ``Operation.bts)
  | "btr"            => pure (mkConst ``Operation.btr)
  | "btc"            => pure (mkConst ``Operation.btc)
  | stem             => throwError "invalid binary instruction mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_rm_reg_op`. -/
def elabRmRegOp : String → TermElabM Expr
  | "adcx"   => pure (mkConst ``Operation.adcx)
  | "adox"   => pure (mkConst ``Operation.adox)
  | "tzcnt"  => pure (mkConst ``Operation.tzcnt)
  | "lzcnt"  => pure (mkConst ``Operation.lzcnt)
  | "bsf"    => pure (mkConst ``Operation.bsf)
  | "bsr"    => pure (mkConst ``Operation.bsr)
  | "popcnt" => pure (mkConst ``Operation.popcnt)
  | "blsi"   => pure (mkConst ``Operation.blsi)
  | "blsmsk" => pure (mkConst ``Operation.blsmsk)
  | "blsr"   => pure (mkConst ``Operation.blsr)
  | stem     => throwError "invalid carry-chain or bit-scan mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_unary_op`. -/
def elabUnaryOp : String → TermElabM Expr
  | "mul" => pure (mkConst ``Operation.mul)
  | "div" => pure (mkConst ``Operation.div)
  | "idiv" => pure (mkConst ``Operation.idiv)
  | "neg" => pure (mkConst ``Operation.neg)
  | "dec" => pure (mkConst ``Operation.dec)
  | "inc" => pure (mkConst ``Operation.inc)
  | "not" => pure (mkConst ``Operation.not)
  | stem  => throwError "invalid unary instruction mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_ext_mov_op`. -/
def elabExtMovOp : String → TermElabM Expr
  | "movs" => pure (mkConst ``Operation.movsx)
  | "movz" => pure (mkConst ``Operation.movzx)
  | stem   => throwError "invalid extending move mnemonic '{stem}'"

/-- Evaluate the optional `x64_avx_mask` after a destination operand into a writemask. -/
def evalAvxMask : Option (TSyntax `x64_avx_mask) → TermElabM AvxMask
  | none => pure .none
  | some stx => withRef stx do
    let (kStx, zero) ← match stx with
      | `(x64_avx_mask| {$k:x64_kreg}) => pure (k, false)
      | `(x64_avx_mask| {$k:x64_kreg}{z}) => pure (k, true)
      | _ => throwError "invalid writemask"
    let k ← evalKReg kStx
    if k == .k0 then throwErrorAt kStx "opmask register %k0 cannot be used as a writemask"
    return if zero then .zero k else .merge k

/-- How an `AvxOperation` constructor takes a trailing writemask (and optional EVEX lane width). -/
private inductive MaskShape | none | fixed | optLane (n? : Option Width)

/-- Apply `fn` to `args` and any trailing optional lane width / writemask; reject a mask when disallowed. -/
private def applyAvxMask (fn : Expr) (shape : MaskShape) (args : Array Expr)
    (mask? : Option (TSyntax `x64_avx_mask)) : X64ElabM Expr := do
  let tail ← match shape, mask? with
    | .none, none => pure #[]
    | .none, some mask => throwErrorAt mask "this instruction takes no writemask"
    | .fixed, mask? => pure #[toExpr (← evalAvxMask mask?)]
    | .optLane none, none => pure #[toExpr (none : Option Width), toExpr AvxMask.none]
    | .optLane none, some mask => throwErrorAt mask "this instruction takes no writemask"
    | .optLane (some n), mask? => pure #[toExpr (some n), toExpr (← evalAvxMask mask?)]
  return mkAppN fn (args ++ tail)

/-- Evaluate the numeric lane-width suffix (`8`, `16`, `32`, `64`) of an EVEX move. -/
def evalLaneBitsSuffix : String → TermElabM Width
  | "8"  => pure .W8
  | "16" => pure .W16
  | "32" => pure .W32
  | "64" => pure .W64
  | sfx  => throwError "invalid lane width suffix '{sfx}'"

/-- The `AvxOperation` constructor of an `x64_avx_op` (applied to the operation width), together
    with its writemask shape. -/
private def elabAvxOp (stx : TSyntax `x64_avx_op) : X64ElabM (Expr × MaskShape) := withRef stx do
  let ofCtor (c : Name) (shape : MaskShape := .none) : X64ElabM (Expr × MaskShape) :=
    return (← mkAppWidth (mkConst c), shape)
  match stx with
  | `(x64_avx_op| movdqu)      => ofCtor ``AvxOperation.movdqu
  | `(x64_avx_op| movdqa)      => ofCtor ``AvxOperation.movdqa
  | `(x64_avx_op| pshufb)      => ofCtor ``AvxOperation.pshufb
  | `(x64_avx_op| pand)        => ofCtor ``AvxOperation.pand
  | `(x64_avx_op| pandn)       => ofCtor ``AvxOperation.pandn
  | `(x64_avx_op| por)         => ofCtor ``AvxOperation.por
  | `(x64_avx_op| pxor)        => ofCtor ``AvxOperation.pxor
  | `(x64_avx_op| sha256msg1)  => return (← mkAppWidth (← mkXmmOp ``AvxOperation.sha256msg1), .none)
  | `(x64_avx_op| sha256msg2)  => return (← mkAppWidth (← mkXmmOp ``AvxOperation.sha256msg2), .none)
  | _ =>
    let (stem, sfx) ← splitSuffixed stx
    match stem, sfx with
    | "movu",    "ps" => ofCtor ``AvxOperation.movups
    | "vmovu",   "ps" => ofCtor ``AvxOperation.vmovups .fixed
    | "mova",    "ps" => ofCtor ``AvxOperation.movaps
    | "vmova",   "ps" => ofCtor ``AvxOperation.vmovaps .fixed
    | "vmovdqa", ""   => ofCtor ``AvxOperation.vmovdqa (.optLane none)
    | "vmovdqu", ""   => ofCtor ``AvxOperation.vmovdqu (.optLane none)
    | "vmovdqa", sfx  => ofCtor ``AvxOperation.vmovdqa (.optLane (some (← evalLaneBitsSuffix sfx)))
    | "vmovdqu", sfx  => ofCtor ``AvxOperation.vmovdqu (.optLane (some (← evalLaneBitsSuffix sfx)))
    | "add",     "ps" => ofCtor ``AvxOperation.addps
    | "sub",     "ps" => ofCtor ``AvxOperation.subps
    | _, _            => throwError "invalid AVX mnemonic"

/-- The `Operation` constructor for the stem of an `x64_reg_rm_reg_op`. -/
def elabRegRmRegOp : String → TermElabM Expr
  | "shlx"  => pure (mkConst ``Operation.shlx)
  | "shrx"  => pure (mkConst ``Operation.shrx)
  | "sarx"  => pure (mkConst ``Operation.sarx)
  | "bextr" => pure (mkConst ``Operation.bextr)
  | "bzhi"  => pure (mkConst ``Operation.bzhi)
  | stem    => throwError "invalid BMI mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_rm_reg_reg_op`. -/
def elabRmRegRegOp : String → TermElabM Expr
  | "andn" => pure (mkConst ``Operation.andn)
  | "pdep" => pure (mkConst ``Operation.pdep)
  | "pext" => pure (mkConst ``Operation.pext)
  | stem   => throwError "invalid BMI mnemonic '{stem}'"

/-- The `AvxOperation` constructor of an `x64_avx_imm_op`. -/
def elabAvxImmOp (stx : TSyntax `x64_avx_imm_op) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_imm_op| pshufd)    => pure (mkConst ``AvxOperation.pshufd)
  | `(x64_avx_imm_op| palignr)   => pure (mkConst ``AvxOperation.palignr)
  | `(x64_avx_imm_op| pblendw)   => pure (mkConst ``AvxOperation.pblendw)
  | `(x64_avx_imm_op| pclmulqdq) => pure (mkConst ``AvxOperation.pclmulqdq)
  | _                            => throwError "invalid AVX immediate mnemonic"

/-- Split a lane-suffixed packed mnemonic into its `(stem, laneWidth)` pair. The suffix of an unpack
    mnemonic is the lane width, then that of a pair of lanes (`bw`, `wd`, `dq`, `qdq`). -/
def splitLaneSuffixed (stx : Syntax) : TermElabM (String × Width) := withRef stx do
  let (stem, sfx) ← splitSuffixed stx
  match sfx with
  | "b" | "bw"  => return (stem, .W8)
  | "w" | "wd"  => return (stem, .W16)
  | "d" | "dq"  => return (stem, .W32)
  | "q" | "qdq" => return (stem, .W64)
  | sfx => throwError "invalid lane width suffix '{sfx}'"

/-- The `AvxOperation` constructor (applied to the operation width and any fixed condition code) for
    the stem of an `x64_avx_lane_op`. -/
def elabAvxLaneOp : String → X64ElabM Expr
  | "padd"    => mkAppWidth (mkConst ``AvxOperation.padd)
  | "pcmpeq"  => mkAppWidth (mkConst ``AvxOperation.pcmp) #[toExpr PcmpCondCode.eq, toExpr Signedness.signed]
  | "pcmpgt"  => mkAppWidth (mkConst ``AvxOperation.pcmp) #[toExpr PcmpCondCode.gt, toExpr Signedness.signed]
  | "punpckl" => mkAppWidth (mkConst ``AvxOperation.punpckl)
  | "punpckh" => mkAppWidth (mkConst ``AvxOperation.punpckh)
  | stem      => throwError "invalid packed mnemonic '{stem}'"

/-- The `AvxOperation` constructor (applied to the operation width) for the stem of an
    `x64_avx3_lane_op`, together with its writemask shape. -/
private def elabAvx3LaneOp : String → X64ElabM (Expr × MaskShape)
  | "vpadd"    => return (← mkAppWidth (mkConst ``AvxOperation.vpadd), .fixed)
  | "vperm"    => return (← mkAppWidth (mkConst ``AvxOperation.vperm), .fixed)
  | "vpermi2"  => return (← mkAppWidth (mkConst ``AvxOperation.vpermi2), .fixed)
  | "vpunpckl" => return (← mkAppWidth (mkConst ``AvxOperation.vpunpckl), .fixed)
  | "vpunpckh" => return (← mkAppWidth (mkConst ``AvxOperation.vpunpckh), .fixed)
  | stem       => throwError "invalid packed 3-operand mnemonic '{stem}'"

/-- Split a `vpcmp*` mnemonic into its `(stem, condCode, signedness, laneWidth)` tuple. -/
private def splitVpcmpOp (stx : Syntax) : TermElabM (String × PcmpCondCode × Signedness × Width) := withRef stx do
  let (stem, sfx) ← splitSuffixed stx
  let cc ← match stem with
    | "vpcmpeq"  => pure PcmpCondCode.eq
    | "vpcmplt"  => pure PcmpCondCode.lt
    | "vpcmple"  => pure PcmpCondCode.le
    | "vpcmpneq" => pure PcmpCondCode.neq
    | "vpcmpnlt" => pure PcmpCondCode.nlt
    | "vpcmpnle" => pure PcmpCondCode.nle
    | "vpcmpgt"  => pure PcmpCondCode.gt
    | _          => throwError "invalid packed compare mnemonic '{stem}'"
  let (sign, n) ← match sfx with
    | "b"  => pure (Signedness.signed,   Width.W8)
    | "w"  => pure (Signedness.signed,   Width.W16)
    | "d"  => pure (Signedness.signed,   Width.W32)
    | "q"  => pure (Signedness.signed,   Width.W64)
    | "ub" => pure (Signedness.unsigned, Width.W8)
    | "uw" => pure (Signedness.unsigned, Width.W16)
    | "ud" => pure (Signedness.unsigned, Width.W32)
    | "uq" => pure (Signedness.unsigned, Width.W64)
    | _    => throwError "invalid lane width suffix '{sfx}'"
  return (stem, cc, sign, n)

/-- The `AvxOperation` constructor for the stem of an `x64_avx_lane_imm_op`. -/
def elabAvxLaneImmOp : String → TermElabM Expr
  | "vpror" => pure (mkConst ``AvxOperation.vpror)
  | stem    => throwError "invalid packed immediate mnemonic '{stem}'"

/-- The `AvxOperation` constructor for the stem of an `x64_avx3_lane_imm_op`. -/
def elabAvx3LaneImmOp : String → TermElabM Expr
  | "vpternlog" => pure (mkConst ``AvxOperation.vpternlog)
  | stem        => throwError "invalid packed 3-operand immediate mnemonic '{stem}'"

/-- The `AvxOperation` constructor for the stem of an `x64_sse_shift_op`. -/
def elabSseShiftOp : String → TermElabM Expr
  | "psll" => pure (mkConst ``AvxOperation.psll)
  | "psrl" => pure (mkConst ``AvxOperation.psrl)
  | stem   => throwError "invalid packed shift mnemonic '{stem}'"

/-- The `AvxOperation` constructor for the stem of an `x64_avx_shift_op`. -/
def elabAvxShiftOp : String → TermElabM Expr
  | "vpsll" => pure (mkConst ``AvxOperation.vpsll)
  | "vpsrl" => pure (mkConst ``AvxOperation.vpsrl)
  | stem    => throwError "invalid packed shift mnemonic '{stem}'"

/-- The `AvxOperation` constructor of an `x64_avx3_op` (applied to the operation width) and its
    writemask shape. -/
private def elabAvx3Op (stx : TSyntax `x64_avx3_op) : X64ElabM (Expr × MaskShape) := withRef stx do
  match stx with
  | `(x64_avx3_op| vpshufb) => return (← mkAppWidth (mkConst ``AvxOperation.vpshufb), .fixed)
  | _ =>
    let (stem, sfx) ← splitSuffixed stx
    let ctor ← match stem with
      | "vpand"  => pure ``AvxOperation.vpand
      | "vpandn" => pure ``AvxOperation.vpandn
      | "vpor"   => pure ``AvxOperation.vpor
      | "vpxor"  => pure ``AvxOperation.vpxor
      | _        => throwError "invalid AVX 3-operand mnemonic"
    let laneW? ← match sfx with
      | ""  => pure none
      | "d" => pure (some Width.W32)
      | "q" => pure (some Width.W64)
      | _   => throwError "invalid lane width suffix '{sfx}'"
    return (← mkAppWidth (mkConst ctor), .optLane laneW?)

/-- The `AvxOperation` constructor of an `x64_avx3_imm_op` (applied to the operation width and any
    lane width) and its writemask shape. -/
private def elabAvx3ImmOp (stx : TSyntax `x64_avx3_imm_op) : X64ElabM (Expr × MaskShape) := withRef stx do
  match stx with
  | `(x64_avx3_imm_op| vshufps)    => return (← mkAppWidth (mkConst ``AvxOperation.vshufps), .fixed)
  | `(x64_avx3_imm_op| vpclmulqdq) => return (← mkAppWidth (mkConst ``AvxOperation.vpclmulqdq), .none)
  | _                              => throwError "invalid AVX 3-operand immediate mnemonic"

/-- Elaborate the destination and the two sources of a 3-operand `AvxOperation` into its arguments
    `#[dst, src1, src2]`. In a mixed-width instruction the second source has width `src2Width?`. -/
def elabAvx3Operands (src2 src1 dst : TSyntax `x64_avx_operand)
    (src2Width? : Option AvxWidth := none) : X64ElabM (Array Expr) := do
  let src2 ← match src2Width? with
    | some w => withAvxOperandWidth w (elabAvxRegOrMem src2)
    | none => elabAvxRegOrMem src2
  let src1 ← elabAvxRegOrMem src1
  let dst ← elabAvxDst dst
  return #[dst, src1, src2]

/-- Apply `fn` (already applied to the operation width and any lane width) of a 3-operand
    `AvxOperation` taking an immediate to its operands and optional writemask. -/
private def mkAvx3ImmOp (fn : Expr) (imm : TSyntax `x64_imm) (src2 src1 dst : TSyntax `x64_avx_operand)
    (shape : MaskShape := .none) (mask? : Option (TSyntax `x64_avx_mask) := none)
    (src2Width? : Option AvxWidth := none) : X64ElabM Expr := do
  let imm ← elabImm imm
  let args := (← elabAvx3Operands src2 src1 dst src2Width?).push imm
  applyAvxMask fn shape args mask?

/-- The scalar transfer width of `movd` (`.W32`) or `movq` (`.W64`). -/
def evalMovGpWidth (stx : TSyntax `x64_mov_gp_op) : TermElabM Width := withRef stx do
  match stx with
  | `(x64_mov_gp_op| movd) => pure .W32
  | `(x64_mov_gp_op| movq) => pure .W64
  | _                      => throwError "invalid SSE scalar move mnemonic"

/-- The scalar transfer width of `vmovd` (`.W32`) or `vmovq` (`.W64`). -/
def evalVmovGpWidth (stx : TSyntax `x64_vmov_gp_op) : TermElabM Width := withRef stx do
  match stx with
  | `(x64_vmov_gp_op| vmovd) => pure .W32
  | `(x64_vmov_gp_op| vmovq) => pure .W64
  | _                        => throwError "invalid VEX scalar move mnemonic"

/-- The `Operation` constructor for the stem of an `x64_shift_op`. -/
def elabShiftOp : String → TermElabM Expr
  | "shl" | "sal" => pure (mkConst ``Operation.shl)
  | "shr"         => pure (mkConst ``Operation.shr)
  | "sar"         => pure (mkConst ``Operation.sar)
  | "rol"         => pure (mkConst ``Operation.rol)
  | "ror"         => pure (mkConst ``Operation.ror)
  | "rcl"         => pure (mkConst ``Operation.rcl)
  | "rcr"         => pure (mkConst ``Operation.rcr)
  | stem          => throwError "invalid shift/rotate mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_shd_op`. -/
def elabShdOp : String → TermElabM Expr
  | "shld" => pure (mkConst ``Operation.shld)
  | "shrd" => pure (mkConst ``Operation.shrd)
  | stem   => throwError "invalid double-precision shift mnemonic '{stem}'"

def evalPrefetchOp (stx : TSyntax `x64_prefetch_op) : TermElabM PrefetchLevel := withRef stx do
  match stx with
  | `(x64_prefetch_op| prefetcht0)  => pure .t0
  | `(x64_prefetch_op| prefetcht1)  => pure .t1
  | `(x64_prefetch_op| prefetcht2)  => pure .t2
  | `(x64_prefetch_op| prefetchnta) => pure .nta
  | _                               => throwError "invalid prefetch mnemonic"

-- ============================================================================
-- Instruction Elaboration
-- ============================================================================

/-- Elaborate an `x64_instr` syntax node into a `Lean.Expr` of type `Instr`. Each arm extracts any
    mnemonic stem and width suffix upfront (passing the width to `mkRegularInstr`), so that each
    mnemonic is split at most once and any operand disagreeing with the suffix is reported against it. -/
def elabInstr (stx : TSyntax `x64_instr) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_instr| $op:x64_bin_op $src:x64_operand, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabBinOp stem
      let src ← if stem == "movbe" then elabRegOrMemOperand src else elabOperand src
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_rm_reg_op $src:x64_operand, $dst:x64_reg) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabRmRegOp stem
      let src ← elabRegOrMemOperand src
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_cmov_op $src:x64_operand, $dst:x64_reg) =>
    let (cc, width?) ← evalCmovSuffix op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.cmovcc
      let src ← elabRegOrMemOperand src
      let dst ← elabReg dst
      mkAppWidth mk #[toExpr cc, dst, src]
  | `(x64_instr| $op:x64_unary_op $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabUnaryOp stem
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst]
  | `(x64_instr| $op:x64_set_op $dst:x64_operand) =>
    mkRegularInstr (width? := some .W8) do
      let mk := mkConst ``Operation.setcc
      let cc ← evalCondCodeSuffix op
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[toExpr cc, dst]
  | `(x64_instr| $op:x64_imul_op $src:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.imul1
      let src ← elabRegOrMemOperand src
      mkAppWidth mk #[src]
  | `(x64_instr| $op:x64_imul_op $src:x64_operand, $dst:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.imul
      let src ← elabOperand src
      let dst ← elabRegOrMemOperand dst
      let noDst ← mkNone (← mkAppWidth (mkConst ``RegOrMem))
      mkAppWidth mk #[noDst, dst, src]
  | `(x64_instr| $op:x64_imul_op $src1:x64_operand, $src2:x64_operand, $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.imul
      let src1 ← elabOperand src1
      let src2 ← elabRegOrMemOperand src2
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let dst ← mkSome (← mkAppWidth (mkConst ``RegOrMem)) dst
      mkAppWidth mk #[dst, src2, src1]
  | `(x64_instr| $op:x64_mulx_op $src:x64_operand, $lo:x64_reg, $hi:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.mulx
      let src ← elabRegOrMemOperand src
      let lo ← elabReg lo
      let hi ← elabReg hi
      mkAppWidth mk #[hi, lo, src]
  | `(x64_instr| movsx $src:x64_reg, $dst:x64_reg) =>
    mkRegularInstr do
      let mk := mkConst ``Operation.movsx
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let (src, wSrc) ← withOperandWidthUnderCurrent do mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg src]
      mkAppWidth mk #[wSrc, dst, src]
  | `(x64_instr| movzx $src:x64_reg, $dst:x64_reg) =>
    mkRegularInstr do
      let mk := mkConst ``Operation.movzx
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let (src, wSrc) ← withOperandWidthUnderCurrent do mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg src]
      mkAppWidth mk #[wSrc, dst, src]
  | `(x64_instr| $op:x64_ext_mov_op $src:x64_operand, $dst:x64_reg) =>
    let (stem, sfx) ← splitSuffixed op
    let (wSrc, wDst) ← withRef op <| evalExtWidthSuffix sfx
    mkRegularInstr (width? := some wDst) do
      let mk ← withRef op <| elabExtMovOp stem
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let (src, _) ← withOperandWidth (some wSrc) (elabRegOrMemOperand src)
      mkAppWidth mk #[toExpr wSrc, dst, src]
  | `(x64_instr| $op:x64_lea_op $m:x64_mem, $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.lea
      let src ← elabMem m
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_avx_op $src:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    mkAvxInstr do
      let (fn, shape) ← elabAvxOp op
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxDst dst
      applyAvxMask fn shape #[dst, src] mask?
  | `(x64_instr| sha256rnds2 $src:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← mkXmmOp ``AvxOperation.sha256rnds2
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxDst dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| sha256rnds2 $r0:x64_avx_reg, $src:x64_avx_operand, $dst:x64_avx_operand) =>
    unless (← evalAvxReg r0) == ⟨.W128, .xmm .mm0⟩ do
      throwErrorAt r0 "the implicit operand of sha256rnds2 is %xmm0"
    mkAvxInstr do
      let mk ← mkXmmOp ``AvxOperation.sha256rnds2
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxDst dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_avx3_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    mkAvxInstr do
      let (fn, shape) ← elabAvx3Op op
      applyAvxMask fn shape (← elabAvx3Operands src2 src1 dst) mask?
  | `(x64_instr| $op:x64_avx_imm_op $imm:x64_imm, $src:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← elabAvxImmOp op
      let imm ← elabImm imm
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxDst dst
      mkAppWidth mk #[dst, src, imm]
  | `(x64_instr| $op:x64_avx_lane_op $src:x64_avx_operand, $dst:x64_avx_operand) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let mk ← elabAvxLaneOp stem
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxDst dst
      pure (mkAppN mk #[toExpr n, dst, src])
  | `(x64_instr| $op:x64_avx3_lane_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let (fn, shape) ← elabAvx3LaneOp stem
      applyAvxMask fn shape (#[toExpr n] ++ (← elabAvx3Operands src2 src1 dst)) mask?
  | `(x64_instr| $op:x64_vpcmp_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_reg $[$mask?:x64_avx_mask]?) =>
    let (stem, cc, sign, n) ← splitVpcmpOp op
    if let some mask := mask? then
      throwErrorAt mask "this instruction takes no writemask"
    unless sign == .signed && (stem == "vpcmpeq" || stem == "vpcmpgt") do
      throwErrorAt op "this comparison requires an opmask destination"
    mkAvxInstr do
      let src2 ← elabAvxRegOrMem src2
      let src1 ← elabAvxRegOrMem src1
      let dst ← mkAppWidth (mkConst ``AvxCmpDst.avx) #[← elabAvxReg dst]
      mkAppWidth (mkConst ``AvxOperation.vpcmp)
        #[toExpr cc, toExpr sign, toExpr n, dst, src1, src2, toExpr (none : Option RegK)]
  | `(x64_instr| $op:x64_vpcmp_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_kreg $[$mask?:x64_avx_mask]?) =>
    let (_, cc, sign, n) ← splitVpcmpOp op
    let kdst ← evalKReg dst
    let mask : Option RegK ← match ← evalAvxMask mask? with
      | .none => pure none
      | .merge k => pure (some k)
      | .zero _ => throwErrorAt mask?.get! "zeroing masking is not supported on opmask-destination comparisons"
    mkAvxInstr do
      let src2 ← elabAvxRegOrMem src2
      let src1 ← elabAvxRegOrMem src1
      let dst ← mkAppWidth (mkConst ``AvxCmpDst.k) #[toExpr kdst]
      mkAppWidth (mkConst ``AvxOperation.vpcmp)
        #[toExpr cc, toExpr sign, toExpr n, dst, src1, src2, toExpr mask]
  | `(x64_instr| $op:x64_avx_lane_imm_op $imm:x64_imm, $src:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let mk ← elabAvxLaneImmOp stem
      let imm ← elabImm imm
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxDst dst
      mkAppWidth mk #[toExpr n, dst, src, imm, toExpr (← evalAvxMask mask?)]
  | `(x64_instr| $op:x64_sse_shift_op $count:x64_avx_shift_count, $dst:x64_avx_operand) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let mk ← elabSseShiftOp stem
      let count ← elabAvxShiftCount count
      let dst ← elabAvxDst dst
      mkAppWidth mk #[toExpr n, dst, count]
  | `(x64_instr| $op:x64_avx_shift_op $count:x64_avx_shift_count, $src:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let mk ← elabAvxShiftOp stem
      let count ← elabAvxShiftCount count
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxDst dst
      mkAppWidth mk #[toExpr n, dst, src, count, toExpr (← evalAvxMask mask?)]
  | `(x64_instr| vinserti64x4 $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    mkAvxInstr (width? := some .W512) do
      mkAvx3ImmOp (← mkAppWidth (mkConst ``AvxOperation.vinserti64x4)) imm src2 src1 dst
        (shape := .fixed) (mask? := mask?) (src2Width? := some .W256)
  | `(x64_instr| vperm2i128 $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    mkAvxInstr (width? := some .W256) do
      mkAvx3ImmOp (← mkAppWidth (mkConst ``AvxOperation.vperm2i128)) imm src2 src1 dst (mask? := mask?)
  | `(x64_instr| $op:x64_avx3_imm_op $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    mkAvxInstr do
      let (fn, shape) ← elabAvx3ImmOp op
      mkAvx3ImmOp fn imm src2 src1 dst (shape := shape) (mask? := mask?)
  | `(x64_instr| $op:x64_avx3_lane_imm_op $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?) =>
    let (stem, n) ← splitLaneSuffixed op
    mkAvxInstr do
      let mk ← elabAvx3LaneImmOp stem
      mkAvx3ImmOp (← mkAppWidth mk #[toExpr n]) imm src2 src1 dst (shape := .fixed) (mask? := mask?)
  | `(x64_instr| $op:x64_mov_gp_op $src:x64_avx_reg, $dst:x64_operand) =>
    let n ← evalMovGpWidth op
    mkAvxInstr (width? := some .W128) do
      let src ← elabAvxReg src
      let (dst, _) ← withOperandWidth (some n) (elabRegOrMemOperand dst)
      mkAppWidth (mkConst ``AvxOperation.movFromAvx) #[toExpr n, dst, src]
  | `(x64_instr| $op:x64_mov_gp_op $src:x64_operand, $dst:x64_avx_reg) =>
    let n ← evalMovGpWidth op
    mkAvxInstr (width? := some .W128) do
      let (src, _) ← withOperandWidth (some n) (elabRegOrMemOperand src)
      let dst ← elabAvxReg dst
      mkAppWidth (mkConst ``AvxOperation.movToAvx) #[toExpr n, dst, src]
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
  | `(x64_instr| vzeroupper) =>
    pure (toExpr (Instr.avx .W64 .W128 .vzeroupper))
  | `(x64_instr| $op:x64_kmov_op $src:x64_koperand, $dst:x64_koperand) =>
    let (_, n) ← splitLaneSuffixed op
    mkRegularInstr (width? := some n) do
      let src ← elabKOperand n src
      let dst ← elabKOperand n dst
      mkAppWidth (mkConst ``Operation.kmov) #[dst, src]
  | `(x64_instr| $op:x64_xchg_op $op1:x64_operand, $op2:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.xchg
      if let `(x64_operand| $r1:x64_reg) := op1 then
        let src ← elabReg r1
        let dst ← elabRegOrMemOperand op2
        mkAppWidth mk #[dst, src]
      else if let `(x64_operand| $r2:x64_reg) := op2 then
        let dst ← elabRegOrMemOperand op1
        let src ← elabReg r2
        mkAppWidth mk #[dst, src]
      else
        throwError "expected at least one register operand for xchg"
  | `(x64_instr| $op:x64_rorx_op $imm:x64_operand, $src:x64_operand, $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.rorx
      let imm ← elabImmOperand imm
      let src ← elabRegOrMemOperand src
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src, imm]
  | `(x64_instr| $op:x64_reg_rm_reg_op $src2:x64_reg, $src1:x64_operand, $dst:x64_reg) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabRegRmRegOp stem
      let src2 ← elabReg src2
      let src1 ← elabRegOrMemOperand src1
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src1, src2]
  | `(x64_instr| $op:x64_rm_reg_reg_op $src2:x64_operand, $src1:x64_reg, $dst:x64_reg) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabRmRegRegOp stem
      let src2 ← elabRegOrMemOperand src2
      let src1 ← elabReg src1
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src1, src2]
  | `(x64_instr| $op:x64_shift_op $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabShiftOp stem
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, toExpr (ShiftCountExpr.imm8 (.int64 1))]
  | `(x64_instr| $op:x64_shift_op $cnt:x64_shift_count, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabShiftOp stem
      let cnt ← elabShiftCount cnt
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, cnt]
  | `(x64_instr| $op:x64_shd_op $cnt:x64_shift_count, $src:x64_reg, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabShdOp stem
      let cnt ← elabShiftCount cnt
      let src ← elabReg src
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, src, cnt]
  | `(x64_instr| $op:x64_bswap_op $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.bswap
      let dst ← elabReg dst
      mkAppWidth mk #[dst]
  | `(x64_instr| $op:x64_push_op $src:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) (ifUndetermined := some .W64) do
      let mk := mkConst ``Operation.push
      let src ← elabOperand src
      mkAppWidth mk #[src]
  | `(x64_instr| $op:x64_pop_op $dst:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) (ifUndetermined := some .W64) do
      let mk := mkConst ``Operation.pop
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst]
  | `(x64_instr| $op:x64_string_op) => elabStringInstr op false .W64
  | `(x64_instr| rep $op:x64_string_op) => elabStringInstr op true .W64
  | `(x64_instr| addr32 $op:x64_string_op) => elabStringInstr op false .W32
  | `(x64_instr| addr32 rep $op:x64_string_op) => elabStringInstr op true .W32
  | `(x64_instr| ret) | `(x64_instr| retq) =>
    mkClosedInstr .ret
  | `(x64_instr| cld) =>
    mkClosedInstr .cld
  | `(x64_instr| std) =>
    mkClosedInstr .std
  | `(x64_instr| cbw)  | `(x64_instr| cbtw) => pure (toExpr (Instr.regular .W64 .W16 .cbw))
  | `(x64_instr| cwde) | `(x64_instr| cwtl) => pure (toExpr (Instr.regular .W64 .W32 .cbw))
  | `(x64_instr| cdqe) | `(x64_instr| cltq) => pure (toExpr (Instr.regular .W64 .W64 .cbw))
  | `(x64_instr| cwd)  | `(x64_instr| cwtd) => pure (toExpr (Instr.regular .W64 .W16 .cwd))
  | `(x64_instr| cdq)  | `(x64_instr| cltd) => pure (toExpr (Instr.regular .W64 .W32 .cwd))
  | `(x64_instr| cqo)  | `(x64_instr| cqto) => pure (toExpr (Instr.regular .W64 .W64 .cwd))
  | `(x64_instr| call $target:x64_target) | `(x64_instr| callq $target:x64_target) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.call
      let target ← elabRelTarget target
      mkAppWidth mk #[target]
  | `(x64_instr| jmp $target:x64_target) | `(x64_instr| jmpq $target:x64_target) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.jmp
      let target ← elabRelTarget target
      mkAppWidth mk #[target]
  | `(x64_instr| nop)
  | `(x64_instr| $_op:x64_nop_op $_arg:x64_reg_or_mem) =>
    mkClosedInstr .nop
  | `(x64_instr| $op:x64_prefetch_op $m:x64_mem) =>
    let hint ← evalPrefetchOp op
    mkRegularInstr (width? := some .W64) do
      let src ← elabMem m
      mkAppWidth (mkConst ``Operation.prefetch) #[toExpr hint, src]
  | `(x64_instr| jrcxz $lbl:x64_ident) => elabJrcxz .W64 lbl
  | `(x64_instr| jecxz $lbl:x64_ident) => elabJrcxz .W32 lbl
  | `(x64_instr| jcxz $lbl:x64_ident) => elabJrcxz .W16 lbl
  | `(x64_instr| $op:x64_loop_op $lbl:x64_ident) => elabLoop op none lbl
  | `(x64_instr| addr32 $op:x64_loop_op $lbl:x64_ident) => elabLoop op (some .W32) lbl
  | `(x64_instr| $op:x64_jcc_op $lbl:x64_ident) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.jcc
      let cc ← evalCondCodeSuffix op
      let target ← elabIdent lbl
      mkAppWidth mk #[toExpr cc, target]
  | _ => throwError "invalid instruction syntax"
where
  /-- `jrcxz`/`jecxz`/`jcxz` fix the address width from the mnemonic and use a 64-bit operation
      width. -/
  elabJrcxz (aw : Width) (lbl : TSyntax `x64_ident) : TermElabM Expr := do
    let target ← elabIdent lbl
    pure (mkApp3 (mkConst ``Instr.regular) (toExpr aw) (toExpr Width.W64)
      (mkApp2 (mkConst ``Operation.jrcxz) (toExpr Width.W64) target))
  /-- `loop*` fixes the operation width to `.W64` and takes the address width from its suffix or `addr32`. -/
  elabLoop (op : TSyntax `x64_loop_op) (awOverride? : Option Width) (lbl : TSyntax `x64_ident) :
      TermElabM Expr := do
    let (stem, sfx) ← splitSuffixed op
    let aw ← match awOverride?, sfx with
      | some aw, "" | some aw, "q" => pure aw
      | some _, sfx => throwErrorAt op "cannot combine addr32 with '{sfx}' suffix"
      | none, "" | none, "q" => pure .W64
      | none, "l" => pure .W32
      | none, "w" => pure .W16
      | none, sfx => throwErrorAt op "invalid loop suffix '{sfx}'"
    let cond : Option ZfCond ← match stem with
      | "loop" => pure none
      | "loope" | "loopz" => pure (some .e)
      | "loopne" | "loopnz" => pure (some .ne)
      | _ => throwErrorAt op "invalid loop mnemonic '{stem}'"
    let target ← elabIdent lbl
    pure (mkApp3 (mkConst ``Instr.regular) (toExpr aw) (toExpr Width.W64)
      (mkApp3 (mkConst ``Operation.loop) (toExpr Width.W64) (toExpr cond) target))
  /-- A string move or store at the address width `aw`, its width named by its suffix. -/
  elabStringInstr (op : TSyntax `x64_string_op) (rep : Bool) (aw : Width) : TermElabM Expr := do
    let (stem, some w) ← splitWidthSuffixed op | throwErrorAt op "missing width suffix"
    let mk ← match stem with
      | "movs" => pure (mkConst ``Operation.movs)
      | "stos" => pure (mkConst ``Operation.stos)
      | _ => throwErrorAt op "invalid string instruction mnemonic '{stem}'"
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
    elabAntiquot t (mkConst ``Directive)
  | _ => throwError "invalid assembly directive"

/-- Elaborate an `x64_prog` syntax node into a `Lean.Expr` of type `Program` (`List Directive`). -/
def elabProgram (stx : TSyntax `x64_prog) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_prog| $dirs:x64_directive*) =>
    let dirExprs ← dirs.mapM elabDirective
    mkListLit (mkConst ``Directive) dirExprs.toList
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

private unsafe def parseMetaImpl (input : String) : MetaM Program := do
  let expr ← (elabX64 input).run'
  evalExpr Program (mkConst ``Program) expr

/-- Parse an X64 assembly string (with `# ...` line comments) into a Kraken `Program` in `MetaM`. -/
@[implemented_by parseMetaImpl]
public protected opaque Meta.parse (input : String) : MetaM Program

/--
  Parse a Kraken X64 `Program` from a `String`.

  Safety conditions are:
   · Those of `getEnvironmentForElabModule`
     · Function is not called concurrently.
     · Kraken.X64.Parser.Elab is ABI compatible with the current Lean runtime
   · Those of `evalExpr`
     · `(mkConst ``Program) : Expr` reflects to `Program : Type`.
-/
private unsafe def parseImpl (input : String) : IO Program := do
  let env ← getEnvironmentForElabModule `Kraken.X64.Parser.Elab
  (Meta.parse input).run'.toIO' { fileName := "<input>", fileMap := default } { env }

/-- Parse an X64 assembly string (with `# ...` line comments) into a Kraken `Program`. -/
@[implemented_by parseImpl]
public opaque parse (input : String) : IO Program

end Kraken.X64.Parser
