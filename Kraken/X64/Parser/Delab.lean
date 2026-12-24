module

public import Kraken.X64.Parser.Syntax
public meta import Kraken.X64.Parser.Syntax
public import Kraken.X64.Syntax
public meta import Kraken.X64.Syntax
public meta import Lean

/-!
Delaborators for Kraken X64 assembly terms into the embedded `⸨prog| ...⸩` / `⸨dir| ... ⸩` syntax defined in
`Kraken.X64.Parser.Syntax`.

Closed directives, instructions, operands and registers delaborate to their concrete AT&T syntax. Open or
non-canonical subterms at any position that admits an antiquotation (`%❰t❱` for registers, `❰t❱` for labels,
constant expressions, operands and directives) fall back to Lean's standard delaborator at that subexpression
position.
-/

namespace Kraken.X64.Parser

open Lean Meta PrettyPrinter Delaborator SubExpr Kraken.Parser

public meta section

-- ============================================================================
-- Delaboration State & Low-Level Helpers
-- ============================================================================

structure X64DelabState where
  /-- Whether the instruction being delaborated has a memory operand (at most one is valid). -/
  hasMem : Bool := false
  /-- Whether a memory operand's base/index register encodes the instruction's address width. -/
  hasAddrReg : Bool := false

abbrev X64DelabM := StateRefT X64DelabState DelabM

/-- Run `act`, restoring the `X64DelabState` and running `fallback` if `act` fails. -/
private def tryX64Delab {α : Type} (act : X64DelabM α) (fallback : X64DelabM α) : X64DelabM α := do
  let saved ← get
  try
    act
  catch _ =>
    set saved
    fallback

/-- Construct a suffixed keyword node of category `cat` in `Kraken.X64.Parser`. -/
private def mkSuffixed (cat : Name) (stem sfx : String) : TSyntax cat :=
  Kraken.mkSuffixed `Kraken.X64.Parser cat stem sfx

/-- Wrap an `x64_const` into an `x64_imm` (`$const`). -/
private def mkImm (c : TSyntax `x64_const) : TSyntax `x64_imm :=
  ⟨.node .none ``«x64_imm$_» #[.atom .none "$", c.raw]⟩

/-- Annotate a syntax node of any category with the current `SubExpr` term info. -/
private def annotateStx {cat : Name} (stx : TSyntax cat) : DelabM (TSyntax cat) := do
  return ⟨(← annotateTermInfo ⟨stx.raw⟩).raw⟩

private def evalNat? (e : Expr) : Option Nat :=
  e.nat? <|> e.rawNatLit?

private def evalInt64? (e : Expr) : Option Int :=
  e.int?.map fun i => (Int64.ofInt i).toInt

private def evalWidth? (e : Expr) : Option Width :=
  match_expr e with
  | Width.W8  => some .W8
  | Width.W16 => some .W16
  | Width.W32 => some .W32
  | Width.W64 => some .W64
  | _         => none

private def evalAvxWidth? (e : Expr) : Option AvxWidth :=
  match_expr e with
  | AvxWidth.W128 => some .W128
  | AvxWidth.W256 => some .W256
  | AvxWidth.W512 => some .W512
  | _             => none

private def evalReg64? (e : Expr) : Option Reg64 :=
  match_expr e with
  | Reg64.rax => some .rax | Reg64.rbx => some .rbx | Reg64.rcx => some .rcx | Reg64.rdx => some .rdx
  | Reg64.rsi => some .rsi | Reg64.rdi => some .rdi | Reg64.rsp => some .rsp | Reg64.rbp => some .rbp
  | Reg64.r8  => some .r8  | Reg64.r9  => some .r9  | Reg64.r10 => some .r10 | Reg64.r11 => some .r11
  | Reg64.r12 => some .r12 | Reg64.r13 => some .r13 | Reg64.r14 => some .r14 | Reg64.r15 => some .r15
  | _         => none

private def evalRegMm? (e : Expr) : Option RegMm :=
  match_expr e with
  | RegMm.mm0  => some .mm0  | RegMm.mm1  => some .mm1  | RegMm.mm2  => some .mm2  | RegMm.mm3  => some .mm3
  | RegMm.mm4  => some .mm4  | RegMm.mm5  => some .mm5  | RegMm.mm6  => some .mm6  | RegMm.mm7  => some .mm7
  | RegMm.mm8  => some .mm8  | RegMm.mm9  => some .mm9  | RegMm.mm10 => some .mm10 | RegMm.mm11 => some .mm11
  | RegMm.mm12 => some .mm12 | RegMm.mm13 => some .mm13 | RegMm.mm14 => some .mm14 | RegMm.mm15 => some .mm15
  | RegMm.mm16 => some .mm16 | RegMm.mm17 => some .mm17 | RegMm.mm18 => some .mm18 | RegMm.mm19 => some .mm19
  | RegMm.mm20 => some .mm20 | RegMm.mm21 => some .mm21 | RegMm.mm22 => some .mm22 | RegMm.mm23 => some .mm23
  | RegMm.mm24 => some .mm24 | RegMm.mm25 => some .mm25 | RegMm.mm26 => some .mm26 | RegMm.mm27 => some .mm27
  | RegMm.mm28 => some .mm28 | RegMm.mm29 => some .mm29 | RegMm.mm30 => some .mm30 | RegMm.mm31 => some .mm31
  | _          => none

private def evalCondCode? (e : Expr) : Option CondCode :=
  match_expr e with
  | CondCode.o  => some .o  | CondCode.no => some .no
  | CondCode.c  => some .c  | CondCode.b  => some .b
  | CondCode.nc => some .nc | CondCode.ae => some .ae
  | CondCode.z  => some .z  | CondCode.e  => some .e
  | CondCode.nz => some .nz | CondCode.ne => some .ne
  | CondCode.be => some .be | CondCode.a  => some .a
  | CondCode.s  => some .s  | CondCode.ns => some .ns
  | CondCode.p  => some .p  | CondCode.np => some .np
  | CondCode.l  => some .l  | CondCode.ge => some .ge
  | CondCode.le => some .le | CondCode.g  => some .g
  | _           => none

private def evalZfCondOpt? (e : Expr) : Option (Option ZfCond) :=
  match_expr e with
  | Option.none _ => some none
  | Option.some _ c =>
    match_expr c with
    | ZfCond.e  => some (some .e)
    | ZfCond.ne => some (some .ne)
    | _         => none
  | _ => none

-- ============================================================================
-- Identifiers & Constant Expressions
-- ============================================================================

/-- Delaborate a `Label` (`String`) into an `x64_ident`, falling back to `❰t❱` for open terms or
    non-identifier strings. -/
def delabIdent : DelabM (TSyntax `x64_ident) := do
  if let .lit (.strVal s) ← getExpr then
    if isAsmIdent s then
      return ← annotateStx ⟨Syntax.node .none ``x64_ident_ #[Syntax.atom .none s]⟩
  let t ← delab
  annotateStx (← `(x64_ident| ❰ $t ❱))

/-- Delaborate a `ConstExpr` into an `x64_const`, falling back to `❰t❱` for open terms. -/
def delabConstExpr : DelabM (TSyntax `x64_const) := do
  let stx ← match_expr ← getExpr with
  | ConstExpr.int64 iExpr =>
    if let some i := evalInt64? iExpr then
      if i ≥ 0 then
        let n := Syntax.mkNumLit (toString i.toNat)
        `(x64_const| $n:num)
      else
        let n := Syntax.mkNumLit (toString (-i).toNat)
        `(x64_const| -$n:num)
    else
      let t ← withAppArg delab
      `(x64_const| ❰ $t ❱)
  | ConstExpr.label _ =>
    let id ← withAppArg delabIdent
    `(x64_const| $id:x64_ident)
  | ConstExpr.add aExpr bExpr =>
    if aExpr.isAppOfArity ``ConstExpr.label 1 then
      match_expr bExpr with
      | ConstExpr.int64 iExpr =>
        if let some i := evalInt64? iExpr then
          let id ← withNaryArg 0 (withAppArg delabIdent)
          if i ≥ 0 then
            let n := Syntax.mkNumLit (toString i.toNat)
            `(x64_const| $id:x64_ident + $n:num)
          else
            let n := Syntax.mkNumLit (toString (-i).toNat)
            `(x64_const| $id:x64_ident - $n:num)
        else
          let t ← delab
          `(x64_const| ❰ $t ❱)
      | _ =>
        let t ← delab
        `(x64_const| ❰ $t ❱)
    else
      let t ← delab
      `(x64_const| ❰ $t ❱)
  | ConstExpr.sub aExpr bExpr =>
    if aExpr.isAppOfArity ``ConstExpr.label 1 then
      match_expr bExpr with
      | ConstExpr.int64 iExpr =>
        if let some i := evalInt64? iExpr then
          let id ← withNaryArg 0 (withAppArg delabIdent)
          if i ≥ 0 then
            let n := Syntax.mkNumLit (toString i.toNat)
            `(x64_const| $id:x64_ident - $n:num)
          else
            let n := Syntax.mkNumLit (toString (-i).toNat)
            `(x64_const| $id:x64_ident + $n:num)
        else
          let t ← delab
          `(x64_const| ❰ $t ❱)
      | ConstExpr.label _ =>
        let a ← withNaryArg 0 (withAppArg delabIdent)
        let b ← withNaryArg 1 (withAppArg delabIdent)
        `(x64_const| $a:x64_ident - $b:x64_ident)
      | _ =>
        let t ← delab
        `(x64_const| ❰ $t ❱)
    else
      let t ← delab
      `(x64_const| ❰ $t ❱)
  | _ =>
    let t ← delab
    `(x64_const| ❰ $t ❱)
  annotateStx stx

-- ============================================================================
-- Registers
-- ============================================================================

/-- The `(stem, suffix)` pair of a general-purpose register in `x64_reg_name`, inverse to `evalReg`. -/
private def regStemSuffix : {w : Width} → Reg w → String × String
  | .W8,  .ah => ("a", "h")
  | .W8,  .bh => ("b", "h")
  | .W8,  .ch => ("c", "h")
  | .W8,  .dh => ("d", "h")
  | .W64, .low .rax _ => ("r", "ax") | .W32, .low .rax _ => ("e", "ax") | .W16, .low .rax _ => ("a", "x")  | .W8, .low .rax _ => ("a", "l")
  | .W64, .low .rbx _ => ("r", "bx") | .W32, .low .rbx _ => ("e", "bx") | .W16, .low .rbx _ => ("b", "x")  | .W8, .low .rbx _ => ("b", "l")
  | .W64, .low .rcx _ => ("r", "cx") | .W32, .low .rcx _ => ("e", "cx") | .W16, .low .rcx _ => ("c", "x")  | .W8, .low .rcx _ => ("c", "l")
  | .W64, .low .rdx _ => ("r", "dx") | .W32, .low .rdx _ => ("e", "dx") | .W16, .low .rdx _ => ("d", "x")  | .W8, .low .rdx _ => ("d", "l")
  | .W64, .low .rsi _ => ("r", "si") | .W32, .low .rsi _ => ("e", "si") | .W16, .low .rsi _ => ("si", "")  | .W8, .low .rsi _ => ("si", "l")
  | .W64, .low .rdi _ => ("r", "di") | .W32, .low .rdi _ => ("e", "di") | .W16, .low .rdi _ => ("di", "")  | .W8, .low .rdi _ => ("di", "l")
  | .W64, .low .rsp _ => ("r", "sp") | .W32, .low .rsp _ => ("e", "sp") | .W16, .low .rsp _ => ("sp", "")  | .W8, .low .rsp _ => ("sp", "l")
  | .W64, .low .rbp _ => ("r", "bp") | .W32, .low .rbp _ => ("e", "bp") | .W16, .low .rbp _ => ("bp", "")  | .W8, .low .rbp _ => ("bp", "l")
  | w, .low r64 _ =>
    let stem := match r64 with
      | .r8  => "r8"  | .r9  => "r9"  | .r10 => "r10" | .r11 => "r11"
      | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"
      | _    => unreachable!
    let sfx := match w with
      | .W64 => "" | .W32 => "d" | .W16 => "w" | .W8 => "b"
    (stem, sfx)

private def evalReg? (e : Expr) : Option ((w : Width) × Reg w) :=
  match_expr e with
  | Reg.low r64Expr wExpr => do
    let r64 ← evalReg64? r64Expr
    let w ← evalWidth? wExpr
    pure ⟨w, .low r64 w⟩
  | Reg.ah => some ⟨.W8, .ah⟩
  | Reg.bh => some ⟨.W8, .bh⟩
  | Reg.ch => some ⟨.W8, .ch⟩
  | Reg.dh => some ⟨.W8, .dh⟩
  | Reg.rax  => some ⟨.W64, .rax⟩  | Reg.rbx  => some ⟨.W64, .rbx⟩  | Reg.rcx  => some ⟨.W64, .rcx⟩  | Reg.rdx  => some ⟨.W64, .rdx⟩
  | Reg.rsi  => some ⟨.W64, .rsi⟩  | Reg.rdi  => some ⟨.W64, .rdi⟩  | Reg.rsp  => some ⟨.W64, .rsp⟩  | Reg.rbp  => some ⟨.W64, .rbp⟩
  | Reg.r8   => some ⟨.W64, .r8⟩   | Reg.r9   => some ⟨.W64, .r9⟩   | Reg.r10  => some ⟨.W64, .r10⟩  | Reg.r11  => some ⟨.W64, .r11⟩
  | Reg.r12  => some ⟨.W64, .r12⟩  | Reg.r13  => some ⟨.W64, .r13⟩  | Reg.r14  => some ⟨.W64, .r14⟩  | Reg.r15  => some ⟨.W64, .r15⟩
  | Reg.eax  => some ⟨.W32, .eax⟩  | Reg.ebx  => some ⟨.W32, .ebx⟩  | Reg.ecx  => some ⟨.W32, .ecx⟩  | Reg.edx  => some ⟨.W32, .edx⟩
  | Reg.esi  => some ⟨.W32, .esi⟩  | Reg.edi  => some ⟨.W32, .edi⟩  | Reg.esp  => some ⟨.W32, .esp⟩  | Reg.ebp  => some ⟨.W32, .ebp⟩
  | Reg.r8d  => some ⟨.W32, .r8d⟩  | Reg.r9d  => some ⟨.W32, .r9d⟩  | Reg.r10d => some ⟨.W32, .r10d⟩ | Reg.r11d => some ⟨.W32, .r11d⟩
  | Reg.r12d => some ⟨.W32, .r12d⟩ | Reg.r13d => some ⟨.W32, .r13d⟩ | Reg.r14d => some ⟨.W32, .r14d⟩ | Reg.r15d => some ⟨.W32, .r15d⟩
  | Reg.ax   => some ⟨.W16, .ax⟩   | Reg.bx   => some ⟨.W16, .bx⟩   | Reg.cx   => some ⟨.W16, .cx⟩   | Reg.dx   => some ⟨.W16, .dx⟩
  | Reg.si   => some ⟨.W16, .si⟩   | Reg.di   => some ⟨.W16, .di⟩   | Reg.sp   => some ⟨.W16, .sp⟩   | Reg.bp   => some ⟨.W16, .bp⟩
  | Reg.r8w  => some ⟨.W16, .r8w⟩  | Reg.r9w  => some ⟨.W16, .r9w⟩  | Reg.r10w => some ⟨.W16, .r10w⟩ | Reg.r11w => some ⟨.W16, .r11w⟩
  | Reg.r12w => some ⟨.W16, .r12w⟩ | Reg.r13w => some ⟨.W16, .r13w⟩ | Reg.r14w => some ⟨.W16, .r14w⟩ | Reg.r15w => some ⟨.W16, .r15w⟩
  | Reg.al   => some ⟨.W8,  .al⟩   | Reg.bl   => some ⟨.W8,  .bl⟩   | Reg.cl   => some ⟨.W8,  .cl⟩   | Reg.dl   => some ⟨.W8,  .dl⟩
  | Reg.sil  => some ⟨.W8,  .sil⟩  | Reg.dil  => some ⟨.W8,  .dil⟩  | Reg.spl  => some ⟨.W8,  .spl⟩  | Reg.bpl  => some ⟨.W8,  .bpl⟩
  | Reg.r8b  => some ⟨.W8,  .r8b⟩  | Reg.r9b  => some ⟨.W8,  .r9b⟩  | Reg.r10b => some ⟨.W8,  .r10b⟩ | Reg.r11b => some ⟨.W8,  .r11b⟩
  | Reg.r12b => some ⟨.W8,  .r12b⟩ | Reg.r13b => some ⟨.W8,  .r13b⟩ | Reg.r14b => some ⟨.W8,  .r14b⟩ | Reg.r15b => some ⟨.W8,  .r15b⟩
  | _        => none

/-- Delaborate a `Reg w` expression into an `x64_reg`, falling back to `%❰t❱` for open terms. -/
def delabReg : DelabM (TSyntax `x64_reg) := do
  if let some ⟨_, r⟩ := evalReg? (← getExpr) then
    let (stem, sfx) := regStemSuffix r
    let rn := mkSuffixed `x64_reg_name stem sfx
    annotateStx (← `(x64_reg| %$rn:x64_reg_name))
  else
    let t ← delab
    annotateStx (← `(x64_reg| %❰ $t ❱))

/-- Delaborate a `Reg64` expression inside a memory operand at address width `aw` into an `x64_reg`. -/
def delabLowReg (aw : Width) : X64DelabM (TSyntax `x64_reg) := do
  modify ({ · with hasAddrReg := true })
  if let some r64 := evalReg64? (← getExpr) then
    let (stem, sfx) := regStemSuffix (.low r64 aw)
    let rn := mkSuffixed `x64_reg_name stem sfx
    annotateStx (← `(x64_reg| %$rn:x64_reg_name))
  else
    -- An antiquotation `%❰t❱` in an address position always elaborates with 64-bit address width.
    unless aw == .W64 do failure
    let t ← delab
    annotateStx (← `(x64_reg| %❰ $t ❱))

/-- Delaborate a `RegOrRip` expression at address width `aw` into an `x64_reg_or_rip`. -/
def delabRegOrRip (aw : Width) : X64DelabM (TSyntax `x64_reg_or_rip) := do
  match_expr ← getExpr with
  | RegOrRip.rip =>
    unless aw == .W64 do failure
    annotateStx (← `(x64_reg_or_rip| %rip))
  | RegOrRip.reg _ =>
    let r ← withAppArg (delabLowReg aw)
    annotateStx (← `(x64_reg_or_rip| $r:x64_reg))
  | _ => failure

private def regMmIndex : RegMm → String
  | .mm0  => "0"  | .mm1  => "1"  | .mm2  => "2"  | .mm3  => "3"
  | .mm4  => "4"  | .mm5  => "5"  | .mm6  => "6"  | .mm7  => "7"
  | .mm8  => "8"  | .mm9  => "9"  | .mm10 => "10" | .mm11 => "11"
  | .mm12 => "12" | .mm13 => "13" | .mm14 => "14" | .mm15 => "15"
  | .mm16 => "16" | .mm17 => "17" | .mm18 => "18" | .mm19 => "19"
  | .mm20 => "20" | .mm21 => "21" | .mm22 => "22" | .mm23 => "23"
  | .mm24 => "24" | .mm25 => "25" | .mm26 => "26" | .mm27 => "27"
  | .mm28 => "28" | .mm29 => "29" | .mm30 => "30" | .mm31 => "31"

private def evalAvxReg? (e : Expr) : Option ((w : AvxWidth) × AvxReg w) :=
  match_expr e with
  | AvxReg.xmm mmExpr => do pure ⟨.W128, .xmm (← evalRegMm? mmExpr)⟩
  | AvxReg.ymm mmExpr => do pure ⟨.W256, .ymm (← evalRegMm? mmExpr)⟩
  | AvxReg.zmm mmExpr => do pure ⟨.W512, .zmm (← evalRegMm? mmExpr)⟩
  | _                 => none

/-- Delaborate an `AvxReg w` expression into an `x64_avx_reg`, falling back to `%❰t❱` for open terms. -/
def delabAvxReg : DelabM (TSyntax `x64_avx_reg) := do
  if let some ⟨_, r⟩ := evalAvxReg? (← getExpr) then
    let (stem, sfx) := match r with
      | .xmm mm => ("xmm", regMmIndex mm)
      | .ymm mm => ("ymm", regMmIndex mm)
      | .zmm mm => ("zmm", regMmIndex mm)
    let rn := mkSuffixed `x64_avx_reg_name stem sfx
    annotateStx (← `(x64_avx_reg| %$rn:x64_avx_reg_name))
  else
    let t ← delab
    annotateStx (← `(x64_avx_reg| %❰ $t ❱))

-- ============================================================================
-- Memory & General Operands
-- ============================================================================

private def delabScale? : Width → Option (TSyntax `num)
  | .W8  => none
  | .W16 => some (Syntax.mkNumLit "2")
  | .W32 => some (Syntax.mkNumLit "4")
  | .W64 => some (Syntax.mkNumLit "8")

private def isZeroDisp (e : Expr) : Bool :=
  match_expr e with
  | ConstExpr.int64 iExpr => evalInt64? iExpr == some 0
  | _ => false

/-- Whether an `x64_const` syntax node is a bare `❰t❱` antiquotation (which in an `x64_operand` position
    without `(%base)` would re-parse as an `Operand` / `RegOrMem` antiquotation rather than `x64_mem`). -/
private def isBareConstAntiquot (stx : TSyntax `x64_const) : Bool :=
  match stx with
  | `(x64_const| ❰ $_ ❱)        => true
  | `(x64_const| $id:x64_ident) =>
    match id with
    | `(x64_ident| ❰ $_ ❱) => true
    | _                    => false
  | _                           => false

/-- Delaborate an `AddrExpr` at address width `aw` into an `x64_mem`. -/
def delabMem (aw : Width) : X64DelabM (TSyntax `x64_mem) := do
  if (← get).hasMem then failure
  modify ({ · with hasMem := true })
  match_expr ← getExpr with
  | AddrExpr.mk baseOpt idxOpt dispExpr =>
    match_expr baseOpt with
    | Option.some _ baseExpr =>
      let baseStx ← withNaryArg 0 (withAppArg (delabRegOrRip aw))
      let disp? : Option (TSyntax `x64_const) ←
        if baseExpr.isConstOf ``RegOrRip.rip then
          match_expr dispExpr with
          | ConstExpr.sub dExpr afterExpr =>
            unless afterExpr.isConstOf ``ConstExpr.after_current_instruction do failure
            if dExpr.isAppOfArity ``ConstExpr.int64 1 then failure
            some <$> withNaryArg 2 (withNaryArg 0 delabConstExpr)
          | ConstExpr.int64 _ =>
            if isZeroDisp dispExpr then pure none
            else some <$> withNaryArg 2 delabConstExpr
          | _ => failure
        else if isZeroDisp dispExpr then
          pure none
        else
          some <$> withNaryArg 2 delabConstExpr
      let stx ← match_expr idxOpt with
        | Option.none _ =>
          `(x64_mem| $[$disp?:x64_const]?($baseStx:x64_reg_or_rip))
        | Option.some _ idxExpr =>
          match_expr idxExpr with
          | AddrIndex.mk _ scaleExpr =>
            let some scale := evalWidth? scaleExpr | failure
            let idxReg ← withNaryArg 1 (withAppArg (withNaryArg 0 (delabLowReg aw)))
            let sc? := delabScale? scale
            `(x64_mem| $[$disp?:x64_const]?($baseStx:x64_reg_or_rip, $idxReg:x64_reg $[, $sc?:num]?))
          | _ => failure
        | _ => failure
      annotateStx stx
    | Option.none _ =>
      match_expr idxOpt with
      | Option.some _ idxExpr =>
        let_expr AddrIndex.mk _ scaleExpr := idxExpr | failure
        let some scale := evalWidth? scaleExpr | failure
        let idxReg ← withNaryArg 1 (withAppArg (withNaryArg 0 (delabLowReg aw)))
        let sc? := delabScale? scale
        let disp? : Option (TSyntax `x64_const) ←
          if isZeroDisp dispExpr then pure none else some <$> withNaryArg 2 delabConstExpr
        annotateStx (← `(x64_mem| $[$disp?:x64_const]?(, $idxReg:x64_reg $[, $sc?:num]?)))
      | Option.none _ =>
        unless aw == .W64 do failure
        let disp ← withNaryArg 2 delabConstExpr
        if isBareConstAntiquot disp then failure
        annotateStx (← `(x64_mem| $disp:x64_const))
      | _ => failure
    | _ => failure
  | _ => failure

/-- Delaborate a concrete `RegOrMem w` (`.reg` or `.mem`) into an `x64_reg_or_mem`. -/
def delabRegOrMem (aw : Width) : X64DelabM (TSyntax `x64_reg_or_mem) := do
  match_expr ← getExpr with
  | RegOrMem.reg _ _ =>
    let r ← withAppArg delabReg
    annotateStx (← `(x64_reg_or_mem| $r:x64_reg))
  | RegOrMem.mem _ _ =>
    let m ← withAppArg (delabMem aw)
    annotateStx (← `(x64_reg_or_mem| $m:x64_mem))
  | _ => failure

/-- Delaborate a `RegOrMem w` into an `x64_operand`, falling back to `❰t❱` for open terms. -/
def delabRegOrMemOperand (aw : Width) : X64DelabM (TSyntax `x64_operand) :=
  tryX64Delab
    (do
      let rm ← delabRegOrMem aw
      annotateStx (← `(x64_operand| $rm:x64_reg_or_mem)))
    (do
      let t ← delab
      annotateStx (← `(x64_operand| ❰ $t ❱)))

/-- Delaborate an `Operand w` into an `x64_operand`, falling back to `❰t❱` for open terms. -/
def delabOperand (aw : Width) : X64DelabM (TSyntax `x64_operand) :=
  tryX64Delab
    (do
      match_expr ← getExpr with
      | Operand.regOrMem _ _ =>
        let rm ← withAppArg (delabRegOrMem aw)
        annotateStx (← `(x64_operand| $rm:x64_reg_or_mem))
      | Operand.imm _ _ =>
        let c ← withAppArg delabConstExpr
        let imm := mkImm c
        annotateStx (← `(x64_operand| $imm:x64_imm))
      | _ => failure)
    (do
      let t ← delab
      annotateStx (← `(x64_operand| ❰ $t ❱)))

/-- Delaborate an embedded broadcast factor (`2`, `4`, `8`, `16`) into `{1toN}`. -/
private def delabAvxBroadcast : Nat → DelabM (TSyntax `x64_avx_bcst)
  | 2  => `(x64_avx_bcst| {1to2})
  | 4  => `(x64_avx_bcst| {1to4})
  | 8  => `(x64_avx_bcst| {1to8})
  | 16 => `(x64_avx_bcst| {1to16})
  | _  => failure

/-- Delaborate an `AvxRegOrMem w` into an `x64_avx_operand`, falling back to `❰t❱` for open terms. -/
def delabAvxRegOrMem (aw : Width) : X64DelabM (TSyntax `x64_avx_operand) :=
  tryX64Delab
    (do
      match_expr ← getExpr with
      | AvxRegOrMem.avx _ _ =>
        let r ← withAppArg delabAvxReg
        annotateStx (← `(x64_avx_operand| $r:x64_avx_reg))
      | AvxRegOrMem.mem _ _ =>
        let m ← withAppArg (delabMem aw)
        annotateStx (← `(x64_avx_operand| $m:x64_mem))
      | AvxRegOrMem.bcst wExpr laneWExpr _ =>
        let some w := evalAvxWidth? wExpr | failure
        let some laneW := evalWidth? laneWExpr | failure
        let b ← delabAvxBroadcast (w.bits / laneW.bits)
        let m ← withAppArg (delabMem aw)
        annotateStx (← `(x64_avx_operand| $m:x64_mem $b:x64_avx_bcst))
      | _ => failure)
    (do
      let t ← delab
      annotateStx (← `(x64_avx_operand| ❰ $t ❱)))

/-- The suffix of a packed mnemonic with lanes of width `n`. -/
private def laneSuffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "d" | .W64 => "q"

/-- Delaborate a `RegK` into an `x64_kreg`. -/
def delabKReg : DelabM (TSyntax `x64_kreg) := do
  let idx ← match_expr ← getExpr with
    | RegK.k0 => pure "0" | RegK.k1 => pure "1" | RegK.k2 => pure "2" | RegK.k3 => pure "3"
    | RegK.k4 => pure "4" | RegK.k5 => pure "5" | RegK.k6 => pure "6" | RegK.k7 => pure "7"
    | _       => failure
  let rn := mkSuffixed `x64_kreg_name "k" idx
  annotateStx (← `(x64_kreg| %$rn:x64_kreg_name))

/-- Delaborate an `AvxMask` into the optional `x64_avx_mask` after a destination operand. -/
def delabAvxMask : DelabM (Option (TSyntax `x64_avx_mask)) := do
  match_expr ← getExpr with
  | AvxMask.none => pure none
  | AvxMask.merge kExpr =>
    if kExpr.isConstOf ``RegK.k0 then failure
    let k ← withAppArg delabKReg
    some <$> annotateStx (← `(x64_avx_mask| {$k:x64_kreg}))
  | AvxMask.zero kExpr =>
    if kExpr.isConstOf ``RegK.k0 then failure
    let k ← withAppArg delabKReg
    some <$> annotateStx (← `(x64_avx_mask| {$k:x64_kreg}{z}))
  | _ => failure

/-- Delaborate an `Option RegK` into the optional `x64_avx_mask` after an opmask destination. -/
def delabOptKMask : DelabM (Option (TSyntax `x64_avx_mask)) := do
  match_expr ← getExpr with
  | Option.none _ => pure none
  | Option.some _ kExpr =>
    if kExpr.isConstOf ``RegK.k0 then failure
    let k ← withAppArg delabKReg
    some <$> annotateStx (← `(x64_avx_mask| {$k:x64_kreg}))
  | _ => failure

/-- Delaborate a `KOperand` of a `w`-bit opmask move into an `x64_koperand`. -/
def delabKOperand (aw w : Width) : X64DelabM (TSyntax `x64_koperand) := do
  match_expr ← getExpr with
  | KOperand.k _ =>
    let k ← withAppArg delabKReg
    annotateStx (← `(x64_koperand| $k:x64_kreg))
  | KOperand.reg rExpr =>
    let some r64 := evalReg64? rExpr | failure
    let (stem, sfx) := regStemSuffix (.low r64 (if w == .W64 then .W64 else .W32))
    let rn := mkSuffixed `x64_reg_name stem sfx
    let r ← `(x64_reg| %$rn:x64_reg_name)
    annotateStx (← `(x64_koperand| $r:x64_reg))
  | KOperand.mem _ =>
    let m ← withAppArg (delabMem aw)
    annotateStx (← `(x64_koperand| $m:x64_mem))
  | _ => failure

/-- Delaborate a `ShiftCountExpr` into an `x64_shift_count`. -/
def delabShiftCount : DelabM (TSyntax `x64_shift_count) := do
  match_expr ← getExpr with
  | ShiftCountExpr.cl =>
    annotateStx (← `(x64_shift_count| %cl))
  | ShiftCountExpr.imm8 _ =>
    let c ← withAppArg delabConstExpr
    let imm := mkImm c
    annotateStx (← `(x64_shift_count| $imm:x64_imm))
  | _ => failure

/-- Delaborate an `AvxShiftCount` into an `x64_avx_shift_count`. -/
def delabAvxShiftCount (aw : Width) : X64DelabM (TSyntax `x64_avx_shift_count) := do
  match_expr ← getExpr with
  | AvxShiftCount.regOrMem _ =>
    let o ← withAppArg (delabAvxRegOrMem aw)
    annotateStx (← `(x64_avx_shift_count| $o:x64_avx_operand))
  | AvxShiftCount.imm8 _ =>
    let imm := mkImm (← withAppArg delabConstExpr)
    annotateStx (← `(x64_avx_shift_count| $imm:x64_imm))
  | _ => failure

/-- Delaborate a `RelRegOrMem` branch target into an `x64_target`, falling back to `❰t❱` for open terms. -/
def delabRelTarget (aw : Width) : X64DelabM (TSyntax `x64_target) :=
  tryX64Delab
    (do
      match_expr ← getExpr with
      | RelRegOrMem.rel cExpr =>
        unless aw == .W64 do failure
        match_expr cExpr with
        | ConstExpr.sub lblExpr afterExpr =>
          unless afterExpr.isConstOf ``ConstExpr.after_current_instruction do failure
          unless lblExpr.isAppOfArity ``ConstExpr.label 1 do failure
          let id ← withAppArg (withNaryArg 0 (withAppArg delabIdent))
          if id matches `(x64_ident| ❰ $_ ❱) then failure
          annotateStx (← `(x64_target| $id:x64_ident))
        | _ => failure
      | RelRegOrMem.reg _ =>
        unless aw == .W64 do failure
        let r ← withAppArg delabReg
        annotateStx (← `(x64_target| *$r:x64_reg))
      | RelRegOrMem.mem _ =>
        let m ← withAppArg (delabMem aw)
        annotateStx (← `(x64_target| *$m:x64_mem))
      | _ => failure)
    (do
      unless aw == .W64 do failure
      let t ← delab
      annotateStx (← `(x64_target| ❰ $t ❱)))

-- ============================================================================
-- Mnemonic Suffixes & Width Inference Checks
-- ============================================================================

private def widthSuffix : Option Width → String
  | none      => ""
  | some .W8  => "b"
  | some .W16 => "w"
  | some .W32 => "l"
  | some .W64 => "q"

private def condCodeSuffix? : CondCode → Option String
  | .o  => some "o"
  | .no => some "no"
  | .z  => some "z"
  | .nz => some "nz"
  | .c  => some "b"
  | .nc => some "ae"
  | .a  => some "a"
  | .be => some "be"
  | .s  => some "s"
  | .ns => some "ns"
  | .p  => some "p"
  | .np => some "np"
  | .l  => some "l"
  | .ge => some "ge"
  | .le => some "le"
  | .g  => some "g"

private def extMovSuffix? (isSigned : Bool) (wSrc wDst : Width) : Option String :=
  match wSrc, wDst with
  | .W8,  .W16 => some "bw"
  | .W8,  .W32 => some "bl"
  | .W8,  .W64 => some "bq"
  | .W16, .W32 => some "wl"
  | .W16, .W64 => some "wq"
  | .W32, .W64 => if isSigned then some "lq" else none
  | _,    _    => none

/-- Whether an `x64_operand` syntax node determines the instruction's operation width during elaboration
    (registers and `❰t❱` antiquotations do; concrete memory and immediate operands do not). -/
private def operandDeterminesWidth (stx : TSyntax `x64_operand) : Bool :=
  match stx with
  | `(x64_operand| $_:x64_reg) => true
  | `(x64_operand| ❰ $_ ❱)     => true
  | _                          => false

/-- Check that an instruction with a symbolic operation width `w? == none` has at least one operand that
    determines the width. -/
private def ensureWidthDetermined (w? : Option Width) (ops : Array (TSyntax `x64_operand)) : X64DelabM Unit := do
  if w?.isNone then
    unless ops.any operandDeterminesWidth do failure

-- ============================================================================
-- Instruction Delaboration
-- ============================================================================

/-- Delaborate a binary `Operation` constructor (`add`, `mov`, `xor`, ...) at `(aw, w?)`. -/
private def delabBinOp (stem : String) (aw : Width) (w? : Option Width) (srcIsRm : Bool := false) :
    X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_bin_op stem (widthSuffix w?)
  let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
  let src ← withNaryArg 2 (if srcIsRm then delabRegOrMemOperand aw else delabOperand aw)
  ensureWidthDetermined w? #[src, dst]
  `(x64_instr| $op:x64_bin_op $src:x64_operand, $dst:x64_operand)

/-- Delaborate a unary `Operation` constructor (`mul`, `neg`, `dec`, `inc`, `not`) at `(aw, w?)`. -/
private def delabUnaryOp (stem : String) (aw : Width) (w? : Option Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_unary_op stem (widthSuffix w?)
  let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
  ensureWidthDetermined w? #[dst]
  `(x64_instr| $op:x64_unary_op $dst:x64_operand)

/-- Delaborate a shift/rotate `Operation` constructor (`shl`, `shr`, `sar`, `rol`, `ror`, `rcl`, `rcr`). -/
private def delabShiftOp (stem : String) (aw : Width) (w? : Option Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_shift_op stem (widthSuffix w?)
  let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
  let cnt ← withNaryArg 2 delabShiftCount
  ensureWidthDetermined w? #[dst]
  `(x64_instr| $op:x64_shift_op $cnt:x64_shift_count, $dst:x64_operand)

/-- Delaborate a double-precision shift `Operation` constructor (`shld`, `shrd`). -/
private def delabShdOp (stem : String) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_shd_op stem ""
  let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
  let src ← withNaryArg 2 delabReg
  let cnt ← withNaryArg 3 delabShiftCount
  `(x64_instr| $op:x64_shd_op $cnt:x64_shift_count, $src:x64_reg, $dst:x64_operand)

/-- Delaborate an extending move (`movsx` / `movzx`). -/
private def delabExtMov (isSigned : Bool) (aw : Width) (wDst? : Option Width) (wSrcExpr dstExpr srcExpr : Expr) :
    X64DelabM (TSyntax `x64_instr) := do
  unless dstExpr.isAppOfArity ``RegOrMem.reg 2 do failure
  let dst ← withNaryArg 2 (withAppArg delabReg)
  if srcExpr.isAppOfArity ``RegOrMem.reg 2 then
    if let (some wSrc, some wDst) := (evalWidth? wSrcExpr, wDst?) then
      unless wSrc.bits < wDst.bits do failure
    let src ← withNaryArg 3 (withAppArg delabReg)
    if isSigned then
      `(x64_instr| movsx $src:x64_reg, $dst:x64_reg)
    else
      `(x64_instr| movzx $src:x64_reg, $dst:x64_reg)
  else
    let some wSrc := evalWidth? wSrcExpr | failure
    let some wDst := wDst? | failure
    let some sfx := extMovSuffix? isSigned wSrc wDst | failure
    let op := mkSuffixed `x64_ext_mov_op (if isSigned then "movs" else "movz") sfx
    let src ← withNaryArg 3 (delabRegOrMemOperand aw)
    `(x64_instr| $op:x64_ext_mov_op $src:x64_operand, $dst:x64_reg)

/-- A string move or store, with its `addr32` and `rep` prefixes. -/
private def delabStringOp (stem : String) (aw : Width) (w? : Option Width) (repExpr : Expr) :
    X64DelabM (TSyntax `x64_instr) := do
  let some w := w? | failure
  let op := mkSuffixed `x64_string_op stem (widthSuffix (some w))
  let rep ← match_expr repExpr with
    | Bool.true => pure true
    | Bool.false => pure false
    | _ => failure
  match aw, rep with
  | .W64, false => `(x64_instr| $op:x64_string_op)
  | .W64, true  => `(x64_instr| rep $op:x64_string_op)
  | .W32, rep =>
    -- The prefix shows the address width, as a memory operand's registers would.
    modify ({ · with hasAddrReg := true })
    if rep then `(x64_instr| addr32 rep $op:x64_string_op) else `(x64_instr| addr32 $op:x64_string_op)
  | _, _ => failure

/-- Delaborate a carry-chain or bit-scan `Operation` constructor taking `(dst : Reg, src : RegOrMem)`. -/
private def delabRmRegOp (stem : String) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_rm_reg_op stem ""
  let dst ← withNaryArg 1 delabReg
  let src ← withNaryArg 2 (delabRegOrMemOperand aw)
  `(x64_instr| $op:x64_rm_reg_op $src:x64_operand, $dst:x64_reg)

/-- Delaborate an `Operation` constructor taking `(dst : Reg, src1 : RegOrMem, src2 : Reg)`. -/
private def delabRegRmRegOp (stem : String) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_reg_rm_reg_op stem ""
  let dst ← withNaryArg 1 delabReg
  let src1 ← withNaryArg 2 (delabRegOrMemOperand aw)
  let src2 ← withNaryArg 3 delabReg
  `(x64_instr| $op:x64_reg_rm_reg_op $src2:x64_reg, $src1:x64_operand, $dst:x64_reg)

/-- Delaborate an `Operation` constructor taking `(dst : Reg, src1 : Reg, src2 : RegOrMem)`. -/
private def delabRmRegRegOp (stem : String) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_rm_reg_reg_op stem ""
  let dst ← withNaryArg 1 delabReg
  let src1 ← withNaryArg 2 delabReg
  let src2 ← withNaryArg 3 (delabRegOrMemOperand aw)
  `(x64_instr| $op:x64_rm_reg_reg_op $src2:x64_operand, $src1:x64_reg, $dst:x64_reg)

/-- Delaborate an `Operation w` inside `Instr.regular aw w op` into an `x64_instr`. -/
private def delabOperation (aw : Width) (w? : Option Width) : X64DelabM (TSyntax `x64_instr) := do
  let sfx := widthSuffix w?
  match_expr ← getExpr with
  -- Binary ALU / move
  | Operation.add  _ _ _ => delabBinOp "add"  aw w?
  | Operation.adc  _ _ _ => delabBinOp "adc"  aw w?
  | Operation.sub  _ _ _ => delabBinOp "sub"  aw w?
  | Operation.sbb  _ _ _ => delabBinOp "sbb"  aw w?
  | Operation.mov   _ _ _ => delabBinOp "mov"   aw w?
  | Operation.movbe _ _ _ => delabBinOp "movbe" aw w? (srcIsRm := true)
  | Operation.xor  _ _ _ => delabBinOp "xor"  aw w?
  | Operation.and  _ _ _ => delabBinOp "and"  aw w?
  | Operation.or   _ _ _ => delabBinOp "or"   aw w?
  | Operation.cmp  _ _ _ => delabBinOp "cmp"  aw w?
  | Operation.test _ _ _ => delabBinOp "test" aw w?
  | Operation.bt   _ _ _ => delabBinOp "bt"   aw w?
  | Operation.bts  _ _ _ => delabBinOp "bts"  aw w?
  | Operation.btr  _ _ _ => delabBinOp "btr"  aw w?
  | Operation.btc  _ _ _ => delabBinOp "btc"  aw w?
  -- Carry-chain and bit-count/scan
  | Operation.adcx   _ _ _ => delabRmRegOp "adcx"   aw
  | Operation.adox   _ _ _ => delabRmRegOp "adox"   aw
  | Operation.tzcnt  _ _ _ => delabRmRegOp "tzcnt"  aw
  | Operation.lzcnt  _ _ _ => delabRmRegOp "lzcnt"  aw
  | Operation.bsf    _ _ _ => delabRmRegOp "bsf"    aw
  | Operation.bsr    _ _ _ => delabRmRegOp "bsr"    aw
  | Operation.popcnt _ _ _ => delabRmRegOp "popcnt" aw
  | Operation.blsi   _ _ _ => delabRmRegOp "blsi"   aw
  | Operation.blsmsk _ _ _ => delabRmRegOp "blsmsk" aw
  | Operation.blsr   _ _ _ => delabRmRegOp "blsr"   aw
  -- Conditional move
  | Operation.cmovcc _ ccExpr _ _ =>
    let some cc := evalCondCode? ccExpr | failure
    let some ccSfx := condCodeSuffix? cc | failure
    let op := mkSuffixed `x64_cmov_op "cmov" ccSfx
    let dst ← withNaryArg 2 delabReg
    let src ← withNaryArg 3 (delabRegOrMemOperand aw)
    `(x64_instr| $op:x64_cmov_op $src:x64_operand, $dst:x64_reg)
  -- Unary arithmetic / bitwise
  | Operation.mul _ _ => delabUnaryOp "mul" aw w?
  | Operation.div _ _ => delabUnaryOp "div" aw w?
  | Operation.idiv _ _ => delabUnaryOp "idiv" aw w?
  | Operation.neg _ _ => delabUnaryOp "neg" aw w?
  | Operation.dec _ _ => delabUnaryOp "dec" aw w?
  | Operation.inc _ _ => delabUnaryOp "inc" aw w?
  | Operation.not _ _ => delabUnaryOp "not" aw w?
  -- Conditional byte-set
  | Operation.setcc _ ccExpr _ =>
    unless w? == some .W8 do failure
    let some cc := evalCondCode? ccExpr | failure
    let some ccSfx := condCodeSuffix? cc | failure
    let op := mkSuffixed `x64_set_op "set" ccSfx
    let dst ← withNaryArg 2 (delabRegOrMemOperand aw)
    `(x64_instr| $op:x64_set_op $dst:x64_operand)
  -- Signed & unsigned multiply variants
  | Operation.imul1 _ _ =>
    let op := mkSuffixed `x64_imul_op "imul" sfx
    let src ← withNaryArg 1 (delabRegOrMemOperand aw)
    ensureWidthDetermined w? #[src]
    `(x64_instr| $op:x64_imul_op $src:x64_operand)
  | Operation.imul _ dstOpt _ _ =>
    let op := mkSuffixed `x64_imul_op "imul" sfx
    match_expr dstOpt with
    | Option.none _ =>
      let dst ← withNaryArg 2 (delabRegOrMemOperand aw)
      let src ← withNaryArg 3 (delabOperand aw)
      ensureWidthDetermined w? #[src, dst]
      `(x64_instr| $op:x64_imul_op $src:x64_operand, $dst:x64_operand)
    | Option.some _ dstExpr =>
      unless dstExpr.isAppOfArity ``RegOrMem.reg 2 do failure
      let dst ← withNaryArg 1 (withAppArg (withAppArg delabReg))
      let src2 ← withNaryArg 2 (delabRegOrMemOperand aw)
      let src1 ← withNaryArg 3 (delabOperand aw)
      `(x64_instr| $op:x64_imul_op $src1:x64_operand, $src2:x64_operand, $dst:x64_reg)
    | _ => failure
  | Operation.mulx _ _ _ _ =>
    let op := mkSuffixed `x64_mulx_op "mulx" ""
    let hi ← withNaryArg 1 delabReg
    let lo ← withNaryArg 2 delabReg
    let src ← withNaryArg 3 (delabRegOrMemOperand aw)
    `(x64_instr| $op:x64_mulx_op $src:x64_operand, $lo:x64_reg, $hi:x64_reg)
  -- Extending moves
  | Operation.movsx _ wSrcExpr dstExpr srcExpr =>
    delabExtMov true aw w? wSrcExpr dstExpr srcExpr
  | Operation.movzx _ wSrcExpr dstExpr srcExpr =>
    delabExtMov false aw w? wSrcExpr dstExpr srcExpr
  -- Load effective address
  | Operation.lea _ _ _ =>
    let op := mkSuffixed `x64_lea_op "lea" ""
    let dst ← withNaryArg 1 delabReg
    let src ← withNaryArg 2 (delabMem aw)
    `(x64_instr| $op:x64_lea_op $src:x64_mem, $dst:x64_reg)
  -- Shifts, rotates & byte swap
  | Operation.shl  _ _ _ => delabShiftOp "shl" aw w?
  | Operation.shr  _ _ _ => delabShiftOp "shr" aw w?
  | Operation.sar  _ _ _ => delabShiftOp "sar" aw w?
  | Operation.rol  _ _ _ => delabShiftOp "rol" aw w?
  | Operation.ror  _ _ _ => delabShiftOp "ror" aw w?
  | Operation.rcl  _ _ _ => delabShiftOp "rcl" aw w?
  | Operation.rcr  _ _ _ => delabShiftOp "rcr" aw w?
  | Operation.shld _ _ _ _ => delabShdOp "shld" aw
  | Operation.shrd _ _ _ _ => delabShdOp "shrd" aw
  | Operation.bswap _ _ =>
    let op := mkSuffixed `x64_bswap_op "bswap" ""
    let dst ← withNaryArg 1 delabReg
    `(x64_instr| $op:x64_bswap_op $dst:x64_reg)
  | Operation.xchg _ _ _ =>
    let op := mkSuffixed `x64_xchg_op "xchg" sfx
    let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
    let src ← withNaryArg 2 delabReg
    let src : TSyntax `x64_reg_or_mem ← `(x64_reg_or_mem| $src:x64_reg)
    let src : TSyntax `x64_operand ← `(x64_operand| $src:x64_reg_or_mem)
    `(x64_instr| $op:x64_xchg_op $src:x64_operand, $dst:x64_operand)
  | Operation.rorx _ _ _ _ =>
    let op := mkSuffixed `x64_rorx_op "rorx" ""
    let dst ← withNaryArg 1 delabReg
    let src ← withNaryArg 2 (delabRegOrMemOperand aw)
    let imm := mkImm (← withNaryArg 3 delabConstExpr)
    let imm : TSyntax `x64_operand ← `(x64_operand| $imm:x64_imm)
    `(x64_instr| $op:x64_rorx_op $imm:x64_operand, $src:x64_operand, $dst:x64_reg)
  | Operation.shlx  _ _ _ _ => delabRegRmRegOp "shlx"  aw
  | Operation.shrx  _ _ _ _ => delabRegRmRegOp "shrx"  aw
  | Operation.sarx  _ _ _ _ => delabRegRmRegOp "sarx"  aw
  | Operation.bextr _ _ _ _ => delabRegRmRegOp "bextr" aw
  | Operation.bzhi  _ _ _ _ => delabRegRmRegOp "bzhi"  aw
  | Operation.andn  _ _ _ _ => delabRmRegRegOp "andn"  aw
  | Operation.pdep  _ _ _ _ => delabRmRegRegOp "pdep"  aw
  | Operation.pext  _ _ _ _ => delabRmRegRegOp "pext"  aw
  -- Stack push / pop
  | Operation.push _ _ =>
    let op := mkSuffixed `x64_push_op "push" sfx
    let src ← withNaryArg 1 (delabOperand aw)
    ensureWidthDetermined w? #[src]
    `(x64_instr| $op:x64_push_op $src:x64_operand)
  | Operation.pop _ _ =>
    let op := mkSuffixed `x64_pop_op "pop" sfx
    let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
    ensureWidthDetermined w? #[dst]
    `(x64_instr| $op:x64_pop_op $dst:x64_operand)
  -- Flag control, control flow & nop/align
  | Operation.movs _ repExpr => delabStringOp "movs" aw w? repExpr
  | Operation.stos _ repExpr => delabStringOp "stos" aw w? repExpr
  | Operation.cld _ =>
    unless w? == some .W64 do failure
    `(x64_instr| cld)
  | Operation.std _ =>
    unless w? == some .W64 do failure
    `(x64_instr| std)
  | Operation.cbw _ =>
    match w? with
    | some .W16 => `(x64_instr| cbw)
    | some .W32 => `(x64_instr| cwde)
    | some .W64 => `(x64_instr| cdqe)
    | _ => failure
  | Operation.cwd _ =>
    match w? with
    | some .W16 => `(x64_instr| cwd)
    | some .W32 => `(x64_instr| cdq)
    | some .W64 => `(x64_instr| cqo)
    | _ => failure
  | Operation.ret _ =>
    unless w? == some .W64 do failure
    `(x64_instr| ret)
  | Operation.call _ _ =>
    unless w? == some .W64 do failure
    let target ← withNaryArg 1 (delabRelTarget aw)
    `(x64_instr| call $target:x64_target)
  | Operation.jmp _ _ =>
    unless w? == some .W64 do failure
    let target ← withNaryArg 1 (delabRelTarget aw)
    `(x64_instr| jmp $target:x64_target)
  | Operation.jcc _ ccExpr _ =>
    unless w? == some .W64 do failure
    let some cc := evalCondCode? ccExpr | failure
    let some ccSfx := condCodeSuffix? cc | failure
    let op := mkSuffixed `x64_jcc_op "j" ccSfx
    let lbl ← withNaryArg 2 delabIdent
    `(x64_instr| $op:x64_jcc_op $lbl:x64_ident)
  | Operation.jrcxz _ _ =>
    unless w? == some .W64 do failure
    let lbl ← withNaryArg 1 delabIdent
    match aw with
    | .W64 => `(x64_instr| jrcxz $lbl:x64_ident)
    | .W32 =>
      modify ({ · with hasAddrReg := true })
      `(x64_instr| jecxz $lbl:x64_ident)
    | .W16 =>
      modify ({ · with hasAddrReg := true })
      `(x64_instr| jcxz $lbl:x64_ident)
    | _ => failure
  | Operation.loop _ condExpr _ =>
    unless w? == some .W64 do failure
    let some cond := evalZfCondOpt? condExpr | failure
    let stem := match cond with | none => "loop" | some .e => "loope" | some .ne => "loopne"
    let sfx ← match aw with
      | .W64 => pure ""
      | .W32 =>
        modify ({ · with hasAddrReg := true })
        pure "l"
      | .W16 =>
        modify ({ · with hasAddrReg := true })
        pure "w"
      | _ => failure
    let op := mkSuffixed `x64_loop_op stem sfx
    let lbl ← withNaryArg 2 delabIdent
    `(x64_instr| $op:x64_loop_op $lbl:x64_ident)
  | Operation.nop _ =>
    unless w? == some .W64 do failure
    `(x64_instr| nop)
  | Operation.kmov _ _ _ =>
    let some w := w? | failure
    let op := mkSuffixed `x64_kmov_op "kmov" (laneSuffix w)
    let dst ← withNaryArg 1 (delabKOperand aw w)
    let src ← withNaryArg 2 (delabKOperand aw w)
    `(x64_instr| $op:x64_kmov_op $src:x64_koperand, $dst:x64_koperand)
  | Operation.prefetch _ hintExpr _ =>
    unless w? == some .W64 do failure
    let op ← match_expr hintExpr with
      | PrefetchLevel.t0  => `(x64_prefetch_op| prefetcht0)
      | PrefetchLevel.t1  => `(x64_prefetch_op| prefetcht1)
      | PrefetchLevel.t2  => `(x64_prefetch_op| prefetcht2)
      | PrefetchLevel.nta => `(x64_prefetch_op| prefetchnta)
      | _                 => failure
    let src ← withNaryArg 2 (delabMem aw)
    `(x64_instr| $op:x64_prefetch_op $src:x64_mem)
  | _ => failure

private def avxOperandDeterminesWidth (stx : TSyntax `x64_avx_operand) : Bool :=
  match stx with
  | `(x64_avx_operand| $_:x64_avx_reg) => true
  | `(x64_avx_operand| ❰ $_ ❱)         => true
  | _                                  => false

private def evalOptWidth? (e : Expr) : Option (Option Width) :=
  match_expr e with
  | Option.none _ => some none
  | Option.some _ wExpr => some <$> evalWidth? wExpr
  | _ => none

private def delabAvxBinOp (op : TSyntax `x64_avx_op) (aw : Width) (first : Nat := 1)
    (maskArg? : Option Nat := none) : X64DelabM (TSyntax `x64_instr) := do
  let dst ← withNaryArg first (delabAvxRegOrMem aw)
  let src ← withNaryArg (first + 1) (delabAvxRegOrMem aw)
  let mask? ← match maskArg? with
    | some idx => withNaryArg idx delabAvxMask
    | none => pure none
  unless avxOperandDeterminesWidth src || avxOperandDeterminesWidth dst do failure
  `(x64_instr| $op:x64_avx_op $src:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?)

private def delabAvxImmOp (op : TSyntax `x64_avx_imm_op) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let dst ← withNaryArg 1 (delabAvxRegOrMem aw)
  let src ← withNaryArg 2 (delabAvxRegOrMem aw)
  let imm := mkImm (← withNaryArg 3 delabConstExpr)
  unless avxOperandDeterminesWidth src || avxOperandDeterminesWidth dst do failure
  `(x64_instr| $op:x64_avx_imm_op $imm:x64_imm, $src:x64_avx_operand, $dst:x64_avx_operand)

/-- Delaborate the destination and the two sources of a 3-operand `AvxOperation`, one of which must
    determine the operation width. The destination is argument `first` of the constructor. -/
private def delabAvx3Operands (aw : Width) (first : Nat := 1) :
    X64DelabM (TSyntax `x64_avx_operand × TSyntax `x64_avx_operand × TSyntax `x64_avx_operand) := do
  let dst ← withNaryArg first (delabAvxRegOrMem aw)
  let src1 ← withNaryArg (first + 1) (delabAvxRegOrMem aw)
  let src2 ← withNaryArg (first + 2) (delabAvxRegOrMem aw)
  unless [src2, src1, dst].any avxOperandDeterminesWidth do failure
  return (dst, src1, src2)

private def delabAvx3Op (op : TSyntax `x64_avx3_op) (aw : Width) (maskArg? : Option Nat := none) :
    X64DelabM (TSyntax `x64_instr) := do
  let (dst, src1, src2) ← delabAvx3Operands aw
  let mask? ← match maskArg? with
    | some idx => withNaryArg idx delabAvxMask
    | none => pure none
  `(x64_instr| $op:x64_avx3_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?)

private def delabAvx3Bitwise (stem : String) (laneWExpr maskExpr : Expr) (aw : Width) :
    X64DelabM (TSyntax `x64_instr) := do
  match evalOptWidth? laneWExpr with
  | some none =>
    unless maskExpr.isConstOf ``AvxMask.none do failure
    delabAvx3Op (mkSuffixed `x64_avx3_op stem "") aw
  | some (some n) =>
    unless n == .W32 || n == .W64 do failure
    delabAvx3Op (mkSuffixed `x64_avx3_op stem (laneSuffix n)) aw (maskArg? := some 5)
  | none => failure

private def delabAvx3ImmOp (op : TSyntax `x64_avx3_imm_op) (aw : Width) (first : Nat := 1)
    (masked : Bool := false) : X64DelabM (TSyntax `x64_instr) := do
  let (dst, src1, src2) ← delabAvx3Operands aw (first := first)
  let imm := mkImm (← withNaryArg (first + 3) delabConstExpr)
  let mask? ← if masked then withNaryArg (first + 4) delabAvxMask else pure none
  `(x64_instr| $op:x64_avx3_imm_op $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?)

/-- The suffix of a packed mnemonic for the lane width `nExpr`, which must be one of `allowed`. -/
private def delabLaneSuffix (nExpr : Expr) (allowed : List Width) : DelabM String := do
  let some n := evalWidth? nExpr | failure
  unless allowed.contains n do failure
  return laneSuffix n

/-- The suffix of an unpack mnemonic for the lane width `nExpr`. -/
private def delabUnpackSuffix (nExpr : Expr) : DelabM String := do
  let some n := evalWidth? nExpr | failure
  return match n with | .W8 => "bw" | .W16 => "wd" | .W32 => "dq" | .W64 => "qdq"

private def delabPcmpStem (pfx : String) (ccExpr sExpr : Expr) : DelabM String := do
  match_expr sExpr with
  | Signedness.signed => pure ()
  | _ => failure
  match_expr ccExpr with
  | PcmpCondCode.eq  => return s!"{pfx}eq"
  | PcmpCondCode.nle => return s!"{pfx}gt"
  | PcmpCondCode.gt  => return s!"{pfx}gt"
  | _                => failure

private def delabVpcmpMaskStem (ccExpr : Expr) (signed : Bool) : DelabM String :=
  match_expr ccExpr with
  | PcmpCondCode.eq  => return "vpcmpeq"
  | PcmpCondCode.lt  => return "vpcmplt"
  | PcmpCondCode.le  => return "vpcmple"
  | PcmpCondCode.neq => return "vpcmpneq"
  | PcmpCondCode.nlt => return "vpcmpnlt"
  | PcmpCondCode.nle => return if signed then "vpcmpgt" else "vpcmpnle"
  | PcmpCondCode.gt  => return if signed then "vpcmpgt" else "vpcmpnle"
  | _                => failure

private def delabAvxLaneOp (stem sfx : String) (aw : Width) (first : Nat := 2) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_avx_lane_op stem sfx
  let dst ← withNaryArg first (delabAvxRegOrMem aw)
  let src ← withNaryArg (first + 1) (delabAvxRegOrMem aw)
  unless avxOperandDeterminesWidth src || avxOperandDeterminesWidth dst do failure
  `(x64_instr| $op:x64_avx_lane_op $src:x64_avx_operand, $dst:x64_avx_operand)

private def delabAvx3LaneOp (stem sfx : String) (aw : Width) (first : Nat := 2) (masked : Bool := false) :
    X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_avx3_lane_op stem sfx
  let (dst, src1, src2) ← delabAvx3Operands aw (first := first)
  let mask? ← if masked then withNaryArg (first + 3) delabAvxMask else pure none
  `(x64_instr| $op:x64_avx3_lane_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?)

private def delabAvx3LaneImmOp (stem sfx : String) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_avx3_lane_imm_op stem sfx
  let (dst, src1, src2) ← delabAvx3Operands aw (first := 2)
  let imm := mkImm (← withNaryArg 5 delabConstExpr)
  let mask? ← withNaryArg 6 delabAvxMask
  `(x64_instr| $op:x64_avx3_lane_imm_op $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?)

private def delabSseShiftOp (stem : String) (nExpr : Expr) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_sse_shift_op stem (← delabLaneSuffix nExpr [.W16, .W32, .W64])
  let dst ← withNaryArg 2 (delabAvxRegOrMem aw)
  let count ← withNaryArg 3 (delabAvxShiftCount aw)
  unless avxOperandDeterminesWidth dst do failure
  `(x64_instr| $op:x64_sse_shift_op $count:x64_avx_shift_count, $dst:x64_avx_operand)

private def delabAvxShiftOp (stem : String) (nExpr : Expr) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_avx_shift_op stem (← delabLaneSuffix nExpr [.W16, .W32, .W64])
  let dst ← withNaryArg 2 (delabAvxRegOrMem aw)
  let src ← withNaryArg 3 (delabAvxRegOrMem aw)
  let count ← withNaryArg 4 (delabAvxShiftCount aw)
  let mask? ← withNaryArg 5 delabAvxMask
  unless avxOperandDeterminesWidth src || avxOperandDeterminesWidth dst do failure
  `(x64_instr| $op:x64_avx_shift_op $count:x64_avx_shift_count, $src:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?)

private def delabMovGpOp (nExpr : Expr) : DelabM (TSyntax `x64_mov_gp_op) := do
  match evalWidth? nExpr with
  | some .W32 => `(x64_mov_gp_op| movd)
  | some .W64 => `(x64_mov_gp_op| movq)
  | _         => failure

private def delabVmovGpOp (nExpr : Expr) : DelabM (TSyntax `x64_vmov_gp_op) := do
  match evalWidth? nExpr with
  | some .W32 => `(x64_vmov_gp_op| vmovd)
  | some .W64 => `(x64_vmov_gp_op| vmovq)
  | _         => failure

/-- Delaborate an `AvxOperation w` inside `Instr.avx aw w op` into an `x64_instr`. -/
private def delabAvxOperation (aw : Width) (w? : Option AvxWidth) : X64DelabM (TSyntax `x64_instr) := do
  match_expr ← getExpr with
  | AvxOperation.movups  _ _ _ => delabAvxBinOp (mkSuffixed `x64_avx_op "movu"  "ps") aw
  | AvxOperation.vmovups _ _ _ _ => delabAvxBinOp (mkSuffixed `x64_avx_op "vmovu" "ps") aw (maskArg? := some 3)
  | AvxOperation.movaps  _ _ _ => delabAvxBinOp (mkSuffixed `x64_avx_op "mova"  "ps") aw
  | AvxOperation.vmovaps _ _ _ _ => delabAvxBinOp (mkSuffixed `x64_avx_op "vmova" "ps") aw (maskArg? := some 3)
  | AvxOperation.vmovdqa _ _ _ laneWExpr maskExpr =>
    match evalOptWidth? laneWExpr with
    | some none =>
      unless maskExpr.isConstOf ``AvxMask.none do failure
      delabAvxBinOp (mkSuffixed `x64_avx_op "vmovdqa" "") aw
    | some (some n) =>
      unless n == .W32 || n == .W64 do failure
      delabAvxBinOp (mkSuffixed `x64_avx_op "vmovdqa" (toString n.bits)) aw (maskArg? := some 4)
    | none => failure
  | AvxOperation.addps   _ _ _ => delabAvxBinOp (mkSuffixed `x64_avx_op "add"   "ps") aw
  | AvxOperation.subps   _ _ _ => delabAvxBinOp (mkSuffixed `x64_avx_op "sub"   "ps") aw
  | AvxOperation.movdqu      _ _ _ => delabAvxBinOp (← `(x64_avx_op| movdqu))          aw
  | AvxOperation.vmovdqu _ _ _ laneWExpr maskExpr =>
    match evalOptWidth? laneWExpr with
    | some none =>
      unless maskExpr.isConstOf ``AvxMask.none do failure
      delabAvxBinOp (mkSuffixed `x64_avx_op "vmovdqu" "") aw
    | some (some n) =>
      delabAvxBinOp (mkSuffixed `x64_avx_op "vmovdqu" (toString n.bits)) aw (maskArg? := some 4)
    | none => failure
  | AvxOperation.movdqa      _ _ _ => delabAvxBinOp (← `(x64_avx_op| movdqa))      aw
  | AvxOperation.padd _ nExpr _ _ =>
    delabAvxLaneOp "padd" (← delabLaneSuffix nExpr [.W8, .W16, .W32, .W64]) aw
  | AvxOperation.pcmp _ ccExpr sExpr nExpr _ _ =>
    delabAvxLaneOp (← delabPcmpStem "pcmp" ccExpr sExpr) (← delabLaneSuffix nExpr [.W8, .W16, .W32, .W64]) aw (first := 4)
  | AvxOperation.punpckl _ nExpr _ _ => delabAvxLaneOp "punpckl" (← delabUnpackSuffix nExpr) aw
  | AvxOperation.punpckh _ nExpr _ _ => delabAvxLaneOp "punpckh" (← delabUnpackSuffix nExpr) aw
  | AvxOperation.pshufb      _ _ _ => delabAvxBinOp (← `(x64_avx_op| pshufb))      aw
  | AvxOperation.pand        _ _ _ => delabAvxBinOp (← `(x64_avx_op| pand))        aw
  | AvxOperation.pandn       _ _ _ => delabAvxBinOp (← `(x64_avx_op| pandn))       aw
  | AvxOperation.por         _ _ _ => delabAvxBinOp (← `(x64_avx_op| por))         aw
  | AvxOperation.pxor        _ _ _ => delabAvxBinOp (← `(x64_avx_op| pxor))        aw
  | AvxOperation.sha256rnds2 _ _ _ =>
    unless w? == some .W128 do failure
    let dst ← withNaryArg 1 (delabAvxRegOrMem aw)
    let src ← withNaryArg 2 (delabAvxRegOrMem aw)
    unless [src, dst].any avxOperandDeterminesWidth do failure
    let xmm0 ← `(x64_avx_reg| %xmm0)
    `(x64_instr| sha256rnds2 $xmm0:x64_avx_reg, $src:x64_avx_operand, $dst:x64_avx_operand)
  | AvxOperation.sha256msg1  _ _ _ =>
    unless w? == some .W128 do failure
    delabAvxBinOp (← `(x64_avx_op| sha256msg1)) aw
  | AvxOperation.sha256msg2  _ _ _ =>
    unless w? == some .W128 do failure
    delabAvxBinOp (← `(x64_avx_op| sha256msg2)) aw
  | AvxOperation.vpadd _ nExpr _ _ _ _ =>
    delabAvx3LaneOp "vpadd" (← delabLaneSuffix nExpr [.W8, .W16, .W32, .W64]) aw (masked := true)
  | AvxOperation.vpshufb  _ _ _ _ _ => delabAvx3Op (← `(x64_avx3_op| vpshufb)) aw (maskArg? := some 4)
  | AvxOperation.vpermi2 _ nExpr _ _ _ _ =>
    delabAvx3LaneOp "vpermi2" (← delabLaneSuffix nExpr [.W8, .W16, .W32, .W64]) aw (masked := true)
  | AvxOperation.vpunpckl _ nExpr _ _ _ _ =>
    delabAvx3LaneOp "vpunpckl" (← delabUnpackSuffix nExpr) aw (masked := true)
  | AvxOperation.vpunpckh _ nExpr _ _ _ _ =>
    delabAvx3LaneOp "vpunpckh" (← delabUnpackSuffix nExpr) aw (masked := true)
  | AvxOperation.vpand  _ _ _ _ l m => delabAvx3Bitwise "vpand"  l m aw
  | AvxOperation.vpandn _ _ _ _ l m => delabAvx3Bitwise "vpandn" l m aw
  | AvxOperation.vpor   _ _ _ _ l m => delabAvx3Bitwise "vpor"   l m aw
  | AvxOperation.vpxor  _ _ _ _ l m => delabAvx3Bitwise "vpxor"  l m aw
  | AvxOperation.vpcmp _ ccExpr sExpr nExpr dstExpr _ _ maskExpr =>
    match_expr dstExpr with
    | AvxCmpDst.avx _ _ =>
      unless maskExpr.isAppOfArity ``Option.none 1 do failure
      let op := mkSuffixed `x64_vpcmp_op (← delabPcmpStem "vpcmp" ccExpr sExpr)
        (← delabLaneSuffix nExpr [.W8, .W16, .W32, .W64])
      let dst ← withNaryArg 4 (withAppArg delabAvxReg)
      let src1 ← withNaryArg 5 (delabAvxRegOrMem aw)
      let src2 ← withNaryArg 6 (delabAvxRegOrMem aw)
      `(x64_instr| $op:x64_vpcmp_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_reg)
    | AvxCmpDst.k _ _ =>
      let (signed, signSfx) ← match_expr sExpr with
        | Signedness.signed => pure (true, "")
        | Signedness.unsigned => pure (false, "u")
        | _ => failure
      let stem ← delabVpcmpMaskStem ccExpr signed
      let op := mkSuffixed `x64_vpcmp_op stem (signSfx ++ (← delabLaneSuffix nExpr [.W8, .W16, .W32, .W64]))
      let dst ← withNaryArg 4 (withAppArg delabKReg)
      let src1 ← withNaryArg 5 (delabAvxRegOrMem aw)
      let src2 ← withNaryArg 6 (delabAvxRegOrMem aw)
      let mask? ← withNaryArg 7 delabOptKMask
      unless avxOperandDeterminesWidth src2 || avxOperandDeterminesWidth src1 do failure
      `(x64_instr| $op:x64_vpcmp_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_kreg $[$mask?:x64_avx_mask]?)
    | _ => failure
  | AvxOperation.vperm _ nExpr _ _ _ _ =>
    delabAvx3LaneOp "vperm" (← delabLaneSuffix nExpr [.W8, .W16, .W32, .W64]) aw (masked := true)
  | AvxOperation.pshufd    _ _ _ _ => delabAvxImmOp (← `(x64_avx_imm_op| pshufd))    aw
  | AvxOperation.palignr   _ _ _ _ => delabAvxImmOp (← `(x64_avx_imm_op| palignr))   aw
  | AvxOperation.pblendw   _ _ _ _ => delabAvxImmOp (← `(x64_avx_imm_op| pblendw))   aw
  | AvxOperation.pclmulqdq _ _ _ _ => delabAvxImmOp (← `(x64_avx_imm_op| pclmulqdq)) aw
  | AvxOperation.vpror _ nExpr _ _ _ _ =>
    let op := mkSuffixed `x64_avx_lane_imm_op "vpror" (← delabLaneSuffix nExpr [.W32, .W64])
    let dst ← withNaryArg 2 (delabAvxRegOrMem aw)
    let src ← withNaryArg 3 (delabAvxRegOrMem aw)
    let imm := mkImm (← withNaryArg 4 delabConstExpr)
    let mask? ← withNaryArg 5 delabAvxMask
    unless avxOperandDeterminesWidth src || avxOperandDeterminesWidth dst do failure
    `(x64_instr| $op:x64_avx_lane_imm_op $imm:x64_imm, $src:x64_avx_operand, $dst:x64_avx_operand $[$mask?:x64_avx_mask]?)
  | AvxOperation.psll _ nExpr _ _ => delabSseShiftOp "psll" nExpr aw
  | AvxOperation.psrl _ nExpr _ _ => delabSseShiftOp "psrl" nExpr aw
  | AvxOperation.vpsll _ nExpr _ _ _ _ => delabAvxShiftOp "vpsll" nExpr aw
  | AvxOperation.vpsrl _ nExpr _ _ _ _ => delabAvxShiftOp "vpsrl" nExpr aw
  | AvxOperation.vpternlog _ nExpr _ _ _ _ _ =>
    delabAvx3LaneImmOp "vpternlog" (← delabLaneSuffix nExpr [.W32, .W64]) aw
  | AvxOperation.vshufps    _ _ _ _ _ _ => delabAvx3ImmOp (← `(x64_avx3_imm_op| vshufps))    aw (masked := true)
  | AvxOperation.vpclmulqdq _ _ _ _ _ => delabAvx3ImmOp (← `(x64_avx3_imm_op| vpclmulqdq)) aw
  | AvxOperation.vinserti64x4 _ _ _ _ _ _ =>
    unless w? == some .W512 do failure
    delabAvx3ImmOp (← `(x64_avx3_imm_op| vinserti64x4)) aw (masked := true)
  | AvxOperation.vperm2i128 _ _ _ _ _ =>
    unless w? == some .W256 do failure
    delabAvx3ImmOp (← `(x64_avx3_imm_op| vperm2i128)) aw
  | AvxOperation.movFromAvx _ nExpr _ _ =>
    unless w? == some .W128 do failure
    let op ← delabMovGpOp nExpr
    let dst ← withNaryArg 2 (delabRegOrMemOperand aw)
    let src ← withNaryArg 3 delabAvxReg
    `(x64_instr| $op:x64_mov_gp_op $src:x64_avx_reg, $dst:x64_operand)
  | AvxOperation.movToAvx _ nExpr _ _ =>
    unless w? == some .W128 do failure
    let op ← delabMovGpOp nExpr
    let dst ← withNaryArg 2 delabAvxReg
    let src ← withNaryArg 3 (delabRegOrMemOperand aw)
    `(x64_instr| $op:x64_mov_gp_op $src:x64_operand, $dst:x64_avx_reg)
  | AvxOperation.vmovq _ _ _ =>
    unless w? == some .W128 do failure
    let op ← `(x64_vmov_gp_op| vmovq)
    let dst ← withNaryArg 1 delabAvxReg
    let src ← withNaryArg 2 delabAvxReg
    `(x64_instr| $op:x64_vmov_gp_op $src:x64_avx_reg, $dst:x64_avx_reg)
  | AvxOperation.vmovOut _ nExpr _ _ =>
    unless w? == some .W128 do failure
    let op ← delabVmovGpOp nExpr
    let dst ← withNaryArg 2 (delabRegOrMemOperand aw)
    let src ← withNaryArg 3 delabAvxReg
    `(x64_instr| $op:x64_vmov_gp_op $src:x64_avx_reg, $dst:x64_operand)
  | AvxOperation.vmovIn _ nExpr _ _ =>
    unless w? == some .W128 do failure
    let op ← delabVmovGpOp nExpr
    let dst ← withNaryArg 2 delabAvxReg
    let src ← withNaryArg 3 (delabRegOrMemOperand aw)
    `(x64_instr| $op:x64_vmov_gp_op $src:x64_operand, $dst:x64_avx_reg)
  | AvxOperation.vzeroupper _ =>
    unless w? == some .W128 do failure
    `(x64_instr| vzeroupper)
  | _ => failure

/-- Delaborate an `Instr` into an `x64_instr`. Fails for open or non-canonical instructions so the enclosing
    `delabDirective` falls back to `❰t❱`. -/
def delabInstr : DelabM (TSyntax `x64_instr) := do
  let act : X64DelabM (TSyntax `x64_instr) := do
    match_expr ← getExpr with
    | Instr.regular awExpr wExpr _ =>
      let some aw := evalWidth? awExpr | failure
      let w? := evalWidth? wExpr
      withNaryArg 2 (delabOperation aw w?)
    | Instr.avx awExpr wExpr _ =>
      let some aw := evalWidth? awExpr | failure
      let w? := evalAvxWidth? wExpr
      withNaryArg 2 (delabAvxOperation aw w?)
    | _ => failure
  let (stx, st) ← act.run {}
  unless st.hasAddrReg || evalWidth? ((← getExpr).getArg! 0) == some Width.W64 do failure
  annotateStx stx

-- ============================================================================
-- Directive & Program Delaboration
-- ============================================================================

/-- Delaborate a `Directive` into concrete assembly syntax, failing on open or unsupported terms. -/
private def delabDirectiveCore : DelabM (TSyntax `x64_directive) := do
  match_expr ← getExpr with
  | Kraken.Directive.label _ _ _ =>
    let lbl ← withAppArg delabIdent
    annotateStx (← `(x64_directive| $lbl:x64_ident :))
  | Kraken.Directive.instr _ _ _ =>
    let ins ← withAppArg delabInstr
    annotateStx (← `(x64_directive| $ins:x64_instr))
  | Kraken.Directive.word _ _ bytesExpr _ =>
    let some bytes := evalNat? bytesExpr | failure
    let c ← withAppArg delabConstExpr
    match bytes with
    | 2 => annotateStx (← `(x64_directive| .short $c:x64_const))
    | 4 => annotateStx (← `(x64_directive| .long $c:x64_const))
    | 8 => annotateStx (← `(x64_directive| .quad $c:x64_const))
    | _ => failure
  | Kraken.Directive.align _ _ alignExpr padOpt =>
    let some align := evalNat? alignExpr | failure
    let alignStx := Syntax.mkNumLit (toString align)
    match_expr padOpt with
    | Option.none _ =>
      annotateStx (← `(x64_directive| .align $alignStx:num))
    | Option.some _ padExpr =>
      let some pad := evalNat? padExpr | failure
      let padStx := Syntax.mkNumLit (toString pad)
      annotateStx (← `(x64_directive| .align $alignStx:num, $padStx:num))
    | _ => failure
  | Kraken.Directive.nop _ _ szOpt =>
    match_expr szOpt with
    | Option.none _ =>
      annotateStx (← `(x64_directive| .nop))
    | Option.some _ szExpr =>
      let some sz := evalNat? szExpr | failure
      let szStx := Syntax.mkNumLit (toString sz)
      annotateStx (← `(x64_directive| .nop $szStx:num))
    | _ => failure
  | Kraken.Directive.nops _ _ bytesExpr =>
    let some bytes := evalNat? bytesExpr | failure
    let bytesStx := Syntax.mkNumLit (toString bytes)
    annotateStx (← `(x64_directive| .nops $bytesStx:num))
  | _ => failure

/-- Delaborate a `Directive` into an `x64_directive`, falling back to `❰t❱` for open or non-canonical terms. -/
def delabDirective : DelabM (TSyntax `x64_directive) := do
  try
    delabDirectiveCore
  catch _ =>
    let t ← delab
    annotateStx (← `(x64_directive| ❰ $t ❱))

/-- Delaborate the spine of a `List Directive`, returning its delaborated directives and any non-`[]` tail. -/
private partial def delabDirectiveListSpine :
    DelabM (Array (TSyntax `x64_directive) × Option Term) := do
  match_expr ← getExpr with
  | List.cons _ _ _ =>
    let hd ← withAppFn (withAppArg delabDirective)
    let (tl, tail?) ← withAppArg delabDirectiveListSpine
    return (#[hd] ++ tl, tail?)
  | List.nil _ =>
    return (#[], none)
  | _ =>
    return (#[], some (← delab))

@[app_delab Kraken.Directive.instr, app_delab Kraken.Directive.label, app_delab Kraken.Directive.byteArray,
  app_delab Kraken.Directive.word, app_delab Kraken.Directive.align, app_delab Kraken.Directive.nop,
  app_delab Kraken.Directive.nops]
def delabDirective' : Delab := do
  if ← getPPOption getPPExplicit then failure
  let stx ← delabDirectiveCore
  `(⸨dir| $stx ⸩)

/-- Output-only unexpander syntax for sized directives. -/
syntax "⸨dir " term "| " x64_directive " ⸩" : term

@[app_unexpander Kraken.Sized.mk]
def sizedUnexpander : Unexpander
  | `($_ $dir $sz) => do
    let `(⸨dir| $dir⸩) := dir | throw ()
    let i ← match sz with
      | `(Kraken.Layout.size $i) | `(Layout.size $i) | `(size $i) => pure i
      | _ => throw ()
    `(⸨dir $i | $dir ⸩)
  | _ => throw ()

/-- Delaborate a non-empty `List Directive` (`Program`) into a `⸨prog| ...⸩` block (or `⸨prog| ...⸩ ++ tail`
    when the list ends in an open tail). -/
@[app_delab List.cons]
def delabProgram : Delab := do
  if ← getPPOption getPPExplicit then failure
  match ← getExpr with
  | mkApp3 (.const ``List.cons _) (.const ``Directive _) _ _
  | mkApp3 (.const ``List.cons _) (mkApp2 (.const ``Kraken.Directive _) (.const ``Instr _) _) _ _ =>
    let (dirs, tail?) ← delabDirectiveListSpine
    let prog ← `(x64_prog| $dirs:x64_directive*)
    let listing ← annotateTermInfo (← `(⸨prog| $prog:x64_prog⸩))
    match tail? with
    | none => return listing
    | some tail => `($listing ++ $tail)
  | _ => failure

-- ============================================================================
-- Standalone Embeddings (`⸨instr|`, `⸨operand|`, `⸨mem|`, `⸨reg|`, `⸨const|`)
-- ============================================================================

/-! Values that are not part of a larger directive or program delaborate to their standalone embedding.
These delaborators only fire on closed (canonical) values, so that the fallback to `❰t❱` of the
delaborators they reuse, which delaborates the same expression again, is never reached. -/

/-- `⸨instr| ... ⸩` for an `Instr`. -/
@[app_delab Instr.regular, app_delab Instr.avx]
def delabInstrEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  let i ← delabInstr
  annotateTermInfo (← `(⸨instr| $i ⸩))

/-- `⸨operand| ... ⸩` for an `Operand w` that is a register, a memory operand at 64-bit address width, or
    an immediate. -/
@[app_delab Operand.regOrMem, app_delab Operand.imm]
def delabOperandEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  let act : X64DelabM (TSyntax `x64_operand) := do
    match_expr ← getExpr with
    | Operand.regOrMem _ _ =>
      let rm ← withAppArg (delabRegOrMem .W64)
      `(x64_operand| $rm:x64_reg_or_mem)
    | Operand.imm _ _ =>
      let imm := mkImm (← withAppArg delabConstExpr)
      `(x64_operand| $imm:x64_imm)
    | _ => failure
  let o ← act.run' {}
  annotateTermInfo (← `(⸨operand| $o ⸩))

/-- `⸨mem| ... ⸩` for an `AddrExpr`, whose registers are printed at 64-bit address width (the width that
    `⸨mem| ... ⸩` elaborates them at). -/
@[app_delab AddrExpr.mk]
def delabAddrExprEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  let m ← (delabMem .W64).run' {}
  annotateTermInfo (← `(⸨mem| $m ⸩))

/-- `⸨reg| ... ⸩` for a concrete `Reg w` or `AvxReg w`. -/
@[app_delab Reg.low, app_delab Reg.ah, app_delab Reg.bh, app_delab Reg.ch, app_delab Reg.dh,
  app_delab AvxReg.xmm, app_delab AvxReg.ymm, app_delab AvxReg.zmm]
def delabRegEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  let e ← getExpr
  if (evalReg? e).isSome then
    let r ← delabReg
    annotateTermInfo (← `(⸨reg| $r:x64_reg ⸩))
  else if (evalAvxReg? e).isSome then
    let r ← delabAvxReg
    annotateTermInfo (← `(⸨reg| $r:x64_avx_reg ⸩))
  else failure

/-- Whether `delabConstExpr` delaborates the `ConstExpr` `e` without falling back to `❰t❱` at its root:
    integer literals, labels that are identifiers, and the sums and differences of `x64_const`. -/
private def isConcreteConstExpr (e : Expr) : Bool :=
  let isInt (e : Expr) := e.isAppOfArity ``ConstExpr.int64 1 && (evalInt64? e.appArg!).isSome
  let isLabel (e : Expr) := e.isAppOfArity ``ConstExpr.label 1
  match_expr e with
  | ConstExpr.int64 _ => isInt e
  | ConstExpr.label lbl => if let .lit (.strVal s) := lbl then isAsmIdent s else false
  | ConstExpr.add a b => isLabel a && isInt b
  | ConstExpr.sub a b => isLabel a && (isInt b || isLabel b)
  | _ => false

/-- `⸨const| ... ⸩` for a `ConstExpr` written in `x64_const`. -/
@[app_delab ConstExpr.int64, app_delab ConstExpr.label, app_delab ConstExpr.add, app_delab ConstExpr.sub]
def delabConstExprEmbedding : Delab := do
  if ← getPPOption getPPExplicit then failure
  unless isConcreteConstExpr (← getExpr) do failure
  let c ← delabConstExpr
  annotateTermInfo (← `(⸨const| $c ⸩))

end

end Kraken.X64.Parser
