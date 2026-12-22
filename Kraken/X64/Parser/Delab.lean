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
      | _ => failure)
    (do
      let t ← delab
      annotateStx (← `(x64_avx_operand| ❰ $t ❱)))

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

/-- Delaborate a `RelRegOrMem` branch target into an `x64_operand`, falling back to `❰t❱` for open terms. -/
def delabRelTarget (aw : Width) : X64DelabM (TSyntax `x64_operand) :=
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
          annotateStx (← `(x64_operand| $id:x64_ident))
        | _ => failure
      | RelRegOrMem.reg _ =>
        unless aw == .W64 do failure
        let r ← withAppArg delabReg
        annotateStx (← `(x64_operand| $r:x64_reg))
      | RelRegOrMem.mem mExpr =>
        match_expr mExpr with
        | AddrExpr.mk baseOpt _ _ =>
          unless baseOpt.isAppOfArity ``Option.some 2 do failure
          let m ← withAppArg (delabMem aw)
          annotateStx (← `(x64_operand| $m:x64_mem))
        | _ => failure
      | _ => failure)
    (do
      unless aw == .W64 do failure
      let t ← delab
      annotateStx (← `(x64_operand| ❰ $t ❱)))

-- ============================================================================
-- Mnemonic Suffixes & Width Inference Checks
-- ============================================================================

private def widthSuffix : Option Width → String
  | none => "" | some .W8 => "b" | some .W16 => "w" | some .W32 => "l" | some .W64 => "q"

private def condCodeSuffix : CondCode → String
  | .o => "o" | .no => "no" | .z => "z" | .nz => "nz" | .c => "b" | .nc => "ae" | .a => "a"
  | .be => "be" | .s => "s" | .ns => "ns" | .p => "p" | .np => "np" | .l => "l" | .ge => "ge"
  | .le => "le" | .g => "g"

private def delabCondCode (e : Expr) : DelabM String := do
  let some cc := evalCondCode? e | failure
  return condCodeSuffix cc

private def delabRegOp : DelabM (TSyntax `x64_operand) := do
  let r ← delabReg
  let rm ← `(x64_reg_or_mem| $r:x64_reg)
  `(x64_operand| $rm:x64_reg_or_mem)

private def delabMemOp (aw : Width) : X64DelabM (TSyntax `x64_operand) := do
  let m ← delabMem aw
  let rm ← `(x64_reg_or_mem| $m:x64_mem)
  `(x64_operand| $rm:x64_reg_or_mem)

private def delabImmOp : DelabM (TSyntax `x64_operand) := do
  let imm := mkImm (← delabConstExpr)
  `(x64_operand| $imm:x64_imm)

private def extMovSuffix? (isSigned : Bool) (wSrc wDst : Width) : Option String :=
  match wSrc, wDst with
  | .W8,  .W16 => some "bw" | .W8,  .W32 => some "bl" | .W8,  .W64 => some "bq"
  | .W16, .W32 => some "wl" | .W16, .W64 => some "wq"
  | .W32, .W64 => if isSigned then some "lq" else none
  | _,    _    => none

/-- Whether an `x64_operand` syntax node determines the instruction's operation width during elaboration
    (registers and `❰t❱` antiquotations do; concrete memory and immediate operands do not). -/
private def operandDeterminesWidth : TSyntax `x64_operand → Bool
  | `(x64_operand| $_:x64_reg) | `(x64_operand| ❰ $_ ❱) => true
  | _ => false

/-- Check that an instruction with a symbolic operation width `w? == none` has at least one operand that
    determines the width. -/
private def ensureWidthDetermined (w? : Option Width) (ops : Array (TSyntax `x64_operand)) : X64DelabM Unit := do
  if w?.isNone && !ops.any operandDeterminesWidth then failure

-- ============================================================================
-- Instruction Delaboration
-- ============================================================================

private def delabUnaryOp (stem sfx : String) (w? : Option Width)
    (delabArg : X64DelabM (TSyntax `x64_operand)) (argIdx : Nat := 1) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_unary_op stem sfx
  let dst ← withNaryArg argIdx delabArg
  ensureWidthDetermined w? #[dst]
  `(x64_instr| $op:x64_unary_op $dst:x64_operand)

private def delabBinOp (op : TSyntax `x64_bin_op) (w? : Option Width)
    (delabDst delabSrc : X64DelabM (TSyntax `x64_operand)) : X64DelabM (TSyntax `x64_instr) := do
  let dst ← delabDst
  let src ← delabSrc
  ensureWidthDetermined w? #[src, dst]
  `(x64_instr| $op:x64_bin_op $src:x64_operand, $dst:x64_operand)

private def delabTernOp (stem sfx : String)
    (delabDst : X64DelabM (TSyntax `x64_reg))
    (delabOp2 delabOp1 : X64DelabM (TSyntax `x64_operand)) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_tern_op stem sfx
  let dst ← delabDst
  let op2 ← delabOp2
  let op1 ← delabOp1
  `(x64_instr| $op:x64_tern_op $op1:x64_operand, $op2:x64_operand, $dst:x64_reg)

private def delabShiftOp (stem : String) (aw : Width) (w? : Option Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_shift_op stem (widthSuffix w?)
  let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
  let cnt ← withNaryArg 2 delabShiftCount
  ensureWidthDetermined w? #[dst]
  `(x64_instr| $op:x64_shift_op $cnt:x64_shift_count, $dst:x64_operand)

private def delabShdOp (stem : String) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_shd_op stem ""
  let dst ← withNaryArg 1 (delabRegOrMemOperand aw)
  let src ← withNaryArg 2 delabReg
  let cnt ← withNaryArg 3 delabShiftCount
  `(x64_instr| $op:x64_shd_op $cnt:x64_shift_count, $src:x64_reg, $dst:x64_operand)

private def delabBranchOp (op : TSyntax `x64_branch_op) (argIdx : Nat := 1) : X64DelabM (TSyntax `x64_instr) := do
  let lbl ← withNaryArg argIdx delabIdent
  `(x64_instr| $op:x64_branch_op $lbl:x64_ident)

private def delabExtMov (isSigned : Bool) (aw : Width) (wDst? : Option Width) (wSrcExpr dstExpr srcExpr : Expr) :
    X64DelabM (TSyntax `x64_instr) := do
  unless dstExpr.isAppOfArity ``RegOrMem.reg 2 do failure
  let (op, delabSrc) : TSyntax `x64_bin_op × X64DelabM (TSyntax `x64_operand) ←
    if srcExpr.isAppOfArity ``RegOrMem.reg 2 then
    if let (some wSrc, some wDst) := (evalWidth? wSrcExpr, wDst?) then
      unless wSrc.bits < wDst.bits do failure
    let op ← if isSigned then `(x64_bin_op| movsx) else `(x64_bin_op| movzx)
    pure (op, withNaryArg 3 (withAppArg delabRegOp))
  else
    let some wSrc := evalWidth? wSrcExpr | failure
    let some wDst := wDst? | failure
    let some sfx := extMovSuffix? isSigned wSrc wDst | failure
    pure (mkSuffixed `x64_bin_op (if isSigned then "movs" else "movz") sfx, withNaryArg 3 (delabRegOrMemOperand aw))
  delabBinOp op wDst? (withNaryArg 2 (withAppArg delabRegOp)) delabSrc

/-- A string move or store, with its `addr32` and `rep` prefixes. -/
private def delabStringOp (stem : String) (aw : Width) (w? : Option Width) (repExpr : Expr) :
    X64DelabM (TSyntax `x64_instr) := do
  let some w := w? | failure
  let op := mkSuffixed `x64_string_op stem (widthSuffix (some w))
  let rep ← match_expr repExpr with
    | Bool.true => pure true | Bool.false => pure false | _ => failure
  match aw, rep with
  | .W64, false => `(x64_instr| $op:x64_string_op)
  | .W64, true  => `(x64_instr| rep $op:x64_string_op)
  | .W32, rep =>
    modify ({ · with hasAddrReg := true })
    if rep then `(x64_instr| addr32 rep $op:x64_string_op) else `(x64_instr| addr32 $op:x64_string_op)
  | _, _ => failure

/-- Delaborate an `Operation w` inside `Instr.regular aw w op` into an `x64_instr`. -/
private def delabOperation (aw : Width) (w? : Option Width) : X64DelabM (TSyntax `x64_instr) := do
  let sfx := widthSuffix w?
  let rm := delabRegOrMemOperand aw
  let op := delabOperand aw
  let unary stem := delabUnaryOp stem sfx w? rm
  let bin stem := delabBinOp (mkSuffixed `x64_bin_op stem sfx) w? (withNaryArg 1 rm) (withNaryArg 2 op)
  let rmReg stem := delabBinOp (mkSuffixed `x64_bin_op stem "") w? (withNaryArg 1 delabRegOp) (withNaryArg 2 rm)
  let bmi2 stem := delabTernOp stem "" (withNaryArg 1 delabReg) (withNaryArg 2 rm) (withNaryArg 3 delabRegOp)
  let requireW w := do unless w? == some w do failure
  match_expr ← getExpr with
  -- Two-operand
  | Operation.add  _ _ _ => bin "add"
  | Operation.adc  _ _ _ => bin "adc"
  | Operation.sub  _ _ _ => bin "sub"
  | Operation.sbb  _ _ _ => bin "sbb"
  | Operation.mov  _ _ _ => bin "mov"
  | Operation.xor  _ _ _ => bin "xor"
  | Operation.and  _ _ _ => bin "and"
  | Operation.or   _ _ _ => bin "or"
  | Operation.cmp  _ _ _ => bin "cmp"
  | Operation.test _ _ _ => bin "test"
  | Operation.bt   _ _ _ => bin "bt"
  | Operation.bts  _ _ _ => bin "bts"
  | Operation.btr  _ _ _ => bin "btr"
  | Operation.btc  _ _ _ => bin "btc"
  | Operation.xchg _ _ _ =>
    delabBinOp (mkSuffixed `x64_bin_op "xchg" sfx) w? (withNaryArg 1 rm) (withNaryArg 2 delabRegOp)
  | Operation.adcx   _ _ _ => rmReg "adcx"
  | Operation.adox   _ _ _ => rmReg "adox"
  | Operation.tzcnt  _ _ _ => rmReg "tzcnt"
  | Operation.lzcnt  _ _ _ => rmReg "lzcnt"
  | Operation.bsf    _ _ _ => rmReg "bsf"
  | Operation.bsr    _ _ _ => rmReg "bsr"
  | Operation.popcnt _ _ _ => rmReg "popcnt"
  | Operation.lea    _ _ _ =>
    delabBinOp (mkSuffixed `x64_bin_op "lea" "") w? (withNaryArg 1 delabRegOp) (withNaryArg 2 (delabMemOp aw))
  | Operation.cmovcc _ cc _ _ =>
    delabBinOp (mkSuffixed `x64_bin_op "cmov" (← delabCondCode cc)) w? (withNaryArg 2 delabRegOp) (withNaryArg 3 rm)
  | Operation.movsx _ wSrc dst src => delabExtMov true aw w? wSrc dst src
  | Operation.movzx _ wSrc dst src => delabExtMov false aw w? wSrc dst src
  -- Single-operand
  | Operation.mul   _ _ => unary "mul"
  | Operation.div   _ _ => unary "div"
  | Operation.idiv  _ _ => unary "idiv"
  | Operation.imul1 _ _ => unary "imul"
  | Operation.neg   _ _ => unary "neg"
  | Operation.dec   _ _ => unary "dec"
  | Operation.inc   _ _ => unary "inc"
  | Operation.not   _ _ => unary "not"
  | Operation.pop   _ _ => unary "pop"
  | Operation.push  _ _ => delabUnaryOp "push" sfx w? op
  | Operation.bswap _ _ => delabUnaryOp "bswap" "" w? delabRegOp
  | Operation.setcc _ cc _ => requireW .W8; delabUnaryOp "set" (← delabCondCode cc) w? rm 2
  | Operation.call  _ _ => requireW .W64; delabUnaryOp "call" "" w? (delabRelTarget aw)
  | Operation.jmp   _ _ => requireW .W64; delabUnaryOp "jmp" "" w? (delabRelTarget aw)
  | Operation.prefetch _ hint _ =>
    requireW .W64
    let h ← match_expr hint with
      | PrefetchLevel.t0 => pure "t0" | PrefetchLevel.t1 => pure "t1"
      | PrefetchLevel.t2 => pure "t2" | PrefetchLevel.nta => pure "nta" | _ => failure
    delabUnaryOp "prefetch" h w? (delabMemOp aw) 2
  -- Two- and three-operand multiply / BMI2
  | Operation.imul _ dstOpt _ _ =>
    match_expr dstOpt with
    | Option.none _ => delabBinOp (mkSuffixed `x64_bin_op "imul" sfx) w? (withNaryArg 2 rm) (withNaryArg 3 op)
    | Option.some _ dst =>
      unless dst.isAppOfArity ``RegOrMem.reg 2 do failure
      delabTernOp "imul" sfx (withNaryArg 1 (withAppArg (withAppArg delabReg))) (withNaryArg 2 rm) (withNaryArg 3 op)
    | _ => failure
  | Operation.mulx _ _ _ _ =>
    delabTernOp "mulx" "" (withNaryArg 1 delabReg) (withNaryArg 2 delabRegOp) (withNaryArg 3 rm)
  | Operation.rorx _ _ _ _ =>
    delabTernOp "rorx" "" (withNaryArg 1 delabReg) (withNaryArg 2 rm) (withNaryArg 3 delabImmOp)
  | Operation.shlx _ _ _ _ => bmi2 "shlx"
  | Operation.shrx _ _ _ _ => bmi2 "shrx"
  | Operation.sarx _ _ _ _ => bmi2 "sarx"
  -- Shifts & rotates
  | Operation.shl  _ _ _ => delabShiftOp "shl" aw w?
  | Operation.shr  _ _ _ => delabShiftOp "shr" aw w?
  | Operation.sar  _ _ _ => delabShiftOp "sar" aw w?
  | Operation.rol  _ _ _ => delabShiftOp "rol" aw w?
  | Operation.ror  _ _ _ => delabShiftOp "ror" aw w?
  | Operation.rcl  _ _ _ => delabShiftOp "rcl" aw w?
  | Operation.rcr  _ _ _ => delabShiftOp "rcr" aw w?
  | Operation.shld _ _ _ _ => delabShdOp "shld" aw
  | Operation.shrd _ _ _ _ => delabShdOp "shrd" aw
  -- Strings, nullary & branches
  | Operation.movs _ rep => delabStringOp "movs" aw w? rep
  | Operation.stos _ rep => delabStringOp "stos" aw w? rep
  | Operation.cld _ => requireW .W64; `(x64_instr| cld)
  | Operation.std _ => requireW .W64; `(x64_instr| std)
  | Operation.ret _ => requireW .W64; `(x64_instr| ret)
  | Operation.nop _ => requireW .W64; `(x64_instr| nop)
  | Operation.jcc _ cc _ => requireW .W64; delabBranchOp (mkSuffixed `x64_branch_op "j" (← delabCondCode cc)) 2
  | Operation.jrcxz _ _ =>
    requireW .W64
    let op ← match aw with
      | .W64 => `(x64_branch_op| jrcxz)
      | .W32 => modify ({ · with hasAddrReg := true }); `(x64_branch_op| jecxz)
      | .W16 => modify ({ · with hasAddrReg := true }); `(x64_branch_op| jcxz)
      | _ => failure
    delabBranchOp op
  | Operation.loop _ condExpr _ =>
    requireW .W64
    let some cond := evalZfCondOpt? condExpr | failure
    let stem := match cond with | none => "loop" | some .e => "loope" | some .ne => "loopne"
    let sfx ← match aw with
      | .W64 => pure ""
      | .W32 => modify ({ · with hasAddrReg := true }); pure "l"
      | .W16 => modify ({ · with hasAddrReg := true }); pure "w"
      | _ => failure
    delabBranchOp (mkSuffixed `x64_branch_op stem sfx) 2
  | _ => failure

private def avxOperandDeterminesWidth : TSyntax `x64_avx_operand → Bool
  | `(x64_avx_operand| $_:x64_avx_reg) | `(x64_avx_operand| ❰ $_ ❱) => true
  | _ => false

/-- Delaborate `(dst, src)` of a 2-operand `AvxOperation`, at least one determining the width. -/
private def delabAvx2Operands (aw : Width) (first : Nat := 1) :
    X64DelabM (TSyntax `x64_avx_operand × TSyntax `x64_avx_operand) := do
  let dst ← withNaryArg first (delabAvxRegOrMem aw)
  let src ← withNaryArg (first + 1) (delabAvxRegOrMem aw)
  unless avxOperandDeterminesWidth src || avxOperandDeterminesWidth dst do failure
  return (dst, src)

/-- Delaborate `(dst, src1, src2)` of a 3-operand `AvxOperation`, at least one determining the width. -/
private def delabAvx3Operands (aw : Width) (first : Nat := 1) :
    X64DelabM (TSyntax `x64_avx_operand × TSyntax `x64_avx_operand × TSyntax `x64_avx_operand) := do
  let dst ← withNaryArg first (delabAvxRegOrMem aw)
  let src1 ← withNaryArg (first + 1) (delabAvxRegOrMem aw)
  let src2 ← withNaryArg (first + 2) (delabAvxRegOrMem aw)
  unless [src2, src1, dst].any avxOperandDeterminesWidth do failure
  return (dst, src1, src2)

private def delabAvxBinOp (op : TSyntax `x64_avx_op) (aw : Width) (first : Nat := 1) :
    X64DelabM (TSyntax `x64_instr) := do
  let (dst, src) ← delabAvx2Operands aw first
  `(x64_instr| $op:x64_avx_op $src:x64_avx_operand, $dst:x64_avx_operand)

private def delabAvxImmOp (op : TSyntax `x64_avx_imm_op) (aw : Width) (first : Nat := 1) :
    X64DelabM (TSyntax `x64_instr) := do
  let (dst, src) ← delabAvx2Operands aw first
  let imm := mkImm (← withNaryArg (first + 2) delabConstExpr)
  `(x64_instr| $op:x64_avx_imm_op $imm:x64_imm, $src:x64_avx_operand, $dst:x64_avx_operand)

private def delabAvx3Op (op : TSyntax `x64_avx3_op) (aw : Width) (first : Nat := 1) :
    X64DelabM (TSyntax `x64_instr) := do
  let (dst, src1, src2) ← delabAvx3Operands aw first
  `(x64_instr| $op:x64_avx3_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand)

private def delabAvx3ImmOp (op : TSyntax `x64_avx3_imm_op) (aw : Width) :
    X64DelabM (TSyntax `x64_instr) := do
  let (dst, src1, src2) ← delabAvx3Operands aw
  let imm := mkImm (← withNaryArg 4 delabConstExpr)
  `(x64_instr| $op:x64_avx3_imm_op $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand)

/-- The suffix of a packed mnemonic for the lane width `nExpr`, which must be one of `allowed`. -/
private def delabLaneSuffix (nExpr : Expr) (allowed : List Width := [.W8, .W16, .W32, .W64]) : DelabM String := do
  let some n := evalWidth? nExpr | failure
  unless allowed.contains n do failure
  return match n with | .W8 => "b" | .W16 => "w" | .W32 => "d" | .W64 => "q"

/-- The suffix of an unpack mnemonic for the lane width `nExpr`. -/
private def delabUnpackSuffix (nExpr : Expr) : DelabM String := do
  let some n := evalWidth? nExpr | failure
  return match n with | .W8 => "bw" | .W16 => "wd" | .W32 => "dq" | .W64 => "qdq"

private def delabSseShiftOp (stem : String) (nExpr : Expr) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_sse_shift_op stem (← delabLaneSuffix nExpr [.W16, .W32, .W64])
  let dst ← withNaryArg 2 (delabAvxRegOrMem aw)
  let count ← withNaryArg 3 (delabAvxShiftCount aw)
  unless avxOperandDeterminesWidth dst do failure
  `(x64_instr| $op:x64_sse_shift_op $count:x64_avx_shift_count, $dst:x64_avx_operand)

private def delabAvxShiftOp (stem : String) (nExpr : Expr) (aw : Width) : X64DelabM (TSyntax `x64_instr) := do
  let op := mkSuffixed `x64_avx_shift_op stem (← delabLaneSuffix nExpr [.W16, .W32, .W64])
  let (dst, src) ← delabAvx2Operands aw 2
  let count ← withNaryArg 4 (delabAvxShiftCount aw)
  `(x64_instr| $op:x64_avx_shift_op $count:x64_avx_shift_count, $src:x64_avx_operand, $dst:x64_avx_operand)

private def delabVmovGpOp (nExpr : Expr) : DelabM (TSyntax `x64_vmov_gp_op) := do
  match evalWidth? nExpr with
  | some .W32 => `(x64_vmov_gp_op| vmovd)
  | some .W64 => `(x64_vmov_gp_op| vmovq)
  | _         => failure

/-- Delaborate an `AvxOperation w` inside `Instr.avx aw w op` into an `x64_instr`. -/
private def delabAvxOperation (aw : Width) (w? : Option AvxWidth) : X64DelabM (TSyntax `x64_instr) := do
  let avx2 op := delabAvxBinOp op aw
  let avx2Sfx stem sfx (first := 1) := delabAvxBinOp (mkSuffixed `x64_avx_op stem sfx) aw first
  let avx3 op := delabAvx3Op op aw
  let avx3Sfx stem sfx := delabAvx3Op (mkSuffixed `x64_avx3_op stem sfx) aw 2
  let requireW w := do unless w? == some w do failure
  match_expr ← getExpr with
  | AvxOperation.movups    _ _ _ => avx2Sfx "movu" "ps"
  | AvxOperation.vmovups   _ _ _ => avx2Sfx "vmovu" "ps"
  | AvxOperation.movaps    _ _ _ => avx2Sfx "mova" "ps"
  | AvxOperation.vmovaps   _ _ _ => avx2Sfx "vmova" "ps"
  | AvxOperation.addps     _ _ _ => avx2Sfx "add" "ps"
  | AvxOperation.subps     _ _ _ => avx2Sfx "sub" "ps"
  | AvxOperation.vmovdqa   _ _ _ => avx2Sfx "vmovdqa" ""
  | AvxOperation.vmovdqu   _ _ _ => avx2Sfx "vmovdqu" ""
  | AvxOperation.vmovdqa32 _ _ _ => avx2Sfx "vmovdqa" "32"
  | AvxOperation.vmovdqu32 _ _ _ => avx2Sfx "vmovdqu" "32"
  | AvxOperation.movdqu    _ _ _ => avx2 (← `(x64_avx_op| movdqu))
  | AvxOperation.movdqa    _ _ _ => avx2 (← `(x64_avx_op| movdqa))
  | AvxOperation.pshufb    _ _ _ => avx2 (← `(x64_avx_op| pshufb))
  | AvxOperation.pand      _ _ _ => avx2 (← `(x64_avx_op| pand))
  | AvxOperation.pandn     _ _ _ => avx2 (← `(x64_avx_op| pandn))
  | AvxOperation.por       _ _ _ => avx2 (← `(x64_avx_op| por))
  | AvxOperation.pxor      _ _ _ => avx2 (← `(x64_avx_op| pxor))
  | AvxOperation.padd    _ n _ _ => avx2Sfx "padd"    (← delabLaneSuffix n) 2
  | AvxOperation.punpckl _ n _ _ => avx2Sfx "punpckl" (← delabUnpackSuffix n) 2
  | AvxOperation.punpckh _ n _ _ => avx2Sfx "punpckh" (← delabUnpackSuffix n) 2
  | AvxOperation.sha256msg1 _ _ _ => requireW .W128; avx2 (← `(x64_avx_op| sha256msg1))
  | AvxOperation.sha256msg2 _ _ _ => requireW .W128; avx2 (← `(x64_avx_op| sha256msg2))
  | AvxOperation.sha256rnds2 _ _ _ =>
    requireW .W128
    let (dst, src) ← delabAvx2Operands aw
    let xmm0 ← `(x64_avx_operand| %xmm0)
    `(x64_instr| sha256rnds2 $xmm0:x64_avx_operand, $src:x64_avx_operand, $dst:x64_avx_operand)
  | AvxOperation.vpshufb  _ _ _ _ => avx3 (← `(x64_avx3_op| vpshufb))
  | AvxOperation.vpand    _ _ _ _ => avx3 (← `(x64_avx3_op| vpand))
  | AvxOperation.vpandn   _ _ _ _ => avx3 (← `(x64_avx3_op| vpandn))
  | AvxOperation.vpor     _ _ _ _ => avx3 (← `(x64_avx3_op| vpor))
  | AvxOperation.vpxor    _ _ _ _ => avx3 (← `(x64_avx3_op| vpxor))
  | AvxOperation.vpadd    _ n _ _ _ => avx3Sfx "vpadd"    (← delabLaneSuffix n)
  | AvxOperation.vpermi2  _ n _ _ _ => avx3Sfx "vpermi2"  (← delabLaneSuffix n)
  | AvxOperation.vpunpckl _ n _ _ _ => avx3Sfx "vpunpckl" (← delabUnpackSuffix n)
  | AvxOperation.vpunpckh _ n _ _ _ => avx3Sfx "vpunpckh" (← delabUnpackSuffix n)
  | AvxOperation.pshufd  _ _ _ _ => delabAvxImmOp (← `(x64_avx_imm_op| pshufd)) aw
  | AvxOperation.palignr _ _ _ _ => delabAvxImmOp (← `(x64_avx_imm_op| palignr)) aw
  | AvxOperation.pblendw _ _ _ _ => delabAvxImmOp (← `(x64_avx_imm_op| pblendw)) aw
  | AvxOperation.vpror _ n _ _ _ =>
    delabAvxImmOp (mkSuffixed `x64_avx_imm_op "vpror" (← delabLaneSuffix n [.W32, .W64])) aw 2
  | AvxOperation.psll  _ n _ _   => delabSseShiftOp "psll" n aw
  | AvxOperation.psrl  _ n _ _   => delabSseShiftOp "psrl" n aw
  | AvxOperation.vpsll _ n _ _ _ => delabAvxShiftOp "vpsll" n aw
  | AvxOperation.vpsrl _ n _ _ _ => delabAvxShiftOp "vpsrl" n aw
  | AvxOperation.vpternlogd   _ _ _ _ _ => delabAvx3ImmOp (← `(x64_avx3_imm_op| vpternlogd)) aw
  | AvxOperation.vshufps      _ _ _ _ _ => delabAvx3ImmOp (← `(x64_avx3_imm_op| vshufps)) aw
  | AvxOperation.vinserti64x4 _ _ _ _ _ => requireW .W512; delabAvx3ImmOp (← `(x64_avx3_imm_op| vinserti64x4)) aw
  | AvxOperation.vperm2i128   _ _ _ _ _ => requireW .W256; delabAvx3ImmOp (← `(x64_avx3_imm_op| vperm2i128)) aw
  | AvxOperation.vmovq _ _ _ =>
    requireW .W128
    let dst ← withNaryArg 1 delabAvxReg
    let src ← withNaryArg 2 delabAvxReg
    `(x64_instr| vmovq $src:x64_avx_reg, $dst:x64_avx_reg)
  | AvxOperation.vmovOut _ n _ _ =>
    requireW .W128
    let op ← delabVmovGpOp n
    let dst ← withNaryArg 2 (delabRegOrMemOperand aw)
    let src ← withNaryArg 3 delabAvxReg
    `(x64_instr| $op:x64_vmov_gp_op $src:x64_avx_reg, $dst:x64_operand)
  | AvxOperation.vmovIn _ n _ _ =>
    requireW .W128
    let op ← delabVmovGpOp n
    let dst ← withNaryArg 2 delabAvxReg
    let src ← withNaryArg 3 (delabRegOrMemOperand aw)
    `(x64_instr| $op:x64_vmov_gp_op $src:x64_operand, $dst:x64_avx_reg)
  | AvxOperation.vzeroupper _ => requireW .W128; `(x64_instr| vzeroupper)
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
  | mkApp3 (.const ``List.cons _) (.const ``_root_.Directive _) _ _
  | mkApp3 (.const ``List.cons _) (mkApp2 (.const ``Kraken.Directive _) (.const ``_root_.Instr _) _) _ _ =>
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
