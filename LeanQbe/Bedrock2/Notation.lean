module

public import LeanQbe.Bedrock2.Syntax
public meta import LeanQbe.Bedrock2.Syntax
public meta import Lean
import Lean.Data.Options

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

open Lean Lean.PrettyPrinter.Delaborator Lean.PrettyPrinter.Delaborator.SubExpr

namespace LeanQbe.Bedrock2.Notation

register_option pp.kraken.bedrock2 : Bool := {
  defValue := true
  descr := "(pretty printer) display Bedrock2 syntax trees in bedrock2 notation"
}

declare_syntax_cat b2expr (behavior := both)
declare_syntax_cat b2cmd (behavior := both)
declare_syntax_cat b2cmds (behavior := both)
declare_syntax_cat b2block
declare_syntax_cat b2func (behavior := both)

syntax:max (name := exprAntiquot) "%" noWs "❰" term "❱" : b2expr
syntax:max (name := exprNum) num : b2expr
syntax:max (name := exprVar) ident : b2expr
syntax:max (name := exprParen) "(" b2expr ")" : b2expr
syntax:max (name := exprLoad1) &"load1" "(" b2expr ")" : b2expr
syntax:max (name := exprLoad2) &"load2" "(" b2expr ")" : b2expr
syntax:max (name := exprLoad4) &"load4" "(" b2expr ")" : b2expr
syntax:max (name := exprLoad8) &"load8" "(" b2expr ")" : b2expr
syntax:max (name := exprTable1) &"inlinetable1" "(" "[" num,* "]" ", " b2expr ")" : b2expr
syntax:max (name := exprTable2) &"inlinetable2" "(" "[" num,* "]" ", " b2expr ")" : b2expr
syntax:max (name := exprTable4) &"inlinetable4" "(" "[" num,* "]" ", " b2expr ")" : b2expr
syntax:max (name := exprTable8) &"inlinetable8" "(" "[" num,* "]" ", " b2expr ")" : b2expr
syntax:max (name := exprMulhuu) &"mulhuu" "(" b2expr ", " b2expr ")" : b2expr
syntax:max (name := exprNot) "~" b2expr:max : b2expr
syntax:max (name := exprOpp) "-" b2expr:max : b2expr
syntax:75 (name := exprSlu) b2expr:75 " << " b2expr:76 : b2expr
syntax:75 (name := exprSru) b2expr:75 " >> " b2expr:76 : b2expr
syntax:75 (name := exprSrs) b2expr:75 " .>> " b2expr:76 : b2expr
syntax:70 (name := exprMul) b2expr:70 " * " b2expr:71 : b2expr
syntax:70 (name := exprDivu) b2expr:70 " / " b2expr:71 : b2expr
syntax:70 (name := exprRemu) b2expr:70 " % " b2expr:71 : b2expr
syntax:65 (name := exprAdd) b2expr:65 " + " b2expr:66 : b2expr
syntax:65 (name := exprSub) b2expr:65 " - " b2expr:66 : b2expr
syntax:58 (name := exprAnd) b2expr:58 " & " b2expr:59 : b2expr
syntax:58 (name := exprXor) b2expr:58 " ^ " b2expr:59 : b2expr
syntax:55 (name := exprOr) b2expr:55 " | " b2expr:56 : b2expr
syntax:50 (name := exprEq) b2expr:51 " == " b2expr:51 : b2expr
syntax:50 (name := exprLtu) b2expr:51 " < " b2expr:51 : b2expr
syntax:50 (name := exprLts) b2expr:51 " .< " b2expr:51 : b2expr
syntax:10 (name := exprIte) b2expr:11 " ? " b2expr:11 " : " b2expr:10 : b2expr

syntax (name := cmdsStx) ppAllowUngrouped sepBy1(b2cmd, ";", ";" ppLine) : b2cmds
syntax (name := blockStx) ppAllowUngrouped "{" ppIndent(ppLine b2cmds) ppLine "}" : b2block

syntax (name := cmdAntiquot) "%" noWs "❰" term "❱" : b2cmd
syntax (name := cmdBlock) ppAllowUngrouped b2block : b2cmd
syntax (name := cmdSkip) &"skip" : b2cmd
syntax (name := cmdSet) ident " = " b2expr : b2cmd
syntax (name := cmdUnset) &"unset" ident : b2cmd
syntax (name := cmdStore1) &"store1" "(" b2expr ", " b2expr ")" : b2cmd
syntax (name := cmdStore2) &"store2" "(" b2expr ", " b2expr ")" : b2cmd
syntax (name := cmdStore4) &"store4" "(" b2expr ", " b2expr ")" : b2cmd
syntax (name := cmdStore8) &"store8" "(" b2expr ", " b2expr ")" : b2cmd
syntax (name := cmdStackalloc) ppAllowUngrouped
  &"stackalloc" ppSpace num ppSpace &"as" ppSpace ident ppSpace b2block : b2cmd
syntax (name := cmdIf) ppAllowUngrouped "if " b2expr ppSpace b2block : b2cmd
syntax (name := cmdIfElse) ppAllowUngrouped "if " b2expr ppSpace b2block " else " b2block : b2cmd
syntax (name := cmdWhile) ppAllowUngrouped "while " b2expr ppSpace b2block : b2cmd
syntax (name := cmdCall) ident "(" b2expr,* ")" : b2cmd
syntax (name := cmdCallBind) ident,+ " = " ident "(" b2expr,* ")" : b2cmd
syntax (name := cmdInteract) &"interact" ident "(" b2expr,* ")" : b2cmd
syntax (name := cmdInteractBind) ident,+ " = " &"interact" ident "(" b2expr,* ")" : b2cmd

syntax (name := funcStx) ppAllowUngrouped
  &"fn" ident "(" ident,* ")" (" -> " "(" ident,* ")")? ppSpace b2block : b2func

syntax (name := bedrock2Func) "bedrock2:(" b2func ")" : term
syntax (name := bedrock2Cmd) "bedrock2_cmd:(" b2cmds ")" : term
syntax (name := bedrock2Expr) "bedrock2_expr:(" b2expr ")" : term

public meta section

inductive OpClass
  | arith | shift | bitAnd | bitXor | bitOr | cmp

def instBEqOpClass.beq : OpClass → OpClass → Bool
  | .arith, .arith | .shift, .shift | .bitAnd, .bitAnd
  | .bitXor, .bitXor | .bitOr, .bitOr | .cmp, .cmp => true
  | _, _ => false

instance instBEqOpClass : BEq OpClass := ⟨instBEqOpClass.beq⟩

def OpClass.isBitwise : OpClass → Bool
  | .bitAnd | .bitXor | .bitOr => true
  | _ => false

private def notNs : Name := `LeanQbe.Bedrock2.Notation
private def binOpNs : Name := `LeanQbe.Bedrock2.BinOp
private def accSzNs : Name := `LeanQbe.Bedrock2.AccessSize
private def exprNs : Name := `LeanQbe.Bedrock2.Expr
private def cmdNs : Name := `LeanQbe.Bedrock2.Cmd

@[noinline] private def mkN (ns : Name) (s : String) : Name := .str ns s

def binOpOfKind : SyntaxNodeKind → Option (Name × OpClass)
  | .str p s =>
    if p != notNs then none
    else match s with
      | "exprSlu" => some (mkN binOpNs "slu", .shift)
      | "exprSru" => some (mkN binOpNs "sru", .shift)
      | "exprSrs" => some (mkN binOpNs "srs", .shift)
      | "exprMul" => some (mkN binOpNs "mul", .arith)
      | "exprDivu" => some (mkN binOpNs "divu", .arith)
      | "exprRemu" => some (mkN binOpNs "remu", .arith)
      | "exprAdd" => some (mkN binOpNs "add", .arith)
      | "exprSub" => some (mkN binOpNs "sub", .arith)
      | "exprAnd" => some (mkN binOpNs "and", .bitAnd)
      | "exprXor" => some (mkN binOpNs "xor", .bitXor)
      | "exprOr" => some (mkN binOpNs "or", .bitOr)
      | "exprEq" => some (mkN binOpNs "eq", .cmp)
      | "exprLtu" => some (mkN binOpNs "ltu", .cmp)
      | "exprLts" => some (mkN binOpNs "lts", .cmp)
      | _ => none
  | _ => none

def precedenceDiffersFromC (parent child : OpClass) : Bool :=
  (parent == .arith && child == .shift) || (parent == .shift && child == .arith) ||
  (parent.isBitwise && child.isBitwise && parent != child) ||
  (parent.isBitwise && child == .cmp) || (parent == .cmp && child.isBitwise)

def precedenceError (parent child : OpClass) : String :=
  if parent.isBitwise && child.isBitwise && !(parent == .bitAnd && child == .bitXor) then
    "C compilers warn about mixing bitwise operators without parentheses " ++
      "(-Wbitwise-op-parentheses): add parentheses"
  else
    "precedence differs between Lean and C: add parentheses"

def accessSizeOfKind : SyntaxNodeKind → Option Name
  | .str p s =>
    if p != notNs then none
    else match s with
      | "exprLoad1" | "exprTable1" | "cmdStore1" => some (mkN accSzNs "one")
      | "exprLoad2" | "exprTable2" | "cmdStore2" => some (mkN accSzNs "two")
      | "exprLoad4" | "exprTable4" | "cmdStore4" => some (mkN accSzNs "four")
      | "exprLoad8" | "exprTable8" | "cmdStore8" => some (mkN accSzNs "eight")
      | _ => none
  | _ => none

def identStr (id : Syntax) : MacroM Term :=
  match id.getId.eraseMacroScopes with
  | .str .anonymous s => return Syntax.mkStrLit s
  | _ => Macro.throwErrorAt id "bedrock2 identifiers must be atomic"

def reservedWords : List String :=
  ("load1 load2 load4 load8 store1 store2 store4 store8 inlinetable1 " ++
    "inlinetable2 inlinetable4 inlinetable8 mulhuu skip unset stackalloc as " ++
    "interact fn").splitOn " "

def targetStr (id : Syntax) : MacroM Term := do
  if let .str .anonymous s := id.getId.eraseMacroScopes then
    if reservedWords.contains s then
      Macro.throwErrorAt id
        ("'" ++ s ++ "' is reserved in bedrock2 notation and cannot name a function or action")
  identStr id

end

meta section

@[noinline] private def mkNode (k : SyntaxNodeKind) (args : Array Syntax) : Syntax :=
  Syntax.node .none k args

@[noinline] private def mkSepNode (xs : Array Syntax) (sep : String := ",") : Syntax :=
  mkNullNode (mkSepArray xs (mkAtom sep))

@[noinline] private def mkTermApp (fn : Name) (args : Array Term) : Term :=
  if args.isEmpty then mkCIdent fn
  else ⟨mkNode ``Lean.Parser.Term.app #[mkCIdent fn, mkNullNode (args.map (·.raw))]⟩

@[noinline] private def mkTermList (xs : Array Term) : Term :=
  go xs.size (mkCIdent ``List.nil)
where
  go : Nat → Term → Term
    | 0, acc => acc
    | i + 1, acc => go i (mkTermApp ``List.cons #[xs[i]!, acc])

private def checkChildPrec (cls : OpClass) (child : Syntax) : MacroM Unit := do
  if let some (_, childCls) := binOpOfKind child.getKind then
    if precedenceDiffersFromC cls childCls then
      Macro.throwErrorAt child (precedenceError cls childCls)

private def checkTableEntries (table : Array Syntax) : Nat → Nat → MacroM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    let n := table[i]!
    if 256 ≤ n.isNatLit?.getD 0 then
      Macro.throwErrorAt n "inlinetable entries must be less than 256"
    checkTableEntries table rem (i + 1)

private def mapSyntaxM (f : Syntax → MacroM Term) (xs : Array Syntax) :
    Nat → Nat → Array Term → MacroM (Array Term)
  | 0, _, acc => pure acc
  | rem + 1, i, acc => do
    let v ← f xs[i]!
    mapSyntaxM f xs rem (i + 1) (acc.push v)

@[noinline] private def mkB2ExprApp (c : String) (args : Array Term) : Term :=
  mkTermApp (mkN exprNs c) args

@[noinline] private def mkB2CmdApp (c : String) (args : Array Term) : Term :=
  mkTermApp (mkN cmdNs c) args

@[noinline] private def mkNotNode (s : String) (args : Array Syntax) : Syntax :=
  mkNode (mkN notNs s) args

private def expandExprGo : Nat → Syntax → MacroM Term
  | 0, _ => Macro.throwUnsupported
  | fuel + 1, stx => do
    let k := stx.getKind
    if let some (op, cls) := binOpOfKind k then
      checkChildPrec cls stx[0]
      checkChildPrec cls stx[2]
      let a ← expandExprGo fuel stx[0]
      let b ← expandExprGo fuel stx[2]
      return mkB2ExprApp "op" #[mkCIdent op, a, b]
    else if let some sz := accessSizeOfKind k then
      if stx.getNumArgs == 4 then
        return mkB2ExprApp "load" #[mkCIdent sz, ← expandExprGo fuel stx[2]]
      else
        let rawTbl := stx[3].getSepArgs
        checkTableEntries rawTbl rawTbl.size 0
        let tbl := mkTermList (rawTbl.map (⟨·⟩))
        return mkB2ExprApp "inlinetable" #[mkCIdent sz, tbl, ← expandExprGo fuel stx[6]]
    else match k with
      | .str p s =>
        if p != notNs then Macro.throwUnsupported
        else match s with
          | "exprAntiquot" => pure ⟨stx[2]⟩
          | "exprNum" => pure (mkB2ExprApp "literal" #[⟨stx[0]⟩])
          | "exprVar" => return mkB2ExprApp "var" #[← identStr stx[0]]
          | "exprParen" => expandExprGo fuel stx[1]
          | "exprMulhuu" =>
            return mkB2ExprApp "op"
              #[mkCIdent (mkN binOpNs "mulhuu"),
                ← expandExprGo fuel stx[2], ← expandExprGo fuel stx[4]]
          | "exprNot" =>
            return mkB2ExprApp "op1" #[mkCIdent ``Op1.not, ← expandExprGo fuel stx[1]]
          | "exprOpp" =>
            return mkB2ExprApp "op1" #[mkCIdent ``Op1.opp, ← expandExprGo fuel stx[1]]
          | "exprIte" =>
            return mkB2ExprApp "ite"
              #[← expandExprGo fuel stx[0], ← expandExprGo fuel stx[2], ← expandExprGo fuel stx[4]]
          | _ => Macro.throwUnsupported
      | _ => Macro.throwUnsupported

private def expandArgsGo (args : Syntax) : MacroM Term := do
  let xs := args.getSepArgs
  return mkTermList (← mapSyntaxM (expandExprGo 65536) xs xs.size 0 #[])

private def expandIdentsGo (ids : Syntax) : MacroM Term := do
  let xs := ids.getSepArgs
  return mkTermList (← mapSyntaxM identStr xs xs.size 0 #[])

private def foldCmdSeq (f : Syntax → MacroM Term) (cs : Array Syntax) :
    Nat → Term → MacroM Term
  | 0, acc => pure acc
  | i + 1, acc => do
    let c ← f cs[i]!
    foldCmdSeq f cs i (mkB2CmdApp "seq" #[c, acc])

private def expandCmdGo : Nat → Syntax → MacroM Term
  | 0, _ => Macro.throwUnsupported
  | fuel + 1, stx => do
    if stx.isOfKind choiceKind then
      let notCall := stx.getArgs.filter fun alt =>
        !alt.isOfKind ``cmdCall && !alt.isOfKind ``cmdCallBind
      if h : notCall.size = 1 then expandCmdGo fuel notCall[0]
      else Macro.throwErrorAt stx "ambiguous bedrock2 command"
    else
      let k := stx.getKind
      if let some sz := accessSizeOfKind k then
        return mkB2CmdApp "store"
          #[mkCIdent sz, ← expandExprGo 65536 stx[2], ← expandExprGo 65536 stx[4]]
      else match k with
        | .str p s =>
          if p != notNs then Macro.throwUnsupported
          else match s with
            | "blockStx" => expandCmdGo fuel stx[1]
            | "cmdAntiquot" => pure ⟨stx[2]⟩
            | "cmdBlock" => expandCmdGo fuel stx[0]
            | "cmdSkip" => pure (mkCIdent (mkN cmdNs "skip"))
            | "cmdSet" =>
              return mkB2CmdApp "set" #[← identStr stx[0], ← expandExprGo 65536 stx[2]]
            | "cmdUnset" => return mkB2CmdApp "unset" #[← identStr stx[1]]
            | "cmdStackalloc" =>
              return mkB2CmdApp "stackalloc"
                #[← identStr stx[3], ⟨stx[1]⟩, ← expandCmdGo fuel stx[4]]
            | "cmdIf" =>
              return mkB2CmdApp "cond"
                #[← expandExprGo 65536 stx[1], ← expandCmdGo fuel stx[2],
                  mkCIdent (mkN cmdNs "skip")]
            | "cmdIfElse" =>
              return mkB2CmdApp "cond"
                #[← expandExprGo 65536 stx[1], ← expandCmdGo fuel stx[2], ← expandCmdGo fuel stx[4]]
            | "cmdWhile" =>
              return mkB2CmdApp "while" #[← expandExprGo 65536 stx[1], ← expandCmdGo fuel stx[2]]
            | "cmdCall" =>
              return mkB2CmdApp "call" #[mkTermList #[], ← targetStr stx[0], ← expandArgsGo stx[2]]
            | "cmdCallBind" =>
              return mkB2CmdApp "call"
                #[← expandIdentsGo stx[0], ← targetStr stx[2], ← expandArgsGo stx[4]]
            | "cmdInteract" =>
              return mkB2CmdApp "interact"
                #[mkTermList #[], ← targetStr stx[1], ← expandArgsGo stx[3]]
            | "cmdInteractBind" =>
              return mkB2CmdApp "interact"
                #[← expandIdentsGo stx[0], ← targetStr stx[3], ← expandArgsGo stx[5]]
            | "cmdsStx" =>
              let cs := stx[0].getSepArgs
              if cs.isEmpty then Macro.throwUnsupported
              else
                let last ← expandCmdGo fuel cs[cs.size - 1]!
                foldCmdSeq (expandCmdGo fuel) cs (cs.size - 1) last
            | _ => Macro.throwUnsupported
        | _ => Macro.throwUnsupported

private def expandCmdTop (stx : Syntax) : MacroM Term :=
  expandCmdGo 65536 stx

end

public meta section

def expandExpr (stx : Syntax) : MacroM Term := expandExprGo 65536 stx

def expandArgs (args : Syntax) : MacroM Term := expandArgsGo args

def expandIdents (ids : Syntax) : MacroM Term := expandIdentsGo ids

def expandCmd (stx : Syntax) : MacroM Term := expandCmdTop stx

def expandFunc (stx : Syntax) : MacroM Term := do
  let rets ← if stx[5].getNumArgs == 0 then pure (mkTermList #[]) else expandIdentsGo stx[5][2]
  let name ← identStr stx[1]
  let func := mkTermApp ``LeanQbe.Bedrock2.Func.mk
    #[← expandIdentsGo stx[3], rets, ← expandCmdTop stx[6]]
  return mkTermApp ``Prod.mk #[name, func]

end

macro_rules
  | `(bedrock2_expr:( $e )) => expandExpr e
  | `(bedrock2_cmd:( $c )) => expandCmd c
  | `(bedrock2:( $f )) => expandFunc f

meta section

private def natOfLitGo (e : Lean.Expr) : Option Nat :=
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else e.rawNatLit?

private def listElemsGo {α} (f : Lean.Expr → Option α) :
    Nat → Lean.Expr → Array α → Option (Array α)
  | 0, _, _ => none
  | fuel + 1, e, acc =>
    let e := e.consumeMData
    if e.isAppOfArity ``List.cons 3 then
      match f (e.getArg! 1) with
      | some v => listElemsGo f fuel (e.getArg! 2) (acc.push v)
      | none => none
    else if e.isAppOfArity ``List.nil 1 then
      some acc
    else none

private def binOpInfo? : Name → Option (SyntaxNodeKind × OpClass × String)
  | .str p s =>
    if p != binOpNs then none
    else match s with
      | "slu" => some (mkN notNs "exprSlu", .shift, "<<")
      | "sru" => some (mkN notNs "exprSru", .shift, ">>")
      | "srs" => some (mkN notNs "exprSrs", .shift, ".>>")
      | "mul" => some (mkN notNs "exprMul", .arith, "*")
      | "divu" => some (mkN notNs "exprDivu", .arith, "/")
      | "remu" => some (mkN notNs "exprRemu", .arith, "%")
      | "add" => some (mkN notNs "exprAdd", .arith, "+")
      | "sub" => some (mkN notNs "exprSub", .arith, "-")
      | "and" => some (mkN notNs "exprAnd", .bitAnd, "&")
      | "xor" => some (mkN notNs "exprXor", .bitXor, "^")
      | "or" => some (mkN notNs "exprOr", .bitOr, "|")
      | "eq" => some (mkN notNs "exprEq", .cmp, "==")
      | "ltu" => some (mkN notNs "exprLtu", .cmp, "<")
      | "lts" => some (mkN notNs "exprLts", .cmp, ".<")
      | _ => none
  | _ => none

private def accSizeDigit? : Name → Option String
  | .str p s =>
    if p != accSzNs then none
    else match s with
      | "one" => some "1"
      | "two" => some "2"
      | "four" => some "4"
      | "eight" => some "8"
      | _ => none
  | _ => none

private def mkB2Paren (s : TSyntax `b2expr) : TSyntax `b2expr :=
  ⟨mkNotNode "exprParen" #[mkAtom "(", s.raw, mkAtom ")"]⟩

private def mkB2Cmds (cs : Array (TSyntax `b2cmd)) : TSyntax `b2cmds :=
  ⟨mkNotNode "cmdsStx" #[mkSepNode (cs.map (·.raw)) ";"]⟩

private def mkB2Block (cs : Array (TSyntax `b2cmd)) : TSyntax `b2block :=
  ⟨mkNotNode "blockStx" #[mkAtom "{", (mkB2Cmds cs).raw, mkAtom "}"]⟩

private def numStxGo (n : Nat) : TSyntax `num :=
  Syntax.mkNumLit (if n < 256 then toString n else "0x" ++ String.ofList (Nat.toDigits 16 n))

private def identOfStrLitGo (e : Lean.Expr) : Option Ident :=
  match e with
  | .lit (.strVal s) => if s.isEmpty || s == "_" then none else some (mkIdent (.mkSimple s))
  | _ => none

private def exprPrecGo (s : TSyntax `b2expr) : Nat :=
  match s.raw.getKind with
  | .str p k =>
    if p != notNs then 1024
    else match k with
      | "exprSlu" | "exprSru" | "exprSrs" => 75
      | "exprMul" | "exprDivu" | "exprRemu" => 70
      | "exprAdd" | "exprSub" => 65
      | "exprAnd" | "exprXor" => 58
      | "exprOr" => 55
      | "exprEq" | "exprLtu" | "exprLts" => 50
      | "exprIte" => 10
      | _ => 1024
  | _ => 1024

private def parenIfGo (b : Bool) (s : TSyntax `b2expr) : TSyntax `b2expr :=
  if b then mkB2Paren s else s

private def operandGo (parent : OpClass) (minPrec : Nat) (s : TSyntax `b2expr) :
    TSyntax `b2expr :=
  let conflict := match binOpOfKind s.raw.getKind with
    | some (_, c) => precedenceDiffersFromC parent c
    | none => false
  parenIfGo (exprPrecGo s < minPrec || conflict) s

@[noinline, nospecialize] private def delabArg {α : Type} (i : Nat) (k : DelabM α) : DelabM α :=
  withNaryArg i k

private def binOpStxGo (op : Name) (a b : TSyntax `b2expr) : DelabM (TSyntax `b2expr) := do
  let some (k, c, sym) := binOpInfo? op | failure
  let p := exprPrecGo ⟨mkNode k #[]⟩
  let (lp, rp) := if c == .cmp then (p + 1, p + 1) else (p, p + 1)
  let a := operandGo c lp a
  let b := operandGo c rp b
  return ⟨mkNode k #[a.raw, mkAtom sym, b.raw]⟩

@[noinline] private def delabFallback (k : String) : DelabM Syntax := do
  let t ← withOptions (·.setBool `pp.kraken.bedrock2 false) delab
  return mkNotNode k #[mkAtom "%", mkAtom "❰", t.raw, mkAtom "❱"]

private def delabExprCoreGo : Nat → DelabM (TSyntax `b2expr)
  | 0 => failure
  | fuel + 1 => do
    let e := (← getExpr).consumeMData
    let some (.str p fn) := e.getAppFn.constName? | failure
    if p != exprNs then failure
    let n := e.getAppNumArgs
    let delabAt : DelabM (TSyntax `b2expr) := do
      try delabExprCoreGo fuel catch _ => return ⟨← delabFallback "exprAntiquot"⟩
    match fn, n with
    | "literal", 1 =>
      match (e.getArg! 0).int? with
      | some v =>
        if 0 ≤ v then return ⟨mkNotNode "exprNum" #[(numStxGo v.toNat).raw]⟩ else failure
      | none => failure
    | "var", 1 =>
      let some x := identOfStrLitGo (e.getArg! 0) | failure
      return ⟨mkNotNode "exprVar" #[x.raw]⟩
    | "load", 2 =>
      let some sz := (e.getArg! 0).constName? | failure
      let some d := accSizeDigit? sz | failure
      let a ← delabArg 1 delabAt
      return ⟨mkNotNode ("exprLoad" ++ d) #[mkAtom ("load" ++ d), mkAtom "(", a.raw, mkAtom ")"]⟩
    | "inlinetable", 3 =>
      let some sz := (e.getArg! 0).constName? | failure
      let some d := accSizeDigit? sz | failure
      let byteOf := fun x => match natOfLitGo x with
        | some v => if v < 256 then some (numStxGo v).raw else none
        | none => none
      let some ts := listElemsGo byteOf 65536 (e.getArg! 1) #[] | failure
      let i ← delabArg 2 delabAt
      return ⟨mkNotNode ("exprTable" ++ d) #[mkAtom ("inlinetable" ++ d), mkAtom "(",
        mkAtom "[", mkSepNode ts, mkAtom "]", mkAtom ",", i.raw, mkAtom ")"]⟩
    | "op1", 2 =>
      let some o := (e.getArg! 0).constName? | failure
      let (k, sym) ← if o == ``Op1.not then pure ("exprNot", "~")
        else if o == ``Op1.opp then pure ("exprOpp", "-")
        else failure
      let a ← delabArg 1 delabAt
      let a := parenIfGo (exprPrecGo a < 1024) a
      return ⟨mkNotNode k #[mkAtom sym, a.raw]⟩
    | "op", 3 =>
      let some op := (e.getArg! 0).constName? | failure
      let isMulhuu := op == mkN binOpNs "mulhuu"
      unless isMulhuu || (binOpInfo? op).isSome do failure
      let a ← delabArg 1 delabAt
      let b ← delabArg 2 delabAt
      if isMulhuu then
        return ⟨mkNotNode "exprMulhuu" #[mkAtom "mulhuu", mkAtom "(", a.raw, mkAtom ",", b.raw,
          mkAtom ")"]⟩
      else binOpStxGo op a b
    | "ite", 3 =>
      let c ← delabArg 0 delabAt
      let a ← delabArg 1 delabAt
      let b ← delabArg 2 delabAt
      let c := parenIfGo (exprPrecGo c ≤ 10) c
      let a := parenIfGo (exprPrecGo a ≤ 10) a
      return ⟨mkNotNode "exprIte" #[c.raw, mkAtom "?", a.raw, mkAtom ":", b.raw]⟩
    | _, _ => failure

private def delabExprAtGo (fuel : Nat) : DelabM (TSyntax `b2expr) := do
  try delabExprCoreGo fuel catch _ => return ⟨← delabFallback "exprAntiquot"⟩

private def delabArgsGo : Nat → Array (TSyntax `b2expr) → DelabM (Array (TSyntax `b2expr))
  | 0, _ => failure
  | fuel + 1, acc => do
    let e := (← getExpr).consumeMData
    if e.isAppOfArity ``List.cons 3 then
      let hd ← delabArg 1 (delabExprAtGo 65536)
      delabArg 2 (delabArgsGo fuel (acc.push hd))
    else if e.isAppOfArity ``List.nil 1 then
      return acc
    else failure

private def funcIdentOfStrLitGo (e : Lean.Expr) : Option Ident :=
  match e with
  | .lit (.strVal s) => if reservedWords.contains s then none else identOfStrLitGo e
  | _ => none

private def delabCallLike (isInteract : Bool) (bindsE fE : Lean.Expr) :
    DelabM (TSyntax `b2cmd) := do
  let some binds := listElemsGo (fun x => (identOfStrLitGo x).map (·.raw)) 65536 bindsE #[]
    | failure
  let some f := funcIdentOfStrLitGo fE | failure
  let args := (← delabArg 2 (delabArgsGo 65536 #[])).map (·.raw)
  let argsNode := mkSepNode args
  if !isInteract then
    if binds.isEmpty then
      return ⟨mkNotNode "cmdCall" #[f.raw, mkAtom "(", argsNode, mkAtom ")"]⟩
    return ⟨mkNotNode "cmdCallBind"
      #[mkSepNode binds, mkAtom "=", f.raw, mkAtom "(", argsNode, mkAtom ")"]⟩
  else
    if binds.isEmpty then
      return ⟨mkNotNode "cmdInteract"
        #[mkAtom "interact", f.raw, mkAtom "(", argsNode, mkAtom ")"]⟩
    return ⟨mkNotNode "cmdInteractBind"
      #[mkSepNode binds, mkAtom "=", mkAtom "interact", f.raw,
        mkAtom "(", argsNode, mkAtom ")"]⟩

private def delabSeqLoop (step head : DelabM (TSyntax `b2cmd)) :
    Nat → Array (TSyntax `b2cmd) → DelabM (Array (TSyntax `b2cmd))
  | 0, _ => failure
  | fuel + 1, acc => do
    let e := (← getExpr).consumeMData
    if e.isAppOfArity (mkN cmdNs "seq") 2 then
      let a ← delabArg 0 step
      delabArg 1 (delabSeqLoop step step fuel (acc.push a))
    else
      return acc.push (← head)

private def delabCmdDispatch : Nat → Bool → DelabM (TSyntax `b2cmd)
  | 0, _ => failure
  | fuel + 1, isCore =>
    if !isCore then do
      try delabCmdDispatch fuel true catch _ => return ⟨← delabFallback "cmdAntiquot"⟩
    else do
      let e := (← getExpr).consumeMData
      let some (.str p fn) := e.getAppFn.constName? | failure
      if p != cmdNs then failure
      let n := e.getAppNumArgs
      let stepAt := delabCmdDispatch fuel false
      let cmdsBlock (argIdx : Nat) : DelabM (TSyntax `b2block) := do
        return mkB2Block (← delabArg argIdx (delabSeqLoop stepAt stepAt fuel #[]))
      match fn, n with
      | "skip", 0 => return ⟨mkNotNode "cmdSkip" #[mkAtom "skip"]⟩
      | "set", 2 =>
        let some x := identOfStrLitGo (e.getArg! 0) | failure
        let v ← delabArg 1 (delabExprAtGo 65536)
        return ⟨mkNotNode "cmdSet" #[x.raw, mkAtom "=", v.raw]⟩
      | "unset", 1 =>
        let some x := identOfStrLitGo (e.getArg! 0) | failure
        return ⟨mkNotNode "cmdUnset" #[mkAtom "unset", x.raw]⟩
      | "store", 3 =>
        let some sz := (e.getArg! 0).constName? | failure
        let some d := accSizeDigit? sz | failure
        let a ← delabArg 1 (delabExprAtGo 65536)
        let v ← delabArg 2 (delabExprAtGo 65536)
        return ⟨mkNotNode ("cmdStore" ++ d)
          #[mkAtom ("store" ++ d), mkAtom "(", a.raw, mkAtom ",", v.raw, mkAtom ")"]⟩
      | "stackalloc", 3 =>
        let some x := identOfStrLitGo (e.getArg! 0) | failure
        let some sz := natOfLitGo (e.getArg! 1) | failure
        let body ← cmdsBlock 2
        return ⟨mkNotNode "cmdStackalloc"
          #[mkAtom "stackalloc", (numStxGo sz).raw, mkAtom "as", x.raw, body.raw]⟩
      | "cond", 3 =>
        let c ← delabArg 0 (delabExprAtGo 65536)
        let t ← cmdsBlock 1
        if (e.getArg! 2).isConstOf (mkN cmdNs "skip") then
          return ⟨mkNotNode "cmdIf" #[mkAtom "if", c.raw, t.raw]⟩
        else
          let f ← cmdsBlock 2
          return ⟨mkNotNode "cmdIfElse" #[mkAtom "if", c.raw, t.raw, mkAtom "else", f.raw]⟩
      | "while", 2 =>
        let c ← delabArg 0 (delabExprAtGo 65536)
        let body ← cmdsBlock 1
        return ⟨mkNotNode "cmdWhile" #[mkAtom "while", c.raw, body.raw]⟩
      | "call", 3 => delabCallLike false (e.getArg! 0) (e.getArg! 1)
      | "interact", 3 => delabCallLike true (e.getArg! 0) (e.getArg! 1)
      | "seq", 2 =>
        let cs ← delabSeqLoop stepAt stepAt fuel #[]
        return ⟨mkNotNode "cmdBlock" #[(mkB2Block cs).raw]⟩
      | _, _ => failure

private def delabCmdsWithGo (head : DelabM (TSyntax `b2cmd)) :
    DelabM (Array (TSyntax `b2cmd)) :=
  delabSeqLoop (delabCmdDispatch 65536 false) head 65536 #[]

end

public meta section

def ppEnabled : DelabM Bool := do
  if (← getPPOption getPPExplicit) then return false
  return (← getOptions).getBool `pp.kraken.bedrock2 true

def natOfLit? (e : Lean.Expr) : Option Nat := natOfLitGo e

def byteOfLit? (e : Lean.Expr) : Option Nat := do
  let n ← natOfLitGo e
  if n < 256 then some n else none

def numStx (n : Nat) : TSyntax `num := numStxGo n

def identOfStrLit? (e : Lean.Expr) : Option Ident := identOfStrLitGo e

def listElems? {α} (f : Lean.Expr → Option α) (e : Lean.Expr) : Option (Array α) :=
  listElemsGo f 65536 e #[]

def exprPrec (s : TSyntax `b2expr) : Nat := exprPrecGo s

def parenIf (b : Bool) (s : TSyntax `b2expr) : DelabM (TSyntax `b2expr) :=
  pure (parenIfGo b s)

def operand (parent : OpClass) (minPrec : Nat) (s : TSyntax `b2expr) : DelabM (TSyntax `b2expr) :=
  pure (operandGo parent minPrec s)

def binOpKind? (op : Name) : Option (SyntaxNodeKind × OpClass) :=
  (binOpInfo? op).map fun (k, c, _) => (k, c)

def binOpStx (op : Name) (a b : TSyntax `b2expr) : DelabM (TSyntax `b2expr) :=
  binOpStxGo op a b

def delabExprAt : DelabM (TSyntax `b2expr) := delabExprAtGo 65536

def delabExprCore : DelabM (TSyntax `b2expr) := delabExprCoreGo 65536

def delabArgs : DelabM (Array (TSyntax `b2expr)) := delabArgsGo 65536 #[]

def cmdsOf (cs : Array (TSyntax `b2cmd)) : TSyntax `b2cmds := mkB2Cmds cs

def blockOf (cs : Array (TSyntax `b2cmd)) : DelabM (TSyntax `b2block) := pure (mkB2Block cs)

def funcIdentOfStrLit? (e : Lean.Expr) : Option Ident := funcIdentOfStrLitGo e

def delabCmdsWith (head : DelabM (TSyntax `b2cmd)) : DelabM (Array (TSyntax `b2cmd)) :=
  delabCmdsWithGo head

def delabCmdAt : DelabM (TSyntax `b2cmd) := delabCmdDispatch 65536 false

def delabCmdCore : DelabM (TSyntax `b2cmd) := delabCmdDispatch 65536 true

def delabFunc (name : Lean.Expr) : DelabM (TSyntax `b2func) := do
  let some name := identOfStrLitGo name | failure
  let e := (← getExpr).consumeMData
  unless e.isAppOfArity ``LeanQbe.Bedrock2.Func.mk 3 do failure
  let some params := listElemsGo (fun x => (identOfStrLitGo x).map (·.raw)) 65536 (e.getArg! 0) #[]
    | failure
  let some rets := listElemsGo (fun x => (identOfStrLitGo x).map (·.raw)) 65536 (e.getArg! 1) #[]
    | failure
  let body := mkB2Block (← withNaryArg 2 (delabCmdsWithGo (delabCmdDispatch 65536 false)))
  let retOpt := if rets.isEmpty then mkNullNode #[]
    else mkNullNode #[mkAtom "->", mkAtom "(", mkSepNode rets, mkAtom ")"]
  return ⟨mkNode ``funcStx
    #[mkAtom "fn", name.raw, mkAtom "(", mkSepNode params, mkAtom ")", retOpt, body.raw]⟩

@[app_delab LeanQbe.Bedrock2.Expr.literal, app_delab LeanQbe.Bedrock2.Expr.var,
  app_delab LeanQbe.Bedrock2.Expr.load, app_delab LeanQbe.Bedrock2.Expr.inlinetable,
  app_delab LeanQbe.Bedrock2.Expr.op1, app_delab LeanQbe.Bedrock2.Expr.op,
  app_delab LeanQbe.Bedrock2.Expr.ite]
def delabExpr : Delab := do
  unless ← ppEnabled do failure
  let s ← delabExprCoreGo 65536
  return ⟨mkNode ``bedrock2Expr #[mkAtom "bedrock2_expr:(", s.raw, mkAtom ")"]⟩

@[app_delab LeanQbe.Bedrock2.Cmd.skip, app_delab LeanQbe.Bedrock2.Cmd.set,
  app_delab LeanQbe.Bedrock2.Cmd.unset, app_delab LeanQbe.Bedrock2.Cmd.store,
  app_delab LeanQbe.Bedrock2.Cmd.stackalloc, app_delab LeanQbe.Bedrock2.Cmd.cond,
  app_delab LeanQbe.Bedrock2.Cmd.seq, app_delab LeanQbe.Bedrock2.Cmd.while,
  app_delab LeanQbe.Bedrock2.Cmd.call, app_delab LeanQbe.Bedrock2.Cmd.interact]
def delabCmd : Delab := do
  unless ← ppEnabled do failure
  let cs ← delabCmdsWithGo (delabCmdDispatch 65536 true)
  return ⟨mkNode ``bedrock2Cmd #[mkAtom "bedrock2_cmd:(", (mkB2Cmds cs).raw, mkAtom ")"]⟩

@[app_delab Prod.mk]
def delabNamedFunc : Delab := do
  unless ← ppEnabled do failure
  let e := (← getExpr).consumeMData
  unless e.isAppOfArity ``Prod.mk 4 do failure
  unless (e.getArg! 0).isConstOf ``String && (e.getArg! 1).isConstOf ``Func do failure
  let f ← withNaryArg 3 (delabFunc (e.getArg! 2))
  return ⟨mkNode ``bedrock2Func #[mkAtom "bedrock2:(", f.raw, mkAtom ")"]⟩

end

end LeanQbe.Bedrock2.Notation
