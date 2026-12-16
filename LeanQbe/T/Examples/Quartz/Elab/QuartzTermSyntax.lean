/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Syntax
import Lean.Data.Options

/-!
# Quartz Surface Syntax Categories & Delaborators (`(quartz| ...)`)

Defines the `qterm` / `qpat` / `qletPat` / `qcallArg` / `qbvWidth` syntax categories, the
`(quartz| ...)` entry point, `pp.quartz`, and `@[app_delab]` pretty-printers for `QExpr`,
`QEExpr`, `QFnExpr`, `QFnEExpr`, `QFn`, and `QFns` — including:
- Re-folding `.bind`/`.upd` struct-update and struct-literal chains back into
  `{ s with f1 := v1, ... }` and `{ f1 := v1, ... : T }`.
- Parenthesizing nested `let` expressions on the RHS of a `let`.
- Re-recognizing uniform `ite` chains (including OR-patterns and bitmasks) back into `match`.
- Delaborating parametric-value/width bitvector literals (`$v#w`, `$(e)#w`, `1#w`).
- Delaborating `QFns.letFn` / `QFns.retFn` telescopes.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false

public section

namespace LeanQbe.T.Examples.Quartz.Elab

register_option pp.quartz : Bool := {
  defValue := true
  descr := "(pretty printer) display Quartz AST terms in `(quartz| ...)` notation"
}

/-- Unified Lean-like surface syntax category for Quartz expressions, bodies, and `QFns`. -/
declare_syntax_cat qterm (behavior := both)

/-- Pattern syntax for `match` arms inside `(quartz| ...)`. -/
declare_syntax_cat qpat (behavior := both)

/-- Bitvector literal width (`8`, `w`, `(n + 1)`) after `#`. -/
declare_syntax_cat qbvWidth

/-- Destructuring pattern for `let` bindings (`x`, `_`, `(a, b)`). -/
declare_syntax_cat qletPat

/-- Call argument (Quartz expression or bare `Nat` literal for spliced combinators). -/
declare_syntax_cat qcallArg

/-- Field assignment `f := e` or `f1.f2 := e` inside Quartz struct literals and updates. -/
declare_syntax_cat qfieldAssign

/-- Single `match` arm `| pat1 | pat2 => body` inside `(quartz| ...)`. -/
declare_syntax_cat qmatchArm

/-- Entry point for Lean-like Quartz terms (both `(quartz|let ...)` and `(quartz| ...)`). -/
syntax:max (name := quartzTerm) "(quartz|" ppHardSpace qterm ")" : term

/-! ### `qbvWidth`, `qletPat`, `qcallArg`, `qpat`, `qfieldAssign`, and `qmatchArm` Rules -/

syntax (name := qBvWidthNum) num : qbvWidth
syntax (name := qBvWidthIdent) ident : qbvWidth
syntax (name := qBvWidthParen) "(" term ")" : qbvWidth

syntax (name := qLetPatWild) "_" : qletPat
syntax (name := qLetPatIdent) (priority := low) ident : qletPat
syntax (name := qLetPatParen) "(" qletPat ")" : qletPat
syntax (name := qLetPatTuple) ppGroup("(" qletPat ", " sepBy1(qletPat, ", ") ")") : qletPat

syntax (name := qCallArgQTerm) qterm : qcallArg
syntax (name := qCallArgNat) (priority := low) num : qcallArg

syntax (name := qPatWild) "_" : qpat
syntax (name := qPatTrue) (priority := high) &"true" : qpat
syntax (name := qPatFalse) (priority := high) &"false" : qpat
syntax (name := qPatBv) num noWs "#" noWs qbvWidth : qpat
syntax (name := qPatSpliceTerm) ppGroup("$" noWs "(" term ")") : qpat
syntax (name := qPatSpliceIdent) "$" noWs ident : qpat
syntax:max (name := qPatBvSplice) qpat:max noWs "#" noWs qbvWidth : qpat
syntax (name := qPatMask) (priority := high) &"b" noWs str : qpat
syntax (name := qPatInl) (priority := high) &"inl" ppSpace ident : qpat
syntax (name := qPatDotInl) (priority := high) ".inl" ppSpace ident : qpat
syntax (name := qPatLeft) (priority := high) &"left" ppSpace ident : qpat
syntax (name := qPatInr) (priority := high) &"inr" ppSpace ident : qpat
syntax (name := qPatDotInr) (priority := high) ".inr" ppSpace ident : qpat
syntax (name := qPatRight) (priority := high) &"right" ppSpace ident : qpat
syntax (name := qPatEnum) (priority := low) ident : qpat

syntax (name := qFieldAssignStx) ident ppHardSpace ":=" ppHardSpace qterm : qfieldAssign

syntax (name := qMatchArmStx) "| " sepBy1(qpat, " | ") " => " qterm:10 : qmatchArm

/-! ### `qterm` Atomic & Compound Primary Rules (`max`) -/

syntax:max (name := qUnit) "(" ")" : qterm
syntax:max (name := qParen) ppGroup("(" qterm ")") : qterm
syntax:max (name := qTuple) ppGroup("(" qterm ", " sepBy1(qterm, ", ") ")") : qterm
syntax:max (name := qTrue) (priority := high) &"true" : qterm
syntax:max (name := qFalse) (priority := high) &"false" : qterm
syntax:max (name := qBvLit) num noWs "#" noWs qbvWidth : qterm
syntax:max (name := qBvLitSplice) qterm:max noWs "#" noWs qbvWidth : qterm
syntax:max (name := qConst) (priority := high) &"const" noWs "(" term ")" : qterm
syntax:max (name := qDefaultTy) (priority := high) &"default" noWs "(" term ")" : qterm
syntax:max (name := qDefault) (priority := high) &"default" : qterm
syntax:max (name := qArrayLit) ppGroup("#[" sepBy1(qterm, ", ") "]") : qterm
syntax:max (name := qZext) (priority := high) &"zext" noWs "(" term ", " qterm ")" : qterm
syntax:max (name := qSext) (priority := high) &"sext" noWs "(" term ", " qterm ")" : qterm
syntax:max (name := qSliceFn) (priority := high)
  &"slice" noWs "(" qterm ", " term ", " term ")" : qterm
syntax:max (name := qMulFn) (priority := high)
  &"mul" noWs "(" term ", " qterm ", " qterm ")" : qterm
syntax:max (name := qSpliceTerm) ppGroup("$" noWs "(" term ")") : qterm
syntax:max (name := qSpliceIdent) "$" noWs ident : qterm
syntax:max (name := qStructUpd)
  ppGroup("{" ppHardSpace qterm ppHardSpace "with" ppHardSpace
    sepBy1(qfieldAssign, ", ") ppHardSpace "}") : qterm
syntax:max (name := qStructLit)
  ppGroup("{" ppHardSpace sepBy(qfieldAssign, ", ") (" : " term)? ppHardSpace "}") : qterm
syntax:max (name := qIdent) (priority := low) ident : qterm

/-! ### Postfix Rules (`90`) -/

syntax:90 (name := qCallExpr) qterm:90 noWs "(" sepBy1(qcallArg, ", ") ")" : qterm
syntax:90 (name := qProjNum) qterm:90 "." noWs num : qterm
syntax:90 (name := qProjSci) qterm:90 "." noWs scientific : qterm
syntax:90 (name := qProjField) qterm:90 "." noWs ident : qterm
syntax:90 (name := qSliceRange) qterm:90 "[" term ":" term "]" : qterm
syntax:90 (name := qIndexNum) qterm:90 "[" num "]" : qterm
syntax:90 (name := qArrayUpdNum) qterm:90 "[" num " := " qterm "]" : qterm
syntax:90 (name := qArrayUpd) qterm:90 "[" qterm " := " qterm "]" : qterm
syntax:90 (name := qIndex) qterm:90 "[" qterm "]" : qterm

/-! ### Prefix Unary Rules (`85`) -/

syntax:85 (name := qNeg) "-" qterm:85 : qterm
syntax:85 (name := qBitNot) "~~~" qterm:85 : qterm
syntax:85 (name := qBoolNot) "!" qterm:85 : qterm
syntax:85 (name := qInl) (priority := high) &"inl" ppSpace qterm:85 : qterm
syntax:85 (name := qInr) (priority := high) &"inr" ppSpace qterm:85 : qterm

/-! ### Binary Operators (Lean-Matching Precedences) -/

syntax:75 (name := qShl) qterm:75 ppHardSpace "<<<" ppHardSpace qterm:76 : qterm
syntax:75 (name := qShr) qterm:75 ppHardSpace ">>>" ppHardSpace qterm:76 : qterm
syntax:75 (name := qSrs) qterm:75 ppHardSpace ".>>>" ppHardSpace qterm:76 : qterm

syntax:70 (name := qMul) qterm:70 ppHardSpace "*" ppHardSpace qterm:71 : qterm

syntax:65 (name := qAdd) qterm:65 ppHardSpace "+" ppHardSpace qterm:66 : qterm
syntax:65 (name := qSub) qterm:65 ppHardSpace "-" ppHardSpace qterm:66 : qterm
syntax:65 (name := qAppend) qterm:66 ppHardSpace "++" ppHardSpace qterm:65 : qterm

syntax:60 (name := qBitAnd) qterm:60 ppHardSpace "&&&" ppHardSpace qterm:61 : qterm
syntax:58 (name := qBitXor) qterm:58 ppHardSpace "^^^" ppHardSpace qterm:59 : qterm
syntax:55 (name := qBitOr) qterm:55 ppHardSpace "|||" ppHardSpace qterm:56 : qterm

syntax:50 (name := qEq) qterm:51 ppHardSpace "==" ppHardSpace qterm:51 : qterm
syntax:50 (name := qNe) qterm:51 ppHardSpace "!=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qLt) qterm:51 ppHardSpace "<" ppHardSpace qterm:51 : qterm
syntax:50 (name := qLe) qterm:51 ppHardSpace "<=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qGt) qterm:51 ppHardSpace ">" ppHardSpace qterm:51 : qterm
syntax:50 (name := qGe) qterm:51 ppHardSpace ">=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSlt) qterm:51 ppHardSpace ".<" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSle) qterm:51 ppHardSpace ".<=" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSgt) qterm:51 ppHardSpace ".>" ppHardSpace qterm:51 : qterm
syntax:50 (name := qSge) qterm:51 ppHardSpace ".>=" ppHardSpace qterm:51 : qterm

syntax:35 (name := qBoolAnd) qterm:36 ppHardSpace "&&" ppHardSpace qterm:35 : qterm
syntax:30 (name := qBoolOr) qterm:31 ppHardSpace "||" ppHardSpace qterm:30 : qterm

/-! ### Control Flow & Binders (`10`) -/

syntax:10 (name := qIte)
  ppGroup("if" ppHardSpace qterm ppHardSpace "then" ppHardSpace qterm ppSpace
    "else" ppHardSpace qterm:10) : qterm

syntax:10 (name := qLet)
  ppAllowUngrouped "let" ppHardSpace ident (" : " term)? ppHardSpace ":=" ppHardSpace qterm ";"?
    ppLine qterm:10 : qterm

syntax:10 (name := qLetPat)
  ppAllowUngrouped "let" ppHardSpace "(" qletPat ", " sepBy1(qletPat, ", ") ")"
    (" : " term)? ppHardSpace ":=" ppHardSpace qterm ";"?
    ppLine qterm:10 : qterm

syntax:10 (name := qUseFn)
  ppAllowUngrouped &"use" ppHardSpace ident ppHardSpace ":=" ppHardSpace term:arg ";"?
    ppLine qterm:10 : qterm

syntax:10 (name := qLetFn)
  ppAllowUngrouped "let" ppHardSpace &"fn" ppHardSpace ident
    "(" ident " : " term ")" (" : " term)? ppHardSpace ":=" ppHardSpace qterm ";"?
    ppLine qterm:10 : qterm

syntax:10 (name := qRetFn)
  ppGroup(&"fn" ppHardSpace ident
    "(" ident (" : " term)? ")" (" : " term)? ppHardSpace ":=" ppSpace qterm:10) : qterm

syntax:10 (name := qRetFnDyn)
  ppGroup(&"fn" ppHardSpace "$" noWs "(" term ")"
    "(" ident (" : " term)? ")" (" : " term)? ppHardSpace ":=" ppSpace qterm:10) : qterm

syntax:10 (name := qFun)
  ppGroup("fun" ppHardSpace ident ppHardSpace "=>" ppSpace qterm:10) : qterm

syntax:10 (name := qFunTyped)
  ppGroup("fun" ppHardSpace "(" ident " : " term ")" ppHardSpace "=>" ppSpace qterm:10) : qterm

syntax:10 (name := qMatch)
  ppGroup("match " qterm " with" (ppLine qmatchArm)+) : qterm

end LeanQbe.T.Examples.Quartz.Elab

end

meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Term PrettyPrinter Delaborator SubExpr

/-! ## Delaborators (`@[app_delab ...]`) for Round-Tripping to `(quartz| ...)` -/

/-- `(quartz| ...)` is already delimited by parentheses; isolate inner `qterm` precedences
so Lean function applications render `f (quartz| px.red)` rather than `f ((quartz| px.red))`. -/
@[parenthesizer LeanQbe.T.Examples.Quartz.Elab.quartzTerm]
public def parenthesizeQuartzTerm : PrettyPrinter.Parenthesizer := do
  PrettyPrinter.Parenthesizer.visitArgs do
    PrettyPrinter.Parenthesizer.visitToken
    let st ← get
    set { stxTrav := st.stxTrav : PrettyPrinter.Parenthesizer.State }
    PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `qterm 0
    modify fun st' =>
      { st' with minPrec := st.minPrec, contPrec := st.contPrec, contCat := st.contCat }
    PrettyPrinter.Parenthesizer.visitToken
  PrettyPrinter.Parenthesizer.addPrecCheck Parser.maxPrec
  modify fun st => { st with contPrec := some (Parser.maxPrec - 1) }

private abbrev QDelabRec := UInt8 → DelabM (TSyntax `qterm)

@[noinline] private def qNs : Name := `LeanQbe.T.Examples.Quartz
@[noinline] private def qElabNs : Name := Name.str qNs "Elab"
@[noinline] private def qElabName (s : String) : Name := Name.str qElabNs s
@[noinline] private def qName (a b : String) : Name := Name.str (Name.str qNs a) b
@[noinline] private def isQApp (e : Expr) (a b : String) (n : Nat) : Bool :=
  e.isAppOfArity (qName a b) n
@[noinline] private def isQAppFn (e : Expr) (a b : String) : Bool :=
  e.isAppOf (qName a b)

@[noinline] private def qKindTag (k : SyntaxNodeKind) : String :=
  match k with | .str p s => if p == qElabNs then s else "" | _ => ""

@[noinline] private def hasTag (tags t : String) : Bool :=
  !t.isEmpty && (tags.splitOn ("|" ++ t ++ "|")).length > 1

@[noinline] private def splitQHead (e : Expr) (fo ho : String) : Option (String × Nat) :=
  match e.getAppFn with
  | .const (.str (.str p ns) s) _ =>
    if p == qNs then
      if ns == fo then some (s, 1) else if ns == ho then some (s, 0) else none
    else none
  | _ => none

@[noinline] private def qHeadTag? (e : Expr) (ty : String) : Option String :=
  match e.getAppFn with
  | .const (.str (.str p ns) s) _ => if p == qNs && ns == ty then some s else none
  | _ => none

@[noinline] private def strLit? (e : Expr) : Option String :=
  match e with | .lit (.strVal s) => some s | _ => none

@[noinline] private def mkQNode (kind : String) (args : Array Syntax) : Syntax :=
  Syntax.node .none (qElabName kind) args
@[noinline] private def mkQTerm (kind : String) (args : Array Syntax) : TSyntax `qterm :=
  ⟨mkQNode kind args⟩
@[noinline] private def mkQSep (xs : Array Syntax) (sep : String) : Syntax :=
  mkNullNode (mkSepArray xs (mkAtom sep))
@[noinline] private def mkQUnitStx : TSyntax `qterm := mkQTerm "qUnit" #[mkAtom "(", mkAtom ")"]
@[noinline] private def mkQBoolStx (b : Bool) : TSyntax `qterm :=
  if b then mkQTerm "qTrue" #[mkAtom "true"] else mkQTerm "qFalse" #[mkAtom "false"]
@[noinline] private def mkQSpliceIdent (id : Ident) : TSyntax `qterm :=
  mkQTerm "qSpliceIdent" #[mkAtom "$", id]
@[noinline] private def mkQSpliceTerm (t : Term) : TSyntax `qterm :=
  mkQTerm "qSpliceTerm" #[mkAtom "$", mkAtom "(", t, mkAtom ")"]
@[noinline] private def mkQCall1Stx (fStx : Term) (arg : TSyntax `qterm) : TSyntax `qterm :=
  let ca := mkQNode "qCallArgQTerm" #[arg.raw]
  let fnNode := if fStx.raw.isIdent then mkQNode "qIdent" #[fStx.raw] else (mkQSpliceTerm fStx).raw
  mkQTerm "qCallExpr" #[fnNode, mkAtom "(", mkQSep #[ca] ",", mkAtom ")"]
@[noinline] private def mkQBvWidthNum (w : Nat) : TSyntax `qbvWidth :=
  ⟨mkQNode "qBvWidthNum" #[(Syntax.mkNumLit (toString w)).raw]⟩
@[noinline] private def mkQBvLitStx (v : Nat) (wStx : TSyntax `qbvWidth) : TSyntax `qterm :=
  mkQTerm "qBvLit" #[(Syntax.mkNumLit (toString v)).raw, mkAtom "#", wStx.raw]
@[noinline] private def mkQPatBvStx (v : Nat) (wStx : TSyntax `qbvWidth) : TSyntax `qpat :=
  ⟨mkQNode "qPatBv" #[(Syntax.mkNumLit (toString v)).raw, mkAtom "#", wStx.raw]⟩
@[noinline] private def mkQBvSpliceTermStx (vStx : Term) (wStx : TSyntax `qbvWidth) :
    TSyntax `qterm :=
  let lhs := if vStx.raw.isIdent then mkQSpliceIdent ⟨vStx.raw⟩ else mkQSpliceTerm vStx
  mkQTerm "qBvLitSplice" #[lhs.raw, mkAtom "#", wStx.raw]
@[noinline] private def mkQPatBvSpliceStx (vStx : Term) (wStx : TSyntax `qbvWidth) :
    TSyntax `qpat :=
  let lhs : Syntax :=
    if vStx.raw.isIdent then mkQNode "qPatSpliceIdent" #[mkAtom "$", vStx.raw]
    else mkQNode "qPatSpliceTerm" #[mkAtom "$", mkAtom "(", vStx.raw, mkAtom ")"]
  ⟨mkQNode "qPatBvSplice" #[lhs, mkAtom "#", wStx.raw]⟩
@[noinline] private def mkQMatchArm (pats : Array (TSyntax `qpat)) (body : TSyntax `qterm) :
    TSyntax `qmatchArm :=
  ⟨mkQNode "qMatchArmStx" #[mkAtom "|", mkQSep (pats.map (·.raw)) "|", mkAtom "=>", body.raw]⟩
@[noinline] private def mkQMatchStx (scrut : TSyntax `qterm) (arms : Array (TSyntax `qmatchArm)) :
    TSyntax `qterm :=
  mkQTerm "qMatch" #[mkAtom "match", scrut.raw, mkAtom "with", mkNullNode (arms.map (·.raw))]
@[noinline] private def mkQStructStx (isLit : Bool) (baseOrTy : Syntax)
    (assigns : Array (List String × TSyntax `qterm)) : TSyntax `qterm :=
  let aNodes := assigns.map fun (fs, v) =>
    let nm := fs.foldl (fun acc s => Name.str acc s) Name.anonymous
    mkQNode "qFieldAssignStx" #[(mkIdent nm).raw, mkAtom ":=", v.raw]
  let sep := mkQSep aNodes ","
  if isLit then
    mkQTerm "qStructLit" #[mkAtom "{", sep, mkNullNode #[mkAtom ":", baseOrTy], mkAtom "}"]
  else mkQTerm "qStructUpd" #[mkAtom "{", baseOrTy, mkAtom "with", sep, mkAtom "}"]
@[noinline] private def mkQIteStx (c t f : TSyntax `qterm) : TSyntax `qterm :=
  mkQTerm "qIte" #[mkAtom "if", c.raw, mkAtom "then", t.raw, mkAtom "else", f.raw]
@[noinline] private def mkQLetStx (xId : Ident) (rhs body : TSyntax `qterm) : TSyntax `qterm :=
  mkQTerm "qLet" #[mkAtom "let", xId.raw, mkNullNode, mkAtom ":=", rhs.raw,
    mkNullNode #[mkAtom ";"], body.raw]
@[noinline] private def mkQResizeStx (signed : Bool) (mStx : Term) (a : TSyntax `qterm) :
    TSyntax `qterm :=
  let (kind, tok) := if signed then ("qSext", "sext") else ("qZext", "zext")
  mkQTerm kind #[mkAtom tok, mkAtom "(", mStx.raw, mkAtom ",", a.raw, mkAtom ")"]
@[noinline] private def mkQSliceFnStx (aRaw : TSyntax `qterm) (sStx lStx : Term) : TSyntax `qterm :=
  mkQTerm "qSliceFn" #[mkAtom "slice", mkAtom "(", aRaw.raw, mkAtom ",", sStx.raw, mkAtom ",",
    lStx.raw, mkAtom ")"]
@[noinline] private def mkQMulFnStx (zStx : Term) (aRaw bRaw : TSyntax `qterm) : TSyntax `qterm :=
  mkQTerm "qMulFn" #[mkAtom "mul", mkAtom "(", zStx.raw, mkAtom ",", aRaw.raw, mkAtom ",",
    bRaw.raw, mkAtom ")"]
@[noinline] private def mkQLetFnStx (fId xId : Ident) (faStx fbStx : Term)
    (body contStx : TSyntax `qterm) : TSyntax `qterm :=
  mkQTerm "qLetFn" #[mkAtom "let", mkAtom "fn", fId.raw, mkAtom "(", xId.raw,
    mkAtom ":", faStx.raw, mkAtom ")", mkNullNode #[mkAtom ":", fbStx.raw],
    mkAtom ":=", body.raw, mkNullNode #[mkAtom ";"], contStx.raw]
@[noinline] private def mkQRetFnStx (s : String) (xId : Ident) (body : TSyntax `qterm) :
    TSyntax `qterm :=
  mkQTerm "qRetFn" #[mkAtom "fn", (mkIdent (Name.mkSimple s)).raw,
    mkAtom "(", xId.raw, mkNullNode, mkAtom ")", mkNullNode, mkAtom ":=", body.raw]
@[noinline] private def mkQRetFnDynStx (fnTerm : Term) (xId : Ident) (body : TSyntax `qterm) :
    TSyntax `qterm :=
  mkQTerm "qRetFnDyn" #[mkAtom "fn", mkAtom "$", mkAtom "(", fnTerm.raw, mkAtom ")",
    mkAtom "(", xId.raw, mkNullNode, mkAtom ")", mkNullNode, mkAtom ":=", body.raw]

@[noinline] private def qtermPrec (s : TSyntax `qterm) : Nat :=
  let t := qKindTag s.raw.getKind
  if hasTag "|qLet|qLetPat|qUseFn|qLetFn|qRetFn|qRetFnDyn|qIte|qFun|qFunTyped|qMatch|" t then 10
  else if t == "qBoolOr" then 30
  else if t == "qBoolAnd" then 35
  else if hasTag "|qEq|qNe|qLt|qLe|qGt|qGe|qSlt|qSle|qSgt|qSge|" t then 50
  else if t == "qBitOr" then 55
  else if t == "qBitXor" then 58
  else if t == "qBitAnd" then 60
  else if hasTag "|qAdd|qSub|qAppend|" t then 65
  else if t == "qMul" then 70
  else if hasTag "|qShl|qShr|qSrs|" t then 75
  else if hasTag "|qNeg|qBitNot|qBoolNot|qInl|qInr|" t then 85
  else if hasTag
    "|qProjNum|qProjSci|qProjField|qSliceRange|qIndexNum|qArrayUpdNum|qArrayUpd|qIndex|qCallExpr|"
    t then 90
  else 1024

@[noinline] private def qParenIf (cond : Bool) (s : TSyntax `qterm) : TSyntax `qterm :=
  if cond then mkQTerm "qParen" #[mkAtom "(", s.raw, mkAtom ")"] else s

@[noinline] private def mkQPrefixStx (kind tok : String) (aRaw : TSyntax `qterm) : TSyntax `qterm :=
  mkQTerm kind #[mkAtom tok, (qParenIf (qtermPrec aRaw < 85) aRaw).raw]

@[noinline] private def mkQInfixStx (kind tok : String) (precL precR : Nat)
    (strictL strictR : Bool) (aRaw bRaw : TSyntax `qterm) : TSyntax `qterm :=
  let a := qParenIf (if strictL then qtermPrec aRaw ≤ precL else qtermPrec aRaw < precL) aRaw
  let b := qParenIf (if strictR then qtermPrec bRaw ≤ precR else qtermPrec bRaw < precR) bRaw
  mkQTerm kind #[a.raw, mkAtom tok, b.raw]

private partial def endsWithLet (s : Syntax) : Bool :=
  let t := qKindTag s.getKind
  if hasTag "|qLet|qLetPat|qUseFn|qLetFn|" t then true
  else if t == "qIte" then endsWithLet (s.getArg 5)
  else if t == "qMatch" then
    let arms := (s.getArg 3).getArgs
    !arms.isEmpty && endsWithLet (arms.back!.getArg 3)
  else false

@[noinline] private def delabNatLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else e.rawNatLit?

@[noinline] private def isZeroBitType (t : Expr) : Bool :=
  isQApp t "QType" "unit" 0 || (isQApp t "QType" "bits" 1 && delabNatLit? (t.getArg! 0) == some 0)

@[noinline] private def isZeroBitVec0 (e : Expr) : Bool :=
  match splitQHead e "QExpr" "QFnExpr" with
  | some ("tt", off) => e.getAppNumArgs == 1 + off
  | some ("const", off) => e.getAppNumArgs == 3 + off && isZeroBitType (e.getArg! (1 + off))
  | _ => false

@[noinline] private def isBitsWidthOne (t : Expr) : Bool :=
  isQApp t "QType" "bool" 0 || (isQApp t "QType" "bits" 1 && delabNatLit? (t.getArg! 0) == some 1)

@[noinline] private def extractBitVecConst? (c : Expr) : Option (Nat × Nat) :=
  let (wE?, vE?) : Option Expr × Option Expr :=
    if c.isAppOfArity ``BitVec.ofNat 2 then (some (c.getArg! 0), some (c.getArg! 1))
    else if c.isAppOfArity ``OfNat.ofNat 3 then
      let ty := c.getArg! 0
      if ty.isAppOfArity ``BitVec 1 then (some (ty.getArg! 0), some (c.getArg! 1))
      else (none, none)
    else (none, none)
  match wE?, vE? with
  | some wE, some vE =>
    match delabNatLit? wE, delabNatLit? vE with
    | some wn, some vn => some (vn, wn)
    | _, _ => none
  | _, _ => none

private def isSimpleIdentStr (s : String) : Bool :=
  !s.isEmpty && s != "_" &&
  match s.toList with
  | c :: cs =>
    (c.isAlpha || c == '_') && cs.all fun ch => ch.isAlphanum || ch == '_' || ch == '\''
  | [] => false

private partial def extractStructPathFields? (p : Expr) : Option (List String) :=
  if isQApp p "QPath" "hole" 0 then some []
  else if isQApp p "QPath" "struct" 5 then
    match strLit? (p.getArg! 2) with
    | some s =>
      if isSimpleIdentStr s then (extractStructPathFields? (p.getArg! 3)).map (s :: ·) else none
    | none => none
  else none

@[noinline] private def isQuartzExprHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const (.str (.str p ns) s) _ =>
    if p != qNs then false
    else if ns == "QExpr" || ns == "QFnExpr" then
      hasTag "|const|var|get|unop|binop|ite|call|tt|btrue|bfalse|zero|" s
    else if ns == "QEExpr" || ns == "QFnEExpr" then
      hasTag "|ret|letE|bind|ite|case|upd|" s
    else if ns == "QFns" then s == "letFn" || s == "retFn"
    else ns == "QFn" && s == "mk"
  | _ => false

@[noinline] private def isQBinop (off : Nat) (e : Expr) : Bool :=
  isQApp e (if off == 1 then "QExpr" else "QFnExpr") "binop" (7 + off)

@[noinline] private def isQIte (off : Nat) (isExt : Bool) (e : Expr) : Bool :=
  let ns := if isExt then (if off == 1 then "QEExpr" else "QFnEExpr")
            else (if off == 1 then "QExpr" else "QFnExpr")
  isQApp e ns "ite" (5 + off)

@[noinline] private def isQUpd (off : Nat) (e : Expr) : Bool :=
  isQApp e (if off == 1 then "QEExpr" else "QFnEExpr") "upd" (6 + off)

@[noinline] private def isQBind (off : Nat) (e : Expr) : Bool :=
  isQApp e (if off == 1 then "QEExpr" else "QFnEExpr") "bind" (6 + off)

@[noinline] private def isQVarOf (off : Nat) (e : Expr) (fvarId : FVarId) : Bool :=
  isQApp e (if off == 1 then "QExpr" else "QFnExpr") "var" (3 + off) &&
    e.getArg! (2 + off) == Expr.fvar fvarId

@[noinline] private def extractConstExpr? (off : Nat) (e : Expr) : Option Expr :=
  if isQApp e (if off == 1 then "QExpr" else "QFnExpr") "const" (3 + off) then
    some (e.getArg! (2 + off))
  else none

@[noinline] private def extractDefaultStructConst? (off : Nat) (e : Expr) : Option Expr :=
  if isQApp e (if off == 1 then "QExpr" else "QFnExpr") "const" (3 + off) &&
      isQApp (e.getArg! (2 + off)) "QType" "default" 1 then
    some (e.getArg! (1 + off))
  else none

@[noinline] private def isQArrayIdx (off : Nat) (idxExpr : Expr) : Bool :=
  isQBinop off idxExpr &&
    isQAppFn (idxExpr.getArg! (4 + off)) "QBinop" "mkPair" &&
    isZeroBitVec0 (idxExpr.getArg! (6 + off))

private partial def extractStructFieldsList? (e : Expr) : MetaM (Option (List String)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf (e.getArg! 1)
    if hd.isAppOfArity ``Prod.mk 4 then
      let nmE ← whnf (hd.getArg! 2)
      let some nm := strLit? nmE | return none
      let some rest ← extractStructFieldsList? (e.getArg! 2) | return none
      return some (nm :: rest)
  return none

private def checkStructFieldsCovered (expected seen : List String) :
    List (List String × TSyntax `qterm) → Bool
  | [] => seen.length == expected.length
  | ([f], _) :: rest =>
    if seen.contains f || !expected.contains f then false
    else checkStructFieldsCovered expected (f :: seen) rest
  | _ => false

@[noinline] private def coversAllStructFields (structTy : Expr)
    (assigns : Array (List String × TSyntax `qterm)) : MetaM Bool := do
  let tyW ← whnf structTy
  if !isQApp tyW "QType" "struct" 2 then return false
  let some expected ← extractStructFieldsList? (tyW.getArg! 1) | return false
  return checkStructFieldsCovered expected [] assigns.toList

private def mkMaskChars (mask val : Nat) : Nat → List Char → List Char
  | 0, acc => acc
  | n + 1, acc =>
    let ch :=
      if ((mask >>> n) &&& 1) == 0 then '?'
      else if ((val >>> n) &&& 1) == 1 then '1'
      else '0'
    mkMaskChars mask val n (ch :: acc)

@[noinline] private def formatBitMaskStr? (w mask val : Nat) : Option String :=
  if w == 0 || mask == 0 || mask >= (1 <<< w) - 1 || (val &&& mask) != val then none
  else some (String.ofList (mkMaskChars mask val w []).reverse)

@[noinline] private def matchAtomicCond? (off : Nat) (condExpr : Expr) : Option (Expr × Bool) :=
  if isQBinop off condExpr && isQAppFn (condExpr.getArg! (4 + off)) "QBinop" "eqBits" then
    let lhs := condExpr.getArg! (5 + off)
    match extractConstExpr? off (condExpr.getArg! (6 + off)) with
    | some valC =>
      if isQBinop off lhs && isQAppFn (lhs.getArg! (4 + off)) "QBinop" "and" then
        match extractConstExpr? off (lhs.getArg! (6 + off)) with
        | some maskC =>
          match extractBitVecConst? maskC, extractBitVecConst? valC with
          | some (m, w1), some (v, w2) =>
            if w1 == w2 && (formatBitMaskStr? w1 m v).isSome then
              some (lhs.getArg! (5 + off), true)
            else none
          | _, _ => none
        | none => none
      else if (extractBitVecConst? valC).isSome || valC.isAppOfArity ``BitVec.ofNat 2 then
        some (lhs, false)
      else none
    | none => none
  else none

private partial def analyzeMatchCond? (off : Nat) (condExpr : Expr) :
    Option (Expr × Nat × Bool) :=
  if isQBinop off condExpr then
    let op := condExpr.getArg! (4 + off)
    if isQApp op "QBinop" "or" 1 && delabNatLit? (op.getArg! 0) == some 1 then
      match analyzeMatchCond? off (condExpr.getArg! (5 + off)),
            analyzeMatchCond? off (condExpr.getArg! (6 + off)) with
      | some (s1, n1, m1), some (s2, n2, m2) =>
        if s1 == s2 then some (s1, n1 + n2, m1 || m2) else none
      | _, _ => none
    else (matchAtomicCond? off condExpr).map fun (s, m) => (s, 1, m)
  else none

@[noinline] private def ppQuartzEnabled : DelabM Bool := do
  if ← getPPOption getPPExplicit then return false
  return (← getOptions).getBool `pp.quartz true

@[noinline] private def delabRawQuartz : DelabM Term :=
  withOptions (·.setBool `pp.quartz false) delab

@[noinline] private def atArgQ (i : Nat) (d : DelabM (TSyntax `qterm)) :
    DelabM (TSyntax `qterm) := withNaryArg i d
@[noinline] private def atArg2Q (i j : Nat) (d : DelabM (TSyntax `qterm)) :
    DelabM (TSyntax `qterm) := withNaryArg i (withNaryArg j d)
@[noinline] private def atArgRaw (i : Nat) : DelabM Term := withNaryArg i delabRawQuartz
@[noinline] private def atArgDelab (i : Nat) : DelabM Term := withNaryArg i delab
@[noinline] private def atArg2Delab (i j : Nat) : DelabM Term := withNaryArg i (withNaryArg j delab)

@[noinline] private def mkQBvWidthStx (t : Term) (e : Expr) : TSyntax `qbvWidth :=
  if let some n := delabNatLit? e then mkQBvWidthNum n
  else if t.raw.isIdent then ⟨mkQNode "qBvWidthIdent" #[t.raw]⟩
  else ⟨mkQNode "qBvWidthParen" #[mkAtom "(", t.raw, mkAtom ")"]⟩

@[noinline] private def delabBitVecOfNat (cExpr : Expr) :
    DelabM (TSyntax `qbvWidth × Option Nat × Option Term) := do
  let wTerm ← atArgRaw 0
  let wStx := mkQBvWidthStx wTerm (cExpr.getArg! 0)
  if let some vn := delabNatLit? (cExpr.getArg! 1) then return (wStx, some vn, none)
  return (wStx, none, some (← atArgRaw 1))

@[noinline] private def delabFallbackSplice (disableQuartzAtRoot : Bool) :
    DelabM (TSyntax `qterm) := do
  let t ← if disableQuartzAtRoot then delabRawQuartz else delab
  return if t.raw.isIdent then mkQSpliceIdent ⟨t.raw⟩ else mkQSpliceTerm t

@[noinline] private def delabOrSplice (d : DelabM (TSyntax `qterm)) : DelabM (TSyntax `qterm) :=
  try d catch _ => do delabFallbackSplice (isQuartzExprHead (← getExpr))

@[noinline] private def delabBinderWithName (argIdx : Nat) (delabBody : DelabM (TSyntax `qterm)) :
    DelabM (Ident × TSyntax `qterm) :=
  withNaryArg argIdx do
    unless (← getExpr).isLambda do failure
    withBindingBodyUnusedName fun stx => do return (⟨stx⟩, ← delabBody)

@[noinline] private def failQ : DelabM (TSyntax `qterm) := failure

@[noinline] private def pureMatchPat? (off : Nat) (lhs valC : Expr) : Option (TSyntax `qpat) :=
  if isQBinop off lhs && isQAppFn (lhs.getArg! (4 + off)) "QBinop" "and" then
    match extractConstExpr? off (lhs.getArg! (6 + off)) with
    | some maskC =>
      match extractBitVecConst? maskC, extractBitVecConst? valC with
      | some (m, w1), some (v, w2) =>
        if w1 == w2 then
          (formatBitMaskStr? w1 m v).map fun ms =>
            ⟨mkQNode "qPatMask" #[mkAtom "b", (Syntax.mkStrLit ms).raw]⟩
        else none
      | _, _ => none
    | none => none
  else (extractBitVecConst? valC).map fun (v, w) => mkQPatBvStx v (mkQBvWidthNum w)

@[noinline] private def pureQConst? (off : Nat) (e : Expr) : Option (TSyntax `qterm) :=
  if isZeroBitVec0 e then some mkQUnitStx
  else
    let cExpr := e.getArg! (2 + off)
    let boolHit? :=
      if isBitsWidthOne (e.getArg! (1 + off)) then
        match extractBitVecConst? cExpr with
        | some (1, 1) => some (mkQBoolStx true)
        | some (0, 1) => some (mkQBoolStx false)
        | _ => none
      else none
    match boolHit? with
    | some r => some r
    | none => (extractBitVecConst? cExpr).map fun (v, w) => mkQBvLitStx v (mkQBvWidthNum w)

@[noinline] private def pureShortQExpr? (tag : String) (off : Nat) (e : Expr) :
    Option (TSyntax `qterm) :=
  if e.getAppNumArgs == 1 + off then
    if tag == "tt" then some mkQUnitStx
    else if tag == "btrue" then some (mkQBoolStx true)
    else if tag == "bfalse" then some (mkQBoolStx false)
    else none
  else if tag == "zero" && e.getAppNumArgs == 2 + off then
    (delabNatLit? (e.getArg! (1 + off))).map fun w => mkQBvLitStx 0 (mkQBvWidthNum w)
  else none

@[noinline] private def classifyQGet? (off : Nat) (pExpr idxExpr : Expr) :
    Option (UInt8 × String) :=
  match qHeadTag? pExpr "QPath" with
  | none => none
  | some tag =>
    if tag == "pairL" && pExpr.getAppNumArgs == 2 &&
        isQApp (pExpr.getArg! 0) "QPath" "hole" 0 && isZeroBitVec0 idxExpr then some (0, "1")
    else if tag == "pairR" && pExpr.getAppNumArgs == 2 &&
        isQApp (pExpr.getArg! 1) "QPath" "hole" 0 && isZeroBitVec0 idxExpr then some (0, "2")
    else if tag == "struct" && pExpr.getAppNumArgs == 5 &&
        isQApp (pExpr.getArg! 3) "QPath" "hole" 0 && isZeroBitVec0 idxExpr then
      match strLit? (pExpr.getArg! 2) with
      | some s => if isSimpleIdentStr s then some (1, s) else none
      | none => none
    else if tag == "array" && pExpr.getAppNumArgs == 3 &&
        isQApp (pExpr.getArg! 1) "QPath" "hole" 0 && isQArrayIdx off idxExpr then some (2, "")
    else none

@[noinline] private def mkQGetProjStx (kind : UInt8) (fld : String) (rRaw : TSyntax `qterm) :
    TSyntax `qterm :=
  let r := (qParenIf (qtermPrec rRaw < 90) rRaw).raw
  if kind == 0 then mkQTerm "qProjNum" #[r, mkAtom ".", (Syntax.mkNumLit fld).raw]
  else mkQTerm "qProjField" #[r, mkAtom ".", (mkIdent (Name.mkSimple fld)).raw]

@[noinline] private def unopPrefix? (tag : String) (nArgs : Nat) : Option (String × String) :=
  if nArgs == 1 then
    if tag == "not" then some ("qBitNot", "~~~")
    else if tag == "opp" then some ("qNeg", "-")
    else none
  else if nArgs == 2 then
    if tag == "left" then some ("qInl", "inl")
    else if tag == "right" then some ("qInr", "inr")
    else none
  else none

@[noinline] private def mkQSliceLitStx (aRaw : TSyntax `qterm) (s l : Nat) : TSyntax `qterm :=
  if l == 1 then
    let a := (qParenIf (qtermPrec aRaw < 90) aRaw).raw
    mkQTerm "qIndexNum" #[a, mkAtom "[", (Syntax.mkNumLit (toString s)).raw, mkAtom "]"]
  else if l > 1 then
    let a := (qParenIf (qtermPrec aRaw < 90) aRaw).raw
    mkQTerm "qSliceRange" #[a, mkAtom "[", (Syntax.mkNumLit (toString (s + l - 1))).raw,
      mkAtom ":", (Syntax.mkNumLit (toString s)).raw, mkAtom "]"]
  else mkQSliceFnStx aRaw (Syntax.mkNumLit (toString s)) (Syntax.mkNumLit "0")

private def lookupInfixSpec (t : String) :
    List (String × String × String × Nat) → Option (String × String × Nat)
  | [] => none
  | (k, stxK, tok, prec) :: rest =>
    if k == t then some (stxK, tok, prec) else lookupInfixSpec t rest

@[noinline] private def pureQBinop? (tag : String) (opExpr : Expr) (aRaw bRaw : TSyntax `qterm) :
    Option (TSyntax `qterm) :=
  let n := opExpr.getAppNumArgs
  if tag == "app" && n == 2 then some (mkQInfixStx "qAppend" "++" 65 65 true false bRaw aRaw)
  else if n == 1 then
    if tag == "eqBits" then some (mkQInfixStx "qEq" "==" 50 50 true true aRaw bRaw)
    else if tag == "and" then
      if delabNatLit? (opExpr.getArg! 0) == some 1 then
        some (mkQInfixStx "qBoolAnd" "&&" 35 35 true false aRaw bRaw)
      else some (mkQInfixStx "qBitAnd" "&&&" 60 60 false true aRaw bRaw)
    else if tag == "or" then
      if delabNatLit? (opExpr.getArg! 0) == some 1 then
        some (mkQInfixStx "qBoolOr" "||" 30 30 true false aRaw bRaw)
      else some (mkQInfixStx "qBitOr" "|||" 55 55 false true aRaw bRaw)
    else
      (lookupInfixSpec tag [("add", "qAdd", "+", 65), ("sub", "qSub", "-", 65),
        ("xor", "qBitXor", "^^^", 58), ("slu", "qShl", "<<<", 75),
        ("sru", "qShr", ">>>", 75), ("srs", "qSrs", ".>>>", 75)]).map fun (k, tok, p) =>
          mkQInfixStx k tok p p false true aRaw bRaw
  else if tag == "compare" && n == 3 then
    let signed := (opExpr.getArg! 0).isConstOf ``Bool.true
    match qHeadTag? (opExpr.getArg! 1) "QCompare" with
    | some ct =>
      let tbl := if signed then [("lt", "qSlt", ".<", 50), ("le", "qSle", ".<=", 50),
          ("gt", "qSgt", ".>", 50), ("ge", "qSge", ".>=", 50)]
        else [("lt", "qLt", "<", 50), ("le", "qLe", "<=", 50),
          ("gt", "qGt", ">", 50), ("ge", "qGe", ">=", 50)]
      (lookupInfixSpec ct tbl).map fun (k, tok, p) => mkQInfixStx k tok p p true true aRaw bRaw
    | none => none
  else none

@[noinline] private def checkStructUpdNode? (off : Nat) (updE : Expr)
    (hintE? : Option Expr) (expectedFVar? : Option FVarId) : Option (List String) :=
  if !isQUpd off updE then none
  else
    match extractStructPathFields? (updE.getArg! (2 + off)) with
    | none => none
    | some fields =>
      if fields.isEmpty || !isZeroBitVec0 (updE.getArg! (3 + off)) then none
      else if match hintE? with
        | some hE => strLit? hE != some ("upd_" ++ "_".intercalate fields)
        | none => false then none
      else if match expectedFVar? with
        | some fv => !isQVarOf off (updE.getArg! (4 + off)) fv ||
                     (updE.getArg! (5 + off)).containsFVar fv
        | none => false then none
      else some fields

private partial def delabQTupleTail (rec : QDelabRec) (off : Nat) :
    DelabM (Array (TSyntax `qterm)) := do
  let e ← getExpr
  if isQBinop off e && isQAppFn (e.getArg! (4 + off)) "QBinop" "mkPair" then
    let a ← atArgQ (5 + off) (rec 0)
    let bs ← withNaryArg (6 + off) (delabQTupleTail rec off)
    return #[a] ++ bs
  return #[← rec 0]

private partial def delabMatchScrutFromCond (rec : QDelabRec) (off : Nat) :
    DelabM (TSyntax `qterm) := do
  let e ← getExpr
  if isQBinop off e then
    let op := e.getArg! (4 + off)
    if isQAppFn op "QBinop" "or" then
      return ← atArgQ (5 + off) (delabMatchScrutFromCond rec off)
    if isQAppFn op "QBinop" "eqBits" then
      let lhs := e.getArg! (5 + off)
      if isQBinop off lhs && isQAppFn (lhs.getArg! (4 + off)) "QBinop" "and" then
        return ← atArg2Q (5 + off) (5 + off) (rec 0)
      return ← atArgQ (5 + off) (rec 0)
  failQ

private partial def delabMatchCondPats (off : Nat) : DelabM (Array (TSyntax `qpat)) := do
  let e ← getExpr
  if isQBinop off e then
    let op := e.getArg! (4 + off)
    if isQApp op "QBinop" "or" 1 && delabNatLit? (op.getArg! 0) == some 1 then
      let pL ← withNaryArg (5 + off) (delabMatchCondPats off)
      let pR ← withNaryArg (6 + off) (delabMatchCondPats off)
      return pL ++ pR
    if isQApp op "QBinop" "eqBits" 1 then
      if let some valC := extractConstExpr? off (e.getArg! (6 + off)) then
        if let some pat := pureMatchPat? off (e.getArg! (5 + off)) valC then
          return #[pat]
        if valC.isAppOfArity ``BitVec.ofNat 2 then
          let (wStx, vn?, vT?) ←
            withNaryArg (6 + off) (withNaryArg (2 + off) (delabBitVecOfNat valC))
          if let some vn := vn? then return #[mkQPatBvStx vn wStx]
          if let some vTerm := vT? then return #[mkQPatBvSpliceStx vTerm wStx]
  failure

private partial def collectMatchChain (rec : QDelabRec) (off : Nat) (isExt : Bool)
    (targetScrut : Expr) :
    DelabM (Array (TSyntax `qmatchArm) × TSyntax `qterm × Nat × Bool) := do
  let e ← getExpr
  let bodyMode : UInt8 := if isExt then 1 else 0
  if isQIte off isExt e then
    if let some (s, nPats, hasMask) := analyzeMatchCond? off (e.getArg! (2 + off)) then
      if s == targetScrut then
        let pats ← withNaryArg (2 + off) (delabMatchCondPats off)
        let bodyStx ← atArgQ (3 + off) (rec bodyMode)
        let (restArms, defStx, restPats, restMask) ←
          withNaryArg (4 + off) (collectMatchChain rec off isExt targetScrut)
        return (#[mkQMatchArm pats bodyStx] ++ restArms, defStx,
          nPats + restPats, hasMask || restMask)
  return (#[], ← rec bodyMode, 0, false)

@[noinline] private def tryDelabIteAsMatch (rec : QDelabRec) (off : Nat) (isExt : Bool) :
    DelabM (Option (TSyntax `qterm)) := do
  let e ← getExpr
  let some (scrutExpr, _, _) := analyzeMatchCond? off (e.getArg! (2 + off)) | return none
  let (arms, defStx, totalPats, anyMask) ← collectMatchChain rec off isExt scrutExpr
  if arms.size ≥ 2 || (arms.size == 1 && (totalPats ≥ 2 || anyMask)) then
    let scrutStx ← atArgQ (2 + off) (delabMatchScrutFromCond rec off)
    let wildArm := mkQMatchArm #[⟨mkQNode "qPatWild" #[mkAtom "_"]⟩] defStx
    return some (mkQMatchStx scrutStx (arms.push wildArm))
  return none

@[noinline] private def delabQConst (off : Nat) (e : Expr) : DelabM (TSyntax `qterm) := do
  if e.getAppNumArgs != 3 + off then return ← failQ
  if let some s := pureQConst? off e then return s
  let cExpr := e.getArg! (2 + off)
  if cExpr.isAppOfArity ``BitVec.ofNat 2 then
    let (wStx, vn?, vT?) ← withNaryArg (2 + off) (delabBitVecOfNat cExpr)
    if let some vn := vn? then return mkQBvLitStx vn wStx
    if let some vTerm := vT? then return mkQBvSpliceTermStx vTerm wStx
  let cStx ← atArgRaw (2 + off)
  return mkQTerm "qConst" #[mkAtom "const", mkAtom "(", cStx.raw, mkAtom ")"]

@[noinline] private def delabQGet (rec : QDelabRec) (off : Nat) (e : Expr) :
    DelabM (TSyntax `qterm) := do
  if e.getAppNumArgs != 5 + off then return ← failQ
  let some (kind, fld) := classifyQGet? off (e.getArg! (2 + off)) (e.getArg! (4 + off))
    | return ← failQ
  let rRaw ← atArgQ (3 + off) (rec 0)
  if kind < 2 then return mkQGetProjStx kind fld rRaw
  let iStx ← atArg2Q (4 + off) (5 + off) (rec 0)
  return mkQTerm "qIndex" #[(qParenIf (qtermPrec rRaw < 90) rRaw).raw, mkAtom "[", iStx.raw,
    mkAtom "]"]

@[noinline] private def delabQUnop (rec : QDelabRec) (off : Nat) (e : Expr) :
    DelabM (TSyntax `qterm) := do
  if e.getAppNumArgs != 5 + off then return ← failQ
  let opExpr := e.getArg! (3 + off)
  let some tag := qHeadTag? opExpr "QUnop" | return ← failQ
  if let some (k, tok) := unopPrefix? tag opExpr.getAppNumArgs then
    return mkQPrefixStx k tok (← atArgQ (4 + off) (rec 0))
  if tag == "isZero" && opExpr.getAppNumArgs == 1 then
    let argExpr := e.getArg! (4 + off)
    if isQBinop off argExpr && isQAppFn (argExpr.getArg! (4 + off)) "QBinop" "eqBits" then
      let aRaw ← atArg2Q (4 + off) (5 + off) (rec 0)
      let bRaw ← atArg2Q (4 + off) (6 + off) (rec 0)
      return mkQInfixStx "qNe" "!=" 50 50 true true aRaw bRaw
    return mkQPrefixStx "qBoolNot" "!" (← atArgQ (4 + off) (rec 0))
  if tag == "resize" && opExpr.getAppNumArgs == 3 then
    let signedE := opExpr.getArg! 0
    if signedE.isConstOf ``Bool.true || signedE.isConstOf ``Bool.false then
      return mkQResizeStx (signedE.isConstOf ``Bool.true) (← atArg2Delab (3 + off) 2)
        (← atArgQ (4 + off) (rec 0))
  if tag == "slice" && opExpr.getAppNumArgs == 3 then
    let aRaw ← atArgQ (4 + off) (rec 0)
    match delabNatLit? (opExpr.getArg! 1), delabNatLit? (opExpr.getArg! 2) with
    | some s, some l => return mkQSliceLitStx aRaw s l
    | _, _ => return mkQSliceFnStx aRaw (← atArg2Delab (3 + off) 1) (← atArg2Delab (3 + off) 2)
  failQ

@[noinline] private def delabQBinop (rec : QDelabRec) (off : Nat) (e : Expr) :
    DelabM (TSyntax `qterm) := do
  if e.getAppNumArgs != 7 + off then return ← failQ
  let opExpr := e.getArg! (4 + off)
  let some tag := qHeadTag? opExpr "QBinop" | return ← failQ
  let aRaw ← atArgQ (5 + off) (rec 0)
  let bRaw ← atArgQ (6 + off) (rec 0)
  if let some res := pureQBinop? tag opExpr aRaw bRaw then return res
  if tag == "mkPair" && opExpr.getAppNumArgs == 2 then
    let rest ← withNaryArg (6 + off) (delabQTupleTail rec off)
    return mkQTerm "qTuple"
      #[mkAtom "(", aRaw.raw, mkAtom ",", mkQSep (rest.map (·.raw)) ",", mkAtom ")"]
  if tag == "mul" && opExpr.getAppNumArgs == 3 then
    if (← isDefEq (opExpr.getArg! 0) (opExpr.getArg! 1)) &&
       (← isDefEq (opExpr.getArg! 1) (opExpr.getArg! 2)) then
      return mkQInfixStx "qMul" "*" 70 70 false true aRaw bRaw
    return mkQMulFnStx (← atArg2Delab (4 + off) 2) aRaw bRaw
  failQ

@[noinline] private def delabQExprCore (rec : QDelabRec) : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  let some (tag, off) := splitQHead e "QExpr" "QFnExpr" | return ← failQ
  if let some s := pureShortQExpr? tag off e then return s
  if tag == "const" then return ← delabQConst off e
  if tag == "var" && e.getAppNumArgs == 3 + off then
    let xStx ← atArgDelab (2 + off)
    if xStx.raw.isIdent && xStx.raw.getId != `_ then return mkQTerm "qIdent" #[xStx.raw]
  if tag == "get" then return ← delabQGet rec off e
  if tag == "unop" then return ← delabQUnop rec off e
  if tag == "binop" then return ← delabQBinop rec off e
  if tag == "ite" && e.getAppNumArgs == 5 + off then
    if let some matchStx ← tryDelabIteAsMatch rec off false then return matchStx
    return mkQIteStx (← atArgQ (2 + off) (rec 0)) (← atArgQ (3 + off) (rec 0))
      (← atArgQ (4 + off) (rec 0))
  if tag == "call" && e.getAppNumArgs == 5 + off then
    return mkQCall1Stx (← atArgRaw (3 + off)) (← atArgQ (4 + off) (rec 0))
  failQ

private partial def collectStructUpdTail (rec : QDelabRec) (off : Nat) (expectedFVar : FVarId) :
    DelabM (Option (Array (List String × TSyntax `qterm))) := do
  let e ← getExpr
  if let some fields := checkStructUpdNode? off e none (some expectedFVar) then
    return some #[(fields, ← atArgQ (5 + off) (rec 0))]
  if isQBind off e && !(e.getArg! (5 + off)).containsFVar expectedFVar then
    if let some fields := checkStructUpdNode? off (e.getArg! (4 + off))
        (some (e.getArg! (1 + off))) (some expectedFVar) then
      let vStx ← atArg2Q (4 + off) (5 + off) (rec 0)
      let tail? ← withNaryArg (5 + off) do
        unless (← getExpr).isLambda do return none
        withBindingBodyUnusedName fun uStx => do
          let some uDecl := (← getLCtx).findFromUserName? uStx.getId | return none
          collectStructUpdTail rec off uDecl.fvarId
      if let some tail := tail? then return some (#[(fields, vStx)] ++ tail)
  return none

@[noinline] private def delabStructLitOrUpd (rec : QDelabRec) (off : Nat) (inBind : Bool)
    (baseExpr : Expr) (assigns : Array (List String × TSyntax `qterm)) :
    DelabM (TSyntax `qterm) := do
  if let some structTy := extractDefaultStructConst? off baseExpr then
    if ← coversAllStructFields structTy assigns then
      let tyStx ←
        if inBind then withNaryArg (4 + off) (withNaryArg (4 + off) (atArgRaw (1 + off)))
        else withNaryArg (4 + off) (atArgRaw (1 + off))
      return mkQStructStx true tyStx.raw assigns
  let baseStx ← if inBind then atArg2Q (4 + off) (4 + off) (rec 0) else atArgQ (4 + off) (rec 0)
  return mkQStructStx false baseStx.raw assigns

@[noinline] private def tryDelabBindStructChain (rec : QDelabRec) (off : Nat) :
    DelabM (Option (TSyntax `qterm)) := do
  let e ← getExpr
  let rhs := e.getArg! (4 + off)
  let some fields1 := checkStructUpdNode? off rhs (some (e.getArg! (1 + off))) none | return none
  let v1Stx ← atArg2Q (4 + off) (5 + off) (rec 0)
  let tail? ← withNaryArg (5 + off) do
    unless (← getExpr).isLambda do return none
    withBindingBodyUnusedName fun uStx => do
      let some uDecl := (← getLCtx).findFromUserName? uStx.getId | return none
      collectStructUpdTail rec off uDecl.fvarId
  let some tail := tail? | return none
  return some (← delabStructLitOrUpd rec off true (rhs.getArg! (4 + off))
    (#[(fields1, v1Stx)] ++ tail))

@[noinline] private def delabQUpd (rec : QDelabRec) (off : Nat) (e : Expr) :
    DelabM (TSyntax `qterm) := do
  if e.getAppNumArgs != 6 + off then return ← failQ
  if let some fields := checkStructUpdNode? off e none none then
    let v ← atArgQ (5 + off) (rec 0)
    return ← delabStructLitOrUpd rec off false (e.getArg! (4 + off)) #[(fields, v)]
  let pExpr := e.getArg! (2 + off)
  if isQApp pExpr "QPath" "array" 3 && isQApp (pExpr.getArg! 1) "QPath" "hole" 0 &&
      isQArrayIdx off (e.getArg! (3 + off)) then
    let sRaw ← atArgQ (4 + off) (rec 0)
    let i ← atArg2Q (3 + off) (5 + off) (rec 0)
    let v ← atArgQ (5 + off) (rec 0)
    return mkQTerm "qArrayUpd" #[(qParenIf (qtermPrec sRaw < 90) sRaw).raw,
      mkAtom "[", i.raw, mkAtom ":=", v.raw, mkAtom "]"]
  failQ

@[noinline] private def delabQEExprCore (rec : QDelabRec) : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  let some (tag, off) := splitQHead e "QEExpr" "QFnEExpr" | return ← failQ
  if tag == "ret" && e.getAppNumArgs == 3 + off then return ← atArgQ (2 + off) (rec 0)
  if (tag == "letE" || tag == "bind") && e.getAppNumArgs == 6 + off then
    let isBind := tag == "bind"
    if isBind then
      if let some structStx ← tryDelabBindStructChain rec off then return structStx
    let rhsRaw ← atArgQ (4 + off) (rec (if isBind then 1 else 0))
    let (xId, body) ← delabBinderWithName (5 + off) (rec 1)
    return mkQLetStx xId (qParenIf (endsWithLet rhsRaw.raw) rhsRaw) body
  if tag == "ite" && e.getAppNumArgs == 5 + off then
    if let some matchStx ← tryDelabIteAsMatch rec off true then return matchStx
    return mkQIteStx (← atArgQ (2 + off) (rec 0)) (← atArgQ (3 + off) (rec 1))
      (← atArgQ (4 + off) (rec 1))
  if tag == "case" && e.getAppNumArgs == 7 + off then
    let scrut ← atArgQ (4 + off) (rec 0)
    let (lId, lBody) ← delabBinderWithName (5 + off) (rec 1)
    let (rId, rBody) ← delabBinderWithName (6 + off) (rec 1)
    return mkQMatchStx scrut #[
      mkQMatchArm #[⟨mkQNode "qPatInl" #[mkAtom "inl", lId.raw]⟩] lBody,
      mkQMatchArm #[⟨mkQNode "qPatInr" #[mkAtom "inr", rId.raw]⟩] rBody]
  if tag == "upd" then return ← delabQUpd rec off e
  failQ

@[noinline] private def delabQFnsCore (rec : QDelabRec) : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  let some tag := qHeadTag? e "QFns" | return ← failQ
  if tag == "letFn" && e.getAppNumArgs == 10 then
    if let (some fnS, some argS) := (strLit? (e.getArg! 6), strLit? (e.getArg! 7)) then
      let faStx ← atArgRaw 4
      let fbStx ← atArgRaw 5
      let (xId, bodyRaw) ← delabBinderWithName 8 (rec 1)
      let (fId, contStx) ← delabBinderWithName 9 (rec 2)
      if fnS == fId.getId.eraseMacroScopes.toString &&
          argS == xId.getId.eraseMacroScopes.toString then
        return mkQLetFnStx fId xId faStx fbStx (qParenIf (endsWithLet bodyRaw.raw) bodyRaw) contStx
  if tag == "retFn" && e.getAppNumArgs == 7 then
    if let some argS := strLit? (e.getArg! 5) then
      let (xId, body) ← delabBinderWithName 6 (rec 1)
      if argS == xId.getId.eraseMacroScopes.toString then
        if let some s := strLit? (e.getArg! 4) then
          if isSimpleIdentStr s then return mkQRetFnStx s xId body
        return mkQRetFnDynStx (← atArgRaw 4) xId body
  failQ

private partial def delabQMode (mode : UInt8) : DelabM (TSyntax `qterm) :=
  delabOrSplice <|
    if mode == 0 then delabQExprCore delabQMode
    else if mode == 1 then delabQEExprCore delabQMode
    else delabQFnsCore delabQMode

@[noinline] private def runQuartzDelab (core : DelabM (TSyntax `qterm)) : Delab := do
  unless ← ppQuartzEnabled do failure
  let s ← core
  annotateTermInfo ⟨mkQNode "quartzTerm" #[mkAtom "(quartz|", s.raw, mkAtom ")"]⟩

@[app_delab QExpr.const, app_delab QExpr.var, app_delab QExpr.get,
  app_delab QExpr.unop, app_delab QExpr.binop, app_delab QExpr.ite,
  app_delab QExpr.call, app_delab QExpr.tt, app_delab QExpr.btrue,
  app_delab QExpr.bfalse, app_delab QExpr.zero,
  app_delab QFnExpr.const, app_delab QFnExpr.var, app_delab QFnExpr.get,
  app_delab QFnExpr.unop, app_delab QFnExpr.binop, app_delab QFnExpr.ite,
  app_delab QFnExpr.call, app_delab QFnExpr.tt, app_delab QFnExpr.btrue,
  app_delab QFnExpr.bfalse, app_delab QFnExpr.zero]
public def delabQExprTerm : Delab := runQuartzDelab (delabQExprCore delabQMode)

@[app_delab QEExpr.ret, app_delab QEExpr.letE, app_delab QEExpr.bind,
  app_delab QEExpr.ite, app_delab QEExpr.case, app_delab QEExpr.upd,
  app_delab QFnEExpr.ret, app_delab QFnEExpr.letE, app_delab QFnEExpr.bind,
  app_delab QFnEExpr.ite, app_delab QFnEExpr.case, app_delab QFnEExpr.upd]
public def delabQEExprTerm : Delab := runQuartzDelab (delabQEExprCore delabQMode)

@[app_delab QFn.mk]
public def delabQFnTerm : Delab := runQuartzDelab do
  unless isQApp (← getExpr) "QFn" "mk" 4 do failure
  let (xId, body) ← delabBinderWithName 3 (delabQMode 1)
  return mkQTerm "qFun" #[mkAtom "fun", xId.raw, mkAtom "=>", body.raw]

@[app_delab QFns.letFn, app_delab QFns.retFn]
public def delabQFnsTerm : Delab := runQuartzDelab (delabQFnsCore delabQMode)

end LeanQbe.T.Examples.Quartz.Elab

end
