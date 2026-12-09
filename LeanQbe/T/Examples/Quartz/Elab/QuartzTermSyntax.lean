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

public meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Term PrettyPrinter Delaborator SubExpr

/-! ## Delaborators (`@[app_delab ...]`) for Round-Tripping to `(quartz| ...)` -/

/-- `(quartz| ...)` is already delimited by parentheses; isolate inner `qterm` precedences
so Lean function applications render `f (quartz| px.red)` rather than `f ((quartz| px.red))`. -/
@[parenthesizer LeanQbe.T.Examples.Quartz.Elab.quartzTerm]
def parenthesizeQuartzTerm : PrettyPrinter.Parenthesizer := do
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

private def ppQuartzEnabled : DelabM Bool := do
  if ← getPPOption getPPExplicit then return false
  return (← getOptions).getBool `pp.quartz true

private def mkQSpliceIdent (id : Ident) : TSyntax `qterm :=
  ⟨Syntax.node .none ``qSpliceIdent #[mkAtom "$", id]⟩

private def mkQSpliceTerm (t : Term) : TSyntax `qterm :=
  ⟨Syntax.node .none ``qSpliceTerm #[mkAtom "$", mkAtom "(", t, mkAtom ")"]⟩

private def mkQSpliceCall (f : Term) (args : Array (TSyntax `qcallArg)) : TSyntax `qterm :=
  let argsNode := mkNullNode (mkSepArray (args.map (·.raw)) (mkAtom ","))
  ⟨Syntax.node .none ``qCallExpr
    #[(mkQSpliceTerm f).raw, mkAtom "(", argsNode, mkAtom ")"]⟩

private def qtermPrec (s : TSyntax `qterm) : Nat :=
  match s.raw.getKind with
  | ``qLet | ``qLetPat | ``qUseFn | ``qLetFn | ``qRetFn | ``qRetFnDyn
  | ``qIte | ``qFun | ``qFunTyped | ``qMatch => 10
  | ``qBoolOr => 30
  | ``qBoolAnd => 35
  | ``qEq | ``qNe | ``qLt | ``qLe | ``qGt | ``qGe
  | ``qSlt | ``qSle | ``qSgt | ``qSge => 50
  | ``qBitOr => 55
  | ``qBitXor => 58
  | ``qBitAnd => 60
  | ``qAdd | ``qSub | ``qAppend => 65
  | ``qMul => 70
  | ``qShl | ``qShr | ``qSrs => 75
  | ``qNeg | ``qBitNot | ``qBoolNot | ``qInl | ``qInr => 85
  | ``qProjNum | ``qProjSci | ``qProjField | ``qSliceRange
  | ``qIndexNum | ``qArrayUpdNum | ``qArrayUpd | ``qIndex | ``qCallExpr => 90
  | _ => 1024

private def qParenIf (cond : Bool) (s : TSyntax `qterm) : DelabM (TSyntax `qterm) :=
  if cond then `(qterm| ($s)) else pure s

/-- Returns `true` if `s` ends in a trailing `let` binder that would capture a following `;`. -/
private partial def endsWithLet (s : Syntax) : Bool :=
  match s.getKind with
  | ``qLet | ``qLetPat | ``qUseFn | ``qLetFn => true
  | ``qIte => endsWithLet s[5]
  | ``qMatch =>
    let arms := s[3].getArgs
    !arms.isEmpty && endsWithLet arms.back![3]
  | _ => false

private def delabNatLit? (e : Expr) : Option Nat :=
  match_expr e with
  | OfNat.ofNat _ n _ => n.rawNatLit?
  | _ => e.rawNatLit?

private def isZeroBitVec0 (e : Expr) : Bool :=
  match_expr e with
  | QExpr.tt _ _ => true
  | QFnExpr.tt _ => true
  | QExpr.const _ _ t _ =>
    match_expr t with
    | QType.unit => true
    | QType.bits n => delabNatLit? n == some 0
    | _ => false
  | QFnExpr.const _ t _ =>
    match_expr t with
    | QType.unit => true
    | QType.bits n => delabNatLit? n == some 0
    | _ => false
  | _ => false

private def isBitsWidthOne (t : Expr) : Bool :=
  match_expr t with
  | QType.bool => true
  | QType.bits n => delabNatLit? n == some 1
  | _ => false

private def extractBitVecConst? (c : Expr) : Option (Nat × Nat) :=
  match_expr c with
  | BitVec.ofNat w v =>
    match delabNatLit? w, delabNatLit? v with
    | some wn, some vn => some (vn, wn)
    | _, _ => none
  | OfNat.ofNat ty v _ =>
    match_expr ty with
    | BitVec w =>
      match delabNatLit? w, delabNatLit? v with
      | some wn, some vn => some (vn, wn)
      | _, _ => none
    | _ => none
  | _ => none

private def isSimpleIdentStr (s : String) : Bool :=
  !s.isEmpty && s != "_" &&
  match s.toList with
  | c :: cs =>
    (c.isAlpha || c == '_') && cs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '\'')
  | [] => false

private partial def extractStructPathFields? (p : Expr) : Option (List String) :=
  match_expr p with
  | QPath.hole => some []
  | QPath.struct _ _ fname inner _ =>
    match fname with
    | .lit (.strVal s) =>
      if isSimpleIdentStr s then
        (extractStructPathFields? inner).map (s :: ·)
      else none
    | _ => none
  | _ => none

private def mkDottedIdent (parts : List String) : Ident :=
  let nm := parts.foldl (fun acc s => Name.str acc s) Name.anonymous
  mkIdent nm

private def mkQBvWidthStx (t : Term) (e : Expr) : DelabM (TSyntax `qbvWidth) := do
  if let some n := delabNatLit? e then
    `(qbvWidth| $(Syntax.mkNumLit (toString n)):num)
  else if t.raw.isIdent then
    let id : Ident := ⟨t.raw⟩
    `(qbvWidth| $id:ident)
  else
    `(qbvWidth| ($t:term))

private def mkQBvLitFromWidth (v : Nat) (wStx : TSyntax `qbvWidth) : DelabM (TSyntax `qterm) :=
  `(qterm| $(Syntax.mkNumLit (toString v)):num#$wStx:qbvWidth)

private def mkQBvSpliceTermStx (vStx : Term) (wStx : TSyntax `qbvWidth) : TSyntax `qterm :=
  let lhs := if vStx.raw.isIdent then mkQSpliceIdent ⟨vStx.raw⟩ else mkQSpliceTerm vStx
  ⟨Syntax.node .none ``qBvLitSplice #[lhs.raw, mkAtom "#", wStx.raw]⟩

private def mkQPatBvSpliceStx (vStx : Term) (wStx : TSyntax `qbvWidth) : TSyntax `qpat :=
  let lhs : Syntax :=
    if vStx.raw.isIdent then Syntax.node .none ``qPatSpliceIdent #[mkAtom "$", vStx.raw]
    else Syntax.node .none ``qPatSpliceTerm #[mkAtom "$", mkAtom "(", vStx.raw, mkAtom ")"]
  ⟨Syntax.node .none ``qPatBvSplice #[lhs, mkAtom "#", wStx.raw]⟩

private def delabFallbackSplice (disableQuartzAtRoot : Bool) : DelabM (TSyntax `qterm) := do
  let t ←
    if disableQuartzAtRoot then
      withOptions (·.setBool `pp.quartz false) delab
    else
      delab
  if t.raw.isIdent then
    return mkQSpliceIdent ⟨t.raw⟩
  else
    return mkQSpliceTerm t

private def delabBinderWithName (argIdx : Nat) (hintStr? : Option String)
    (delabBody : DelabM (TSyntax `qterm)) : DelabM (Ident × TSyntax `qterm) :=
  withNaryArg argIdx do
    let e ← getExpr
    let .lam nm _ _ _ := e | failure
    let _ :=
      let clean := nm.eraseMacroScopes
      if clean.isAnonymous || clean == `_ then
        match hintStr? with
        | some s => if isSimpleIdentStr s then Name.mkSimple s else `x
        | none => `x
      else clean
    withBindingBodyUnusedName fun stx => do
      let body ← delabBody
      return (⟨stx⟩, body)

private def isQuartzExprHead (e : Expr) : Bool :=
  let fn := e.getAppFn
  match fn with
  | .const nm _ =>
    nm == ``QExpr.const || nm == ``QExpr.var || nm == ``QExpr.get ||
    nm == ``QExpr.unop || nm == ``QExpr.binop || nm == ``QExpr.ite ||
    nm == ``QExpr.call || nm == ``QExpr.tt || nm == ``QExpr.btrue ||
    nm == ``QExpr.bfalse || nm == ``QExpr.zero ||
    nm == ``QFnExpr.const || nm == ``QFnExpr.var || nm == ``QFnExpr.get ||
    nm == ``QFnExpr.unop || nm == ``QFnExpr.binop || nm == ``QFnExpr.ite ||
    nm == ``QFnExpr.call || nm == ``QFnExpr.tt || nm == ``QFnExpr.btrue ||
    nm == ``QFnExpr.bfalse || nm == ``QFnExpr.zero ||
    nm == ``QEExpr.ret || nm == ``QEExpr.letE || nm == ``QEExpr.bind ||
    nm == ``QEExpr.ite || nm == ``QEExpr.case || nm == ``QEExpr.upd ||
    nm == ``QFnEExpr.ret || nm == ``QFnEExpr.letE || nm == ``QFnEExpr.bind ||
    nm == ``QFnEExpr.ite || nm == ``QFnEExpr.case || nm == ``QFnEExpr.upd ||
    nm == ``QFn.mk || nm == ``QFns.letFn || nm == ``QFns.retFn
  | _ => false

/-- Check if `baseExpr` is `.const structTy (QType.default structTy')`. -/
private def extractDefaultStructConst? (off : Nat) (baseExpr : Expr) : Option Expr :=
  if off == 1 && baseExpr.isAppOfArity ``QExpr.const 4 then
    let tE := baseExpr.getArg! 2
    let cE := baseExpr.getArg! 3
    if cE.isAppOfArity ``QType.default 1 then some tE else none
  else if off == 0 && baseExpr.isAppOfArity ``QFnExpr.const 3 then
    let tE := baseExpr.getArg! 1
    let cE := baseExpr.getArg! 2
    if cE.isAppOfArity ``QType.default 1 then some tE else none
  else none

/-- Extract the concrete field names of a `QType.struct` expression (for struct-literal folding). -/
private partial def extractStructFieldNames? (structTy : Expr) : MetaM (Option (List String)) := do
  let tyW ← whnf structTy
  match_expr tyW with
  | QType.struct _ fieldsExpr =>
    let rec go (e : Expr) : MetaM (Option (List String)) := do
      let e ← whnf e
      match_expr e with
      | List.nil _ => return some []
      | List.cons _ hd tl =>
        let hd ← whnf hd
        match_expr hd with
        | Prod.mk _ _ nmE _ =>
          let nmE ← whnf nmE
          let .lit (.strVal nm) := nmE | return none
          let some rest ← go tl | return none
          return some (nm :: rest)
        | _ => return none
      | _ => return none
    go fieldsExpr
  | _ => return none

/-- Check whether `assigns` covers all fields of `structTy` with single-level unique field names. -/
private def coversAllStructFields (structTy : Expr)
    (assigns : Array (List String × TSyntax `qterm)) : MetaM Bool := do
  let some expected ← extractStructFieldNames? structTy | return false
  let mut seen : Std.HashSet String := {}
  for (fields, _) in assigns do
    match fields with
    | [f] =>
      if seen.contains f || !expected.contains f then return false
      seen := seen.insert f
    | _ => return false
  return seen.size == expected.length

/-- Build a `b"10??"` bitmask string from `(w, mask, val)` if valid (non-trivial mask,
all don't-care bits in `val` are 0). -/
private def formatBitMaskStr? (w mask val : Nat) : Option String :=
  if w == 0 || mask == 0 || mask >= (1 <<< w) - 1 then none
  else if (val &&& mask) != val then none
  else
    let chars := (List.range w).map fun idx =>
      let bitPos := w - 1 - idx
      let mBit := (mask >>> bitPos) &&& 1
      let vBit := (val >>> bitPos) &&& 1
      if mBit == 0 then '?'
      else if vBit == 1 then '1'
      else '0'
    some (String.ofList chars)

private inductive DelabMatchPat where
  | exactLit (v w : Nat)
  | exactParam (wArgPath : Bool) -- delaborated directly via `delabMatchPatAt`
  | mask (str : String)

/-- Test whether `e` is `QExpr.binop` / `QFnExpr.binop` with matching `off`. -/
private def isQBinop (off : Nat) (e : Expr) : Bool :=
  (off == 1 && e.isAppOfArity ``QExpr.binop 8) ||
  (off == 0 && e.isAppOfArity ``QFnExpr.binop 7)

private def isQIte (off : Nat) (isExt : Bool) (e : Expr) : Bool :=
  if isExt then
    (off == 1 && e.isAppOfArity ``QEExpr.ite 6) ||
    (off == 0 && e.isAppOfArity ``QFnEExpr.ite 5)
  else
    (off == 1 && e.isAppOfArity ``QExpr.ite 6) ||
    (off == 0 && e.isAppOfArity ``QFnExpr.ite 5)

private def isQUpd (off : Nat) (e : Expr) : Bool :=
  (off == 1 && e.isAppOfArity ``QEExpr.upd 7) ||
  (off == 0 && e.isAppOfArity ``QFnEExpr.upd 6)

private def isQBind (off : Nat) (e : Expr) : Bool :=
  (off == 1 && e.isAppOfArity ``QEExpr.bind 7) ||
  (off == 0 && e.isAppOfArity ``QFnEExpr.bind 6)

private def isQVarOf (off : Nat) (e : Expr) (fvarId : FVarId) : Bool :=
  if off == 1 && e.isAppOfArity ``QExpr.var 4 then
    e.getArg! 3 == Expr.fvar fvarId
  else if off == 0 && e.isAppOfArity ``QFnExpr.var 3 then
    e.getArg! 2 == Expr.fvar fvarId
  else false

private def extractConstExpr? (off : Nat) (e : Expr) : Option Expr :=
  if off == 1 && e.isAppOfArity ``QExpr.const 4 then some (e.getArg! 3)
  else if off == 0 && e.isAppOfArity ``QFnExpr.const 3 then some (e.getArg! 2)
  else none

/-- Extract `(scrutExpr, isMask)` from a single atomic match condition `scrut == c` or
`(scrut &&& mask) == val`. -/
private def matchAtomicCond? (off : Nat) (condExpr : Expr) : Option (Expr × Bool) :=
  if isQBinop off condExpr && (condExpr.getArg! (4 + off)).isAppOf ``QBinop.eqBits then
    let lhs := condExpr.getArg! (5 + off)
    let rhs := condExpr.getArg! (6 + off)
    match extractConstExpr? off rhs with
    | some valC =>
      if isQBinop off lhs && (lhs.getArg! (4 + off)).isAppOf ``QBinop.and then
        let scrut := lhs.getArg! (5 + off)
        let maskE := lhs.getArg! (6 + off)
        match extractConstExpr? off maskE with
        | some maskC =>
          match extractBitVecConst? maskC, extractBitVecConst? valC with
          | some (m, w1), some (v, w2) =>
            if w1 == w2 && (formatBitMaskStr? w1 m v).isSome then
              some (scrut, true)
            else none
          | _, _ => none
        | none => none
      else if (extractBitVecConst? valC).isSome || valC.isAppOfArity ``BitVec.ofNat 2 then
        some (lhs, false)
      else none
    | none => none
  else none

/-- Extract the scrutinee expression and `(count, anyMask)` from a possibly OR-combined
match condition `c1 || c2 || ...` on the same scrutinee. -/
private partial def analyzeMatchCond? (off : Nat) (condExpr : Expr) :
    Option (Expr × Nat × Bool) :=
  if isQBinop off condExpr then
    let op := condExpr.getArg! (4 + off)
    match_expr op with
    | QBinop.or wE =>
      if delabNatLit? wE == some 1 then
        match analyzeMatchCond? off (condExpr.getArg! (5 + off)),
              analyzeMatchCond? off (condExpr.getArg! (6 + off)) with
        | some (s1, n1, m1), some (s2, n2, m2) =>
          if s1 == s2 then some (s1, n1 + n2, m1 || m2) else none
        | _, _ => none
      else none
    | _ =>
      (matchAtomicCond? off condExpr).map fun (s, m) => (s, 1, m)
  else none

mutual

private partial def delabQExprAt : DelabM (TSyntax `qterm) := do
  try delabQExprCore catch _ =>
    delabFallbackSplice (isQuartzExprHead (← getExpr))

private partial def delabQTupleTail (off : Nat) : DelabM (Array (TSyntax `qterm)) := do
  let e ← getExpr
  let isPair :=
    (off == 1 && e.isAppOfArity ``QExpr.binop 8 &&
      (e.getArg! 5).isAppOf ``QBinop.mkPair) ||
    (off == 0 && e.isAppOfArity ``QFnExpr.binop 7 &&
      (e.getArg! 4).isAppOf ``QBinop.mkPair)
  if isPair then
    let a ← withNaryArg (5 + off) delabQExprAt
    let bs ← withNaryArg (6 + off) (delabQTupleTail off)
    return #[a] ++ bs
  else
    return #[← delabQExprAt]

private partial def delabMatchScrutFromCond (off : Nat) : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  if isQBinop off e then
    let op := e.getArg! (4 + off)
    if op.isAppOf ``QBinop.or then
      return ← withNaryArg (5 + off) (delabMatchScrutFromCond off)
    if op.isAppOf ``QBinop.eqBits then
      let lhs := e.getArg! (5 + off)
      if isQBinop off lhs && (lhs.getArg! (4 + off)).isAppOf ``QBinop.and then
        return ← withNaryArg (5 + off) (withNaryArg (5 + off) delabQExprAt)
      return ← withNaryArg (5 + off) delabQExprAt
  failure

private partial def delabMatchCondPats (off : Nat) : DelabM (Array (TSyntax `qpat)) := do
  let e ← getExpr
  if isQBinop off e then
    let op := e.getArg! (4 + off)
    match_expr op with
    | QBinop.or wE =>
      if delabNatLit? wE == some 1 then
        let pL ← withNaryArg (5 + off) (delabMatchCondPats off)
        let pR ← withNaryArg (6 + off) (delabMatchCondPats off)
        return pL ++ pR
      failure
    | QBinop.eqBits _ =>
      let lhs := e.getArg! (5 + off)
      let rhs := e.getArg! (6 + off)
      let some valC := extractConstExpr? off rhs | failure
      if isQBinop off lhs && (lhs.getArg! (4 + off)).isAppOf ``QBinop.and then
        let maskE := lhs.getArg! (6 + off)
        let some maskC := extractConstExpr? off maskE | failure
        let (some (m, w1), some (v, w2)) := (extractBitVecConst? maskC, extractBitVecConst? valC)
          | failure
        let some ms := formatBitMaskStr? w1 m v | failure
        unless w1 == w2 do failure
        let strStx : TSyntax `str := Syntax.mkStrLit ms
        let pat : TSyntax `qpat := ⟨Syntax.node .none ``qPatMask #[mkAtom "b", strStx.raw]⟩
        return #[pat]
      if let some (v, w) := extractBitVecConst? valC then
        let wStx ← `(qbvWidth| $(Syntax.mkNumLit (toString w)):num)
        let pat ← `(qpat| $(Syntax.mkNumLit (toString v)):num#$wStx:qbvWidth)
        return #[pat]
      if valC.isAppOfArity ``BitVec.ofNat 2 then
        let wArg := valC.getArg! 0
        let vArg := valC.getArg! 1
        let wTerm ← withNaryArg (6 + off) (withNaryArg (2 + off) (withNaryArg 0
          (withOptions (·.setBool `pp.quartz false) delab)))
        let wStx ← mkQBvWidthStx wTerm wArg
        if let some vn := delabNatLit? vArg then
          let pat ← `(qpat| $(Syntax.mkNumLit (toString vn)):num#$wStx:qbvWidth)
          return #[pat]
        let vTerm ← withNaryArg (6 + off) (withNaryArg (2 + off) (withNaryArg 1
          (withOptions (·.setBool `pp.quartz false) delab)))
        return #[mkQPatBvSpliceStx vTerm wStx]
      failure
    | _ => failure
  failure

private partial def collectMatchChain (off : Nat) (isExt : Bool) (targetScrut : Expr) :
    DelabM (Array (TSyntax `qmatchArm) × TSyntax `qterm × Nat × Bool) := do
  let e ← getExpr
  if isQIte off isExt e then
    let condExpr := e.getArg! (2 + off)
    if let some (s, nPats, hasMask) := analyzeMatchCond? off condExpr then
      if s == targetScrut then
        let pats ← withNaryArg (2 + off) (delabMatchCondPats off)
        let bodyStx ← withNaryArg (3 + off) (if isExt then delabQEExprAt else delabQExprAt)
        let arm ← `(qmatchArm| | $[$pats]|* => $bodyStx)
        let (restArms, defStx, restPats, restMask) ←
          withNaryArg (4 + off) (collectMatchChain off isExt targetScrut)
        return (#[arm] ++ restArms, defStx, nPats + restPats, hasMask || restMask)
  let defStx ← if isExt then delabQEExprAt else delabQExprAt
  return (#[], defStx, 0, false)

private partial def tryDelabIteAsMatch (off : Nat) (isExt : Bool) :
    DelabM (Option (TSyntax `qterm)) := do
  let e ← getExpr
  let condExpr := e.getArg! (2 + off)
  let some (scrutExpr, _, _) := analyzeMatchCond? off condExpr | return none
  let (arms, defStx, totalPats, anyMask) ← collectMatchChain off isExt scrutExpr
  -- Fold into `match` if ≥2 arms, or 1 arm with an OR-pattern or bitmask pattern
  if arms.size ≥ 2 || (arms.size == 1 && (totalPats ≥ 2 || anyMask)) then
    let scrutStx ← withNaryArg (2 + off) (delabMatchScrutFromCond off)
    let wildArm ← `(qmatchArm| | _ => $defStx)
    let allArms := arms.push wildArm
    return some (← `(qterm| match $scrutStx with $[$allArms]*))
  return none

private partial def delabQExprCore : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  -- Shorthand constant helpers
  if e.isAppOfArity ``QExpr.tt 2 || e.isAppOfArity ``QFnExpr.tt 1 then
    return ← `(qterm| ())
  if e.isAppOfArity ``QExpr.btrue 2 || e.isAppOfArity ``QFnExpr.btrue 1 then
    return ← `(qterm| true)
  if e.isAppOfArity ``QExpr.bfalse 2 || e.isAppOfArity ``QFnExpr.bfalse 1 then
    return ← `(qterm| false)
  if e.isAppOfArity ``QExpr.zero 3 || e.isAppOfArity ``QFnExpr.zero 2 then
    let wArg := if e.isAppOfArity ``QExpr.zero 3 then e.getArg! 2 else e.getArg! 1
    if let some w := delabNatLit? wArg then
      let wStx ← `(qbvWidth| $(Syntax.mkNumLit (toString w)):num)
      return ← mkQBvLitFromWidth 0 wStx
    failure
  -- Determine `off`: `1` for `QExpr` (has `fn`), `0` for `QFnExpr`
  let fnName := e.getAppFn.constName?
  let some nm := fnName | failure
  match nm with
  | ``QExpr.const | ``QFnExpr.const =>
    let off := if nm == ``QExpr.const then 1 else 0
    unless e.getAppNumArgs == 3 + off do failure
    let tExpr := e.getArg! (1 + off)
    let cExpr := e.getArg! (2 + off)
    if isZeroBitVec0 e then
      return ← `(qterm| ())
    if isBitsWidthOne tExpr then
      if let some (v, 1) := extractBitVecConst? cExpr then
        if v == 1 then return ← `(qterm| true)
        if v == 0 then return ← `(qterm| false)
    if let some (v, w) := extractBitVecConst? cExpr then
      let wStx ← `(qbvWidth| $(Syntax.mkNumLit (toString w)):num)
      return ← mkQBvLitFromWidth v wStx
    -- Parametric value and/or width: `BitVec.ofNat w v`
    if cExpr.isAppOfArity ``BitVec.ofNat 2 then
      let wArg := cExpr.getArg! 0
      let vArg := cExpr.getArg! 1
      let wTerm ← withNaryArg (2 + off) (withNaryArg 0
        (withOptions (·.setBool `pp.quartz false) delab))
      let wStx ← mkQBvWidthStx wTerm wArg
      if let some vn := delabNatLit? vArg then
        return ← mkQBvLitFromWidth vn wStx
      let vTerm ← withNaryArg (2 + off) (withNaryArg 1
        (withOptions (·.setBool `pp.quartz false) delab))
      return mkQBvSpliceTermStx vTerm wStx
    let cStx ← withNaryArg (2 + off) (withOptions (·.setBool `pp.quartz false) delab)
    `(qterm| const($cStx))
  | ``QExpr.var | ``QFnExpr.var =>
    let off := if nm == ``QExpr.var then 1 else 0
    unless e.getAppNumArgs == 3 + off do failure
    let xStx ← withNaryArg (2 + off) delab
    if xStx.raw.isIdent then
      let id : Ident := ⟨xStx.raw⟩
      if id.getId != `_ then
        return ← `(qterm| $id:ident)
    failure
  | ``QExpr.get | ``QFnExpr.get =>
    let off := if nm == ``QExpr.get then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let pExpr := e.getArg! (2 + off)
    let idxExpr := e.getArg! (4 + off)
    match_expr pExpr with
    | QPath.pairL inner _ =>
      unless inner.isConstOf ``QPath.hole && isZeroBitVec0 idxExpr do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      `(qterm| $r.$(Syntax.mkNumLit "1"):num)
    | QPath.pairR _ inner =>
      unless inner.isConstOf ``QPath.hole && isZeroBitVec0 idxExpr do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      `(qterm| $r.$(Syntax.mkNumLit "2"):num)
    | QPath.struct _ _ fname inner _ =>
      unless inner.isConstOf ``QPath.hole && isZeroBitVec0 idxExpr do failure
      let .lit (.strVal s) := fname | failure
      unless isSimpleIdentStr s do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      let fId := mkIdent (Name.mkSimple s)
      `(qterm| $r.$fId:ident)
    | QPath.array _ inner _ =>
      unless inner.isConstOf ``QPath.hole do failure
      let idxOk :=
        (off == 1 && idxExpr.isAppOfArity ``QExpr.binop 8 &&
          (idxExpr.getArg! 5).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 7)) ||
        (off == 0 && idxExpr.isAppOfArity ``QFnExpr.binop 7 &&
          (idxExpr.getArg! 4).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 6))
      unless idxOk do failure
      let rRaw ← withNaryArg (3 + off) delabQExprAt
      let r ← qParenIf (qtermPrec rRaw < 90) rRaw
      let iStx ← withNaryArg (4 + off) (withNaryArg (5 + off) delabQExprAt)
      `(qterm| $r[$iStx:qterm])
    | _ => failure
  | ``QExpr.unop | ``QFnExpr.unop =>
    let off := if nm == ``QExpr.unop then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let opExpr := e.getArg! (3 + off)
    let argExpr := e.getArg! (4 + off)
    match_expr opExpr with
    | QUnop.isZero _ =>
      -- Sugar `!(a == b)` → `a != b`
      let isEqBits :=
        (off == 1 && argExpr.isAppOfArity ``QExpr.binop 8 &&
          (argExpr.getArg! 5).isAppOf ``QBinop.eqBits) ||
        (off == 0 && argExpr.isAppOfArity ``QFnExpr.binop 7 &&
          (argExpr.getArg! 4).isAppOf ``QBinop.eqBits)
      if isEqBits then
        let aRaw ← withNaryArg (4 + off) (withNaryArg (5 + off) delabQExprAt)
        let bRaw ← withNaryArg (4 + off) (withNaryArg (6 + off) delabQExprAt)
        let a ← qParenIf (qtermPrec aRaw ≤ 50) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 50) bRaw
        return ← `(qterm| $a != $b)
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| !$a)
    | QUnop.not _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| ~~~$a)
    | QUnop.opp _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| -$a)
    | QUnop.left _ _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| inl $a)
    | QUnop.right _ _ =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      let a ← qParenIf (qtermPrec aRaw < 85) aRaw
      `(qterm| inr $a)
    | QUnop.resize signedE _ _ =>
      let mStx ← withNaryArg (3 + off) (withNaryArg 2 delab)
      let a ← withNaryArg (4 + off) delabQExprAt
      if signedE.isConstOf ``Bool.true then `(qterm| sext($mStx, $a))
      else if signedE.isConstOf ``Bool.false then `(qterm| zext($mStx, $a))
      else failure
    | QUnop.slice _ startE lenE =>
      let aRaw ← withNaryArg (4 + off) delabQExprAt
      match delabNatLit? startE, delabNatLit? lenE with
      | some s, some 1 =>
        let a ← qParenIf (qtermPrec aRaw < 90) aRaw
        `(qterm| $a[$(Syntax.mkNumLit (toString s)):num])
      | some s, some l =>
        if l > 1 then
          let a ← qParenIf (qtermPrec aRaw < 90) aRaw
          let hi : Term := Syntax.mkNumLit (toString (s + l - 1))
          let lo : Term := Syntax.mkNumLit (toString s)
          `(qterm| $a[$hi:term : $lo:term])
        else
          let sStx : Term := Syntax.mkNumLit (toString s)
          let lStx : Term := Syntax.mkNumLit "0"
          `(qterm| slice($aRaw, $sStx, $lStx))
      | _, _ =>
        let sStx ← withNaryArg (3 + off) (withNaryArg 1 delab)
        let lStx ← withNaryArg (3 + off) (withNaryArg 2 delab)
        `(qterm| slice($aRaw, $sStx, $lStx))
    | _ => failure
  | ``QExpr.binop | ``QFnExpr.binop =>
    let off := if nm == ``QExpr.binop then 1 else 0
    unless e.getAppNumArgs == 7 + off do failure
    let opExpr := e.getArg! (4 + off)
    let aRaw ← withNaryArg (5 + off) delabQExprAt
    let bRaw ← withNaryArg (6 + off) delabQExprAt
    match_expr opExpr with
    | QBinop.mkPair _ _ =>
      let rest ← withNaryArg (6 + off) (delabQTupleTail off)
      `(qterm| ($aRaw, $[$rest],*))
    | QBinop.app _ _ =>
      -- MSB-first: `.binop .app lo hi` prints `hi ++ lo` (right-assoc prec 65)
      let hi ← qParenIf (qtermPrec bRaw ≤ 65) bRaw
      let lo ← qParenIf (qtermPrec aRaw < 65) aRaw
      `(qterm| $hi ++ $lo)
    | QBinop.add _ =>
      let a ← qParenIf (qtermPrec aRaw < 65) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 65) bRaw
      `(qterm| $a + $b)
    | QBinop.sub _ =>
      let a ← qParenIf (qtermPrec aRaw < 65) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 65) bRaw
      `(qterm| $a - $b)
    | QBinop.mul nE mE zE =>
      if (← isDefEq nE mE) && (← isDefEq mE zE) then
        let a ← qParenIf (qtermPrec aRaw < 70) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 70) bRaw
        `(qterm| $a * $b)
      else
        let zStx ← withNaryArg (4 + off) (withNaryArg 2 delab)
        `(qterm| mul($zStx, $aRaw, $bRaw))
    | QBinop.and wE =>
      if delabNatLit? wE == some 1 then
        let a ← qParenIf (qtermPrec aRaw ≤ 35) aRaw
        let b ← qParenIf (qtermPrec bRaw < 35) bRaw
        `(qterm| $a && $b)
      else
        let a ← qParenIf (qtermPrec aRaw < 60) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 60) bRaw
        `(qterm| $a &&& $b)
    | QBinop.or wE =>
      if delabNatLit? wE == some 1 then
        let a ← qParenIf (qtermPrec aRaw ≤ 30) aRaw
        let b ← qParenIf (qtermPrec bRaw < 30) bRaw
        `(qterm| $a || $b)
      else
        let a ← qParenIf (qtermPrec aRaw < 55) aRaw
        let b ← qParenIf (qtermPrec bRaw ≤ 55) bRaw
        `(qterm| $a ||| $b)
    | QBinop.xor _ =>
      let a ← qParenIf (qtermPrec aRaw < 58) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 58) bRaw
      `(qterm| $a ^^^ $b)
    | QBinop.slu _ =>
      let a ← qParenIf (qtermPrec aRaw < 75) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 75) bRaw
      `(qterm| $a <<< $b)
    | QBinop.sru _ =>
      let a ← qParenIf (qtermPrec aRaw < 75) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 75) bRaw
      `(qterm| $a >>> $b)
    | QBinop.srs _ =>
      let a ← qParenIf (qtermPrec aRaw < 75) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 75) bRaw
      `(qterm| $a .>>> $b)
    | QBinop.eqBits _ =>
      let a ← qParenIf (qtermPrec aRaw ≤ 50) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 50) bRaw
      `(qterm| $a == $b)
    | QBinop.compare signedE cmpE _ =>
      let a ← qParenIf (qtermPrec aRaw ≤ 50) aRaw
      let b ← qParenIf (qtermPrec bRaw ≤ 50) bRaw
      let signed := signedE.isConstOf ``Bool.true
      match cmpE.constName? with
      | some ``QCompare.lt => if signed then `(qterm| $a .< $b) else `(qterm| $a < $b)
      | some ``QCompare.le => if signed then `(qterm| $a .<= $b) else `(qterm| $a <= $b)
      | some ``QCompare.gt => if signed then `(qterm| $a .> $b) else `(qterm| $a > $b)
      | some ``QCompare.ge => if signed then `(qterm| $a .>= $b) else `(qterm| $a >= $b)
      | _ => failure
    | _ => failure
  | ``QExpr.ite | ``QFnExpr.ite =>
    let off := if nm == ``QExpr.ite then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    if let some matchStx ← tryDelabIteAsMatch off false then
      return matchStx
    let c ← withNaryArg (2 + off) delabQExprAt
    let t ← withNaryArg (3 + off) delabQExprAt
    let f ← withNaryArg (4 + off) delabQExprAt
    `(qterm| if $c then $t else $f)
  | ``QExpr.call | ``QFnExpr.call =>
    let off := if nm == ``QExpr.call then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    let fStx ← withNaryArg (3 + off) (withOptions (·.setBool `pp.quartz false) delab)
    let argStx ← withNaryArg (4 + off) delabQExprAt
    let argCall ← `(qcallArg| $argStx:qterm)
    if fStx.raw.isIdent then
      let fId : Ident := ⟨fStx.raw⟩
      `(qterm| $fId:ident($argCall))
    else
      return mkQSpliceCall fStx #[argCall]
  | _ => failure

private partial def collectStructUpdTail (off : Nat) (expectedFVar : FVarId) :
    DelabM (Option (Array (List String × TSyntax `qterm))) := do
  let e ← getExpr
  if isQUpd off e then
    let pExpr := e.getArg! (2 + off)
    let idxExpr := e.getArg! (3 + off)
    let baseExpr := e.getArg! (4 + off)
    let valExpr := e.getArg! (5 + off)
    let some fields := extractStructPathFields? pExpr | return none
    if fields.isEmpty || !isZeroBitVec0 idxExpr then return none
    if !isQVarOf off baseExpr expectedFVar || valExpr.containsFVar expectedFVar then
      return none
    let vStx ← withNaryArg (5 + off) delabQExprAt
    return some #[(fields, vStx)]
  if isQBind off e then
    let hintStr? := match e.getArg! (1 + off) with
      | .lit (.strVal s) => some s
      | _ => none
    let rhs := e.getArg! (4 + off)
    let cont := e.getArg! (5 + off)
    if !isQUpd off rhs || cont.containsFVar expectedFVar then return none
    let pExpr := rhs.getArg! (2 + off)
    let idxExpr := rhs.getArg! (3 + off)
    let baseExpr := rhs.getArg! (4 + off)
    let valExpr := rhs.getArg! (5 + off)
    let some fields := extractStructPathFields? pExpr | return none
    if fields.isEmpty || !isZeroBitVec0 idxExpr then return none
    if hintStr? != some ("upd_" ++ "_".intercalate fields) then return none
    if !isQVarOf off baseExpr expectedFVar || valExpr.containsFVar expectedFVar then
      return none
    let vStx ← withNaryArg (4 + off) (withNaryArg (5 + off) delabQExprAt)
    let tail? ← withNaryArg (5 + off) do
      let lamE ← getExpr
      unless lamE.isLambda do return none
      withBindingBodyUnusedName fun uStx => do
        let some uDecl := (← getLCtx).findFromUserName? uStx.getId | return none
        collectStructUpdTail off uDecl.fvarId
    let some tail := tail? | return none
    return some (#[(fields, vStx)] ++ tail)
  return none

private partial def mkStructAssignsStx (assigns : Array (List String × TSyntax `qterm)) :
    DelabM (Array (TSyntax `qfieldAssign)) :=
  assigns.mapM fun (fields, vStx) => do
    let fId := mkDottedIdent fields
    `(qfieldAssign| $fId:ident := $vStx)

private partial def tryDelabBindStructChain (off : Nat) :
    DelabM (Option (TSyntax `qterm)) := do
  let e ← getExpr
  let hintStr? := match e.getArg! (1 + off) with
    | .lit (.strVal s) => some s
    | _ => none
  let rhs := e.getArg! (4 + off)
  unless isQUpd off rhs do return none
  let pExpr := rhs.getArg! (2 + off)
  let idxExpr := rhs.getArg! (3 + off)
  let baseExpr := rhs.getArg! (4 + off)
  let some fields1 := extractStructPathFields? pExpr | return none
  if fields1.isEmpty || !isZeroBitVec0 idxExpr then return none
  if hintStr? != some ("upd_" ++ "_".intercalate fields1) then return none
  let v1Stx ← withNaryArg (4 + off) (withNaryArg (5 + off) delabQExprAt)
  let tail? ← withNaryArg (5 + off) do
    let lamE ← getExpr
    unless lamE.isLambda do return none
    withBindingBodyUnusedName fun uStx => do
      let some uDecl := (← getLCtx).findFromUserName? uStx.getId | return none
      collectStructUpdTail off uDecl.fvarId
  let some tail := tail? | return none
  let allAssigns := #[(fields1, v1Stx)] ++ tail
  let assignStxs ← mkStructAssignsStx allAssigns
  -- Check if this is a complete struct literal starting from `.const (QType.default T)`
  if let some structTy := extractDefaultStructConst? off baseExpr then
    if ← coversAllStructFields structTy allAssigns then
      let tyStx ← withNaryArg (4 + off) (withNaryArg (4 + off) (withNaryArg (1 + off)
        (withOptions (·.setBool `pp.quartz false) delab)))
      return some (← `(qterm| { $[$assignStxs],* : $tyStx }))
  let baseStx ← withNaryArg (4 + off) (withNaryArg (4 + off) delabQExprAt)
  return some (← `(qterm| { $baseStx with $[$assignStxs],* }))

private partial def delabQEExprAt : DelabM (TSyntax `qterm) := do
  try delabQEExprCore catch _ =>
    delabFallbackSplice (isQuartzExprHead (← getExpr))

private partial def delabQEExprCore : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  let some nm := e.getAppFn.constName? | failure
  match nm with
  | ``QEExpr.ret | ``QFnEExpr.ret =>
    let off := if nm == ``QEExpr.ret then 1 else 0
    unless e.getAppNumArgs == 3 + off do failure
    withNaryArg (2 + off) delabQExprAt
  | ``QEExpr.letE | ``QFnEExpr.letE | ``QEExpr.bind | ``QFnEExpr.bind =>
    let off := if nm == ``QEExpr.letE || nm == ``QEExpr.bind then 1 else 0
    let isBind := nm == ``QEExpr.bind || nm == ``QFnEExpr.bind
    unless e.getAppNumArgs == 6 + off do failure
    if isBind then
      if let some structStx ← tryDelabBindStructChain off then
        return structStx
    let hintStr? := match e.getArg! (1 + off) with
      | .lit (.strVal s) => some s
      | _ => none
    let rhsRaw ← withNaryArg (4 + off) (if isBind then delabQEExprAt else delabQExprAt)
    let rhs ← qParenIf (endsWithLet rhsRaw.raw) rhsRaw
    let (xId, body) ← delabBinderWithName (5 + off) hintStr? delabQEExprAt
    `(qterm| let $xId:ident := $rhs; $body)
  | ``QEExpr.ite | ``QFnEExpr.ite =>
    let off := if nm == ``QEExpr.ite then 1 else 0
    unless e.getAppNumArgs == 5 + off do failure
    if let some matchStx ← tryDelabIteAsMatch off true then
      return matchStx
    let c ← withNaryArg (2 + off) delabQExprAt
    let t ← withNaryArg (3 + off) delabQEExprAt
    let f ← withNaryArg (4 + off) delabQEExprAt
    `(qterm| if $c then $t else $f)
  | ``QEExpr.case | ``QFnEExpr.case =>
    let off := if nm == ``QEExpr.case then 1 else 0
    unless e.getAppNumArgs == 7 + off do failure
    let scrut ← withNaryArg (4 + off) delabQExprAt
    let (lId, lBody) ← delabBinderWithName (5 + off) (some "l") delabQEExprAt
    let (rId, rBody) ← delabBinderWithName (6 + off) (some "r") delabQEExprAt
    let armL ← `(qmatchArm| | inl $lId:ident => $lBody)
    let armR ← `(qmatchArm| | inr $rId:ident => $rBody)
    `(qterm| match $scrut with $armL $armR)
  | ``QEExpr.upd | ``QFnEExpr.upd =>
    let off := if nm == ``QEExpr.upd then 1 else 0
    unless e.getAppNumArgs == 6 + off do failure
    let pExpr := e.getArg! (2 + off)
    let idxExpr := e.getArg! (3 + off)
    let baseExpr := e.getArg! (4 + off)
    if let some fields := extractStructPathFields? pExpr then
      unless !fields.isEmpty && isZeroBitVec0 idxExpr do failure
      let v ← withNaryArg (5 + off) delabQExprAt
      if let some structTy := extractDefaultStructConst? off baseExpr then
        if ← coversAllStructFields structTy #[(fields, v)] then
          let tyStx ← withNaryArg (4 + off) (withNaryArg (1 + off)
            (withOptions (·.setBool `pp.quartz false) delab))
          let fId := mkDottedIdent fields
          let assign ← `(qfieldAssign| $fId:ident := $v)
          return ← `(qterm| { $assign : $tyStx })
      let s ← withNaryArg (4 + off) delabQExprAt
      let fId := mkDottedIdent fields
      return ← `(qterm| { $s with $fId:ident := $v })
    match_expr pExpr with
    | QPath.array _ inner _ =>
      unless inner.isConstOf ``QPath.hole do failure
      let idxOk :=
        (off == 1 && idxExpr.isAppOfArity ``QExpr.binop 8 &&
          (idxExpr.getArg! 5).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 7)) ||
        (off == 0 && idxExpr.isAppOfArity ``QFnExpr.binop 7 &&
          (idxExpr.getArg! 4).isAppOf ``QBinop.mkPair && isZeroBitVec0 (idxExpr.getArg! 6))
      unless idxOk do failure
      let sRaw ← withNaryArg (4 + off) delabQExprAt
      let s ← qParenIf (qtermPrec sRaw < 90) sRaw
      let i ← withNaryArg (3 + off) (withNaryArg (5 + off) delabQExprAt)
      let v ← withNaryArg (5 + off) delabQExprAt
      `(qterm| $s[$i:qterm := $v])
    | _ => failure
  | _ => failure

private partial def delabQFnsAt : DelabM (TSyntax `qterm) := do
  try delabQFnsCore catch _ =>
    delabFallbackSplice (isQuartzExprHead (← getExpr))

private partial def delabQFnsCore : DelabM (TSyntax `qterm) := do
  let e ← getExpr
  let some nm := e.getAppFn.constName? | failure
  match nm with
  | ``QFns.letFn =>
    unless e.getAppNumArgs == 10 do failure
    let fnHintE := e.getArg! 6
    let argHintE := e.getArg! 7
    let fnHint? := match fnHintE with | .lit (.strVal s) => some s | _ => none
    let argHint? := match argHintE with | .lit (.strVal s) => some s | _ => none
    let faStx ← withNaryArg 4 (withOptions (·.setBool `pp.quartz false) delab)
    let fbStx ← withNaryArg 5 (withOptions (·.setBool `pp.quartz false) delab)
    let (xId, bodyRaw) ← delabBinderWithName 8 argHint? delabQEExprAt
    let body ← qParenIf (endsWithLet bodyRaw.raw) bodyRaw
    let (fId, contStx) ← delabBinderWithName 9 fnHint? delabQFnsAt
    -- Ensure `fnNameHint` matches the binder name so round-tripping stays `isDefEq`
    if let some s := fnHint? then
      unless s == fId.getId.eraseMacroScopes.toString do failure
    else failure
    if let some s := argHint? then
      unless s == xId.getId.eraseMacroScopes.toString do failure
    else failure
    `(qterm| let fn $fId:ident($xId:ident : $faStx:term) : $fbStx:term := $body; $contStx)
  | ``QFns.retFn =>
    unless e.getAppNumArgs == 7 do failure
    let fnHintE := e.getArg! 4
    let argHintE := e.getArg! 5
    let argHint? := match argHintE with | .lit (.strVal s) => some s | _ => none
    let (xId, body) ← delabBinderWithName 6 argHint? delabQEExprAt
    if let some s := argHint? then
      unless s == xId.getId.eraseMacroScopes.toString do failure
    else failure
    match fnHintE with
    | .lit (.strVal s) =>
      if isSimpleIdentStr s then
        let fnId := mkIdent (Name.mkSimple s)
        return ← `(qterm| fn $fnId:ident($xId:ident) := $body)
      let fnTerm ← withNaryArg 4 (withOptions (·.setBool `pp.quartz false) delab)
      return ⟨Syntax.node .none ``qRetFnDyn
        #[mkAtom "fn", mkAtom "$", mkAtom "(", fnTerm.raw, mkAtom ")",
          mkAtom "(", xId.raw, mkNullNode, mkAtom ")", mkNullNode, mkAtom ":=", body.raw]⟩
    | _ =>
      let fnTerm ← withNaryArg 4 (withOptions (·.setBool `pp.quartz false) delab)
      return ⟨Syntax.node .none ``qRetFnDyn
        #[mkAtom "fn", mkAtom "$", mkAtom "(", fnTerm.raw, mkAtom ")",
          mkAtom "(", xId.raw, mkNullNode, mkAtom ")", mkNullNode, mkAtom ":=", body.raw]⟩
  | _ => failure

end

@[app_delab QExpr.const, app_delab QExpr.var, app_delab QExpr.get,
  app_delab QExpr.unop, app_delab QExpr.binop, app_delab QExpr.ite,
  app_delab QExpr.call, app_delab QExpr.tt, app_delab QExpr.btrue,
  app_delab QExpr.bfalse, app_delab QExpr.zero,
  app_delab QFnExpr.const, app_delab QFnExpr.var, app_delab QFnExpr.get,
  app_delab QFnExpr.unop, app_delab QFnExpr.binop, app_delab QFnExpr.ite,
  app_delab QFnExpr.call, app_delab QFnExpr.tt, app_delab QFnExpr.btrue,
  app_delab QFnExpr.bfalse, app_delab QFnExpr.zero]
def delabQExprTerm : Delab := do
  unless ← ppQuartzEnabled do failure
  let s ← delabQExprCore
  let qt ← `(quartzTerm| (quartz| $s))
  annotateTermInfo ⟨qt.raw⟩

@[app_delab QEExpr.ret, app_delab QEExpr.letE, app_delab QEExpr.bind,
  app_delab QEExpr.ite, app_delab QEExpr.case, app_delab QEExpr.upd,
  app_delab QFnEExpr.ret, app_delab QFnEExpr.letE, app_delab QFnEExpr.bind,
  app_delab QFnEExpr.ite, app_delab QFnEExpr.case, app_delab QFnEExpr.upd]
def delabQEExprTerm : Delab := do
  unless ← ppQuartzEnabled do failure
  let s ← delabQEExprCore
  let qt ← `(quartzTerm| (quartz| $s))
  annotateTermInfo ⟨qt.raw⟩

@[app_delab QFn.mk]
def delabQFnTerm : Delab := do
  unless ← ppQuartzEnabled do failure
  let e ← getExpr
  unless e.isAppOfArity ``QFn.mk 4 do failure
  let (xId, body) ← delabBinderWithName 3 (some "x") delabQEExprAt
  let fnStx ← `(qterm| fun $xId:ident => $body)
  let qt ← `(quartzTerm| (quartz| $fnStx))
  annotateTermInfo ⟨qt.raw⟩

@[app_delab QFns.letFn, app_delab QFns.retFn]
def delabQFnsTerm : Delab := do
  unless ← ppQuartzEnabled do failure
  let s ← delabQFnsCore
  let qt ← `(quartzTerm| (quartz| $s))
  annotateTermInfo ⟨qt.raw⟩

end LeanQbe.T.Examples.Quartz.Elab

end
