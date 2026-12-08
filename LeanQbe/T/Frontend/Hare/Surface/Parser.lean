/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Surface.Lexer

/-!
# Official-Spec-Faithful Hare Recursive-Descent Parser (`Hare.Surface.Parser`)

Implements the Hare grammar from `harelang.org/specification.html` Appendix A:
- Top-level declarations (`[export] type`, `[export] type ... = enum`, `[export] def`,
  `[export] [@symbol("...")] fn`).
- Full type grammar (`const`, `*`, `nullable *`, `[]`, `!`, tuples, `struct [@packed]`,
  tagged unions, primitives, nominal aliases).
- Complete expression precedence ladder (postfix → unary/compound/match/switch → `:`, `as`, `is`
  → `*`/`/`/`%` → `+`/`-` → `<<`/`>>` → `&` → `^` → `|` → `<`/`>`/`<=`/`>=` → `==`/`!=` → `&&`
  → `^^` → `||` → `if`/`for`/control/assignment).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Surface

public section

open LeanQbe.T.Frontend.Hare (IntTy)

private structure ParseState where
  toks : Array Tok
  pos : Nat := 0

private abbrev ParserM := StateT ParseState (Except String)

private def peekTok (off : Nat := 0) : ParserM Tok := do
  let st ← get
  pure (st.toks[st.pos + off]?.getD { kind := .eof, pos := {} })

private def nextTok : ParserM Tok := do
  let tok ← peekTok
  modify fun st => { st with pos := st.pos + 1 }
  pure tok

private def failAt {α : Type} (msg : String) : ParserM α := do
  let tok ← peekTok
  throw s!"Hare parse error ({tok.pos.line}:{tok.pos.col}, at {tok.kind.desc}): {msg}"

private def matchSym (s : String) : ParserM Bool := do
  if (← peekTok).kind == .sym s then
    let _ ← nextTok
    pure true
  else pure false

private def expectSym (s : String) : ParserM Unit := do
  if !(← matchSym s) then failAt s!"expected '{s}'"

private def matchKw (s : String) : ParserM Bool := do
  if (← peekTok).kind == .kw s then
    let _ ← nextTok
    pure true
  else pure false

private def expectKw (s : String) : ParserM Unit := do
  if !(← matchKw s) then failAt s!"expected keyword '{s}'"

private def expectIdent : ParserM String := do
  let tok ← nextTok
  match tok.kind with
  | .ident s => pure s
  | _ =>
    throw s!"Hare parse error ({tok.pos.line}:{tok.pos.col}): expected ident, got {tok.kind.desc}"

private partial def parseQualIdent : ParserM String := do
  let first ← expectIdent
  let rec more (acc : String) : ParserM String := do
    if ← matchSym "::" then
      let seg ← expectIdent
      more (acc ++ "::" ++ seg)
    else pure acc
  more first

private def parseOptLabel : ParserM (Option String) := do
  if (← peekTok).kind == .sym ":" then
    match (← peekTok 1).kind with
    | .ident s =>
      let _ ← nextTok
      let _ ← nextTok
      pure (some s)
    | _ => pure none
  else pure none

private def isExprTerminator : TokKind → Bool
  | .sym ";" | .sym ")" | .sym "}" | .sym "," | .kw "else" | .kw "case" | .eof => true
  | _ => false

private def parseAssignOp? : TokKind → Option AssignOpKind
  | .sym "=" => some .assign
  | .sym "+=" => some .addEq
  | .sym "-=" => some .subEq
  | .sym "*=" => some .mulEq
  | .sym "/=" => some .divEq
  | .sym "%=" => some .remEq
  | .sym "<<=" => some .shlEq
  | .sym ">>=" => some .shrEq
  | .sym "&=" => some .andEq
  | .sym "|=" => some .orEq
  | .sym "^=" => some .xorEq
  | .sym "&&=" => some .logAndEq
  | .sym "||=" => some .logOrEq
  | .sym "^^=" => some .logXorEq
  | _ => none

private def exprToAssignTarget : SExpr → Except String SAssignTarget
  | .var name => pure (.var name)
  | .unop .deref p => pure (.deref p)
  | .index s i => pure (.index s i)
  | .field base f => do pure (.field (← exprToAssignTarget base) f)
  | .tupleProj base i => do pure (.tupleIdx (← exprToAssignTarget base) i)
  | _ => throw "invalid assignment target"

/-! ## Type Parser -/

private def parseIntKw? : TokKind → Option IntTy
  | .kw "u8" => some .u8
  | .kw "u16" => some .u16
  | .kw "u32" => some .u32
  | .kw "u64" => some .u64
  | .kw "uint" => some .uint
  | .kw "size" => some .size
  | .kw "uintptr" => some .uintptr
  | .kw "i8" => some .i8
  | .kw "i16" => some .i16
  | .kw "i32" => some .i32
  | .kw "i64" => some .i64
  | .kw "int" => some .int
  | _ => none

private partial def parseType (allowNull : Bool := false) : ParserM SType := do
  let tok ← peekTok
  if let some it := parseIntKw? tok.kind then
    let _ ← nextTok
    return .int it
  match tok.kind with
  | .kw "const" =>
    let _ ← nextTok
    pure (.const_ (← parseType allowNull))
  | .kw "bool" => let _ ← nextTok; pure .bool
  | .kw "rune" => let _ ← nextTok; pure .rune
  | .kw "void" => let _ ← nextTok; pure .void
  | .kw "done" => let _ ← nextTok; pure .done
  | .kw "never" => let _ ← nextTok; pure .never
  | .kw "nomem" => let _ ← nextTok; pure .nomem
  | .kw "null" =>
    if allowNull then let _ ← nextTok; pure .null
    else failAt "'null' is only allowed as a type in 'as', 'is', and 'match' cases"
  | .sym "*" =>
    let _ ← nextTok
    pure (.ptr (← parseType))
  | .kw "nullable" =>
    let _ ← nextTok
    expectSym "*"
    pure (.nullablePtr (← parseType))
  | .sym "[" =>
    let _ ← nextTok
    expectSym "]"
    pure (.slice (← parseType))
  | .sym "!" =>
    let _ ← nextTok
    pure (.err (← parseType))
  | .kw "struct" =>
    let _ ← nextTok
    let packed ←
      if (← peekTok).kind == .attr "packed" then let _ ← nextTok; pure true else pure false
    expectSym "{"
    let fields ← parseStructTypeFields []
    expectSym "}"
    pure (.struct_ packed fields)
  | .sym "(" =>
    let _ ← nextTok
    let first ← parseType allowNull
    if ← matchSym "|" then
      let rest ← parseTaggedRest [first]
      expectSym ")"
      pure (.tagged rest)
    else if ← matchSym "," then
      let rest ← parseTupleTyRest [first]
      expectSym ")"
      pure (.tuple rest)
    else
      expectSym ")"
      pure first
  | .ident _ =>
    pure (.named (← parseQualIdent))
  | _ => failAt "expected type"
where
  parseStructTypeFields (acc : List (String × SType)) : ParserM (List (String × SType)) := do
    if (← peekTok).kind == .sym "}" then pure acc.reverse
    else
      let fname ← expectIdent
      expectSym ":"
      let fty ← parseType
      let acc' := (fname, fty) :: acc
      if ← matchSym "," then parseStructTypeFields acc'
      else pure acc'.reverse
  parseTaggedRest (acc : List SType) : ParserM (List SType) := do
    if (← peekTok).kind == .sym ")" then pure acc.reverse
    else
      let t ← parseType allowNull
      let acc' := t :: acc
      if ← matchSym "|" then parseTaggedRest acc'
      else pure acc'.reverse
  parseTupleTyRest (acc : List SType) : ParserM (List SType) := do
    if (← peekTok).kind == .sym ")" then pure acc.reverse
    else
      let t ← parseType
      let acc' := t :: acc
      if ← matchSym "," then parseTupleTyRest acc'
      else pure acc'.reverse

/-! ## Binding Pattern Parser -/

private partial def parseBindingPat : ParserM BindingPat := do
  match (← peekTok).kind with
  | .kw "_" =>
    let _ ← nextTok
    pure .discard
  | .sym "(" =>
    let _ ← nextTok
    let names ← parseTupleNames []
    expectSym ")"
    if names.length < 2 then failAt "tuple binding pattern requires at least two elements"
    pure (.tuple names)
  | .ident s =>
    let _ ← nextTok
    pure (.var s)
  | _ => failAt "expected binding name, '_', or tuple pattern"
where
  parseTupleNames (acc : List (Option String)) : ParserM (List (Option String)) := do
    if (← peekTok).kind == .sym ")" then pure acc.reverse
    else
      let item ← match (← peekTok).kind with
        | .kw "_" => let _ ← nextTok; pure none
        | .ident s => let _ ← nextTok; pure (some s)
        | _ => failAt "expected identifier or '_' in tuple pattern"
      let acc' := item :: acc
      if ← matchSym "," then parseTupleNames acc'
      else pure acc'.reverse

/-! ## Mutually Recursive Expression & Statement Parser -/

mutual
  private partial def parseExpr : ParserM SExpr := do
    let tok ← peekTok
    match tok.kind with
    | .kw "if" => parseIfExpr
    | .kw "for" => parseForExpr
    | .kw "return" =>
      let _ ← nextTok
      if isExprTerminator (← peekTok).kind then pure (.ret none)
      else pure (.ret (some (← parseExpr)))
    | .kw "continue" =>
      let _ ← nextTok
      pure (.continueExpr (← parseOptLabel))
    | .kw "break" =>
      let _ ← nextTok
      parseBreakOrYield true
    | .kw "yield" =>
      let _ ← nextTok
      parseBreakOrYield false
    | .kw "_" =>
      if (← peekTok 1).kind == .sym "=" then
        let _ ← nextTok
        let _ ← nextTok
        let rhs ← parseExpr
        pure (.assign .discard .assign rhs)
      else failAt "unexpected '_' (only valid as discard target '_ = expr')"
    | _ =>
      let lhs ← parseLogOr
      match parseAssignOp? (← peekTok).kind with
      | some op =>
        let _ ← nextTok
        let rhs ← parseExpr
        match exprToAssignTarget lhs with
        | .ok tgt => pure (.assign tgt op rhs)
        | .error msg => failAt msg
      | none => pure lhs

  private partial def parseBreakOrYield (isBreak : Bool) : ParserM SExpr := do
    let mk (l : Option String) (v : Option SExpr) : SExpr :=
      if isBreak then .breakExpr l v else .yieldExpr l v
    if isExprTerminator (← peekTok).kind then
      return mk none none
    if let some lbl ← parseOptLabel then
      if ← matchSym "," then
        return mk (some lbl) (some (← parseExpr))
      else
        return mk (some lbl) none
    return mk none (some (← parseExpr))

  private partial def parseIfExpr : ParserM SExpr := do
    expectKw "if"
    expectSym "("
    let isLet ← matchKw "let"
    let isConst ← if !isLet then matchKw "const" else pure false
    if isLet || isConst then
      let name ← expectIdent
      expectSym ":"
      let ty ← parseType (allowNull := true)
      expectSym "="
      let scrut ← parseExpr
      expectSym ")"
      let thn ← parseExpr
      let els? ← if ← matchKw "else" then pure (some (← parseExpr)) else pure none
      pure (.ifLet isConst name ty scrut thn els?)
    else
      let cond ← parseExpr
      expectSym ")"
      let thn ← parseExpr
      let els? ← if ← matchKw "else" then pure (some (← parseExpr)) else pure none
      pure (.ifExpr cond thn els?)

  private partial def parseBindingsRest (isConst : Bool) (acc : List SBinding) :
      ParserM (List SBinding) := do
    let pat ← parseBindingPat
    let ty? ← if ← matchSym ":" then pure (some (← parseType)) else pure none
    expectSym "="
    let init ← parseExpr
    let acc' := SBinding.mk isConst pat ty? init :: acc
    if ← matchSym "," then
      if isExprTerminator (← peekTok).kind then pure acc'.reverse
      else parseBindingsRest isConst acc'
    else pure acc'.reverse

  private partial def parseForExpr : ParserM SExpr := do
    expectKw "for"
    let lbl? ← parseOptLabel
    expectSym "("
    let pred ← parseForPred
    expectSym ")"
    let body ← parseExpr
    let els? ← if ← matchKw "else" then pure (some (← parseExpr)) else pure none
    pure (.forLoop lbl? pred body els?)

  private partial def parseForPred : ParserM SForPred := do
    let isLet ← matchKw "let"
    let isConst ← if !isLet then matchKw "const" else pure false
    if isLet || isConst then
      let pat ← parseBindingPat
      let ty? ← if ← matchSym ":" then pure (some (← parseType)) else pure none
      if ← matchSym ".." then
        pure (.eachVal isConst pat ty? (← parseExpr))
      else if ← matchSym "=>" then
        pure (.eachIter isConst pat ty? (← parseExpr))
      else
        expectSym "="
        let init0 ← parseExpr
        let first := SBinding.mk isConst pat ty? init0
        let inits ←
          if ← matchSym "," then
            if (← peekTok).kind == .sym ";" then pure [first]
            else parseBindingsRest isConst [first]
          else pure [first]
        expectSym ";"
        let cond ← parseExpr
        if ← matchSym ";" then
          let step ← parseExpr
          pure (.full inits cond step)
        else pure (.initCond inits cond)
    else
      let cond ← parseExpr
      if ← matchSym ";" then
        let step ← parseExpr
        pure (.condStep cond step)
      else pure (.cond cond)

  private partial def parseLogOr : ParserM SExpr := do
    let mut e ← parseLogXor
    while ← matchSym "||" do
      e := .binop .logOr e (← parseLogXor)
    pure e

  private partial def parseLogXor : ParserM SExpr := do
    let mut e ← parseLogAnd
    while ← matchSym "^^" do
      e := .binop .logXor e (← parseLogAnd)
    pure e

  private partial def parseLogAnd : ParserM SExpr := do
    let mut e ← parseEquality
    while ← matchSym "&&" do
      e := .binop .logAnd e (← parseEquality)
    pure e

  private partial def parseEquality : ParserM SExpr := do
    let mut e ← parseComparison
    let mut keep := true
    while keep do
      if ← matchSym "==" then e := .binop .eq e (← parseComparison)
      else if ← matchSym "!=" then e := .binop .ne e (← parseComparison)
      else keep := false
    pure e

  private partial def parseComparison : ParserM SExpr := do
    let mut e ← parseBitOr
    let mut keep := true
    while keep do
      if ← matchSym "<" then e := .binop .lt e (← parseBitOr)
      else if ← matchSym ">" then e := .binop .gt e (← parseBitOr)
      else if ← matchSym "<=" then e := .binop .le e (← parseBitOr)
      else if ← matchSym ">=" then e := .binop .ge e (← parseBitOr)
      else keep := false
    pure e

  private partial def parseBitOr : ParserM SExpr := do
    let mut e ← parseBitXor
    while ← matchSym "|" do
      e := .binop .bitOr e (← parseBitXor)
    pure e

  private partial def parseBitXor : ParserM SExpr := do
    let mut e ← parseBitAnd
    while ← matchSym "^" do
      e := .binop .bitXor e (← parseBitAnd)
    pure e

  private partial def parseBitAnd : ParserM SExpr := do
    let mut e ← parseShift
    while ← matchSym "&" do
      e := .binop .bitAnd e (← parseShift)
    pure e

  private partial def parseShift : ParserM SExpr := do
    let mut e ← parseAdditive
    let mut keep := true
    while keep do
      if ← matchSym "<<" then e := .binop .shl e (← parseAdditive)
      else if ← matchSym ">>" then e := .binop .shr e (← parseAdditive)
      else keep := false
    pure e

  private partial def parseAdditive : ParserM SExpr := do
    let mut e ← parseMultiplicative
    let mut keep := true
    while keep do
      if ← matchSym "+" then e := .binop .add e (← parseMultiplicative)
      else if ← matchSym "-" then e := .binop .sub e (← parseMultiplicative)
      else keep := false
    pure e

  private partial def parseMultiplicative : ParserM SExpr := do
    let mut e ← parseCast
    let mut keep := true
    while keep do
      if ← matchSym "*" then e := .binop .mul e (← parseCast)
      else if ← matchSym "/" then e := .binop .div e (← parseCast)
      else if ← matchSym "%" then e := .binop .rem e (← parseCast)
      else keep := false
    pure e

  private partial def parseCast : ParserM SExpr := do
    let mut e ← parseUnary
    let mut keep := true
    while keep do
      if ← matchSym ":" then
        e := .cast e (← parseType)
      else if ← matchKw "as" then
        e := .assertTy e (← parseType (allowNull := true))
      else if ← matchKw "is" then
        e := .isTy e (← parseType (allowNull := true))
      else keep := false
    pure e

  private partial def parseUnary : ParserM SExpr := do
    let tok ← peekTok
    match tok.kind with
    | .sym "-" => let _ ← nextTok; pure (.unop .neg (← parseUnary))
    | .sym "~" => let _ ← nextTok; pure (.unop .bitNot (← parseUnary))
    | .sym "!" => let _ ← nextTok; pure (.unop .boolNot (← parseUnary))
    | .sym "*" => let _ ← nextTok; pure (.unop .deref (← parseUnary))
    | .sym "{" => parseBlockExpr none
    | .sym ":" =>
      match (← peekTok 1).kind, (← peekTok 2).kind with
      | .ident lbl, .sym "{" =>
        let _ ← nextTok; let _ ← nextTok
        parseBlockExpr (some lbl)
      | _, _ => failAt "unexpected ':' in expression"
    | .kw "switch" => parseSwitchExpr
    | .kw "match" => parseMatchExpr
    | _ => parsePostfix

  private partial def parseBlockExpr (lbl? : Option String) : ParserM SExpr := do
    expectSym "{"
    let stmts ← parseStmtList
    expectSym "}"
    pure (.block lbl? stmts)

  private partial def parseSwitchExpr : ParserM SExpr := do
    expectKw "switch"
    let lbl? ← parseOptLabel
    expectSym "("
    let scrut ← parseExpr
    expectSym ")"
    expectSym "{"
    let mut cases : Array SSwitchCase := #[]
    while ← matchKw "case" do
      let pats ←
        if (← peekTok).kind == .sym "=>" then pure []
        else parseSwitchPats []
      expectSym "=>"
      let body ← parseStmtList
      cases := cases.push (.mk pats body)
    expectSym "}"
    if cases.isEmpty then failAt "switch expression requires at least one case"
    pure (.switchExpr lbl? scrut cases.toList)

  private partial def parseSwitchPats (acc : List SExpr) : ParserM (List SExpr) := do
    let p ← parseExpr
    let acc' := p :: acc
    if ← matchSym "," then
      if (← peekTok).kind == .sym "=>" then pure acc'.reverse
      else parseSwitchPats acc'
    else pure acc'.reverse

  private partial def parseMatchExpr : ParserM SExpr := do
    expectKw "match"
    let lbl? ← parseOptLabel
    expectSym "("
    let scrut ← parseExpr
    expectSym ")"
    expectSym "{"
    let mut cases : Array SMatchCase := #[]
    while ← matchKw "case" do
      let pat ←
        if (← peekTok).kind == .sym "=>" then pure SMatchPat.default
        else if ← matchKw "let" then
          let nm ← expectIdent
          expectSym ":"
          let ty ← parseType (allowNull := true)
          pure (.typed (some nm) ty)
        else
          let ty ← parseType (allowNull := true)
          pure (.typed none ty)
      expectSym "=>"
      let body ← parseStmtList
      cases := cases.push (.mk pat body)
    expectSym "}"
    if cases.isEmpty then failAt "match expression requires at least one case"
    pure (.matchExpr lbl? scrut cases.toList)

  private partial def parseStmtList : ParserM (List SStmt) := do
    let mut stmts : Array SStmt := #[]
    while (← peekTok).kind != .sym "}" && (← peekTok).kind != .kw "case" &&
        (← peekTok).kind != .eof do
      let st ← parseStmt
      expectSym ";"
      stmts := stmts.push st
    pure stmts.toList

  private partial def parseStmt : ParserM SStmt := do
    match (← peekTok).kind with
    | .kw "let" =>
      let _ ← nextTok
      pure (.binding (← parseBindingsRest false []))
    | .kw "const" =>
      let _ ← nextTok
      pure (.binding (← parseBindingsRest true []))
    | .kw "def" =>
      let _ ← nextTok
      let nm ← expectIdent
      let ty? ← if ← matchSym ":" then pure (some (← parseType)) else pure none
      expectSym "="
      let val ← parseExpr
      pure (.defBind nm ty? val)
    | .kw "defer" =>
      let _ ← nextTok
      pure (.deferStmt (← parseExpr))
    | _ =>
      pure (.expr (← parseExpr))

  private partial def parsePostfix : ParserM SExpr := do
    let mut e ← parsePrimary
    let mut keep := true
    while keep do
      match (← peekTok).kind with
      | .sym "(" =>
        let _ ← nextTok
        let args ← parseArgList []
        expectSym ")"
        match e with
        | .var fnName => e := .call fnName args
        | _ => failAt "indirect function calls are not supported in Hare Core"
      | .sym "." =>
        let _ ← nextTok
        match (← peekTok).kind with
        | .ident f => let _ ← nextTok; e := .field e f
        | .intLit v none =>
          if v < 0 then failAt "tuple index must be non-negative"
          let _ ← nextTok
          e := .tupleProj e v.toNat
        | _ => failAt "expected field name or tuple index after '.'"
      | .sym "[" =>
        let _ ← nextTok
        if ← matchSym ".." then
          let hi? ← if (← peekTok).kind == .sym "]" then pure none else pure (some (← parseExpr))
          expectSym "]"
          e := .subslice e none hi?
        else
          let first ← parseExpr
          if ← matchSym ".." then
            let hi? ←
              if (← peekTok).kind == .sym "]" then pure none else pure (some (← parseExpr))
            expectSym "]"
            e := .subslice e (some first) hi?
          else
            expectSym "]"
            e := .index e first
      | .sym "?" => let _ ← nextTok; e := .tryProp e
      | .sym "!" => let _ ← nextTok; e := .tryAssert e
      | _ => keep := false
    pure e

  private partial def parseArgList (acc : List SExpr) : ParserM (List SExpr) := do
    if (← peekTok).kind == .sym ")" then pure acc.reverse
    else
      let a ← parseExpr
      let acc' := a :: acc
      if ← matchSym "," then parseArgList acc'
      else pure acc'.reverse

  private partial def parseStructLitFields (acc : List (String × SExpr)) :
      ParserM (List (String × SExpr) × Bool) := do
    if (← peekTok).kind == .sym "}" then pure (acc.reverse, false)
    else if ← matchSym "..." then
      pure (acc.reverse, true)
    else
      let fname ← expectIdent
      -- Optional `: type` on anonymous struct literal fields (§6.7.17)
      let _ ← if ← matchSym ":" then pure (some (← parseType)) else pure none
      expectSym "="
      let fval ← parseExpr
      let acc' := (fname, fval) :: acc
      if ← matchSym "," then parseStructLitFields acc'
      else pure (acc'.reverse, false)

  private partial def parsePrimary : ParserM SExpr := do
    let tok ← peekTok
    match tok.kind with
    | .intLit v suf => let _ ← nextTok; pure (.intLit v suf)
    | .runeLit c => let _ ← nextTok; pure (.runeLit c)
    | .kw "true" => let _ ← nextTok; pure (.boolLit true)
    | .kw "false" => let _ ← nextTok; pure (.boolLit false)
    | .kw "void" => let _ ← nextTok; pure .voidLit
    | .kw "done" => let _ ← nextTok; pure .doneLit
    | .kw "null" => let _ ← nextTok; pure .nullLit
    | .kw "nomem" => let _ ← nextTok; pure .nomemLit
    | .kw "len" =>
      let _ ← nextTok
      expectSym "("
      let e ← parseExpr
      expectSym ")"
      pure (.lenExpr e)
    | .kw "size" =>
      let _ ← nextTok
      expectSym "("
      let ty ← parseType
      expectSym ")"
      pure (.sizeExpr ty)
    | .kw "align" =>
      let _ ← nextTok
      expectSym "("
      let ty ← parseType
      expectSym ")"
      pure (.alignExpr ty)
    | .kw "assert" =>
      let _ ← nextTok
      expectSym "("
      let cond ← parseExpr
      if ← matchSym "," then
        -- Optional diagnostic message expression (discarded at Core level)
        match (← peekTok).kind with
        | .strLit _ => let _ ← nextTok
        | _ => let _ ← parseExpr
      expectSym ")"
      pure (.assertExpr cond)
    | .kw "abort" =>
      let _ ← nextTok
      expectSym "("
      if (← peekTok).kind != .sym ")" then
        match (← peekTok).kind with
        | .strLit _ => let _ ← nextTok
        | _ => let _ ← parseExpr
      expectSym ")"
      pure .abortExpr
    | .kw "struct" =>
      let _ ← nextTok
      expectSym "{"
      let (fields, fill) ← parseStructLitFields []
      expectSym "}"
      pure (.structLit none fields fill)
    | .sym "(" =>
      let _ ← nextTok
      let first ← parseExpr
      if ← matchSym "," then
        let rest ← parseTupleExprRest [first]
        expectSym ")"
        pure (.tupleLit rest)
      else
        expectSym ")"
        pure first
    | .ident _ =>
      let nm ← parseQualIdent
      if (← peekTok).kind == .sym "{" then
        let nxt := (← peekTok 1).kind
        let nxt2 := (← peekTok 2).kind
        let isStructLit : Bool := match nxt with
          | .sym "}" | .sym "..." => true
          | .ident _ => nxt2 == .sym "=" || nxt2 == .sym ":"
          | _ => false
        if isStructLit then
          let _ ← nextTok
          let (fields, fill) ← parseStructLitFields []
          expectSym "}"
          return .structLit (some nm) fields fill
      pure (.var nm)
    | _ => failAt "expected expression"

  private partial def parseTupleExprRest (acc : List SExpr) : ParserM (List SExpr) := do
    if (← peekTok).kind == .sym ")" then pure acc.reverse
    else
      let e ← parseExpr
      let acc' := e :: acc
      if ← matchSym "," then parseTupleExprRest acc'
      else pure acc'.reverse
end

/-! ## Top-Level Declaration & Module Parser -/

private partial def parseParams (acc : List (Option String × SType)) :
    ParserM (List (Option String × SType)) := do
  if (← peekTok).kind == .sym ")" then pure acc.reverse
  else
    let pname? ← match (← peekTok).kind with
      | .kw "_" => let _ ← nextTok; pure none
      | .ident s => let _ ← nextTok; pure (some s)
      | _ => failAt "expected parameter name or '_'"
    expectSym ":"
    let pty ← parseType
    let acc' := (pname?, pty) :: acc
    if ← matchSym "," then parseParams acc'
    else pure acc'.reverse

private partial def parseEnumItems (acc : List (String × Option SExpr)) :
    ParserM (List (String × Option SExpr)) := do
  if (← peekTok).kind == .sym "}" then pure acc.reverse
  else
    let nm ← expectIdent
    let val? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
    let acc' := (nm, val?) :: acc
    if ← matchSym "," then parseEnumItems acc'
    else pure acc'.reverse

private partial def parseDecl : ParserM SDecl := do
  let exported ← matchKw "export"
  let symName? ←
    if (← peekTok).kind == .attr "symbol" then
      let _ ← nextTok
      expectSym "("
      let tok ← nextTok
      let s ← match tok.kind with
        | .strLit s => pure s
        | _ => failAt "expected string literal inside '@symbol(...)'"
      expectSym ")"
      pure (some s)
    else pure none
  match (← peekTok).kind with
  | .kw "type" =>
    if symName?.isSome then failAt "'@symbol' is only valid on function declarations"
    let _ ← nextTok
    let name ← parseQualIdent
    expectSym "="
    if ← matchKw "enum" then
      let storage? ←
        if (← peekTok).kind == .sym "{" then pure none
        else pure (some (← parseType))
      expectSym "{"
      let items ← parseEnumItems []
      expectSym "}"
      expectSym ";"
      pure (.enumDecl exported name storage? items)
    else
      let ty ← parseType
      expectSym ";"
      pure (.typeAlias exported name ty)
  | .kw "def" =>
    if symName?.isSome then failAt "'@symbol' is only valid on function declarations"
    let _ ← nextTok
    let name ← parseQualIdent
    let ty? ← if ← matchSym ":" then pure (some (← parseType)) else pure none
    expectSym "="
    let val ← parseExpr
    expectSym ";"
    pure (.constDef exported name ty? val)
  | .kw "fn" =>
    let _ ← nextTok
    let name ← parseQualIdent
    expectSym "("
    let params ← parseParams []
    expectSym ")"
    let retTy ← parseType
    expectSym "="
    let body ← parseExpr
    expectSym ";"
    pure (.fnDecl exported name symName? params retTy body)
  | _ => failAt "expected top-level declaration ('type', 'def', or 'fn')"

private partial def parseDecls (acc : List SDecl) : ParserM (List SDecl) := do
  if (← peekTok).kind == .eof then pure acc.reverse
  else
    let d ← parseDecl
    parseDecls (d :: acc)

/-- Parse a complete Hare `.ha` module source string into an `SModule`. -/
def parseHareModule (src : String) : Except String SModule := do
  let toks ← tokenize src
  let (decls, _) ← (parseDecls []).run { toks }
  if decls.isEmpty then throw "Hare module must contain at least one declaration"
  pure { decls }

end

end LeanQbe.T.Frontend.Hare.Surface
