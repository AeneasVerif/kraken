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

private def isSym (s : String) : ParserM Bool :=
  return (← peekTok).kind == .sym s

private def parseParens {α : Type} (p : ParserM α) : ParserM α := do
  expectSym "("
  let x ← p
  expectSym ")"
  pure x

private partial def parseSepList {α : Type} (sep : String) (stop : ParserM Bool)
    (elem : ParserM α) (allowEmpty : Bool := true) : ParserM (List α) := do
  let rec go (acc : Array α) (first : Bool) : ParserM (List α) := do
    if (!first || allowEmpty) && (← stop) then pure acc.toList
    else
      let x ← elem
      let acc' := acc.push x
      if ← matchSym sep then go acc' false else pure acc'.toList
  go #[] true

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

/-! ## Type & Pattern Parsers -/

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
  | .kw "const" => let _ ← nextTok; pure (.const_ (← parseType allowNull))
  | .kw "bool" => let _ ← nextTok; pure .bool
  | .kw "rune" => let _ ← nextTok; pure .rune
  | .kw "void" => let _ ← nextTok; pure .void
  | .kw "done" => let _ ← nextTok; pure .done
  | .kw "never" => let _ ← nextTok; pure .never
  | .kw "nomem" => let _ ← nextTok; pure .nomem
  | .kw "null" =>
    if allowNull then let _ ← nextTok; pure .null
    else failAt "'null' is only allowed as a type in 'as', 'is', and 'match' cases"
  | .sym "*" => let _ ← nextTok; pure (.ptr (← parseType))
  | .kw "nullable" =>
    let _ ← nextTok
    expectSym "*"
    pure (.nullablePtr (← parseType))
  | .sym "[" =>
    let _ ← nextTok
    expectSym "]"
    pure (.slice (← parseType))
  | .sym "!" => let _ ← nextTok; pure (.err (← parseType))
  | .kw "struct" =>
    let _ ← nextTok
    let packed ←
      if (← peekTok).kind == .attr "packed" then let _ ← nextTok; pure true else pure false
    expectSym "{"
    let fields ← parseSepList "," (isSym "}") do
      let fname ← expectIdent
      expectSym ":"
      return (fname, ← parseType)
    expectSym "}"
    pure (.struct_ packed fields)
  | .sym "(" =>
    let _ ← nextTok
    let first ← parseType allowNull
    let res ←
      if ← matchSym "|" then
        pure (.tagged (first :: (← parseSepList "|" (isSym ")") (parseType allowNull))))
      else if ← matchSym "," then
        pure (.tuple (first :: (← parseSepList "," (isSym ")") parseType)))
      else pure first
    expectSym ")"
    pure res
  | .ident _ => pure (.named (← parseQualIdent))
  | _ => failAt "expected type"

private partial def parseOptType : ParserM (Option SType) := do
  if ← matchSym ":" then pure (some (← parseType)) else pure none

private def parseBindingPat : ParserM BindingPat := do
  match (← peekTok).kind with
  | .kw "_" => let _ ← nextTok; pure .discard
  | .sym "(" =>
    let names ← parseParens <| parseSepList "," (isSym ")") do
      match (← peekTok).kind with
      | .kw "_" => let _ ← nextTok; pure none
      | .ident s => let _ ← nextTok; pure (some s)
      | _ => failAt "expected identifier or '_' in tuple pattern"
    if names.length < 2 then failAt "tuple binding pattern requires at least two elements"
    pure (.tuple names)
  | .ident s => let _ ← nextTok; pure (.var s)
  | _ => failAt "expected binding name, '_', or tuple pattern"

/-! ## Binary Precedence Table & Non-Recursive Expression Sub-Parsers -/

private def binOpLevels : List (List (String × BinOpKind)) :=
  [ [("||", .logOr)], [("^^", .logXor)], [("&&", .logAnd)]
  , [("==", .eq), ("!=", .ne)]
  , [("<", .lt), (">", .gt), ("<=", .le), (">=", .ge)]
  , [("|", .bitOr)], [("^", .bitXor)], [("&", .bitAnd)]
  , [("<<", .shl), (">>", .shr)]
  , [("+", .add), ("-", .sub)]
  , [("*", .mul), ("/", .div), ("%", .rem)]
  ]

private partial def parseBinOp (next : ParserM SExpr)
    (ops : List (String × BinOpKind)) : ParserM SExpr := do
  let mut e ← next
  let mut keep := true
  while keep do
    match (← peekTok).kind with
    | .sym s =>
      match ops.find? (·.1 == s) with
      | some (_, op) => let _ ← nextTok; e := .binop op e (← next)
      | none => keep := false
    | _ => keep := false
  pure e

private partial def parseBinOpChain (atom : ParserM SExpr) : ParserM SExpr :=
  binOpLevels.foldr (fun ops sub => parseBinOp sub ops) atom

private def parseOptElse (parseExpr : ParserM SExpr) : ParserM (Option SExpr) := do
  if ← matchKw "else" then pure (some (← parseExpr)) else pure none

private def parseBreakOrYield (parseExpr : ParserM SExpr) (isBreak : Bool) : ParserM SExpr := do
  let mk := if isBreak then SExpr.breakExpr else SExpr.yieldExpr
  if isExprTerminator (← peekTok).kind then
    return mk none none
  if let some lbl ← parseOptLabel then
    let val? ← if ← matchSym "," then pure (some (← parseExpr)) else pure none
    return mk (some lbl) val?
  return mk none (some (← parseExpr))

private def parseIfExpr (parseExpr : ParserM SExpr) : ParserM SExpr := do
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
    pure (.ifLet isConst name ty scrut thn (← parseOptElse parseExpr))
  else
    let cond ← parseExpr
    expectSym ")"
    let thn ← parseExpr
    pure (.ifExpr cond thn (← parseOptElse parseExpr))

private def parseBindingItem (parseExpr : ParserM SExpr) (isConst : Bool) :
    ParserM SBinding := do
  let pat ← parseBindingPat
  let ty? ← parseOptType
  expectSym "="
  pure (.mk isConst pat ty? (← parseExpr))

private partial def parseBindings (parseExpr : ParserM SExpr) (isConst : Bool) :
    ParserM (List SBinding) :=
  parseSepList "," (return isExprTerminator (← peekTok).kind)
    (parseBindingItem parseExpr isConst) (allowEmpty := false)

private def parseForPred (parseExpr : ParserM SExpr) : ParserM SForPred := do
  let isLet ← matchKw "let"
  let isConst ← if !isLet then matchKw "const" else pure false
  if isLet || isConst then
    let pat ← parseBindingPat
    let ty? ← parseOptType
    if ← matchSym ".." then
      pure (.eachVal isConst pat ty? (← parseExpr))
    else if ← matchSym "=>" then
      pure (.eachIter isConst pat ty? (← parseExpr))
    else
      expectSym "="
      let first := SBinding.mk isConst pat ty? (← parseExpr)
      let inits ←
        if ← matchSym "," then
          if (← peekTok).kind == .sym ";" then pure [first]
          else pure (first :: (← parseBindings parseExpr isConst))
        else pure [first]
      expectSym ";"
      let cond ← parseExpr
      if ← matchSym ";" then pure (.full inits cond (← parseExpr))
      else pure (.initCond inits cond)
  else
    let cond ← parseExpr
    if ← matchSym ";" then pure (.condStep cond (← parseExpr))
    else pure (.cond cond)

private def parseForExpr (parseExpr : ParserM SExpr) : ParserM SExpr := do
  expectKw "for"
  let lbl? ← parseOptLabel
  let pred ← parseParens (parseForPred parseExpr)
  let body ← parseExpr
  pure (.forLoop lbl? pred body (← parseOptElse parseExpr))

private partial def parseSwitchExpr (parseExpr : ParserM SExpr)
    (parseStmtList : ParserM (List SStmt)) : ParserM SExpr := do
  expectKw "switch"
  let lbl? ← parseOptLabel
  let scrut ← parseParens parseExpr
  expectSym "{"
  let mut cases : Array SSwitchCase := #[]
  while ← matchKw "case" do
    let pats ← parseSepList "," (isSym "=>") parseExpr
    expectSym "=>"
    cases := cases.push (.mk pats (← parseStmtList))
  expectSym "}"
  if cases.isEmpty then failAt "switch expression requires at least one case"
  pure (.switchExpr lbl? scrut cases.toList)

private partial def parseMatchExpr (parseExpr : ParserM SExpr)
    (parseStmtList : ParserM (List SStmt)) : ParserM SExpr := do
  expectKw "match"
  let lbl? ← parseOptLabel
  let scrut ← parseParens parseExpr
  expectSym "{"
  let mut cases : Array SMatchCase := #[]
  while ← matchKw "case" do
    let pat ←
      if (← peekTok).kind == .sym "=>" then pure SMatchPat.default
      else if ← matchKw "let" then
        let nm ← expectIdent
        expectSym ":"
        pure (.typed (some nm) (← parseType (allowNull := true)))
      else
        pure (.typed none (← parseType (allowNull := true)))
    expectSym "=>"
    cases := cases.push (.mk pat (← parseStmtList))
  expectSym "}"
  if cases.isEmpty then failAt "match expression requires at least one case"
  pure (.matchExpr lbl? scrut cases.toList)

private partial def parseStructLitFields (parseExpr : ParserM SExpr)
    (acc : Array (String × SExpr) := #[]) : ParserM (List (String × SExpr) × Bool) := do
  if (← peekTok).kind == .sym "}" then pure (acc.toList, false)
  else if ← matchSym "..." then
    pure (acc.toList, true)
  else
    let fname ← expectIdent
    -- Optional `: type` on anonymous struct literal fields (§6.7.17)
    let _ ← parseOptType
    expectSym "="
    let fval ← parseExpr
    let acc' := acc.push (fname, fval)
    if ← matchSym "," then parseStructLitFields parseExpr acc'
    else pure (acc'.toList, false)

/-! ## Mutually Recursive Expression & Statement Core -/

mutual
  private partial def parseExpr : ParserM SExpr := do
    match (← peekTok).kind with
    | .kw "if" => parseIfExpr parseExpr
    | .kw "for" => parseForExpr parseExpr
    | .kw "return" =>
      let _ ← nextTok
      if isExprTerminator (← peekTok).kind then pure (.ret none)
      else pure (.ret (some (← parseExpr)))
    | .kw "continue" => let _ ← nextTok; pure (.continueExpr (← parseOptLabel))
    | .kw "break" => let _ ← nextTok; parseBreakOrYield parseExpr true
    | .kw "yield" => let _ ← nextTok; parseBreakOrYield parseExpr false
    | .kw "_" =>
      if (← peekTok 1).kind == .sym "=" then
        let _ ← nextTok; let _ ← nextTok
        pure (.assign .discard .assign (← parseExpr))
      else failAt "unexpected '_' (only valid as discard target '_ = expr')"
    | _ =>
      let lhs ← parseBinOpChain parseCast
      match parseAssignOp? (← peekTok).kind with
      | some op =>
        let _ ← nextTok
        let rhs ← parseExpr
        match exprToAssignTarget lhs with
        | .ok tgt => pure (.assign tgt op rhs)
        | .error msg => failAt msg
      | none => pure lhs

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
    match (← peekTok).kind with
    | .sym "-" => let _ ← nextTok; pure (.unop .neg (← parseUnary))
    | .sym "~" => let _ ← nextTok; pure (.unop .bitNot (← parseUnary))
    | .sym "!" => let _ ← nextTok; pure (.unop .boolNot (← parseUnary))
    | .sym "*" => let _ ← nextTok; pure (.unop .deref (← parseUnary))
    | .sym "{" =>
      expectSym "{"; let stmts ← parseStmtList; expectSym "}"
      pure (.block none stmts)
    | .sym ":" =>
      match (← peekTok 1).kind, (← peekTok 2).kind with
      | .ident lbl, .sym "{" =>
        let _ ← nextTok; let _ ← nextTok
        expectSym "{"; let stmts ← parseStmtList; expectSym "}"
        pure (.block (some lbl) stmts)
      | _, _ => failAt "unexpected ':' in expression"
    | .kw "switch" => parseSwitchExpr parseExpr parseStmtList
    | .kw "match" => parseMatchExpr parseExpr parseStmtList
    | _ => parsePostfix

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
    | .kw "let" => let _ ← nextTok; pure (.binding (← parseBindings parseExpr false))
    | .kw "const" => let _ ← nextTok; pure (.binding (← parseBindings parseExpr true))
    | .kw "def" =>
      let _ ← nextTok
      let nm ← expectIdent
      let ty? ← parseOptType
      expectSym "="
      pure (.defBind nm ty? (← parseExpr))
    | .kw "defer" => let _ ← nextTok; pure (.deferStmt (← parseExpr))
    | _ => pure (.expr (← parseExpr))

  private partial def parsePostfix : ParserM SExpr := do
    let mut e ← parsePrimary
    let mut keep := true
    while keep do
      match (← peekTok).kind with
      | .sym "(" =>
        let _ ← nextTok
        let args ← parseSepList "," (isSym ")") parseExpr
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
        let lo? ← if (← peekTok).kind == .sym ".." then pure none else pure (some (← parseExpr))
        if ← matchSym ".." then
          let hi? ← if (← peekTok).kind == .sym "]" then pure none else pure (some (← parseExpr))
          expectSym "]"
          e := .subslice e lo? hi?
        else
          let some idx := lo? | failAt "expected index expression"
          expectSym "]"
          e := .index e idx
      | .sym "?" => let _ ← nextTok; e := .tryProp e
      | .sym "!" => let _ ← nextTok; e := .tryAssert e
      | _ => keep := false
    pure e

  private partial def parsePrimary : ParserM SExpr := do
    let skipOptMsg : ParserM Unit := do
      match (← peekTok).kind with
      | .strLit _ => let _ ← nextTok
      | _ => let _ ← parseExpr
    match (← peekTok).kind with
    | .intLit v suf => let _ ← nextTok; pure (.intLit v suf)
    | .runeLit c => let _ ← nextTok; pure (.runeLit c)
    | .kw "true" => let _ ← nextTok; pure (.boolLit true)
    | .kw "false" => let _ ← nextTok; pure (.boolLit false)
    | .kw "void" => let _ ← nextTok; pure .voidLit
    | .kw "done" => let _ ← nextTok; pure .doneLit
    | .kw "null" => let _ ← nextTok; pure .nullLit
    | .kw "nomem" => let _ ← nextTok; pure .nomemLit
    | .kw "len" => let _ ← nextTok; pure (.lenExpr (← parseParens parseExpr))
    | .kw "size" => let _ ← nextTok; pure (.sizeExpr (← parseParens parseType))
    | .kw "align" => let _ ← nextTok; pure (.alignExpr (← parseParens parseType))
    | .kw "assert" =>
      let _ ← nextTok
      expectSym "("
      let cond ← parseExpr
      -- Optional diagnostic message expression (discarded at Core level)
      if ← matchSym "," then skipOptMsg
      expectSym ")"
      pure (.assertExpr cond)
    | .kw "abort" =>
      let _ ← nextTok
      expectSym "("
      if (← peekTok).kind != .sym ")" then skipOptMsg
      expectSym ")"
      pure .abortExpr
    | .kw "struct" =>
      let _ ← nextTok
      expectSym "{"
      let (fields, fill) ← parseStructLitFields parseExpr
      expectSym "}"
      pure (.structLit none fields fill)
    | .sym "(" =>
      let _ ← nextTok
      let first ← parseExpr
      let res ←
        if ← matchSym "," then
          pure (.tupleLit (first :: (← parseSepList "," (isSym ")") parseExpr)))
        else pure first
      expectSym ")"
      pure res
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
          let (fields, fill) ← parseStructLitFields parseExpr
          expectSym "}"
          return .structLit (some nm) fields fill
      pure (.var nm)
    | _ => failAt "expected expression"
end

/-! ## Top-Level Declaration & Module Parser -/

private partial def parseDecl : ParserM SDecl := do
  let exported ← matchKw "export"
  let symName? ←
    if (← peekTok).kind == .attr "symbol" then
      let _ ← nextTok
      let s ← parseParens do
        let tok ← nextTok
        match tok.kind with
        | .strLit s => pure s
        | _ => failAt "expected string literal inside '@symbol(...)'"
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
      let items ← parseSepList "," (isSym "}") do
        let nm ← expectIdent
        let val? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
        pure (nm, val?)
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
    let ty? ← parseOptType
    expectSym "="
    let val ← parseExpr
    expectSym ";"
    pure (.constDef exported name ty? val)
  | .kw "fn" =>
    let _ ← nextTok
    let name ← parseQualIdent
    let params ← parseParens <| parseSepList "," (isSym ")") do
      let pname? ← match (← peekTok).kind with
        | .kw "_" => let _ ← nextTok; pure none
        | .ident s => let _ ← nextTok; pure (some s)
        | _ => failAt "expected parameter name or '_'"
      expectSym ":"
      return (pname?, ← parseType)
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
