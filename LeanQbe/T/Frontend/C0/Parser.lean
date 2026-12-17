module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Lexer
public import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
# Self-Contained C0 Recursive-Descent Parser

Parses real `.c` / `.h` source strings directly into `C0.TranslationUnit`:
* `parseC0 : String → Except String TranslationUnit`
* Handles `typedef` disambiguation, `struct`/`union` (with anonymous nested aggregates,
  bitfields, fixed arrays, and trailing `T arr[];`), `C0_RET2`..`C0_RET4`, `C0_TUP2`..`C0_TUP4`,
  `C0_TIE2`..`C0_TIE4`, `(T1, T2)` multi-return syntax (with fresh declarations, lvalues, and `_`
  discards), `c0_assume`, `check`, `assert`, and ordered `switch` arms.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

/-! ## Parser State & Primitives -/

private structure ParseState where
  toks : Array Tok
  pos : Nat := 0
  typedefs : Std.HashSet String
  structs : Std.HashSet String
  unions : Std.HashSet String
  enums : Std.HashSet String := {}
  consts : Std.HashMap String Int
  inlineEnumConsts : List (String × Int) := []
  pendingPragmas : List C0Pragma := []
  pendingLoopBound : Option String := none
  curLoopIdx : Nat := 0
  loopBounds : List (Nat × String) := []
  callTables : List CallTableDecl := []

private abbrev ParserM := StateT ParseState (Except String)

private def defaultTypedefs : Std.HashSet String :=
  Std.HashSet.ofList
    [ "uint8_t", "uint16_t", "uint32_t", "uint64_t"
    , "int8_t", "int16_t", "int32_t", "int64_t"
    , "size_t", "uintptr_t", "intptr_t", "ptrdiff_t"
    , "c0_u64_bool", "c0_u64_u64", "c0_u32_bool", "c0_u32_u32"
    ]

private def peekTok (off : Nat := 0) : ParserM Tok := do
  let st ← get
  pure (st.toks[st.pos + off]?.getD { kind := .eof, line := 0 })

private def nextTok : ParserM Tok := do
  let tok ← peekTok
  modify fun st => { st with pos := st.pos + 1 }
  pure tok

private def tokDesc : TokKind → String
  | .ident s => s!"identifier '{s}'"
  | .intLit v _ _ => s!"integer literal {v}"
  | .floatLit _ => "float literal"
  | .strLit s => s!"string literal \"{s}\""
  | .kw s => s!"keyword '{s}'"
  | .sym s => s!"symbol '{s}'"
  | .pragma p => s!"#pragma ({repr p})"
  | .eof => "end of file"

private def failAt {α : Type} (msg : String) : ParserM α := do
  let tok ← peekTok
  throw s!"C0 parse error (line {tok.line}, at {tokDesc tok.kind}): {msg}"

private def liftExceptAt {α : Type} : Except String α → ParserM α
  | .ok a => pure a
  | .error msg => failAt msg

private def expectSym (s : String) : ParserM Unit := do
  let tok ← peekTok
  if tok.kind == .sym s then
    let _ ← nextTok
  else
    failAt s!"expected '{s}', got {tokDesc tok.kind}"

private def matchSym (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .sym s then
    let _ ← nextTok
    pure true
  else pure false

private def matchKw (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .kw s then
    let _ ← nextTok
    pure true
  else pure false

private def expectIdent : ParserM String := do
  let tok ← nextTok
  match tok.kind with
  | .ident s => pure s
  | _ => throw s!"C0 parse error (line {tok.line}): expected identifier, got {tokDesc tok.kind}"

private def tryBacktrack {α : Type} (p : ParserM α) : ParserM (Option α) := do
  let saved ← get
  match p.run saved with
  | .ok (a, st') => set st'; pure (some a)
  | .error _ => set saved; pure none

private def remToks : ParserM Nat := do
  let st ← get
  pure (st.toks.size - st.pos + 1)

@[noinline, nospecialize] private def parserLoopGo {α : Type} (step : α → ParserM (Option α)) :
    Nat → α → ParserM α
  | 0, acc => pure acc
  | fuel + 1, acc => do
    match ← step acc with
    | some acc' => parserLoopGo step fuel acc'
    | none => pure acc

@[noinline, nospecialize] private def parserLoop {α : Type} (step : α → ParserM (Option α))
    (init : α) : ParserM α := do
  parserLoopGo step (← remToks) init

@[noinline, nospecialize] private def parserLoopUntilGo {α : Type}
    (step : α → ParserM (Bool × α)) : Nat → α → ParserM α
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let (cont, acc') ← step acc
    if cont then parserLoopUntilGo step fuel acc' else pure acc'

@[noinline, nospecialize] private def parserLoopUntil {α : Type}
    (step : α → ParserM (Bool × α)) (init : α) : ParserM α := do
  parserLoopUntilGo step (← remToks) init

@[noinline, nospecialize] private def repeatN {α : Type} (step : Nat → α → ParserM α) :
    Nat → Nat → α → ParserM α
  | 0, _, acc => pure acc
  | n + 1, idx, acc => do
    let acc' ← step idx acc
    repeatN step n (idx + 1) acc'

/-! ## Type Parsing -/

private def isQualifier : TokKind → Bool
  | .kw s => s == "const" || s == "volatile"
  | _ => false

private def skipQualifiers : ParserM Unit :=
  parserLoop (fun () => do
    if isQualifier (← peekTok).kind then
      let _ ← nextTok
      pure (some ())
    else pure none) ()

private def builtinTypeMap (s : String) : Option C0Type :=
  if s == "void" then some .void
  else if s == "bool" || s == "_Bool" then some .bool
  else if s == "u8" || s == "uint8_t" then some C0Type.u8
  else if s == "u16" || s == "uint16_t" then some C0Type.u16
  else if s == "u32" || s == "uint32_t" || s == "ref" then some C0Type.u32
  else if s == "u64" || s == "uint64_t" || s == "size_t" || s == "uintptr_t" then some C0Type.u64
  else if s == "i8" || s == "int8_t" then some C0Type.i8
  else if s == "i16" || s == "int16_t" then some C0Type.i16
  else if s == "i32" || s == "int32_t" then some C0Type.i32
  else if s == "i64" || s == "int64_t" || s == "intptr_t" || s == "ptrdiff_t" then some C0Type.i64
  else if s == "f32" || s == "float" then some .f32
  else if s == "f64" || s == "double" then some .f64
  else if s == "v4f64" then some .v4f64
  else if s == "v8f64" then some .v8f64
  else none

private def typeStartKws : Std.HashSet String :=
  Std.HashSet.ofList
    [ "void", "bool", "_Bool", "char", "short", "int", "long", "signed", "unsigned"
    , "float", "double", "f32", "f64", "v4f64", "v8f64"
    , "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "ref"
    , "struct", "union", "enum" ]

private def isTypeStart : ParserM Bool := do
  let saved ← get
  skipQualifiers
  let tok ← peekTok
  set saved
  match tok.kind with
  | .kw s => pure (typeStartKws.contains s)
  | .ident s =>
    if s == "C0_RET2" || s == "C0_RET3" || s == "C0_RET4" then pure true
    else
      let st ← get
      pure ((builtinTypeMap s).isSome || st.typedefs.contains s)
  | _ => pure false

private def c0RetArity? : TokKind → Option Nat
  | .ident s =>
    if s == "C0_RET2" then some 2
    else if s == "C0_RET3" then some 3
    else if s == "C0_RET4" then some 4
    else none
  | _ => none

private def c0TupArity? : TokKind → Option Nat
  | .ident s =>
    if s == "C0_TUP2" then some 2
    else if s == "C0_TUP3" then some 3
    else if s == "C0_TUP4" then some 4
    else none
  | _ => none

private def c0TieArity? : TokKind → Option Nat
  | .ident s =>
    if s == "C0_TIE2" then some 2
    else if s == "C0_TIE3" then some 3
    else if s == "C0_TIE4" then some 4
    else none
  | _ => none

private def evalConstIntExpr (consts : Std.HashMap String Int) : Expr → Except String Int :=
  evalConstIntWith consts.get? fun _ => throw "expected integer constant expression"

private abbrev DeclFullResult := C0Type × Option String × Bool × Bool

private abbrev TyExprFns :=
  ParserM Expr × ParserM C0Type × (C0Type → Bool → Bool → ParserM DeclFullResult) × ParserM Expr

private def parseTypeWith (fns : TyExprFns) : ParserM C0Type := do
  let base ← fns.2.1
  let (ty, _, _, _) ← fns.2.2.1 base false false
  pure ty

private def parseStaticAssertArgsWith (pExpr : ParserM Expr) : ParserM (Expr × String) := do
  expectSym "("
  let cond ← pExpr
  let msg ← if ← matchSym "," then
    let msgTok ← nextTok
    match msgTok.kind with
    | .strLit s => pure s
    | _ => failAt s!"expected string literal in _Static_assert, got {tokDesc msgTok.kind}"
  else pure "static assertion failed"
  expectSym ")"
  expectSym ";"
  pure (cond, msg)

private def parseEnumBlockWith (pExpr : ParserM Expr) : ParserM (List (String × Int)) := do
  expectSym "{"
  let (_, itemsRev) ← parserLoopUntil (fun (nextVal, accRev) => do
    if ← matchSym "}" then pure (false, (nextVal, accRev))
    else
      let nm ← expectIdent
      let nv ← if ← matchSym "=" then
        let e ← pExpr
        let csts := (← get).consts
        liftExceptAt (evalConstIntExpr csts e)
      else pure nextVal
      modify fun st => { st with consts := st.consts.insert nm nv }
      let accRev' := (nm, nv) :: accRev
      if !(← matchSym ",") then
        expectSym "}"
        pure (false, (nv + 1, accRev'))
      else
        pure (true, (nv + 1, accRev'))) ((0 : Int), ([] : List (String × Int)))
  pure itemsRev.reverse

private def parsePtrStarsWithConst (base : C0Type) : ParserM (C0Type × Bool × Bool) :=
  parserLoop (fun (ty, _, _) => do
    skipQualifiers
    if ← matchSym "*" then
      let tc ← parserLoop (fun c => do
        if ← matchKw "const" then pure (some true)
        else if ← matchKw "volatile" then pure (some c)
        else pure none) false
      pure (some (.ptr ty, true, tc))
    else pure none) (base, false, false)

private def isFnPtrLParen : ParserM Bool := do
  if (← peekTok).kind != .sym "(" then return false
  let off ← parserLoop (fun o => do
    if isQualifier (← peekTok o).kind then pure (some (o + 1)) else pure none) 1
  pure ((← peekTok off).kind == .sym "*")

private def parseArrayDimsWith (pExpr : ParserM Expr) : ParserM (List (Option Nat)) := do
  let rev ← parserLoop (fun accRev => do
    if ← matchSym "[" then
      if ← matchSym "]" then
        pure (some (none :: accRev))
      else
        let lenExpr ← pExpr
        expectSym "]"
        let csts := (← get).consts
        let len ← match evalConstIntExpr csts lenExpr with
          | .ok v => if v < 0 then failAt "negative array length" else pure v.toNat
          | .error e => failAt e
        pure (some (some len :: accRev))
    else pure none) ([] : List (Option Nat))
  pure rev.reverse

private def wrapPtrs : Nat → C0Type → C0Type
  | 0, ty => ty
  | n + 1, ty => wrapPtrs n (.ptr ty)

private def parseFnPtrParamsWith (fns : TyExprFns) : ParserM (List C0Type) := do
  expectSym "("
  if ← matchSym ")" then pure []
  else if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
    let _ ← nextTok; let _ ← nextTok
    pure []
  else
    let psRev ← parserLoop (fun (more, accRev) => do
      if !more then pure none
      else
        let pBase ← fns.2.1
        let (pTy, _, _, _) ← fns.2.2.1 pBase true false
        let m' ← matchSym ","
        pure (some (m', pTy :: accRev))) (true, ([] : List C0Type))
    expectSym ")"
    pure psRev.2.reverse

private def parseDeclFullBody (fns : TyExprFns) (base : C0Type) (allowName : Bool)
    (allowArrayDims : Bool) : ParserM DeclFullResult := do
  let (ty0, sawOuterPtr, outerPtrConst) ← parsePtrStarsWithConst base
  if ← isFnPtrLParen then
    expectSym "("
    let (stars, innerConst) ← parserLoop (fun (stCnt, _) => do
      skipQualifiers
      if ← matchSym "*" then
        let ic' ← parserLoop (fun c => do
          if ← matchKw "const" then pure (some true)
          else if ← matchKw "volatile" then pure (some c)
          else pure none) false
        pure (some (stCnt + 1, ic'))
      else pure none) ((0 : Nat), false)
    if stars == 0 then failAt "expected '*' in function pointer declarator"
    let nm? ← if allowName then
      match (← peekTok).kind with
      | .ident s => let _ ← nextTok; pure (some s)
      | _ => pure none
    else pure none
    let dims ← if allowArrayDims then parseArrayDimsWith fns.1 else pure []
    expectSym ")"
    let paramTys ← parseFnPtrParamsWith fns
    let resTy0 : C0Type := wrapPtrs (stars - 1) (.fnPtr ty0 paramTys)
    let resTy := dims.foldr (fun d acc => .array acc d) resTy0
    pure (resTy, nm?, true, innerConst)
  else
    let nm? ← if allowName then
      match (← peekTok).kind with
      | .ident s => let _ ← nextTok; pure (some s)
      | _ => pure none
    else pure none
    pure (ty0, nm?, sawOuterPtr, outerPtrConst)

private def parseFieldBlockWith (fns : TyExprFns) : ParserM (List FieldDecl) := do
  expectSym "{"
  let fieldsRev ← parserLoop (fun accRev => do
    if ← matchSym "}" then pure none
    else
      let tok ← peekTok
      if tok.kind == .kw "_Static_assert" || tok.kind == .kw "static_assert" then
        let _ ← nextTok
        let _ ← parseStaticAssertArgsWith fns.1
        pure (some accRev)
      else
        let base ← fns.2.1
        let (_, accRev') ← parserLoop (fun (more, fAcc) => do
          if !more then pure none
          else
            let (ty0, fname, _, _) ← fns.2.2.1 base true true
            let (fty, bw) ← if ← matchSym ":" then
              let wExpr ← fns.1
              let csts := (← get).consts
              let w ← liftExceptAt (evalConstIntExpr csts wExpr)
              if w < 0 then failAt s!"negative bitfield width {w}"
              pure (ty0, some w.toNat)
            else
              let dims ← parseArrayDimsWith fns.1
              pure (dims.foldr (fun d acc => .array acc d) ty0, none)
            let m' ← matchSym ","
            pure (some (m', { name := fname, ty := fty, bitWidth := bw } :: fAcc))) (true, accRev)
        expectSym ";"
        pure (some accRev')) ([] : List FieldDecl)
  pure fieldsRev.reverse

private def parseBaseTypeBody (fns : TyExprFns) : ParserM C0Type := do
  skipQualifiers
  let tok ← peekTok
  if let some arity := c0RetArity? tok.kind then
    let _ ← nextTok
    expectSym "("
    let tsRev ← repeatN (fun i accRev => do
      if i > 0 then expectSym ","
      pure ((← parseTypeWith fns) :: accRev)) arity 0 []
    expectSym ")"
    return .tuple tsRev.reverse
  match tok.kind with
  | .kw s =>
    if s == "enum" then
      let _ ← nextTok
      let next ← peekTok
      match next.kind with
      | .sym "{" =>
        let items ← parseEnumBlockWith fns.1
        modify fun st => { st with inlineEnumConsts := st.inlineEnumConsts ++ items }
        pure .i32
      | .ident name =>
        let _ ← nextTok
        if (← peekTok).kind == .sym "{" then
          let items ← parseEnumBlockWith fns.1
          modify fun st => {
            st with
            enums := st.enums.insert name
            inlineEnumConsts := st.inlineEnumConsts ++ items
          }
        pure .i32
      | _ => failAt s!"expected enum name or '\{', got {tokDesc next.kind}"
    else if s == "struct" || s == "union" then
      let isUnion := s == "union"
      let _ ← nextTok
      let next ← peekTok
      match next.kind with
      | .sym "{" =>
        let fields ← parseFieldBlockWith fns
        pure (.anonAggregate isUnion fields)
      | .ident name =>
        let _ ← nextTok
        if (← peekTok).kind == .sym "{" then
          let fields ← parseFieldBlockWith fns
          if isUnion then modify fun st => { st with unions := st.unions.insert name }
          else modify fun st => { st with structs := st.structs.insert name }
          pure (.anonAggregate isUnion fields)
        else pure (if isUnion then .unionRef name else .structRef name)
      | _ => failAt s!"expected struct/union name or '\{', got {tokDesc next.kind}"
    else if s == "signed" || s == "unsigned" || s == "char" || s == "short" ||
        s == "int" || s == "long" then
      let (isUns, hasChar, hasShort, longCnt) ← parserLoop (fun (iu, hc, hs, lc) => do
        let t ← peekTok
        match t.kind with
        | .kw kw =>
          if kw == "unsigned" then let _ ← nextTok; skipQualifiers; pure (some (true, hc, hs, lc))
          else if kw == "signed" || kw == "int" then
            let _ ← nextTok; skipQualifiers; pure (some (iu, hc, hs, lc))
          else if kw == "char" then let _ ← nextTok; skipQualifiers; pure (some (iu, true, hs, lc))
          else if kw == "short" then let _ ← nextTok; skipQualifiers; pure (some (iu, hc, true, lc))
          else if kw == "long" then
            let _ ← nextTok; skipQualifiers; pure (some (iu, hc, hs, lc + 1))
          else skipQualifiers; pure none
        | _ => skipQualifiers; pure none) (false, false, false, (0 : Nat))
      let signed := !isUns
      if hasChar then pure (.int signed 8)
      else if hasShort then pure (.int signed 16)
      else if longCnt >= 1 then pure (.int signed 64)
      else pure (.int signed 32)
    else if let some ty := builtinTypeMap s then
      let _ ← nextTok
      pure ty
    else failAt s!"expected type, got {tokDesc tok.kind}"
  | .ident s =>
    if let some ty := builtinTypeMap s then
      let _ ← nextTok
      pure ty
    else
      let st ← get
      if st.typedefs.contains s then
        let _ ← nextTok
        pure (.typedefRef s)
      else failAt s!"unknown type name '{s}' (at {tokDesc tok.kind})"
  | _ => failAt s!"expected type, got {tokDesc tok.kind}"

private def parseCallArgsWith (pExpr : ParserM Expr) : ParserM (List Expr) := do
  expectSym "("
  if ← matchSym ")" then pure []
  else
    let e0 ← pExpr
    let rev ← parserLoop (fun accRev => do
      if ← matchSym "," then pure (some ((← pExpr) :: accRev)) else pure none) [e0]
    expectSym ")"
    pure rev.reverse

private def parsePrimaryWith (pExpr : ParserM Expr) : ParserM Expr := do
  let tok ← peekTok
  match tok.kind with
  | .kw s =>
    if s == "true" then let _ ← nextTok; pure (.boolLit true)
    else if s == "false" then let _ ← nextTok; pure (.boolLit false)
    else if s == "NULL" then let _ ← nextTok; pure .null
    else failAt s!"expected expression, got {tokDesc tok.kind}"
  | .intLit v suf isDec => let _ ← nextTok; pure (.intLit v suf isDec)
  | .floatLit bits => let _ ← nextTok; pure (.floatLit bits)
  | .ident s => let _ ← nextTok; pure (.var s)
  | .sym s =>
    if s == "(" then
      let _ ← nextTok
      let e ← pExpr
      expectSym ")"
      pure e
    else failAt s!"expected expression, got {tokDesc tok.kind}"
  | _ => failAt s!"expected expression, got {tokDesc tok.kind}"

private def parsePostfixWith (pExpr : ParserM Expr) : ParserM Expr := do
  let e0 ← parsePrimaryWith pExpr
  parserLoop (fun e => do
    let tok ← peekTok
    match tok.kind with
    | .sym s =>
      if s == "[" then
        let _ ← nextTok
        let idx ← pExpr
        expectSym "]"
        pure (some (.index e idx))
      else if s == "." then
        let _ ← nextTok
        let fld ← expectIdent
        pure (some (.field e fld))
      else if s == "->" then
        let _ ← nextTok
        let fld ← expectIdent
        pure (some (.arrow e fld))
      else if s == "(" then
        let args ← parseCallArgsWith pExpr
        let e' := match e with
          | .var fn => .call fn args
          | .index (.var tbl) idx => .callInd (.index (.var tbl) idx) args
          | _ => .callInd e args
        match e with
        | .index (.var tbl) idx =>
          if (← get).callTables.any (·.name == tbl) then
            pure (some (Expr.callTable tbl idx args))
          else pure (some e')
        | _ => pure (some e')
      else pure none
    | _ => pure none) e0

private def parseUnaryWith (fns : TyExprFns) : ParserM Expr := do
  let tok ← peekTok
  match tok.kind with
  | .sym s =>
    if s == "-" then let _ ← nextTok; pure (.unary .neg (← fns.2.2.2))
    else if s == "+" then let _ ← nextTok; pure (.unary .pos (← fns.2.2.2))
    else if s == "~" then let _ ← nextTok; pure (.unary .bitnot (← fns.2.2.2))
    else if s == "!" then let _ ← nextTok; pure (.unary .lognot (← fns.2.2.2))
    else if s == "*" then let _ ← nextTok; pure (.unary .deref (← fns.2.2.2))
    else if s == "&" then let _ ← nextTok; pure (.unary .addrOf (← fns.2.2.2))
    else parsePostfixWith fns.1
  | .kw s =>
    if s == "sizeof" then
      let _ ← nextTok
      if (← peekTok).kind == .sym "(" then
        let tyOpt ← tryBacktrack do
          expectSym "("
          unless ← isTypeStart do failAt "not a type"
          let ty ← parseTypeWith fns
          expectSym ")"
          pure ty
        match tyOpt with
        | some ty => pure (.sizeofTy ty)
        | none =>
          expectSym "("
          let e ← fns.1
          expectSym ")"
          pure (.sizeofExpr e)
      else
        pure (.sizeofExpr (← fns.2.2.2))
    else if s == "offsetof" || s == "__builtin_offsetof" then
      let _ ← nextTok
      expectSym "("
      let ty ← parseTypeWith fns
      expectSym ","
      let fld0 ← expectIdent
      let fld ← parserLoop (fun f => do
        if ← matchSym "." then
          let sub ← expectIdent
          pure (some (f ++ "." ++ sub))
        else pure none) fld0
      expectSym ")"
      pure (.offsetof ty fld)
    else parsePostfixWith fns.1
  | _ => parsePostfixWith fns.1

private def parseCastBody (fns : TyExprFns) : ParserM Expr := do
  if (← peekTok).kind == .sym "(" then
    let castOpt ← tryBacktrack do
      expectSym "("
      unless ← isTypeStart do failAt "not a type"
      let ty ← parseTypeWith fns
      expectSym ")"
      let e ← fns.2.2.2
      pure (Expr.cast ty e)
    if let some ce := castOpt then return ce
  parseUnaryWith fns

private def matchBinOpAtLevel (lvl : Nat) (s : String) : Option BinOp :=
  if lvl == 1 then
    if s == "*" then some .mul else if s == "/" then some .div
    else if s == "%" then some .mod else none
  else if lvl == 2 then
    if s == "+" then some .add else if s == "-" then some .sub else none
  else if lvl == 3 then
    if s == "<<" then some .shl else if s == ">>" then some .shr else none
  else if lvl == 4 then
    if s == "<" then some .lt else if s == "<=" then some .le
    else if s == ">" then some .gt else if s == ">=" then some .ge else none
  else if lvl == 5 then
    if s == "==" then some .eq else if s == "!=" then some .ne else none
  else if lvl == 6 then
    if s == "&" then some .bitand else none
  else if lvl == 7 then
    if s == "^" then some .bitxor else none
  else if lvl == 8 then
    if s == "|" then some .bitor else none
  else if lvl == 9 then
    if s == "&&" then some .logand else none
  else if lvl == 10 then
    if s == "||" then some .logor else none
  else none

private def parseBinLevel (pCast : ParserM Expr) : Nat → ParserM Expr
  | 0 => pCast
  | lvl + 1 => do
    let e0 ← parseBinLevel pCast lvl
    parserLoop (fun e => do
      match (← peekTok).kind with
      | .sym s =>
        match matchBinOpAtLevel (lvl + 1) s with
        | some op =>
          let _ ← nextTok
          let rhs ← parseBinLevel pCast lvl
          pure (some (.binary op e rhs))
        | none => pure none
      | _ => pure none) e0

private def parseExprBody (fns : TyExprFns) : ParserM Expr := do
  let c ← parseBinLevel fns.2.2.2 10
  if ← matchSym "?" then
    let t ← fns.1
    expectSym ":"
    let e ← fns.1
    pure (.ternary c t e)
  else pure c

private def mkTyExprFns : Nat → TyExprFns
  | 0 =>
    let err {α} : ParserM α := failAt "C0 parser expression/type recursion limit exceeded"
    (err, err, fun _ _ _ => err, err)
  | fuel + 1 =>
    let pExpr : ParserM Expr := fun st => (parseExprBody (mkTyExprFns fuel)).run st
    let pBase : ParserM C0Type := fun st => (parseBaseTypeBody (mkTyExprFns fuel)).run st
    let pDecl : C0Type → Bool → Bool → ParserM DeclFullResult :=
      fun b an aa st => (parseDeclFullBody (mkTyExprFns fuel) b an aa).run st
    let pCast : ParserM Expr := fun st => (parseCastBody (mkTyExprFns fuel)).run st
    (pExpr, pBase, pDecl, pCast)

private def tyExprFns : TyExprFns := mkTyExprFns 100000

private def parseExpr : ParserM Expr := tyExprFns.1
private def parseBaseType : ParserM C0Type := tyExprFns.2.1
private def parseDeclaratorFull (base : C0Type) (allowName allowArrayDims : Bool) :
    ParserM DeclFullResult := tyExprFns.2.2.1 base allowName allowArrayDims
private def parseType : ParserM C0Type := parseTypeWith tyExprFns
private def parseUnary : ParserM Expr := parseUnaryWith tyExprFns
private def parsePostfix : ParserM Expr := parsePostfixWith parseExpr
private def parseStaticAssertArgs : ParserM (Expr × String) := parseStaticAssertArgsWith parseExpr
private def parseEnumBlock : ParserM (List (String × Int)) := parseEnumBlockWith parseExpr
private def parseFieldBlock : ParserM (List FieldDecl) := parseFieldBlockWith tyExprFns

/-! ## Statements -/

private def exprToLVal : Expr → Except String LVal
  | .var x => pure (.var x)
  | .unary .deref p => pure (.deref p)
  | .arrow p f => pure (.arrow p f)
  | .index a i => pure (.index a i)
  | .field base f => do pure (.dot (← exprToLVal base) f)
  | e => throw s!"expression is not an assignable lvalue: {repr e}"

private def exprHasCall : Expr → Bool
  | .call _ _ | .callInd _ _ => true
  | .cast _ e | .sizeofExpr e | .unary _ e | .field e _ | .arrow e _ => exprHasCall e
  | .binary _ l r | .index l r => exprHasCall l || exprHasCall r
  | .ternary c t e => exprHasCall c || exprHasCall t || exprHasCall e
  | _ => false

private def lvalHasCall : LVal → Bool
  | .var _ => false
  | .deref p | .arrow p _ => exprHasCall p
  | .index a i => exprHasCall a || exprHasCall i
  | .dot b _ => lvalHasCall b

private def lvalToExpr : LVal → Expr
  | .var x => .var x
  | .deref p => .unary .deref p
  | .arrow p f => .arrow p f
  | .index a i => .index a i
  | .dot base f => .field (lvalToExpr base) f

private def checkNoLValCall : List LVal → Except String Unit
  | [] => pure ()
  | lv :: rest =>
    if lvalHasCall lv then
      throw "function call inside chained assignment target is not supported"
    else checkNoLValCall rest

private def buildChainedAssigns (prev : LVal) : List LVal → List Stmt → List Stmt
  | [], accRev => accRev.reverse
  | lv :: rest, accRev =>
    buildChainedAssigns lv rest (.assign lv none (lvalToExpr prev) :: accRev)

private def desugarChainedAssign (lvs : List LVal) (rhs : Expr) : Except String Stmt := do
  match lvs with
  | [] => pure .empty
  | [lv] => pure (.assign lv none rhs)
  | _ =>
    let rev := lvs.reverse
    checkNoLValCall rev.dropLast
    match rev with
    | [] => pure .empty
    | first :: rest =>
      let s0 := Stmt.assign first none rhs
      pure (.block (buildChainedAssigns first rest [s0]))

private def desugarVoidExpr : Expr → ParserM Stmt
  | .call fn args => pure (.callStmt [] fn args)
  | .callInd callee args => pure (.callIndStmt [] callee args)
  | .cast .void sub => desugarVoidExpr sub
  | e =>
    if exprHasCall e then
      failAt "function calls inside compound '(void)' expression are not supported"
    else
      pure .empty

private def parseAssignOp? : ParserM (Option (Option BinOp)) := do
  let tok ← peekTok
  let op? : Option (Option BinOp) := match tok.kind with
    | .sym s =>
      if s == "=" then some none
      else if s == "+=" then some (some .add)
      else if s == "-=" then some (some .sub)
      else if s == "*=" then some (some .mul)
      else if s == "/=" then some (some .div)
      else if s == "%=" then some (some .mod)
      else if s == "&=" then some (some .bitand)
      else if s == "|=" then some (some .bitor)
      else if s == "^=" then some (some .bitxor)
      else if s == "<<=" then some (some .shl)
      else if s == ">>=" then some (some .shr)
      else none
    | _ => none
  if op?.isSome then
    let _ ← nextTok
  pure op?

private def parseTieCallStmt (tgts : List CallTarget) : ParserM Stmt := do
  let e ← parsePostfix
  match e with
  | .call fn args => pure (.callStmt tgts fn args)
  | .callInd callee args => pure (.callIndStmt tgts callee args)
  | _ => failAt "expected function call on right-hand side of multi-return binding"

private def parseInitVal : ParserM InitVal := do
  expectSym "="
  if ← matchSym "{" then
    let z ← parseExpr
    match z with
    | .intLit 0 _ _ => expectSym "}"; pure InitVal.zeroInit
    | _ => failAt "only `{0}` aggregate zero-initializer is supported"
  else
    pure (.expr (← parseExpr))

private def parseLocalArrayDims (name : String) (baseTy : C0Type) : ParserM C0Type := do
  let dimsRev ← parserLoop (fun accRev => do
    if ← matchSym "[" then
      if ← matchSym "]" then
        failAt s!"stack array '{name}' requires an explicit positive constant length"
      let lenExpr ← parseExpr
      expectSym "]"
      let csts := (← get).consts
      let len ← match evalConstIntExpr csts lenExpr with
        | .ok v =>
          if v ≤ 0 then failAt s!"stack array '{name}' length must be positive, got {v}"
          else pure v.toNat
        | .error e => failAt e
      pure (some (some len :: accRev))
    else pure none) ([] : List (Option Nat))
  pure (dimsRev.reverse.foldr (fun d acc => .array acc d) baseTy)

private def parseSimpleAction : ParserM Stmt := do
  if (← peekTok).kind == .sym "(" then
    let voidOpt ← tryBacktrack do
      expectSym "("
      skipQualifiers
      unless ← matchKw "void" do failAt "not void"
      skipQualifiers
      expectSym ")"
      let e ← parseExpr
      desugarVoidExpr e
    if let some s := voidOpt then
      return s
  if ← isTypeStart then
    let base ← parseBaseType
    let (ty0, nm?, _, _) ← parseDeclaratorFull base true true
    let name ← match nm? with
      | some s => pure s
      | none => failAt "expected variable name"
    if name.startsWith callTableCalleePrefix then
      failAt s!"reserved identifier prefix '{name}'"
    let ty ← parseLocalArrayDims name ty0
    pure (.decl ty name (← parseInitVal))
  else if (← peekTok).kind == .sym "++" || (← peekTok).kind == .sym "--" then
    let isInc := (← nextTok).kind == .sym "++"
    let e ← parseUnary
    let lv ← liftExceptAt (exprToLVal e)
    pure (.incDec lv isInc)
  else
    let e ← parseUnary
    if ← matchSym "++" then
      pure (.incDec (← liftExceptAt (exprToLVal e)) true)
    else if ← matchSym "--" then
      pure (.incDec (← liftExceptAt (exprToLVal e)) false)
    else if let some binOp? ← parseAssignOp? then
      let lv ← liftExceptAt (exprToLVal e)
      match binOp? with
      | some op =>
        pure (.assign lv (some op) (← parseExpr))
      | none =>
        let lvsRev ← parserLoop (fun accRev => do
          let nextLvOpt ← tryBacktrack do
            let e' ← parseUnary
            let lv' ← liftExceptAt (exprToLVal e')
            expectSym "="
            pure lv'
          match nextLvOpt with
          | some nextLv => pure (some (nextLv :: accRev))
          | none => pure none) [lv]
        let rhs ← parseExpr
        liftExceptAt (desugarChainedAssign lvsRev.reverse rhs)
    else
      match e with
      | .cast .void sub => desugarVoidExpr sub
      | .call fn args => pure (.callStmt [] fn args)
      | .callInd callee args => pure (.callIndStmt [] callee args)
      | _ =>
        let tok ← peekTok
        failAt s!"expected assignment, call, or increment/decrement, got {tokDesc tok.kind}"

private def parseLocalDeclStmts : ParserM (List Stmt) := do
  let base ← parseBaseType
  let (_, stmtsRev) ← parserLoop (fun (more, accRev) => do
    if !more then pure none
    else
      let (ty0, nm?, _, _) ← parseDeclaratorFull base true true
      let name ← match nm? with
        | some s => pure s
        | none => failAt "expected variable name"
      if name.startsWith callTableCalleePrefix then
        failAt s!"reserved identifier prefix '{name}'"
      let ty ← parseLocalArrayDims name ty0
      let st := Stmt.decl ty name (← parseInitVal)
      let m' ← matchSym ","
      pure (some (m', st :: accRev))) (true, ([] : List Stmt))
  pure stmtsRev.reverse

private def parseActionList (allowDecl : Bool := false) : ParserM Stmt := do
  if allowDecl && (← isTypeStart) then
    let decls ← parseLocalDeclStmts
    match decls with
    | [s] => return s
    | ss => return .block ss
  let s0 ← parseSimpleAction
  let rev ← parserLoop (fun accRev => do
    if ← matchSym "," then
      if ← isTypeStart then
        failAt "type declaration is not allowed after ',' in statement action list"
      pure (some ((← parseSimpleAction) :: accRev))
    else pure none) [s0]
  match rev.reverse with
  | [s] => pure s
  | ss => pure (.block ss)

private def consumePendingLoopBound : ParserM Unit := do
  modify fun st =>
    let lIdx := st.curLoopIdx
    { st with
      curLoopIdx := lIdx + 1
      pendingLoopBound := none
      loopBounds := match st.pendingLoopBound with
        | some r => (lIdx, r) :: st.loopBounds
        | none => st.loopBounds }

private def parseLocalDecls : ParserM (List Stmt) := do
  let stmts ← parseLocalDeclStmts
  expectSym ";"
  pure stmts

/-- Parse a single multi-return call output target: `_` discard, fresh `T name` declaration,
or assignable lvalue expression. -/
private def parseCallTarget : ParserM CallTarget := do
  let tok ← peekTok
  if tok.kind == .ident "_" &&
      ((← peekTok 1).kind == .sym "," || (← peekTok 1).kind == .sym ")") then
    let _ ← nextTok
    pure .discard
  else if ← isTypeStart then
    let base ← parseBaseType
    let (ty, nm?, _, _) ← parseDeclaratorFull base true false
    let name ← match nm? with
      | some s => pure s
      | none => failAt "expected variable name"
    if name.startsWith callTableCalleePrefix then
      failAt s!"reserved identifier prefix '{name}'"
    if (← peekTok).kind == .sym "[" then
      failAt s!"stack arrays are not supported in C0 (variable '{name}', got '[')"
    pure (.decl ty name)
  else
    let e ← parseUnary
    let lv ← liftExceptAt (exprToLVal e)
    pure (.lval lv)

private def parseStmtListItemWith (pStmt : ParserM Stmt) : ParserM (List Stmt) := do
  if ← isTypeStart then parseLocalDecls
  else pure [← pStmt]

private def parseBlockStmtsWith (pStmt : ParserM Stmt) : ParserM (List Stmt) := do
  expectSym "{"
  let accRev ← parserLoop (fun acc => do
    if ← matchSym "}" then pure none
    else
      let items ← parseStmtListItemWith pStmt
      pure (some (items.reverse ++ acc))) ([] : List Stmt)
  pure accRev.reverse

private def parseSwitchStmtWith (pStmt : ParserM Stmt) : ParserM Stmt := do
  expectSym "("
  let scrut ← parseExpr
  expectSym ")"
  expectSym "{"
  let armsRev ← parserLoop (fun accRev => do
    if ← matchSym "}" then pure none
    else
      let (valsRev, hasDef, anyLbl) ← parserLoop (fun (vs, hd, _) => do
        if ← matchKw "case" then
          let csts := (← get).consts
          let v ← liftExceptAt (evalConstIntExpr csts (← parseExpr))
          expectSym ":"
          pure (some (v :: vs, hd, true))
        else if ← matchKw "default" then
          if hd then failAt "duplicate 'default' label in switch"
          expectSym ":"
          pure (some (vs, true, true))
        else pure none) (([] : List Int), false, false)
      unless anyLbl do
        failAt s!"expected 'case' or 'default' in switch, got {tokDesc (← peekTok).kind}"
      let bodyRev ← parserLoop (fun bRev => do
        let k := (← peekTok).kind
        if k == .sym "}" || k == .kw "case" || k == .kw "default" then pure none
        else if ← matchKw "fallthrough" then
          expectSym ";"
          pure (some bRev)
        else
          let items ← parseStmtListItemWith pStmt
          pure (some (items.reverse ++ bRev))) ([] : List Stmt)
      let arm : SwitchArm :=
        { vals := valsRev.reverse, hasDefault := hasDef, body := bodyRev.reverse }
      pure (some (arm :: accRev))) ([] : List SwitchArm)
  pure (.switchStmt scrut armsRev.reverse)

private def parseStmtBody (pStmt : ParserM Stmt) : ParserM Stmt := do
  let tok ← peekTok
  match tok.kind with
  | .pragma p =>
    let _ ← nextTok
    match p with
    | .bounded reason =>
      modify fun st => { st with pendingLoopBound := some reason }
      pure .empty
    | _ => pure .empty
  | .sym s =>
    if s == ";" then let _ ← nextTok; pure .empty
    else if s == "{" then pure (.block (← parseBlockStmtsWith pStmt))
    else if s == "(" then
      let tieOpt ← tryBacktrack do
        expectSym "("
        let t0 ← parseCallTarget
        expectSym ","
        let t1 ← parseCallTarget
        let tgtsRev ← parserLoop (fun accRev => do
          if ← matchSym "," then pure (some ((← parseCallTarget) :: accRev))
          else pure none) [t1, t0]
        expectSym ")"
        expectSym "="
        let stmt ← parseTieCallStmt tgtsRev.reverse
        expectSym ";"
        pure stmt
      match tieOpt with
      | some st => pure st
      | none =>
        let st ← parseActionList
        expectSym ";"
        pure st
    else
      let st ← parseActionList
      expectSym ";"
      pure st
  | .kw s =>
    if s == "if" then
      let _ ← nextTok
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      let thn ← pStmt
      let els ← if ← matchKw "else" then some <$> pStmt else pure none
      pure (.ifStmt cond thn els)
    else if s == "while" then
      let _ ← nextTok
      consumePendingLoopBound
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      let body ← pStmt
      pure (.whileStmt cond body)
    else if s == "do" then
      let _ ← nextTok
      consumePendingLoopBound
      let body ← pStmt
      if !(← matchKw "while") then
        failAt s!"expected 'while' after do body, got {tokDesc (← peekTok).kind}"
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.doWhileStmt body cond)
    else if s == "for" then
      let _ ← nextTok
      consumePendingLoopBound
      expectSym "("
      let init? ←
        if ← matchSym ";" then pure none
        else
          let st ← parseActionList (allowDecl := true)
          expectSym ";"
          pure (some st)
      let cond? ←
        if ← matchSym ";" then pure none
        else
          let c ← parseExpr
          expectSym ";"
          pure (some c)
      let step? ←
        if ← matchSym ")" then pure none
        else
          if ← isTypeStart then failAt "declaration is not allowed in 'for' step"
          let st ← parseActionList
          expectSym ")"
          pure (some st)
      let body ← pStmt
      pure (.forStmt init? cond? step? body)
    else if s == "switch" then
      let _ ← nextTok
      parseSwitchStmtWith pStmt
    else if s == "break" then let _ ← nextTok; expectSym ";"; pure .breakStmt
    else if s == "continue" then let _ ← nextTok; expectSym ";"; pure .continueStmt
    else if s == "goto" then
      let _ ← nextTok
      let lbl ← expectIdent
      expectSym ";"
      pure (.gotoStmt lbl)
    else if s == "return" then
      let _ ← nextTok
      if ← matchSym ";" then
        pure (.retStmt [])
      else if let some arity := c0TupArity? (← peekTok).kind then
        let _ ← nextTok
        expectSym "("
        let _ ← parseType
        let esRev ← repeatN (fun _ accRev => do
          expectSym ","
          pure ((← parseExpr) :: accRev)) arity 0 []
        expectSym ")"
        expectSym ";"
        pure (.retStmt esRev.reverse)
      else
        let tupOpt ← tryBacktrack do
          expectSym "("
          let e0 ← parseExpr
          expectSym ","
          let e1 ← parseExpr
          let esRev ← parserLoop (fun accRev => do
            if ← matchSym "," then pure (some ((← parseExpr) :: accRev))
            else pure none) [e1, e0]
          expectSym ")"
          expectSym ";"
          pure esRev.reverse
        match tupOpt with
        | some es => pure (.retStmt es)
        | none =>
          let e ← parseExpr
          expectSym ";"
          pure (.retStmt [e])
    else if s == "static" then
      failAt ("function-local 'static' variables are unsupported in C0 " ++
        "(pass explicit state pointer for single-instance/re-entrant ownership)")
    else if s == "extern" then
      failAt "block-scoped 'extern' declarations are unsupported in C0"
    else if s == "_Static_assert" || s == "static_assert" then
      let _ ← nextTok
      let (cond, msg) ← parseStaticAssertArgs
      pure (.staticAssertStmt cond msg)
    else
      let st ← parseActionList
      expectSym ";"
      pure st
  | .ident s =>
    if s == "c0_assume" then
      let _ ← nextTok
      expectSym "("
      let c ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.assumeStmt c)
    else if s == "check" then
      let line := tok.line
      let _ ← nextTok
      expectSym "("
      let c ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.checkStmt c line)
    else if s == "assert" then
      let line := tok.line
      let _ ← nextTok
      expectSym "("
      let c ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.assertStmt c line)
    else if let some arity := c0TieArity? tok.kind then
      let _ ← nextTok
      expectSym "("
      let tgtsRev ← repeatN (fun _ accRev => do
        let t ← parseCallTarget
        expectSym ","
        pure (t :: accRev)) arity 0 []
      let stmt ← parseTieCallStmt tgtsRev.reverse
      expectSym ")"
      expectSym ";"
      pure stmt
    else if (← peekTok 1).kind == .sym ":" then
      let _ ← nextTok; let _ ← nextTok
      let st ← pStmt
      pure (.labelStmt s st)
    else
      let st ← parseActionList
      expectSym ";"
      pure st
  | _ =>
    let st ← parseActionList
    expectSym ";"
    pure st

private def parseStmtFuel : Nat → ParserM Stmt
  | 0 => failAt "C0 parser statement nesting limit exceeded"
  | fuel + 1 => parseStmtBody (fun st => (parseStmtFuel fuel).run st)

private def parseBlockStmts : ParserM (List Stmt) :=
  parseBlockStmtsWith (parseStmtFuel 100000)

/-! ## Top-Level Declarations -/

private def parseParams : ParserM (List (C0Type × Option String)) := do
  expectSym "("
  if ← matchSym ")" then pure []
  else if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
    let _ ← nextTok; let _ ← nextTok
    pure []
  else
    let (_, psRev) ← parserLoop (fun (more, accRev) => do
      if !more then pure none
      else
        let base ← parseBaseType
        let (ty, nm?, _, _) ← parseDeclaratorFull base true false
        let m' ← matchSym ","
        pure (some (m', (ty, nm?) :: accRev))) (true, ([] : List (C0Type × Option String)))
    expectSym ")"
    pure psRev.reverse

private def parseConstInitValFuel : Nat → ParserM ConstInitVal
  | 0 => failAt "C0 parser constant initializer nesting limit exceeded"
  | fuel + 1 => do
    if ← matchSym "{" then
      if ← matchSym "}" then pure (.brace [])
      else
        let itemsRev ← parserLoopUntil (fun accRev => do
          let desig? ←
            if ← matchSym "." then
              let fld ← expectIdent
              expectSym "="
              pure (some fld)
            else pure none
          let v ← parseConstInitValFuel fuel
          let acc' := (desig?, v) :: accRev
          if ← matchSym "," then
            if ← matchSym "}" then pure (false, acc')
            else pure (true, acc')
          else
            expectSym "}"
            pure (false, acc')) ([] : List (Option String × ConstInitVal))
        pure (.brace itemsRev.reverse)
    else
      match (← peekTok).kind with
      | .strLit s =>
        let _ ← nextTok
        pure (.strLit s)
      | _ => pure (.expr (← parseExpr))

private def parseConstInitVal : ParserM ConstInitVal :=
  parseConstInitValFuel 100000

private def parseCallTableDecl : ParserM (List Decl) := do
  let _ ← nextTok
  let name ← expectIdent
  if name.startsWith callTableCalleePrefix then
    failAt s!"reserved identifier prefix in call_table '{name}'"
  expectSym ":"
  let params ← parseParams
  expectSym "->"
  let retTy ←
    if ← matchSym "(" then
      if ← matchSym ")" then pure .void
      else if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
        let _ ← nextTok; let _ ← nextTok
        pure .void
      else
        let t0 ← parseType
        if ← matchSym "," then
          let t1 ← parseType
          let tsRev ← parserLoop (fun accRev => do
            if ← matchSym "," then pure (some ((← parseType) :: accRev))
            else pure none) [t1, t0]
          expectSym ")"
          pure (.tuple tsRev.reverse)
        else
          expectSym ")"
          pure t0
    else parseType
  expectSym "="
  expectSym "{"
  let targetsRev ←
    if ← matchSym "}" then pure ([] : List String)
    else
      parserLoopUntil (fun accRev => do
        let tgt ← expectIdent
        let acc' := tgt :: accRev
        if ← matchSym "," then
          if ← matchSym "}" then pure (false, acc')
          else pure (true, acc')
        else
          expectSym "}"
          pure (false, acc')) ([] : List String)
  expectSym ";"
  let decl : CallTableDecl :=
    { name, paramTys := params.map (·.1), retTy, targets := targetsRev.reverse }
  modify fun st => { st with callTables := st.callTables ++ [decl] }
  pure []

private def parseConstTableTail (isExtern isInline isStatic isConst : Bool) (elemTy : C0Type)
    (name : String) : ParserM (List Decl) := do
  if isExtern then failAt s!"C0 constant table '{name}' cannot be 'extern'"
  if isInline then failAt s!"unexpected 'inline' qualifier on array declaration '{name}'"
  if !isConst then
    failAt s!"mutable global array '{name}' unsupported; use 'static const' or c0_rodata_blob!"
  expectSym "["
  let lenExpr ←
    if ← matchSym "]" then pure none
    else
      let e ← parseExpr
      expectSym "]"
      pure (some e)
  if (← peekTok).kind == .sym "[" then
    failAt s!"multi-dimensional constant table '{name}' is not supported"
  expectSym "="
  let isAggregateElem := match elemTy with
    | .structRef _ | .unionRef _ | .anonAggregate _ _ | .fnPtr _ _ | .ptr _ => true
    | _ => false
  if (← peekTok).kind == .sym "{" then
    if (← peekTok 1).kind == .sym "}" then
      failAt s!"constant table '{name}' cannot have an empty initializer"
    let init ← parseConstInitVal
    expectSym ";"
    let plainExprs? : Option (List Expr) :=
      if isAggregateElem then none
      else match init with
        | .brace items =>
          items.mapM fun
            | (none, .expr e) => some e
            | _ => none
        | _ => none
    match plainExprs? with
    | some es => pure [.constTable { elemTy, name, lenExpr, init := .exprs es }]
    | none =>
      pure [.constStruct {
        ty := .array elemTy none
        name, init, lenExpr
        isGlobal := !isStatic
      }]
  else
    let tok ← peekTok
    match tok.kind with
    | .strLit s =>
      let _ ← nextTok
      expectSym ";"
      pure [.constTable { elemTy, name, lenExpr, init := .strLit s }]
    | _ => failAt ("expected '{...}' initializer for constant table '" ++ name ++ "'")

private def foldFnPragmas (name : String) :
    List C0Pragma → Option String × Option String × Bool × Bool × List String →
    Option String × Option String × Bool × Bool × List String
  | [], acc => acc
  | p :: rest, (uLoc, uFn, isFid, isExt, bRev) =>
    let acc' := match p with
      | .upstream loc fn? => (some loc, fn?.orElse (fun () => some name), isFid, isExt, bRev)
      | .fidelity => (uLoc, uFn, true, isExt, bRev)
      | .extension => (uLoc, uFn, isFid, true, bRev)
      | .bounded r => (uLoc, uFn, isFid, isExt, r :: bRev)
    foldFnPragmas name rest acc'

private def parseFnDeclOrDef : ParserM (List Decl) := do
  let (isStatic, isInline, isExtern, isConst0) ← parserLoop (fun (isS, isI, isE, isC) => do
    if ← matchKw "static" then pure (some (true, isI, isE, isC))
    else if ← matchKw "inline" then pure (some (isS, true, isE, isC))
    else if ← matchKw "__inline__" then pure (some (isS, true, isE, isC))
    else if ← matchKw "extern" then pure (some (isS, isI, true, isC))
    else if ← matchKw "const" then pure (some (isS, isI, isE, true))
    else if ← matchKw "volatile" then pure (some (isS, isI, isE, isC))
    else pure none) (false, false, false, false)
  let (retTy, name, sawPtr, ptrConst, isConst) ←
    if (← peekTok).kind == .sym "(" then
      expectSym "("
      let t0 ← parseType
      let tsRev ← parserLoop (fun accRev => do
        if ← matchSym "," then pure (some ((← parseType) :: accRev))
        else pure none) [t0]
      expectSym ")"
      let nm ← expectIdent
      pure (C0Type.tuple tsRev.reverse, nm, false, false, isConst0)
    else
      let base ← parseBaseType
      let isC1 ← if ← matchKw "const" then pure true else pure isConst0
      skipQualifiers
      let (declTy, nm?, sPtr, pConst) ← parseDeclaratorFull base true true
      let nm ← match nm? with
        | some s => pure s
        | none => failAt "expected declaration name"
      pure (declTy, nm, sPtr, pConst, isC1)
  if name.startsWith callTableCalleePrefix then
    failAt s!"reserved identifier prefix '{name}'"
  if (← peekTok).kind == .sym "[" then
    let arrConst := if sawPtr then ptrConst else isConst
    return ← parseConstTableTail isExtern isInline isStatic arrConst retTy name
  let isTopConst := if sawPtr then ptrConst else isConst
  let nextKind := (← peekTok).kind
  if nextKind == .sym "=" && isTopConst && !isExtern && !isInline then
    let _ ← nextTok
    let init ← parseConstInitVal
    expectSym ";"
    return [.constStruct { ty := retTy, name, init, isGlobal := !isStatic }]
  if nextKind == .sym "=" || nextKind == .sym ";" || nextKind == .sym "," then
    failAt (s!"top-level global variable '{name}' is unsupported in C0 " ++
      "(pass explicit state pointer for single-instance/re-entrant ownership; " ++
      "for constants use enum/#define, static const tbl[N], or c0_rodata_blob!)")
  let params ← parseParams
  if ← matchSym ";" then
    pure [.fnDecl { retTy, name, params }]
  else
    let pragmas := (← get).pendingPragmas
    modify fun st => {
      st with
      pendingPragmas := []
      curLoopIdx := 0
      loopBounds := []
      pendingLoopBound := none
    }
    let namedParams ← params.mapM fun (t, nm?) => do
      match nm? with
      | some nm => pure (t, nm)
      | none => failAt s!"function '{name}' definition requires named parameters"
    let body ← parseBlockStmts
    let stAfter ← get
    let (upstreamLoc, upstreamFn, isFidelity, isExtension, bRev0) :=
      foldFnPragmas name pragmas (none, none, false, false, [])
    let bRev := match stAfter.pendingLoopBound with
      | some pendingR => pendingR :: bRev0
      | none => bRev0
    pure [.fnDef {
      isStatic, isInline, retTy, name, params := namedParams, body
      upstreamLoc, upstreamFn, isFidelity, isExtension
      boundedReasons := bRev.reverse
      boundedLoops := stAfter.loopBounds
    }]

private def parseTopDecl : ParserM (List Decl) := do
  let tok ← peekTok
  match tok.kind with
  | .pragma p =>
    let _ ← nextTok
    modify fun st => { st with pendingPragmas := st.pendingPragmas ++ [p] }
    pure [.pragma p]
  | .kw s =>
    if s == "call_table" then parseCallTableDecl
    else if s == "_Static_assert" || s == "static_assert" then
      let _ ← nextTok
      let (cond, msg) ← parseStaticAssertArgs
      pure [.staticAssert cond msg]
    else if s == "typedef" then
      let _ ← nextTok
      let cur ← peekTok
      if (cur.kind == .kw "struct" || cur.kind == .kw "union") &&
         ((← peekTok 1).kind == .sym "{" || (← peekTok 2).kind == .sym "{") then
        let isUnion := cur.kind == .kw "union"
        let _ ← nextTok
        let tag? ← match (← peekTok).kind with
          | .ident t => let _ ← nextTok; pure (some t)
          | _ => pure none
        let fields ← parseFieldBlock
        let aliasName ← expectIdent
        expectSym ";"
        modify fun st => { st with typedefs := st.typedefs.insert aliasName }
        match tag? with
        | some tag =>
          if isUnion then modify fun st => { st with unions := st.unions.insert tag }
          else modify fun st => { st with structs := st.structs.insert tag }
          let refTy := if isUnion then C0Type.unionRef tag else C0Type.structRef tag
          pure [.structDef { name := tag, isUnion, fields }, .typedef aliasName refTy]
        | none =>
          pure [.typedef aliasName (.anonAggregate isUnion fields)]
      else if cur.kind == .kw "enum" &&
          ((← peekTok 1).kind == .sym "{" ||
           (((← peekTok 1).kind matches .ident _) && (← peekTok 2).kind == .sym "{")) then
        let _ ← nextTok
        let tag? ← match (← peekTok).kind with
          | .ident t => let _ ← nextTok; pure (some t)
          | _ => pure none
        let items ← parseEnumBlock
        let aliasName ← expectIdent
        expectSym ";"
        modify fun st => {
          st with
          typedefs := st.typedefs.insert aliasName
          enums := match tag? with | some tag => st.enums.insert tag | none => st.enums
        }
        pure [.enumConsts items, .typedef aliasName .i32]
      else
        let base ← parseBaseType
        let (ty, nm?, _, _) ← parseDeclaratorFull base true false
        let aliasName ← match nm? with
          | some nm => pure nm
          | none => failAt "expected typedef name"
        expectSym ";"
        modify fun st => { st with typedefs := st.typedefs.insert aliasName }
        match ty with
        | .structRef sn => modify fun st => { st with structs := st.structs.insert sn }
        | .unionRef un => modify fun st => { st with unions := st.unions.insert un }
        | _ => pure ()
        pure [.typedef aliasName ty]
    else if s == "struct" || s == "union" then
      let saved ← get
      let isStructDef :=
        ((← peekTok 1).kind matches .ident _) &&
        ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";")
      if isStructDef then
        let isUnion := s == "union"
        let _ ← nextTok
        let name ← expectIdent
        if ← matchSym ";" then
          if isUnion then modify fun st => { st with unions := st.unions.insert name }
          else modify fun st => { st with structs := st.structs.insert name }
          pure []
        else
          let fields ← parseFieldBlock
          expectSym ";"
          if isUnion then modify fun st => { st with unions := st.unions.insert name }
          else modify fun st => { st with structs := st.structs.insert name }
          pure [.structDef { name, isUnion, fields }]
      else
        set saved
        parseFnDeclOrDef
    else if s == "enum" then
      let isEnumDef :=
        ((← peekTok 1).kind == .sym "{") ||
        (((← peekTok 1).kind matches .ident _) &&
         ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";"))
      if isEnumDef then
        let _ ← nextTok
        if let .ident tag := (← peekTok).kind then
          let _ ← nextTok
          modify fun st => { st with enums := st.enums.insert tag }
        if ← matchSym ";" then pure []
        else
          let items ← parseEnumBlock
          expectSym ";"
          pure [.enumConsts items]
      else parseFnDeclOrDef
    else parseFnDeclOrDef
  | _ => parseFnDeclOrDef

/-- Parse a C0 `.c`/`.h` source string into a `TranslationUnit`. -/
public def parseC0 (src : String) (headers : Std.HashMap String String := {}) :
    Except String TranslationUnit := do
  let toks ← tokenize src headers
  let initState : ParseState := {
    toks := toks
    pos := 0
    typedefs := defaultTypedefs
    structs := {}
    unions := {}
    consts := {}
    pendingPragmas := []
    pendingLoopBound := none
    curLoopIdx := 0
    loopBounds := []
  }
  let parseAll : ParserM (List Decl) := do
    let declsRev ← parserLoop (fun accRev => do
      if (← peekTok).kind == .eof then pure none
      else
        let ds ← parseTopDecl
        let inlineItems := (← get).inlineEnumConsts
        let acc1 ← if !inlineItems.isEmpty then
          modify fun st => { st with inlineEnumConsts := [] }
          pure (Decl.enumConsts inlineItems :: accRev)
        else pure accRev
        pure (some (ds.reverse ++ acc1))) ([] : List Decl)
    pure declsRev.reverse
  let (decls, finalSt) ← parseAll.run initState
  pure { decls, callTables := finalSt.callTables }

/-- Parse a single expression from preprocessed tokens (`c0_export_consts!` helper), requiring
all tokens up to `.eof` to be consumed. -/
public def parseConstExprToks (toks : Array Tok) (consts : Std.HashMap String Int := {})
    (extraTypedefs : List String := []) (structs : List String := [])
    (unions : List String := []) : Except String Expr := do
  let initState : ParseState := {
    toks := toks.push { kind := TokKind.eof, line := 0 }
    pos := 0
    typedefs := extraTypedefs.foldl (fun acc s => acc.insert s) defaultTypedefs
    structs := Std.HashSet.ofList structs
    unions := Std.HashSet.ofList unions
    consts
  }
  let (e, _) ← (do
    let expr ← parseExpr
    let rest ← peekTok
    if rest.kind != TokKind.eof then
      failAt s!"unexpected trailing token {tokDesc rest.kind}"
    pure expr).run initState
  pure e

end LeanQbe.T.Frontend.C0
