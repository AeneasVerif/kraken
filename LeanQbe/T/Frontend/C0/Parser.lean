module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Lexer
public import Std.Data.HashMap
import Std.Data.HashSet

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

public section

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

/-! ## Type Parsing -/

private def isQualifier : TokKind → Bool
  | .kw "const" | .kw "volatile" => true
  | _ => false

private partial def skipQualifiers : ParserM Unit := do
  let tok ← peekTok
  if isQualifier tok.kind then
    let _ ← nextTok
    skipQualifiers

private def builtinTypeMap (s : String) : Option C0Type :=
  match s with
  | "void" => some .void
  | "bool" | "_Bool" => some .bool
  | "u8" | "uint8_t" => some C0Type.u8
  | "u16" | "uint16_t" => some C0Type.u16
  | "u32" | "uint32_t" | "ref" => some C0Type.u32
  | "u64" | "uint64_t" | "size_t" | "uintptr_t" => some C0Type.u64
  | "i8" | "int8_t" => some C0Type.i8
  | "i16" | "int16_t" => some C0Type.i16
  | "i32" | "int32_t" => some C0Type.i32
  | "i64" | "int64_t" | "intptr_t" | "ptrdiff_t" => some C0Type.i64
  | "f64" | "double" => some .f64
  | "v4f64" => some .v4f64
  | "v8f64" => some .v8f64
  | _ => none

private def isTypeStart : ParserM Bool := do
  let saved ← get
  skipQualifiers
  let tok ← peekTok
  set saved
  match tok.kind with
  | .kw "void" | .kw "bool" | .kw "_Bool" | .kw "char" | .kw "short" | .kw "int"
  | .kw "long" | .kw "signed" | .kw "unsigned" | .kw "double" | .kw "f64"
  | .kw "v4f64" | .kw "v8f64"
  | .kw "u8" | .kw "u16" | .kw "u32" | .kw "u64"
  | .kw "i8" | .kw "i16" | .kw "i32" | .kw "i64" | .kw "ref"
  | .kw "struct" | .kw "union" | .kw "enum" => pure true
  | .ident "C0_RET2" | .ident "C0_RET3" | .ident "C0_RET4" => pure true
  | .ident s =>
    let st ← get
    pure ((builtinTypeMap s).isSome || st.typedefs.contains s)
  | _ => pure false

private def c0RetArity? : TokKind → Option Nat
  | .ident "C0_RET2" => some 2
  | .ident "C0_RET3" => some 3
  | .ident "C0_RET4" => some 4
  | _ => none

private def c0TupArity? : TokKind → Option Nat
  | .ident "C0_TUP2" => some 2
  | .ident "C0_TUP3" => some 3
  | .ident "C0_TUP4" => some 4
  | _ => none

private def c0TieArity? : TokKind → Option Nat
  | .ident "C0_TIE2" => some 2
  | .ident "C0_TIE3" => some 3
  | .ident "C0_TIE4" => some 4
  | _ => none

private partial def evalConstIntExpr (consts : Std.HashMap String Int) : Expr → Except String Int :=
  evalConstIntWith consts.get? fun _ => throw "expected integer constant expression"

mutual
  private partial def parseStaticAssertArgs : ParserM (Expr × String) := do
    expectSym "("
    let cond ← parseExpr
    let mut msg := "static assertion failed"
    if ← matchSym "," then
      let msgTok ← nextTok
      match msgTok.kind with
      | .strLit s => msg := s
      | _ => failAt s!"expected string literal in _Static_assert, got {tokDesc msgTok.kind}"
    expectSym ")"
    expectSym ";"
    pure (cond, msg)

  private partial def parseEnumBlock : ParserM (List (String × Int)) := do
    expectSym "{"
    let mut nextVal : Int := 0
    let mut items : List (String × Int) := []
    while !(← matchSym "}") do
      let nm ← expectIdent
      if ← matchSym "=" then
        let e ← parseExpr
        let csts := (← get).consts
        nextVal ← liftExceptAt (evalConstIntExpr csts e)
      items := items ++ [(nm, nextVal)]
      modify fun st => { st with consts := st.consts.insert nm nextVal }
      nextVal := nextVal + 1
      if !(← matchSym ",") then
        expectSym "}"
        break
    pure items

  private partial def parseBaseType : ParserM C0Type := do
    skipQualifiers
    let tok ← peekTok
    if let some arity := c0RetArity? tok.kind then
      let _ ← nextTok
      expectSym "("
      let mut ts : List C0Type := []
      for i in [:arity] do
        if i > 0 then expectSym ","
        ts := ts ++ [← parseType]
      expectSym ")"
      return .tuple ts
    match tok.kind with
    | .kw "enum" =>
      let _ ← nextTok
      let next ← peekTok
      match next.kind with
      | .sym "{" =>
        let items ← parseEnumBlock
        modify fun st => { st with inlineEnumConsts := st.inlineEnumConsts ++ items }
        pure .i32
      | .ident name =>
        let _ ← nextTok
        if (← peekTok).kind == .sym "{" then
          let items ← parseEnumBlock
          modify fun st => {
            st with
            enums := st.enums.insert name
            inlineEnumConsts := st.inlineEnumConsts ++ items
          }
        pure .i32
      | _ => failAt s!"expected enum name or '\{', got {tokDesc next.kind}"
    | .kw "struct" | .kw "union" =>
      let isUnion := tok.kind == .kw "union"
      let _ ← nextTok
      let next ← peekTok
      match next.kind with
      | .sym "{" =>
        let fields ← parseFieldBlock
        pure (.anonAggregate isUnion fields)
      | .ident name =>
        let _ ← nextTok
        if (← peekTok).kind == .sym "{" then
          let fields ← parseFieldBlock
          if isUnion then
            modify fun st => { st with unions := st.unions.insert name }
          else
            modify fun st => { st with structs := st.structs.insert name }
          -- Note: inline struct/union definition
          pure (.anonAggregate isUnion fields)
        else
          pure (if isUnion then .unionRef name else .structRef name)
      | _ => failAt s!"expected struct/union name or '\{', got {tokDesc next.kind}"
    | .kw "signed" | .kw "unsigned" | .kw "char" | .kw "short" | .kw "int" | .kw "long" =>
      let mut isUnsigned := false
      let mut isSigned := false
      let mut hasChar := false
      let mut hasShort := false
      let mut longCount : Nat := 0
      let mut hasInt := false
      let mut keepGoing := true
      while keepGoing do
        let t ← peekTok
        match t.kind with
        | .kw "unsigned" => isUnsigned := true; let _ ← nextTok
        | .kw "signed" => isSigned := true; let _ ← nextTok
        | .kw "char" => hasChar := true; let _ ← nextTok
        | .kw "short" => hasShort := true; let _ ← nextTok
        | .kw "long" => longCount := longCount + 1; let _ ← nextTok
        | .kw "int" => hasInt := true; let _ ← nextTok
        | _ => keepGoing := false
        skipQualifiers
      let signed := !isUnsigned
      let _ := (isSigned, hasInt)
      if hasChar then pure (.int signed 8)
      else if hasShort then pure (.int signed 16)
      else if longCount >= 1 then pure (.int signed 64)
      else pure (.int signed 32)
    | .kw s =>
      if let some ty := builtinTypeMap s then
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

  private partial def parsePtrStarsWithConst (base : C0Type) :
      ParserM (C0Type × Bool × Bool) := do
    let mut ty := base
    let mut sawPtr := false
    let mut topConst := false
    while true do
      skipQualifiers
      if ← matchSym "*" then
        ty := .ptr ty
        sawPtr := true
        topConst := false
        while true do
          if ← matchKw "const" then topConst := true
          else if ← matchKw "volatile" then pure ()
          else break
      else break
    pure (ty, sawPtr, topConst)

  private partial def parsePtrStars (base : C0Type) : ParserM C0Type := do
    let (ty, _, _) ← parsePtrStarsWithConst base
    pure ty

  private partial def isFnPtrLParen : ParserM Bool := do
    if (← peekTok).kind != .sym "(" then
      return false
    let mut off : Nat := 1
    while isQualifier (← peekTok off).kind do
      off := off + 1
    pure ((← peekTok off).kind == .sym "*")

  private partial def parseFnPtrParams : ParserM (List C0Type) := do
    expectSym "("
    if ← matchSym ")" then
      pure []
    else if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
      let _ ← nextTok; let _ ← nextTok
      pure []
    else
      let mut ps : List C0Type := []
      let mut more := true
      while more do
        let pBase ← parseBaseType
        let (pTy, _, _, _) ← parseDeclaratorFull pBase true false
        ps := ps ++ [pTy]
        more ← matchSym ","
      expectSym ")"
      pure ps

  private partial def parseDeclaratorFull (base : C0Type) (allowName : Bool)
      (allowArrayDims : Bool) : ParserM (C0Type × Option String × Bool × Bool) := do
    let (ty0, sawOuterPtr, outerPtrConst) ← parsePtrStarsWithConst base
    if ← isFnPtrLParen then
      expectSym "("
      let mut stars : Nat := 0
      let mut innerConst := false
      while true do
        skipQualifiers
        if ← matchSym "*" then
          stars := stars + 1
          innerConst := false
          while true do
            if ← matchKw "const" then innerConst := true
            else if ← matchKw "volatile" then pure ()
            else break
        else break
      if stars == 0 then
        failAt "expected '*' in function pointer declarator"
      let mut nm? : Option String := none
      if allowName then
        if let .ident s := (← peekTok).kind then
          let _ ← nextTok
          nm? := some s
      let mut dims : List (Option Nat) := []
      if allowArrayDims then
        while ← matchSym "[" do
          if ← matchSym "]" then
            dims := dims ++ [none]
          else
            let lenExpr ← parseExpr
            expectSym "]"
            let csts := (← get).consts
            let len ← match evalConstIntExpr csts lenExpr with
              | .ok v => if v < 0 then failAt "negative array length" else pure v.toNat
              | .error e => failAt e
            dims := dims ++ [some len]
      expectSym ")"
      let paramTys ← parseFnPtrParams
      let mut resTy : C0Type := .fnPtr ty0 paramTys
      for _ in [:(stars - 1)] do
        resTy := .ptr resTy
      resTy := dims.foldr (fun d acc => .array acc d) resTy
      pure (resTy, nm?, true, innerConst)
    else
      let mut nm? : Option String := none
      if allowName then
        if let .ident s := (← peekTok).kind then
          let _ ← nextTok
          nm? := some s
      pure (ty0, nm?, sawOuterPtr, outerPtrConst)

  private partial def parseType : ParserM C0Type := do
    let base ← parseBaseType
    let (ty, _, _, _) ← parseDeclaratorFull base false false
    pure ty

  private partial def parseFieldBlock : ParserM (List FieldDecl) := do
    expectSym "{"
    let mut fields : List FieldDecl := []
    while !(← matchSym "}") do
      let tok ← peekTok
      if tok.kind == .kw "_Static_assert" || tok.kind == .kw "static_assert" then
        let _ ← nextTok
        let _ ← parseStaticAssertArgs
        continue
      let base ← parseBaseType
      -- Support comma-separated fields like `u32 a, b;`
      let mut more := true
      while more do
        let (ty0, fname, _, _) ← parseDeclaratorFull base true true
        let mut bw : Option Nat := none
        let mut fty := ty0
        if ← matchSym ":" then
          let wExpr ← parseExpr
          let csts := (← get).consts
          let w ← liftExceptAt (evalConstIntExpr csts wExpr)
          if w < 0 then
            failAt s!"negative bitfield width {w}"
          bw := some w.toNat
        else
          let mut dims : List (Option Nat) := []
          while ← matchSym "[" do
            if ← matchSym "]" then
              dims := dims ++ [none]
            else
              let lenExpr ← parseExpr
              expectSym "]"
              let csts := (← get).consts
              let len ← match evalConstIntExpr csts lenExpr with
                | .ok v => if v < 0 then failAt "negative array length" else pure v.toNat
                | .error e => failAt e
              dims := dims ++ [some len]
          fty := dims.foldr (fun d acc => .array acc d) fty
        fields := fields ++ [{ name := fname, ty := fty, bitWidth := bw }]
        more ← matchSym ","
      expectSym ";"
    pure fields

  private partial def parsePrimary : ParserM Expr := do
    let tok ← peekTok
    match tok.kind with
    | .kw "true" => let _ ← nextTok; pure (.boolLit true)
    | .kw "false" => let _ ← nextTok; pure (.boolLit false)
    | .kw "NULL" => let _ ← nextTok; pure .null
    | .intLit v suf isDec => let _ ← nextTok; pure (.intLit v suf isDec)
    | .floatLit bits => let _ ← nextTok; pure (.floatLit bits)
    | .ident s => let _ ← nextTok; pure (.var s)
    | .sym "(" =>
      let _ ← nextTok
      let e ← parseExpr
      expectSym ")"
      pure e
    | _ => failAt s!"expected expression, got {tokDesc tok.kind}"

  private partial def parsePostfix : ParserM Expr := do
    let mut e ← parsePrimary
    while true do
      let tok ← peekTok
      match tok.kind with
      | .sym "[" =>
        let _ ← nextTok
        let idx ← parseExpr
        expectSym "]"
        e := .index e idx
      | .sym "." =>
        let _ ← nextTok
        let fld ← expectIdent
        e := .field e fld
      | .sym "->" =>
        let _ ← nextTok
        let fld ← expectIdent
        e := .arrow e fld
      | .sym "(" =>
        let args ← parseCallArgs
        match e with
        | .var fn => e := .call fn args
        | .index (.var tbl) idx =>
          if (← get).callTables.any (·.name == tbl) then
            e := Expr.callTable tbl idx args
          else
            e := .callInd (.index (.var tbl) idx) args
        | _ => e := .callInd e args
      | _ => break
    pure e

  private partial def parseUnary : ParserM Expr := do
    let tok ← peekTok
    match tok.kind with
    | .sym "-" => let _ ← nextTok; pure (.unary .neg (← parseCast))
    | .sym "+" => let _ ← nextTok; pure (.unary .pos (← parseCast))
    | .sym "~" => let _ ← nextTok; pure (.unary .bitnot (← parseCast))
    | .sym "!" => let _ ← nextTok; pure (.unary .lognot (← parseCast))
    | .sym "*" => let _ ← nextTok; pure (.unary .deref (← parseCast))
    | .sym "&" => let _ ← nextTok; pure (.unary .addrOf (← parseCast))
    | .kw "sizeof" =>
      let _ ← nextTok
      if (← peekTok).kind == .sym "(" then
        let tyOpt ← tryBacktrack do
          expectSym "("
          unless ← isTypeStart do failAt "not a type"
          let ty ← parseType
          expectSym ")"
          pure ty
        match tyOpt with
        | some ty => pure (.sizeofTy ty)
        | none =>
          expectSym "("
          let e ← parseExpr
          expectSym ")"
          pure (.sizeofExpr e)
      else
        pure (.sizeofExpr (← parseUnary))
    | .kw "offsetof" | .kw "__builtin_offsetof" =>
      let _ ← nextTok
      expectSym "("
      let ty ← parseType
      expectSym ","
      let mut fld ← expectIdent
      while ← matchSym "." do
        let sub ← expectIdent
        fld := fld ++ "." ++ sub
      expectSym ")"
      pure (.offsetof ty fld)
    | _ => parsePostfix

  private partial def parseCast : ParserM Expr := do
    if (← peekTok).kind == .sym "(" then
      let castOpt ← tryBacktrack do
        expectSym "("
        unless ← isTypeStart do failAt "not a type"
        let ty ← parseType
        expectSym ")"
        let e ← parseCast
        pure (Expr.cast ty e)
      if let some ce := castOpt then
        return ce
    parseUnary

  private partial def parseMul : ParserM Expr := do
    let mut e ← parseCast
    while true do
      if ← matchSym "*" then e := .binary .mul e (← parseCast)
      else if ← matchSym "/" then e := .binary .div e (← parseCast)
      else if ← matchSym "%" then e := .binary .mod e (← parseCast)
      else break
    pure e

  private partial def parseAdd : ParserM Expr := do
    let mut e ← parseMul
    while true do
      if ← matchSym "+" then e := .binary .add e (← parseMul)
      else if ← matchSym "-" then e := .binary .sub e (← parseMul)
      else break
    pure e

  private partial def parseShift : ParserM Expr := do
    let mut e ← parseAdd
    while true do
      if ← matchSym "<<" then e := .binary .shl e (← parseAdd)
      else if ← matchSym ">>" then e := .binary .shr e (← parseAdd)
      else break
    pure e

  private partial def parseRel : ParserM Expr := do
    let mut e ← parseShift
    while true do
      if ← matchSym "<" then e := .binary .lt e (← parseShift)
      else if ← matchSym "<=" then e := .binary .le e (← parseShift)
      else if ← matchSym ">" then e := .binary .gt e (← parseShift)
      else if ← matchSym ">=" then e := .binary .ge e (← parseShift)
      else break
    pure e

  private partial def parseEq : ParserM Expr := do
    let mut e ← parseRel
    while true do
      if ← matchSym "==" then e := .binary .eq e (← parseRel)
      else if ← matchSym "!=" then e := .binary .ne e (← parseRel)
      else break
    pure e

  private partial def parseBitAnd : ParserM Expr := do
    let mut e ← parseEq
    while ← matchSym "&" do
      e := .binary .bitand e (← parseEq)
    pure e

  private partial def parseBitXor : ParserM Expr := do
    let mut e ← parseBitAnd
    while ← matchSym "^" do
      e := .binary .bitxor e (← parseBitAnd)
    pure e

  private partial def parseBitOr : ParserM Expr := do
    let mut e ← parseBitXor
    while ← matchSym "|" do
      e := .binary .bitor e (← parseBitXor)
    pure e

  private partial def parseLogAnd : ParserM Expr := do
    let mut e ← parseBitOr
    while ← matchSym "&&" do
      e := .binary .logand e (← parseBitOr)
    pure e

  private partial def parseLogOr : ParserM Expr := do
    let mut e ← parseLogAnd
    while ← matchSym "||" do
      e := .binary .logor e (← parseLogAnd)
    pure e

  private partial def parseTernary : ParserM Expr := do
    let c ← parseLogOr
    if ← matchSym "?" then
      let t ← parseExpr
      expectSym ":"
      let e ← parseTernary
      pure (.ternary c t e)
    else
      pure c

  private partial def parseCallArgs : ParserM (List Expr) := do
    expectSym "("
    let mut args : List Expr := []
    if !(← matchSym ")") then
      args := args ++ [← parseExpr]
      while ← matchSym "," do
        args := args ++ [← parseExpr]
      expectSym ")"
    pure args

  private partial def parseExpr : ParserM Expr :=
    parseTernary
end

/-! ## Statements -/

private def exprToLVal : Expr → Except String LVal
  | .var x => pure (.var x)
  | .unary .deref p => pure (.deref p)
  | .arrow p f => pure (.arrow p f)
  | .index a i => pure (.index a i)
  | .field base f => do pure (.dot (← exprToLVal base) f)
  | e => throw s!"expression is not an assignable lvalue: {repr e}"

private partial def exprHasCall : Expr → Bool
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

private def desugarChainedAssign (lvs : List LVal) (rhs : Expr) : Except String Stmt := do
  match lvs with
  | [] => pure .empty
  | [lv] => pure (.assign lv none rhs)
  | _ =>
    let rev := lvs.reverse
    for lv in rev.dropLast do
      if lvalHasCall lv then
        throw "function call inside chained assignment target is not supported"
    let s0 := Stmt.assign rev.head! none rhs
    let mut acc := [s0]
    let mut prev := rev.head!
    for lv in rev.tail! do
      acc := acc ++ [.assign lv none (lvalToExpr prev)]
      prev := lv
    pure (.block acc)

private partial def desugarVoidExpr : Expr → ParserM Stmt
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
    | .sym "=" => some none
    | .sym "+=" => some (some .add)
    | .sym "-=" => some (some .sub)
    | .sym "*=" => some (some .mul)
    | .sym "/=" => some (some .div)
    | .sym "%=" => some (some .mod)
    | .sym "&=" => some (some .bitand)
    | .sym "|=" => some (some .bitor)
    | .sym "^=" => some (some .bitxor)
    | .sym "<<=" => some (some .shl)
    | .sym ">>=" => some (some .shr)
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
  let mut dims : List (Option Nat) := []
  while ← matchSym "[" do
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
    dims := dims ++ [some len]
  pure (dims.foldr (fun d acc => .array acc d) baseTy)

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
        let mut lvs := [lv]
        while true do
          let nextLvOpt ← tryBacktrack do
            let e' ← parseUnary
            let lv' ← liftExceptAt (exprToLVal e')
            expectSym "="
            pure lv'
          match nextLvOpt with
          | some nextLv => lvs := lvs ++ [nextLv]
          | none => break
        let rhs ← parseExpr
        liftExceptAt (desugarChainedAssign lvs rhs)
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
  let mut stmts : List Stmt := []
  let mut more := true
  while more do
    let (ty0, nm?, _, _) ← parseDeclaratorFull base true true
    let name ← match nm? with
      | some s => pure s
      | none => failAt "expected variable name"
    if name.startsWith callTableCalleePrefix then
      failAt s!"reserved identifier prefix '{name}'"
    let ty ← parseLocalArrayDims name ty0
    stmts := stmts ++ [.decl ty name (← parseInitVal)]
    more ← matchSym ","
  pure stmts

private def parseActionList (allowDecl : Bool := false) : ParserM Stmt := do
  if allowDecl && (← isTypeStart) then
    let decls ← parseLocalDeclStmts
    match decls with
    | [s] => return s
    | ss => return .block ss
  let s0 ← parseSimpleAction
  let mut stmts := [s0]
  while ← matchSym "," do
    if ← isTypeStart then
      failAt "type declaration is not allowed after ',' in statement action list"
    stmts := stmts ++ [← parseSimpleAction]
  match stmts with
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

mutual
  private partial def parseBlockStmts : ParserM (List Stmt) := do
    expectSym "{"
    let mut acc : List Stmt := []
    while !(← matchSym "}") do
      acc := acc ++ (← parseStmtListItem)
    pure acc

  private partial def parseStmtListItem : ParserM (List Stmt) := do
    if ← isTypeStart then
      parseLocalDecls
    else
      pure [← parseStmt]

  private partial def parseStmt : ParserM Stmt := do
    let tok ← peekTok
    match tok.kind with
    | .pragma p =>
      let _ ← nextTok
      match p with
      | .bounded reason =>
        modify fun st => { st with pendingLoopBound := some reason }
        pure .empty
      | _ => pure .empty
    | .sym ";" => let _ ← nextTok; pure .empty
    | .sym "{" => pure (.block (← parseBlockStmts))
    | .kw "if" =>
      let _ ← nextTok
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      let thn ← parseStmt
      let els ← if ← matchKw "else" then some <$> parseStmt else pure none
      pure (.ifStmt cond thn els)
    | .kw "while" =>
      let _ ← nextTok
      consumePendingLoopBound
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      let body ← parseStmt
      pure (.whileStmt cond body)
    | .kw "do" =>
      let _ ← nextTok
      consumePendingLoopBound
      let body ← parseStmt
      if !(← matchKw "while") then
        failAt s!"expected 'while' after do body, got {tokDesc (← peekTok).kind}"
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.doWhileStmt body cond)
    | .kw "for" =>
      let _ ← nextTok
      consumePendingLoopBound
      expectSym "("
      let init? ←
        if ← matchSym ";" then pure none
        else
          let s ← parseActionList (allowDecl := true)
          expectSym ";"
          pure (some s)
      let cond? ←
        if ← matchSym ";" then pure none
        else
          let c ← parseExpr
          expectSym ";"
          pure (some c)
      let step? ←
        if ← matchSym ")" then pure none
        else
          if ← isTypeStart then
            failAt "declaration is not allowed in 'for' step"
          let s ← parseActionList
          expectSym ")"
          pure (some s)
      let body ← parseStmt
      pure (.forStmt init? cond? step? body)
    | .kw "switch" =>
      let _ ← nextTok
      expectSym "("
      let scrut ← parseExpr
      expectSym ")"
      expectSym "{"
      let mut arms : List SwitchArm := []
      while !(← matchSym "}") do
        let mut vals : List Int := []
        let mut hasDef := false
        let mut anyLbl := false
        while true do
          if ← matchKw "case" then
            anyLbl := true
            let csts := (← get).consts
            let v ← liftExceptAt (evalConstIntExpr csts (← parseExpr))
            expectSym ":"
            vals := vals ++ [v]
          else if ← matchKw "default" then
            if hasDef then
              failAt "duplicate 'default' label in switch"
            anyLbl := true
            expectSym ":"
            hasDef := true
          else break
        unless anyLbl do
          failAt s!"expected 'case' or 'default' in switch, got {tokDesc (← peekTok).kind}"
        let mut body : List Stmt := []
        while (← peekTok).kind != .sym "}" && (← peekTok).kind != .kw "case" &&
            (← peekTok).kind != .kw "default" do
          if ← matchKw "fallthrough" then
            expectSym ";"
          else
            body := body ++ (← parseStmtListItem)
        arms := arms ++ [{ vals, hasDefault := hasDef, body }]
      pure (.switchStmt scrut arms)
    | .kw "break" => let _ ← nextTok; expectSym ";"; pure .breakStmt
    | .kw "continue" => let _ ← nextTok; expectSym ";"; pure .continueStmt
    | .kw "goto" =>
      let _ ← nextTok
      let lbl ← expectIdent
      expectSym ";"
      pure (.gotoStmt lbl)
    | .kw "return" =>
      let _ ← nextTok
      if ← matchSym ";" then
        pure (.retStmt [])
      else if let some arity := c0TupArity? (← peekTok).kind then
        let _ ← nextTok
        expectSym "("
        let _ ← parseType
        let mut es : List Expr := []
        for _ in [:arity] do
          expectSym ","
          es := es ++ [← parseExpr]
        expectSym ")"
        expectSym ";"
        pure (.retStmt es)
      else
        let tupOpt ← tryBacktrack do
          expectSym "("
          let e0 ← parseExpr
          expectSym ","
          let mut es := [e0, ← parseExpr]
          while ← matchSym "," do
            es := es ++ [← parseExpr]
          expectSym ")"
          expectSym ";"
          pure es
        match tupOpt with
        | some es => pure (.retStmt es)
        | none =>
          let e ← parseExpr
          expectSym ";"
          pure (.retStmt [e])
    | .ident "c0_assume" =>
      let _ ← nextTok
      expectSym "("
      let c ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.assumeStmt c)
    | .ident "check" =>
      let line := tok.line
      let _ ← nextTok
      expectSym "("
      let c ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.checkStmt c line)
    | .ident "assert" =>
      let line := tok.line
      let _ ← nextTok
      expectSym "("
      let c ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.assertStmt c line)
    | .kw "static" =>
      failAt ("function-local 'static' variables are unsupported in C0 " ++
        "(pass explicit state pointer for single-instance/re-entrant ownership)")
    | .kw "extern" =>
      failAt "block-scoped 'extern' declarations are unsupported in C0"
    | .kw "_Static_assert" | .kw "static_assert" =>
      let _ ← nextTok
      let (cond, msg) ← parseStaticAssertArgs
      pure (.staticAssertStmt cond msg)
    | .ident "C0_TIE2" | .ident "C0_TIE3" | .ident "C0_TIE4" =>
      let arity := (c0TieArity? tok.kind).getD 2
      let _ ← nextTok
      expectSym "("
      let mut tgts : List CallTarget := []
      for _ in [:arity] do
        tgts := tgts ++ [← parseCallTarget]
        expectSym ","
      let stmt ← parseTieCallStmt tgts
      expectSym ")"
      expectSym ";"
      pure stmt
    | .ident lbl =>
      if (← peekTok 1).kind == .sym ":" then
        let _ ← nextTok; let _ ← nextTok
        let s ← parseStmt
        pure (.labelStmt lbl s)
      else
        let s ← parseActionList
        expectSym ";"
        pure s
    | .sym "(" =>
      let tieOpt ← tryBacktrack do
        expectSym "("
        let t0 ← parseCallTarget
        expectSym ","
        let mut tgts := [t0, ← parseCallTarget]
        while ← matchSym "," do
          tgts := tgts ++ [← parseCallTarget]
        expectSym ")"
        expectSym "="
        let stmt ← parseTieCallStmt tgts
        expectSym ";"
        pure stmt
      match tieOpt with
      | some s => pure s
      | none =>
        let s ← parseActionList
        expectSym ";"
        pure s
    | _ =>
      let s ← parseActionList
      expectSym ";"
      pure s
end

/-! ## Top-Level Declarations -/

private def parseParams : ParserM (List (C0Type × Option String)) := do
  expectSym "("
  if ← matchSym ")" then
    pure []
  else if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
    let _ ← nextTok; let _ ← nextTok
    pure []
  else
    let mut ps : List (C0Type × Option String) := []
    let mut more := true
    while more do
      let base ← parseBaseType
      let (ty, nm?, _, _) ← parseDeclaratorFull base true false
      ps := ps ++ [(ty, nm?)]
      more ← matchSym ","
    expectSym ")"
    pure ps

private partial def parseConstInitVal : ParserM ConstInitVal := do
  if ← matchSym "{" then
    let mut items : List (Option String × ConstInitVal) := []
    if !(← matchSym "}") then
      while true do
        let desig? ←
          if ← matchSym "." then
            let fld ← expectIdent
            expectSym "="
            pure (some fld)
          else pure none
        let v ← parseConstInitVal
        items := items ++ [(desig?, v)]
        if ← matchSym "," then
          if ← matchSym "}" then break
        else
          expectSym "}"
          break
    pure (.brace items)
  else
    match (← peekTok).kind with
    | .strLit s =>
      let _ ← nextTok
      pure (.strLit s)
    | _ => pure (.expr (← parseExpr))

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
      if ← matchSym ")" then
        pure .void
      else if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
        let _ ← nextTok; let _ ← nextTok
        pure .void
      else
        let t0 ← parseType
        if ← matchSym "," then
          let mut ts := [t0, ← parseType]
          while ← matchSym "," do
            ts := ts ++ [← parseType]
          expectSym ")"
          pure (.tuple ts)
        else
          expectSym ")"
          pure t0
    else
      parseType
  expectSym "="
  expectSym "{"
  let mut targets : List String := []
  if !(← matchSym "}") then
    while true do
      targets := targets ++ [← expectIdent]
      if ← matchSym "," then
        if ← matchSym "}" then break
      else
        expectSym "}"
        break
  expectSym ";"
  let decl : CallTableDecl := { name, paramTys := params.map (·.1), retTy, targets }
  modify fun st => { st with callTables := st.callTables ++ [decl] }
  pure []

private def parseTopDecl : ParserM (List Decl) := do
  let tok ← peekTok
  match tok.kind with
  | .kw "call_table" => parseCallTableDecl
  | .pragma p =>
    let _ ← nextTok
    modify fun st => { st with pendingPragmas := st.pendingPragmas ++ [p] }
    pure [.pragma p]
  | .kw "_Static_assert" | .kw "static_assert" =>
    let _ ← nextTok
    let (cond, msg) ← parseStaticAssertArgs
    pure [.staticAssert cond msg]
  | .kw "typedef" =>
    let _ ← nextTok
    let cur ← peekTok
    if (cur.kind == .kw "struct" || cur.kind == .kw "union") &&
       ((← peekTok 1).kind == .sym "{" || (← peekTok 2).kind == .sym "{") then
      let isUnion := cur.kind == .kw "union"
      let _ ← nextTok
      let tag? ← match (← peekTok).kind with
        | .ident s => let _ ← nextTok; pure (some s)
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
        pure [ .structDef { name := tag, isUnion, fields }
             , .typedef aliasName refTy ]
      | none =>
        pure [.typedef aliasName (.anonAggregate isUnion fields)]
    else if cur.kind == .kw "enum" &&
        ((← peekTok 1).kind == .sym "{" ||
         (((← peekTok 1).kind matches .ident _) && (← peekTok 2).kind == .sym "{")) then
      let _ ← nextTok
      let tag? ← match (← peekTok).kind with
        | .ident s => let _ ← nextTok; pure (some s)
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
        | some s => pure s
        | none => failAt "expected typedef name"
      expectSym ";"
      modify fun st => { st with typedefs := st.typedefs.insert aliasName }
      match ty with
      | .structRef s => modify fun st => { st with structs := st.structs.insert s }
      | .unionRef u => modify fun st => { st with unions := st.unions.insert u }
      | _ => pure ()
      pure [.typedef aliasName ty]
  | .kw "struct" | .kw "union" =>
    -- Could be `struct foo { ... };` or `struct foo;` OR a function returning `struct foo *fn(...)`
    let saved ← get
    let isStructDef :=
      ((← peekTok 1).kind matches .ident _) &&
      ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";")
    if isStructDef then
      let isUnion := tok.kind == .kw "union"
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
  | .kw "enum" =>
    let isEnumDef :=
      ((← peekTok 1).kind == .sym "{") ||
      (((← peekTok 1).kind matches .ident _) &&
       ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";"))
    if isEnumDef then
      let _ ← nextTok
      if let .ident tag := (← peekTok).kind then
        let _ ← nextTok
        modify fun st => { st with enums := st.enums.insert tag }
      if ← matchSym ";" then
        pure []
      else
        let items ← parseEnumBlock
        expectSym ";"
        pure [.enumConsts items]
    else
      parseFnDeclOrDef
  | _ => parseFnDeclOrDef
where
  parseConstTableTail (isExtern isInline isStatic isConst : Bool) (elemTy : C0Type)
      (name : String) : ParserM (List Decl) := do
    if isExtern then
      failAt s!"C0 constant table '{name}' cannot be 'extern'"
    if isInline then
      failAt s!"unexpected 'inline' qualifier on array declaration '{name}'"
    if !isConst then
      failAt s!"mutable global array '{name}' unsupported; {
        ""}use 'static const' or c0_rodata_blob!"
    expectSym "["
    let lenExpr ←
      if ← matchSym "]" then
        pure none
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
      | _ =>
        failAt ("expected '{...}' initializer for constant table '" ++ name ++ "'")

  parseFnDeclOrDef : ParserM (List Decl) := do
    let mut isStatic := false
    let mut isInline := false
    let mut isExtern := false
    let mut isConst := false
    while true do
      if ← matchKw "static" then isStatic := true
      else if ← matchKw "inline" then isInline := true
      else if ← matchKw "__inline__" then isInline := true
      else if ← matchKw "extern" then isExtern := true
      else if ← matchKw "const" then isConst := true
      else if ← matchKw "volatile" then pure ()
      else break
    let (retTy, name, sawPtr, ptrConst) ←
      if (← peekTok).kind == .sym "(" then
        expectSym "("
        let t0 ← parseType
        let mut ts := [t0]
        while ← matchSym "," do
          ts := ts ++ [← parseType]
        expectSym ")"
        let nm ← expectIdent
        pure (C0Type.tuple ts, nm, false, false)
      else
        let base ← parseBaseType
        if ← matchKw "const" then isConst := true
        skipQualifiers
        let (declTy, nm?, sPtr, pConst) ← parseDeclaratorFull base true true
        let nm ← match nm? with
          | some s => pure s
          | none => failAt "expected declaration name"
        pure (declTy, nm, sPtr, pConst)
    if name.startsWith callTableCalleePrefix then
      failAt s!"reserved identifier prefix '{name}'"
    if (← peekTok).kind == .sym "[" then
      let arrConst := if sawPtr then ptrConst || isConst else isConst
      return ← parseConstTableTail isExtern isInline isStatic arrConst retTy name
    let isTopConst := match retTy with
      | .fnPtr _ _ | .array (.fnPtr _ _) _ => isConst || ptrConst
      | _ => if sawPtr then ptrConst else isConst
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
      let mut upstreamLoc : Option String := none
      let mut upstreamFn : Option String := none
      let mut isFidelity := false
      let mut isExtension := false
      let mut boundedReasons : List String := []
      for p in pragmas do
        match p with
        | .upstream loc fn? =>
          upstreamLoc := some loc
          upstreamFn := fn?.orElse (fun () => some name)
        | .fidelity => isFidelity := true
        | .extension => isExtension := true
        | .bounded r => boundedReasons := boundedReasons ++ [r]
      if let some pendingR := stAfter.pendingLoopBound then
        boundedReasons := boundedReasons ++ [pendingR]
      pure [.fnDef {
        isStatic, isInline, retTy, name, params := namedParams, body
        upstreamLoc, upstreamFn, isFidelity, isExtension, boundedReasons
        boundedLoops := stAfter.loopBounds
      }]

/-- Parse a C0 `.c`/`.h` source string into a `TranslationUnit`. -/
def parseC0 (src : String) (headers : Std.HashMap String String := {}) :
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
  let rec go : ParserM (List Decl) := do
    let mut decls : List Decl := []
    while (← peekTok).kind != .eof do
      let ds ← parseTopDecl
      let inlineItems := (← get).inlineEnumConsts
      if !inlineItems.isEmpty then
        modify fun st => { st with inlineEnumConsts := [] }
        decls := decls ++ [.enumConsts inlineItems]
      decls := decls ++ ds
    pure decls
  let (decls, finalSt) ← go.run initState
  pure { decls, callTables := finalSt.callTables }

/-- Parse a single expression from preprocessed tokens (`c0_export_consts!` helper), requiring
all tokens up to `.eof` to be consumed. -/
def parseConstExprToks (toks : Array Tok) (consts : Std.HashMap String Int := {})
    (extraTypedefs : Std.HashSet String := {}) (structs : Std.HashSet String := {})
    (unions : Std.HashSet String := {}) : Except String Expr := do
  let initState : ParseState := {
    toks := toks.push { kind := TokKind.eof, line := 0 }
    pos := 0
    typedefs := extraTypedefs.fold (fun acc s => acc.insert s) defaultTypedefs
    structs
    unions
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
