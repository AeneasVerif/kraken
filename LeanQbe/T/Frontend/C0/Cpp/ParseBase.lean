/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.ConstEval
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Parser State, Token Primitives & Early Const Helpers (`ParseBase`)

Extracted foundational state and token/type/operator utilities shared by `Parser.lean`,
keeping `Parser.lean` well below the 2,500 LOC maintainability ceiling while preserving
`checkForbiddenKw` and `isStdUtility` in `Parser.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Parser State & Monad -/

/-- Mutable recursive-descent parser state for C++0. -/
structure ParseState : Type where
  toks : Array CppTok
  pos : Nat := 0
  knownTypes : Std.HashSet String
  activeTypeParams : Std.HashSet String := {}
  knownTemplateTypes : Std.HashSet String := {}
  knownTemplateFns : Std.HashSet String := {}
  inTemplateArgExpr : Bool := false
  inTemplateDecl : Bool := false
  pendingPragmas : List C0Pragma := []
  earlyConsts : Std.HashMap String Int := {}
  earlyConstexprFns : Std.HashMap String ConstEvalFn := {}
  realFnPtr : Bool := false

abbrev ParserM := StateT ParseState (Except String)

def defaultKnownTypes : Std.HashSet String :=
  Std.HashSet.ofList
    [ "uint8_t", "uint16_t", "uint32_t", "uint64_t"
    , "int8_t", "int16_t", "int32_t", "int64_t"
    , "size_t", "uintptr_t", "intptr_t", "ptrdiff_t"
    , "c0_u64_bool", "c0_u64_u64", "c0_u32_bool", "c0_u32_u32"
    ]

/-! ## Token & Backtracking Primitives -/

def peekTok (off : Nat := 0) : ParserM CppTok := do
  let st ← get
  pure (st.toks[st.pos + off]?.getD { kind := .eof, line := 0 })

def nextTok : ParserM CppTok := do
  let tok ← peekTok
  modify fun st => { st with pos := st.pos + 1 }
  pure tok

def tokDesc : CppTokKind → String
  | .ident s => s!"identifier '{s}'"
  | .intLit v _ _ => s!"integer literal {v}"
  | .floatLit _ => "float literal"
  | .strLit s => s!"string literal \"{s}\""
  | .kw s => s!"keyword '{s}'"
  | .cppKw s => s!"C++ keyword '{s}'"
  | .sym s => s!"symbol '{s}'"
  | .pragma p => s!"#pragma ({repr p})"
  | .eof => "end of file"

def failAt {α : Type} (msg : String) : ParserM α := do
  let tok ← peekTok
  throw s!"C++0 parse error (line {tok.line}, at {tokDesc tok.kind}): {msg}"

def expectSym (s : String) : ParserM Unit := do
  let tok ← peekTok
  if tok.kind == .sym s then
    let _ ← nextTok
  else
    failAt s!"expected '{s}', got {tokDesc tok.kind}"

def matchSym (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .sym s then
    let _ ← nextTok
    pure true
  else pure false

def matchKw (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .kw s then
    let _ ← nextTok
    pure true
  else pure false

def matchCppKw (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .cppKw s then
    let _ ← nextTok
    pure true
  else pure false

def expectCppKw (s : String) : ParserM Unit := do
  let tok ← peekTok
  if tok.kind == .cppKw s then
    let _ ← nextTok
  else
    failAt s!"expected '{s}', got {tokDesc tok.kind}"

def expectIdent : ParserM String := do
  let tok ← nextTok
  match tok.kind with
  | .ident s => pure s
  | _ => throw s!"C++0 parse error (line {tok.line}): expected identifier, got {tokDesc tok.kind}"

/-- Close a template argument list `>`, splitting a `>>` token into two `>` tokens (C++11). -/
def expectTemplateClose : ParserM Unit := do
  let tok ← peekTok
  if tok.kind == .sym ">" then
    let _ ← nextTok
  else if tok.kind == .sym ">>" then
    modify fun st =>
      { st with toks := st.toks.setIfInBounds st.pos { kind := .sym ">", line := tok.line } }
  else
    failAt s!"expected '>' to close template arguments, got {tokDesc tok.kind}"

def isEllipsisAt : ParserM Bool := do
  let t0 ← peekTok 0
  if t0.kind == .sym "..." then return true
  if t0.kind == .sym "." then
    let t1 ← peekTok 1
    let t2 ← peekTok 2
    return t1.kind == .sym "." && t2.kind == .sym "."
  pure false

def matchEllipsis : ParserM Bool := do
  let t0 ← peekTok 0
  if t0.kind == .sym "..." then
    let _ ← nextTok
    return true
  if t0.kind == .sym "." then
    let t1 ← peekTok 1
    let t2 ← peekTok 2
    if t1.kind == .sym "." && t2.kind == .sym "." then
      let _ ← nextTok
      let _ ← nextTok
      let _ ← nextTok
      return true
  pure false

def parseFoldOp : ParserM FoldOp := do
  if ← matchSym "+" then pure (.bin .add)
  else if ← matchSym "-" then pure (.bin .sub)
  else if ← matchSym "*" then pure (.bin .mul)
  else if ← matchSym "/" then pure (.bin .div)
  else if ← matchSym "%" then pure (.bin .mod)
  else if ← matchSym "&" then pure (.bin .bitand)
  else if ← matchSym "|" then pure (.bin .bitor)
  else if ← matchSym "^" then pure (.bin .bitxor)
  else if ← matchSym "<<" then pure (.bin .shl)
  else if ← matchSym ">>" then pure (.bin .shr)
  else if ← matchSym "==" then pure (.bin .eq)
  else if ← matchSym "!=" then pure (.bin .ne)
  else if ← matchSym "<=" then pure (.bin .le)
  else if ← matchSym ">=" then pure (.bin .ge)
  else if ← matchSym "<" then pure (.bin .lt)
  else if ← matchSym ">" then pure (.bin .gt)
  else if ← matchSym "&&" then pure (.bin .logand)
  else if ← matchSym "||" then pure (.bin .logor)
  else if ← matchSym "," then pure .comma
  else failAt s!"expected fold expression operator, got {tokDesc (← peekTok).kind}"

def tryBacktrack {α : Type} (p : ParserM α) : ParserM (Option α) := do
  let saved ← get
  match p.run saved with
  | .ok (a, st') => set st'; pure (some a)
  | .error _ => set saved; pure none

def registerKnownType (nm : String) : ParserM Unit :=
  modify fun st => { st with knownTypes := st.knownTypes.insert nm }

def registerTemplateType (nm : String) : ParserM Unit :=
  modify fun st =>
    { st with
      knownTypes := st.knownTypes.insert nm
      knownTemplateTypes := st.knownTemplateTypes.insert nm }

def registerTemplateFn (nm : String) : ParserM Unit :=
  modify fun st => { st with knownTemplateFns := st.knownTemplateFns.insert nm }

def withInTemplateArgExpr {α : Type} (flag : Bool) (p : ParserM α) : ParserM α := do
  let saved := (← get).inTemplateArgExpr
  modify fun st => { st with inTemplateArgExpr := flag }
  try
    let res ← p
    modify fun st => { st with inTemplateArgExpr := saved }
    pure res
  catch err =>
    modify fun st => { st with inTemplateArgExpr := saved }
    throw err

/-! ## Qualified Name, Builtin Type & Operator Helpers -/

def parseQualName : ParserM (Bool × List String) := do
  let isGlobal ← matchSym "::"
  let first ← expectIdent
  let mut parts := [first]
  while (← peekTok).kind == .sym "::" do
    match (← peekTok 1).kind with
    | .ident _ =>
      let _ ← nextTok
      parts := parts ++ [← expectIdent]
    | _ => break
  pure (isGlobal, parts)

def builtinScalarMap (s : String) : Option CppType :=
  match s with
  | "void" => some .void
  | "bool" | "_Bool" => some .bool
  | "u8" | "uint8_t" => some CppType.u8
  | "u16" | "uint16_t" => some CppType.u16
  | "u32" | "uint32_t" => some CppType.u32
  | "u64" | "uint64_t" | "size_t" | "uintptr_t" => some CppType.u64
  | "i8" | "int8_t" => some CppType.i8
  | "i16" | "int16_t" => some CppType.i16
  | "i32" | "int32_t" => some CppType.i32
  | "i64" | "int64_t" | "intptr_t" | "ptrdiff_t" => some CppType.i64
  | "f64" | "double" => some .f64
  | _ => none

def isBuiltinTmplPath (parts : List String) : Option String :=
  match parts with
  | ["optional"] | ["std", "optional"] | ["cpp0", "optional"] => some "optional"
  | ["expected"] | ["std", "expected"] | ["cpp0", "expected"] => some "expected"
  | ["span"] | ["std", "span"] | ["cpp0", "span"] => some "span"
  | ["UniquePtr"] | ["bssl", "UniquePtr"] | ["cpp0", "UniquePtr"]
  | ["std", "unique_ptr"] => some "UniquePtr"
  | ["Array"] | ["bssl", "Array"] | ["cpp0", "Array"] => some "Array"
  | ["InplaceVector"] | ["bssl", "InplaceVector"] | ["cpp0", "InplaceVector"] =>
    some "InplaceVector"
  | ["function_ref"] | ["cpp0", "function_ref"] | ["std", "function_ref"] =>
    some "function_ref"
  | _ => none

def isStdMovePath (parts : List String) : Bool :=
  parts == ["std", "move"] || parts == ["cpp0", "move"]

def isMakeUniquePath (parts : List String) : Bool :=
  parts == ["MakeUnique"] || parts == ["bssl", "MakeUnique"] ||
  parts == ["cpp0", "MakeUnique"] || parts == ["std", "make_unique"]

def isMakeSpanPath (parts : List String) : Option Bool :=
  if parts == ["MakeSpan"] || parts == ["bssl", "MakeSpan"] || parts == ["cpp0", "MakeSpan"] then
    some false
  else if parts == ["MakeConstSpan"] || parts == ["bssl", "MakeConstSpan"] ||
      parts == ["cpp0", "MakeConstSpan"] then
    some true
  else none

def isNulloptPath (parts : List String) : Bool :=
  parts == ["std", "nullopt"] || parts == ["cpp0", "nullopt"] || parts == ["nullopt"]

def c0RetArity? : CppTokKind → Option Nat
  | .ident "C0_RET2" => some 2
  | .ident "C0_RET3" => some 3
  | .ident "C0_RET4" => some 4
  | _ => none

def c0TupArity? : CppTokKind → Option Nat
  | .ident "C0_TUP2" => some 2
  | .ident "C0_TUP3" => some 3
  | .ident "C0_TUP4" => some 4
  | _ => none

def c0TieArity? : CppTokKind → Option Nat
  | .ident "C0_TIE2" => some 2
  | .ident "C0_TIE3" => some 3
  | .ident "C0_TIE4" => some 4
  | _ => none

def parseCvQuals : ParserM Bool := do
  let mut isC := false
  while true do
    if ← matchKw "const" then isC := true
    else if ← matchKw "volatile" then pure ()
    else break
  pure isC

def isCIntKw : CppTokKind → Bool
  | .kw "char" | .kw "short" | .kw "int" | .kw "long" | .kw "signed" | .kw "unsigned" => true
  | _ => false

def parseCIntType : ParserM CppType := do
  let mut signed? : Option Bool := none
  let mut hasChar := false
  let mut hasShort := false
  let mut longCount : Nat := 0
  let mut any := false
  while isCIntKw (← peekTok).kind do
    any := true
    match (← nextTok).kind with
    | .kw "signed" => signed? := some true
    | .kw "unsigned" => signed? := some false
    | .kw "char" => hasChar := true
    | .kw "short" => hasShort := true
    | .kw "long" => longCount := longCount + 1
    | .kw "int" => pure ()
    | _ => pure ()
  if !any then failAt "expected integer type"
  let isSigned := signed?.getD true
  if hasChar then pure (.int isSigned 8)
  else if hasShort then pure (.int isSigned 16)
  else if longCount >= 1 then pure (.int isSigned 64)
  else pure (.int isSigned 32)

def parseOverloadOp : ParserM OverloadOp := do
  if ← matchKw "bool" then
    pure .convBool
  else if ← matchSym "==" then pure .eq
  else if ← matchSym "!=" then pure .ne
  else if ← matchSym "->" then pure .arrow
  else if ← matchSym "<=" then pure .le
  else if ← matchSym ">=" then pure .ge
  else if ← matchSym "<<" then pure .shl
  else if ← matchSym ">>" then pure .shr
  else if ← matchSym "<" then pure .lt
  else if ← matchSym ">" then pure .gt
  else if ← matchSym "+" then pure .add
  else if ← matchSym "-" then pure .sub
  else if ← matchSym "*" then pure .mul
  else if ← matchSym "/" then pure .div
  else if ← matchSym "%" then pure .mod
  else if ← matchSym "&" then pure .bitand
  else if ← matchSym "|" then pure .bitor
  else if ← matchSym "^" then pure .bitxor
  else if ← matchSym "~" then pure .unaryBitnot
  else if ← matchSym "!" then pure .unaryLognot
  else if ← matchSym "[" then
    expectSym "]"
    pure .index
  else if ← matchSym "(" then
    expectSym ")"
    pure .call
  else if ← matchSym "&&" then
    failAt "C++0 forbids overloading short-circuiting operator '&&'"
  else if ← matchSym "||" then
    failAt "C++0 forbids overloading short-circuiting operator '||'"
  else if ← matchSym "," then
    failAt "C++0 forbids overloading comma operator ','"
  else
    failAt s!"unsupported or invalid operator after 'operator', got {tokDesc (← peekTok).kind}"

def refineOpArity (op : OverloadOp) (isMember : Bool) (nParams : Nat) : OverloadOp :=
  let isUnary := (isMember && nParams == 0) || (!isMember && nParams == 1)
  match op with
  | .sub => if isUnary then .unaryNeg else .sub
  | .mul => if isUnary then .unaryDeref else .mul
  | other => other

partial def exprToLVal? : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p fld => some (.arrow p fld)
  | .index a i => some (.index a i)
  | .field base fld =>
    match exprToLVal? base with
    | some lv => some (.dot lv fld)
    | none => some (.exprDot base fld)
  | _ => none

partial def stripOuterPtrs : CppType → CppType
  | .ptr inner => stripOuterPtrs inner.ty
  | t => t

def parsePtrRefChain (start : QualType) : ParserM QualType := do
  let mut cur := start
  while true do
    if ← matchSym "*" then
      if cur.isAnyRef then
        failAt "cannot form pointer to reference ('T & *' or 'T && *')"
      let ptrConst ← parseCvQuals
      cur := { ty := .ptr cur, isConst := ptrConst }
    else if ← matchSym "&&" then
      if cur.isAnyRef then
        failAt "cannot form reference to reference ('T & &&' or 'T && &&')"
      let _ ← parseCvQuals
      cur := { ty := .rvalRef cur, isConst := false }
    else if ← matchSym "&" then
      if cur.isAnyRef then
        failAt "cannot form reference to reference ('T & &' or 'T && &')"
      let _ ← parseCvQuals
      cur := { ty := .ref cur, isConst := false }
    else
      break
  pure cur

def isKnownTypeStart : ParserM Bool := do
  let saved ← get
  let _ ← parseCvQuals
  let tok ← peekTok
  let res ← match tok.kind with
    | .kw "void" | .kw "bool" | .kw "_Bool" | .kw "char" | .kw "short" | .kw "int"
    | .kw "long" | .kw "signed" | .kw "unsigned" | .kw "double" | .kw "f64"
    | .kw "u8" | .kw "u16" | .kw "u32" | .kw "u64"
    | .kw "i8" | .kw "i16" | .kw "i32" | .kw "i64"
    | .kw "struct" | .kw "union" | .kw "enum" | .cppKw "auto" | .cppKw "typename" => pure true
    | .ident "C0_RET2" | .ident "C0_RET3" | .ident "C0_RET4" => pure true
    | .sym "::" | .ident _ =>
      match ← tryBacktrack parseQualName with
      | none => pure false
      | some (_, parts) =>
        let st ← get
        let last := parts.getLast!
        let head := parts.head!
        let joined := String.intercalate "::" parts
        let isKnown := (builtinScalarMap last).isSome ||
          (isBuiltinTmplPath parts).isSome ||
          st.activeTypeParams.contains head ||
          st.activeTypeParams.contains last ||
          st.knownTypes.contains last ||
          st.knownTypes.contains joined ||
          st.knownTemplateTypes.contains last ||
          st.knownTemplateTypes.contains joined
        pure isKnown
    | _ => pure false
  set saved
  pure res

def parseCompoundAssignOp? : ParserM (Option (Option BinOp)) := do
  if ← matchSym "=" then pure (some none)
  else if ← matchSym "+=" then pure (some (some .add))
  else if ← matchSym "-=" then pure (some (some .sub))
  else if ← matchSym "*=" then pure (some (some .mul))
  else if ← matchSym "/=" then pure (some (some .div))
  else if ← matchSym "%=" then pure (some (some .mod))
  else if ← matchSym "&=" then pure (some (some .bitand))
  else if ← matchSym "|=" then pure (some (some .bitor))
  else if ← matchSym "^=" then pure (some (some .bitxor))
  else if ← matchSym "<<=" then pure (some (some .shl))
  else if ← matchSym ">>=" then pure (some (some .shr))
  else pure none

/-! ## Early Compile-Time Evaluation (Delegating to `ConstEval`) -/

def earlyEvalEnv (st : ParseState) : ConstEvalEnv :=
  { consts := st.earlyConsts, fns := st.earlyConstexprFns, realFnPtr := st.realFnPtr }

/-- Try to evaluate `e` as a non-negative `Nat` at parse time; returns `none` if `e` depends on
template parameters, `sizeof`/`alignof`, or not-yet-resolved symbols (deferring to Pass 0.6), and
fails immediately if `e` evaluates to a negative integer. -/
def tryEvalParserConstNat (e : CppExpr) : ParserM (Option Nat) := do
  let st ← get
  match evalConstInt (earlyEvalEnv st) {} 512 e with
  | .ok v =>
    if v >= 0 then pure (some v.toNat)
    else failAt "negative array/bitfield/container dimension"
  | .error _ =>
    pure none

def evalParserConstNat (e : CppExpr) : ParserM Nat := do
  let st ← get
  match evalConstInt (earlyEvalEnv st) {} 512 e with
  | .ok v =>
    if v >= 0 then pure v.toNat
    else failAt "negative array/bitfield/container dimension"
  | .error err =>
    failAt s!"dimension must be a compile-time non-negative constant ({err})"

def tryRecordEarlyConst (nm : String) (e : CppExpr) : ParserM Unit := do
  let st ← get
  if let .ok v := evalConstInt (earlyEvalEnv st) {} 512 e then
    modify fun s => { s with earlyConsts := s.earlyConsts.insert nm v }

def tryRecordEarlyConstexprFn (nm : String) (retTy : QualType) (params : List ParamDecl)
    (body? : Option (List CppStmt)) : ParserM Unit := do
  if let some body := body? then
    if params.all (·.name.isSome) then
      let ent : ConstEvalFn := { name := nm, retTy, params, body }
      modify fun s => { s with earlyConstexprFns := s.earlyConstexprFns.insert nm ent }

/-! ## Shared Keyword Guards, Std Utilities & Lambda Capture Parser -/

def checkForbiddenKw (tok : CppTok) (allowDelete : Bool := false) : ParserM Unit := do
  match tok.kind with
  | .cppKw kw =>
    match kw with
    | "virtual" | "override" | "final" =>
      failAt (s!"C++0 error: '{kw}' is only valid on class/struct declarations or " ++
        "non-static member functions")
    | "protected" =>
      failAt "C++0 error: 'protected' is only valid inside a class/struct body or base specifier"
    | "throw" | "try" | "catch" =>
      failAt (s!"C++0 Tier 3 unsupported keyword '{kw}': C++ exceptions are permanently " ++
        "out of scope; use 'expected<T, E>' + 'TRY(...)'")
    | "concept" | "requires" =>
      failAt (s!"C++0 Tier 3 unsupported keyword '{kw}': C++20 concepts/requires clauses are " ++
        "not yet supported in C++0")
    | "new" =>
      failAt ("C++0 Tier 3 unsupported keyword 'new': implicit heap allocation is out " ++
        "of scope; use explicit caller-owned 'T*'/'T&' storage")
    | "delete" =>
      if !allowDelete then
        failAt ("C++0 Tier 3 unsupported keyword 'delete': implicit heap deallocation is " ++
          "out of scope; use explicit caller-owned 'T*'/'T&' storage")
    | "const_cast" =>
      failAt ("C++0 Tier 3 unsupported keyword 'const_cast': casting away const violates " ++
        "compile-time const soundness and FrameCalc read-only guarantees")
    | "dynamic_cast" | "typeid" =>
      failAt s!"C++0 Tier 3 unsupported keyword '{kw}': RTTI is permanently out of scope"
    | "mutable" =>
      failAt ("C++0 error: 'mutable' is only valid on non-static data members " ++
        "inside a class/struct body")
    | "friend" | "thread_local" | "co_await" | "co_yield" | "co_return" =>
      failAt s!"C++0 unsupported keyword '{kw}' in Tier 1"
    | _ => pure ()
  | _ => pure ()

def isStdUtility (parts : List String) : Option String :=
  match parts with
  | ["std", fn] =>
    if fn == "find" || fn == "min" || fn == "max" || fn == "clamp" || fn == "swap" then
      some fn
    else none
  | ["cpp0", fn] =>
    if fn == "dyn_cast" || fn == "is_a" || fn == "destroy" then
      some ("cpp0::" ++ fn)
    else none
  | _ => none

partial def parseLambdaCapturesWith (parseExprFn : ParserM CppExpr) :
    ParserM (LambdaDefaultCap × List LambdaCapture) := do
  expectSym "["
  if ← matchSym "]" then
    return (.none, [])
  let mut defCap : LambdaDefaultCap := .none
  let mut caps : List LambdaCapture := []
  let mut seenThis := false
  let mut seenNames : Std.HashSet String := {}
  let mut parseMore := true
  if (← peekTok).kind == .sym "=" &&
     ((← peekTok 1).kind == .sym "]" || (← peekTok 1).kind == .sym ",") then
    let _ ← nextTok
    defCap := .byVal
    parseMore ← matchSym ","
  else if (← peekTok).kind == .sym "&" &&
          ((← peekTok 1).kind == .sym "]" || (← peekTok 1).kind == .sym ",") then
    let _ ← nextTok
    defCap := .byRef
    parseMore ← matchSym ","
  while parseMore do
    if ← isEllipsisAt then
      failAt "variadic pack captures ('...') are not supported in CPP-LAM-1"
    if (← peekTok).kind == .sym "=" then
      failAt "capture-default '=' must appear first in lambda capture list"
    if (← peekTok).kind == .sym "*" && (← peekTok 1).kind == .cppKw "this" then
      failAt "'*this' by-value object capture is not supported in CPP-LAM-1 (use '[this]')"
    if ← matchCppKw "this" then
      if seenThis then
        failAt "duplicate 'this' in lambda capture list"
      seenThis := true
      caps := caps ++ [.thisCap]
    else if ← matchSym "&" then
      if (← peekTok).kind == .sym "]" || (← peekTok).kind == .sym "," then
        failAt "capture-default '&' must appear first in lambda capture list"
      if (← peekTok).kind == .cppKw "this" then
        failAt "'&this' is invalid in a lambda capture list (use '[this]')"
      if ← isEllipsisAt then
        failAt "variadic pack captures ('...') are not supported in CPP-LAM-1"
      let nm ← expectIdent
      if ← isEllipsisAt then
        failAt "variadic pack captures ('...') are not supported in CPP-LAM-1"
      if seenNames.contains nm then
        failAt s!"duplicate capture '{nm}' in lambda capture list"
      seenNames := seenNames.insert nm
      if ← matchSym "=" then
        let init ← parseExprFn
        caps := caps ++ [.initRef nm init]
      else
        if defCap == .byRef then
          failAt s!"redundant by-reference capture '&{nm}' when capture-default is '&'"
        caps := caps ++ [.byRef nm]
    else
      let nm ← expectIdent
      if ← isEllipsisAt then
        failAt "variadic pack captures ('...') are not supported in CPP-LAM-1"
      if seenNames.contains nm then
        failAt s!"duplicate capture '{nm}' in lambda capture list"
      seenNames := seenNames.insert nm
      if ← matchSym "=" then
        let init ← parseExprFn
        caps := caps ++ [.initVal nm init]
      else
        if defCap == .byVal then
          failAt s!"redundant by-value capture '{nm}' when capture-default is '='"
        caps := caps ++ [.byVal nm]
    parseMore ← matchSym ","
  expectSym "]"
  pure (defCap, caps)

/-! ## Surface Inline Attribute Parsing (`[[gnu::...]]` & `__attribute__((...))`) -/

/-- Combine two parsed `CppInlineAttr` annotations, failing closed on contradictory pairs
(`always_inline` vs `noinline`/`cold`). -/
def mergeInlineAttr (a b : CppInlineAttr) : ParserM CppInlineAttr := do
  match a, b with
  | .auto, x => pure x
  | x, .auto => pure x
  | .inline_, x => pure x
  | x, .inline_ => pure x
  | .alwaysInline, .alwaysInline => pure .alwaysInline
  | .noinline, .noinline => pure .noinline
  | .cold, .cold => pure .cold
  | .noinline, .cold | .cold, .noinline => pure .cold
  | .alwaysInline, .noinline | .noinline, .alwaysInline =>
    failAt "conflicting inline attributes: 'always_inline' and 'noinline'"
  | .alwaysInline, .cold | .cold, .alwaysInline =>
    failAt "conflicting inline attributes: 'always_inline' and 'cold'"

private def classifyInlineAttrName (ns? : Option String) (nm : String) :
    ParserM CppInlineAttr := do
  let nsOk := match ns? with
    | none | some "gnu" | some "clang" => true
    | some _ => false
  if !nsOk then
    failAt s!"unsupported C++ attribute namespace '{ns?.getD ""}' (supported: gnu)"
  match nm with
  | "always_inline" | "__always_inline__" => pure .alwaysInline
  | "noinline" | "__noinline__" => pure .noinline
  | "cold" | "__cold__" => pure .cold
  | "hot" | "__hot__" | "maybe_unused" | "nodiscard" | "unused" | "__unused__" => pure .auto
  | other =>
    failAt (s!"unsupported attribute '{other}' in C++0 " ++
      "(supported: always_inline, noinline, cold)")

private def parseOneAttrItem : ParserM CppInlineAttr := do
  let first ← expectIdent
  if ← matchSym "::" then
    let second ← expectIdent
    classifyInlineAttrName (some first) second
  else
    classifyInlineAttrName none first

/-- Parse zero or more C++11 `[[gnu::...]]` or GNU `__attribute__((...))` attribute specifiers
and merge them into a single `CppInlineAttr`. -/
def parseInlineAttrs : ParserM CppInlineAttr := do
  let mut cur : CppInlineAttr := .auto
  while true do
    if (← peekTok).kind == .sym "[" && (← peekTok 1).kind == .sym "[" then
      let _ ← nextTok; let _ ← nextTok
      if !((← peekTok).kind == .sym "]" && (← peekTok 1).kind == .sym "]") then
        let mut more := true
        while more do
          let item ← parseOneAttrItem
          cur ← mergeInlineAttr cur item
          more ← matchSym ","
      expectSym "]"; expectSym "]"
    else if (← peekTok).kind == .ident "__attribute__" then
      let _ ← nextTok
      expectSym "("; expectSym "("
      if !((← peekTok).kind == .sym ")" && (← peekTok 1).kind == .sym ")") then
        let mut more := true
        while more do
          let nm ← expectIdent
          let item ← classifyInlineAttrName none nm
          cur ← mergeInlineAttr cur item
          more ← matchSym ","
      expectSym ")"; expectSym ")"
    else
      break
  pure cur

end LeanQbe.T.Frontend.C0.Cpp
