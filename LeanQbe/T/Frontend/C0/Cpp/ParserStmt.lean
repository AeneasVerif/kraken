/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.ParseBase
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Type, Expression, Statement & Parameter Parsers (`LeanQbe.T.Frontend.C0.Cpp.ParserStmt`)

Extracted mutually recursive type, expression, statement, parameter-list, and member-initializer
parsers shared by `Parser.lean`, keeping both parser modules well below the 2,350 LOC ceiling
with zero circular imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Mutually Recursive Type, Expression, Statement, and Parameter Parsers -/

mutual
  public partial def parseArrayDims (baseTy : QualType) : ParserM QualType := do
    let mut dims : List (Option (Sum Nat CppExpr)) := []
    while ← matchSym "[" do
      if ← matchSym "]" then dims := dims ++ [none]
      else
        let de ← withInTemplateArgExpr false parseExpr
        expectSym "]"
        match ← tryEvalParserConstNat de with
        | some n => dims := dims ++ [some (.inl n)]
        | none => dims := dims ++ [some (.inr de)]
    let mut cur := baseTy
    for d in dims.reverse do
      match d with
      | none => cur := QualType.plain (.array cur none)
      | some (.inl n) => cur := QualType.plain (.array cur (some n))
      | some (.inr e) => cur := QualType.plain (.arrayExpr cur e)
    pure cur

  public partial def parseBitWidthOpt : ParserM (Option Nat × Option CppExpr) := do
    if ← matchSym ":" then
      let we ← parseExpr
      match ← tryEvalParserConstNat we with
      | some n => pure (some n, none)
      | none => pure (none, some we)
    else pure (none, none)

  public partial def parseTemplateParamList : ParserM (List TemplateParam) := do
    expectSym "<"
    if (← peekTok).kind == .sym ">" || (← peekTok).kind == .sym ">>" then
      expectTemplateClose
      return []
    let mut params : List TemplateParam := []
    let mut more := true
    while more do
      if ← matchCppKw "template" then
        failAt "template-template parameters are not yet supported in C++0"
      let isTypeParam ← do
        if ← matchCppKw "typename" then pure true
        else matchCppKw "class"
      if isTypeParam then
        let isPack ← matchEllipsis
        let nm ← expectIdent
        if isPack then
          if ← matchSym "=" then
            failAt s!"template parameter pack '{nm}' cannot have a default argument"
          modify fun st => { st with activeTypeParams := st.activeTypeParams.insert nm }
          params := params ++ [.typePackParam nm]
        else
          let defTy? ← if ← matchSym "=" then
              pure (some (← withInTemplateArgExpr true parseType))
            else pure none
          modify fun st => { st with activeTypeParams := st.activeTypeParams.insert nm }
          params := params ++ [.typeParam nm defTy?]
      else
        let pty ← withInTemplateArgExpr true parseType
        let isPack ← matchEllipsis
        let nm ← expectIdent
        if isPack then
          if ← matchSym "=" then
            failAt s!"template parameter pack '{nm}' cannot have a default argument"
          params := params ++ [.nonTypePackParam pty nm]
        else
          let defVal? ← if ← matchSym "=" then
              pure (some (← withInTemplateArgExpr true parseExpr))
            else pure none
          params := params ++ [.nonTypeParam pty nm defVal?]
      more ← matchSym ","
    expectTemplateClose
    pure params

  public partial def parseTemplateArgList : ParserM (List TemplateArg) := do
    expectSym "<"
    withInTemplateArgExpr true do
      if (← peekTok).kind == .sym ">" || (← peekTok).kind == .sym ">>" then
        expectTemplateClose
        return []
      let mut args : List TemplateArg := []
      let mut more := true
      while more do
        let tyArg? ← tryBacktrack do
          unless ← isKnownTypeStart do failAt "not a type"
          let ty ← parseType
          let isPack ← matchEllipsis
          let nxt := (← peekTok).kind
          unless nxt == .sym "," || nxt == .sym ">" || nxt == .sym ">>" do
            failAt "not end of template type argument"
          pure (if isPack then TemplateArg.packExpandType ty else TemplateArg.typeArg ty)
        match tyArg? with
        | some ta => args := args ++ [ta]
        | none =>
          let e ← parseExpr
          let isPack ← matchEllipsis
          args := args ++ [if isPack then .packExpandExpr e else .exprArg e]
        more ← matchSym ","
      expectTemplateClose
      pure args

  /-- Syntactic lookahead distinguishing declarations (`T x = e;`, `ns::T const & r = ...`,
  `optional<T> o = ...;`, `Guard g(a, b);`) from expression statements (`Cls::m();`, `a * b;`). -/
  private partial def isStmtDeclStart : ParserM Bool := do
    let tok ← peekTok
    match tok.kind with
    | .kw "const" | .kw "volatile" | .cppKw "auto"
    | .kw "void" | .kw "bool" | .kw "_Bool" | .kw "char" | .kw "short" | .kw "int"
    | .kw "long" | .kw "signed" | .kw "unsigned" | .kw "double" | .kw "f64"
    | .kw "u8" | .kw "u16" | .kw "u32" | .kw "u64"
    | .kw "i8" | .kw "i16" | .kw "i32" | .kw "i64"
    | .kw "struct" | .kw "union" | .kw "enum" => return true
    | _ => pure ()
    let known ← isKnownTypeStart
    let saved ← get
    let isDecl ← match ← tryBacktrack parseType with
      | none => pure false
      | some ty =>
        let t1 ← peekTok
        match t1.kind with
        | .ident _ =>
          if known then pure true
          else
            let t2 ← peekTok 1
            pure (t2.kind == .sym "=" || t2.kind == .sym "(" ||
              t2.kind == .sym "[" || t2.kind == .sym "," ||
              (t2.kind == .sym ";" && !ty.isPtr && !ty.isRef) || ty.isConst)
        | .sym "(" =>
          if (← peekTok 1).kind == .sym "*" then
            pure (← tryParseNamedFnPtrDecl ty).isSome
          else pure false
        | _ => pure false
    set saved
    pure isDecl

  public partial def parseAnonFields (isUnion : Bool) : ParserM (List CppFieldDecl) := do
    expectSym "{"
    let mut fields : List CppFieldDecl := []
    while !(← matchSym "}") do
      if ← matchSym ";" then continue
      let isMut ← matchCppKw "mutable"
      let baseTy ← parseType
      if (← peekTok).kind == .sym ";" then
        if isMut then failAt "anonymous data member cannot be 'mutable'"
        let _ ← nextTok
        fields := fields ++ [{ name := none, ty := baseTy }]
      else if (← peekTok).kind == .sym ":" then
        if isMut then failAt "anonymous bitfield cannot be 'mutable'"
        let (bw?, bwE?) ← parseBitWidthOpt
        expectSym ";"
        fields := fields ++ [{ name := none, ty := baseTy, bitWidth := bw?, bitWidthExpr := bwE? }]
      else
        let mut more := true
        let mut first := true
        while more do
          let mut fty := baseTy
          if !first then
            fty ← parsePtrRefChain { baseTy with ty := stripOuterPtrs baseTy.ty }
          first := false
          if let some (fpTy, fnm) ← tryParseNamedFnPtrDecl fty then
            if isMut && fpTy.isConst then
              failAt s!"anonymous aggregate field '{fnm}' cannot be both 'mutable' and 'const'"
            fields := fields ++ [{ name := some fnm, ty := fpTy, isMutable := isMut }]
          else
            let fnm ← expectIdent
            fty ← parseArrayDims fty
            if isMut && fty.isConst then
              failAt s!"anonymous aggregate field '{fnm}' cannot be both 'mutable' and 'const'"
            if isMut && fty.isAnyRef then
              failAt s!"anonymous aggregate reference field '{fnm}' cannot be 'mutable'"
            let (bw?, bwE?) ← parseBitWidthOpt
            fields := fields ++ [{
              name := some fnm, ty := fty, bitWidth := bw?, bitWidthExpr := bwE?
              isMutable := isMut
            }]
          more ← matchSym ","
        expectSym ";"
    let _ := isUnion
    pure fields

  public partial def parseBaseQualType : ParserM QualType := do
    let westConst ← parseCvQuals
    let tok ← peekTok
    checkForbiddenKw tok
    let baseTy : CppType ←
      if ← matchCppKw "auto" then
        pure .auto
      else if let some arity := c0RetArity? tok.kind then
        let _ ← nextTok
        expectSym "("
        let mut elems : List QualType := []
        for i in [:arity] do
          if i > 0 then expectSym ","
          elems := elems ++ [← parseType]
        expectSym ")"
        pure (.tuple elems)
      else if isCIntKw tok.kind then
        parseCIntType
      else if ← matchCppKw "typename" then
        let (isG, parts) ← parseQualName
        if (← peekTok).kind == .sym "<" then
          let targs ← parseTemplateArgList
          let mut tail : List String := []
          while (← peekTok).kind == .sym "::" && ((← peekTok 1).kind matches .ident _) do
            let _ ← nextTok
            tail := tail ++ [← expectIdent]
          pure (.templateApp parts isG targs tail)
        else
          pure (.named parts isG)
      else if ← matchKw "struct" then
        if (← peekTok).kind == .sym "{" then
          pure (.anonAggregate false (← parseAnonFields false))
        else
          let (isG, parts) ← parseQualName
          if (← peekTok).kind == .sym "<" then
            let targs ← parseTemplateArgList
            let mut tail : List String := []
            while (← peekTok).kind == .sym "::" && ((← peekTok 1).kind matches .ident _) do
              let _ ← nextTok
              tail := tail ++ [← expectIdent]
            pure (.templateApp parts isG targs tail)
          else if (← peekTok).kind == .sym "{" then
            let flds ← parseAnonFields false
            pure (.anonAggregate false flds)
          else
            pure (.structTag parts isG)
      else if ← matchKw "union" then
        if (← peekTok).kind == .sym "{" then
          pure (.anonAggregate true (← parseAnonFields true))
        else
          let (isG, parts) ← parseQualName
          if (← peekTok).kind == .sym "{" then
            let flds ← parseAnonFields true
            pure (.anonAggregate true flds)
          else
            pure (.unionTag parts isG)
      else if ← matchKw "enum" then
        let (isG, parts) ← parseQualName
        pure (.enumTag parts isG)
      else
        match tok.kind with
        | .kw s =>
          match builtinScalarMap s with
          | some bt => let _ ← nextTok; pure bt
          | none => failAt s!"expected type name, got {tokDesc tok.kind}"
        | .sym "::" | .ident _ =>
          let (isG, parts) ← parseQualName
          if !isG && parts.length == 1 then
            if let some bt := builtinScalarMap parts.head! then
              pure bt
            else if let some tmpl := isBuiltinTmplPath parts then
              parseBuiltinTmplArgs tmpl
            else if (← peekTok).kind == .sym "<" then
              let targs ← parseTemplateArgList
              let mut tail : List String := []
              while (← peekTok).kind == .sym "::" && ((← peekTok 1).kind matches .ident _) do
                let _ ← nextTok
                tail := tail ++ [← expectIdent]
              pure (.templateApp parts false targs tail)
            else
              pure (.named parts false)
          else if let some tmpl := isBuiltinTmplPath parts then
            parseBuiltinTmplArgs tmpl
          else if (← peekTok).kind == .sym "<" then
            let targs ← parseTemplateArgList
            let mut tail : List String := []
            while (← peekTok).kind == .sym "::" && ((← peekTok 1).kind matches .ident _) do
              let _ ← nextTok
              tail := tail ++ [← expectIdent]
            pure (.templateApp parts isG targs tail)
          else
            pure (.named parts isG)
        | _ => failAt s!"expected type specifier, got {tokDesc tok.kind}"
    let eastConst ← parseCvQuals
    pure { ty := baseTy, isConst := westConst || eastConst }

  private partial def parseBuiltinTmplArgs (tmpl : String) : ParserM CppType := do
    expectSym "<"
    match tmpl with
    | "optional" =>
      let elem ← parseType
      expectTemplateClose
      pure (.optional elem)
    | "span" =>
      let elem ← parseType
      expectTemplateClose
      pure (.span elem)
    | "expected" =>
      let okTy ← parseType
      expectSym ","
      let errTy ← parseType
      expectTemplateClose
      pure (.expected okTy errTy)
    | "UniquePtr" =>
      let elem ← parseType
      expectTemplateClose
      pure (.uniquePtr elem)
    | "Array" =>
      let elem ← parseType
      expectTemplateClose
      pure (.boringArray elem)
    | "InplaceVector" =>
      let elem ← parseType
      expectSym ","
      let capExpr ← withInTemplateArgExpr true parseExpr
      expectTemplateClose
      match ← tryEvalParserConstNat capExpr with
      | some cap => pure (.inplaceVector elem cap)
      | none => pure (.inplaceVectorExpr elem capExpr)
    | "function_ref" =>
      let retTy ← parseType
      let paramTys ← parseFnPtrParamTys
      expectTemplateClose
      pure (mkFnRefQualType retTy paramTys).ty
    | _ => failAt s!"unknown builtin template '{tmpl}'"

  /-- Parse function-pointer parameter types `()` / `(void)` / `(T1 [x1], T2 [x2], ...)`. -/
  public partial def parseFnPtrParamTys : ParserM (List QualType) := do
    expectSym "("
    if ← matchSym ")" then return []
    if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
      let _ ← nextTok; let _ ← nextTok
      return []
    let mut tys : List QualType := []
    let mut more := true
    while more do
      if ← isEllipsisAt then
        failAt "C-style variadic '...' function pointers are unsupported in C++0"
      let base ← parseBaseQualType
      let ty0 ← parsePtrRefChain base
      let pty ←
        if let some (fpTy, _) ← tryParseNamedFnPtrDecl ty0 then
          pure fpTy
        else do
          let t ← parseTypeSuffix ty0
          if let .ident _ := (← peekTok).kind then
            let _ ← nextTok
          if (← peekTok).kind == .sym "=" then
            failAt "default arguments are not allowed in function-pointer parameter types"
          if t.hasAuto then
            failAt "'auto' is not allowed in function-pointer parameter types"
          pure t
      tys := tys ++ [pty]
      more ← matchSym ","
    expectSym ")"
    pure tys

  /-- Parse optional abstract function-pointer declarator suffix `(* [const])(Params...)`. -/
  public partial def parseTypeSuffix (start : QualType) : ParserM QualType := do
    let mut cur := start
    while (← peekTok).kind == .sym "(" && (← peekTok 1).kind == .sym "*" do
      let absOpt ← tryBacktrack do
        expectSym "("
        expectSym "*"
        let fpConst ← parseCvQuals
        expectSym ")"
        let ps ← parseFnPtrParamTys
        parsePtrRefChain { ty := .fnPtr cur ps, isConst := fpConst }
      match absOpt with
      | some nextTy => cur := nextTy
      | none => break
    pure cur

  /-- Try to parse a named C/C++ function-pointer declarator `(* [const] nm [[N]...])(Params)`. -/
  public partial def tryParseNamedFnPtrDecl (retTy : QualType) :
      ParserM (Option (QualType × String)) := do
    if (← peekTok).kind != .sym "(" || (← peekTok 1).kind != .sym "*" then
      return none
    tryBacktrack do
      expectSym "("
      expectSym "*"
      let fpConst ← parseCvQuals
      let nm ← expectIdent
      let mut dims : List (Option (Sum Nat CppExpr)) := []
      while ← matchSym "[" do
        if ← matchSym "]" then dims := dims ++ [none]
        else
          let de ← withInTemplateArgExpr false parseExpr
          expectSym "]"
          match ← tryEvalParserConstNat de with
          | some n => dims := dims ++ [some (.inl n)]
          | none => dims := dims ++ [some (.inr de)]
      expectSym ")"
      let ps ← parseFnPtrParamTys
      if retTy.hasAuto then
        failAt "'auto' return type is not allowed in function-pointer declarators"
      let mut fullTy : QualType := { ty := .fnPtr retTy ps, isConst := fpConst }
      for d in dims.reverse do
        match d with
        | none => fullTy := QualType.plain (.array fullTy none)
        | some (.inl n) => fullTy := QualType.plain (.array fullTy (some n))
        | some (.inr e) => fullTy := QualType.plain (.arrayExpr fullTy e)
      pure (fullTy, nm)

  public partial def parseType : ParserM QualType := do
    let base ← parseBaseQualType
    let ptrTy ← parsePtrRefChain base
    parseTypeSuffix ptrTy

  private partial def parseArgList : ParserM (List CppExpr) := do
    expectSym "("
    withInTemplateArgExpr false do
      if ← matchSym ")" then return []
      let parseOne : ParserM CppExpr := do
        let e ← parseExpr
        if ← matchEllipsis then pure (.packExpand e) else pure e
      let mut args : List CppExpr := [← parseOne]
      while ← matchSym "," do
        args := args ++ [← parseOne]
      expectSym ")"
      pure args

  private partial def parsePrimary : ParserM CppExpr := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .intLit v suf isDec => let _ ← nextTok; pure (.intLit v suf isDec)
    | .floatLit bits => let _ ← nextTok; pure (.floatLit bits)
    | .kw "true" => let _ ← nextTok; pure (.boolLit true)
    | .kw "false" => let _ ← nextTok; pure (.boolLit false)
    | .kw "NULL" | .cppKw "nullptr" => let _ ← nextTok; pure .nullptr
    | .cppKw "this" => let _ ← nextTok; pure .thisExpr
    | .cppKw "static_cast" =>
      let _ ← nextTok
      expectSym "<"
      let ty ← parseType
      expectTemplateClose
      expectSym "("
      let e ← parseExpr
      expectSym ")"
      pure (.staticCast ty e)
    | .cppKw "reinterpret_cast" =>
      let _ ← nextTok
      expectSym "<"
      let ty ← parseType
      expectTemplateClose
      expectSym "("
      let e ← parseExpr
      expectSym ")"
      pure (.reinterpretCast ty e)
    | .sym "[" =>
      if (← peekTok 1).kind == .sym "[" then
        failAt "C++ attributes '[[...]]' are unsupported in C++0"
      withInTemplateArgExpr false parseLambdaExpr
    | .sym "(" =>
      let _ ← nextTok
      withInTemplateArgExpr false do
        -- C++17 unary left fold `(... op rhs)`
        if ← matchEllipsis then
          let op ← parseFoldOp
          let rhs ← parseCast
          expectSym ")"
          return .foldExpr .unaryLeft op rhs none
        -- C++17 unary right fold `(lhs op ...)` or binary fold `(lhs op ... op rhs)`
        let foldPrefix? ← tryBacktrack do
          let lhs ← parseCast
          let op ← parseFoldOp
          unless ← matchEllipsis do failAt "not a fold expression"
          pure (lhs, op)
        if let some (lhs, op) := foldPrefix? then
          if ← matchSym ")" then
            return .foldExpr .unaryRight op lhs none
          let op2 ← parseFoldOp
          if op2 != op then
            failAt "binary fold expression must use the same operator on both sides of '...'"
          let rhs ← parseCast
          expectSym ")"
          return .foldExpr .binary op lhs (some rhs)
        let e ← parseExpr
        expectSym ")"
        pure e
    | .ident "C0_TUP2" | .ident "C0_TUP3" | .ident "C0_TUP4" =>
      let arity := (c0TupArity? tok.kind).getD 2
      let _ ← nextTok
      expectSym "("
      let _ ← parseType
      let mut es : List CppExpr := []
      for _ in [:arity] do
        expectSym ","
        es := es ++ [← parseExpr]
      expectSym ")"
      pure (.tupleLit es)
    | .sym "::" | .ident _ =>
      let (isG, parts) ← parseQualName
      if isNulloptPath parts then
        return .optNone none
      if isStdMovePath parts then
        if ← matchSym "<" then
          let _ ← parseType
          expectTemplateClose
        let args ← parseArgList
        match args with
        | [x] => return .stdMove x
        | _ => failAt "std::move expects exactly 1 argument"
      if isMakeUniquePath parts then
        expectSym "<"
        let elem ← parseType
        expectTemplateClose
        let args ← parseArgList
        return .stdCall "bssl_make_unique" [elem] args
      if let some isConstSp := isMakeSpanPath parts then
        let mut tyArgs : List QualType := []
        if ← matchSym "<" then
          tyArgs := [← parseType]
          expectTemplateClose
        let args ← parseArgList
        let tag := if isConstSp then "bssl_make_const_span" else "bssl_make_span"
        return .stdCall tag tyArgs args
      if let some tmpl := isBuiltinTmplPath parts then
        if (← peekTok).kind == .sym "<" then
          return ← parseBuiltinTmplExpr tmpl
      if let some stdFn := isStdUtility parts then
        let mut tyArgs : List QualType := []
        if ← matchSym "<" then
          tyArgs := [← parseType]
          while ← matchSym "," do
            tyArgs := tyArgs ++ [← parseType]
          expectTemplateClose
        let args ← parseArgList
        return .stdCall stdFn tyArgs args
      if (← peekTok).kind == .sym "<" then
        if (isBuiltinTypeTraitVPath parts).isSome then
          let targs ← parseTemplateArgList
          return .templateQualVar parts isG targs []
        let st ← get
        let joined := String.intercalate "::" parts
        let last := parts.getLast!
        let isKnownTmpl := st.knownTemplateTypes.contains last ||
          st.knownTemplateTypes.contains joined ||
          st.knownTemplateFns.contains last ||
          st.knownTemplateFns.contains joined
        let tmplExpr? ← tryBacktrack do
          let targs ← parseTemplateArgList
          if (← peekTok).kind == .sym "::" then
            let mut tail : List String := []
            while (← peekTok).kind == .sym "::" && ((← peekTok 1).kind matches .ident _) do
              let _ ← nextTok
              tail := tail ++ [← expectIdent]
            if (← peekTok).kind == .sym "(" then
              let args ← parseArgList
              pure (CppExpr.templateCall parts isG targs tail args)
            else
              pure (CppExpr.templateQualVar parts isG targs tail)
          else if (isKnownTmpl || targs.any (fun | .typeArg _ => true | _ => false)) &&
              (← peekTok).kind == .sym "(" then
            let args ← parseArgList
            pure (CppExpr.templateCall parts isG targs [] args)
          else
            failAt "not a template expression"
        if let some te := tmplExpr? then
          return te
      if (← peekTok).kind == .sym "(" then
        let args ← parseArgList
        pure (.call parts isG args)
      else if !isG && parts.length == 1 then
        pure (.var parts.head!)
      else
        pure (.qualVar parts isG)
    | _ => failAt s!"unexpected token in expression: {tokDesc tok.kind}"

  private partial def parseBuiltinTmplExpr (tmpl : String) : ParserM CppExpr := do
    match tmpl with
    | "optional" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      if ← matchSym "::" then
        let meth ← expectIdent
        let args ← parseArgList
        if meth == "some" then
          match args with
          | [v] => pure (.optSome (some elem) v)
          | _ => failAt "optional<T>::some expects exactly 1 argument"
        else if meth == "none" then
          if args.isEmpty then pure (.optNone (some elem))
          else failAt "optional<T>::none expects 0 arguments"
        else failAt s!"unknown optional static helper '{meth}'"
      else
        let args ← parseArgList
        match args with
        | [] => pure (.optNone (some elem))
        | [v] => pure (.optSome (some elem) v)
        | _ => failAt "optional<T>(...) expects 0 or 1 argument"
    | "expected" =>
      expectSym "<"
      let okTy ← parseType
      expectSym ","
      let errTy ← parseType
      expectTemplateClose
      expectSym "::"
      let meth ← expectIdent
      let args ← parseArgList
      if meth == "ok" then
        match args with
        | [] => pure (.expOk (some okTy) (some errTy) none)
        | [v] => pure (.expOk (some okTy) (some errTy) (some v))
        | _ => failAt "expected<T, E>::ok expects 0 or 1 argument"
      else if meth == "err" then
        match args with
        | [e] => pure (.expErr (some okTy) (some errTy) e)
        | _ => failAt "expected<T, E>::err expects 1 argument"
      else failAt s!"unknown expected static helper '{meth}'"
    | "span" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      let args ← parseArgList
      match args with
      | [p, len] => pure (.spanMake (some elem) p len)
      | _ => failAt "span<T>(ptr, len) expects exactly 2 arguments"
    | "UniquePtr" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      let args ← parseArgList
      pure (.ctorCall (QualType.plain (.uniquePtr elem)) args)
    | "Array" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      let args ← parseArgList
      pure (.ctorCall (QualType.plain (.boringArray elem)) args)
    | "InplaceVector" =>
      expectSym "<"
      let elem ← parseType
      expectSym ","
      let capExpr ← withInTemplateArgExpr true parseExpr
      expectTemplateClose
      let args ← parseArgList
      match ← tryEvalParserConstNat capExpr with
      | some cap => pure (.ctorCall (QualType.plain (.inplaceVector elem cap)) args)
      | none => pure (.ctorCall (QualType.plain (.inplaceVectorExpr elem capExpr)) args)
    | "function_ref" =>
      expectSym "<"
      let retTy ← parseType
      let paramTys ← parseFnPtrParamTys
      expectTemplateClose
      let args ← parseArgList
      pure (.ctorCall (mkFnRefQualType retTy paramTys) args)
    | _ => failAt s!"unknown builtin template '{tmpl}'"

  private partial def parseLambdaExpr : ParserM CppExpr := do
    let (defCap, caps) ← parseLambdaCapturesWith parseExpr
    let params ←
      if (← peekTok).kind == .sym "(" then
        let ps ← parseParams
        for p in ps do
          if p.ty.hasAuto && p.ty.isRValRef then
            failAt "forwarding reference 'auto &&' lambda parameters are not supported in C++0"
        pure ps
      else
        pure []
    let isMutable ← matchCppKw "mutable"
    let retTy? ←
      if ← matchSym "->" then
        let rt ← parseType
        if rt.hasAuto then
          failAt "'auto' is not allowed in explicit '-> Ret' lambda return type (omit '-> auto')"
        pure (some rt)
      else
        pure none
    let body ← parseBlockStmts
    pure (.lambda defCap caps params retTy? isMutable body)

  private partial def parsePostfix : ParserM CppExpr := do
    let mut e ← parsePrimary
    while true do
      if (← peekTok).kind == .sym "." && !(← isEllipsisAt) then
        let _ ← nextTok
        if ← matchSym "~" then
          let (_, dParts) ← parseQualName
          let args ← parseArgList
          if !args.isEmpty then
            failAt "explicit destructor call takes 0 arguments"
          e := .methodCall e ("~" ++ String.intercalate "::" dParts) []
        else
          let hasTmplKw ← matchCppKw "template"
          let (isG, parts) ← parseQualName
          let qName := (if isG then "::" else "") ++ String.intercalate "::" parts
          if !isG && parts.length == 1 && (← peekTok).kind == .sym "<" then
            let fld := parts.head!
            let isKnownM := hasTmplKw || (← get).knownTemplateFns.contains fld
            let mt? ← tryBacktrack do
              let targs ← parseTemplateArgList
              if !(isKnownM || targs.any (fun | .typeArg _ => true | _ => false)) then
                failAt "not a member template call"
              let args ← parseArgList
              pure (CppExpr.methodTemplateCall e false fld targs args)
            if let some mte := mt? then
              e := mte
              continue
          if (← peekTok).kind == .sym "(" then
            e := .methodCall e qName (← parseArgList)
          else if !isG && parts.length == 1 then
            e := .field e parts.head!
          else
            failAt s!"qualified field access '.{qName}' is unsupported in C++0"
      else if ← matchSym "->" then
        if ← matchSym "~" then
          let (_, dParts) ← parseQualName
          let args ← parseArgList
          if !args.isEmpty then
            failAt "explicit destructor call takes 0 arguments"
          e := .arrowMethodCall e ("~" ++ String.intercalate "::" dParts) []
        else
          let hasTmplKw ← matchCppKw "template"
          let (isG, parts) ← parseQualName
          let qName := (if isG then "::" else "") ++ String.intercalate "::" parts
          if !isG && parts.length == 1 && (← peekTok).kind == .sym "<" then
            let fld := parts.head!
            let isKnownM := hasTmplKw || (← get).knownTemplateFns.contains fld
            let mt? ← tryBacktrack do
              let targs ← parseTemplateArgList
              if !(isKnownM || targs.any (fun | .typeArg _ => true | _ => false)) then
                failAt "not a member template call"
              let args ← parseArgList
              pure (CppExpr.methodTemplateCall e true fld targs args)
            if let some mte := mt? then
              e := mte
              continue
          if (← peekTok).kind == .sym "(" then
            e := .arrowMethodCall e qName (← parseArgList)
          else if !isG && parts.length == 1 then
            e := .arrow e parts.head!
          else
            failAt s!"qualified field access '->{qName}' is unsupported in C++0"
      else if ← matchSym "[" then
        let idx ← withInTemplateArgExpr false parseExpr
        expectSym "]"
        e := .index e idx
      else if (← peekTok).kind == .sym "(" then
        let args ← parseArgList
        e := .callExpr e args
      else
        break
    pure e

  private partial def parseUnary : ParserM CppExpr := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .sym "-" => let _ ← nextTok; pure (.unary .neg (← parseCast))
    | .sym "+" => let _ ← nextTok; pure (.unary .pos (← parseCast))
    | .sym "~" => let _ ← nextTok; pure (.unary .bitnot (← parseCast))
    | .sym "!" => let _ ← nextTok; pure (.unary .lognot (← parseCast))
    | .sym "*" => let _ ← nextTok; pure (.unary .deref (← parseCast))
    | .sym "&" => let _ ← nextTok; pure (.unary .addrOf (← parseCast))
    | .kw "sizeof" =>
      let _ ← nextTok
      if ← matchEllipsis then
        expectSym "("
        let packNm ← expectIdent
        expectSym ")"
        pure (.sizeofPack packNm)
      else if (← peekTok).kind == .sym "(" then
        let tyOpt ← tryBacktrack do
          expectSym "("
          unless ← isKnownTypeStart do failAt "not a type"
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
    | .cppKw "alignof" =>
      let _ ← nextTok
      expectSym "("
      let ty ← withInTemplateArgExpr false do
        unless ← isKnownTypeStart do
          failAt "'alignof' requires a type operand: alignof(T)"
        parseType
      expectSym ")"
      pure (.alignofTy ty)
    | .kw "offsetof" | .kw "__builtin_offsetof" =>
      let _ ← nextTok
      expectSym "("
      let ty ← parseType
      expectSym ","
      let mut fld ← expectIdent
      while ← matchSym "." do
        fld := fld ++ "." ++ (← expectIdent)
      expectSym ")"
      pure (.offsetof ty fld)
    | _ => parsePostfix

  private partial def parseCast : ParserM CppExpr := do
    if (← peekTok).kind == .sym "(" then
      let castOpt ← tryBacktrack do
        expectSym "("
        unless ← isKnownTypeStart do failAt "not a type"
        let ty ← parseType
        expectSym ")"
        let e ← parseCast
        pure (CppExpr.cast ty e)
      if let some ce := castOpt then
        return ce
    parseUnary

  private partial def parseMul : ParserM CppExpr := do
    let mut e ← parseCast
    while true do
      if ← matchSym "*" then e := .binary .mul e (← parseCast)
      else if ← matchSym "/" then e := .binary .div e (← parseCast)
      else if ← matchSym "%" then e := .binary .mod e (← parseCast)
      else break
    pure e

  private partial def parseAdd : ParserM CppExpr := do
    let mut e ← parseMul
    while true do
      if ← matchSym "+" then e := .binary .add e (← parseMul)
      else if ← matchSym "-" then e := .binary .sub e (← parseMul)
      else break
    pure e

  private partial def parseShift : ParserM CppExpr := do
    let mut e ← parseAdd
    while true do
      let inTArg := (← get).inTemplateArgExpr
      if ← matchSym "<<" then e := .binary .shl e (← parseAdd)
      else if !inTArg then
        if ← matchSym ">>" then e := .binary .shr e (← parseAdd)
        else break
      else break
    pure e

  private partial def parseRel : ParserM CppExpr := do
    let mut e ← parseShift
    while true do
      let inTArg := (← get).inTemplateArgExpr
      if ← matchSym "<" then e := .binary .lt e (← parseShift)
      else if ← matchSym "<=" then e := .binary .le e (← parseShift)
      else if ← matchSym ">=" then e := .binary .ge e (← parseShift)
      else if !inTArg then
        if ← matchSym ">" then e := .binary .gt e (← parseShift)
        else break
      else break
    pure e

  private partial def parseEq : ParserM CppExpr := do
    let mut e ← parseRel
    while true do
      if ← matchSym "==" then e := .binary .eq e (← parseRel)
      else if ← matchSym "!=" then e := .binary .ne e (← parseRel)
      else break
    pure e

  private partial def parseBitAnd : ParserM CppExpr := do
    let mut e ← parseEq
    while ← matchSym "&" do
      e := .binary .bitand e (← parseEq)
    pure e

  private partial def parseBitXor : ParserM CppExpr := do
    let mut e ← parseBitAnd
    while ← matchSym "^" do
      e := .binary .bitxor e (← parseBitAnd)
    pure e

  private partial def parseBitOr : ParserM CppExpr := do
    let mut e ← parseBitXor
    while ← matchSym "|" do
      e := .binary .bitor e (← parseBitXor)
    pure e

  private partial def parseLogAnd : ParserM CppExpr := do
    let mut e ← parseBitOr
    while ← matchSym "&&" do
      e := .binary .logand e (← parseBitOr)
    pure e

  private partial def parseLogOr : ParserM CppExpr := do
    let mut e ← parseLogAnd
    while ← matchSym "||" do
      e := .binary .logor e (← parseLogAnd)
    pure e

  public partial def parseExpr : ParserM CppExpr := do
    let c ← parseLogOr
    if ← matchSym "?" then
      let t ← parseExpr
      expectSym ":"
      let f ← parseExpr
      pure (.ternary c t f)
    else
      pure c

  public partial def parseStaticAssertArgs : ParserM (CppExpr × String) := do
    expectSym "("
    let cond ← parseExpr
    let mut msg := "static assertion failed"
    if ← matchSym "," then
      let msgTok ← nextTok
      match msgTok.kind with
      | .strLit s => msg := s
      | _ => failAt s!"expected string literal in static_assert, got {tokDesc msgTok.kind}"
    expectSym ")"
    expectSym ";"
    pure (cond, msg)

  public partial def parseUsingDecl : ParserM UsingDecl := do
    expectCppKw "using"
    if ← matchCppKw "namespace" then
      let (isG, path) ← parseQualName
      expectSym ";"
      pure (.namespaceDirective path isG)
    else
      if (← peekTok 1).kind == .sym "=" then
        let alias ← expectIdent
        expectSym "="
        let target ← parseType
        expectSym ";"
        registerKnownType alias
        pure (.typeAlias alias target)
      else
        let (isG, path) ← parseQualName
        expectSym ";"
        if let some shortNm := path.getLast? then
          registerKnownType shortNm
        pure (.symbolImport path isG)

  private partial def parseSingleAction : ParserM CppStmt := do
    if ← matchSym "++" then
      let e ← parseUnary
      match exprToLVal? e with
      | some lv => pure (.incDec lv true)
      | none => failAt "operand of '++' must be an assignable lvalue"
    else if ← matchSym "--" then
      let e ← parseUnary
      match exprToLVal? e with
      | some lv => pure (.incDec lv false)
      | none => failAt "operand of '--' must be an assignable lvalue"
    else
      let e ← parseExpr
      if ← matchSym "++" then
        match exprToLVal? e with
        | some lv => pure (.incDec lv true)
        | none => failAt "operand of '++' must be an assignable lvalue"
      else if ← matchSym "--" then
        match exprToLVal? e with
        | some lv => pure (.incDec lv false)
        | none => failAt "operand of '--' must be an assignable lvalue"
      else if let some op? ← parseCompoundAssignOp? then
        match exprToLVal? e with
        | some lv => pure (.assign lv op? (← parseExpr))
        | none => failAt "left-hand side of assignment must be an assignable lvalue"
      else
        pure (.exprStmt e)

  private partial def parseActionList : ParserM CppStmt := do
    let first ← parseSingleAction
    let mut rest : List CppStmt := []
    while ← matchSym "," do
      rest := rest ++ [← parseSingleAction]
    if rest.isEmpty then pure first
    else pure (.block (first :: rest))

  private partial def parseCallTarget : ParserM CppCallTarget := do
    if (← peekTok).kind == .ident "_" then
      let _ ← nextTok
      pure .discard
    else if ← isStmtDeclStart then
      let ty ← parseType
      let nm ← expectIdent
      pure (.decl ty nm)
    else
      let e ← parseUnary
      match exprToLVal? e with
      | some lv => pure (.lval lv)
      | none => failAt "expected assignable lvalue or declaration in multi-return target"

  private partial def parseSimpleCall : ParserM (List String × Bool × List CppExpr) := do
    let (isG, path) ← parseQualName
    let args ← parseArgList
    pure (path, isG, args)

  private partial def parseAutoOrStructBind (needSemi : Bool) : ParserM (List CppStmt) := do
    let isConst0 ← parseCvQuals
    expectCppKw "auto"
    let isConst1 ← parseCvQuals
    let isConst := isConst0 || isConst1
    let mut isRef := false
    let mut ptrCount : Nat := 0
    if ← matchSym "&&" then
      failAt "C++0 Tier 2 unsupported rvalue reference 'auto &&'"
    else if ← matchSym "&" then
      isRef := true
    else
      while ← matchSym "*" do
        ptrCount := ptrCount + 1
    if ← matchSym "[" then
      if ptrCount > 0 then
        failAt "cannot combine pointer declarator with structured bindings 'auto [...]'"
      let mut vars : List StructBindVar := []
      while true do
        let nm ← expectIdent
        vars := vars ++ [{ name := nm, isDiscard := nm == "_" }]
        if !(← matchSym ",") then break
      expectSym "]"
      expectSym "="
      let init ← parseExpr
      if needSemi then expectSym ";"
      pure [.structBindDecl isConst isRef vars init]
    else
      let mut ty : QualType := { ty := .auto, isConst }
      for _ in [:ptrCount] do
        ty := QualType.plain (.ptr ty)
      if isRef then
        ty := QualType.plain (.ref ty)
      let nm ← expectIdent
      unless ← matchSym "=" do
        failAt s!"'auto' declaration '{nm}' requires an initializer"
      let init ← parseExpr
      if needSemi then expectSym ";"
      pure [.autoDecl ty nm init]

  private partial def parseLocalVarDecls (needSemi : Bool) : ParserM (List CppStmt) := do
    let saved ← get
    let westC ← parseCvQuals
    let isAutoHere := (← peekTok).kind == .cppKw "auto"
    set saved
    if isAutoHere then
      return ← parseAutoOrStructBind needSemi
    let _ := westC
    let base ← parseBaseQualType
    let mut stmts : List CppStmt := []
    let mut more := true
    while more do
      let mut ty ← parsePtrRefChain base
      let nm ←
        if let some (fpTy, fpNm) ← tryParseNamedFnPtrDecl ty then
          ty := fpTy
          pure fpNm
        else do
          let identNm ← expectIdent
          ty ← parseArrayDims ty
          pure identNm
      if (← peekTok).kind == .sym "(" then
        let args ← parseArgList
        stmts := stmts ++ [.ctorDecl ty nm args]
      else if ← matchSym "=" then
        if ← matchSym "{" then
          let z ← parseExpr
          match z with
          | .intLit 0 _ _ => pure ()
          | _ => failAt "only '= {0}' zero-initialization is supported in brace init"
          expectSym "}"
          stmts := stmts ++ [.decl ty nm .zeroInit]
        else
          let e ← parseExpr
          stmts := stmts ++ [.decl ty nm (.expr e)]
      else
        stmts := stmts ++ [.decl ty nm .zeroInit]
      more ← matchSym ","
    if needSemi then expectSym ";"
    pure stmts

  public partial def parseBlockStmts : ParserM (List CppStmt) := do
    expectSym "{"
    let mut out : List CppStmt := []
    while !(← matchSym "}") do
      if (← peekTok).kind == .eof then
        failAt "unterminated '{' block"
      out := out ++ (← parseStmtListItem)
    pure out

  private partial def parseStmtListItem : ParserM (List CppStmt) := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .pragma _ => let _ ← nextTok; pure []
    | .cppKw "using" => pure [.usingStmt (← parseUsingDecl)]
    | .cppKw "constexpr" =>
      let _ ← nextTok
      let ty ← parseType
      let nm ← expectIdent
      expectSym "="
      let init ← parseExpr
      expectSym ";"
      tryRecordEarlyConst nm init
      if ty.hasAuto then
        pure [.autoDecl { ty with isConst := true } nm init]
      else
        pure [.decl { ty with isConst := true } nm (.expr init)]
    | .cppKw "TRY" =>
      let _ ← nextTok
      expectSym "("
      let declTy ← parseType
      let varName ← expectIdent
      expectSym ","
      let expr ← parseExpr
      expectSym ")"
      expectSym ";"
      pure [.tryStmt declTy varName expr]
    | .cppKw "TRY_VOID" =>
      let _ ← nextTok
      expectSym "("
      let expr ← parseExpr
      expectSym ")"
      expectSym ";"
      pure [.tryVoidStmt expr]
    | _ =>
      if ← isStmtDeclStart then
        parseLocalVarDecls true
      else
        pure [← parseStmt]

  private partial def parseForStmt : ParserM CppStmt := do
    expectSym "("
    -- Try C++11 range-based `for (QualType x : range)` first
    let rangeOpt ← tryBacktrack do
      let elemTy ← parseType
      let varName ← expectIdent
      expectSym ":"
      let range ← parseExpr
      expectSym ")"
      pure (elemTy, varName, range)
    if let some (elemTy, varName, range) := rangeOpt then
      let body ← parseStmt
      return .rangeFor elemTy varName range body
    let init? ←
      if ← matchSym ";" then pure none
      else if ← isStmtDeclStart then
        match ← tryBacktrack (parseLocalVarDecls false) with
        | some [s] => expectSym ";"; pure (some s)
        | some ss => expectSym ";"; pure (some (.block ss))
        | none =>
          let s ← parseActionList
          expectSym ";"
          pure (some s)
      else
        let s ← parseActionList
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
        let s ← parseActionList
        expectSym ")"
        pure (some s)
    let body ← parseStmt
    pure (.forStmt init? cond? step? body)

  private partial def parseSwitchStmt : ParserM CppStmt := do
    expectSym "("
    let scrut ← parseExpr
    expectSym ")"
    expectSym "{"
    let mut arms : List CppSwitchArm := []
    while !(← matchSym "}") do
      let mut vals : List CppExpr := []
      let mut hasDef := false
      let mut anyLbl := false
      while true do
        if ← matchKw "case" then
          anyLbl := true
          vals := vals ++ [← parseExpr]
          expectSym ":"
        else if ← matchKw "default" then
          if hasDef then failAt "duplicate 'default' label in switch"
          anyLbl := true
          expectSym ":"
          hasDef := true
        else break
      unless anyLbl do
        failAt s!"expected 'case' or 'default' in switch, got {tokDesc (← peekTok).kind}"
      let mut body : List CppStmt := []
      while (← peekTok).kind != .sym "}" && (← peekTok).kind != .kw "case" &&
          (← peekTok).kind != .kw "default" do
        if ← matchKw "fallthrough" then
          expectSym ";"
        else
          body := body ++ (← parseStmtListItem)
      arms := arms ++ [{ vals, hasDefault := hasDef, body }]
    pure (.switchStmt scrut arms)

  private partial def parseReturnStmt : ParserM CppStmt := do
    if ← matchSym ";" then
      pure (.retStmt [])
    else if let some arity := c0TupArity? (← peekTok).kind then
      let _ ← nextTok
      expectSym "("
      let _ ← parseType
      let mut es : List CppExpr := []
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

  private partial def parseIfInitStmt : ParserM (List CppStmt) := do
    if ← matchSym ";" then
      return []
    if ← matchCppKw "constexpr" then
      let ty ← parseType
      let nm ← expectIdent
      expectSym "="
      let init ← parseExpr
      expectSym ";"
      tryRecordEarlyConst nm init
      if ty.hasAuto then
        return [.autoDecl { ty with isConst := true } nm init]
      else
        return [.decl { ty with isConst := true } nm (.expr init)]
    if ← isStmtDeclStart then
      if let some ds ← tryBacktrack (do
          let ss ← parseLocalVarDecls false
          expectSym ";"
          pure ss) then
        return ds
    let s ← parseActionList
    expectSym ";"
    pure [s]

  private partial def parseIfCondDecl : ParserM (CppStmt × CppExpr) := do
    let base ← parseBaseQualType
    let ty ← parsePtrRefChain base
    let nm ← expectIdent
    expectSym "="
    let init ← parseExpr
    expectSym ")"
    pure (.decl ty nm (.expr init), .var nm)

  private partial def parseIfStmt (isCe : Bool) : ParserM CppStmt := do
    expectSym "("
    let initStmts : List CppStmt ←
      match ← tryBacktrack parseIfInitStmt with
      | some ss => pure ss
      | none => pure []
    let (condDecls, cond) : List CppStmt × CppExpr ← do
      let saved ← get
      let _ ← parseCvQuals
      let isAutoCond := (← peekTok).kind == .cppKw "auto"
      set saved
      if isAutoCond then
        let ss ← parseAutoOrStructBind false
        match ss with
        | [.autoDecl ty nm init] =>
          expectSym ")"
          pure ([.autoDecl ty nm init], .var nm)
        | _ =>
          failAt "structured binding in 'if' condition requires an init-statement ';'"
      else
        match ← tryBacktrack parseIfCondDecl with
        | some (d, c) => pure ([d], c)
        | none =>
          let c ← parseExpr
          expectSym ")"
          pure ([], c)
    let thn ← parseStmt
    let els? ← if ← matchKw "else" then pure (some (← parseStmt)) else pure none
    let ifCore :=
      if isCe then CppStmt.ifConstexprStmt cond thn els?
      else CppStmt.ifStmt cond thn els?
    let allPre := initStmts ++ condDecls
    if allPre.isEmpty then pure ifCore
    else pure (.block (allPre ++ [ifCore]))

  private partial def parseStmt : ParserM CppStmt := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .sym ";" => let _ ← nextTok; pure .empty
    | .sym "{" => pure (.block (← parseBlockStmts))
    | .kw "if" =>
      let _ ← nextTok
      let isCe ← matchCppKw "constexpr"
      parseIfStmt isCe
    | .kw "while" =>
      let _ ← nextTok
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      pure (.whileStmt cond (← parseStmt))
    | .kw "do" =>
      let _ ← nextTok
      let body ← parseStmt
      unless ← matchKw "while" do failAt "expected 'while' after 'do' body"
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.doWhileStmt body cond)
    | .kw "for" => let _ ← nextTok; parseForStmt
    | .kw "switch" => let _ ← nextTok; parseSwitchStmt
    | .kw "break" => let _ ← nextTok; expectSym ";"; pure .breakStmt
    | .kw "continue" => let _ ← nextTok; expectSym ";"; pure .continueStmt
    | .kw "goto" =>
      let _ ← nextTok
      let lbl ← expectIdent
      expectSym ";"
      pure (.gotoStmt lbl)
    | .kw "return" => let _ ← nextTok; parseReturnStmt
    | .ident "c0_assume" =>
      let _ ← nextTok; expectSym "("; let c ← parseExpr; expectSym ")"; expectSym ";"
      pure (.assumeStmt c)
    | .ident "check" =>
      let ln := tok.line
      let _ ← nextTok; expectSym "("; let c ← parseExpr; expectSym ")"; expectSym ";"
      pure (.checkStmt c ln)
    | .ident "assert" =>
      let ln := tok.line
      let _ ← nextTok; expectSym "("; let c ← parseExpr; expectSym ")"; expectSym ";"
      pure (.assertStmt c ln)
    | .kw "static" =>
      failAt ("function-local 'static' variables are unsupported in C++0 " ++
        "(use 'constexpr' or explicit state)")
    | .kw "extern" =>
      failAt "block-scoped 'extern' declarations are unsupported in C++0"
    | .kw "_Static_assert" | .kw "static_assert" =>
      let _ ← nextTok
      let (c, msg) ← parseStaticAssertArgs
      pure (.staticAssertStmt c msg)
    | .ident "C0_TIE2" | .ident "C0_TIE3" | .ident "C0_TIE4" =>
      let arity := (c0TieArity? tok.kind).getD 2
      let _ ← nextTok
      expectSym "("
      let mut tgts : List CppCallTarget := []
      for _ in [:arity] do
        tgts := tgts ++ [← parseCallTarget]
        expectSym ","
      let (fn, isG, args) ← parseSimpleCall
      expectSym ")"
      expectSym ";"
      pure (.callStmt tgts fn isG args)
    | .ident lbl =>
      if (← peekTok 1).kind == .sym ":" then
        let _ ← nextTok; let _ ← nextTok
        pure (.labelStmt lbl (← parseStmt))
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
        let (fn, isG, args) ← parseSimpleCall
        expectSym ";"
        pure (CppStmt.callStmt tgts fn isG args)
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

  -- Parameters, Classes, Enums & Top-Level Declarations

  public partial def parseParams : ParserM (List ParamDecl) := do
    expectSym "("
    if ← matchSym ")" then return []
    if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
      let _ ← nextTok; let _ ← nextTok
      return []
    let mut ps : List ParamDecl := []
    let mut more := true
    while more do
      if ← isEllipsisAt then
        failAt "C-style variadic '...' parameters are unsupported in C++0"
      let base ← parseBaseQualType
      let ty0 ← parsePtrRefChain base
      let (ty, isPack, nm?) ←
        if let some (fpTy, fpNm) ← tryParseNamedFnPtrDecl ty0 then
          pure (fpTy, false, some fpNm)
        else do
          let t ← parseTypeSuffix ty0
          let pk ← matchEllipsis
          let n? ← match (← peekTok).kind with
            | .ident s => let _ ← nextTok; pure (some s)
            | _ => pure none
          pure (t, pk, n?)
      let defVal? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
      if isPack && defVal?.isSome then
        failAt "function parameter pack cannot have a default argument"
      ps := ps ++ [{ ty, name := nm?, defaultVal := defVal?, isPack }]
      more ← matchSym ","
    expectSym ")"
    pure ps

  public partial def parseMemberInitList : ParserM (List MemberInit) := do
    if !(← matchSym ":") then return []
    let mut inits : List MemberInit := []
    let mut more := true
    while more do
      let (isG, parts) ← parseQualName
      let fld := (if isG then "::" else "") ++ String.intercalate "::" parts
      if (← peekTok).kind == .sym "<" then
        let _ ← parseTemplateArgList
      let args ← parseArgList
      inits := inits ++ [{ fieldName := fld, args }]
      more ← matchSym ","
    pure inits

end

end LeanQbe.T.Frontend.C0.Cpp
