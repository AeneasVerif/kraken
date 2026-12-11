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
# Self-Contained C++0 Recursive-Descent Parser (`LeanQbe.T.Frontend.C0.Cpp.Parser`)

Parses C++0 source strings (via `lexCpp0`) directly into the frozen `CppUnit` AST,
covering all Tier 1 grammar constructs and rejecting all Tier 2/3 constructs fail-closed
with actionable diagnostics:

* Namespaces (`namespace a::b`, reopened, global-anchored `::x`), `extern "C"` blocks and
  single declarations, `using namespace`, `using ns::sym`, `using Alias = T`, `typedef`.
* East & West `const` (`const T &`, `T const &`, `const T * const`), `nullptr`,
  `static_cast`, `reinterpret_cast`, `enum class`, `constexpr`, `static_assert`.
* `class`/`struct`/`union` (`public:`/`private:`, constructors with member-init lists,
  destructors `~C()`, `const`/`static`/`inline` methods, out-of-line `C::m`, `operator@`,
  `explicit operator bool() const`).
* Builtin templates `optional<T>`, `expected<T, E>`, `span<T>` with C++11 `>>` splitting,
  `auto`/`const auto`/`auto&`/`auto*`/`auto [a, b]`, range-`for`, `TRY`/`TRY_VOID`,
  default arguments, and `std::find`/`min`/`max`/`clamp`/`swap`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Mutually Recursive Type, Expression, Statement, and Declaration Parsers -/

mutual
  private partial def parseArrayDims (baseTy : QualType) : ParserM QualType := do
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

  private partial def parseBitWidthOpt : ParserM (Option Nat × Option CppExpr) := do
    if ← matchSym ":" then
      let we ← parseExpr
      match ← tryEvalParserConstNat we with
      | some n => pure (some n, none)
      | none => pure (none, some we)
    else pure (none, none)

  private partial def parseTemplateParamList : ParserM (List TemplateParam) := do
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

  private partial def parseTemplateArgList : ParserM (List TemplateArg) := do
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

  private partial def parseAnonFields (isUnion : Bool) : ParserM (List CppFieldDecl) := do
    expectSym "{"
    let mut fields : List CppFieldDecl := []
    while !(← matchSym "}") do
      if ← matchSym ";" then continue
      let baseTy ← parseType
      if (← peekTok).kind == .sym ";" then
        let _ ← nextTok
        fields := fields ++ [{ name := none, ty := baseTy }]
      else if (← peekTok).kind == .sym ":" then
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
            fields := fields ++ [{ name := some fnm, ty := fpTy }]
          else
            let fnm ← expectIdent
            fty ← parseArrayDims fty
            let (bw?, bwE?) ← parseBitWidthOpt
            fields := fields ++ [{
              name := some fnm, ty := fty, bitWidth := bw?, bitWidthExpr := bwE?
            }]
          more ← matchSym ","
        expectSym ";"
    let _ := isUnion
    pure fields

  private partial def parseBaseQualType : ParserM QualType := do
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
  private partial def parseFnPtrParamTys : ParserM (List QualType) := do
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
  private partial def parseTypeSuffix (start : QualType) : ParserM QualType := do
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
  private partial def tryParseNamedFnPtrDecl (retTy : QualType) :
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

  private partial def parseType : ParserM QualType := do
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

  private partial def parseExpr : ParserM CppExpr := do
    let c ← parseLogOr
    if ← matchSym "?" then
      let t ← parseExpr
      expectSym ":"
      let f ← parseExpr
      pure (.ternary c t f)
    else
      pure c

  private partial def parseStaticAssertArgs : ParserM (CppExpr × String) := do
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

  private partial def parseUsingDecl : ParserM UsingDecl := do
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

  private partial def parseBlockStmts : ParserM (List CppStmt) := do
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

  private partial def parseStmt : ParserM CppStmt := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .sym ";" => let _ ← nextTok; pure .empty
    | .sym "{" => pure (.block (← parseBlockStmts))
    | .kw "if" =>
      let _ ← nextTok
      let isCe ← matchCppKw "constexpr"
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      let thn ← parseStmt
      let els? ← if ← matchKw "else" then pure (some (← parseStmt)) else pure none
      if isCe then pure (.ifConstexprStmt cond thn els?)
      else pure (.ifStmt cond thn els?)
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

  private partial def parseParams : ParserM (List ParamDecl) := do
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

  private partial def parseMemberInitList : ParserM (List MemberInit) := do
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

  private partial def parseEnumDecl : ParserM EnumClassDecl := do
    let isScoped ←
      if ← matchCppKw "class" then pure true
      else if ← matchKw "struct" then pure true
      else pure false
    let nm? ← match (← peekTok).kind with
      | .ident s => let _ ← nextTok; registerKnownType s; pure (some s)
      | _ => pure none
    let baseTy? ← if ← matchSym ":" then pure (some (← parseType)) else pure none
    if ← matchSym ";" then
      return { name := nm?, isScoped, baseTy := baseTy?, items := [] }
    expectSym "{"
    let mut items : List EnumItem := []
    let mut nextEnumVal : Int := 0
    while !(← matchSym "}") do
      let itemNm ← expectIdent
      let val? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
      let curV ← match val? with
        | some ve =>
          let st ← get
          match evalConstInt (earlyEvalEnv st) {} 512 ve with
          | .ok ev => pure ev
          | .error _ => pure nextEnumVal
        | none => pure nextEnumVal
      nextEnumVal := curV + 1
      modify fun st =>
        let c1 := if !isScoped then st.earlyConsts.insert itemNm curV else st.earlyConsts
        let c2 := match nm? with
          | some enm => c1.insert s!"{enm}::{itemNm}" curV
          | none => c1
        { st with earlyConsts := c2 }
      items := items ++ [{ name := itemNm, val := val? }]
      if !(← matchSym ",") then
        expectSym "}"
        break
    expectSym ";"
    pure { name := nm?, isScoped, baseTy := baseTy?, items }

  private partial def parseDtorInClass (clsName : String) (curAccess : Access)
      (isStatic isInline isExplicit isConstexpr isVirtual : Bool) : ParserM DtorDecl := do
    if isStatic || isExplicit || isConstexpr then
      failAt s!"invalid qualifier on destructor '~{clsName}'"
    expectSym "~"
    let dNm ← expectIdent
    if dNm != clsName then
      failAt s!"destructor '~{dNm}' does not match class '{clsName}'"
    expectSym "("; expectSym ")"
    let mut isOverride := false
    let mut isFinal := false
    while true do
      if ← matchCppKw "override" then isOverride := true
      else if ← matchCppKw "final" then isFinal := true
      else break
    let isVirtDtor := isVirtual || isOverride || isFinal
    if ← matchSym ";" then
      pure {
        className := clsName, body := none, access := curAccess, isInline
        isVirtual := isVirtDtor, isOverride, isFinal
      }
    else if ← matchSym "=" then
      if ← matchKw "default" then
        expectSym ";"
        pure {
          className := clsName, body := some [], access := curAccess
          isInline := true, isDefaulted := true
          isVirtual := isVirtDtor, isOverride, isFinal
        }
      else match (← peekTok).kind with
      | .intLit 0 _ _ =>
        if !isVirtDtor then
          failAt s!"non-virtual destructor '~{clsName}' cannot have pure-specifier '= 0'"
        let _ ← nextTok
        expectSym ";"
        pure {
          className := clsName, body := some [], access := curAccess
          isInline := true, isVirtual := true, isOverride, isFinal, isPureVirtual := true
        }
      | _ => failAt "expected 'default' or '0' after '~Class() ='"
    else
      let body ← parseBlockStmts
      pure {
        className := clsName, body := some body, access := curAccess, isInline := true
        isVirtual := isVirtDtor, isOverride, isFinal
      }

  private partial def parseClassBody (clsName : String) (isClass isUnion : Bool)
      (baseClass : Option (Bool × List String) := none)
      (baseTemplateArgs : Option (List TemplateArg) := none) : ParserM ClassDecl := do
    expectSym "{"
    let mut curAccess : Access := if isClass then .private_ else .public_
    let mut cd : ClassDecl := { name := clsName, isClass, isUnion, baseClass, baseTemplateArgs }
    while !(← matchSym "}") do
      let tok ← peekTok
      if tok.kind == .eof then failAt s!"unterminated class/struct '{clsName}'"
      if ← matchSym ";" then continue
      if ← matchCppKw "public" then expectSym ":"; curAccess := .public_; continue
      if ← matchCppKw "protected" then expectSym ":"; curAccess := .protected_; continue
      if ← matchCppKw "private" then expectSym ":"; curAccess := .private_; continue
      -- Member function template `template<typename F, ...> Ret meth(...) [const] { ... }`
      if ← matchCppKw "template" then
        let savedTp := (← get).activeTypeParams
        let savedInTmpl := (← get).inTemplateDecl
        modify fun st => { st with inTemplateDecl := true }
        let mTParams ← parseTemplateParamList
        let mut isStatic := false
        let mut isInline := false
        let mut isConstexpr := false
        while true do
          if ← matchKw "static" then isStatic := true
          else if ← matchKw "inline" then isInline := true
          else if ← matchKw "__inline__" then isInline := true
          else if ← matchCppKw "constexpr" then isConstexpr := true
          else break
        let retTy ← parseType
        let mNm ← expectIdent
        registerTemplateFn mNm
        let params ← parseParams
        let isConst ← matchKw "const"
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
        let md : MethodDecl := {
          name := mNm, retTy, params, body := body?, access := curAccess
          isConst, isStatic, isInline := isInline || isConstexpr || body?.isSome, isConstexpr
        }
        cd := { cd with templateMethods := cd.templateMethods ++ [(mTParams, md)] }
        continue
      -- Class-body `static_assert(cond, "msg");`
      if tok.kind == .kw "static_assert" || tok.kind == .kw "_Static_assert" then
        let _ ← nextTok
        let sa ← parseStaticAssertArgs
        cd := { cd with staticAsserts := cd.staticAsserts ++ [sa] }
        continue
      -- Class-body `using Alias = T;` or inheriting constructor `using Base::Base;`
      if ← matchCppKw "using" then
        if (← peekTok 1).kind == .sym "=" then
          let alias ← expectIdent
          expectSym "="
          let tgt ← parseType
          expectSym ";"
          registerKnownType alias
          registerKnownType s!"{clsName}::{alias}"
          cd := { cd with typeAliases := cd.typeAliases ++ [(alias, tgt)] }
        else
          let (isG, qpath) ← parseQualName
          expectSym ";"
          if qpath.length >= 2 && qpath.getLast! == qpath[qpath.length - 2]! then
            cd := { cd with inheritBaseCtors := cd.inheritBaseCtors ++ [(isG, qpath.dropLast)] }
          else
            failAt ("unsupported class-scope 'using' declaration " ++
              "(expected 'using Alias = T;' or 'using Base::Base;')")
        continue
      -- Class-body `typedef`
      if ← matchKw "typedef" then
        let tds ← parseTypedefDecl
        for td in tds do
          match td with
          | .typedefDecl anm _ => registerKnownType s!"{clsName}::{anm}"
          | .classDecl scd => registerKnownType s!"{clsName}::{scd.name}"
          | .enumDecl sed =>
            if let some enm := sed.name then registerKnownType s!"{clsName}::{enm}"
          | _ => pure ()
        cd := { cd with nestedDecls := cd.nestedDecls ++ tds }
        continue
      -- Nested `class Sub { ... };`
      if ← matchCppKw "class" then
        let ds ← parseClassOrStructDecl true false
        for nd in ds do
          if let .classDecl scd := nd then registerKnownType s!"{clsName}::{scd.name}"
        cd := { cd with nestedDecls := cd.nestedDecls ++ ds }
        continue
      -- Nested `struct Sub { ... };` or `union Sub { ... };`
      if tok.kind == .kw "struct" || tok.kind == .kw "union" then
        let isU := tok.kind == .kw "union"
        let isSubDef := ((← peekTok 1).kind matches .ident _) &&
          ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";" ||
           (!isU && ((← peekTok 2).kind == .sym ":" || (← peekTok 2).kind == .cppKw "final")))
        if isSubDef then
          if let some ds ← tryBacktrack (do let _ ← nextTok; parseClassOrStructDecl false isU) then
            for nd in ds do
              if let .classDecl scd := nd then registerKnownType s!"{clsName}::{scd.name}"
            cd := { cd with nestedDecls := cd.nestedDecls ++ ds }
            continue
      -- Nested `enum [class] E { ... };`
      if tok.kind == .kw "enum" then
        let isEnumDef := (← peekTok 1).kind == .cppKw "class" ||
          (← peekTok 1).kind == .kw "struct" ||
          (← peekTok 1).kind == .sym "{" ||
          (((← peekTok 1).kind matches .ident _) &&
            ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ":" ||
             (← peekTok 2).kind == .sym ";"))
        if isEnumDef then
          let _ ← nextTok
          let ed ← parseEnumDecl
          if let some enm := ed.name then registerKnownType s!"{clsName}::{enm}"
          cd := { cd with nestedDecls := cd.nestedDecls ++ [.enumDecl ed] }
          continue
      -- Leading member qualifiers (including `virtual` and inline attributes)
      let mut isStatic := false
      let mut isInline := false
      let mut isExplicit := false
      let mut isConstexpr := false
      let mut isVirtual := false
      let mut inlAttr : CppInlineAttr := .auto
      while true do
        let a ← parseInlineAttrs
        if a != .auto then inlAttr ← mergeInlineAttr inlAttr a
        else if ← matchKw "static" then isStatic := true
        else if ← matchKw "inline" then isInline := true
        else if ← matchKw "__inline__" then isInline := true
        else if ← matchCppKw "explicit" then isExplicit := true
        else if ← matchCppKw "constexpr" then isConstexpr := true
        else if ← matchCppKw "virtual" then isVirtual := true
        else break
      checkForbiddenKw (← peekTok)
      -- Destructor `[virtual] [inline] ~Cls() [override] [final]`
      if (← peekTok).kind == .sym "~" then
        let dt ← parseDtorInClass clsName curAccess isStatic isInline isExplicit isConstexpr
          isVirtual
        cd := { cd with dtor := some { dt with inlineAttr := inlAttr } }
        continue
      if isConstexpr && isVirtual then
        failAt "'constexpr' member cannot be 'virtual'"
      -- `explicit operator bool() const`
      if (← peekTok).kind == .cppKw "operator" then
        if isVirtual then
          failAt "virtual operator overloading is unsupported in C++0"
        let _ ← nextTok
        let op ← parseOverloadOp
        let params ← parseParams
        let isConst ← matchKw "const"
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        let op' := refineOpArity op true params.length
        cd := {
          cd with
          operators := cd.operators ++ [{
            op := op', retTy := QualType.plain .bool, params, body := body?
            access := curAccess, isConst, isStatic
            isInline := isInline || isConstexpr, inlineAttr := inlAttr, isExplicit
          }]
        }
        continue
      -- Constructor `Cls(params) [: inits] { ... }`
      if (← peekTok).kind == .ident clsName && (← peekTok 1).kind == .sym "(" then
        if isVirtual then
          failAt s!"constructor '{clsName}::{clsName}' cannot be 'virtual'"
        let _ ← nextTok
        let params ← parseParams
        let inits ← parseMemberInitList
        let newCtor ←
          if ← matchSym ";" then
            pure {
              className := clsName, params, inits, body := none
              access := curAccess, isExplicit, isInline := isInline || isConstexpr : CtorDecl
            }
          else if ← matchSym "=" then
            if ← matchKw "default" then
              expectSym ";"
              pure {
                className := clsName, params, inits, body := some []
                access := curAccess, isExplicit, isInline := true, isDefaulted := true
              }
            else if ← matchCppKw "delete" then
              expectSym ";"
              pure {
                className := clsName, params, inits, body := none
                access := curAccess, isExplicit, isDeleted := true
              }
            else failAt "expected 'default' or 'delete' after constructor '='"
          else
            let body ← parseBlockStmts
            pure {
              className := clsName, params, inits, body := some body
              access := curAccess, isExplicit, isInline := true
            }
        cd := { cd with ctors := cd.ctors ++ [{ newCtor with inlineAttr := inlAttr }] }
        continue
      -- Either member operator (including `operator=`), member method, `constexpr`, or data field
      let memberBase ← parseBaseQualType
      let memberTy ← parsePtrRefChain memberBase
      if ← matchCppKw "operator" then
        if ← matchSym "=" then
          if isVirtual then
            failAt "virtual operator overloading is unsupported in C++0"
          let params ← parseParams
          let [param] := params
            | failAt s!"'{clsName}::operator=' expects exactly 1 parameter, got {params.length}"
          let newAop ←
            if ← matchSym ";" then
              pure {
                className := clsName, retTy := memberTy, param
                body := none, access := curAccess
                isInline := isInline || isConstexpr : AssignOpDecl
              }
            else if ← matchSym "=" then
              if ← matchKw "default" then
                expectSym ";"
                pure {
                  className := clsName, retTy := memberTy, param, body := some []
                  access := curAccess, isInline := true, isDefaulted := true
                }
              else if ← matchCppKw "delete" then
                expectSym ";"
                pure {
                  className := clsName, retTy := memberTy, param, body := none
                  access := curAccess, isDeleted := true
                }
              else failAt "expected 'default' or 'delete' after 'operator=(...) ='"
            else
              let body ← parseBlockStmts
              pure {
                className := clsName, retTy := memberTy, param, body := some body
                access := curAccess, isInline := true
              }
          cd := { cd with assignOps := cd.assignOps ++ [newAop] }
          continue
        let op ← parseOverloadOp
        let params ← parseParams
        let isConst ← matchKw "const"
        if op == .call then
          if isStatic then
            failAt s!"'operator()' in '{clsName}' cannot be static"
          let mut isOverride := false
          let mut isFinal := false
          while true do
            if ← matchCppKw "override" then isOverride := true
            else if ← matchCppKw "final" then isFinal := true
            else break
          inlAttr ← mergeInlineAttr inlAttr (← parseInlineAttrs)
          checkForbiddenKw (← peekTok) (allowDelete := true)
          let isVirtM := isVirtual || isOverride || isFinal
          let mut isPureVirtual := false
          let mut isDel := false
          let body? ←
            if ← matchSym ";" then pure none
            else if ← matchSym "=" then
              let zTok ← nextTok
              match zTok.kind with
              | .intLit 0 _ _ =>
                if !isVirtM then
                  failAt s!"non-virtual '{clsName}::operator()' cannot have '= 0'"
                isPureVirtual := true; expectSym ";"; pure none
              | .cppKw "delete" => expectSym ";"; isDel := true; pure none
              | _ => failAt s!"expected '0' or 'delete' after '=' on '{clsName}::operator()'"
            else pure (some (← parseBlockStmts))
          if isVirtM || isDel then
            cd := {
              cd with
              methods := cd.methods ++ [{
                name := "__op_call", retTy := memberTy, params, body := body?
                access := curAccess, isConst, isStatic := false
                isInline := isInline || isConstexpr, inlineAttr := inlAttr
                isConstexpr, isDeleted := isDel
                isVirtual := isVirtM, isOverride, isFinal, isPureVirtual
              }]
            }
          else
            cd := {
              cd with
              operators := cd.operators ++ [{
                op := .call, retTy := memberTy, params, body := body?
                access := curAccess, isConst, isStatic := false
                isInline := isInline || isConstexpr, inlineAttr := inlAttr, isExplicit
              }]
            }
          continue
        if isVirtual then
          failAt "virtual operator overloading is unsupported in C++0"
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        let op' := refineOpArity op true params.length
        cd := {
          cd with
          operators := cd.operators ++ [{
            op := op', retTy := memberTy, params, body := body?
            access := curAccess, isConst, isStatic
            isInline := isInline || isConstexpr, inlineAttr := inlAttr, isExplicit
          }]
        }
        continue
      -- Anonymous nested struct/union or anonymous bitfield `: 0`
      if (← peekTok).kind == .sym ";" then
        if isVirtual then failAt "data member cannot be 'virtual'"
        let _ ← nextTok
        cd := {
          cd with fields := cd.fields ++ [{ name := none, ty := memberTy, access := curAccess }]
        }
        continue
      if (← peekTok).kind == .sym ":" then
        if isVirtual then failAt "bitfield member cannot be 'virtual'"
        let (bw?, bwE?) ← parseBitWidthOpt
        expectSym ";"
        cd := {
          cd with
          fields := cd.fields ++ [{
            name := none, ty := memberTy, bitWidth := bw?, bitWidthExpr := bwE?, access := curAccess
          }]
        }
        continue
      if (← peekTok).kind == .sym "(" && (← peekTok 1).kind == .sym "*" then
        if let some (fpTy, fpNm) ← tryParseNamedFnPtrDecl memberTy then
          if isStatic then
            failAt (s!"non-constexpr static data member '{clsName}::{fpNm}' is unsupported " ++
              "in C++0 (use 'static constexpr' or pass explicit state via 'T&'/'T*')")
          if ← matchSym "=" then
            let defE ← parseExpr
            cd := { cd with fieldDefaults := cd.fieldDefaults ++ [(fpNm, defE)] }
          cd := {
            cd with
            fields := cd.fields ++ [{ name := some fpNm, ty := fpTy, access := curAccess }]
          }
          expectSym ";"
          continue
      let nm ← expectIdent
      if (← peekTok).kind == .sym "(" then
        if isVirtual && isStatic then
          failAt s!"method '{clsName}::{nm}' cannot be both 'static' and 'virtual'"
        let params ← parseParams
        let isConst ← matchKw "const"
        let mut isOverride := false
        let mut isFinal := false
        while true do
          if ← matchCppKw "override" then isOverride := true
          else if ← matchCppKw "final" then isFinal := true
          else break
        inlAttr ← mergeInlineAttr inlAttr (← parseInlineAttrs)
        if (isOverride || isFinal) && isStatic then
          failAt s!"static method '{clsName}::{nm}' cannot be marked 'override' or 'final'"
        checkForbiddenKw (← peekTok) (allowDelete := true)
        let isVirtM := isVirtual || isOverride || isFinal
        let mut isPureVirtual := false
        let mut isDel := false
        let body? ←
          if ← matchSym ";" then pure none
          else if ← matchSym "=" then
            let zTok ← nextTok
            match zTok.kind with
            | .intLit 0 _ _ =>
              if !isVirtM then
                failAt s!"non-virtual method '{clsName}::{nm}' cannot have pure-specifier '= 0'"
              isPureVirtual := true
              expectSym ";"
              pure none
            | .cppKw "delete" =>
              expectSym ";"
              isDel := true
              pure none
            | _ =>
              failAt s!"expected '0' or 'delete' after '=' on method '{clsName}::{nm}'"
          else pure (some (← parseBlockStmts))
        if isConstexpr && isStatic then
          tryRecordEarlyConstexprFn nm memberTy params body?
          tryRecordEarlyConstexprFn s!"{clsName}::{nm}" memberTy params body?
        cd := {
          cd with
          methods := cd.methods ++ [{
            name := nm, retTy := memberTy, params, body := body?
            access := curAccess, isConst, isStatic
            isInline := isInline || isConstexpr, inlineAttr := inlAttr
            isConstexpr, isDeleted := isDel
            isVirtual := isVirtM, isOverride, isFinal, isPureVirtual
          }]
        }
      else if isConstexpr then
        expectSym "="
        let init ← parseExpr
        expectSym ";"
        tryRecordEarlyConst nm init
        tryRecordEarlyConst s!"{clsName}::{nm}" init
        cd := {
          cd with
          consts := cd.consts ++ [{
            name := nm, ty := memberTy, init, access := curAccess, isStatic
          }]
        }
      else
        if isVirtual then
          failAt s!"data member '{clsName}::{nm}' cannot be 'virtual'"
        if isStatic then
          failAt (s!"non-constexpr static data member '{clsName}::{nm}' is unsupported in C++0 " ++
            "(use 'static constexpr' or pass explicit state via 'T&'/'T*')")
        let fty ← parseArrayDims memberTy
        let (bw?, bwE?) ← parseBitWidthOpt
        if ← matchSym "=" then
          let defE ← parseExpr
          cd := { cd with fieldDefaults := cd.fieldDefaults ++ [(nm, defE)] }
        cd := {
          cd with
          fields := cd.fields ++ [{
            name := some nm, ty := fty, bitWidth := bw?, bitWidthExpr := bwE?, access := curAccess
          }]
        }
        while ← matchSym "," do
          let fty2Raw ← parsePtrRefChain memberBase
          let nm2 ← expectIdent
          let fty2 ← parseArrayDims fty2Raw
          let (bw2?, bwE2?) ← parseBitWidthOpt
          cd := {
            cd with
            fields := cd.fields ++ [{
              name := some nm2, ty := fty2, bitWidth := bw2?, bitWidthExpr := bwE2?
              access := curAccess
            }]
          }
        expectSym ";"
    expectSym ";"
    pure cd

  private partial def parseBaseSpecListWithTmpl :
      ParserM (List BaseSpec × Option (List TemplateArg)) := do
    let mut specs : List BaseSpec := []
    let mut firstTArgs? : Option (List TemplateArg) := none
    let mut more := true
    while more do
      let mut isVirt := false
      let mut acc? : Option Access := none
      while true do
        if ← matchCppKw "virtual" then isVirt := true
        else if ← matchCppKw "public" then acc? := some .public_
        else if ← matchCppKw "protected" then acc? := some .protected_
        else if ← matchCppKw "private" then acc? := some .private_
        else break
      let (isG, bPath) ← parseQualName
      if (← peekTok).kind == .sym "<" then
        let targs ← parseTemplateArgList
        if specs.isEmpty then firstTArgs? := some targs
      specs := specs ++ [{
        access := acc?, isVirtual := isVirt, basePath := bPath, isGlobal := isG
      }]
      more ← matchSym ","
    pure (specs, firstTArgs?)

  private partial def parseClassOrStructDecl (isClass isUnion : Bool) : ParserM (List CppDecl) := do
    let clsName ← expectIdent
    registerKnownType clsName
    if ← matchSym ";" then
      return [.classDecl { name := clsName, isClass, isUnion, isForwardDecl := true }]
    let isFinal ← matchCppKw "final"
    let (bases, baseTArgs?) ←
      if ← matchSym ":" then parseBaseSpecListWithTmpl else pure ([], none)
    if isUnion && !bases.isEmpty then
      failAt s!"union '{clsName}' cannot inherit from a base class"
    if ← matchSym ";" then
      failAt s!"forward declaration of '{clsName}' cannot specify 'final' or base classes"
    let baseCls? := bases.head?.map fun b => (b.isGlobal, b.basePath)
    let cd ← parseClassBody clsName isClass isUnion baseCls? baseTArgs?
    pure [.classDecl { cd with isFinal, bases }]

  private partial def parseTypedefDecl : ParserM (List CppDecl) := do
    if (← peekTok).kind == .kw "struct" || (← peekTok).kind == .kw "union" then
      let isUnion := (← peekTok).kind == .kw "union"
      let _ ← nextTok
      let tag? ← match (← peekTok).kind with
        | .ident s =>
          if (← peekTok 1).kind == .sym "{" then let _ ← nextTok; pure (some s)
          else pure none
        | _ => pure none
      if (← peekTok).kind == .sym "{" then
        let flds ← parseAnonFields isUnion
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        if let some tag := tag? then registerKnownType tag
        let sd : ClassDecl := {
          name := tag?.getD alias, isClass := false, isUnion, fields := flds
        }
        if tag?.isSome && tag? != some alias then
          pure [.classDecl sd, .typedefDecl alias (QualType.plain
            (if isUnion then .unionTag [tag?.get!] false else .structTag [tag?.get!] false))]
        else
          pure [.classDecl sd]
      else
        let (isG, path) ← parseQualName
        let base := QualType.plain (if isUnion then .unionTag path isG else .structTag path isG)
        let ty ← parsePtrRefChain base
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        pure [.typedefDecl alias ty]
    else if ← matchKw "enum" then
      let tag? ← match (← peekTok).kind with
        | .ident s =>
          if (← peekTok 1).kind == .sym "{" then let _ ← nextTok; pure (some s)
          else pure none
        | _ => pure none
      if (← peekTok).kind == .sym "{" then
        expectSym "{"
        let mut items : List EnumItem := []
        while !(← matchSym "}") do
          let itemNm ← expectIdent
          let val? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
          items := items ++ [{ name := itemNm, val := val? }]
          if !(← matchSym ",") then expectSym "}"; break
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        pure [.enumDecl { name := tag?.orElse (fun () => some alias), isScoped := false, items }]
      else
        let (isG, path) ← parseQualName
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        pure [.typedefDecl alias (QualType.plain (.enumTag path isG))]
    else
      let base ← parseBaseQualType
      let ty0 ← parsePtrRefChain base
      if let some (fpTy, alias) ← tryParseNamedFnPtrDecl ty0 then
        expectSym ";"
        registerKnownType alias
        pure [.typedefDecl alias fpTy]
      else
        let ty ← parseTypeSuffix ty0
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        pure [.typedefDecl alias ty]

  private partial def parseConstTableTail (isStatic isInline isConst : Bool)
      (elemTy : QualType) (name : String) : ParserM (List CppDecl) := do
    if isInline then failAt s!"unexpected 'inline' on array '{name}'"
    if !isConst && !elemTy.isConst then
      failAt s!"mutable global array '{name}' is unsupported in C++0; use 'static const'"
    let _ := isStatic
    expectSym "["
    let lenExpr? ← if ← matchSym "]" then pure none
      else let e ← parseExpr; expectSym "]"; pure (some e)
    expectSym "="
    let mut items : List CppExpr := []
    let mut strInit? : Option String := none
    if ← matchSym "{" then
      while !(← matchSym "}") do
        items := items ++ [← parseExpr]
        if !(← matchSym ",") then expectSym "}"; break
    else
      match (← peekTok).kind with
      | .strLit s => let _ ← nextTok; strInit? := some s
      | _ => failAt s!"expected initializer list or string literal for '{name}'"
    expectSym ";"
    pure [.constTable { elemTy, name, lenExpr := lenExpr?, init := items, strInit := strInit? }]

  private partial def parseFnOrOutOfLine (isExternC : Bool) : ParserM (List CppDecl) := do
    let mut isStatic := false
    let mut isInline := false
    let mut isExtern := false
    let mut isConstexpr := false
    let mut inlAttr : CppInlineAttr := .auto
    while true do
      let a ← parseInlineAttrs
      if a != .auto then inlAttr ← mergeInlineAttr inlAttr a
      else if ← matchKw "static" then isStatic := true
      else if ← matchKw "inline" then isInline := true
      else if ← matchKw "__inline__" then isInline := true
      else if ← matchKw "extern" then isExtern := true
      else if ← matchCppKw "constexpr" then isConstexpr := true
      else break
    checkForbiddenKw (← peekTok)
    if isConstexpr then
      if let some ceDecl ← tryBacktrack (do
          let ty ← parseType
          let nm ← expectIdent
          expectSym "="
          let init ← parseExpr
          expectSym ";"
          pure (nm, ty, init)) then
        let (nm, ty, init) := ceDecl
        tryRecordEarlyConst nm init
        return [.constexprDecl { name := nm, ty, init, isStatic }]
    -- Out-of-line destructor `Cls::~Cls() { ... }` or constructor `Cls::Cls(...)`
    let oolCtorDtor? ← tryBacktrack do
      let (_, qpath) ← parseQualName
      if ← matchSym "::" then
        if ← matchSym "~" then
          let dNm ← expectIdent
          expectSym "("; expectSym ")"
          let body ← parseBlockStmts
          pure (CppDecl.outOfLineDtor qpath
            { className := dNm, body := some body, isInline })
        else failAt "not out-of-line dtor"
      else if qpath.length >= 2 && qpath.getLast! == qpath[qpath.length - 2]! &&
              (← peekTok).kind == .sym "(" then
        let clsPath := qpath.dropLast
        let clsNm := qpath.getLast!
        let params ← parseParams
        let inits ← parseMemberInitList
        let body ← parseBlockStmts
        pure (CppDecl.outOfLineCtor clsPath
          { className := clsNm, params, inits, body := some body, isInline })
      else failAt "not out-of-line ctor/dtor"
    if let some d := oolCtorDtor? then
      return [d]
    -- Return type (including `(T0, T1)` multi-return)
    let retTy : QualType ←
      if (← peekTok).kind == .sym "(" then
        expectSym "("
        let t0 ← parseType
        let mut ts := [t0]
        while ← matchSym "," do
          ts := ts ++ [← parseType]
        expectSym ")"
        pure (QualType.plain (.tuple ts))
      else
        parseType
    -- Free operator `Ret operator@(Params) { ... }`
    if ← matchCppKw "operator" then
      let op ← parseOverloadOp
      let params ← parseParams
      let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
      let op' := refineOpArity op false params.length
      return [.operatorDecl {
        op := op', retTy, params, body := body?
        isStatic := isStatic || isConstexpr, isInline := isInline || isConstexpr
        inlineAttr := inlAttr
      }]
    -- C-style function returning a function pointer: `Ret (*fn(Params))(FpParams) { ... }`
    if (← peekTok).kind == .sym "(" && (← peekTok 1).kind == .sym "*" then
      if let some (fnPath, fnParams, fpParams) ← tryBacktrack (do
          expectSym "("
          expectSym "*"
          let (_, np) ← parseQualName
          let ps ← parseParams
          expectSym ")"
          let fps ← parseFnPtrParamTys
          pure (np, ps, fps)) then
        let (qualClass?, fnName) :=
          if fnPath.length == 1 then (none, fnPath.head!)
          else (some fnPath.dropLast, fnPath.getLast!)
        let isConstMethod ← matchKw "const"
        checkForbiddenKw (← peekTok) (allowDelete := true)
        let pragmas := (← get).pendingPragmas
        modify fun st => { st with pendingPragmas := [] }
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        let fullRetTy := QualType.plain (.fnPtr retTy fpParams)
        let effInline := isInline || (isConstexpr && !isExternC)
        let effStatic := isStatic || (isConstexpr && qualClass?.isNone && !isExternC)
        return [.fnDecl {
          name := fnName, qualClass := qualClass?, isStatic := effStatic, isInline := effInline
          isExternC, isConstMethod, isConstexpr, isDeleted := false
          retTy := fullRetTy, params := fnParams, body := body?, pragmas
        }]
    let (_, namePath) ← parseQualName
    -- Out-of-line member operator `Ret Cls::operator@(Params) [const] { ... }` or `operator=`
    if (← peekTok).kind == .sym "::" && (← peekTok 1).kind == .cppKw "operator" then
      let _ ← nextTok; let _ ← nextTok
      if ← matchSym "=" then
        let params ← parseParams
        let [param] := params
          | failAt "out-of-line 'operator=' expects exactly 1 parameter"
        let body ← parseBlockStmts
        let clsNm := namePath.getLastD ""
        return [.outOfLineAssignOp namePath {
          className := clsNm, retTy, param, body := some body, isInline := true
        }]
      let op ← parseOverloadOp
      let params ← parseParams
      let isConst ← matchKw "const"
      let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
      let op' := refineOpArity op true params.length
      return [.operatorDecl {
        op := op', qualClass := some namePath, retTy, params, body := body?
        isConst, isStatic, isInline := isInline || isConstexpr, inlineAttr := inlAttr
      }]
    let (qualClass?, fnName) :=
      if namePath.length == 1 then (none, namePath.head!)
      else (some namePath.dropLast, namePath.getLast!)
    if (← peekTok).kind == .sym "[" then
      if qualClass?.isSome then failAt "qualified array declaration is not supported"
      return ← parseConstTableTail isStatic (isInline && !isConstexpr)
        (retTy.isConst || isConstexpr) retTy fnName
    let nextK := (← peekTok).kind
    if nextK == .sym "=" || nextK == .sym ";" || nextK == .sym "," then
      failAt (s!"top-level mutable global variable '{fnName}' is unsupported in C++0 " ++
        "(use 'constexpr' for constants or pass explicit state pointer/ref)")
    let params ← parseParams
    let isConstMethod ← matchKw "const"
    inlAttr ← mergeInlineAttr inlAttr (← parseInlineAttrs)
    checkForbiddenKw (← peekTok) (allowDelete := true)
    let pragmas := (← get).pendingPragmas
    modify fun st => { st with pendingPragmas := [] }
    let mut isDel := false
    let body? ←
      if ← matchSym ";" then pure none
      else if ← matchSym "=" then
        if ← matchCppKw "delete" then
          expectSym ";"
          isDel := true
          pure none
        else failAt "expected 'delete' after function '='"
      else pure (some (← parseBlockStmts))
    let _ := isExtern
    let effInline := isInline || (isConstexpr && !isExternC)
    let effStatic := isStatic || (isConstexpr && qualClass?.isNone && !isExternC)
    if isConstexpr && qualClass?.isNone then
      tryRecordEarlyConstexprFn fnName retTy params body?
    pure [.fnDecl {
      name := fnName, qualClass := qualClass?, isStatic := effStatic, isInline := effInline
      inlineAttr := inlAttr, isExternC, isConstMethod, isConstexpr, isDeleted := isDel
      retTy, params, body := body?, pragmas
    }]

  private partial def parseTemplateTopDecl (inExternC : Bool) : ParserM (List CppDecl) := do
    if inExternC then
      failAt "templates cannot be declared inside 'extern \"C\"'"
    -- Explicit instantiation `template struct Foo<u32>;` / `template class Foo<u32>;`
    if (← peekTok).kind != .sym "<" then
      let isExplicitCls ← do
        if ← matchKw "struct" then pure true
        else matchCppKw "class"
      if isExplicitCls then
        let (isG, parts) ← parseQualName
        let targs ← parseTemplateArgList
        expectSym ";"
        return [.templateExplicitInst parts isG targs false]
      failAt "expected '<' after 'template'"
    let savedTp := (← get).activeTypeParams
    let savedInTmpl := (← get).inTemplateDecl
    modify fun st => { st with inTemplateDecl := true }
    try
      let tparams ← parseTemplateParamList
      -- Alias template: `template<...> using Alias = Target;`
      if ← matchCppKw "using" then
        let alias ← expectIdent
        expectSym "="
        let tgt ← parseType
        expectSym ";"
        registerTemplateType alias
        modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
        return [.templateAliasDecl tparams alias tgt]
      -- Class / struct / union template (primary, partial, or explicit spec)
      let tok ← peekTok
      let isClsOrStruct := tok.kind == .cppKw "class" || tok.kind == .kw "struct" ||
        tok.kind == .kw "union"
      let isClassDeclHead ←
        if !isClsOrStruct then pure false
        else if tok.kind == .cppKw "class" then pure true
        else
          let t1 ← peekTok 1
          let t2 ← peekTok 2
          pure ((t1.kind matches .ident _) &&
            (t2.kind == .sym "{" || t2.kind == .sym ";" || t2.kind == .sym ":" ||
             t2.kind == .sym "<" || t2.kind == .cppKw "final"))
      if isClassDeclHead then
        let isClass := tok.kind == .cppKw "class"
        let isUnion := tok.kind == .kw "union"
        let _ ← nextTok
        let clsName ← expectIdent
        registerTemplateType clsName
        let specArgs? ← if (← peekTok).kind == .sym "<" then
            pure (some (← parseTemplateArgList))
          else pure none
        if ← matchSym ";" then
          modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
          return [.templateClassDecl tparams specArgs?
            { name := clsName, isClass, isUnion, isForwardDecl := true }]
        let isFinal ← matchCppKw "final"
        let (bases, baseTArgs?) ←
          if ← matchSym ":" then parseBaseSpecListWithTmpl else pure ([], none)
        if isUnion && !bases.isEmpty then
          failAt s!"union '{clsName}' cannot inherit from a base class"
        let baseCls? := bases.head?.map fun b => (b.isGlobal, b.basePath)
        let cd ← parseClassBody clsName isClass isUnion baseCls? baseTArgs?
        modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
        return [.templateClassDecl tparams specArgs? { cd with isFinal, bases }]
      -- Function template / out-of-line template member / ctor / dtor / operator
      let mut isStatic := false
      let mut isInline := false
      let mut isConstexpr := false
      let mut inlAttr : CppInlineAttr := .auto
      while true do
        let a ← parseInlineAttrs
        if a != .auto then inlAttr ← mergeInlineAttr inlAttr a
        else if ← matchKw "static" then isStatic := true
        else if ← matchKw "inline" then isInline := true
        else if ← matchKw "__inline__" then isInline := true
        else if ← matchCppKw "constexpr" then isConstexpr := true
        else break
      checkForbiddenKw (← peekTok)
      -- Out-of-line template ctor/dtor: `template<...> Foo<T, N>::Foo(...)` / `Foo<T, N>::~Foo()`
      let oolCtorDtor? ← tryBacktrack do
        let (_, qpath) ← parseQualName
        let clsArgs ← parseTemplateArgList
        expectSym "::"
        if ← matchSym "~" then
          let dNm ← expectIdent
          expectSym "("; expectSym ")"
          let body ← parseBlockStmts
          pure (CppDecl.templateOutOfLineDtor tparams qpath clsArgs
            { className := dNm, body := some body, isInline := true })
        else if (← peekTok).kind == .ident (qpath.getLastD "") &&
            (← peekTok 1).kind == .sym "(" then
          let clsNm ← expectIdent
          let params ← parseParams
          let inits ← parseMemberInitList
          let body ← parseBlockStmts
          pure (CppDecl.templateOutOfLineCtor tparams qpath clsArgs
            { className := clsNm, params, inits, body := some body, isInline := true })
        else failAt "not out-of-line template ctor/dtor"
      if let some d := oolCtorDtor? then
        modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
        return [d]
      let retTy : QualType ←
        if (← peekTok).kind == .sym "(" then
          expectSym "("
          let t0 ← parseType
          let mut ts := [t0]
          while ← matchSym "," do ts := ts ++ [← parseType]
          expectSym ")"
          pure (QualType.plain (.tuple ts))
        else parseType
      -- Free template operator `template<...> Ret operator@(params) { ... }`
      if ← matchCppKw "operator" then
        let op ← parseOverloadOp
        let params ← parseParams
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        let op' := refineOpArity op false params.length
        modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
        return [.templateOperatorDecl tparams none {
          op := op', retTy, params, body := body?
          isStatic := isStatic || isConstexpr, isInline := isInline || isConstexpr
        }]
      let (_, namePath) ← parseQualName
      if (← peekTok).kind == .sym "<" then
        let targs ← parseTemplateArgList
        if ← matchSym "::" then
          -- Out-of-line template `operator=` / `operator@` / method
          if ← matchCppKw "operator" then
            if ← matchSym "=" then
              let params ← parseParams
              let [param] := params
                | failAt "out-of-line template 'operator=' expects exactly 1 parameter"
              let body ← parseBlockStmts
              let clsNm := namePath.getLastD ""
              modify fun st =>
                { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
              return [.templateOutOfLineAssignOp tparams namePath targs {
                className := clsNm, retTy, param, body := some body, isInline := true
              }]
            let op ← parseOverloadOp
            let params ← parseParams
            let isConst ← matchKw "const"
            let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
            let op' := refineOpArity op true params.length
            modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
            return [.templateOperatorDecl tparams (some targs) {
              op := op', qualClass := some namePath, retTy, params, body := body?
              isConst, isStatic, isInline := isInline || isConstexpr
            }]
          let methNm ← expectIdent
          let params ← parseParams
          let isConstMethod ← matchKw "const"
          let pragmas := (← get).pendingPragmas
          modify fun st => { st with pendingPragmas := [] }
          let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
          modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
          return [.templateFnDecl tparams (some targs) {
            name := methNm, qualClass := some namePath, isStatic, isInline := true
            inlineAttr := inlAttr, isConstMethod, isConstexpr, retTy, params
            body := body?, pragmas
          }]
        -- Explicit function template specialization `template<> Ret fn<T>(...)`
        registerTemplateFn namePath.getLast!
        let params ← parseParams
        let pragmas := (← get).pendingPragmas
        modify fun st => { st with pendingPragmas := [] }
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
        return [.templateFnDecl tparams (some targs) {
          name := namePath.getLast!, isStatic := isStatic || isConstexpr
          isInline := isInline || isConstexpr || body?.isSome, inlineAttr := inlAttr
          isConstexpr, retTy, params, body := body?, pragmas
        }]
      -- Regular function template `template<...> Ret fn(params) { ... }`
      let (qualClass?, fnName) :=
        if namePath.length == 1 then (none, namePath.head!)
        else (some namePath.dropLast, namePath.getLast!)
      registerTemplateFn fnName
      let params ← parseParams
      let isConstMethod ← matchKw "const"
      let pragmas := (← get).pendingPragmas
      modify fun st => { st with pendingPragmas := [] }
      let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
      modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
      return [.templateFnDecl tparams none {
        name := fnName, qualClass := qualClass?, isStatic := isStatic || isConstexpr
        isInline := isInline || isConstexpr || body?.isSome, inlineAttr := inlAttr
        isConstMethod, isConstexpr, retTy, params, body := body?, pragmas
      }]
    catch err =>
      modify fun st => { st with activeTypeParams := savedTp, inTemplateDecl := savedInTmpl }
      throw err

  private partial def parseTopDecl (inExternC : Bool := false) : ParserM (List CppDecl) := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .sym ";" => let _ ← nextTok; pure []
    | .cppKw "template" =>
      let _ ← nextTok
      parseTemplateTopDecl inExternC
    | .pragma p =>
      let _ ← nextTok
      modify fun st => { st with pendingPragmas := st.pendingPragmas ++ [p] }
      pure [.pragma p]
    | .kw "_Static_assert" | .kw "static_assert" =>
      let _ ← nextTok
      let (c, msg) ← parseStaticAssertArgs
      pure [.staticAssert c msg]
    | .cppKw "namespace" =>
      let _ ← nextTok
      let mut path : List String := []
      if (← peekTok).kind == .sym "{" then
        path := ["__anon_ns"]
      else
        let (_, ps) ← parseQualName
        path := ps
      expectSym "{"
      let mut inner : List CppDecl := []
      while !(← matchSym "}") do
        if (← peekTok).kind == .eof then
          failAt s!"unterminated namespace '{String.intercalate "::" path}'"
        inner := inner ++ (← parseTopDecl inExternC)
      pure [.namespaceDecl path inner]
    | .cppKw "using" => pure [.usingDecl (← parseUsingDecl)]
    | .kw "typedef" => let _ ← nextTok; parseTypedefDecl
    | .cppKw "class" =>
      let _ ← nextTok
      parseClassOrStructDecl true false
    | .kw "struct" =>
      let isDef := ((← peekTok 1).kind matches .ident _) &&
        ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";" ||
         (← peekTok 2).kind == .sym ":" || (← peekTok 2).kind == .cppKw "final")
      if isDef then let _ ← nextTok; parseClassOrStructDecl false false
      else parseFnOrOutOfLine inExternC
    | .kw "union" =>
      let isDef := ((← peekTok 1).kind matches .ident _) &&
        ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";")
      if isDef then let _ ← nextTok; parseClassOrStructDecl false true
      else parseFnOrOutOfLine inExternC
    | .kw "enum" =>
      let isDef := (← peekTok 1).kind == .cppKw "class" ||
        (← peekTok 1).kind == .kw "struct" ||
        (← peekTok 1).kind == .sym "{" ||
        (((← peekTok 1).kind matches .ident _) &&
          ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ":" ||
           (← peekTok 2).kind == .sym ";"))
      if isDef then
        let _ ← nextTok
        pure [.enumDecl (← parseEnumDecl)]
      else
        parseFnOrOutOfLine inExternC
    | .kw "extern" =>
      match (← peekTok 1).kind with
      | .strLit lang =>
        let _ ← nextTok; let _ ← nextTok
        if lang != "C" then
          failAt (s!"unsupported linkage specification 'extern \"{lang}\"'; " ++
            "only 'extern \"C\"' is supported")
        if ← matchSym "{" then
          let mut inner : List CppDecl := []
          while !(← matchSym "}") do
            if (← peekTok).kind == .eof then
              failAt "unterminated 'extern \"C\"' block"
            inner := inner ++ (← parseTopDecl true)
          pure [.externCDecl inner]
        else
          let ds ← parseTopDecl true
          pure [.externCDecl ds]
      | _ => parseFnOrOutOfLine inExternC
    | _ => parseFnOrOutOfLine inExternC
end

/-- Parse a C++0 source string (with optional header map) into a `CppUnit`. -/
def parseCpp0 (src : String) (headers : Std.HashMap String String := {}) :
    Except String CppUnit := do
  let toks ← lexCpp0 src headers
  let initSt : ParseState := { toks, knownTypes := defaultKnownTypes }
  let runAll : ParserM CppUnit := do
    let mut acc : List CppDecl := []
    while (← peekTok).kind != .eof do
      let ds ← parseTopDecl false
      acc := acc ++ ds
    pure { decls := acc }
  let (unit, _) ← runAll.run initSt
  pure unit

end LeanQbe.T.Frontend.C0.Cpp
