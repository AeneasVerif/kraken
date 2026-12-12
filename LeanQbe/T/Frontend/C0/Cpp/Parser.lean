/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.ParseBase
public import LeanQbe.T.Frontend.C0.Cpp.ParserStmt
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

  private partial def validateMutableField (clsName fnm : String)
      (memberTy fty : QualType) : ParserM Unit := do
    if memberTy.isConst || fty.isConst then
      failAt s!"field '{clsName}::{fnm}' cannot be both 'mutable' and 'const'"
    if fty.isAnyRef then
      failAt s!"reference field '{clsName}::{fnm}' cannot be 'mutable'"

  private partial def parseClassDataField (clsName nm : String) (curAccess : Access)
      (isStatic isVirtual isMutable : Bool) (memberBase memberTy : QualType) :
      ParserM (List CppFieldDecl × List (String × CppExpr)) := do
    if isVirtual then
      failAt s!"data member '{clsName}::{nm}' cannot be 'virtual'"
    if isStatic then
      failAt (s!"non-constexpr static data member '{clsName}::{nm}' is unsupported in C++0 " ++
        "(use 'static constexpr' or pass explicit state via 'T&'/'T*')")
    let fty ← parseArrayDims memberTy
    if isMutable then validateMutableField clsName nm memberTy fty
    let (bw?, bwE?) ← parseBitWidthOpt
    let mut defs : List (String × CppExpr) := []
    if ← matchSym "=" then
      let defE ← parseExpr
      defs := defs ++ [(nm, defE)]
    let mut flds : List CppFieldDecl := [{
      name := some nm, ty := fty, bitWidth := bw?, bitWidthExpr := bwE?
      access := curAccess, isMutable
    }]
    while ← matchSym "," do
      let fty2Raw ← parsePtrRefChain memberBase
      let nm2 ← expectIdent
      let fty2 ← parseArrayDims fty2Raw
      if isMutable then validateMutableField clsName nm2 memberBase fty2
      let (bw2?, bwE2?) ← parseBitWidthOpt
      flds := flds ++ [{
        name := some nm2, ty := fty2, bitWidth := bw2?, bitWidthExpr := bwE2?
        access := curAccess, isMutable
      }]
    expectSym ";"
    pure (flds, defs)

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
      -- Leading member qualifiers (including `virtual`, `mutable`, and inline attributes)
      let mut isStatic := false
      let mut isInline := false
      let mut isExplicit := false
      let mut isConstexpr := false
      let mut isVirtual := false
      let mut isMutable := false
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
        else if ← matchCppKw "mutable" then isMutable := true
        else break
      checkForbiddenKw (← peekTok)
      if isMutable && (isStatic || isConstexpr || isVirtual || isInline || isExplicit) then
        failAt s!"invalid qualifier combination with 'mutable' in '{clsName}'"
      -- Destructor `[virtual] [inline] ~Cls() [override] [final]`
      if (← peekTok).kind == .sym "~" then
        if isMutable then failAt s!"destructor '~{clsName}' cannot be 'mutable'"
        let dt ← parseDtorInClass clsName curAccess isStatic isInline isExplicit isConstexpr
          isVirtual
        cd := { cd with dtor := some { dt with inlineAttr := inlAttr } }
        continue
      if isConstexpr && isVirtual then
        failAt "'constexpr' member cannot be 'virtual'"
      -- `explicit operator bool() const`
      if (← peekTok).kind == .cppKw "operator" then
        if isMutable then failAt s!"operator on '{clsName}' cannot be 'mutable'"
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
        if isMutable then failAt s!"constructor '{clsName}::{clsName}' cannot be 'mutable'"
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
        if isMutable then failAt s!"operator on '{clsName}' cannot be 'mutable'"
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
        if isMutable then failAt "anonymous data member cannot be 'mutable'"
        if isVirtual then failAt "data member cannot be 'virtual'"
        let _ ← nextTok
        cd := {
          cd with fields := cd.fields ++ [{ name := none, ty := memberTy, access := curAccess }]
        }
        continue
      if (← peekTok).kind == .sym ":" then
        if isMutable then failAt "anonymous bitfield cannot be 'mutable'"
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
          if isMutable then validateMutableField clsName fpNm memberTy fpTy
          if ← matchSym "=" then
            let defE ← parseExpr
            cd := { cd with fieldDefaults := cd.fieldDefaults ++ [(fpNm, defE)] }
          cd := {
            cd with
            fields := cd.fields ++ [{
              name := some fpNm, ty := fpTy, access := curAccess, isMutable
            }]
          }
          expectSym ";"
          continue
      let nm ← expectIdent
      if (← peekTok).kind == .sym "(" then
        if isMutable then failAt s!"method '{clsName}::{nm}' cannot be 'mutable'"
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
        let (flds, defs) ← parseClassDataField clsName nm curAccess
          isStatic isVirtual isMutable memberBase memberTy
        cd := { cd with fields := cd.fields ++ flds, fieldDefaults := cd.fieldDefaults ++ defs }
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
    pure [.constTable {
      elemTy, name, lenExpr := lenExpr?, init := items, strInit := strInit?, isStatic
    }]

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
    if isStatic && isExtern then
      failAt "cannot combine 'static' and 'extern'"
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
      return ← parseConstTableTail (isStatic && !isExtern) (isInline && !isConstexpr)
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
def parseCpp0 (src : String) (headers : Std.HashMap String String := {})
    (realFnPtr : Bool := false) : Except String CppUnit := do
  let toks ← lexCpp0 src headers
  let initSt : ParseState := { toks, knownTypes := defaultKnownTypes, realFnPtr }
  let runAll : ParserM CppUnit := do
    let mut acc : List CppDecl := []
    while (← peekTok).kind != .eof do
      let ds ← parseTopDecl false
      acc := acc ++ ds
    pure { decls := acc }
  let (unit, _) ← runAll.run initSt
  pure unit

end LeanQbe.T.Frontend.C0.Cpp
