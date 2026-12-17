/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Lexer
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Preprocessor-Reusing C++0 Lexer (`LeanQbe.T.Frontend.C0.Cpp.Lexer`)

Delegates 100% of C99 preprocessing (`#define` object/function/variadic macros, 64-bit `#if`,
`#ifdef`/`#ifndef`, `#include` via `c0HeaderExt`, `#pragma c0_*`, numeric/char/float literals)
to `C0.tokenizeWithMacros` with zero duplication and zero edits to `C0/Lexer.lean`:

1. `encodeScopeOp` performs a comment-, string-, char-, and `#include`/`#pragma`-aware pre-scan
   rewriting every bare `::` to a reserved sentinel identifier (`__leanqbe_cpp0_scope__`),
   cleanly preserving `public: ::ns::T` and `c ? a : ::f()` without column-loss collisions.
2. Calls `C0.tokenizeWithMacros` on the encoded source and encoded header map.
3. Post-pass maps the sentinel back to `.sym "::"`, remaps C0's Kissat-only `ref` keyword back
   to an ordinary identifier, and classifies Tier 1 + fail-closed Tier 2/3 C++0 keywords as
   `.cppKw`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Token kind for the C++0 frontend (extends `C0.TokKind` with `.cppKw` and `.sym "::"`). -/
public inductive CppTokKind : Type
  | ident (s : String)
  | intLit (val : Int) (suffix : IntSuffix) (isDecimal : Bool := true)
  | floatLit (bits : UInt64)
  | strLit (s : String)
  | kw (s : String)
  | cppKw (s : String)
  | sym (s : String)
  | pragma (p : C0Pragma)
  | eof
  deriving Repr, BEq, Inhabited

/-- Token carrying its 1-based source line number. -/
public structure CppTok : Type where
  kind : CppTokKind
  line : Nat
  deriving Repr, BEq, Inhabited

/-- Internal sentinel identifier injected by `encodeScopeOp` for bare `::`. -/
public def scopeSentinel : String := "__leanqbe_cpp0_scope__"

/-- Tier 1 C++0 keywords plus Tier 2/3 keywords recognized for fail-closed diagnostics. -/
public def cppKeywords : Std.HashSet String :=
  Std.HashSet.ofList
    [ -- Tier 1
      "namespace", "using", "class", "public", "private", "protected"
    , "auto", "this", "nullptr", "operator", "constexpr", "explicit"
    , "static_cast", "reinterpret_cast", "alignof", "delete", "TRY", "TRY_VOID"
      -- Tier 2 / Tier 3 fail-closed keywords
    , "virtual", "override", "final", "throw", "try", "catch"
    , "template", "typename", "new", "const_cast", "dynamic_cast"
    , "typeid", "friend", "mutable", "concept", "requires"
    , "thread_local", "co_await", "co_yield", "co_return"
    ]

private def containsSubstring (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def peekPpDirective (cs : Array Char) (startIdx : Nat) : String := Id.run do
  let mut i := startIdx
  while i < cs.size do
    let c := cs[i]!
    if c == ' ' || c == '\t' then i := i + 1
    else break
  let mut acc : List Char := []
  while i < cs.size do
    let c := cs[i]!
    if c.isAlphanum || c == '_' then
      acc := c :: acc
      i := i + 1
    else break
  return String.ofList acc.reverse

/-- Lexically aware pre-scanner replacing every bare `::` outside comments, strings,
char literals, and `#include`/`#pragma` directives with ` __leanqbe_cpp0_scope__ `. -/
public def encodeScopeOp (src : String) : Except String String := do
  if containsSubstring src scopeSentinel then
    throw s!"C++0 lexer error: source contains reserved internal token '{scopeSentinel}'"
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty (n + 64)
  let mut i : Nat := 0
  let mut atLineStart : Bool := true
  let sentinelChars := (" " ++ scopeSentinel ++ " ").toList
  while i < n do
    let c := cs[i]!
    let next? := cs[i + 1]?
    -- Line comment `// ...`
    if c == '/' && next? == some '/' then
      out := out.push '/' |>.push '/'
      i := i + 2
      while i < n do
        let ch := cs[i]!
        out := out.push ch
        i := i + 1
        if ch == '\n' then
          atLineStart := true
          break
      continue
    -- Block comment `/* ... */`
    if c == '/' && next? == some '*' then
      out := out.push '/' |>.push '*'
      i := i + 2
      while i < n do
        let ch := cs[i]!
        if ch == '*' && cs[i + 1]? == some '/' then
          out := out.push '*' |>.push '/'
          i := i + 2
          break
        out := out.push ch
        i := i + 1
      atLineStart := false
      continue
    -- String literal `"..."`
    if c == '"' then
      out := out.push c
      i := i + 1
      atLineStart := false
      while i < n do
        let ch := cs[i]!
        out := out.push ch
        i := i + 1
        if ch == '\\' && i < n then
          out := out.push cs[i]!
          i := i + 1
        else if ch == '"' then
          break
      continue
    -- Character literal `'...'`
    if c == '\'' then
      out := out.push c
      i := i + 1
      atLineStart := false
      while i < n do
        let ch := cs[i]!
        out := out.push ch
        i := i + 1
        if ch == '\\' && i < n then
          out := out.push cs[i]!
          i := i + 1
        else if ch == '\'' then
          break
      continue
    -- Preprocessor `#include` / `#pragma` lines copied verbatim (with line continuations)
    if atLineStart && c == '#' then
      let dir := peekPpDirective cs (i + 1)
      if dir == "include" || dir == "pragma" then
        while i < n do
          let ch := cs[i]!
          if ch == '\\' && cs[i + 1]? == some '\n' then
            out := out.push '\\' |>.push '\n'
            i := i + 2
          else if ch == '\\' && cs[i + 1]? == some '\r' && cs[i + 2]? == some '\n' then
            out := out.push '\\' |>.push '\r' |>.push '\n'
            i := i + 3
          else if ch == '\n' then
            out := out.push '\n'
            i := i + 1
            atLineStart := true
            break
          else
            out := out.push ch
            i := i + 1
        continue
    -- Bare scope resolution operator `::`
    if c == ':' && next? == some ':' then
      for sc in sentinelChars do
        out := out.push sc
      i := i + 2
      atLineStart := false
      continue
    out := out.push c
    i := i + 1
    if c == '\n' then
      atLineStart := true
    else if !c.isWhitespace then
      atLineStart := false
  return String.ofList out.toList

private def reclassifyTok (t : Tok) : CppTok :=
  let kind : CppTokKind :=
    match t.kind with
    | .ident s =>
      if s == scopeSentinel then .sym "::"
      else if cppKeywords.contains s then .cppKw s
      else .ident s
    | .kw "ref" => .ident "ref"
    | .kw s => .kw s
    | .intLit v suf isDec => .intLit v suf isDec
    | .floatLit bits => .floatLit bits
    | .strLit s => .strLit s
    | .sym s => .sym s
    | .pragma p => .pragma p
    | .eof => .eof
  { kind, line := t.line }

/-- Tokenize C++0 source (with optional registered headers) by reusing `C0.tokenizeWithMacros`. -/
public def lexCpp0 (src : String) (headers : Std.HashMap String String := {}) :
    Except String (Array CppTok) := do
  let encSrc ← encodeScopeOp src
  let mut encHeaders : Std.HashMap String String := {}
  for (k, v) in headers.toList do
    let encV ← encodeScopeOp v
    encHeaders := encHeaders.insert k encV
  let lexOut ← C0.tokenizeWithMacros encSrc encHeaders
  pure (lexOut.toks.map reclassifyTok)

end LeanQbe.T.Frontend.C0.Cpp
