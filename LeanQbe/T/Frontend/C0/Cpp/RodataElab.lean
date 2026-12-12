/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Lower
public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.ProjectElab
public import LeanQbe.T.Frontend.C0.RecordBytesElab
public import LeanQbe.T.Frontend.C0.ConstTableElab
public import LeanQbe.T.Frontend.C0.BlobElab
public import LeanQbe.T.Frontend.C0.RodataModule
public import LeanQbe.T.Frontend.C0.ConstStructLower
public import LeanQbe.T.Frontend.C0.RodataStructElab
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public import LeanQbe.T.Frontend.C0.Cpp.ElabCore
public import LeanQbe.T.Frontend.C0.Cpp.CoreElab
public import LeanQbe.T.Frontend.C0.Cpp.Lower
public import LeanQbe.T.Frontend.C0.Cpp.Elab
public import LeanQbe.T.Notation
public meta import Lean.Elab.Command
public meta import LeanQbe.T.Frontend.C0.Syntax
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Lower
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.RecordBytesElab
public meta import LeanQbe.T.Frontend.C0.ConstTableElab
public meta import LeanQbe.T.Frontend.C0.BlobElab
public meta import LeanQbe.T.Frontend.C0.RodataModule
public meta import LeanQbe.T.Frontend.C0.ConstStructLower
public meta import LeanQbe.T.Frontend.C0.RodataStructElab
public meta import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public meta import LeanQbe.T.Frontend.C0.Cpp.ElabCore
public meta import LeanQbe.T.Frontend.C0.Cpp.CoreElab
public meta import LeanQbe.T.Frontend.C0.Cpp.Lower
public meta import LeanQbe.T.Frontend.C0.Cpp.Elab
public meta import LeanQbe.T.Notation

/-!
# C++0 `.rodata` Preprocessor, Struct/String Elaborator & Commands (`Cpp.RodataElab`)

Pure, zero-`unsafe` C++0 `.rodata` support without touching `Cpp/Syntax.lean` or
`Cpp/Parser.lean`:

* **Pass B (`preprocessCpp0StructTables`)**: lowers top-level `static const <StructTy> <name>`
  singletons and `static const <StructTy> <name>[N?]` tables using SysV LP64 `LayoutEnv`
  to exact byte-packed `static const u8 <name>__ro_bytes[...]` declarations with struct
  alignment overrides, rewriting `sizeof(<name>)` and expression uses transparently.
* **Pass A (`preprocessCpp0Strings`)**: interns expression-position string literals `"..."`
  (leaving comments, char literals, `#include`/`#pragma`, `extern "C"`, `static_assert`, and
  `static const (char|u8|i8|uint8_t|int8_t) name[...] = "..."` untouched) into top-level
  NUL-terminated `static const char __cpp0_ro_str_<idx>[]`.
* **Elaborator (`elabCpp0RodataTU`, `cpp0_rodata!`, `cpp0_rodata_decl!`,
  `cpp0_rodata_and_record_bytes!`, `cpp0_rodata_cstr!`, `cpp0_rodata_table!`)**: emits
  `Module.rodata`, `<= std3` `Func.Wf` via `lFnToTFlatExpr` + `c0_wf_of_denote`,
  `<pfx>_rodata_wf`, `<pfx>_rodata_pic`, `<rd.name>_mem_rodata`, and string NUL proofs.
-/

set_option autoImplicit false

public meta section

namespace LeanQbe.T.Frontend.C0.Cpp

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Frontend.C0

/-! ## 1. Shared Lexical & String-Decoding Helpers -/

/-- Output of `preprocessCpp0Rodata`: rewritten C++0 source, interned expression strings
`(sym, rawBytes)` (excluding trailing NUL), and alignment overrides for synthesized `__ro_bytes`
struct tables. -/
structure RodataPreprocessResult where
  src : String
  internedStrings : List (String × List UInt8) := []
  alignOverrides : Std.HashMap String Nat := {}
  relocOverrides : Std.HashMap String (List RodataItem) := {}
  extraStrRodata : List (String × List UInt8) := []
  addrTakenFns : Std.HashSet String := {}
  deriving Inhabited

private def isIdentStartChar (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentContChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def hexValChar? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def isOctDigitChar (c : Char) : Bool :=
  '0' ≤ c && c ≤ '7'

private def sliceChars (cs : Array Char) (s e : Nat) : String :=
  String.ofList ((cs.extract s e).toList)

private def skipLineCommentEnd (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut k := i
  while k < cs.size do
    let ch := cs[k]!
    k := k + 1
    if ch == '\n' then break
  return k

private def skipBlockCommentEnd (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut k := i
  while k < cs.size do
    if cs[k]! == '*' && cs[k + 1]? == some '/' then
      return k + 2
    k := k + 1
  return k

private def skipQuotedEnd (cs : Array Char) (i : Nat) (q : Char) : Nat := Id.run do
  let mut k := i
  while k < cs.size do
    let ch := cs[k]!
    k := k + 1
    if ch == '\\' && k < cs.size then
      k := k + 1
    else if ch == q then
      break
  return k

private def skipPpDirectiveEnd (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut k := i
  while k < cs.size do
    let ch := cs[k]!
    if ch == '\\' && cs[k + 1]? == some '\n' then
      k := k + 2
    else if ch == '\\' && cs[k + 1]? == some '\r' && cs[k + 2]? == some '\n' then
      k := k + 3
    else if ch == '\n' then
      k := k + 1
      break
    else
      k := k + 1
  return k

private def peekPpDirName (cs : Array Char) (startIdx : Nat) : String := Id.run do
  let mut k := startIdx
  while k < cs.size do
    let c := cs[k]!
    if c == ' ' || c == '\t' then k := k + 1 else break
  let mut acc : List Char := []
  while k < cs.size do
    let c := cs[k]!
    if isIdentContChar c then
      acc := c :: acc
      k := k + 1
    else break
  return String.ofList acc.reverse

private def decodeCStringBytes (cs : Array Char) (startIdx endIdx : Nat) :
    Except String (List UInt8) := do
  let mut revOut : List UInt8 := []
  let mut k := startIdx
  while k < endIdx do
    let ch := cs[k]!
    if ch != '\\' then
      for b in ch.toString.toUTF8.data do
        revOut := b :: revOut
      k := k + 1
    else
      k := k + 1
      if k >= endIdx then
        throw "unterminated escape in C++0 string literal"
      let esc := cs[k]!
      k := k + 1
      let simple? : Option UInt8 := match esc with
        | 'a' => some 7
        | 'b' => some 8
        | 'f' => some 12
        | 'n' => some 10
        | 'r' => some 13
        | 't' => some 9
        | 'v' => some 11
        | '\\' => some (UInt8.ofNat '\\'.toNat)
        | '\'' => some (UInt8.ofNat '\''.toNat)
        | '"' => some (UInt8.ofNat '"'.toNat)
        | '?' => some (UInt8.ofNat '?'.toNat)
        | _ => none
      if let some b := simple? then
        revOut := b :: revOut
      else if esc == 'x' then
        let mut v : Nat := 0
        let mut cnt := 0
        while k < endIdx do
          match hexValChar? cs[k]! with
          | some d => v := v * 16 + d; k := k + 1; cnt := cnt + 1
          | none => break
        if cnt == 0 then
          throw "invalid \\x escape in C++0 string literal"
        if v > 255 then
          throw s!"hex escape value {v} out of byte range (0..255) in C++0 string literal"
        revOut := UInt8.ofNat v :: revOut
      else if isOctDigitChar esc then
        let mut v := esc.toNat - '0'.toNat
        let mut cnt := 1
        while k < endIdx && cnt < 3 do
          let c := cs[k]!
          if isOctDigitChar c then
            v := v * 8 + (c.toNat - '0'.toNat)
            k := k + 1
            cnt := cnt + 1
          else break
        if v > 255 then
          throw s!"octal escape value {v} out of byte range (0..255) in C++0 string literal"
        revOut := UInt8.ofNat v :: revOut
      else
        throw s!"unsupported escape '\\{esc}' in C++0 string literal"
  pure revOut.reverse

private def skipTriviaForAdjStr (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut k := i
  while k < cs.size do
    let c := cs[k]!
    if c.isWhitespace then k := k + 1
    else if c == '/' && cs[k + 1]? == some '/' then k := skipLineCommentEnd cs (k + 2)
    else if c == '/' && cs[k + 1]? == some '*' then k := skipBlockCommentEnd cs (k + 2)
    else break
  return k

private def decodeAdjacentStringBytes (cs : Array Char) (startQuoteIdx : Nat) :
    Except String (List UInt8 × Nat) := do
  let firstEnd := skipQuotedEnd cs (startQuoteIdx + 1) '"'
  if firstEnd <= startQuoteIdx + 1 || cs[firstEnd - 1]? != some '"' then
    throw "unterminated C++0 string literal"
  let mut combined ← decodeCStringBytes cs (startQuoteIdx + 1) (firstEnd - 1)
  let mut curEnd := firstEnd
  while true do
    let nxt := skipTriviaForAdjStr cs curEnd
    if cs[nxt]? == some '"' then
      let nxtEnd := skipQuotedEnd cs (nxt + 1) '"'
      if nxtEnd <= nxt + 1 || cs[nxtEnd - 1]? != some '"' then
        throw "unterminated C++0 string literal"
      let part ← decodeCStringBytes cs (nxt + 1) (nxtEnd - 1)
      combined := combined ++ part
      curEnd := nxtEnd
    else break
  pure (combined, curEnd)

private def parseAdjStringBytes (s : String) : Except String (List UInt8) := do
  let cs := s.trimAscii.toString.toList.toArray
  if cs.size < 2 || cs[0]! != '"' then
    throw s!"expected string literal, got '{s}'"
  let (bytes, endIdx) ← decodeAdjacentStringBytes cs 0
  let after := skipTriviaForAdjStr cs endIdx
  if after < cs.size then
    throw s!"unexpected trailing characters in string literal '{s}'"
  pure bytes

private def isSimplePrintableAsciiBytes (bs : List UInt8) : Bool :=
  bs.all fun b =>
    let n := b.toNat
    n >= 32 && n <= 126 && n != '"'.toNat && n != '\\'.toNat

private def formatByteListInit (bs : List UInt8) : String :=
  if bs.isEmpty then "{ 0 }"
  else
    let elems := bs.map (fun b => toString b.toNat)
    "{ " ++ String.intercalate ", " elems ++ " }"

private def formatCharBytesInit (raw : List UInt8) : String :=
  if isSimplePrintableAsciiBytes raw then
    "\"" ++ String.ofList (raw.map fun b => Char.ofNat b.toNat) ++ "\""
  else
    formatByteListInit (raw ++ [0])

private def formatByteArrayInit (ba : ByteArray) : String :=
  formatByteListInit ba.data.toList

/-! ## 2. Pass B: Top-Level `static const <StructTy>` Singletons & Tables -/

private def builtinScalarKeywords : Std.HashSet String :=
  Std.HashSet.ofList
    [ "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"
    , "char", "short", "int", "long", "signed", "unsigned"
    , "bool", "_Bool", "void", "f64", "double", "v4f64", "v8f64"
    , "size_t", "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t"
    , "uint8_t", "uint16_t", "uint32_t", "uint64_t"
    , "int8_t", "int16_t", "int32_t", "int64_t"
    ]

private inductive RawTokKind where
  | ident
  | num
  | str
  | char
  | sym
  | pp
  deriving BEq, Inhabited

private structure RawTok where
  kind : RawTokKind
  text : String
  startIdx : Nat
  endIdx : Nat
  deriving Inhabited

private def scanRawToks (cs : Array Char) : Array RawTok := Id.run do
  let n := cs.size
  let mut out : Array RawTok := #[]
  let mut i : Nat := 0
  let mut atLineStart := true
  while i < n do
    let c := cs[i]!
    if c.isWhitespace then
      i := i + 1
      if c == '\n' then atLineStart := true
      continue
    if c == '/' && cs[i + 1]? == some '/' then
      i := skipLineCommentEnd cs (i + 2)
      atLineStart := true
      continue
    if c == '/' && cs[i + 1]? == some '*' then
      i := skipBlockCommentEnd cs (i + 2)
      atLineStart := false
      continue
    if atLineStart && c == '#' then
      let endI := skipPpDirectiveEnd cs (i + 1)
      out := out.push { kind := .pp, text := sliceChars cs i endI, startIdx := i, endIdx := endI }
      i := endI
      atLineStart := true
      continue
    atLineStart := false
    if c == '"' then
      let endI := skipQuotedEnd cs (i + 1) '"'
      out := out.push { kind := .str, text := sliceChars cs i endI, startIdx := i, endIdx := endI }
      i := endI
    else if c == '\'' then
      let endI := skipQuotedEnd cs (i + 1) '\''
      out := out.push { kind := .char, text := sliceChars cs i endI, startIdx := i, endIdx := endI }
      i := endI
    else if isIdentStartChar c then
      let s := i
      i := i + 1
      while i < n && isIdentContChar cs[i]! do
        i := i + 1
      out := out.push { kind := .ident, text := sliceChars cs s i, startIdx := s, endIdx := i }
    else if c.isDigit then
      let s := i
      i := i + 1
      while i < n && (isIdentContChar cs[i]! || cs[i]! == '.') do
        i := i + 1
      out := out.push { kind := .num, text := sliceChars cs s i, startIdx := s, endIdx := i }
    else if (c == ':' && cs[i + 1]? == some ':') || (c == '-' && cs[i + 1]? == some '>') then
      let s := i
      i := i + 2
      out := out.push { kind := .sym, text := sliceChars cs s i, startIdx := s, endIdx := i }
    else
      let s := i
      i := i + 1
      out := out.push { kind := .sym, text := String.singleton c, startIdx := s, endIdx := i }
  return out

private structure StructConstCand where
  structParts : List String
  hasAggKw : Bool
  aggKw : String
  varName : String
  isArray : Bool
  lenText? : Option String
  initText : String
  declStart : Nat
  declEnd : Nat
  deriving Inhabited

private def StructConstCand.cTypeStr (c : StructConstCand) : String :=
  let ty := manglePath c.structParts
  if c.hasAggKw then s!"{c.aggKw} {ty}" else ty

private def tryParseStructCandAt (cs : Array Char) (toks : Array RawTok) (startPos : Nat) :
    Option (StructConstCand × Nat) := Id.run do
  let n := toks.size
  let mut pos := startPos
  let mut sawStatic := false
  let mut sawConst := false
  let mut hasAggKw := false
  let mut aggKw := ""
  while pos < n do
    let tk := toks[pos]!
    if tk.kind == .ident && tk.text == "static" then
      sawStatic := true; pos := pos + 1
    else if tk.kind == .ident && tk.text == "const" then
      sawConst := true; pos := pos + 1
    else break
  if !sawStatic || !sawConst || pos >= n then return none
  if toks[pos]!.kind == .ident &&
      (toks[pos]!.text == "struct" || toks[pos]!.text == "union") then
    hasAggKw := true
    aggKw := toks[pos]!.text
    pos := pos + 1
  if pos >= n || toks[pos]!.kind != .ident then return none
  let mut parts : List String := [toks[pos]!.text]
  pos := pos + 1
  while pos + 1 < n && toks[pos]!.text == "::" && toks[pos + 1]!.kind == .ident do
    parts := parts ++ [toks[pos + 1]!.text]
    pos := pos + 2
  if !hasAggKw && parts.length == 1 && builtinScalarKeywords.contains parts.head! then
    return none
  while pos < n && toks[pos]!.kind == .ident && toks[pos]!.text == "const" do
    pos := pos + 1
  if pos >= n || toks[pos]!.kind != .ident then return none
  let varName := toks[pos]!.text
  pos := pos + 1
  if pos >= n then return none
  let mut isArray := false
  let mut lenText? : Option String := none
  if toks[pos]!.text == "[" then
    isArray := true
    pos := pos + 1
    let mut depth : Nat := 1
    let lenStart := toks[pos]?.map (·.startIdx) |>.getD 0
    let mut lenEnd := lenStart
    while pos < n && depth > 0 do
      let tk := toks[pos]!
      if tk.text == "[" then depth := depth + 1
      else if tk.text == "]" then
        depth := depth - 1
        if depth == 0 then
          lenEnd := tk.startIdx
          pos := pos + 1
          break
      pos := pos + 1
    if depth != 0 then return none
    let rawLen := (sliceChars cs lenStart lenEnd).trimAscii.toString
    if !rawLen.isEmpty then lenText? := some rawLen
  if pos >= n || toks[pos]!.text != "=" then return none
  pos := pos + 1
  if pos >= n || toks[pos]!.text != "{" then return none
  let initStart := toks[pos]!.startIdx
  let mut bDepth : Nat := 0
  let mut initEnd := initStart
  while pos < n do
    let tk := toks[pos]!
    if tk.text == "{" then bDepth := bDepth + 1
    else if tk.text == "}" then
      bDepth := bDepth - 1
      if bDepth == 0 then
        initEnd := tk.endIdx
        pos := pos + 1
        break
    pos := pos + 1
  if bDepth != 0 || pos >= n || toks[pos]!.text != ";" then return none
  let declStart := toks[startPos]!.startIdx
  let declEnd := toks[pos]!.endIdx
  return some ({
    structParts := parts, hasAggKw, aggKw, varName, isArray, lenText?,
    initText := sliceChars cs initStart initEnd, declStart, declEnd
  }, pos + 1)

private def findStructConstDecls (cs : Array Char) (toks : Array RawTok) :
    Array StructConstCand := Id.run do
  let mut out : Array StructConstCand := #[]
  let mut depth : Nat := 0
  let mut pos : Nat := 0
  while pos < toks.size do
    let tk := toks[pos]!
    if tk.text == "{" then
      depth := depth + 1; pos := pos + 1
    else if tk.text == "}" then
      if depth > 0 then depth := depth - 1
      pos := pos + 1
    else if depth == 0 && tk.kind == .ident &&
        (tk.text == "static" || tk.text == "const") then
      match tryParseStructCandAt cs toks pos with
      | some (cand, nextPos) =>
        out := out.push cand
        pos := nextPos
      | none => pos := pos + 1
    else
      pos := pos + 1
  return out

private structure TextEdit where
  startIdx : Nat
  endIdx : Nat
  repl : String
  deriving Inhabited

private def applyTextEdits (src : String) (edits : Array TextEdit) : String := Id.run do
  if edits.isEmpty then return src
  let sorted := edits.qsort fun a b => a.startIdx < b.startIdx
  let cs := src.toList.toArray
  let mut out : String := ""
  let mut cur : Nat := 0
  for ed in sorted do
    if ed.startIdx >= cur && ed.endIdx <= cs.size then
      out := out ++ sliceChars cs cur ed.startIdx ++ ed.repl
      cur := ed.endIdx
  if cur < cs.size then
    out := out ++ sliceChars cs cur cs.size
  return out

private def isShadowed (scopes : Array (Std.HashSet String)) (nm : String) : Bool := Id.run do
  for idx in [1:scopes.size] do
    if scopes[idx]!.contains nm then return true
  return false

private def nonTypeKeywords : Std.HashSet String :=
  Std.HashSet.ofList
    [ "return", "case", "default", "else", "do", "break", "continue", "goto"
    , "if", "while", "for", "switch", "try", "catch", "throw", "sizeof"
    , "alignof", "offsetof", "delete", "new", "static_assert", "_Static_assert"
    , "namespace", "using", "typedef", "public", "private", "protected"
    , "friend", "template", "extern", "co_return"
    ]

private def declSpecKeywords : Std.HashSet String :=
  Std.HashSet.ofList
    [ "const", "volatile", "static", "inline", "constexpr", "mutable", "extern"
    , "register", "virtual", "explicit", "unsigned", "signed", "short", "long"
    , "struct", "class", "union", "enum", "typename", "auto"
    ]

private def stmtExprKeywords : Std.HashSet String :=
  Std.HashSet.ofList
    [ "return", "case", "else", "sizeof", "alignof", "delete", "new", "throw", "co_return" ]

private def skipBalancedTok (toks : Array RawTok) (start : Nat)
    (openCh closeCh : String) : Nat := Id.run do
  let n := toks.size
  if start >= n || toks[start]!.text != openCh then return start
  let mut depth : Nat := 0
  let mut j := start
  while j < n do
    let t := toks[j]!.text
    if t == openCh then depth := depth + 1
    else if t == closeCh then
      depth := depth - 1
      if depth == 0 then return j + 1
    j := j + 1
  return n

private def skipAngleTok? (toks : Array RawTok) (start : Nat) : Option Nat := Id.run do
  let n := toks.size
  if start >= n || toks[start]!.text != "<" then return none
  let mut depth : Nat := 0
  let mut j := start
  while j < n do
    let t := toks[j]!.text
    if t == "<" then depth := depth + 1
    else if t == ">" then
      depth := depth - 1
      if depth == 0 then return some (j + 1)
    else if t == ";" || t == "{" || t == "}" || t == ")" then
      return none
    j := j + 1
  return none

private def extractParamNames (toks : Array RawTok) (openIdx closeIdx : Nat) :
    Array (Nat × String) := Id.run do
  let mut out : Array (Nat × String) := #[]
  let mut p := openIdx + 1
  while p < closeIdx do
    let mut segEnd := p
    let mut dParen : Nat := 0
    let mut dBrack : Nat := 0
    let mut dBrace : Nat := 0
    let mut dAngle : Nat := 0
    while segEnd < closeIdx do
      let t := toks[segEnd]!.text
      if t == "(" then dParen := dParen + 1
      else if t == ")" && dParen > 0 then dParen := dParen - 1
      else if t == "[" then dBrack := dBrack + 1
      else if t == "]" && dBrack > 0 then dBrack := dBrack - 1
      else if t == "{" then dBrace := dBrace + 1
      else if t == "}" && dBrace > 0 then dBrace := dBrace - 1
      else if t == "<" && dParen == 0 && dBrack == 0 && dBrace == 0 then dAngle := dAngle + 1
      else if t == ">" && dAngle > 0 then dAngle := dAngle - 1
      else if t == "," && dParen == 0 && dBrack == 0 && dBrace == 0 && dAngle == 0 then break
      segEnd := segEnd + 1
    let mut k := p
    let mut tokCount : Nat := 0
    let mut lastIdent? : Option (Nat × String) := none
    let mut fnPtrParam? : Option (Nat × String) := none
    while k < segEnd do
      let tk := toks[k]!
      if tk.text == "=" then break
      else if tk.text == "[" then
        k := min segEnd (skipBalancedTok toks k "[" "]")
      else if tk.text == "<" then
        match skipAngleTok? toks k with
        | some nxt => k := min segEnd nxt; tokCount := tokCount + 1
        | none => k := k + 1
      else if tk.text == "(" then
        if k + 2 < segEnd && (toks[k + 1]!.text == "*" || toks[k + 1]!.text == "&") &&
            toks[k + 2]!.kind == .ident then
          fnPtrParam? := some (k + 2, toks[k + 2]!.text)
        k := min segEnd (skipBalancedTok toks k "(" ")")
      else if tk.kind == .ident then
        tokCount := tokCount + 1
        lastIdent? := some (k, tk.text)
        k := k + 1
      else
        k := k + 1
    if let some fp := fnPtrParam? then
      out := out.push fp
    else if tokCount >= 2 then
      if let some (idx, nm) := lastIdent? then
        if !declSpecKeywords.contains nm && !builtinScalarKeywords.contains nm then
          out := out.push (idx, nm)
    p := segEnd + 1
  return out

private def tryParseLocalDecls (toks : Array RawTok) (startIdx : Nat) :
    Array (Nat × Nat × String) := Id.run do
  let n := toks.size
  if startIdx >= n then return #[]
  let first := toks[startIdx]!
  if (first.kind != .ident && first.text != "::") || nonTypeKeywords.contains first.text then
    return #[]
  let mut p := startIdx
  let mut sawSpec := false
  let mut sawAuto := false
  let mut sawBuiltin := false
  while p < n && toks[p]!.kind == .ident && declSpecKeywords.contains toks[p]!.text do
    if toks[p]!.text == "auto" then sawAuto := true
    sawSpec := true
    p := p + 1
  if sawAuto then
    while p < n && (toks[p]!.text == "&" || toks[p]!.text == "const") do p := p + 1
    if p < n && toks[p]!.text == "[" then
      let closeB := skipBalancedTok toks p "[" "]"
      let mut bindIdxs : Array (Nat × String) := #[]
      let mut k := p + 1
      while k + 1 < closeB do
        if toks[k]!.kind == .ident then bindIdxs := bindIdxs.push (k, toks[k]!.text)
        k := k + 1
      if bindIdxs.isEmpty then return #[]
      let mut endP := closeB
      let mut dP : Nat := 0; let mut dB : Nat := 0; let mut dC : Nat := 0
      while endP < n do
        let t := toks[endP]!.text
        if t == "(" then dP := dP + 1
        else if t == ")" then if dP == 0 then break else dP := dP - 1
        else if t == "[" then dB := dB + 1
        else if t == "]" && dB > 0 then dB := dB - 1
        else if t == "{" then dC := dC + 1
        else if t == "}" then if dC == 0 then break else dC := dC - 1
        else if t == ";" && dP == 0 && dB == 0 && dC == 0 then break
        endP := endP + 1
      return bindIdxs.map fun (idx, nm) => (idx, endP, nm)
  if !sawAuto then
    let hadLeadingGlobal := p < n && toks[p]!.text == "::"
    if hadLeadingGlobal then p := p + 1
    if p < n && toks[p]!.kind == .ident then
      if !hadLeadingGlobal && builtinScalarKeywords.contains toks[p]!.text then
        sawBuiltin := true
        p := p + 1
        while p < n && toks[p]!.kind == .ident &&
            (builtinScalarKeywords.contains toks[p]!.text ||
             declSpecKeywords.contains toks[p]!.text) do
          p := p + 1
      else
        p := p + 1
        while p + 1 < n && toks[p]!.text == "::" && toks[p + 1]!.kind == .ident do
          p := p + 2
        if p < n && toks[p]!.text == "<" then
          match skipAngleTok? toks p with
          | some nxt => p := nxt
          | none => return #[]
    else if !sawSpec || hadLeadingGlobal then
      return #[]
    while p < n && toks[p]!.kind == .ident &&
        (toks[p]!.text == "const" || toks[p]!.text == "volatile") do
      p := p + 1
  let mut out : Array (Nat × Nat × String) := #[]
  let mut firstDecl := true
  while p < n do
    let mut hadPtrRef := false
    while p < n && (toks[p]!.text == "*" || toks[p]!.text == "&" ||
        (toks[p]!.kind == .ident &&
          (toks[p]!.text == "const" || toks[p]!.text == "volatile"))) do
      if toks[p]!.text == "*" || toks[p]!.text == "&" then hadPtrRef := true
      p := p + 1
    if p < n && toks[p]!.text == "(" then
      let closeP := skipBalancedTok toks p "(" ")"
      let mut q := p + 1
      let mut sawPtr := false
      while q + 1 < closeP && (toks[q]!.text == "*" || toks[q]!.text == "&" ||
          (toks[q]!.kind == .ident &&
            (toks[q]!.text == "const" || toks[q]!.text == "volatile"))) do
        if toks[q]!.text == "*" || toks[q]!.text == "&" then sawPtr := true
        q := q + 1
      if sawPtr && q + 1 < closeP && toks[q]!.kind == .ident &&
          !nonTypeKeywords.contains toks[q]!.text then
        firstDecl := false
        out := out.push (q, q, toks[q]!.text)
        p := closeP
        while p < n && (toks[p]!.text == "(" || toks[p]!.text == "[") do
          if toks[p]!.text == "(" then p := skipBalancedTok toks p "(" ")"
          else p := skipBalancedTok toks p "[" "]"
      else
        break
    else
      if p >= n || toks[p]!.kind != .ident || nonTypeKeywords.contains toks[p]!.text then
        break
      let declIdx := p
      let declNm := toks[p]!.text
      p := p + 1
      let nxt := toks[p]?.map (·.text) |>.getD ""
      if firstDecl && hadPtrRef && !sawSpec && !sawBuiltin then
        let okNext := nxt == ";" || nxt == "=" || nxt == "[" || nxt == "," ||
          nxt == ":" || nxt == "{"
        if !okNext then return #[]
      if firstDecl && nxt == "(" && !sawSpec && !sawBuiltin && !hadPtrRef then
        let afterCall := skipBalancedTok toks p "(" ")"
        let afterTxt := toks[afterCall]?.map (·.text) |>.getD ""
        if afterTxt != ";" && afterTxt != "," then return #[]
      firstDecl := false
      out := out.push (declIdx, declIdx, declNm)
      while p < n && toks[p]!.text == "[" do
        p := skipBalancedTok toks p "[" "]"
    if p < n && toks[p]!.text == ":" then
      break
    if p < n && (toks[p]!.text == "=" || toks[p]!.text == "(" || toks[p]!.text == "{") then
      if toks[p]!.text == "(" then p := skipBalancedTok toks p "(" ")"
      else if toks[p]!.text == "{" then p := skipBalancedTok toks p "{" "}"
      else
        p := p + 1
        let mut dP : Nat := 0; let mut dB : Nat := 0; let mut dC : Nat := 0
        while p < n do
          let t := toks[p]!.text
          if t == "(" then dP := dP + 1
          else if t == ")" then if dP == 0 then break else dP := dP - 1
          else if t == "[" then dB := dB + 1
          else if t == "]" && dB > 0 then dB := dB - 1
          else if t == "{" then dC := dC + 1
          else if t == "}" then if dC == 0 then break else dC := dC - 1
          else if (t == "," || t == ";") && dP == 0 && dB == 0 && dC == 0 then break
          p := p + 1
    if p < n && toks[p]!.text == "," then
      p := p + 1
      continue
    break
  return out

private def collectClassMembers (toks : Array RawTok) (openBraceIdx : Nat) :
    Std.HashSet String := Id.run do
  let closeIdx := skipBalancedTok toks openBraceIdx "{" "}"
  let mut members : Std.HashSet String := {}
  let mut p := openBraceIdx + 1
  while p + 1 < closeIdx do
    let tk := toks[p]!
    if tk.text == ";" then
      p := p + 1; continue
    if tk.kind == .ident &&
        (tk.text == "public" || tk.text == "private" || tk.text == "protected") &&
        toks[p + 1]?.map (·.text) == some ":" then
      p := p + 2; continue
    if tk.kind == .ident &&
        (tk.text == "static_assert" || tk.text == "_Static_assert") then
      p := p + 1
      if p < closeIdx && toks[p]!.text == "(" then p := skipBalancedTok toks p "(" ")"
      if p < closeIdx && toks[p]!.text == ";" then p := p + 1
      continue
    if tk.kind == .ident &&
        (tk.text == "using" || tk.text == "typedef" || tk.text == "friend") then
      while p + 1 < closeIdx && toks[p]!.text != ";" do
        if toks[p]!.text == "{" then p := skipBalancedTok toks p "{" "}"
        else p := p + 1
      if p + 1 < closeIdx && toks[p]!.text == ";" then p := p + 1
      continue
    if tk.kind == .ident && tk.text == "template" then
      p := p + 1
      if p < closeIdx && toks[p]!.text == "<" then
        p := (skipAngleTok? toks p).getD (p + 1)
      continue
    if tk.kind == .ident &&
        (tk.text == "struct" || tk.text == "class" || tk.text == "union" || tk.text == "enum") then
      let isEnum := tk.text == "enum"
      let mut q := p + 1
      if isEnum && q < closeIdx &&
          (toks[q]!.text == "class" || toks[q]!.text == "struct") then q := q + 1
      if q < closeIdx && toks[q]!.kind == .ident then q := q + 1
      if q < closeIdx && toks[q]!.text == ":" then
        while q < closeIdx && toks[q]!.text != "{" && toks[q]!.text != ";" do q := q + 1
      if q < closeIdx && toks[q]!.text == "{" then
        let bodyEnd := skipBalancedTok toks q "{" "}"
        if isEnum then
          let mut e := q + 1
          while e + 1 < bodyEnd do
            if toks[e]!.kind == .ident then
              members := members.insert toks[e]!.text
              e := e + 1
              while e + 1 < bodyEnd && toks[e]!.text != "," do e := e + 1
              if e + 1 < bodyEnd && toks[e]!.text == "," then e := e + 1
            else e := e + 1
        p := bodyEnd
        while p + 1 < closeIdx && toks[p]!.text != ";" do
          if toks[p]!.kind == .ident then members := members.insert toks[p]!.text
          else if toks[p]!.text == "[" then p := skipBalancedTok toks p "[" "]"; continue
          else if toks[p]!.text == "{" then p := skipBalancedTok toks p "{" "}"; continue
          p := p + 1
        if p + 1 < closeIdx && toks[p]!.text == ";" then p := p + 1
        continue
    let decls := tryParseLocalDecls toks p
    let mut scan := p
    let mut isMethod := false
    let mut methName? : Option String := none
    while scan + 1 < closeIdx do
      let st := toks[scan]!
      if st.text == ";" then break
      else if st.text == "=" || st.text == "{" then break
      else if st.text == "(" then
        isMethod := true
        if scan > p && toks[scan - 1]!.kind == .ident then
          let prevNm := toks[scan - 1]!.text
          let beforePrev := if scan >= 2 then toks[scan - 2]!.text else ""
          if prevNm != "operator" && beforePrev != "~" then
            methName? := some prevNm
        break
      scan := scan + 1
    if isMethod then
      if let some m := methName? then members := members.insert m
      p := skipBalancedTok toks scan "(" ")"
      while p + 1 < closeIdx do
        if toks[p]!.text == ";" then p := p + 1; break
        else if toks[p]!.text == "{" then p := skipBalancedTok toks p "{" "}"; break
        else p := p + 1
    else
      for (_, _, nm) in decls do
        members := members.insert nm
      while p + 1 < closeIdx && toks[p]!.text != ";" do
        if toks[p]!.text == "{" then p := skipBalancedTok toks p "{" "}"
        else if toks[p]!.text == "(" then p := skipBalancedTok toks p "(" ")"
        else p := p + 1
      if p + 1 < closeIdx && toks[p]!.text == ";" then p := p + 1
  return members

private def parseAggHeader? (toks : Array RawTok) (startIdx : Nat) :
    Option (Option String × Array String × Nat) := Id.run do
  let n := toks.size
  let mut q := startIdx + 1
  let mut clsName? : Option String := none
  if q < n && toks[q]!.kind == .ident && toks[q]!.text != "final" then
    clsName? := some toks[q]!.text
    q := q + 1
  if q < n && toks[q]!.kind == .ident && toks[q]!.text == "final" then
    q := q + 1
  let mut bases : Array String := #[]
  if q < n && toks[q]!.text == ":" then
    q := q + 1
    while q < n do
      let t := toks[q]!.text
      if t == "{" then break
      else if t == ";" || t == "=" || t == "(" || t == ")" then return none
      else if toks[q]!.kind == .ident &&
          (t == "public" || t == "protected" || t == "private" || t == "virtual") then
        q := q + 1
      else if t == "," || t == "::" then
        q := q + 1
      else if t == "<" then
        q := (skipAngleTok? toks q).getD (q + 1)
      else if toks[q]!.kind == .ident then
        let mut lastNm := t
        q := q + 1
        while q + 1 < n && toks[q]!.text == "::" && toks[q + 1]!.kind == .ident do
          lastNm := toks[q + 1]!.text
          q := q + 2
        bases := bases.push lastNm
      else
        q := q + 1
  if q < n && toks[q]!.text == "{" then
    return some (clsName?, bases, q)
  return none

private def findOutOfLineClassName? (toks : Array RawTok) (openParenIdx : Nat) :
    Option String := Id.run do
  let mut q := openParenIdx
  if q >= 1 && toks[q - 1]!.kind == .ident then
    q := q - 1
    if q >= 1 && toks[q - 1]!.text == "~" then q := q - 1
  else
    let mut back := 0
    while q >= 1 && back < 3 && toks[q - 1]!.text != "::" &&
        toks[q - 1]!.text != ";" && toks[q - 1]!.text != "{" && toks[q - 1]!.text != "}" do
      q := q - 1
      back := back + 1
      if toks[q]!.text == "operator" then break
  if q >= 2 && toks[q - 1]!.text == "::" then
    let mut c := q - 2
    if toks[c]!.text == ">" then
      let mut depth : Nat := 1
      while c > 0 && depth > 0 do
        c := c - 1
        if toks[c]!.text == ">" then depth := depth + 1
        else if toks[c]!.text == "<" then depth := depth - 1
      if c == 0 then return none
      c := c - 1
    if toks[c]!.kind == .ident then return some toks[c]!.text
  return none

private def skipPostParamQuals (toks : Array RawTok) (startIdx : Nat) : Nat := Id.run do
  let n := toks.size
  let mut q := startIdx
  while q < n do
    let tk := toks[q]!
    if tk.kind == .ident &&
        (tk.text == "const" || tk.text == "noexcept" || tk.text == "override" ||
         tk.text == "final" || tk.text == "mutable") then
      q := q + 1
      if tk.text == "noexcept" && q < n && toks[q]!.text == "(" then
        q := skipBalancedTok toks q "(" ")"
    else if tk.text == "->" then
      q := q + 1
      while q < n && toks[q]!.text != "{" && toks[q]!.text != ";" && toks[q]!.text != ":" do
        if toks[q]!.text == "<" then
          q := (skipAngleTok? toks q).getD (q + 1)
        else q := q + 1
    else break
  return q

private def extractLambdaInitCaps (toks : Array RawTok) (openB closeB : Nat) :
    Array (Nat × String) := Id.run do
  let mut out : Array (Nat × String) := #[]
  let mut p := openB + 1
  let mut dP : Nat := 0; let mut dB : Nat := 0; let mut dC : Nat := 0
  while p < closeB do
    let tk := toks[p]!
    if tk.text == "(" then dP := dP + 1
    else if tk.text == ")" && dP > 0 then dP := dP - 1
    else if tk.text == "[" then dB := dB + 1
    else if tk.text == "]" && dB > 0 then dB := dB - 1
    else if tk.text == "{" then dC := dC + 1
    else if tk.text == "}" && dC > 0 then dC := dC - 1
    else if dP == 0 && dB == 0 && dC == 0 && tk.kind == .ident &&
        toks[p + 1]?.map (·.text) == some "=" &&
        toks[p + 2]?.map (·.text) != some "=" then
      out := out.push (p, tk.text)
    p := p + 1
  return out

private def collectCandRefEdits (toks : Array RawTok)
    (candMap : Std.HashMap String (StructConstCand × String × String)) (isProbe : Bool) :
    Array TextEdit := Id.run do
  let mut edits : Array TextEdit := #[]
  let n := toks.size
  let mut scopes : Array (Std.HashSet String) := #[{}]
  let mut classMembers : Std.HashMap String (Std.HashSet String) := {}
  let mut pendingParams : Std.HashSet String := {}
  let mut pendingClassMembers : Option (Std.HashSet String) := none
  let mut classBraceIdx : Option Nat := none
  let mut pendingHdrClose : Array (Nat × Bool) := #[]
  let mut ifBlockScopes : Std.HashMap Nat (Std.HashSet String) := {}
  let mut stmtScopeDepths : Array (Nat × Nat) := #[]
  let mut ctorInitActive : Bool := false
  let mut declSiteIdxs : Std.HashSet Nat := {}
  let mut pendingActivations : Std.HashMap Nat (Array String) := {}
  let mut atStmtStart : Bool := true
  let mut braceDepth : Nat := 0
  let mut parenDepth : Nat := 0
  let mut i : Nat := 0
  while i < n do
    if let some nms := pendingActivations.get? i then
      let topIdx := scopes.size - 1
      let mut topS := scopes[topIdx]!
      for nm in nms do topS := topS.insert nm
      scopes := scopes.set! topIdx topS
    let tk := toks[i]!
    if isProbe && tk.kind == .ident &&
        (tk.text == "static_assert" || tk.text == "_Static_assert") &&
        (toks[i + 1]?.map (·.text) == some "(") then
      let sIdx := toks[i]!.startIdx
      let endTok := skipBalancedTok toks (i + 1) "(" ")"
      let eIdx := if endTok > 0 && endTok <= n then toks[endTok - 1]!.endIdx else tk.endIdx
      edits := edits.push {
        startIdx := sIdx, endIdx := eIdx, repl := "static_assert(1, \"probe\")"
      }
      i := endTok
      atStmtStart := false
      continue
    if tk.kind == .ident &&
        (tk.text == "struct" || tk.text == "class" || tk.text == "union") then
      if let some (clsName?, baseNames, bIdx) := parseAggHeader? toks i then
        let mut mems := collectClassMembers toks bIdx
        for bNm in baseNames do
          if let some bm := classMembers.get? bNm then
            mems := bm.fold (fun acc m => acc.insert m) mems
        if let some cNm := clsName? then
          classMembers := classMembers.insert cNm mems
        pendingClassMembers := some mems
        classBraceIdx := some bIdx
    if tk.kind == .ident &&
        (tk.text == "for" || tk.text == "if" || tk.text == "while" || tk.text == "switch") &&
        toks[i + 1]?.map (·.text) == some "(" then
      let afterP := skipBalancedTok toks (i + 1) "(" ")"
      scopes := scopes.push {}
      pendingHdrClose := pendingHdrClose.push (afterP - 1, tk.text == "if")
      parenDepth := parenDepth + 1
      atStmtStart := true
      i := i + 2
      continue
    if tk.text == "[" then
      let afterB := skipBalancedTok toks i "[" "]"
      let nxtT := toks[afterB]?.map (·.text) |>.getD ""
      if nxtT == "(" || nxtT == "{" || nxtT == "mutable" then
        for (cIdx, cNm) in extractLambdaInitCaps toks i (afterB - 1) do
          declSiteIdxs := declSiteIdxs.insert cIdx
          pendingParams := pendingParams.insert cNm
      atStmtStart := false
      i := i + 1
      continue
    if tk.text == "(" then
      parenDepth := parenDepth + 1
      let afterP := skipBalancedTok toks i "(" ")"
      let q := skipPostParamQuals toks afterP
      let postT := toks[q]?.map (·.text) |>.getD ""
      let prevT := if i > 0 then toks[i - 1]!.text else ""
      if (postT == "{" || postT == ":") && prevT != "sizeof" && prevT != "alignof" then
        if let some clsNm := findOutOfLineClassName? toks i then
          if let some mems := classMembers.get? clsNm then
            pendingParams := mems.fold (fun acc m => acc.insert m) pendingParams
        for (pIdx, pNm) in extractParamNames toks i (afterP - 1) do
          declSiteIdxs := declSiteIdxs.insert pIdx
          pendingParams := pendingParams.insert pNm
      atStmtStart := false
      i := i + 1
      continue
    if tk.text == ")" then
      if parenDepth > 0 then parenDepth := parenDepth - 1
      if pendingHdrClose.back?.map (·.1) == some i then
        let isIfHdr := pendingHdrClose.back?.map (·.2) |>.getD false
        pendingHdrClose := pendingHdrClose.pop
        let nextT := toks[i + 1]?.map (·.text) |>.getD ""
        if nextT == "{" then
          if scopes.size > 1 then
            let hdrS := scopes[scopes.size - 1]!
            scopes := scopes.pop
            pendingParams := hdrS.fold (fun acc nm => acc.insert nm) pendingParams
            if isIfHdr && !hdrS.isEmpty then
              ifBlockScopes := ifBlockScopes.insert braceDepth hdrS
        else
          stmtScopeDepths := stmtScopeDepths.push (braceDepth, parenDepth)
        atStmtStart := true
      else
        atStmtStart := false
      i := i + 1
      continue
    if tk.text == ":" then
      if !pendingParams.isEmpty && parenDepth == 0 then
        scopes := scopes.push pendingParams
        pendingParams := {}
        ctorInitActive := true
      atStmtStart := true
      i := i + 1
      continue
    if tk.text == "{" then
      braceDepth := braceDepth + 1
      if classBraceIdx == some i then
        scopes := scopes.push (pendingClassMembers.getD {})
        pendingClassMembers := none
        classBraceIdx := none
      else if ctorInitActive then
        ctorInitActive := false
      else
        scopes := scopes.push pendingParams
        pendingParams := {}
      atStmtStart := true
      i := i + 1
      continue
    if tk.text == "}" then
      if braceDepth > 0 then braceDepth := braceDepth - 1
      if scopes.size > 1 then scopes := scopes.pop
      pendingParams := {}
      let nextT := toks[i + 1]?.map (·.text) |>.getD ""
      if let some ifS := ifBlockScopes.get? braceDepth then
        ifBlockScopes := ifBlockScopes.erase braceDepth
        if nextT == "else" then
          if toks[i + 2]?.map (·.text) == some "{" then
            pendingParams := ifS.fold (fun acc nm => acc.insert nm) pendingParams
          else
            scopes := scopes.push ifS
            stmtScopeDepths := stmtScopeDepths.push (braceDepth, parenDepth)
      if nextT != "else" then
        while stmtScopeDepths.back? == some (braceDepth, parenDepth) do
          stmtScopeDepths := stmtScopeDepths.pop
          if scopes.size > 1 then scopes := scopes.pop
      atStmtStart := true
      i := i + 1
      continue
    if tk.text == ";" then
      if parenDepth == 0 then
        pendingParams := {}
        let nextT := toks[i + 1]?.map (·.text) |>.getD ""
        if nextT != "else" then
          while stmtScopeDepths.back? == some (braceDepth, parenDepth) do
            stmtScopeDepths := stmtScopeDepths.pop
            if scopes.size > 1 then scopes := scopes.pop
      atStmtStart := true
      i := i + 1
      continue
    if atStmtStart && scopes.size >= 2 then
      let localDecls := tryParseLocalDecls toks i
      if !localDecls.isEmpty then
        for (dIdx, actIdx, nm) in localDecls do
          declSiteIdxs := declSiteIdxs.insert dIdx
          if actIdx == i then
            let topIdx := scopes.size - 1
            scopes := scopes.set! topIdx (scopes[topIdx]!.insert nm)
          else
            let cur := pendingActivations.getD actIdx #[]
            pendingActivations := pendingActivations.insert actIdx (cur.push nm)
        atStmtStart := false
    if tk.kind == .ident && tk.text == "sizeof" then
      let mut k : Nat := 0
      while toks[i + 1 + k]?.map (·.text) == some "(" do k := k + 1
      if k > 0 then
        let hasGlobal := toks[i + 1 + k]?.map (·.text) == some "::"
        let nmIdx := i + 1 + k + (if hasGlobal then 1 else 0)
        if toks[nmIdx]?.map (·.kind) == some .ident then
          let mut allClose := true
          for c in [:k] do
            if toks[nmIdx + 1 + c]?.map (·.text) != some ")" then allClose := false
          if allClose then
            let nm := toks[nmIdx]!.text
            let endTokIdx := nmIdx + k
            if hasGlobal || !isShadowed scopes nm then
              if let some (_, sizeofRepl, _) := candMap.get? nm then
                edits := edits.push {
                  startIdx := tk.startIdx, endIdx := toks[endTokIdx]!.endIdx, repl := sizeofRepl
                }
            i := endTokIdx + 1
            atStmtStart := false
            continue
      else
        let hasGlobal := toks[i + 1]?.map (·.text) == some "::"
        let nmIdx := i + 1 + (if hasGlobal then 1 else 0)
        if toks[nmIdx]?.map (·.kind) == some .ident then
          let nm := toks[nmIdx]!.text
          let nextTxt := toks[nmIdx + 1]?.map (·.text) |>.getD ""
          if nextTxt != "." && nextTxt != "->" && nextTxt != "::" &&
              nextTxt != "[" && nextTxt != "(" then
            if hasGlobal || !isShadowed scopes nm then
              if let some (_, sizeofRepl, _) := candMap.get? nm then
                edits := edits.push {
                  startIdx := tk.startIdx, endIdx := toks[nmIdx]!.endIdx, repl := sizeofRepl
                }
            i := nmIdx + 1
            atStmtStart := false
            continue
    if tk.kind == .ident then
      if let some (_, _, refRepl) := candMap.get? tk.text then
        let prev := if i > 0 then toks[i - 1]!.text else ""
        let nextTxt := toks[i + 1]?.map (·.text) |>.getD ""
        if prev == "::" then
          let isUnaryGlobal :=
            i == 1 ||
            (toks[i - 2]!.text != ">" &&
              (toks[i - 2]!.kind != .ident || stmtExprKeywords.contains toks[i - 2]!.text))
          if isUnaryGlobal && nextTxt != "(" then
            edits := edits.push {
              startIdx := toks[i - 1]!.startIdx, endIdx := tk.endIdx, repl := refRepl
            }
        else if prev != "." && prev != "->" && !declSiteIdxs.contains i &&
            !isShadowed scopes tk.text then
          let prevIsDeclTy := i > 0 && toks[i - 1]!.kind == .ident &&
            prev != "return" && prev != "case" && prev != "else" && prev != "sizeof"
          if !prevIsDeclTy && nextTxt != "(" then
            edits := edits.push {
              startIdx := tk.startIdx, endIdx := tk.endIdx, repl := refRepl
            }
    if tk.kind != .pp then atStmtStart := false
    i := i + 1
  return edits

private def splitTopLevelCsv (inner : String) : List String := Id.run do
  let cs := inner.toList.toArray
  let n := cs.size
  let mut out : List String := []
  let mut curStart : Nat := 0
  let mut depth : Nat := 0
  let mut i : Nat := 0
  while i < n do
    let c := cs[i]!
    if c == '/' && cs[i + 1]? == some '/' then
      i := skipLineCommentEnd cs (i + 2)
    else if c == '/' && cs[i + 1]? == some '*' then
      i := skipBlockCommentEnd cs (i + 2)
    else if c == '"' then
      i := skipQuotedEnd cs (i + 1) '"'
    else if c == '\'' then
      i := skipQuotedEnd cs (i + 1) '\''
    else if c == '{' || c == '(' || c == '[' then
      depth := depth + 1; i := i + 1
    else if c == '}' || c == ')' || c == ']' then
      if depth > 0 then depth := depth - 1
      i := i + 1
    else if c == ',' && depth == 0 then
      let part := (sliceChars cs curStart i).trimAscii.toString
      out := out ++ [part]
      i := i + 1
      curStart := i
    else
      i := i + 1
  let tail := (sliceChars cs curStart n).trimAscii.toString
  if !tail.isEmpty then
    out := out ++ [tail]
  return out

private def stripOuterBraces (s : String) : Except String String := do
  let t := s.trimAscii.toString
  if t.startsWith "{" && t.endsWith "}" then
    let inner := (t.drop 1).dropEnd 1
    pure inner.toString
  else
    throw ("expected brace-enclosed initializer '{ ... }', got '" ++ t ++ "'")

private def splitDesignatedField? (item : String) : Option (String × String) := Id.run do
  let t := item.trimAscii.toString
  if !t.startsWith "." then return none
  let cs := t.toList.toArray
  let mut k : Nat := 1
  while k < cs.size && cs[k]!.isWhitespace do k := k + 1
  let s := k
  while k < cs.size && isIdentContChar cs[k]! do k := k + 1
  if k == s then return none
  let fld := sliceChars cs s k
  while k < cs.size && cs[k]!.isWhitespace do k := k + 1
  if cs[k]? != some '=' then return none
  let rhs := (sliceChars cs (k + 1) cs.size).trimAscii.toString
  return some (fld, rhs)

private structure ConstEvalCtx where
  layout : LayoutEnv
  consts : Std.HashMap String Int
  macros : Std.HashMap String (Array C0.Tok)
  funcMacros : Std.HashMap String C0.FuncMacro
  typedefs : Std.HashSet String
  structs : Std.HashSet String
  unions : Std.HashSet String
  fns : Std.HashMap String (C0Type × List C0Type) := {}
  roSyms : Std.HashMap String (String × Nat × Option Nat) := {}
  usingAliases : Std.HashMap String String := {}
  realFnPtr : Bool := true
  strSymPrefix : String := "__cpp0_ro"

private structure PackRelocState where
  relocs : Array RoRelocEntry := #[]
  extraStrs : Array (String × List UInt8) := #[]
  strMap : Std.HashMap (List UInt8) String := {}
  nextStrIdx : Nat := 0
  addrTakenFns : Std.HashSet String := {}

private abbrev PackM := StateT PackRelocState (Except String)

private def replaceScopeOp (s : String) : String :=
  String.intercalate "__" (s.splitOn "::")

private def stripOuterParensStr (s : String) : String := Id.run do
  let mut cur := s.trimAscii.toString
  while cur.startsWith "(" && cur.endsWith ")" do
    let cs := cur.toList.toArray
    let mut depth : Nat := 0
    let mut wrapsAll := true
    for i in [:cs.size] do
      let c := cs[i]!
      if c == '(' then depth := depth + 1
      else if c == ')' then
        depth := depth - 1
        if depth == 0 && i + 1 < cs.size then
          wrapsAll := false
          break
    if !wrapsAll then break
    cur := ((cur.drop 1).dropEnd 1).toString.trimAscii.toString
  return cur

private def normalizeSpaces (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isWhitespace then ' ' else c)

private def stripTrailingPtrQuals (s : String) : String := Id.run do
  let mut cur := s.trimAscii.toString
  for _ in [:4] do
    let mut changed := false
    for q in ["const", "volatile", "restrict", "__restrict__"] do
      if cur.endsWith q then
        let pfx := (cur.dropEnd q.length).toString
        if pfx.isEmpty || pfx.endsWith " " || pfx.endsWith "*" || pfx.endsWith "\t" then
          cur := pfx.trimAscii.toString
          changed := true
    if !changed then break
  cur

private def resolveCastPtrElemSize? (ctx : ConstEvalCtx) (castInner : String) :
    Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
  let t0 := stripTrailingPtrQuals (normalizeSpaces castInner)
  let resolveNamed (raw : String) : Option C0Type :=
    let noLead := if raw.startsWith "::" then (raw.drop 2).toString.trimAscii.toString else raw
    let nm := replaceScopeOp noLead
    if ctx.structs.contains nm then some (C0Type.structRef nm)
    else if ctx.unions.contains nm then some (C0Type.unionRef nm)
    else if ctx.typedefs.contains nm then some (C0Type.typedefRef nm)
    else none
  if !t0.endsWith "*" then
    let words := (t0.splitOn " ").filter fun w =>
      !w.isEmpty && w != "const" && w != "volatile" && w != "struct" && w != "union" && w != "class"
    let joined := String.intercalate " " words
    let noLead :=
      if joined.startsWith "::" then (joined.drop 2).toString.trimAscii.toString else joined
    if let some rhs := ctx.usingAliases.get? (replaceScopeOp noLead) then
      resolveCastPtrElemSize? ctx rhs fuel
    else match resolveNamed joined with
    | some cty =>
      match resolveType ctx.layout cty with
      | .ok (.ptr .void) => some 1
      | .ok (.ptr el) =>
        match typeSizeAlign ctx.layout el with
        | .ok (sz, _) => if sz == 0 then none else some sz
        | .error _ => none
      | _ => none
    | none => none
  else
    let baseRaw := (t0.dropEnd 1).toString.trimAscii.toString
    let words := (baseRaw.splitOn " ").filter fun w =>
      !w.isEmpty && w != "const" && w != "volatile" && w != "struct" && w != "union" && w != "class"
    let baseJoined := String.intercalate " " words
    let baseNoLead :=
      if baseJoined.startsWith "::" then (baseJoined.drop 2).toString.trimAscii.toString
      else baseJoined
    let base := replaceScopeOp baseNoLead
    if base.endsWith "*" then some 8
    else if base == "void" || base == "char" || base == "signed char" ||
        base == "unsigned char" || base == "uint8_t" || base == "int8_t" ||
        base == "u8" || base == "i8" || base == "bool" then some 1
    else if base == "short" || base == "unsigned short" || base == "uint16_t" ||
        base == "int16_t" || base == "u16" || base == "i16" then some 2
    else if base == "int" || base == "unsigned" || base == "unsigned int" ||
        base == "uint32_t" || base == "int32_t" || base == "u32" || base == "i32" then some 4
    else if base == "long" || base == "unsigned long" || base == "long long" ||
        base == "unsigned long long" || base == "size_t" || base == "uintptr_t" ||
        base == "intptr_t" || base == "ptrdiff_t" || base == "uint64_t" ||
        base == "int64_t" || base == "u64" || base == "i64" ||
        base == "double" || base == "f64" then some 8
    else if let some rhs := ctx.usingAliases.get? base then
      resolveCastPtrElemSize? ctx (rhs ++ "*") fuel
    else
      match (resolveNamed baseNoLead).bind (fun cty => (typeSizeAlign ctx.layout cty).toOption) with
      | some (sz, _) => if sz == 0 then none else some sz
      | none => none

private def stripCxxCastHead? (kw : String) (t : String) : Option (String × String) :=
  if !t.startsWith kw then none
  else
    let afterKw := (t.drop kw.length).toString.trimAsciiStart.toString
    if !afterKw.startsWith "<" then none
    else Id.run do
      let cs := afterKw.toList.toArray
      let mut angleDepth : Nat := 0
      let mut angleEnd : Option Nat := none
      for i in [:cs.size] do
        let c := cs[i]!
        if c == '<' then angleDepth := angleDepth + 1
        else if c == '>' then
          if angleDepth > 0 then angleDepth := angleDepth - 1
          if angleDepth == 0 then angleEnd := some i; break
      match angleEnd with
      | some ae =>
        let inner := (sliceChars cs 1 ae).trimAscii.toString
        let afterAng := (sliceChars cs (ae + 1) cs.size).trimAsciiStart.toString
        if !afterAng.startsWith "(" then none
        else
          let acs := afterAng.toList.toArray
          let mut pDepth : Nat := 0
          let mut pEnd : Option Nat := none
          for j in [:acs.size] do
            let c := acs[j]!
            if c == '(' then pDepth := pDepth + 1
            else if c == ')' then
              if pDepth > 0 then pDepth := pDepth - 1
              if pDepth == 0 then pEnd := some j; break
          match pEnd with
          | some pe =>
            if pe + 1 != acs.size then none
            else
              let argStr := (sliceChars acs 1 pe).trimAscii.toString
              some (inner, argStr)
          | none => none
      | none => none

private def extractLeadingCastPtrStep? (ctx : ConstEvalCtx) (s : String) :
    Bool × Option Nat × String :=
  let t := s.trimAscii.toString
  if let some (inner, argStr) :=
      stripCxxCastHead? "reinterpret_cast" t <|>
      stripCxxCastHead? "static_cast" t <|>
      stripCxxCastHead? "const_cast" t then
    (true, resolveCastPtrElemSize? ctx inner 4, argStr)
  else if !t.startsWith "(" then (false, none, t)
  else Id.run do
    let cs := t.toList.toArray
    let mut depth : Nat := 0
    let mut closeIdx : Option Nat := none
    for i in [:cs.size] do
      if cs[i]! == '(' then depth := depth + 1
      else if cs[i]! == ')' then
        depth := depth - 1
        if depth == 0 then closeIdx := some i; break
    match closeIdx with
    | some ci =>
      let rest := (sliceChars cs (ci + 1) cs.size).trimAscii.toString
      if rest.isEmpty then (false, none, t)
      else
        let inner := (sliceChars cs 1 ci).trimAscii.toString
        let st? := resolveCastPtrElemSize? ctx inner 4
        -- Only treat `(...) rest` as a C-style pointer cast when `inner` resolves to a pointer
        -- type or syntactically contains `*` (avoiding mis-parsing `(&k_s) + 1` as a cast).
        if st?.isSome || inner.contains '*' then
          (true, st?, rest)
        else
          (false, none, t)
    | none => (false, none, t)

private def stripLeadingSimpleCast (s : String) : String :=
  let t := s.trimAscii.toString
  if !t.startsWith "(" then t
  else Id.run do
    let cs := t.toList.toArray
    let mut depth : Nat := 0
    let mut closeIdx : Option Nat := none
    for i in [:cs.size] do
      if cs[i]! == '(' then depth := depth + 1
      else if cs[i]! == ')' then
        depth := depth - 1
        if depth == 0 then closeIdx := some i; break
    match closeIdx with
    | some ci =>
      let rest := (sliceChars cs (ci + 1) cs.size).trimAscii.toString
      if rest.isEmpty then t else rest
    | none => t

private def resolveFnPtrTargetStr (ctx : ConstEvalCtx) (retTy : C0Type) (paramTys : List C0Type)
    (valStr : String) : Except String (Option String) := do
  let t0 := stripOuterParensStr valStr
  let tNull := stripOuterParensStr (stripLeadingSimpleCast valStr)
  if tNull == "0" || tNull == "nullptr" || tNull == "NULL" || tNull == "0U" || tNull == "0u" ||
      tNull == "0ULL" || tNull == "0ull" then
    return none
  let t1 :=
    if t0.startsWith "&" then stripOuterParensStr (t0.drop 1).toString
    else t0
  let sym := replaceScopeOp t1
  let some (fnRet, fnParams) := ctx.fns.get? sym
    | throw s!"unknown function '{sym}' in static const struct function-pointer initializer"
  let expRet ← resolveType ctx.layout retTy
  let gotRet ← resolveType ctx.layout fnRet
  let expPs ← paramTys.mapM (resolveType ctx.layout)
  let gotPs ← fnParams.mapM (resolveType ctx.layout)
  if gotRet != expRet || gotPs != expPs then
    throw s!"function '{sym}' signature mismatch in static const struct initializer"
  return some sym

private def splitSymAddendStr (s : String) : String × Option (Int × String) := Id.run do
  let cs := s.toList.toArray
  let mut depth : Nat := 0
  for i in [:cs.size] do
    let c := cs[i]!
    if c == '(' || c == '[' then depth := depth + 1
    else if c == ')' || c == ']' then if depth > 0 then depth := depth - 1
    else if depth == 0 && (c == '+' || c == '-') && i > 0 then
      let lhs := (sliceChars cs 0 i).trimAscii.toString
      let rhs := (sliceChars cs (i + 1) cs.size).trimAscii.toString
      if !lhs.isEmpty && !rhs.isEmpty then
        return (lhs, some (if c == '+' then 1 else -1, rhs))
  return (s, none)

private def splitSymIndexStr (s : String) : String × Option String := Id.run do
  let cs := s.toList.toArray
  if cs.isEmpty || cs[cs.size - 1]! != ']' then
    return (s, none)
  let mut depth : Nat := 0
  let mut openIdx : Option Nat := none
  for i in [:cs.size] do
    let idx := cs.size - 1 - i
    let c := cs[idx]!
    if c == ']' then depth := depth + 1
    else if c == '[' then
      depth := depth - 1
      if depth == 0 then
        openIdx := some idx
        break
  match openIdx with
  | some oi =>
    let lhs := (sliceChars cs 0 oi).trimAscii.toString
    let inner := (sliceChars cs (oi + 1) (cs.size - 1)).trimAscii.toString
    if !lhs.isEmpty && !inner.isEmpty then (lhs, some inner) else (s, none)
  | none => (s, none)

private def evalCppConstExprStr (ctx : ConstEvalCtx) (exprStr : String) : Except String Int := do
  let trimmed := exprStr.trimAscii.toString
  if trimmed == "nullptr" || trimmed == "NULL" then
    return 0
  let norm := replaceScopeOp trimmed
  let lexOut ← C0.tokenizeWithMacros norm {}
  let expToks ← C0.expandToksWithMacros ctx.macros ctx.funcMacros lexOut.toks
  let expr ← C0.parseConstExprToks expToks ctx.consts ctx.typedefs ctx.structs ctx.unions
  C0.evalConstIntExpr ctx.layout ctx.consts expr

private def writeBytesLE (buf : Array UInt8) (off bits : Nat) (v : Int) :
    Except String (Array UInt8) := do
  let minSigned : Int := -(Int.ofNat (2 ^ (bits - 1)))
  let maxUnsigned : Int := Int.ofNat (2 ^ bits) - 1
  if v < minSigned || v > maxUnsigned then
    throw s!"constant initializer {v} out of {bits}-bit range"
  let word := (BitVec.ofInt bits v).toNat
  let nBytes := bits / 8
  let mut out := buf
  for k in [:nBytes] do
    out := out.set! (off + k) (UInt8.ofNat ((word >>> (8 * k)) &&& 0xff))
  return out

private def writeBitfieldLE (buf : Array UInt8) (unitOff unitBytes localBit width : Nat)
    (v : Int) : Array UInt8 := Id.run do
  let mut cur : Nat := 0
  for k in [:unitBytes] do
    cur := cur ||| (buf[unitOff + k]!.toNat <<< (8 * k))
  let mask := (1 <<< width) - 1
  let bits := ((BitVec.ofInt 64 v).toNat &&& mask) <<< localBit
  let updated :=
    ((UInt64.ofNat cur &&& (~~~UInt64.ofNat (mask <<< localBit))) ||| UInt64.ofNat bits).toNat
  let mut out := buf
  for k in [:unitBytes] do
    out := out.set! (unitOff + k) (UInt8.ofNat ((updated >>> (8 * k)) &&& 0xff))
  return out

mutual
  private partial def packFieldValue (ctx : ConstEvalCtx) (buf : Array UInt8) (baseOff : Nat)
      (loc : FieldLoc) (valStr : String) : PackM (Array UInt8) := do
    match loc with
    | .regular fOff fty _ =>
      packTypeValue ctx buf (baseOff + fOff) fty valStr
    | .bitfield unitOff unitBytes localBit width declTy =>
      let v ← MonadExcept.ofExcept (evalCppConstExprStr ctx valStr)
      let rDeclTy ← MonadExcept.ofExcept (resolveType ctx.layout declTy)
      let normV := if rDeclTy == .bool then (if v == 0 then 0 else 1) else v
      pure (writeBitfieldLE buf (baseOff + unitOff) unitBytes localBit width normV)

  private partial def packTypeValue (ctx : ConstEvalCtx) (buf : Array UInt8) (off : Nat)
      (ty : C0Type) (valStr : String) : PackM (Array UInt8) := do
    let rty ← MonadExcept.ofExcept (resolveType ctx.layout ty)
    let trimmed := valStr.trimAscii.toString
    match rty with
    | .bool =>
      let v ← MonadExcept.ofExcept (evalCppConstExprStr ctx trimmed)
      MonadExcept.ofExcept (writeBytesLE buf off 8 (if v == 0 then 0 else 1))
    | .int _ bits =>
      let v ← MonadExcept.ofExcept (evalCppConstExprStr ctx trimmed)
      MonadExcept.ofExcept (writeBytesLE buf off bits v)
    | .fnPtr retTy paramTys =>
      if !ctx.realFnPtr then
        throw "function-pointer field in static const struct requires real_fnptr := true"
      match ← MonadExcept.ofExcept (resolveFnPtrTargetStr ctx retTy paramTys trimmed) with
      | none => pure buf
      | some fnSym =>
        modify fun st => {
          st with
          relocs := st.relocs.push { off, sym := fnSym, isCode := true, addend := 0 }
          addrTakenFns := st.addrTakenFns.insert fnSym
        }
        pure buf
    | .ptr _ =>
      if !ctx.realFnPtr then
        throw "pointer field in static const struct requires real_fnptr := true"
      let tNull := stripOuterParensStr (stripLeadingSimpleCast trimmed)
      if tNull == "0" || tNull == "nullptr" || tNull == "NULL" || tNull == "0U" || tNull == "0u" ||
          tNull == "0ULL" || tNull == "0ull" then
        return buf
      if tNull.startsWith "\"" then
        let bytes ← MonadExcept.ofExcept (parseAdjStringBytes tNull)
        let st ← get
        let strSym ← match st.strMap.get? bytes with
          | some s => pure s
          | none =>
            let s := s!"{ctx.strSymPrefix}_fstr_{st.nextStrIdx}"
            set {
              st with
              extraStrs := st.extraStrs.push (s, bytes)
              strMap := st.strMap.insert bytes s
              nextStrIdx := st.nextStrIdx + 1
            }
            pure s
        modify fun s =>
          { s with relocs := s.relocs.push { off, sym := strSym, isCode := false } }
        return buf
      -- Parse pointer-arithmetic expressions recursively, splitting top-level `+`/`-` BEFORE
      -- peeling casts on the LHS (matching C++ precedence), keeping the outermost cast stride,
      -- failing closed on unresolved cast types, and enforcing `[0, targetSz]` bounds.
      let rec parsePtrOffsetStr (fuel : Nat) (e0 : String) :
          Except String (String × Int × Nat × Option Nat) := do
        if fuel == 0 then
          throw s!"pointer initializer nesting too deep: '{trimmed}'"
        let cur := stripOuterParensStr e0
        let (basePart, addPart?) := splitSymAddendStr cur
        match addPart? with
        | some (sgn, rhs) =>
          let (roSym, baseOff, step, totalSz?) ← parsePtrOffsetStr (fuel - 1) basePart
          if step == 0 then
            throw s!"cannot determine cast pointer element size in '{trimmed}'"
          let n ← evalCppConstExprStr ctx rhs
          pure (roSym, baseOff + sgn * n * Int.ofNat step, step, totalSz?)
        | none =>
          let (isCast, st?, nxt) := extractLeadingCastPtrStep? ctx cur
          if isCast then
            let (roSym, baseOff, _, totalSz?) ← parsePtrOffsetStr (fuel - 1) nxt
            -- Mark unresolved cast targets with `step = 0` so any arithmetic on them fails closed,
            -- while plain casts without outer arithmetic still preserve `baseOff`.
            pure (roSym, baseOff, st?.getD 0, totalSz?)
          else
            let base1 :=
              if cur.startsWith "&" then stripOuterParensStr (cur.drop 1).toString
              else cur
            let (baseRaw, idxPart?) := splitSymIndexStr base1
            let baseSym := replaceScopeOp (stripOuterParensStr baseRaw)
            let some (roSym, elemStep, totalSz?) := ctx.roSyms.get? baseSym
              | throw s!"unsupported pointer initializer '{trimmed}' in static const struct"
            let idxBytes : Int ← match idxPart? with
              | none => pure 0
              | some idxExpr =>
                let n ← evalCppConstExprStr ctx idxExpr
                pure (n * Int.ofNat elemStep)
            pure (roSym, idxBytes, elemStep, totalSz?)
      let (roSym, addBytes, _, totalSz?) ← MonadExcept.ofExcept (parsePtrOffsetStr 16 trimmed)
      if let some totalSz := totalSz? then
        if addBytes < 0 || addBytes > Int.ofNat totalSz then
          throw s!"constant pointer offset {addBytes} out of bounds [0, {totalSz}] in '{trimmed}'"
      let rel : RoRelocEntry :=
        { off, sym := roSym, isCode := false, addend := Int64.ofInt addBytes }
      modify fun s => { s with relocs := s.relocs.push rel }
      pure buf
    | .array elem (some len) =>
      let relem ← MonadExcept.ofExcept (resolveType ctx.layout elem)
      if trimmed.startsWith "\"" then
        match relem with
        | .int _ 8 =>
          let bytes ← MonadExcept.ofExcept (parseAdjStringBytes trimmed)
          if bytes.length + 1 > len then
            throw (s!"string literal ({bytes.length + 1} bytes incl. NUL) " ++
              s!"exceeds fixed array length {len}")
          let mut out := buf
          for (b, idx) in bytes.zipIdx do
            out := out.set! (off + idx) b
          pure out
        | _ => throw "string literal initializer requires 8-bit char/u8/i8 array"
      else
        let inner ← MonadExcept.ofExcept (stripOuterBraces trimmed)
        let items := splitTopLevelCsv inner
        if items.length > len then
          throw s!"excess elements ({items.length} > {len}) in array initializer"
        let (elemSz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout relem)
        let mut out := buf
        for idx in [:items.length] do
          out ← packTypeValue ctx out (off + idx * elemSz) relem items[idx]!
        pure out
    | .structRef _ | .unionRef _ | .anonAggregate _ _ =>
      packAggregateValue ctx buf off rty trimmed
    | other =>
      throw s!"unsupported field type {repr other} in static const struct initializer"

  private partial def packAggregateValue (ctx : ConstEvalCtx) (buf : Array UInt8) (off : Nat)
      (aggTy : C0Type) (initStr : String) : PackM (Array UInt8) := do
    let lay ← MonadExcept.ofExcept (getAggregateLayout ctx.layout aggTy)
    let inner ← MonadExcept.ofExcept (stripOuterBraces initStr)
    let items := splitTopLevelCsv inner
    if items.isEmpty then
      return buf
    if lay.isUnion && items.length > 1 then
      throw s!"excess initializers ({items.length} > 1) for union '{initStr}'"
    let hasDesig := items.any (fun it => (splitDesignatedField? it).isSome)
    let mut out := buf
    if hasDesig then
      for it in items do
        let some (fld, rhs) := splitDesignatedField? it
          | throw s!"cannot mix positional and designated initializers in '{initStr}'"
        let loc ← MonadExcept.ofExcept (lookupField ctx.layout aggTy fld)
        out ← packFieldValue ctx out off loc rhs
    else
      if items.length > lay.fields.length then
        throw s!"excess initializers ({items.length} > {lay.fields.length}) for struct"
      for idx in [:items.length] do
        let (_, loc) := lay.fields[idx]!
        out ← packFieldValue ctx out off loc items[idx]!
    pure out
end

private def resolveStructCandType (layout : LayoutEnv) (cand : StructConstCand) :
    Except String (Option C0Type) := do
  let nm := manglePath cand.structParts
  if cand.hasAggKw then
    if cand.aggKw == "union" then
      if layout.unions.contains nm then return some (.unionRef nm)
      else throw s!"unknown union '{nm}' in static const declaration"
    else
      if layout.structs.contains nm then return some (.structRef nm)
      else throw s!"unknown struct '{nm}' in static const declaration"
  if layout.structs.contains nm then
    return some (.structRef nm)
  if layout.unions.contains nm then
    return some (.unionRef nm)
  match resolveType layout (.typedefRef nm) with
  | .ok t =>
    match t with
    | .structRef _ | .unionRef _ | .anonAggregate _ _ => pure (some t)
    | _ => pure none
  | .error _ => throw s!"unknown struct type '{nm}' in static const declaration"

private def collectC0ConstsAndNames (layout : LayoutEnv) (tu : TranslationUnit) :
    Std.HashMap String Int × Std.HashSet String × Std.HashSet String × Std.HashSet String ×
      Std.HashMap String (C0Type × List C0Type) ×
      Std.HashMap String (String × Nat × Option Nat) :=
  Id.run do
    let mut consts : Std.HashMap String Int := {}
    let mut typedefs : Std.HashSet String := {}
    let mut structs : Std.HashSet String := {}
    let mut unions : Std.HashSet String := {}
    let mut fns : Std.HashMap String (C0Type × List C0Type) := {}
    let mut roSyms : Std.HashMap String (String × Nat × Option Nat) := {}
    for d in tu.decls do
      match d with
      | .enumConsts items =>
        for (nm, v) in items do consts := consts.insert nm v
      | .typedef nm _ => typedefs := typedefs.insert nm
      | .structDef sd =>
        if sd.isUnion then unions := unions.insert sd.name
        else structs := structs.insert sd.name
      | .fnDef fd =>
        fns := fns.insert fd.name (fd.retTy, fd.params.map (·.1))
      | .fnDecl sig =>
        if !fns.contains sig.name then
          fns := fns.insert sig.name (sig.retTy, sig.params.map (·.1))
      | .constTable td =>
        let elemStep := match typeSizeAlign layout td.elemTy with
          | .ok (sz, _) => max 1 sz
          | .error _ => 1
        let nElems? : Option Nat := match td.lenExpr with
          | some le =>
            match evalConstIntExpr layout consts le with
            | .ok n => if n ≥ 0 then some n.toNat else none
            | .error _ => none
          | none =>
            match td.init with
            | .exprs xs => some xs.length
            | .strLit s => some (s.toUTF8.size + 1)
        roSyms := roSyms.insert td.name (td.name, elemStep, nElems?.map (· * elemStep))
      | _ => pure ()
    return (consts, typedefs, structs, unions, fns, roSyms)

private structure StructPreprocessOut where
  src : String
  alignOverrides : Std.HashMap String Nat := {}
  relocOverrides : Std.HashMap String (List RodataItem) := {}
  extraStrRodata : List (String × List UInt8) := []
  addrTakenFns : Std.HashSet String := {}

private def collectTopLevelUsingAliases (cs : Array Char) (toks : Array RawTok) :
    Std.HashMap String String := Id.run do
  let mut out : Std.HashMap String String := {}
  let mut depth : Nat := 0
  let mut i : Nat := 0
  while i < toks.size do
    let tk := toks[i]!
    if tk.kind == .sym && tk.text == "{" then depth := depth + 1
    else if tk.kind == .sym && tk.text == "}" && depth > 0 then depth := depth - 1
    else if depth == 0 && tk.kind == .ident && tk.text == "using" && i + 3 < toks.size then
      let nm := toks[i + 1]!; let eq := toks[i + 2]!
      if nm.kind == .ident && eq.kind == .sym && eq.text == "=" then
        let mut j := i + 3
        while j < toks.size && !(toks[j]!.kind == .sym && toks[j]!.text == ";") do j := j + 1
        if j < toks.size && i + 3 < j then
          let rhs := (sliceChars cs toks[i + 3]!.startIdx toks[j]!.startIdx).trimAscii.toString
          out := out.insert nm.text rhs
        i := j
    i := i + 1
  out

private def preprocessStructConsts (src : String) (hdrMap : Std.HashMap String String)
    (stripStrings : String → Except String String)
    (realFnPtr : Bool := true) (strSymPrefix : String := "__cpp0_ro") :
    Except String StructPreprocessOut := do
  let cs := src.toList.toArray
  let toks := scanRawToks cs
  let cands := findStructConstDecls cs toks
  if cands.isEmpty then
    return { src }
  let mut probeDeclEdits : Array TextEdit := #[]
  let mut candRefMap : Std.HashMap String (StructConstCand × String × String) := {}
  for c in cands do
    let sym := c.varName ++ "__ro_bytes"
    let cty := c.cTypeStr
    let refRepl :=
      if c.isArray then s!"((const {cty} *){sym})"
      else s!"(*((const {cty} *){sym}))"
    probeDeclEdits := probeDeclEdits.push {
      startIdx := c.declStart, endIdx := c.declEnd,
      repl := s!"static const u8 {sym}[1] = \{ 0 }; " ++
        s!"static inline const {cty} * {sym}__mchk(void) \{ return (const {cty} *){sym}; }"
    }
    candRefMap := candRefMap.insert c.varName (c, s!"sizeof({cty})", refRepl)
  let probeRefEdits := collectCandRefEdits toks candRefMap true
  let probeSrcRaw := applyTextEdits src (probeDeclEdits ++ probeRefEdits)
  let probeSrc ← stripStrings probeSrcRaw
  let probeTu ← compileCpp0ToC0 probeSrc hdrMap (realFnPtr := realFnPtr)
  let probeLayout ← C0.buildLayoutEnv probeTu (allowRodata := true)
  let encProbe ← encodeScopeOp probeSrc
  let lexOut ← C0.tokenizeWithMacros encProbe hdrMap
  let (consts, typedefs, structs, unions, fns, roSyms0) :=
    collectC0ConstsAndNames probeLayout probeTu
  let mut roSyms := roSyms0
  for c in cands do
    let sym := c.varName ++ "__ro_bytes"
    if let .ok (some aggTy) := resolveStructCandType probeLayout c then
      let sz := match getAggregateLayout probeLayout aggTy with
        | .ok lay => max 1 lay.size
        | .error _ => 1
      let totalSz? : Option Nat :=
        if !c.isArray then some sz
        else match c.lenText? with
          | some lt =>
            match (lt.trimAscii.toString).toNat? with
            | some n => some (n * sz)
            | none => none
          | none =>
            let trimmedInit := c.initText.trimAscii.toString
            if trimmedInit.startsWith "{" && trimmedInit.endsWith "}" then
              let inner := ((trimmedInit.drop 1).dropEnd 1).toString.trimAscii.toString
              if inner.isEmpty then some 0
              else some ((splitTopLevelCsv inner).length * sz)
            else none
      roSyms := roSyms.insert c.varName (sym, sz, totalSz?)
  let ctx : ConstEvalCtx := {
    layout := probeLayout, consts, macros := lexOut.macros,
    funcMacros := lexOut.funcMacros, typedefs, structs, unions,
    fns, roSyms, usingAliases := collectTopLevelUsingAliases cs toks, realFnPtr, strSymPrefix
  }
  let mut finalDeclEdits : Array TextEdit := #[]
  let mut finalRefMap : Std.HashMap String (StructConstCand × String × String) := {}
  let mut alignOverrides : Std.HashMap String Nat := {}
  let mut relocOverrides : Std.HashMap String (List RodataItem) := {}
  let mut packSt : PackRelocState := {}
  for c in cands do
    let some aggTy ← resolveStructCandType probeLayout c | continue
    let lay ← getAggregateLayout probeLayout aggTy
    if lay.size == 0 then
      throw s!"zero-sized struct in static const '{c.varName}'"
    packSt := { packSt with relocs := #[] }
    let (totalBa, stAfter) ←
      if c.isArray then
        let inner ← stripOuterBraces c.initText
        let rows := splitTopLevelCsv inner
        let count ← match c.lenText? with
          | some lt =>
            let n ← evalCppConstExprStr ctx lt
            if n ≤ 0 then throw s!"array '{c.varName}' length must be positive"
            if rows.length > n.toNat then
              throw s!"excess rows in static const '{c.varName}[{n}]'"
            pure n.toNat
          | none =>
            if rows.isEmpty then throw s!"static const '{c.varName}[]' cannot be empty"
            pure rows.length
        let runArr : PackM ByteArray := do
          let mut buf := Array.replicate (count * lay.size) (0 : UInt8)
          for idx in [:rows.length] do
            buf ← packAggregateValue ctx buf (idx * lay.size) aggTy rows[idx]!
          pure (ByteArray.mk buf)
        runArr.run packSt
      else
        let runOne : PackM ByteArray := do
          let buf ← packAggregateValue ctx (Array.replicate lay.size (0 : UInt8)) 0 aggTy c.initText
          pure (ByteArray.mk buf)
        runOne.run packSt
    packSt := stAfter
    let sym := c.varName ++ "__ro_bytes"
    let cty := c.cTypeStr
    let declRepl := s!"static const u8 {sym}[{totalBa.size}] = {formatByteArrayInit totalBa};"
    let refRepl :=
      if c.isArray then s!"((const {cty} *){sym})"
      else s!"(*((const {cty} *){sym}))"
    finalDeclEdits := finalDeclEdits.push {
      startIdx := c.declStart, endIdx := c.declEnd, repl := declRepl
    }
    finalRefMap := finalRefMap.insert c.varName (c, s!"({totalBa.size}ULL)", refRepl)
    alignOverrides := alignOverrides.insert sym (max 1 lay.align)
    if !packSt.relocs.isEmpty then
      let items ← bytesAndRelocsToItems totalBa packSt.relocs.toList
      relocOverrides := relocOverrides.insert sym items
  if finalDeclEdits.isEmpty then
    return { src }
  let finalRefEdits := collectCandRefEdits toks finalRefMap false
  let finalSrc := applyTextEdits src (finalDeclEdits ++ finalRefEdits)
  return {
    src := finalSrc
    alignOverrides
    relocOverrides
    extraStrRodata := packSt.extraStrs.toList
    addrTakenFns := packSt.addrTakenFns
  }

/-! ## 3. Pass A: Expression-Position String Literal Interning -/

private def byteArrayQualTypes : Std.HashSet String :=
  Std.HashSet.ofList ["char", "u8", "i8", "uint8_t", "int8_t"]

private def isStaticConstByteArrayInit (stmtToks : Array String) : Bool :=
  if stmtToks.size < 6 then false
  else if stmtToks.back? != some "=" then false
  else if stmtToks[stmtToks.size - 2]? != some "]" then false
  else
    let prefixToks := stmtToks.toList
    prefixToks.contains "static" && prefixToks.contains "const" &&
      prefixToks.any byteArrayQualTypes.contains && !prefixToks.contains "*"

private def isPassThroughDirective (dir : String) : Bool :=
  dir == "include" || dir == "pragma" || dir == "line" || dir == "error" || dir == "warning"

private def preprocessStringLiterals (src : String) (startIdx : Nat := 0)
    (strSymPrefix : String := "__cpp0_ro") :
    Except String (String × List (String × List UInt8)) := do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : String := ""
  let mut i : Nat := 0
  let mut atLineStart := true
  let mut parenDepth : Nat := 0
  let mut pendingAssert := false
  let mut assertParens : List (Nat × Bool) := []
  let mut stmtToks : Array String := #[]
  let mut strMap : Std.HashMap (List UInt8) String := {}
  let mut interned : Array (String × List UInt8) := #[]
  let mut nextIdx := startIdx
  while i < n do
    let c := cs[i]!
    if c == '/' && cs[i + 1]? == some '/' then
      let endI := skipLineCommentEnd cs (i + 2)
      out := out ++ sliceChars cs i endI
      i := endI; atLineStart := true
    else if c == '/' && cs[i + 1]? == some '*' then
      let endI := skipBlockCommentEnd cs (i + 2)
      out := out ++ sliceChars cs i endI
      i := endI; atLineStart := false
    else if c == '\'' then
      let endI := skipQuotedEnd cs (i + 1) '\''
      out := out ++ sliceChars cs i endI
      stmtToks := stmtToks.push "'"
      i := endI; atLineStart := false
    else if atLineStart && c == '#' then
      let dir := peekPpDirName cs (i + 1)
      if isPassThroughDirective dir then
        let endI := skipPpDirectiveEnd cs (i + 1)
        out := out ++ sliceChars cs i endI
        i := endI; atLineStart := true
        stmtToks := #[]
      else
        out := out.push '#'
        i := i + 1; atLineStart := false
        stmtToks := #[]
    else if c == '"' then
      let endI := skipQuotedEnd cs (i + 1) '"'
      let inAssertMsg := match assertParens.head? with
        | some (d, true) => d == parenDepth
        | _ => false
      let skipVerbatim := stmtToks.back? == some "extern" || inAssertMsg
      if skipVerbatim then
        out := out ++ sliceChars cs i endI
        stmtToks := stmtToks.push "\""
        i := endI; atLineStart := false
      else if isStaticConstByteArrayInit stmtToks then
        let (rawBytes, curEnd) ← decodeAdjacentStringBytes cs i
        let initBytes := rawBytes ++ [0]
        if stmtToks.size >= 4 && stmtToks[stmtToks.size - 4]? == some "[" then
          if let some capN := (stmtToks[stmtToks.size - 3]!).toNat? then
            if initBytes.length > capN then
              throw (s!"string literal ({initBytes.length} bytes incl. NUL) exceeds " ++
                s!"fixed array length {capN}")
        out := out ++ formatByteListInit initBytes
        stmtToks := stmtToks.push "\""
        i := curEnd; atLineStart := false
      else
        let (combined, curEnd) ← decodeAdjacentStringBytes cs i
        let sym ← match strMap.get? combined with
          | some s => pure s
          | none =>
            let s := s!"{strSymPrefix}_str_{nextIdx}"
            nextIdx := nextIdx + 1
            strMap := strMap.insert combined s
            interned := interned.push (s, combined)
            pure s
        let afterWs := skipTriviaForAdjStr cs curEnd
        let inParenSizeof : Bool := Id.run do
          let mut k : Nat := 0
          while k < stmtToks.size && stmtToks[stmtToks.size - 1 - k]? == some "(" do
            k := k + 1
          if k == 0 then return false
          if stmtToks.size <= k || stmtToks[stmtToks.size - 1 - k]? != some "sizeof" then
            return false
          let mut pos := afterWs
          for _ in [:k] do
            if cs[pos]? != some ')' then return false
            pos := skipTriviaForAdjStr cs (pos + 1)
          return true
        let inBareSizeof := stmtToks.back? == some "sizeof" && cs[afterWs]? != some '['
        let isIndexed := cs[afterWs]? == some '['
        let afterSizeof := stmtToks.back? == some "sizeof"
        let needsSpace := (inBareSizeof || (isIndexed && afterSizeof)) &&
          (out.back?.map isIdentContChar |>.getD false)
        let symRef := if needsSpace then " " ++ sym else sym
        let repl :=
          if inParenSizeof || inBareSizeof || isIndexed then symRef
          else s!"((const char *){sym})"
        out := out ++ repl
        stmtToks := stmtToks.push sym
        i := curEnd; atLineStart := false
    else if isIdentStartChar c then
      let s := i
      i := i + 1
      while i < n && isIdentContChar cs[i]! do i := i + 1
      let w := sliceChars cs s i
      out := out ++ w
      pendingAssert := w == "static_assert" || w == "_Static_assert"
      stmtToks := stmtToks.push w
      atLineStart := false
    else
      out := out.push c
      i := i + 1
      if c == '\n' then
        atLineStart := true
      else if !c.isWhitespace then
        atLineStart := false
        if c == '(' then
          parenDepth := parenDepth + 1
          if pendingAssert then
            assertParens := (parenDepth, false) :: assertParens
            pendingAssert := false
          stmtToks := stmtToks.push "("
        else if c == ')' then
          if assertParens.head?.map (·.1) == some parenDepth then
            assertParens := assertParens.tail!
          if parenDepth > 0 then parenDepth := parenDepth - 1
          pendingAssert := false
          stmtToks := stmtToks.push ")"
        else if c == ',' then
          assertParens := match assertParens with
            | (d, sc) :: rest => if d == parenDepth then (d, true) :: rest else (d, sc) :: rest
            | [] => []
          stmtToks := stmtToks.push ","
        else if c == ';' || c == '{' || c == '}' then
          pendingAssert := false
          stmtToks := #[]
        else
          pendingAssert := false
          stmtToks := stmtToks.push (String.singleton c)
  if interned.isEmpty then
    return (out, [])
  let decls := interned.toList.map fun (sym, bs) =>
    s!"static const char {sym}[] = {formatCharBytesInit bs};"
  return (String.intercalate "\n" decls ++ "\n" ++ out, interned.toList)

/-- Preprocess C++0 source for first-class `.rodata`: lowers top-level `static const <StructTy>`
singletons/tables (Pass B) and interns expression-position string literals (Pass A). -/
def preprocessCpp0Rodata (src : String) (hdrMap : Std.HashMap String String := {})
    (startStrIdx : Nat := 0) (strSymPrefix : String := "__cpp0_ro")
    (realFnPtr : Bool := true) :
    Except String RodataPreprocessResult := do
  let stOut ← preprocessStructConsts src hdrMap
    (fun s => do let (s', _) ← preprocessStringLiterals s 0 strSymPrefix; pure s')
    realFnPtr strSymPrefix
  let (afterStrings, internedStrings) ←
    preprocessStringLiterals stOut.src startStrIdx strSymPrefix
  pure {
    src := afterStrings
    internedStrings
    alignOverrides := stOut.alignOverrides
    relocOverrides := stOut.relocOverrides
    extraStrRodata := stOut.extraStrRodata
    addrTakenFns := stOut.addrTakenFns
  }

end LeanQbe.T.Frontend.C0.Cpp

end

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Frontend.C0

/-! ## 4. Elaborator (`elabCpp0RodataTU` & Commands) -/

private meta def roListLit (elemTy : Lean.Expr) (elems : List Lean.Expr)
    (u : Level := .zero) : Lean.Expr :=
  let nilE := mkApp (Lean.mkConst ``List.nil [u]) elemTy
  elems.foldr (fun e acc => mkApp3 (Lean.mkConst ``List.cons [u]) elemTy e acc) nilE

private meta def roBvNatLit (wExpr : Lean.Expr) (n : Nat) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``BitVec.ofNat) wExpr (mkNatLit n)

private meta initialize cpp0RodataStrIdxExt : EnvExtension (NameMap Nat) ←
  registerEnvExtension (pure {})

private meta def elabRodataCppCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<cpp0_rodata!>" with
  | .ok stx => elabCommand stx
  | .error err =>
    throwError "cpp0_rodata!: generated code failed to parse: {err}\n{src}"

private meta def elabAlignedConstTableDecl (ns : Name) (tbl : ResolvedConstTable)
    (align : Nat) (forceExpose : Bool)
    (itemsOverride? : Option (List RodataItem) := none) : CommandElabM Unit := do
  let tblName := tbl.name
  let valsName := ns ++ Name.mkSimple (tblName ++ "_vals")
  let len := tbl.vals.length
  let w := tbl.elemBits
  let (valsTy, valsExpr) ←
    if tbl.isBool then
      let bTy := Lean.mkConst ``Bool
      let vTy := mkApp (Lean.mkConst ``List [.zero]) bTy
      let es := tbl.vals.map fun n => Lean.mkConst (if n != 0 then ``Bool.true else ``Bool.false)
      pure (vTy, roListLit bTy es)
    else
      let bvTy := mkApp (Lean.mkConst ``BitVec) (mkNatLit w)
      let vTy := mkApp (Lean.mkConst ``List [.zero]) bvTy
      let es := tbl.vals.map fun n => roBvNatLit (mkNatLit w) n
      pure (vTy, roListLit bvTy es)
  liftCoreM <| addExposedDecl valsName valsTy valsExpr false
  let isPubScope := (← getScope).isPublic
  let homAttr := if isPubScope then "@[simp, grind hom]" else "@[simp, local grind hom]"
  elabRodataCppCmd <|
    s!"{homAttr} theorem {tblName}_vals_length : {tblName}_vals.length = {len} := by rfl"
  let eb := tbl.elemBytes
  let bs := tbl.vals.foldl (fun acc v =>
    (List.range eb).foldl (fun bAcc k =>
      bAcc.push (UInt8.ofNat ((v >>> (8 * k)) &&& 0xFF))) acc) ByteArray.empty
  let rd : RodataDef := match itemsOverride? with
    | some items => { name := tblName, align := max 1 align, items, isGlobal := false }
    | none => RodataDef.ofBytes tblName bs (max 1 align) false
  let rdName := ns ++ Name.mkSimple (tblName ++ "_rodata")
  liftCoreM <| addExposedDecl rdName (Lean.mkConst ``LeanQbe.T.RodataDef)
    (rodataDefToExpr rd) forceExpose

private meta def elabCpp0RodataLModPrelude (tu0 : TranslationUnit)
    (preRes : RodataPreprocessResult) (exits : List Sym := [])
    (forceExpose pruneInline flattenElseIf balancedSwitch cyclic : Bool := false)
    (realFnPtr : Bool := true) :
    CommandElabM LModule := do
  let tu : TranslationUnit :=
    if preRes.addrTakenFns.isEmpty then tu0
    else
      {
        tu0 with
        decls := tu0.decls.map fun
          | .fnDef fd =>
            if preRes.addrTakenFns.contains fd.name then .fnDef { fd with isInline := false }
            else .fnDef fd
          | d => d
      }
  let layout ← match buildLayoutEnv tu (allowRodata := true) with
    | .ok e => pure e
    | .error err => throwError err
  let tblList ← match buildConstTables layout tu (allowRodata := true) with
    | .ok ts => pure ts
    | .error err => throwError err
  let lmod0 ← match lowerTranslationUnit tu (pruneInline := pruneInline)
      (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
      (rodataTables := true) with
    | .ok m => pure m
    | .error err => throwError err
  let lmod1 : LModule := if exits.isEmpty then lmod0 else
    { lmod0 with fns := lmod0.fns.map fun f => { f with body := promoteExitCalls exits f.body } }
  let extraRds : List RodataDef := preRes.extraStrRodata.map fun (sym, raw) =>
    RodataDef.ofBytes sym (ByteArray.mk (raw ++ [0]).toArray) 1 false
  let rodataBase := lmod1.rodata.map fun rd =>
    let rd1 := match preRes.alignOverrides.get? rd.name with
      | some al => { rd with align := al }
      | none => rd
    match preRes.relocOverrides.get? rd.name with
    | some items => { rd1 with items }
    | none => rd1
  let rodata' := extraRds ++ rodataBase
  for rd in rodata' do
    if !rd.alignOk then
      throwError "cpp0_rodata!: invalid alignment {rd.align} for '.rodata' symbol '{rd.name}'"
    if !rd.isPic && !realFnPtr then
      throwError "cpp0_rodata!: non-PIC '.rodata' symbol '{rd.name}'"
  let lmod : LModule := { lmod1 with rodata := rodata' }
  if cyclic then
    if let .error err := checkLModuleCyclic lmod then throwError err
  else
    if let .error err := checkLModuleAcyclic lmod then throwError err
  let env ← getEnv
  let ns ← getCurrNamespace
  let hasWp := env.contains `LeanQbe.T.wp_join_group
  for rd in extraRds do
    let rdName := ns ++ Name.mkSimple (rd.name ++ "_rodata")
    liftCoreM <| addExposedDecl rdName (Lean.mkConst ``LeanQbe.T.RodataDef)
      (rodataDefToExpr rd) forceExpose
  for tbl in tblList do
    let itemsOv? := preRes.relocOverrides.get? tbl.name
    match preRes.alignOverrides.get? tbl.name with
    | some al => elabAlignedConstTableDecl ns tbl al forceExpose itemsOv?
    | none =>
      match itemsOv? with
      | some _ => elabAlignedConstTableDecl ns tbl 8 forceExpose itemsOv?
      | none => elabConstTableDecls ns tbl forceExpose hasWp (asRodata := true)
  for ct in lmod.callTables do
    let ctName := ns ++ Name.mkSimple ct.name
    let ctVal := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
      (mkStrLit ct.name)
      (roListLit (Lean.mkConst ``LeanQbe.T.Sym) (ct.targets.map mkStrLit))
    let (ctTy, ctVal) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.CallTable, ctVal)
    liftCoreM <| addExposedAbbrev ctName ctTy ctVal forceExpose
  pure lmod

private meta def elabRodataModuleExtras (pfx : Name) (lmod : LModule)
    (internedStrings : List (String × List UInt8)) (emitModule : Bool) : CommandElabM Unit := do
  let pfxStr := pfx.toString
  if !emitModule then return ()
  elabRodataCppCmd <|
    s!"theorem {pfxStr}_rodata_wf : {pfxStr}_module.rodataWf :=\n" ++
    "  LeanQbe.T.Module.rodataWf_of_checkRodataWf (by decide)"
  if lmod.rodata.all (·.isPic) then
    elabRodataCppCmd <|
      s!"theorem {pfxStr}_rodata_pic : {pfxStr}_module.rodataIsPic = true := by decide"
  else
    elabRodataCppCmd <|
      s!"theorem {pfxStr}_rodata_hasRelocs :\n" ++
      s!"    {pfxStr}_module.rodata.any LeanQbe.T.RodataDef.hasRelocs = true := by decide"
  for rd in lmod.rodata do
    elabRodataCppCmd <|
      s!"theorem {rd.name}_rodata_alignOk : {rd.name}_rodata.alignOk = true := by decide"
    elabRodataCppCmd <|
      s!"theorem {rd.name}_mem_rodata :\n" ++
      s!"    {rd.name}_rodata ∈ {pfxStr}_module.rodata := by\n" ++
      s!"  dsimp only [{pfxStr}_module, {pfxStr}_rodata]\n" ++
      "  simp [List.mem_cons]"
  for ((sym, raw), k) in internedStrings.zipIdx do
    let rawRepr := "[" ++ String.intercalate ", " (raw.map fun b => s!"({b.toNat} : UInt8)") ++ "]"
    let rawDef := s!"{pfxStr}_str_{k}_raw"
    let rdDef := s!"{pfxStr}_str_{k}_rodata"
    let evThm := s!"{pfxStr}_str_{k}_evalBytes"
    elabRodataCppCmd <| s!"def {rawDef} : List UInt8 := {rawRepr}"
    elabRodataCppCmd <| s!"def {rdDef} : LeanQbe.T.RodataDef := {sym}_rodata"
    elabRodataCppCmd <|
      s!"theorem {evThm} :\n" ++
      s!"    {rdDef}.evalBytes = {rawDef} ++ [0] := by\n" ++
      "  decide"
    elabRodataCppCmd <|
      s!"theorem {pfxStr}_str_{k}_nul :\n" ++
      s!"    ({rdDef}.evalBytes)[{raw.length}]? = some 0 := by\n" ++
      s!"  rw [{evThm}]\n" ++
      s!"  exact LeanQbe.T.Frontend.C0.rawCStrBytes_nul_at_end {rawDef}"
    if !raw.contains 0 then
      elabRodataCppCmd <|
        s!"theorem {pfxStr}_str_{k}_no_interior_nul :\n" ++
        s!"    ∀ i < {raw.length}, ({rdDef}.evalBytes)[i]? ≠ some 0 := by\n" ++
        s!"  rw [{evThm}]\n" ++
        s!"  exact LeanQbe.T.Frontend.C0.rawCStrBytes_no_interior_nul {rawDef} (by decide)"

/-- Elaborate an already-lowered `C0.TranslationUnit` with `.rodata` support
(`rodataTables := true`), using `lFnToLeanExprM` + (`emitWf`) `lFnToTFlatExpr` +
`C0.c0_wf_of_denote` (`<= std3`, never `encodeLFnTFlat`), emitting `<pfx>_rodata`, `<pfx>_module`,
`<pfx>_rodata_wf`, `<pfx>_rodata_pic`, `<rd.name>_mem_rodata`, and per-string NUL proofs. -/
meta def elabCpp0RodataTU (modPrefix? : Option Name) (tu : TranslationUnit)
    (preRes : RodataPreprocessResult := { src := "" }) (exits : List Sym := [])
    (forceExpose : Bool := false) (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (realFnPtr : Bool := true) : CommandElabM Unit := do
  let lmod ← elabCpp0RodataLModPrelude tu preRes exits forceExpose
    pruneInline flattenElseIf balancedSwitch cyclic realFnPtr
  let env ← getEnv
  let ns ← getCurrNamespace
  if emitWf && !env.contains ``C0.c0_wf_of_denote then
    throwError "elabCpp0RodataTU (emitWf := true): import LeanQbe.T.Frontend.C0.ProjectElab"
  let mut fnConstNames : Array Name := #[]
  let mut wfEntries : Array (Name × Name) := #[]
  for lfn in lmod.fns do
    let leanName := ns ++ Name.mkSimple lfn.name
    let bodyName := ns ++ Name.mkSimple (lfn.name ++ "_body")
    let (funcExpr, asExpr, rsExpr) ← liftTermElabM (lFnToLeanExprM lfn)
    let funcTy := mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr
    let (funcTyS, funcExprS) ← c0ShareCommon (funcTy, funcExpr)
    liftCoreM <| addExposedDecl bodyName funcTyS funcExprS forceExpose
    modifyEnv fun env => c0LFnExt.modifyState env (·.insert bodyName lfn)
    let fnExpr := mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
      (mkStrLit lfn.name) asExpr rsExpr (Lean.mkConst bodyName)
    let (fnTyS, fnExprS) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Fn, fnExpr)
    liftCoreM <| addExposedDecl leanName fnTyS fnExprS forceExpose
    if registerShapes then
      modifyEnv fun env =>
        let env := c0ShapeExt.addEntry env (leanName, lfn.shape)
        c0ShapeExt.addEntry env (bodyName, lfn.shape)
    if emitWf then
      let tfExpr ← match lFnToTFlatExpr lfn with
        | .ok e => pure e
        | .error err => throwError "elabCpp0RodataTU: {err}"
      let wfName := ns ++ Name.mkSimple (lfn.name ++ "_wf")
      let wfTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Func.Wf) asExpr rsExpr (Lean.mkConst bodyName)
      let funcUniv ← liftTermElabM (getLevel funcTyS)
      let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [funcUniv]) funcTyS (Lean.mkConst bodyName)
      let wfVal := mkAppN (Lean.mkConst ``C0.c0_wf_of_denote)
        #[asExpr, rsExpr, Lean.mkConst bodyName, tfExpr, reflPf]
      let (wfTyS, wfValS) ← c0ShareCommon (wfTy, wfVal)
      liftCoreM <| addDecl (.thmDecl {
        name := wfName, levelParams := [], type := wfTyS, value := wfValS
      })
      wfEntries := wfEntries.push (leanName, wfName)
    fnConstNames := fnConstNames.push leanName
  if let some pfx := modPrefix? then
    if lmod.rodata.isEmpty then
      let rdType := Lean.mkConst ``LeanQbe.T.RodataDef
      let roName := ns ++ Name.mkSimple (pfx.toString ++ "_rodata")
      let roTy := mkApp (Lean.mkConst ``List [.zero]) rdType
      let roVal := roListLit rdType []
      liftCoreM <| addExposedDecl roName roTy roVal forceExpose
    let fnsName ← elabC0ModuleFooter ns pfx fnConstNames.toList lmod forceExpose emitModule true
    if emitWf then
      let fnType := Lean.mkConst ``LeanQbe.T.Fn
      let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
      let fnsWfName := ns ++ Name.mkSimple (pfx.toString ++ "_fns_wf")
      let fnsConst := Lean.mkConst fnsName
      let fnsWfTy ← liftTermElabM <| withLocalDeclD `f fnType fun f => do
        let memTy ← mkAppM ``Membership.mem #[fnsConst, f]
        let bodyTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.Wf) f
        mkForallFVars #[f] (← mkArrow memTy bodyTy)
      let (_, fnsWfVal) := buildFnsWfTree fnType fnsTy wfEntries 0 wfEntries.size
      let (fnsWfTy, fnsWfVal) ← c0ShareCommon (fnsWfTy, fnsWfVal)
      liftCoreM <| addDecl (.thmDecl {
        name := fnsWfName, levelParams := [], type := fnsWfTy, value := fnsWfVal
      })
    elabRodataModuleExtras pfx lmod preRes.internedStrings emitModule

private meta def sanitizeSymTag (s : String) : String :=
  String.ofList <| s.toList.map fun c => if isIdentContChar c then c else '_'

private meta def hex8OfUInt64 (h : UInt64) : String :=
  let digits := (List.range 8).reverse.map fun i =>
    let d := ((h.toNat >>> (4 * i)) &&& 0xf)
    if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + d - 10)
  String.ofList digits

private meta def compilePreprocessedCpp0 (src : String) (modPrefix? : Option Name := none)
    (realFnPtr : Bool := true) :
    CommandElabM (RodataPreprocessResult × TranslationUnit) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let hdrMap := getC0Headers env
  let startIdx := (cpp0RodataStrIdxExt.getState env).find? ns |>.getD 0
  let scopeStr := match modPrefix? with
    | some pfx => if ns.isAnonymous then pfx.toString else s!"{ns}_{pfx}"
    | none => if ns.isAnonymous then "anon" else ns.toString
  let strSymPrefix := s!"__cpp0_ro_{sanitizeSymTag scopeStr}_{hex8OfUInt64 (hash src)}"
  let preRes ← match preprocessCpp0Rodata src hdrMap startIdx strSymPrefix
      (realFnPtr := realFnPtr) with
    | .ok r => pure r
    | .error err => throwError "cpp0_rodata!: {err}"
  let tu ← match compileCpp0ToC0 preRes.src hdrMap (realFnPtr := realFnPtr) with
    | .ok tu => pure tu
    | .error err => throwError err
  modifyEnv fun e => cpp0RodataStrIdxExt.modifyState e fun m =>
    m.insert ns (startIdx + preRes.internedStrings.length)
  pure (preRes, tu)

/-- Preprocess C++0 source with `.rodata` lowering, compile via `Cpp.Lower.compileCpp0ToC0`,
and elaborate all functions, `.rodata` objects, and SLRO theorems. -/
meta def elabCpp0RodataModule (modPrefix? : Option Name) (src : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (realFnPtr : Bool := true) : CommandElabM Unit := do
  let (preRes, tu) ← compilePreprocessedCpp0 src modPrefix? (realFnPtr := realFnPtr)
  elabCpp0RodataTU modPrefix? tu preRes exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic (realFnPtr := realFnPtr)

/-- Preprocess C++0 source, generate `c0_record_bytes!` views for structs, and elaborate
`.rodata`-backed functions/module definitions in one shot. -/
meta def elabCpp0RodataAndRecordBytes (modPrefix? : Option Name)
    (filter? : Option (List String)) (src : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (realFnPtr : Bool := true) : CommandElabM Unit := do
  let (preRes, tu) ← compilePreprocessedCpp0 src modPrefix? (realFnPtr := realFnPtr)
  let structsSrc := emitC0StructsOnly tu
  elabC0RecordBytes filter? structsSrc
  emitCpp0RecordF64Markers tu filter?
  elabCpp0RodataTU modPrefix? tu preRes exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch cyclic (realFnPtr := realFnPtr)

private meta def elabCpp0RodataCStr (cstrId : Syntax) (symOpt? : Option (TSyntax `str))
    (litStr : String) : CommandElabM Unit := do
  let nm := cstrId.getId.toString
  let cSym := match symOpt? with | some s => s.getString | none => nm
  let litRepr := reprStr litStr
  let symRepr := reprStr cSym
  let cmds : List String :=
    [ s!"def {nm}.str : String := {litRepr}"
    , s!"def {nm}.ba : ByteArray := LeanQbe.T.Frontend.C0.cstrBytes {nm}.str"
    , s!"def {nm}.bytes : List UInt8 := {nm}.ba.data.toList"
    , s!"@[reducible] def {nm}.len : Nat := {litStr.utf8ByteSize}"
    , s!"theorem {nm}.bytes_length : {nm}.bytes.length = {nm}.len + 1 :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.cstrBytes_length {nm}.str"
    , s!"def {nm}.rodataDef : LeanQbe.T.RodataDef :=\n" ++
      s!"  LeanQbe.T.RodataDef.ofCStr {symRepr} {nm}.str false"
    , s!"theorem {nm}.rodataDef_evalBytes : {nm}.rodataDef.evalBytes = {nm}.bytes := by\n" ++
      s!"  simp [{nm}.rodataDef, LeanQbe.T.RodataDef.ofCStr, LeanQbe.T.RodataDef.ofBytes,\n" ++
      s!"    LeanQbe.T.RodataDef.evalBytes, LeanQbe.T.RodataItem.listEvalBytes,\n" ++
      s!"    LeanQbe.T.RodataItem.evalBytes, {nm}.bytes, {nm}.ba]"
    , s!"theorem {nm}.rodataDef_alignOk : {nm}.rodataDef.alignOk = true :=\n" ++
      s!"  LeanQbe.T.RodataDef.ofCStr_alignOk {symRepr} {nm}.str false"
    , s!"theorem {nm}.nul_at_end : {nm}.bytes[{nm}.len]? = some 0 :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.cstrBytes_nul_at_end {nm}.str"
    , s!"theorem {nm}.loadByte_wpRo " ++
      "{ro : LeanQbe.T.RoState} {Γ : LeanQbe.T.Env}\n" ++
      "    {rs : List LeanQbe.T.Ty} {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost}\n" ++
      "    {base : BitVec 64} {a : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
      "    {k : LeanQbe.T.Val LeanQbe.T.i8 → LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n" ++
      "    {R_ro : Mem 64 → Prop} {m : Mem 64} {i : Nat}\n" ++
      "    (hdisj : m.inter ro.mem = ∅)\n" ++
      s!"    (hro : (LeanQbe.T.bytes base {nm}.bytes ⋆ R_ro) ro.mem)\n" ++
      s!"    (hi : i < {nm}.len + 1)\n" ++
      "    (hAddr : a.val = base + BitVec.ofNat 64 i)\n" ++
      "    (hk : LeanQbe.T.wpRo ro Γ Q X\n" ++
      s!"      (k (BitVec.ofNat 8 ({nm}.bytes[i]'({nm}.bytes_length ▸ hi)).toNat)) m) :\n" ++
      "    LeanQbe.T.wpRo ro Γ Q X (.load LeanQbe.T.i8 a k) m := by\n" ++
      s!"  dsimp only [{nm}.bytes, {nm}.ba] at hro\n" ++
      "  exact LeanQbe.T.Frontend.C0.roCStr_loadByte_wpRo hdisj hro hi (by decide) hAddr hk"
    , s!"theorem {nm}.loadNul_wpRo " ++
      "{ro : LeanQbe.T.RoState} {Γ : LeanQbe.T.Env}\n" ++
      "    {rs : List LeanQbe.T.Ty} {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost}\n" ++
      "    {base : BitVec 64} {a : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
      "    {k : LeanQbe.T.Val LeanQbe.T.i8 → LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n" ++
      "    {R_ro : Mem 64 → Prop} {m : Mem 64}\n" ++
      "    (hdisj : m.inter ro.mem = ∅)\n" ++
      s!"    (hro : (LeanQbe.T.bytes base {nm}.bytes ⋆ R_ro) ro.mem)\n" ++
      s!"    (hAddr : a.val = base + BitVec.ofNat 64 {nm}.len)\n" ++
      "    (hk : LeanQbe.T.wpRo ro Γ Q X (k 0#8) m) :\n" ++
      "    LeanQbe.T.wpRo ro Γ Q X (.load LeanQbe.T.i8 a k) m := by\n" ++
      s!"  dsimp only [{nm}.bytes, {nm}.ba] at hro\n" ++
      "  exact LeanQbe.T.Frontend.C0.roCStr_loadNul_wpRo hdisj hro (by decide) hAddr hk"
    ]
  for cmdSrc in cmds do
    elabRodataCppCmd cmdSrc

/-! ## 5. User Commands (`cpp0_rodata*!`) -/

syntax "cpp0_rodata! " (cpp0DeclOpts)? (ident)? str : command
syntax "cpp0_rodata_decl! " (cpp0DeclOpts)? (ident)? str : command
syntax "cpp0_rodata_and_record_bytes! " (cpp0DeclOpts)? (ident)? ("[" ident,* "]")? str : command
syntax "cpp0_rodata_cstr! " ident ("(" &"sym" " := " str ")")? str : command
syntax "cpp0_rodata_table! " ident " : " ident ("(" &"sym" " := " str ")")?
  " := " "#[" roStructRow,* "]" : command

elab_rules : command
  | `(cpp0_rodata! $[$opts:cpp0DeclOpts]? $[$pfx:ident]? $src:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0RodataModule (pfx.map (·.getId)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (realFnPtr := cfg.realFnPtr)
  | `(cpp0_rodata_decl! $[$opts:cpp0DeclOpts]? $[$pfx:ident]? $src:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0RodataModule (pfx.map (·.getId)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (realFnPtr := cfg.realFnPtr)
  | `(cpp0_rodata_and_record_bytes! $[$opts:cpp0DeclOpts]? $[$pfx:ident]?
        $[ [ $ss:ident,* ] ]? $src:str) => do
    let cfg ← parseFullCpp0DeclOpts opts
    elabCpp0RodataAndRecordBytes (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (realFnPtr := cfg.realFnPtr)
  | `(cpp0_rodata_cstr! $id:ident $[(sym := $sym?:str)]? $s:str) =>
    elabCpp0RodataCStr id sym? s.getString
  | `(cpp0_rodata_table! $tblId:ident : $sId:ident $[(sym := $sym?:str)]?
        := #[ $rows:roStructRow,* ]) =>
    elabRodataStructTableCore tblId sId sym? rows.getElems

end LeanQbe.T.Frontend.C0.Cpp
