/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Surface.Ast
public import Std.Data.HashSet

/-!
# Official-Spec-Faithful Hare Surface Lexer (`Hare.Surface.Lexer`)

Tokenizes Hare `.ha` source text per `harelang.org/specification.html` §6.2–6.5, §6.7.9, §6.7.14:
- `//` line comments and balanced `#[ident(...)]` annotations (§6.2).
- Complete official Hare keyword table (§6.3) and attribute validation (§6.4).
- Longest-match operator lexing (§6.2.3, Appendix A).
- Hex (`0x`), octal (`0o`), binary (`0b`), and decimal integer literals with `_` digit separators,
  positive decimal exponents (`e`/`E`), and official suffixes (`i`, `u`, `z`, `i8`..`u64`, §6.7.9).
- Rune literals (`'a'`, named escapes, `\xHH`, `\uHHHH`, `\UHHHHHHHH`, §6.7.14) and string/raw
  string literals (§6.7.15).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Surface

public section

open LeanQbe.T.Frontend.Hare (IntTy)

/-- Token payload produced by the Hare surface lexer. -/
inductive TokKind where
  | ident (name : String)
  | kw (name : String)
  | attr (name : String)
  | sym (op : String)
  | intLit (val : Int) (suffix : Option IntTy)
  | runeLit (code : UInt32)
  | strLit (s : String)
  | eof
  deriving DecidableEq, Repr, Inhabited

/-- Token with 1-based source position. -/
structure Tok where
  kind : TokKind
  pos : Pos
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable description of a `TokKind` for error diagnostics. -/
def TokKind.desc : TokKind → String
  | .ident s => s!"identifier '{s}'"
  | .kw s => s!"keyword '{s}'"
  | .attr s => s!"attribute '@{s}'"
  | .sym s => s!"'{s}'"
  | .intLit v _ => s!"integer literal {v}"
  | .runeLit c => s!"rune literal U+{Nat.toDigits 16 c.toNat |> String.ofList}"
  | .strLit s => s!"string literal \"{s}\""
  | .eof => "end of file"

private def hareKeywords : Std.HashSet String :=
  Std.HashSet.ofList
    [ "abort", "align", "alloc", "append", "as", "assert", "bool", "break", "case"
    , "const", "continue", "def", "defer", "delete", "done", "else", "enum", "export"
    , "f32", "f64", "false", "fn", "for", "free", "i16", "i32", "i64", "i8", "if"
    , "insert", "int", "is", "len", "let", "match", "never", "nomem", "null"
    , "nullable", "offset", "opaque", "return", "rune", "size", "static", "str"
    , "struct", "switch", "true", "type", "u16", "u32", "u64", "u8", "uint", "uintptr"
    , "union", "use", "vaarg", "vaend", "valist", "vastart", "void", "yield", "_"
    ]

private def hareAttributes : Std.HashSet String :=
  Std.HashSet.ofList
    ["fini", "init", "packed", "symbol", "test", "threadlocal", "undefined"]

private def isIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

private def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isIdentCont (c : Char) : Bool :=
  isIdentStart c || isDigit c

private def isHexDigit (c : Char) : Bool :=
  isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def isOctDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '7'

private def isBinDigit (c : Char) : Bool :=
  c == '0' || c == '1'

private def digitVal (c : Char) : Nat :=
  if isDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else 10 + (c.toNat - 'A'.toNat)

private structure LexState where
  chars : Array Char
  idx : Nat := 0
  line : Nat := 1
  col : Nat := 1

private def LexState.pos (s : LexState) : Pos :=
  { line := s.line, col := s.col }

private def LexState.peek? (s : LexState) (off : Nat := 0) : Option Char :=
  s.chars[s.idx + off]?

private def LexState.adv1 (s : LexState) : LexState :=
  match s.chars[s.idx]? with
  | none => s
  | some '\n' => { s with idx := s.idx + 1, line := s.line + 1, col := 1 }
  | some _ => { s with idx := s.idx + 1, col := s.col + 1 }

private def LexState.adv (s : LexState) : Nat → LexState
  | 0 => s
  | n + 1 => s.adv1.adv n

private def lexErr {α : Type} (p : Pos) (msg : String) : Except String α :=
  throw s!"Hare lex error ({p.line}:{p.col}): {msg}"

private partial def skipWsAndComments (s : LexState) : LexState :=
  match s.peek? with
  | some ' ' | some '\t' | some '\n' | some '\r' => skipWsAndComments s.adv1
  | some '/' =>
    if s.peek? 1 == some '/' then
      let rec skipLine (t : LexState) : LexState :=
        match t.peek? with
        | none => t
        | some '\n' => t.adv1
        | some _ => skipLine t.adv1
      skipWsAndComments (skipLine (s.adv 2))
    else s
  | _ => s

private def parseEscape (s : LexState) (p : Pos) : Except String (Char × LexState) :=
  match s.peek? with
  | none => lexErr p "unterminated escape sequence"
  | some '0' => pure ('\x00', s.adv1)
  | some 'a' => pure (Char.ofNat 0x07, s.adv1)
  | some 'b' => pure (Char.ofNat 0x08, s.adv1)
  | some 'f' => pure (Char.ofNat 0x0C, s.adv1)
  | some 'n' => pure ('\n', s.adv1)
  | some 'r' => pure ('\r', s.adv1)
  | some 't' => pure ('\t', s.adv1)
  | some 'v' => pure (Char.ofNat 0x0B, s.adv1)
  | some '\\' => pure ('\\', s.adv1)
  | some '\'' => pure ('\'', s.adv1)
  | some '"' => pure ('"', s.adv1)
  | some 'x' => readHexEsc (s.adv1) 2 p
  | some 'u' => readHexEsc (s.adv1) 4 p
  | some 'U' => readHexEsc (s.adv1) 8 p
  | some c => lexErr p s!"unknown escape sequence '\\{c}'"
where
  readHexEsc (st : LexState) (n : Nat) (p : Pos) : Except String (Char × LexState) := do
    let mut cur := st
    let mut acc : Nat := 0
    for _ in [:n] do
      match cur.peek? with
      | some c =>
        if isHexDigit c then
          acc := acc * 16 + digitVal c
          cur := cur.adv1
        else lexErr p s!"expected {n} hex digits in escape sequence"
      | none => lexErr p "unterminated hex escape sequence"
    pure (Char.ofNat acc, cur)

private def lexRune (s : LexState) : Except String (Tok × LexState) := do
  let p := s.pos
  let s1 := s.adv1
  let (ch, s2) ← match s1.peek? with
    | none => lexErr p "unterminated rune literal"
    | some '\'' => lexErr p "empty rune literal"
    | some '\\' => parseEscape s1.adv1 p
    | some c => pure (c, s1.adv1)
  if s2.peek? != some '\'' then
    lexErr p "unterminated rune literal (expected closing `'')"
  pure ({ kind := .runeLit ch.val, pos := p }, s2.adv1)

private partial def lexDoubleStr (s : LexState) (p : Pos) (acc : List Char := []) :
    Except String (Tok × LexState) := do
  match s.peek? with
  | none => lexErr p "unterminated string literal"
  | some '"' => pure ({ kind := .strLit (String.ofList acc.reverse), pos := p }, s.adv1)
  | some '\\' =>
    let (ch, s') ← parseEscape s.adv1 p
    lexDoubleStr s' p (ch :: acc)
  | some c => lexDoubleStr s.adv1 p (c :: acc)

private partial def lexRawStr (s : LexState) (p : Pos) (acc : List Char := []) :
    Except String (Tok × LexState) :=
  match s.peek? with
  | none => lexErr p "unterminated raw string literal"
  | some '`' => pure ({ kind := .strLit (String.ofList acc.reverse), pos := p }, s.adv1)
  | some c => lexRawStr s.adv1 p (c :: acc)

private partial def readIdentWord (s : LexState) (acc : List Char := []) : String × LexState :=
  match s.peek? with
  | some c =>
    if isIdentCont c then readIdentWord s.adv1 (c :: acc) else (String.ofList acc.reverse, s)
  | none => (String.ofList acc.reverse, s)

private def parseIntSuffix (s : LexState) (p : Pos) : Except String (Option IntTy × LexState) :=
  match s.peek? with
  | some c =>
    if !isIdentStart c then pure (none, s)
    else
      let (w, s') := readIdentWord s
      match w with
      | "i" => pure (some .int, s')
      | "u" => pure (some .uint, s')
      | "z" => pure (some .size, s')
      | "i8" => pure (some .i8, s')
      | "i16" => pure (some .i16, s')
      | "i32" => pure (some .i32, s')
      | "i64" => pure (some .i64, s')
      | "u8" => pure (some .u8, s')
      | "u16" => pure (some .u16, s')
      | "u32" => pure (some .u32, s')
      | "u64" => pure (some .u64, s')
      | _ => lexErr p s!"invalid integer literal suffix '{w}'"
  | none => pure (none, s)

private partial def readBaseDigits (s : LexState) (base : Nat) (isOk : Char → Bool)
    (p : Pos) (acc : Nat := 0) (count : Nat := 0) : Except String (Nat × LexState) :=
  match s.peek? with
  | some c =>
    if isOk c then
      readBaseDigits s.adv1 base isOk p (acc * base + digitVal c) (count + 1)
    else if c == '_' then
      match s.peek? 1 with
      | some nxt =>
        if isOk nxt then readBaseDigits s.adv1 base isOk p acc count
        else lexErr p "invalid '_' separator in integer literal"
      | none => lexErr p "trailing '_' in integer literal"
    else
      if count == 0 then lexErr p "expected digit in integer literal"
      else pure (acc, s)
  | none =>
    if count == 0 then lexErr p "expected digit in integer literal"
    else pure (acc, s)

private partial def readPlainDecDigits (s : LexState) (p : Pos) (acc : Nat := 0)
    (count : Nat := 0) : Except String (Nat × LexState) :=
  match s.peek? with
  | some c =>
    if isDigit c then readPlainDecDigits s.adv1 p (acc * 10 + digitVal c) (count + 1)
    else if count == 0 then lexErr p "expected exponent digits in integer literal"
    else pure (acc, s)
  | none =>
    if count == 0 then lexErr p "expected exponent digits in integer literal"
    else pure (acc, s)

private def lexNumber (s : LexState) : Except String (Tok × LexState) := do
  let p := s.pos
  let (baseVal, isDec, s1) ←
    match s.peek?, s.peek? 1 with
    | some '0', some 'x' =>
      let (v, st) ← readBaseDigits (s.adv 2) 16 isHexDigit p
      pure (v, false, st)
    | some '0', some 'o' =>
      let (v, st) ← readBaseDigits (s.adv 2) 8 isOctDigit p
      pure (v, false, st)
    | some '0', some 'b' =>
      let (v, st) ← readBaseDigits (s.adv 2) 2 isBinDigit p
      pure (v, false, st)
    | some '0', some c =>
      if isDigit c then lexErr p "leading zeros are not allowed in decimal integer literals"
      else pure (0, true, s.adv1)
    | _, _ =>
      let (v, st) ← readBaseDigits s 10 isDigit p
      pure (v, true, st)
  let (finalVal, s2) ←
    if isDec then
      match s1.peek? with
      | some 'e' | some 'E' =>
        let sExp0 := s1.adv1
        let sExp1 := if sExp0.peek? == some '+' then sExp0.adv1 else sExp0
        let (expNat, sExp2) ← readPlainDecDigits sExp1 p
        if expNat > 30 then lexErr p "integer exponent too large"
        pure (baseVal * (10 ^ expNat), sExp2)
      | _ => pure (baseVal, s1)
    else pure (baseVal, s1)
  let (suf, s3) ← parseIntSuffix s2 p
  pure ({ kind := .intLit (Int.ofNat finalVal) suf, pos := p }, s3)

private partial def skipAnnotation (s : LexState) (p : Pos) : Except String LexState := do
  -- `s` is positioned right after `#[`.
  let s1 := skipWsAndComments s
  match s1.peek? with
  | some c =>
    if !isIdentStart c then lexErr p "expected identifier in '#[...]' annotation"
    let (_, s2) := readIdentWord s1
    let s3 := skipWsAndComments s2
    match s3.peek? with
    | some ']' => pure s3.adv1
    | some '(' =>
      let rec goBalanced (st : LexState) (stack : List Char) : Except String LexState := do
        let st := skipWsAndComments st
        match st.peek? with
        | none => lexErr p "unterminated '#[...]' annotation"
        | some '"' =>
          let (_, st') ← lexDoubleStr st.adv1 st.pos
          goBalanced st' stack
        | some '\'' =>
          let (_, st') ← lexRune st
          goBalanced st' stack
        | some '(' => goBalanced st.adv1 (')' :: stack)
        | some '[' => goBalanced st.adv1 (']' :: stack)
        | some '{' => goBalanced st.adv1 ('}' :: stack)
        | some ')' | some ']' | some '}' =>
          let ch := st.peek?.getD ')'
          match stack with
          | want :: rest =>
            if ch == want then
              if rest.isEmpty then pure st.adv1 else goBalanced st.adv1 rest
            else lexErr p s!"mismatched '{ch}' in annotation"
          | [] => lexErr p "unbalanced annotation tokens"
        | some _ => goBalanced st.adv1 stack
      let s4 ← goBalanced s3.adv1 [')']
      let s5 := skipWsAndComments s4
      if s5.peek? == some ']' then pure s5.adv1
      else lexErr p "expected ']' to close annotation"
    | _ => lexErr p "expected ']' or '(' in annotation"
  | none => lexErr p "unterminated annotation"

private def matchSym3 : Char → Char → Char → Option String
  | '.', '.', '.' => some "..."
  | '<', '<', '=' => some "<<="
  | '>', '>', '=' => some ">>="
  | '&', '&', '=' => some "&&="
  | '|', '|', '=' => some "||="
  | '^', '^', '=' => some "^^="
  | _, _, _ => none

private def matchSym2 : Char → Char → Option String
  | '!', '=' => some "!="
  | '%', '=' => some "%="
  | '&', '&' => some "&&"
  | '&', '=' => some "&="
  | '*', '=' => some "*="
  | '+', '=' => some "+="
  | '-', '=' => some "-="
  | '.', '.' => some ".."
  | '/', '=' => some "/="
  | ':', ':' => some "::"
  | '<', '<' => some "<<"
  | '<', '=' => some "<="
  | '=', '=' => some "=="
  | '=', '>' => some "=>"
  | '>', '=' => some ">="
  | '>', '>' => some ">>"
  | '^', '=' => some "^="
  | '^', '^' => some "^^"
  | '|', '=' => some "|="
  | '|', '|' => some "||"
  | _, _ => none

private def isSym1 (c : Char) : Bool :=
  c == '!' || c == '%' || c == '&' || c == '(' || c == ')' || c == '*' || c == '+' ||
  c == ',' || c == '-' || c == '.' || c == '/' || c == ':' || c == ';' || c == '<' ||
  c == '=' || c == '>' || c == '?' || c == '[' || c == ']' || c == '^' || c == '{' ||
  c == '|' || c == '}' || c == '~'

private def lexOperator (s : LexState) : Except String (Tok × LexState) :=
  let p := s.pos
  match s.peek?, s.peek? 1, s.peek? 2 with
  | some a, some b, some c =>
    match matchSym3 a b c with
    | some op => pure ({ kind := .sym op, pos := p }, s.adv 3)
    | none =>
      match matchSym2 a b with
      | some op => pure ({ kind := .sym op, pos := p }, s.adv 2)
      | none =>
        if isSym1 a then pure ({ kind := .sym (String.singleton a), pos := p }, s.adv1)
        else lexErr p s!"unexpected character '{a}'"
  | some a, some b, none =>
    match matchSym2 a b with
    | some op => pure ({ kind := .sym op, pos := p }, s.adv 2)
    | none =>
      if isSym1 a then pure ({ kind := .sym (String.singleton a), pos := p }, s.adv1)
      else lexErr p s!"unexpected character '{a}'"
  | some a, none, _ =>
    if isSym1 a then pure ({ kind := .sym (String.singleton a), pos := p }, s.adv1)
    else lexErr p s!"unexpected character '{a}'"
  | none, _, _ => pure ({ kind := .eof, pos := p }, s)

/-- Tokenize a Hare `.ha` source string into a `Tok` array terminated by `.eof`. -/
partial def tokenize (src : String) : Except String (Array Tok) :=
  let rec loop (s : LexState) (acc : Array Tok) : Except String (Array Tok) := do
    let s := skipWsAndComments s
    let p := s.pos
    match s.peek? with
    | none => pure (acc.push { kind := .eof, pos := p })
    | some '#' =>
      if s.peek? 1 == some '[' then
        let s' ← skipAnnotation (s.adv 2) p
        loop s' acc
      else lexErr p "unexpected '#' (annotations use '#[...]')"
    | some '@' =>
      let s1 := s.adv1
      match s1.peek? with
      | some c =>
        if isIdentStart c then
          let (w, s2) := readIdentWord s1
          if hareAttributes.contains w then
            loop s2 (acc.push { kind := .attr w, pos := p })
          else lexErr p s!"invalid attribute '@{w}'"
        else lexErr p "expected attribute name after '@'"
      | none => lexErr p "unexpected '@' at end of file"
    | some '\'' =>
      let (tok, s') ← lexRune s
      loop s' (acc.push tok)
    | some '"' =>
      let (tok, s') ← lexDoubleStr s.adv1 p
      loop s' (acc.push tok)
    | some '`' =>
      let (tok, s') ← lexRawStr s.adv1 p
      loop s' (acc.push tok)
    | some c =>
      if isDigit c then
        let (tok, s') ← lexNumber s
        loop s' (acc.push tok)
      else if isIdentStart c then
        let (w, s') := readIdentWord s
        let k := if hareKeywords.contains w then TokKind.kw w else TokKind.ident w
        loop s' (acc.push { kind := k, pos := p })
      else
        let (tok, s') ← lexOperator s
        loop s' (acc.push tok)
  loop { chars := src.toList.toArray } #[]

end

end LeanQbe.T.Frontend.Hare.Surface
