module

public import LeanQbe.T.Frontend.C0.Syntax
import LeanQbe.T.Frontend.LexKit
public import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
# Self-Contained C0 Lexer & Preprocessor

Tokenizes `.c`/`.h` source strings with exact 1-based line numbers, object-like and
function-like/variadic `#define`/`#undef` macro expansion, scoped `#include`,
`#pragma c0_*` directives, `#if`/`#ifdef`/`#ifndef`/`#elif`/`#else`/`#endif`,
and C99 numeric/char/float literals.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

public section

/-! ## Lexer -/

inductive TokKind : Type
  | ident (s : String)
  | intLit (val : Int) (suffix : IntSuffix) (isDecimal : Bool := true)
  | floatLit (bits : UInt64)
  | strLit (s : String)
  | kw (s : String)
  | sym (s : String)
  | pragma (p : C0Pragma)
  | eof

structure Tok : Type where
  kind : TokKind
  line : Nat

structure FuncMacro : Type where
  params : List String
  isVariadic : Bool
  body : Array Tok

/-- Preprocessor snapshot returned alongside tokens: `(toks, objMacros, funcMacros, macroOrder)`. -/
structure LexOutput : Type where
  toks : Array Tok
  macros : Std.HashMap String (Array Tok)
  funcMacros : Std.HashMap String FuncMacro
  macroOrder : List String

end

/-! ## Compact Manual `Inhabited`, `BEq`, and `Repr` Instances (Opaque Bodies) -/

public instance instInhabitedTokKind : Inhabited TokKind := ⟨.eof⟩
public instance instInhabitedTok : Inhabited Tok := ⟨{ kind := .eof, line := 0 }⟩
public instance instInhabitedFuncMacro : Inhabited FuncMacro :=
  ⟨{ params := [], isVariadic := false, body := #[] }⟩

public def TokKind.beq (a b : TokKind) : Bool :=
  match a, b with
  | .ident x, .ident y => x == y
  | .intLit v1 s1 d1, .intLit v2 s2 d2 => v1 == v2 && s1 == s2 && d1 == d2
  | .floatLit x, .floatLit y => x == y
  | .strLit x, .strLit y => x == y
  | .kw x, .kw y => x == y
  | .sym x, .sym y => x == y
  | .pragma x, .pragma y => x == y
  | .eof, .eof => true
  | _, _ => false

public instance instBEqTokKind : BEq TokKind := ⟨TokKind.beq⟩

public def Tok.beq (a b : Tok) : Bool :=
  TokKind.beq a.kind b.kind && a.line == b.line

public instance instBEqTok : BEq Tok := ⟨Tok.beq⟩

public def FuncMacro.beq (a b : FuncMacro) : Bool :=
  a.params == b.params && a.isVariadic == b.isVariadic && a.body == b.body

public instance instBEqFuncMacro : BEq FuncMacro := ⟨FuncMacro.beq⟩

public def TokKind.reprPrec (k : TokKind) (_ : Nat) : Std.Format :=
  .text (match k with
    | .ident s => s!"ident({s})"
    | .intLit v _ _ => s!"intLit({v})"
    | .floatLit b => s!"floatLit({b})"
    | .strLit s => s!"strLit({repr s})"
    | .kw s => s!"kw({s})"
    | .sym s => s!"sym({s})"
    | .pragma p => s!"pragma({repr p})"
    | .eof => "eof")

public def Tok.reprPrec (t : Tok) (_ : Nat) : Std.Format :=
  .text s!"Tok({TokKind.reprPrec t.kind 0}, L{t.line})"

public def FuncMacro.reprPrec (fm : FuncMacro) (_ : Nat) : Std.Format :=
  .text s!"FuncMacro({fm.params.length}, va={fm.isVariadic}, body={fm.body.size})"

public instance instReprTokKind : Repr TokKind := ⟨TokKind.reprPrec⟩
public instance instReprTok : Repr Tok := ⟨Tok.reprPrec⟩
public instance instReprFuncMacro : Repr FuncMacro := ⟨FuncMacro.reprPrec⟩

private def c0Keywords : Std.HashSet String :=
  Std.HashSet.ofList
    [ "typedef", "struct", "union", "enum", "static", "inline", "__inline__", "extern"
    , "const", "volatile", "void", "bool", "_Bool", "char", "short", "int", "long"
    , "signed", "unsigned", "float", "double", "f32", "f64", "v4f64", "v8f64"
    , "u8", "u16", "u32", "u64"
    , "i8", "i16", "i32", "i64", "ref", "if", "else", "while", "do", "for"
    , "switch", "case", "default", "break", "continue", "return", "goto"
    , "fallthrough", "sizeof", "offsetof", "__builtin_offsetof"
    , "_Static_assert", "static_assert", "call_table"
    , "true", "false", "NULL"
    ]

open LeanQbe.T.Frontend.LexKit (isIdentStart isIdentCont isHexDigit hexVal isOctDigit)

private structure LexState where
  chars : Array Char
  idx : Nat := 0
  line : Nat := 1
  atLineStart : Bool := true

private def LexState.peek? (s : LexState) (off : Nat := 0) : Option Char :=
  s.chars[s.idx + off]?

private def LexState.peekIs (s : LexState) (c : Char) (off : Nat := 0) : Bool :=
  match s.chars[s.idx + off]? with
  | some ch => ch == c
  | none => false

private def LexState.advanceStep (cur : LexState) : LexState :=
  match cur.chars[cur.idx]? with
  | none => cur
  | some c =>
    let nl := c == '\n'
    { chars := cur.chars
      idx := cur.idx + 1
      line := if nl then cur.line + 1 else cur.line
      atLineStart := if nl then true else if c.isWhitespace then cur.atLineStart else false }

private def LexState.advanceGo : Nat → LexState → LexState
  | 0, cur => cur
  | n + 1, cur =>
    if cur.idx >= cur.chars.size then cur
    else LexState.advanceGo n cur.advanceStep

private def LexState.advance (s : LexState) (n : Nat := 1) : LexState :=
  LexState.advanceGo n s

private def skipLineCommentGo : Nat → LexState → LexState
  | 0, s => s
  | fuel + 1, s =>
    match s.peek? with
    | none => s
    | some c =>
      if c == '\n' then s.advance
      else skipLineCommentGo fuel s.advance

private def skipLineComment (s : LexState) : LexState :=
  skipLineCommentGo (s.chars.size - s.idx + 1) s

private def skipBlockCommentGo : Nat → LexState → Except String LexState
  | 0, s => throw s!"unterminated block comment at line {s.line}"
  | fuel + 1, s =>
    match s.peek? with
    | none => throw s!"unterminated block comment at line {s.line}"
    | some c =>
      if c == '*' && s.peekIs '/' 1 then pure (s.advance 2)
      else skipBlockCommentGo fuel s.advance

private def skipBlockComment (s : LexState) : Except String LexState :=
  skipBlockCommentGo (s.chars.size - s.idx + 1) s

private def readPreprocessorLineGo : Nat → LexState → String → Bool → Bool → String × LexState
  | 0, s, acc, _, _ => (acc, s)
  | fuel + 1, s, acc, inStr, inChar =>
    match s.peek? with
    | none => (acc, s)
    | some c =>
      if c == '\n' then (acc, s.advance)
      else if c == '\\' then
        match s.peek? 1 with
        | some c1 =>
          if c1 == '\n' then
            readPreprocessorLineGo fuel (s.advance 2) (acc.push ' ') inStr inChar
          else if c1 == '\r' && s.peekIs '\n' 2 then
            readPreprocessorLineGo fuel (s.advance 3) (acc.push ' ') inStr inChar
          else if inStr || inChar then
            readPreprocessorLineGo fuel (s.advance 2) ((acc.push '\\').push c1) inStr inChar
          else
            readPreprocessorLineGo fuel s.advance (acc.push '\\') false false
        | none =>
          readPreprocessorLineGo fuel s.advance (acc.push '\\') inStr inChar
      else if c == '"' then
        let inStr' := if inChar then inStr else !inStr
        readPreprocessorLineGo fuel s.advance (acc.push '"') inStr' inChar
      else if c == '\'' then
        let inChar' := if inStr then inChar else !inChar
        readPreprocessorLineGo fuel s.advance (acc.push '\'') inStr inChar'
      else if c == '/' && s.peekIs '/' 1 then
        if inStr || inChar then
          readPreprocessorLineGo fuel s.advance (acc.push '/') inStr inChar
        else (acc, skipLineComment s)
      else if c == '/' && s.peekIs '*' 1 then
        if inStr || inChar then
          readPreprocessorLineGo fuel s.advance (acc.push '/') inStr inChar
        else
          match skipBlockComment s with
          | .ok s' => readPreprocessorLineGo fuel s' (acc.push ' ') false false
          | .error _ => (acc, s.advance)
      else
        readPreprocessorLineGo fuel s.advance (acc.push c) inStr inChar

private def readPreprocessorLine (s : LexState) : String × LexState :=
  readPreprocessorLineGo (s.chars.size - s.idx + 1) s "" false false

private def peekIntSuffix (cur : LexState) : IntSuffix × Nat :=
  let c0 := match cur.peek? 0 with | some c => c.toLower | none => '\x00'
  let c1 := match cur.peek? 1 with | some c => c.toLower | none => '\x00'
  let c2 := match cur.peek? 2 with | some c => c.toLower | none => '\x00'
  if (c0 == 'u' && c1 == 'l' && c2 == 'l') || (c0 == 'l' && c1 == 'l' && c2 == 'u') then
    (.ull, 3)
  else if (c0 == 'u' && c1 == 'l') || (c0 == 'l' && c1 == 'u') then
    (.ul, 2)
  else if c0 == 'l' && c1 == 'l' then
    (.ll, 2)
  else if c0 == 'u' then (.u, 1)
  else if c0 == 'l' then (.l, 1)
  else (.none, 0)

private def scanHexDigits : Nat → LexState → Nat → Nat → Nat × Nat × LexState
  | 0, cur, n, cnt => (n, cnt, cur)
  | fuel + 1, cur, n, cnt =>
    match cur.peek? with
    | some c =>
      if isHexDigit c then scanHexDigits fuel cur.advance (n * 16 + hexVal c) (cnt + 1)
      else (n, cnt, cur)
    | none => (n, cnt, cur)

private def scanBinDigits : Nat → LexState → Nat → Nat → Nat × Nat × LexState
  | 0, cur, n, cnt => (n, cnt, cur)
  | fuel + 1, cur, n, cnt =>
    match cur.peek? with
    | some c =>
      if c == '0' then scanBinDigits fuel cur.advance (n * 2) (cnt + 1)
      else if c == '1' then scanBinDigits fuel cur.advance (n * 2 + 1) (cnt + 1)
      else (n, cnt, cur)
    | none => (n, cnt, cur)

private def scanDecIntDigits : Nat → LexState → Nat → Nat → Nat → Bool →
    Nat × Nat × Nat × Bool × LexState
  | 0, cur, decV, octV, cnt, firstZero => (decV, octV, cnt, firstZero, cur)
  | fuel + 1, cur, decV, octV, cnt, firstZero =>
    match cur.peek? with
    | some c =>
      if c.isDigit then
        let d := c.toNat - '0'.toNat
        let fz := if cnt == 0 then c == '0' else firstZero
        let ov := if isOctDigit c then octV * 8 + d else octV
        scanDecIntDigits fuel cur.advance (decV * 10 + d) ov (cnt + 1) fz
      else (decV, octV, cnt, firstZero, cur)
    | none => (decV, octV, cnt, firstZero, cur)

private def scanFracDigits : Nat → LexState → Nat → Nat → Nat × Nat × LexState
  | 0, cur, mant, flen => (mant, flen, cur)
  | fuel + 1, cur, mant, flen =>
    match cur.peek? with
    | some c =>
      if c.isDigit then
        scanFracDigits fuel cur.advance (mant * 10 + (c.toNat - '0'.toNat)) (flen + 1)
      else (mant, flen, cur)
    | none => (mant, flen, cur)

private def scanExpDigits : Nat → LexState → Int → Bool → Int × Bool × LexState
  | 0, cur, ev, hasExp => (ev, hasExp, cur)
  | fuel + 1, cur, ev, hasExp =>
    match cur.peek? with
    | some c =>
      if c.isDigit then
        scanExpDigits fuel cur.advance (ev * 10 + Int.ofNat (c.toNat - '0'.toNat)) true
      else (ev, hasExp, cur)
    | none => (ev, hasExp, cur)

private def lexNumber (s : LexState) : Except String (Tok × LexState) := do
  let line := s.line
  if s.peekIs '0' && (s.peekIs 'x' 1 || s.peekIs 'X' 1) then
    let cur0 := s.advance 2
    let (n, count, cur1) := scanHexDigits (cur0.chars.size - cur0.idx) cur0 0 0
    if count == 0 then throw s!"invalid hex literal at line {line}"
    let (suf, slen) := peekIntSuffix cur1
    return ({ kind := .intLit (Int.ofNat n) suf false, line }, cur1.advance slen)
  else if s.peekIs '0' && (s.peekIs 'b' 1 || s.peekIs 'B' 1) then
    let cur0 := s.advance 2
    let (n, count, cur1) := scanBinDigits (cur0.chars.size - cur0.idx) cur0 0 0
    if count == 0 then throw s!"invalid binary literal at line {line}"
    let (suf, slen) := peekIntSuffix cur1
    return ({ kind := .intLit (Int.ofNat n) suf false, line }, cur1.advance slen)
  let (decV, octV, intLen, firstZero, cur1) :=
    scanDecIntDigits (s.chars.size - s.idx) s 0 0 0 false
  let isFloat := cur1.peekIs '.' || cur1.peekIs 'e' || cur1.peekIs 'E'
  if isFloat then
    let (mant, fracLen, cur2) :=
      if cur1.peekIs '.' then
        let cDot := cur1.advance
        scanFracDigits (cDot.chars.size - cDot.idx) cDot decV 0
      else (decV, 0, cur1)
    let (expNeg, expVal, cur3) ←
      if cur2.peekIs 'e' || cur2.peekIs 'E' then
        let cE := cur2.advance
        let (neg, cSign) :=
          if cE.peekIs '-' then (true, cE.advance)
          else if cE.peekIs '+' then (false, cE.advance)
          else (false, cE)
        let (ev, hasExp, cEnd) := scanExpDigits (cSign.chars.size - cSign.idx) cSign 0 false
        if !hasExp then throw s!"invalid float exponent at line {line}"
        pure (neg, ev, cEnd)
      else pure (false, (0 : Int), cur2)
    if let some sc := cur3.peek? then
      if sc == 'f' || sc == 'F' || sc == 'l' || sc == 'L' then
        throw (s!"unsupported float literal suffix '{sc}' at line {line}; " ++
          "C0 supports double (f64) literals only")
    let signedExp : Int := (if expNeg then -expVal else expVal) - Int.ofNat fracLen
    let expSign := signedExp < 0
    let expNat := if signedExp < 0 then (-signedExp).toNat else signedExp.toNat
    let bits := (Float.ofScientific mant expSign expNat).toBits
    return ({ kind := .floatLit bits, line }, cur3)
  else
    let isOct := firstZero && intLen > 1
    let isDec := !(firstZero && intLen > 0)
    let n : Nat := if isOct then octV else decV
    let (suf, slen) := peekIntSuffix cur1
    return ({ kind := .intLit (Int.ofNat n) suf isDec, line }, cur1.advance slen)

private def scanOctEsc : Nat → LexState → Nat → Nat × LexState
  | 0, sto, v => (v, sto)
  | rem + 1, sto, v =>
    match sto.peek? with
    | some d =>
      if isOctDigit d then scanOctEsc rem sto.advance (v * 8 + (d.toNat - '0'.toNat))
      else (v, sto)
    | none => (v, sto)

private def lexEscapeCode (line : Nat) (cur1 : LexState) : Except String (Nat × LexState) := do
  let some ch := cur1.peek? | throw s!"unsupported char escape at line {line}"
  if ch == 'a' then pure (7, cur1.advance)
  else if ch == 'b' then pure (8, cur1.advance)
  else if ch == 'f' then pure (12, cur1.advance)
  else if ch == 'n' then pure (10, cur1.advance)
  else if ch == 'r' then pure (13, cur1.advance)
  else if ch == 't' then pure (9, cur1.advance)
  else if ch == 'v' then pure (11, cur1.advance)
  else if ch == '\\' || ch == '\'' || ch == '"' || ch == '?' then pure (ch.toNat, cur1.advance)
  else if ch == 'x' then
    let stx0 := cur1.advance
    let (v, cnt, stx) := scanHexDigits (stx0.chars.size - stx0.idx) stx0 0 0
    if cnt == 0 then throw s!"invalid hex escape at line {line}"
    if v > 255 then throw s!"hex escape out of byte range at line {line}"
    pure (v, stx)
  else if isOctDigit ch then
    let (v, sto) := scanOctEsc 3 cur1 0
    if v > 255 then throw s!"octal escape out of byte range at line {line}"
    pure (v, sto)
  else throw s!"unsupported char escape at line {line}"

private def lexCharLit (s : LexState) : Except String (Tok × LexState) := do
  let line := s.line
  let cur := s.advance -- skip opening '
  let finish (code : Nat) (stAfter : LexState) : Except String (Tok × LexState) := do
    if !stAfter.peekIs '\'' then
      throw s!"unterminated char literal at line {line}"
    let b := code % 256
    let sval : Int := if b >= 128 then Int.ofNat b - 256 else Int.ofNat b
    return ({ kind := .intLit sval .none true, line }, stAfter.advance)
  match cur.peek? with
  | none => throw s!"unterminated char literal at line {line}"
  | some c =>
    if c == '\\' then
      let (code, stAfter) ← lexEscapeCode line cur.advance
      finish code stAfter
    else
      finish c.toNat cur.advance

private def lexStringLitGo (line : Nat) :
    Nat → LexState → String → Except String (String × LexState)
  | 0, _, _ => throw s!"unterminated string literal at line {line}"
  | fuel + 1, st, acc => do
    match st.peek? with
    | none => throw s!"unterminated string literal at line {line}"
    | some c =>
      if c == '"' then pure (acc, st.advance)
      else if c == '\\' then
        if st.peek? 1 == none then
          throw s!"unterminated string escape at line {line}"
        let (code, st') ← lexEscapeCode line (st.advance 1)
        if code >= 128 then
          throw s!"non-ASCII byte escape in C0 string literal at line {line}"
        lexStringLitGo line fuel st' (acc.push (Char.ofNat code))
      else lexStringLitGo line fuel st.advance (acc.push c)

private def lexStringLit (s : LexState) : Except String (Tok × LexState) := do
  let line := s.line
  let cur := s.advance
  let (str, cur') ← lexStringLitGo line (cur.chars.size - cur.idx + 1) cur ""
  return ({ kind := .strLit str, line }, cur')

private def isOneCharSym (c : Char) : Bool :=
  c == '+' || c == '-' || c == '*' || c == '/' || c == '%' || c == '&' || c == '|' ||
  c == '^' || c == '~' || c == '!' || c == '<' || c == '>' || c == '=' || c == '.' ||
  c == '?' || c == ':' || c == ';' || c == ',' || c == '(' || c == ')' || c == '{' ||
  c == '}' || c == '[' || c == ']'

private def matchTwoCharSym (c0 c1 : Char) : Option String :=
  if c0 == '-' && c1 == '>' then some "->"
  else if c0 == '+' && c1 == '+' then some "++"
  else if c0 == '-' && c1 == '-' then some "--"
  else if c0 == '<' && c1 == '<' then some "<<"
  else if c0 == '>' && c1 == '>' then some ">>"
  else if c0 == '<' && c1 == '=' then some "<="
  else if c0 == '>' && c1 == '=' then some ">="
  else if c0 == '=' && c1 == '=' then some "=="
  else if c0 == '!' && c1 == '=' then some "!="
  else if c0 == '&' && c1 == '&' then some "&&"
  else if c0 == '|' && c1 == '|' then some "||"
  else if c0 == '+' && c1 == '=' then some "+="
  else if c0 == '-' && c1 == '=' then some "-="
  else if c0 == '*' && c1 == '=' then some "*="
  else if c0 == '/' && c1 == '=' then some "/="
  else if c0 == '%' && c1 == '=' then some "%="
  else if c0 == '&' && c1 == '=' then some "&="
  else if c0 == '|' && c1 == '=' then some "|="
  else if c0 == '^' && c1 == '=' then some "^="
  else none

private def skipWsAndCommentsGo : Nat → LexState → Except String LexState
  | 0, cur => pure cur
  | fuel + 1, cur => do
    match cur.peek? with
    | none => pure cur
    | some c =>
      if c.isWhitespace then skipWsAndCommentsGo fuel cur.advance
      else if c == '/' && cur.peekIs '/' 1 then skipWsAndCommentsGo fuel (skipLineComment cur)
      else if c == '/' && cur.peekIs '*' 1 then
        let cur' ← skipBlockComment cur
        skipWsAndCommentsGo fuel cur'
      else pure cur

private def skipWsAndComments (s : LexState) : Except String LexState :=
  skipWsAndCommentsGo (s.chars.size - s.idx + 1) s

private def scanIdentGo : Nat → LexState → String → String × LexState
  | 0, cur, acc => (acc, cur)
  | fuel + 1, cur, acc =>
    match cur.peek? with
    | some ch =>
      if isIdentCont ch then scanIdentGo fuel cur.advance (acc.push ch)
      else (acc, cur)
    | none => (acc, cur)

private def lexSingleToken (st : LexState) : Except String (Option Tok × LexState) := do
  let cur ← skipWsAndComments st
  let some c := cur.peek? | return (none, cur)
  let line := cur.line
  if isIdentStart c then
    let (word, cur') := scanIdentGo (cur.chars.size - cur.idx) cur ""
    let kind := if c0Keywords.contains word then .kw word else .ident word
    return (some { kind, line }, cur')
  else if c.isDigit then
    let (tok, cur') ← lexNumber cur
    return (some tok, cur')
  else if c == '\'' then
    let (tok, cur') ← lexCharLit cur
    return (some tok, cur')
  else if c == '"' then
    let (tok, cur') ← lexStringLit cur
    return (some tok, cur')
  else if c == '<' && cur.peekIs '<' 1 && cur.peekIs '=' 2 then
    return (some { kind := .sym "<<=", line }, cur.advance 3)
  else if c == '>' && cur.peekIs '>' 1 && cur.peekIs '=' 2 then
    return (some { kind := .sym ">>=", line }, cur.advance 3)
  else
    match cur.peek? 1 with
    | some c1 =>
      if let some s2 := matchTwoCharSym c c1 then
        return (some { kind := .sym s2, line }, cur.advance 2)
      else if isOneCharSym c then
        return (some { kind := .sym (String.singleton c), line }, cur.advance)
      else throw s!"unexpected character '{c}' at line {line}"
    | none =>
      if isOneCharSym c then
        return (some { kind := .sym (String.singleton c), line }, cur.advance)
      else throw s!"unexpected character '{c}' at line {line}"

private def tokenizeLineStrGo : Nat → LexState → Array Tok → Except String (Array Tok)
  | 0, _, out => pure out
  | fuel + 1, st, out => do
    if st.idx >= st.chars.size then pure out
    else
      let (tok?, st') ← lexSingleToken st
      match tok? with
      | some t => tokenizeLineStrGo fuel st' (out.push t)
      | none => pure out

private def tokenizeLineStr (line : Nat) (body : String) : Except String (Array Tok) :=
  let chars := body.toList.toArray
  tokenizeLineStrGo (chars.size + 1) { chars, line, atLineStart := false } #[]

private def isValidParamName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isIdentStart c && rest.all isIdentCont

private def insertPosParams : List String → List (Array Tok) →
    Std.HashMap String (Array Tok) → Std.HashMap String (Array Tok)
  | p :: ps, a :: as, m => insertPosParams ps as (m.insert p a)
  | _, _, m => m

private def buildVaToks (line : Nat) : List (Array Tok) → Bool → Array Tok → Array Tok
  | [], _, acc => acc
  | va :: rest, first, acc =>
    let acc1 := if first then acc else acc.push { kind := .sym ",", line }
    buildVaToks line rest false (acc1.append va)

private def substBodyLoop (line : Nat) (map : Std.HashMap String (Array Tok)) (body : Array Tok) :
    Nat → Nat → Array Tok → Array Tok
  | 0, _, out => out
  | fuel + 1, i, out =>
    if h : i < body.size then
      let bt := body[i]
      let out' := match bt.kind with
        | .ident pnm | .kw pnm =>
          match map.get? pnm with
          | some repl => out.append repl
          | none => out.push { bt with line }
        | _ => out.push { bt with line }
      substBodyLoop line map body fuel (i + 1) out'
    else out

private def substituteMacroParams (line : Nat) (nm : String) (fm : FuncMacro)
    (args : List (Array Tok)) : Except String (Array Tok) := do
  let posParams := if fm.isVariadic then fm.params.dropLast else fm.params
  let minArgs := posParams.length
  let map ←
    if fm.isVariadic then
      let actualArgs := if minArgs == 0 && args.length == 1 && args[0]!.isEmpty then [] else args
      if actualArgs.length < minArgs then
        throw (s!"macro '{nm}' requires at least {minArgs} argument(s), " ++
          s!"got {actualArgs.length} at line {line}")
      let m1 := insertPosParams posParams actualArgs {}
      let vaToks := buildVaToks line (actualArgs.drop minArgs) true #[]
      pure (m1.insert "__VA_ARGS__" vaToks)
    else if posParams.isEmpty then
      let actualArgs := if args.length == 1 && args[0]!.isEmpty then [] else args
      if !actualArgs.isEmpty then
        throw s!"macro '{nm}' takes 0 argument(s), got {actualArgs.length} at line {line}"
      pure {}
    else
      let actualArgs := if posParams.length == 1 && args.isEmpty then [#[]] else args
      if actualArgs.length != posParams.length then
        throw (s!"macro '{nm}' passed {actualArgs.length} argument(s), " ++
          s!"but takes {posParams.length} at line {line}")
      pure (insertPosParams posParams actualArgs {})
  pure (substBodyLoop line map fm.body fm.body.size 0 #[])

private def parseArgsTokLoop (nm : String) (toks : Array Tok) :
    Nat → Nat → Nat → Array Tok → List (Array Tok) → Bool →
    Except String (List (Array Tok) × Nat)
  | 0, _, _, _, _, _ => throw s!"unterminated invocation of macro '{nm}'"
  | fuel + 1, idx, depth, curArg, argsRev, hasAny =>
    if h : idx < toks.size then
      let tok := toks[idx]
      match tok.kind with
      | .sym "(" =>
        parseArgsTokLoop nm toks fuel (idx + 1) (depth + 1) (curArg.push tok) argsRev true
      | .sym ")" =>
        let d' := depth - 1
        if d' == 0 then
          let argsRev' := if hasAny || !argsRev.isEmpty then curArg :: argsRev else argsRev
          pure (argsRev'.reverse, idx + 1)
        else
          parseArgsTokLoop nm toks fuel (idx + 1) d' (curArg.push tok) argsRev true
      | .sym "," =>
        if depth == 1 then
          parseArgsTokLoop nm toks fuel (idx + 1) depth #[] (curArg :: argsRev) false
        else
          parseArgsTokLoop nm toks fuel (idx + 1) depth (curArg.push tok) argsRev true
      | _ =>
        parseArgsTokLoop nm toks fuel (idx + 1) depth (curArg.push tok) argsRev true
    else
      throw s!"unterminated invocation of macro '{nm}'"

private def parseArgsFromTokArray (nm : String) (toks : Array Tok) (startIdx : Nat) :
    Except String (List (Array Tok) × Nat) := do
  match toks[startIdx]? with
  | some t =>
    if t.kind != .sym "(" then throw s!"expected '(' for macro '{nm}'"
    parseArgsTokLoop nm toks (toks.size - startIdx) (startIdx + 1) 1 #[] [] false
  | none => throw s!"expected '(' for macro '{nm}'"

private def tokIsLParen (toks : Array Tok) (idx : Nat) : Bool :=
  match toks[idx]? with
  | some t => t.kind == .sym "("
  | none => false

private def mapArgsWith (f : Array Tok → Except String (Array Tok)) :
    List (Array Tok) → List (Array Tok) → Except String (List (Array Tok))
  | [], accRev => pure accRev.reverse
  | a :: rest, accRev => do
    let fa ← f a
    mapArgsWith f rest (fa :: accRev)

private def expandMacroLoop (macros : Std.HashMap String (Array Tok))
    (funcMacros : Std.HashMap String FuncMacro) :
    Nat → Nat → Array Tok → Std.HashSet String → Bool → Nat → Array Tok →
    Except String (Array Tok)
  | 0, _, _, _, _, _, _ => throw "macro expansion step limit exceeded"
  | fuel' + 1, useLine, toks, seen, stampLine, i, out => do
    if h : i < toks.size then
      let t := toks[i]
      let line := if stampLine then useLine else t.line
      match t.kind with
      | .ident nm | .kw nm =>
        if !seen.contains nm then
          if let some fm := funcMacros.get? nm then
            if tokIsLParen toks (i + 1) then
              let (args, nextIdx) ← parseArgsFromTokArray nm toks (i + 1)
              let expArgs ← mapArgsWith
                (fun a => expandMacroLoop macros funcMacros fuel' line a seen false 0 #[]) args []
              let subst ← substituteMacroParams line nm fm expArgs
              let exp ← expandMacroLoop macros funcMacros fuel' line subst (seen.insert nm) false
                0 #[]
              expandMacroLoop macros funcMacros fuel' useLine toks seen stampLine nextIdx
                (out.append exp)
            else if let some repl := macros.get? nm then
              let exp ← expandMacroLoop macros funcMacros fuel' line repl (seen.insert nm)
                true 0 #[]
              expandMacroLoop macros funcMacros fuel' useLine toks seen stampLine (i + 1)
                (out.append exp)
            else
              expandMacroLoop macros funcMacros fuel' useLine toks seen stampLine (i + 1)
                (out.push { t with line })
          else if let some repl := macros.get? nm then
            let exp ← expandMacroLoop macros funcMacros fuel' line repl (seen.insert nm) true 0 #[]
            expandMacroLoop macros funcMacros fuel' useLine toks seen stampLine (i + 1)
              (out.append exp)
          else
            expandMacroLoop macros funcMacros fuel' useLine toks seen stampLine (i + 1)
              (out.push { t with line })
        else
          expandMacroLoop macros funcMacros fuel' useLine toks seen stampLine (i + 1)
            (out.push { t with line })
      | _ =>
        expandMacroLoop macros funcMacros fuel' useLine toks seen stampLine (i + 1)
          (out.push { t with line })
    else pure out

private def expandFuncMacro (macros : Std.HashMap String (Array Tok))
    (funcMacros : Std.HashMap String FuncMacro)
    (useLine : Nat) (nm : String) (fm : FuncMacro) (args : List (Array Tok))
    (seen : Std.HashSet String) (fuel : Nat) : Except String (Array Tok) := do
  let expArgs ← mapArgsWith
    (fun a => expandMacroLoop macros funcMacros fuel useLine a seen false 0 #[]) args []
  let subst ← substituteMacroParams useLine nm fm expArgs
  expandMacroLoop macros funcMacros fuel useLine subst (seen.insert nm) false 0 #[]

private def expandMacroToks (macros : Std.HashMap String (Array Tok))
    (funcMacros : Std.HashMap String FuncMacro)
    (useLine : Nat) (toks : Array Tok) (seen : Std.HashSet String := {})
    (stampLine : Bool := false) : Except String (Array Tok) :=
  expandMacroLoop macros funcMacros 10000000 useLine toks seen stampLine 0 #[]

private abbrev PpVal := BitVec 64 × Bool

private def ppValToInt (v : PpVal) (unsigned : Bool) : Int :=
  if unsigned then Int.ofNat v.1.toNat else v.1.toInt

private def isUnsignedPpLit (v : Int) (suf : IntSuffix) : Bool :=
  match suf with
  | .u | .ul | .ull => true
  | _ => v >= (2^63 : Int)

private def isIdentOrKw : TokKind → Bool
  | .ident _ | .kw _ => true
  | _ => false

private def expandPpToksLoop (macros : Std.HashMap String (Array Tok))
    (funcMacros : Std.HashMap String FuncMacro)
    (line : Nat) (toks : Array Tok) (seen : Std.HashSet String) :
    Nat → Nat → Array Tok → Except String (Array Tok)
  | 0, _, _ => throw s!"preprocessor expansion step limit exceeded at line {line}"
  | fuel + 1, i, out => do
    if h : i < toks.size then
      let t := toks[i]
      match t.kind with
      | .ident "defined" =>
        let out1 := out.push t
        if tokIsLParen toks (i + 1) then
          match toks[i + 2]?, toks[i + 3]? with
          | some tNm, some tRp =>
            if isIdentOrKw tNm.kind && tRp.kind == .sym ")" then
              let out2 := ((out1.push toks[i + 1]!).push tNm).push tRp
              expandPpToksLoop macros funcMacros line toks seen fuel (i + 4) out2
            else expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) out1
          | _, _ => expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) out1
        else if let some tNm := toks[i + 1]? then
          if isIdentOrKw tNm.kind then
            expandPpToksLoop macros funcMacros line toks seen fuel (i + 2) (out1.push tNm)
          else expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) out1
        else expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) out1
      | .ident nm | .kw nm =>
        if !seen.contains nm then
          if let some fm := funcMacros.get? nm then
            if tokIsLParen toks (i + 1) then
              let (args, nextIdx) ← parseArgsFromTokArray nm toks (i + 1)
              let exp ← expandFuncMacro macros funcMacros line nm fm args seen fuel
              let expPp ← expandPpToksLoop macros funcMacros line exp (seen.insert nm) fuel 0 #[]
              expandPpToksLoop macros funcMacros line toks seen fuel nextIdx (out.append expPp)
            else if let some repl := macros.get? nm then
              let expPp ← expandPpToksLoop macros funcMacros line repl (seen.insert nm) fuel 0 #[]
              expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) (out.append expPp)
            else expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) (out.push t)
          else if let some repl := macros.get? nm then
            let expPp ← expandPpToksLoop macros funcMacros line repl (seen.insert nm) fuel 0 #[]
            expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) (out.append expPp)
          else expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) (out.push t)
        else expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) (out.push t)
      | _ => expandPpToksLoop macros funcMacros line toks seen fuel (i + 1) (out.push t)
    else pure out

private def ppBinPrec (s : String) : Option (Nat × BinOp) :=
  if s == "||" then some (2, .logor)
  else if s == "&&" then some (3, .logand)
  else if s == "|" then some (4, .bitor)
  else if s == "^" then some (5, .bitxor)
  else if s == "&" then some (6, .bitand)
  else if s == "==" then some (7, .eq)
  else if s == "!=" then some (7, .ne)
  else if s == "<" then some (8, .lt)
  else if s == "<=" then some (8, .le)
  else if s == ">" then some (8, .gt)
  else if s == ">=" then some (8, .ge)
  else if s == "<<" then some (9, .shl)
  else if s == ">>" then some (9, .shr)
  else if s == "+" then some (10, .add)
  else if s == "-" then some (10, .sub)
  else if s == "*" then some (11, .mul)
  else if s == "/" then some (11, .div)
  else if s == "%" then some (11, .mod)
  else none

private def ppIsCmpOp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

private def evalPpBinLoop (line : Nat) (toks : Array Tok)
    (evalSub : Bool → Nat → Nat → Except String (PpVal × Nat)) :
    Nat → Bool → Nat → PpVal → Nat → Except String (PpVal × Nat)
  | 0, _, _, _, _ => throw s!"'#if' expression step limit exceeded at line {line}"
  | rem + 1, active, minP, acc, pos => do
    let some t := toks[pos]? | return (acc, pos)
    let .sym s := t.kind | return (acc, pos)
    let some (prec, op) := ppBinPrec s | return (acc, pos)
    if prec < minP then return (acc, pos)
    let (acc', q1) ← match op with
      | .logand =>
        let lhsTrue := acc.1 != 0#64
        let (rhs, q1) ← evalSub (active && lhsTrue) (prec + 1) (pos + 1)
        let b := lhsTrue && rhs.1 != 0#64
        pure ((if b then 1#64 else 0#64, false), q1)
      | .logor =>
        let lhsTrue := acc.1 != 0#64
        let (rhs, q1) ← evalSub (active && !lhsTrue) (prec + 1) (pos + 1)
        let b := lhsTrue || rhs.1 != 0#64
        pure ((if b then 1#64 else 0#64, false), q1)
      | .shl | .shr =>
        let (rhs, q1) ← evalSub active (prec + 1) (pos + 1)
        let resUns := acc.2
        if !active then
          pure ((0#64, resUns), q1)
        else
          let va := ppValToInt acc resUns
          let vb := ppValToInt rhs rhs.2
          if vb < 0 then
            throw s!"negative shift in '#if' expression at line {line}"
          else if vb >= 64 then
            let bits :=
              if op == .shl then 0#64
              else if !resUns && acc.1.toInt < 0 then BitVec.allOnes 64
              else 0#64
            pure ((bits, resUns), q1)
          else
            match evalConstBinOp op va vb with
            | .ok r => pure ((BitVec.ofInt 64 r, resUns), q1)
            | .error err => throw s!"{err} in '#if' at line {line}"
      | _ =>
        let (rhs, q1) ← evalSub active (prec + 1) (pos + 1)
        let commonUns := acc.2 || rhs.2
        let resUns := if ppIsCmpOp op then false else commonUns
        if !active then
          pure ((0#64, resUns), q1)
        else
          let va := ppValToInt acc commonUns
          let vb := ppValToInt rhs commonUns
          match evalConstBinOp op va vb with
          | .ok r => pure ((BitVec.ofInt 64 r, resUns), q1)
          | .error err => throw s!"{err} in '#if' at line {line}"
    evalPpBinLoop line toks evalSub rem active minP acc' q1

private def evalPpExpr (macros : Std.HashMap String (Array Tok))
    (funcMacros : Std.HashMap String FuncMacro)
    (line : Nat) (toks : Array Tok) :
    Nat → Bool → Nat → Nat → Except String (PpVal × Nat)
  | 0, _, _, _ => throw s!"'#if' expression step limit exceeded at line {line}"
  | fuel' + 1, active, minP, p => do
    let kindAt (q : Nat) : Option TokKind := toks[q]?.map (·.kind)
    let (lhs, q0) : PpVal × Nat ← match kindAt p with
      | some (.sym "!") =>
        let (v, q) ← evalPpExpr macros funcMacros line toks fuel' active 12 (p + 1)
        pure ((if v.1 == 0#64 then 1#64 else 0#64, false), q)
      | some (.sym "~") =>
        let (v, q) ← evalPpExpr macros funcMacros line toks fuel' active 12 (p + 1)
        pure ((~~~v.1, v.2), q)
      | some (.sym "-") =>
        let (v, q) ← evalPpExpr macros funcMacros line toks fuel' active 12 (p + 1)
        pure ((-v.1, v.2), q)
      | some (.sym "+") => evalPpExpr macros funcMacros line toks fuel' active 12 (p + 1)
      | some (.ident "defined") =>
        let isDef (s : String) := macros.contains s || funcMacros.contains s
        if tokIsLParen toks (p + 1) then
          match kindAt (p + 2), kindAt (p + 3) with
          | some (.ident nm), some (.sym ")") | some (.kw nm), some (.sym ")") =>
            pure ((if isDef nm then 1#64 else 0#64, false), p + 4)
          | _, _ => throw s!"invalid defined(...) in #if at line {line}"
        else match kindAt (p + 1) with
          | some (.ident nm) | some (.kw nm) =>
            pure ((if isDef nm then 1#64 else 0#64, false), p + 2)
          | _ => throw s!"invalid defined in #if at line {line}"
      | some (.intLit v suf _) =>
        pure ((BitVec.ofInt 64 v, isUnsignedPpLit v suf), p + 1)
      | some (.kw "true") => pure ((1#64, false), p + 1)
      | some (.kw "false") => pure ((0#64, false), p + 1)
      | some (.sym "(") =>
        let (v, q) ← evalPpExpr macros funcMacros line toks fuel' active 1 (p + 1)
        if kindAt q != some (.sym ")") then throw s!"expected ')' in #if at line {line}"
        pure (v, q + 1)
      | some (.ident _) | some (.kw _) =>
        pure ((0#64, false), p + 1)
      | _ => throw s!"unsupported '#if' expression at line {line}"
    let (acc, pos) ← evalPpBinLoop line toks
      (fun a m q => evalPpExpr macros funcMacros line toks fuel' a m q)
      (toks.size - q0 + 1) active minP lhs q0
    if minP <= 1 && kindAt pos == some (.sym "?") then
      let condTrue := acc.1 != 0#64
      let (thn, qT) ← evalPpExpr macros funcMacros line toks fuel' (active && condTrue) 1
        (pos + 1)
      if kindAt qT != some (.sym ":") then
        throw s!"expected ':' in '#if' ternary expression at line {line}"
      let (els, qE) ← evalPpExpr macros funcMacros line toks fuel' (active && !condTrue) 1
        (qT + 1)
      let resUns := thn.2 || els.2
      pure ((if condTrue then thn.1 else els.1, resUns), qE)
    else
      pure (acc, pos)

private def evalPpTokens (macros : Std.HashMap String (Array Tok))
    (funcMacros : Std.HashMap String FuncMacro)
    (line : Nat) (rawToks : Array Tok) : Except String Int := do
  let toks ← expandPpToksLoop macros funcMacros line rawToks {} 10000000 0 #[]
  let (res, endPos) ← evalPpExpr macros funcMacros line toks (toks.size * 4 + 4096) true 1 0
  if endPos != toks.size then throw s!"unexpected trailing token in '#if' expression at line {line}"
  pure res.1.toInt

private def isNextNonWsParen (s : LexState) : Bool :=
  match skipWsAndComments s with
  | .ok cur => cur.peekIs '('
  | .error _ => false

private def lexMacroArgsLoop (startLine : Nat) (macroName : String) :
    Nat → LexState → Nat → Array Tok → List (Array Tok) → Bool →
    Except String (List (Array Tok) × LexState)
  | 0, _, _, _, _, _ =>
    throw s!"unterminated invocation of macro '{macroName}' starting at line {startLine}"
  | fuel + 1, cur0, parenDepth, curArg, argsRev, hasAny => do
    let cur ← skipWsAndComments cur0
    if cur.idx >= cur.chars.size then
      throw s!"unterminated invocation of macro '{macroName}' starting at line {startLine}"
    let some c := cur.peek? |
      throw s!"unterminated invocation of macro '{macroName}' starting at line {startLine}"
    if c == '(' then
      let arg' := curArg.push { kind := .sym "(", line := cur.line }
      lexMacroArgsLoop startLine macroName fuel cur.advance (parenDepth + 1) arg' argsRev true
    else if c == ')' then
      let d' := parenDepth - 1
      let cur' := cur.advance
      if d' == 0 then
        let argsRev' := if hasAny || !argsRev.isEmpty then curArg :: argsRev else argsRev
        pure (argsRev'.reverse, cur')
      else
        let arg' := curArg.push { kind := .sym ")", line := cur'.line }
        lexMacroArgsLoop startLine macroName fuel cur' d' arg' argsRev true
    else if c == ',' && parenDepth == 1 then
      lexMacroArgsLoop startLine macroName fuel cur.advance parenDepth #[] (curArg :: argsRev) false
    else
      let (tok?, cur') ← lexSingleToken cur
      match tok? with
      | some t =>
        lexMacroArgsLoop startLine macroName fuel cur' parenDepth (curArg.push t) argsRev true
      | none =>
        throw s!"unterminated invocation of macro '{macroName}' starting at line {startLine}"

private def lexMacroArgs (startLine : Nat) (macroName : String) (st : LexState) :
    Except String (List (Array Tok) × LexState) := do
  let cur ← skipWsAndComments st
  if !cur.peekIs '(' then
    throw s!"expected '(' for macro '{macroName}' at line {startLine}"
  let cur1 := cur.advance
  lexMacroArgsLoop startLine macroName (cur1.chars.size - cur1.idx + 1) cur1 1 #[] [] false

private def splitFirstWord (s : String) : String × String :=
  let cs := s.trimAscii.toString.toList
  let hd := cs.takeWhile isIdentCont
  let tl := (String.ofList (cs.drop hd.length)).trimAscii.toString
  (String.ofList hd, tl)

private def splitPragmaArgs (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (inQuotes : Bool) (acc : List String) :
      List String :=
    match cs with
    | [] =>
      let last := String.ofList cur.reverse |>.trimAscii.toString
      let acc := if last.isEmpty then acc else last :: acc
      acc.reverse
    | '"' :: rest =>
      if inQuotes then
        let item := String.ofList cur.reverse
        go rest [] false (item :: acc)
      else
        go rest [] true acc
    | c :: rest =>
      if inQuotes then
        go rest (c :: cur) true acc
      else if c.isWhitespace || c == ',' || c == '(' || c == ')' then
        let item := String.ofList cur.reverse |>.trimAscii.toString
        let acc := if item.isEmpty then acc else item :: acc
        go rest [] false acc
      else
        go rest (c :: cur) false acc
  go s.toList [] false []

private def parsePragmaDirective (rest : String) : Option C0Pragma :=
  let trimmed := rest.trimAscii.toString
  let (pname, argsStr) := splitFirstWord trimmed
  match pname with
  | "c0_upstream" =>
    let args := splitPragmaArgs argsStr
    match args with
    | [loc, fn] => some (.upstream loc (some fn))
    | [loc] => some (.upstream loc none)
    | _ => none
  | "c0_fidelity" => some .fidelity
  | "c0_extension" => some .extension
  | "c0_bounded" =>
    let args := splitPragmaArgs argsStr
    match args with
    | [reason] => some (.bounded reason)
    | _ =>
      let unq := argsStr.trimAscii.toString
      if !unq.isEmpty then some (.bounded unq) else none
  | _ => none

/-- Lookup a header by exact name, `.h`-stripped name, or `.h`-appended name. -/
public def lookupHeader (headers : Std.HashMap String String) (name : String) : Option String :=
  let base? :=
    if name.endsWith ".h" then
      let cs := name.toList
      headers.get? (String.ofList (cs.take (cs.length - 2)))
    else none
  headers.get? name <|> base? <|> headers.get? (name ++ ".h")

private def parseMacroParams (lineNo : Nat) (nm : String) :
    List String → List String → Except String (List String × Bool)
  | [], accRev => pure (accRev.reverse, false)
  | [p], accRev =>
    if p == "..." then pure (("__VA_ARGS__" :: accRev).reverse, true)
    else if !isValidParamName p then
      throw s!"invalid macro parameter '{p}' in '#define {nm}' at line {lineNo}"
    else if accRev.contains p then
      throw s!"duplicate macro parameter '{p}' in '#define {nm}' at line {lineNo}"
    else pure ((p :: accRev).reverse, false)
  | p :: rest, accRev =>
    if p == "..." then
      throw s!"'...' must be the last parameter in '#define {nm}' at line {lineNo}"
    else if !isValidParamName p then
      throw s!"invalid macro parameter '{p}' in '#define {nm}' at line {lineNo}"
    else if accRev.contains p then
      throw s!"duplicate macro parameter '{p}' in '#define {nm}' at line {lineNo}"
    else parseMacroParams lineNo nm rest (p :: accRev)

private def isActiveIfStack : List (Bool × Bool × Bool) → Bool
  | (_, cur, _) :: _ => cur
  | [] => true

/-- Expand object/function macros across `toks` for constant-expression inspection. -/
public def expandToksWithMacros (macros : Std.HashMap String (Array Tok))
    (funcMacros : Std.HashMap String FuncMacro) (toks : Array Tok) : Except String (Array Tok) :=
  expandMacroToks macros funcMacros 0 toks {} false

private abbrev LexRunState :=
  LexState × List LexState × Array Tok × Std.HashMap String (Array Tok) ×
    Std.HashMap String FuncMacro × List String × List (Bool × Bool × Bool)

private def handlePreprocessorDir (headers : Std.HashMap String String) (lineNo : Nat)
    (dir rest : String) (rs : LexRunState) : Except String LexRunState := do
  let (st, includeStack, toks, macros, funcMacros, macroOrderRev, ifStack) := rs
  let active := isActiveIfStack ifStack
  if dir == "ifdef" || dir == "ifndef" then
    if !active then
      pure (st, includeStack, toks, macros, funcMacros, macroOrderRev,
        (false, false, true) :: ifStack)
    else
      let (nm, _) := splitFirstWord rest
      let defined := macros.contains nm || funcMacros.contains nm
      let b := if dir == "ifdef" then defined else !defined
      pure (st, includeStack, toks, macros, funcMacros, macroOrderRev, (true, b, b) :: ifStack)
  else if dir == "if" then
    if !active then
      pure (st, includeStack, toks, macros, funcMacros, macroOrderRev,
        (false, false, true) :: ifStack)
    else
      let ctoks ← tokenizeLineStr lineNo rest
      let v ← evalPpTokens macros funcMacros lineNo ctoks
      let b := v != 0
      pure (st, includeStack, toks, macros, funcMacros, macroOrderRev, (true, b, b) :: ifStack)
  else if dir == "elif" then
    match ifStack with
    | [] => throw s!"unexpected '#elif' without '#if' at line {lineNo}"
    | (parentAct, _, anyTaken) :: tl =>
      if !parentAct || anyTaken then
        pure (st, includeStack, toks, macros, funcMacros, macroOrderRev,
          (parentAct, false, anyTaken) :: tl)
      else
        let ctoks ← tokenizeLineStr lineNo rest
        let v ← evalPpTokens macros funcMacros lineNo ctoks
        let b := v != 0
        pure (st, includeStack, toks, macros, funcMacros, macroOrderRev, (true, b, b) :: tl)
  else if dir == "else" then
    match ifStack with
    | [] => throw s!"unexpected '#else' without '#if' at line {lineNo}"
    | (parentAct, _, anyTaken) :: tl =>
      pure (st, includeStack, toks, macros, funcMacros, macroOrderRev,
        (parentAct, parentAct && !anyTaken, true) :: tl)
  else if dir == "endif" then
    match ifStack with
    | [] => throw s!"unexpected '#endif' without '#if' at line {lineNo}"
    | _ :: tl => pure (st, includeStack, toks, macros, funcMacros, macroOrderRev, tl)
  else if dir == "pragma" then
    if active then
      if let some p := parsePragmaDirective rest then
        pure (st, includeStack, toks.push { kind := .pragma p, line := lineNo },
          macros, funcMacros, macroOrderRev, ifStack)
      else pure rs
    else pure rs
  else if dir == "include" then
    if !active then pure rs
    else
      let trimmed := rest.trimAscii.toString
      if trimmed.startsWith "<" then
        if trimmed.contains '>' then pure rs
        else throw s!"unterminated system header in '#include' at line {lineNo}"
      else if trimmed.startsWith "\"" then
        let cs := trimmed.toList.drop 1
        let nameCs := cs.takeWhile (· != '"')
        let afterName := cs.drop nameCs.length
        match afterName with
        | '"' :: _ =>
          let hdrName := String.ofList nameCs
          if let some hdrContent := lookupHeader headers hdrName then
            if includeStack.length >= 100 then
              throw (s!"maximum include depth exceeded at line {lineNo} " ++
                s!"(including \"{hdrName}\")")
            let stNew : LexState :=
              { chars := hdrContent.toList.toArray, idx := 0, line := 1, atLineStart := true }
            pure (stNew, st :: includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
          else if hdrName == "c0.h" || hdrName.endsWith "/c0.h" ||
              hdrName.endsWith ".h" || headers.isEmpty then
            pure rs
          else
            throw (s!"registered C0 header '{hdrName}' not found in environment " ++
              s!"at line {lineNo}")
        | _ =>
          throw s!"unterminated header name in '#include' at line {lineNo}"
      else
        throw s!"invalid '#include' directive at line {lineNo}: expected <...> or \"...\""
  else if dir == "undef" then
    if active then
      let (nm, _) := splitFirstWord rest
      pure (st, includeStack, toks, macros.erase nm, funcMacros.erase nm, macroOrderRev, ifStack)
    else pure rs
  else if dir == "define" then
    if !active then pure rs
    else
      let cs := rest.toList
      let nameCs := cs.takeWhile isIdentCont
      match nameCs with
      | [] => throw s!"invalid '#define' at line {lineNo}"
      | c0 :: _ =>
        if !isIdentStart c0 then
          throw s!"invalid '#define' at line {lineNo}"
        let nm := String.ofList nameCs
        let afterNm := cs.drop nameCs.length
        match afterNm with
        | '(' :: afterParen =>
          let paramCs := afterParen.takeWhile (· != ')')
          if paramCs.length == afterParen.length then
            throw s!"unterminated macro parameter list in '#define {nm}' at line {lineNo}"
          let restCs := afterParen.drop (paramCs.length + 1)
          let paramStr := (String.ofList paramCs).trimAscii.toString
          let bodyStr := (String.ofList restCs).trimAscii.toString
          let (params, isVariadic) ←
            if paramStr.isEmpty then pure ([], false)
            else parseMacroParams lineNo nm (paramStr.splitOn "," |>.map (·.trimAscii.toString)) []
          let bodyToks ← tokenizeLineStr lineNo bodyStr
          pure (st, includeStack, toks, macros.erase nm,
            funcMacros.insert nm { params, isVariadic, body := bodyToks },
            macroOrderRev, ifStack)
        | _ =>
          let bodyStr := (String.ofList afterNm).trimAscii.toString
          let bodyToks ← tokenizeLineStr lineNo bodyStr
          let orderRev := if nm != "__LEANQBE_C0__" then nm :: macroOrderRev else macroOrderRev
          pure (st, includeStack, toks, macros.insert nm bodyToks,
            funcMacros.erase nm, orderRev, ifStack)
  else
    if active then throw s!"unsupported preprocessor directive '#{dir}' at line {lineNo}"
    else pure rs

private def tokenizeLoop (headers : Std.HashMap String String) :
    Nat → LexRunState → Except String LexRunState
  | 0, _ => throw "C0 lexer step limit exceeded"
  | fuel + 1, rs => do
    let (st, includeStack, toks, macros, funcMacros, macroOrderRev, ifStack) := rs
    if st.idx >= st.chars.size then
      match includeStack with
      | parentSt :: restStk =>
        tokenizeLoop headers fuel
          (parentSt, restStk, toks, macros, funcMacros, macroOrderRev, ifStack)
      | [] => pure rs
    else
      let some c := st.peek? |
        tokenizeLoop headers fuel
          (st.advance, includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
      if c.isWhitespace then
        tokenizeLoop headers fuel
          (st.advance, includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
      else if c == '/' && st.peekIs '/' 1 then
        tokenizeLoop headers fuel
          (skipLineComment st, includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
      else if c == '/' && st.peekIs '*' 1 then
        let st' ← skipBlockComment st
        tokenizeLoop headers fuel
          (st', includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
      else if c == '#' && st.atLineStart then
        let lineNo := st.line
        let (lineText, st') := readPreprocessorLine st.advance
        let (dir, rest) := splitFirstWord lineText
        let rs' ← handlePreprocessorDir headers lineNo dir rest
          (st', includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
        tokenizeLoop headers fuel rs'
      else if !isActiveIfStack ifStack then
        tokenizeLoop headers fuel
          (st.advance, includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
      else
        let (tok?, st') ← lexSingleToken st
        match tok? with
        | none =>
          tokenizeLoop headers fuel
            (st', includeStack, toks, macros, funcMacros, macroOrderRev, ifStack)
        | some tok =>
          match tok.kind with
          | .ident nm | .kw nm =>
            if let some fm := funcMacros.get? nm then
              if isNextNonWsParen st' then
                let (args, st'') ← lexMacroArgs tok.line nm st'
                let exp ← expandFuncMacro macros funcMacros tok.line nm fm args {} 10000000
                tokenizeLoop headers fuel
                  (st'', includeStack, toks.append exp, macros, funcMacros, macroOrderRev, ifStack)
              else
                tokenizeLoop headers fuel
                  (st', includeStack, toks.push tok, macros, funcMacros, macroOrderRev, ifStack)
            else if let some repl := macros.get? nm then
              let exp ← expandMacroToks macros funcMacros tok.line repl
                (Std.HashSet.emptyWithCapacity.insert nm) true
              tokenizeLoop headers fuel
                (st', includeStack, toks.append exp, macros, funcMacros, macroOrderRev, ifStack)
            else
              tokenizeLoop headers fuel
                (st', includeStack, toks.push tok, macros, funcMacros, macroOrderRev, ifStack)
          | _ =>
            tokenizeLoop headers fuel
              (st', includeStack, toks.push tok, macros, funcMacros, macroOrderRev, ifStack)

public def tokenizeWithMacros (src : String) (headers : Std.HashMap String String := {}) :
    Except String LexOutput := do
  let initMacros : Std.HashMap String (Array Tok) :=
    Std.HashMap.emptyWithCapacity.insert "__LEANQBE_C0__"
      #[{ kind := .intLit 1 .none true, line := 0 }]
  let rs0 : LexRunState :=
    ({ chars := src.toList.toArray }, [], #[], initMacros, {}, [], [])
  let (st, _, toks0, macros, funcMacros, macroOrderRev, ifStack) ←
    tokenizeLoop headers 100000000 rs0
  unless ifStack.isEmpty do
    throw s!"unterminated '#if'/'#ifdef' directive at end of file"
  let toks := toks0.push { kind := .eof, line := st.line }
  return { toks, macros, funcMacros, macroOrder := macroOrderRev.reverse }

public def tokenize (src : String) (headers : Std.HashMap String String := {}) :
    Except String (Array Tok) := do
  let out ← tokenizeWithMacros src headers
  pure out.toks

end LeanQbe.T.Frontend.C0
