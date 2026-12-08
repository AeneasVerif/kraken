/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# CPC Stage-1 Streaming UTF-8 Byte Lexer (`Cpc.Stage1.Lexer`)

Linear-time (`O(n)`) pull-based byte lexer over `ByteArray` for SMT-LIB 2.6 and
cvc5 Cooperating Proof Calculus (CPC) S-expression scripts. Operates directly on
`ByteArray` indices without `String.Slice` or character-list conversions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Maximum Unicode scalar code point permitted in SMT-LIB 2.6 strings (`Fin 0x30000`). -/
public def maxSmtCharCode : UInt32 := 0x30000

/-- Source cursor in a `ByteArray`, tracking byte position and 1-based line/column. -/
public structure LexState where
  pos : Nat := 0
  line : Nat := 1
  col : Nat := 1
  deriving BEq, Repr, Inhabited

/-- Token produced by the streaming CPC / SMT-LIB lexer. -/
public inductive Tok where
  | lparen
  | rparen
  | symbol (raw : String)
  | keyword (name : String)
  | quotedSym (name : String)
  | strLit (chars : Array UInt32)
  deriving BEq, Repr, Inhabited

@[inline] private def isSpaceByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D || b == 0x0B || b == 0x0C

@[inline] private def isDelimByte (b : UInt8) : Bool :=
  isSpaceByte b || b == 0x28 || b == 0x29 || b == 0x22 || b == 0x7C || b == 0x3B

@[inline] private def hexVal? (b : UInt8) : Option UInt32 :=
  if 0x30 ≤ b && b ≤ 0x39 then
    some (b.toUInt32 - 0x30)
  else if 0x61 ≤ b && b ≤ 0x66 then
    some (b.toUInt32 - 0x61 + 10)
  else if 0x41 ≤ b && b ≤ 0x46 then
    some (b.toUInt32 - 0x41 + 10)
  else
    none

private def advanceOne (b : UInt8) (st : LexState) : LexState :=
  if b == 0x0A then
    { pos := st.pos + 1, line := st.line + 1, col := 1 }
  else
    { pos := st.pos + 1, line := st.line, col := st.col + 1 }

private def fmtErr (st : LexState) (msg : String) : String :=
  s!"lex error at {st.line}:{st.col}: {msg}"

/-- Advance past whitespace and `; ... \n` line comments in one tight byte scan. -/
private partial def skipTrivia (bs : ByteArray) (st : LexState) : LexState :=
  let n := bs.size
  let rec loop (i line col : Nat) : LexState :=
    if i ≥ n then
      { pos := i, line, col }
    else
      let b := bs[i]!
      if b == 0x0A then
        loop (i + 1) (line + 1) 1
      else if isSpaceByte b then
        loop (i + 1) line (col + 1)
      else if b == 0x3B then
        let rec skipLine (j : Nat) : LexState :=
          if j ≥ n then
            { pos := j, line, col := col + (j - i) }
          else if bs[j]! == 0x0A then
            loop (j + 1) (line + 1) 1
          else
            skipLine (j + 1)
        skipLine (i + 1)
      else
        { pos := i, line, col }
  loop st.pos st.line st.col

/-- Decode one UTF-8 scalar value starting at `i < stop`, enforcing `cp < 0x30000`. -/
private def decodeUtf8Scalar (bs : ByteArray) (stop i : Nat) (errSt : LexState) :
    Except String (UInt32 × Nat) := do
  let b0 := bs[i]!
  if b0 < 0x80 then
    pure (b0.toUInt32, 1)
  else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
    if i + 1 ≥ stop then
      throw (fmtErr errSt "truncated 2-byte UTF-8 sequence in string literal")
    let b1 := bs[i + 1]!
    if (b1 &&& 0xC0) != 0x80 then
      throw (fmtErr errSt "invalid UTF-8 continuation byte in string literal")
    let cp := ((b0.toUInt32 &&& 0x1F) <<< 6) ||| (b1.toUInt32 &&& 0x3F)
    pure (cp, 2)
  else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
    if i + 2 ≥ stop then
      throw (fmtErr errSt "truncated 3-byte UTF-8 sequence in string literal")
    let b1 := bs[i + 1]!
    let b2 := bs[i + 2]!
    if (b1 &&& 0xC0) != 0x80 || (b2 &&& 0xC0) != 0x80 then
      throw (fmtErr errSt "invalid UTF-8 continuation byte in string literal")
    let cp :=
      ((b0.toUInt32 &&& 0x0F) <<< 12) |||
      ((b1.toUInt32 &&& 0x3F) <<< 6) |||
      (b2.toUInt32 &&& 0x3F)
    if cp < 0x0800 then
      throw (fmtErr errSt "overlong 3-byte UTF-8 sequence in string literal")
    pure (cp, 3)
  else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
    if i + 3 ≥ stop then
      throw (fmtErr errSt "truncated 4-byte UTF-8 sequence in string literal")
    let b1 := bs[i + 1]!
    let b2 := bs[i + 2]!
    let b3 := bs[i + 3]!
    if (b1 &&& 0xC0) != 0x80 || (b2 &&& 0xC0) != 0x80 || (b3 &&& 0xC0) != 0x80 then
      throw (fmtErr errSt "invalid UTF-8 continuation byte in string literal")
    let cp :=
      ((b0.toUInt32 &&& 0x07) <<< 18) |||
      ((b1.toUInt32 &&& 0x3F) <<< 12) |||
      ((b2.toUInt32 &&& 0x3F) <<< 6) |||
      (b3.toUInt32 &&& 0x3F)
    if cp < 0x10000 || cp ≥ maxSmtCharCode then
      throw (fmtErr errSt s!"string code point out of SMT-LIB range (< 0x30000): {cp}")
    pure (cp, 4)
  else
    throw (fmtErr errSt "invalid UTF-8 lead byte in string literal")

/-- Try parsing an SMT-LIB Unicode escape `\uXXXX` or `\u{X..XXXXX}` starting at `bs[i] == '\\'`.
Returns `some (.ok (cp, consumedBytes))` on a well-formed hex escape, `some (.error msg)` when a
hex escape decodes to `cp ≥ 0x30000`, or `none` when `\...` is not a hex `\u` escape (so SMT-LIB
retains the raw characters verbatim). -/
private def tryUnicodeEscape (bs : ByteArray) (n i : Nat) (openSt : LexState) :
    Option (Except String (UInt32 × Nat)) :=
  if i + 2 ≥ n || bs[i + 1]! != 0x75 then
    none
  else if bs[i + 2]! == 0x7B then
    -- `\u{h1..hk}` with 1 <= k <= 5 hex digits before `}`
    let rec scanBrace (k : Nat) (acc : UInt32) : Option (Except String (UInt32 × Nat)) :=
      let pos := i + 3 + k
      if pos ≥ n then
        none
      else
        let b := bs[pos]!
        if b == 0x7D then
          if k == 0 then
            none
          else if acc < maxSmtCharCode then
            some (.ok (acc, 4 + k))
          else
            let hex := String.ofList (Nat.toDigits 16 acc.toNat)
            some (.error (fmtErr openSt s!"Unicode escape out of SMT-LIB range: 0x{hex}"))
        else if k < 5 then
          match hexVal? b with
          | some d => scanBrace (k + 1) ((acc <<< 4) + d)
          | none => none
        else
          none
    scanBrace 0 0
  else if i + 5 < n then
    match hexVal? bs[i + 2]!, hexVal? bs[i + 3]!, hexVal? bs[i + 4]!, hexVal? bs[i + 5]! with
    | some d0, some d1, some d2, some d3 =>
      let cp := (d0 <<< 12) + (d1 <<< 8) + (d2 <<< 4) + d3
      some (.ok (cp, 6))
    | _, _, _, _ => none
  else
    none

/-- Scan an SMT-LIB `"..."` string literal starting at `openSt` (`bs[openSt.pos] == '"'`). -/
private partial def lexStringLit (bs : ByteArray) (openSt : LexState) :
    Except String (Tok × LexState) := do
  let n := bs.size
  let mut i := openSt.pos + 1
  let mut line := openSt.line
  let mut col := openSt.col + 1
  let mut out : Array UInt32 := #[]
  while i < n do
    let b := bs[i]!
    if b == 0x22 then
      if i + 1 < n && bs[i + 1]! == 0x22 then
        out := out.push 0x22
        i := i + 2
        col := col + 2
      else
        return (.strLit out, { pos := i + 1, line, col := col + 1 })
    else if b == 0x5C then
      match tryUnicodeEscape bs n i openSt with
      | some (.ok (cp, adv)) =>
        out := out.push cp
        i := i + adv
        col := col + adv
      | some (.error msg) =>
        throw msg
      | none =>
        out := out.push 0x5C
        i := i + 1
        col := col + 1
    else if b == 0x0A then
      out := out.push 0x0A
      i := i + 1
      line := line + 1
      col := 1
    else
      let curSt : LexState := { pos := i, line, col }
      let (cp, adv) ← decodeUtf8Scalar bs n i curSt
      out := out.push cp
      i := i + adv
      col := col + adv
  throw (fmtErr openSt "unterminated string literal")

/-- Scan an SMT-LIB `|...|` quoted symbol starting at `openSt` (`bs[openSt.pos] == '|'`). -/
private partial def lexQuotedSym (bs : ByteArray) (openSt : LexState) :
    Except String (Tok × LexState) := do
  let n := bs.size
  let start := openSt.pos + 1
  let mut i := start
  let mut line := openSt.line
  let mut col := openSt.col + 1
  while i < n do
    let b := bs[i]!
    if b == 0x7C then
      let slice := bs.extract start i
      match String.fromUTF8? slice with
      | some s => return (.quotedSym s, { pos := i + 1, line, col := col + 1 })
      | none => throw (fmtErr openSt "invalid UTF-8 in quoted symbol")
    else if b == 0x5C then
      throw (fmtErr openSt "backslash is not permitted inside SMT-LIB quoted symbol |...|")
    else if b == 0x0A then
      i := i + 1
      line := line + 1
      col := 1
    else
      i := i + 1
      col := col + 1
  throw (fmtErr openSt "unterminated quoted symbol |...|")

/-- Scan a bare symbol or `:keyword` atom starting at `startSt`. -/
private partial def lexBareAtom (bs : ByteArray) (startSt : LexState) :
    Except String (Tok × LexState) := do
  let n := bs.size
  let start := startSt.pos
  let first := bs[start]!
  let mut i := start + 1
  while i < n && !isDelimByte bs[i]! do
    i := i + 1
  let endSt : LexState :=
    { pos := i, line := startSt.line, col := startSt.col + (i - start) }
  if first == 0x3A then
    if i == start + 1 then
      throw (fmtErr startSt "empty keyword ':'")
    let slice := bs.extract (start + 1) i
    match String.fromUTF8? slice with
    | some kw => return (.keyword kw, endSt)
    | none => throw (fmtErr startSt "invalid UTF-8 in keyword")
  else
    let slice := bs.extract start i
    match String.fromUTF8? slice with
    | some sym => return (.symbol sym, endSt)
    | none => throw (fmtErr startSt "invalid UTF-8 in symbol")

/-- Pull the next token from `bs` starting at `st`, or `none` on clean EOF. -/
public def nextToken (bs : ByteArray) (st : LexState := {}) :
    Except String (Option (Tok × LexState)) := do
  let st1 := skipTrivia bs st
  if st1.pos ≥ bs.size then
    return none
  let b := bs[st1.pos]!
  if b == 0x28 then
    return some (.lparen, advanceOne b st1)
  else if b == 0x29 then
    return some (.rparen, advanceOne b st1)
  else if b == 0x22 then
    let res ← lexStringLit bs st1
    return some res
  else if b == 0x7C then
    let res ← lexQuotedSym bs st1
    return some res
  else
    let res ← lexBareAtom bs st1
    return some res

/-- Tokenize an entire `ByteArray` into an `Array Tok` in `O(n)` time. -/
public partial def tokenizeAll (bs : ByteArray) : Except String (Array Tok) := do
  let mut st : LexState := {}
  let mut out : Array Tok := #[]
  while true do
    match ← nextToken bs st with
    | none => return out
    | some (tok, st') =>
      out := out.push tok
      st := st'
  return out

/-- Convenience helper to tokenize a UTF-8 `String`. -/
public def tokenizeString (s : String) : Except String (Array Tok) :=
  tokenizeAll s.toUTF8

end LeanQbe.T.Examples.Cpc.Stage1
