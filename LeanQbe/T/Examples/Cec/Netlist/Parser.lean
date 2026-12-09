/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.Syntax

/-!
# Total Structural-Verilog Lexer & Parser (`Cec.Netlist.Parser`)

Fuel/index-bounded pure-Lean lexer and parser for the structural gate-level Verilog
subset defined in `Cec.Netlist.Syntax`:
- `//` line comments and `/* ... */` block comments
- Escaped identifiers (`\foo[0] `) and regular identifiers (`[A-Za-z_][A-Za-z0-9_$]*`)
- Sized binary/octal/decimal/hex constant literals (`1'b0`, `1'b1`, `4'b1010`, `4'hA`)
- `(* blackbox *)` module attributes, ANSI & non-ANSI module headers
- Scalar and `[msb:lsb]` vector `input`/`output`/`inout`/`wire` declarations
- `assign` statements and named-port cell instances (`.P(expr)` and `.P()`) with
  concatenations (`{a, b}`), bit-selects (`w[i]`), and part-selects (`w[m:l]`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Tokens & Lexer -/

/-- Lexer token kinds for structural Verilog. -/
inductive TokenKind where
  | kw (s : String)
  | ident (s : String)
  | num (n : Nat)
  | litBits (bits : List Bool)
  | lparen
  | rparen
  | lbrack
  | rbrack
  | lbrace
  | rbrace
  | comma
  | semi
  | colon
  | dot
  | eq
  | hash
  | attrOpen
  | attrClose
  deriving DecidableEq

/-- Token with 1-based source line number for diagnostics. -/
structure Token where
  kind : TokenKind
  line : Nat

end

public section

deriving instance DecidableEq for Token
deriving instance Repr, Inhabited for TokenKind, Token

/-- Total `String` label for `TokenKind` without `Std.Format`. -/
def TokenKind.describe : TokenKind → String
  | .kw s => s!"keyword `{s}`"
  | .ident s => s!"identifier `{s}`"
  | .num n => s!"number `{n}`"
  | .litBits bs => s!"{bs.length}-bit literal"
  | .lparen => "`(`"
  | .rparen => "`)`"
  | .lbrack => "`[`"
  | .rbrack => "`]`"
  | .lbrace => "`{`"
  | .rbrace => "`}`"
  | .comma => "`,`"
  | .semi => "`;`"
  | .colon => "`:`"
  | .dot => "`.`"
  | .eq => "`=`"
  | .hash => "`#`"
  | .attrOpen => "`(*`"
  | .attrClose => "`*)`"

namespace Detail

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == '$'

private def isIdentCont (c : Char) : Bool :=
  isIdentStart c || isDigit c

private def isKeyword (s : String) : Bool :=
  s == "module" || s == "endmodule" || s == "input" || s == "output" ||
    s == "inout" || s == "wire" || s == "reg" || s == "assign" ||
    s == "parameter" || s == "localparam" || s == "defparam"

private def skipLineComment (chars : Array Char) (pos : Nat) : Nat :=
  if h : pos < chars.size then
    if chars[pos] == '\n' then pos + 1
    else skipLineComment chars (pos + 1)
  else
    pos
termination_by chars.size - pos

private theorem skipLineComment_ge (chars : Array Char) (pos : Nat) :
    pos ≤ skipLineComment chars pos := by
  fun_induction skipLineComment chars pos with
  | case1 => omega
  | case2 _ ih => omega
  | case3 => omega

def skipBlockComment (chars : Array Char) (pos line : Nat) :
    Except String (Nat × Nat) :=
  if h : pos + 1 < chars.size then
    if chars[pos] == '*' && chars[pos + 1] == '/' then
      .ok (pos + 2, line)
    else
      let line' := if chars[pos] == '\n' then line + 1 else line
      skipBlockComment chars (pos + 1) line'
  else
    .error s!"line {line}: unterminated block comment"
termination_by chars.size - pos

theorem skipBlockComment_gt (chars : Array Char) (pos line nxt l' : Nat)
    (h : skipBlockComment chars pos line = .ok (nxt, l')) : pos < nxt := by
  unfold skipBlockComment at h
  by_cases hlt : pos + 1 < chars.size
  · simp only [hlt, ↓reduceDIte] at h
    by_cases he : (chars[pos] == '*' && chars[pos + 1] == '/') = true
    · simp only [he, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      have ih := skipBlockComment_gt chars (pos + 1)
        (if chars[pos] == '\n' then line + 1 else line) nxt l' h
      omega
  · simp only [hlt, ↓reduceDIte, reduceCtorEq] at h
termination_by chars.size - pos

private def scanWhile (chars : Array Char) (pos : Nat) (p : Char → Bool)
    (acc : String) : Nat × String :=
  if h : pos < chars.size then
    let c := chars[pos]
    if p c then scanWhile chars (pos + 1) p (acc.push c)
    else (pos, acc)
  else
    (pos, acc)
termination_by chars.size - pos

private theorem scanWhile_ge (chars : Array Char) (pos : Nat) (p : Char → Bool)
    (acc : String) : pos ≤ (scanWhile chars pos p acc).1 := by
  fun_induction scanWhile chars pos p acc with
  | case1 => omega
  | case2 _ ih => omega
  | case3 => omega

private theorem scanWhile_gt (chars : Array Char) (pos : Nat) (p : Char → Bool)
    (acc : String) (hpos : pos < chars.size) (hp : p chars[pos]) :
    pos < (scanWhile chars pos p acc).1 := by
  conv => rhs; unfold scanWhile
  simp only [hpos, ↓reduceDIte, hp, ↓reduceIte]
  have hge := scanWhile_ge chars (pos + 1) p (acc.push chars[pos])
  omega

private def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else none

private def padTruncBits (width : Nat) (msbBits : List Bool) : List Bool :=
  let len := msbBits.length
  if len == width then msbBits
  else if len < width then List.replicate (width - len) false ++ msbBits
  else msbBits.drop (len - width)

private def parseNatDigits (s : String) : Option Nat :=
  let cleaned := s.toList.filter (fun c => c != '_')
  if cleaned.isEmpty then none
  else
    cleaned.foldlM (fun acc c =>
      if isDigit c then some (acc * 10 + (c.toNat - '0'.toNat))
      else none) 0

private def parseBasedLiteral (width : Nat) (baseChar : Char) (digits : String)
    (line : Nat) : Except String (List Bool) := do
  if width == 0 then
    .error s!"line {line}: zero-width literal is not supported"
  let clean := digits.toList.filter (fun c => c != '_')
  if clean.isEmpty then
    .error s!"line {line}: empty literal digits"
  let b := baseChar.toLower
  if b == 'b' then
    let bits ← clean.mapM fun c =>
      if c == '0' then .ok false
      else if c == '1' then .ok true
      else .error s!"line {line}: unsupported non-binary bit '{c}' in binary literal"
    .ok (padTruncBits width bits)
  else if b == 'h' then
    let mut bits : List Bool := []
    for c in clean do
      match hexDigitVal? c with
      | none => .error s!"line {line}: invalid hex digit '{c}'"
      | some v =>
        bits := bits ++
          [v / 8 % 2 == 1, v / 4 % 2 == 1, v / 2 % 2 == 1, v % 2 == 1]
    .ok (padTruncBits width bits)
  else if b == 'o' then
    let mut bits : List Bool := []
    for c in clean do
      if '0' ≤ c && c ≤ '7' then
        let v := c.toNat - '0'.toNat
        bits := bits ++ [v / 4 % 2 == 1, v / 2 % 2 == 1, v % 2 == 1]
      else
        .error s!"line {line}: invalid octal digit '{c}'"
    .ok (padTruncBits width bits)
  else if b == 'd' then
    match parseNatDigits digits with
    | none => .error s!"line {line}: invalid decimal literal '{digits}'"
    | some v =>
      let bits := (List.range width).reverse.map (fun k => (v / (2 ^ k)) % 2 == 1)
      .ok bits
  else
    .error s!"line {line}: unsupported literal base '{baseChar}'"

private def skipSignedFlag (chars : Array Char) (p2 : Nat) : Nat :=
  if h2 : p2 < chars.size then
    if chars[p2] == 's' || chars[p2] == 'S' then p2 + 1 else p2
  else p2

private theorem skipSignedFlag_ge (chars : Array Char) (p2 : Nat) :
    p2 ≤ skipSignedFlag chars p2 := by
  unfold skipSignedFlag
  by_cases h2 : p2 < chars.size
  · simp only [h2, ↓reduceDIte]
    by_cases hs : (chars[p2] == 's' || chars[p2] == 'S') = true
    · simp only [hs, ↓reduceIte]; omega
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [h2, ↓reduceDIte]; omega

private def lexBasedTail (chars : Array Char) (n p1 line : Nat) :
    Except String (Nat × Token) :=
  if h1 : p1 < chars.size then
    if chars[p1] == '\'' then
      let p3 := skipSignedFlag chars (p1 + 1)
      if h3 : p3 < chars.size then
        let baseChar := chars[p3]
        let (p4, digStr) :=
          scanWhile chars (p3 + 1) (fun c => isIdentCont c) ""
        match parseBasedLiteral n baseChar digStr line with
        | .error e => .error e
        | .ok bits => .ok (p4, { kind := .litBits bits, line := line })
      else
        .error s!"line {line}: truncated sized literal"
    else
      .ok (p1, { kind := .num n, line := line })
  else
    .ok (p1, { kind := .num n, line := line })

private def lexNumber (chars : Array Char) (pos line : Nat) :
    Except String (Nat × Token) :=
  let (p1, wStr) := scanWhile chars pos (fun c => isDigit c || c == '_') ""
  match parseNatDigits wStr with
  | none => .error s!"line {line}: invalid numeric literal"
  | some n => lexBasedTail chars n p1 line

private def singleCharTok? : Char → Option TokenKind
  | '(' => some .lparen
  | ')' => some .rparen
  | '[' => some .lbrack
  | ']' => some .rbrack
  | '{' => some .lbrace
  | '}' => some .rbrace
  | ',' => some .comma
  | ';' => some .semi
  | ':' => some .colon
  | '.' => some .dot
  | '=' => some .eq
  | '#' => some .hash
  | _ => none

def lexStep (chars : Array Char) (pos line : Nat) :
    Except String (Nat × Nat × Option Token) :=
  if h : pos < chars.size then
    let c := chars[pos]
    if isWs c then
      let line' := if c == '\n' then line + 1 else line
      .ok (pos + 1, line', none)
    else if c == '/' && pos + 1 < chars.size && chars[pos + 1]! == '/' then
      let nxt := skipLineComment chars (pos + 2)
      .ok (nxt, line + 1, none)
    else if c == '/' && pos + 1 < chars.size && chars[pos + 1]! == '*' then
      match skipBlockComment chars (pos + 2) line with
      | .error e => .error e
      | .ok (nxt, line') => .ok (nxt, line', none)
    else if c == '(' && pos + 1 < chars.size && chars[pos + 1]! == '*' then
      .ok (pos + 2, line, some { kind := .attrOpen, line := line })
    else if c == '*' && pos + 1 < chars.size && chars[pos + 1]! == ')' then
      .ok (pos + 2, line, some { kind := .attrClose, line := line })
    else if c == '\\' then
      let (nxt, body) := scanWhile chars (pos + 1) (fun ch => !isWs ch) ""
      if body.isEmpty then .error s!"line {line}: empty escaped identifier"
      else .ok (nxt, line, some { kind := .ident ("\\" ++ body), line := line })
    else if isDigit c then
      match lexNumber chars pos line with
      | .error e => .error e
      | .ok (nxt, tok) => .ok (nxt, line, some tok)
    else if isIdentStart c then
      let (nxt, s) := scanWhile chars (pos + 1) isIdentCont (String.singleton c)
      let k := if isKeyword s then TokenKind.kw s else TokenKind.ident s
      .ok (nxt, line, some { kind := k, line := line })
    else
      match singleCharTok? c with
      | some k => .ok (pos + 1, line, some { kind := k, line := line })
      | none => .error s!"line {line}: unexpected character '{c}'"
  else
    .ok (pos, line, none)

private theorem lexBasedTail_ge (chars : Array Char) (n p1 line nxt : Nat) (tok : Token)
    (h : lexBasedTail chars n p1 line = .ok (nxt, tok)) : p1 ≤ nxt := by
  unfold lexBasedTail at h
  by_cases h1 : p1 < chars.size
  · simp only [h1, ↓reduceDIte] at h
    by_cases hq : (chars[p1] == '\'') = true
    · simp only [hq, ↓reduceIte] at h
      by_cases h3 : skipSignedFlag chars (p1 + 1) < chars.size
      · simp only [h3, ↓reduceDIte] at h
        have hs := skipSignedFlag_ge chars (p1 + 1)
        have hge := scanWhile_ge chars (skipSignedFlag chars (p1 + 1) + 1)
          (fun c => isIdentCont c) ""
        cases hlit : parseBasedLiteral n chars[skipSignedFlag chars (p1 + 1)]
            (scanWhile chars (skipSignedFlag chars (p1 + 1) + 1) (fun c => isIdentCont c) "").2
            line with
        | error e => simp only [hlit, reduceCtorEq] at h
        | ok bits =>
          simp only [hlit, Except.ok.injEq, Prod.mk.injEq] at h
          omega
      · simp only [h3, ↓reduceDIte, reduceCtorEq] at h
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      omega
  · simp only [h1, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at h
    omega

private theorem lexNumber_gt (chars : Array Char) (pos line nxt : Nat) (tok : Token)
    (hpos : pos < chars.size) (hd : isDigit chars[pos])
    (h : lexNumber chars pos line = .ok (nxt, tok)) : pos < nxt := by
  unfold lexNumber at h
  have hgt : pos < (scanWhile chars pos (fun c => isDigit c || c == '_') "").1 :=
    scanWhile_gt chars pos (fun c => isDigit c || c == '_') "" hpos
      (by simp only [hd, Bool.true_or])
  cases hpn : parseNatDigits (scanWhile chars pos (fun c => isDigit c || c == '_') "").2 with
  | none => simp only [hpn, reduceCtorEq] at h
  | some n =>
    simp only [hpn] at h
    have hge := lexBasedTail_ge chars n _ line nxt tok h
    omega

theorem lexStep_gt (chars : Array Char) (pos line nxt line' : Nat)
    (tok? : Option Token) (hpos : pos < chars.size)
    (h : lexStep chars pos line = .ok (nxt, line', tok?)) : pos < nxt := by
  unfold lexStep at h
  simp only [hpos, ↓reduceDIte] at h
  by_cases h1 : isWs chars[pos]
  · simp only [h1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (chars[pos] == '/' && pos + 1 < chars.size && chars[pos + 1]! == '/') = true
  · simp only [h2, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    have := skipLineComment_ge chars (pos + 2); omega
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (chars[pos] == '/' && pos + 1 < chars.size && chars[pos + 1]! == '*') = true
  · simp only [h3, ↓reduceIte] at h
    cases hbc : skipBlockComment chars (pos + 2) line with
    | error e => simp only [hbc, reduceCtorEq] at h
    | ok pair =>
      simp only [hbc, Except.ok.injEq, Prod.mk.injEq] at h
      have := skipBlockComment_gt chars (pos + 2) line pair.1 pair.2 hbc; omega
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (chars[pos] == '(' && pos + 1 < chars.size && chars[pos + 1]! == '*') = true
  · simp only [h4, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; omega
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : (chars[pos] == '*' && pos + 1 < chars.size && chars[pos + 1]! == ')') = true
  · simp only [h5, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; omega
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (chars[pos] == '\\') = true
  · simp only [h6, ↓reduceIte] at h
    have hge := scanWhile_ge chars (pos + 1) (fun ch => !isWs ch) ""
    by_cases he : (scanWhile chars (pos + 1) (fun ch => !isWs ch) "").2.isEmpty = true
    · simp only [he, ↓reduceIte, reduceCtorEq] at h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; omega
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h7 : isDigit chars[pos]
  · simp only [h7, ↓reduceIte] at h
    cases hln : lexNumber chars pos line with
    | error e => simp only [hln, reduceCtorEq] at h
    | ok pair =>
      simp only [hln, Except.ok.injEq, Prod.mk.injEq] at h
      have := lexNumber_gt chars pos line pair.1 pair.2 hpos h7 hln; omega
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h8 : isIdentStart chars[pos]
  · simp only [h8, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    have hge := scanWhile_ge chars (pos + 1) isIdentCont (String.singleton chars[pos])
    omega
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
  cases htok : singleCharTok? chars[pos] with
  | none => simp only [htok, reduceCtorEq] at h
  | some k => simp only [htok, Except.ok.injEq, Prod.mk.injEq] at h; omega

private def lexLoop (chars : Array Char) (pos line : Nat) (acc : Array Token) :
    Except String (Array Token) :=
  if h : pos < chars.size then
    match hStep : lexStep chars pos line with
    | .error e => .error e
    | .ok (nxt, line', tok?) =>
      let acc' := match tok? with | some t => acc.push t | none => acc
      have _ : pos < nxt := lexStep_gt chars pos line nxt line' tok? h hStep
      lexLoop chars nxt line' acc'
  else
    .ok acc
termination_by chars.size - pos

end Detail

/-- Tokenize a structural Verilog source string into an array of tokens. -/
def tokenize (src : String) : Except String (Array Token) :=
  let chars := src.foldl (fun acc c => acc.push c) (Array.mkEmpty src.utf8ByteSize)
  Detail.lexLoop chars 0 1 #[]

/-! ## 2. Fuel-Bounded Parser -/

namespace Detail

@[expose] public section

structure PState where
  toks : Array Token
  idx : Nat

end

deriving instance Inhabited for PState

@[expose] def PState.peek? (st : PState) : Option Token :=
  st.toks[st.idx]?

def PState.line (st : PState) : Nat :=
  match st.peek? with
  | some t => t.line
  | none =>
    match st.toks.back? with
    | some t => t.line
    | none => 1

@[expose] def PState.advance (st : PState) : PState :=
  { st with idx := st.idx + 1 }

@[expose] def expectKind (st : PState) (want : TokenKind) (msg : String) :
    Except String PState :=
  match st.peek? with
  | some t =>
    if t.kind == want then .ok st.advance
    else .error s!"line {t.line}: expected {msg}, got {t.kind.describe}"
  | none => .error s!"line {st.line}: expected {msg}, got EOF"

@[expose] def expectIdent (st : PState) (msg : String) :
    Except String (String × PState) :=
  match st.peek? with
  | some { kind := .ident s, .. } => .ok (s, st.advance)
  | some t => .error s!"line {t.line}: expected {msg}, got {t.kind.describe}"
  | none => .error s!"line {st.line}: expected {msg}, got EOF"

def expectNat (st : PState) (msg : String) :
    Except String (Nat × PState) :=
  match st.peek? with
  | some { kind := .num n, .. } => .ok (n, st.advance)
  | some t => .error s!"line {t.line}: expected {msg}, got {t.kind.describe}"
  | none => .error s!"line {st.line}: expected {msg}, got EOF"

def skipAttrBody (fuel : Nat) (s : PState) (bb : Bool) :
    Except String (Bool × PState) :=
  match fuel with
  | 0 => .error s!"line {s.line}: unterminated attribute `(* ... *)`"
  | fuel + 1 =>
    match s.peek? with
    | none => .error s!"line {s.line}: unterminated attribute `(* ... *)`"
    | some { kind := .attrClose, .. } => .ok (bb, s.advance)
    | some { kind := .ident id, .. } =>
      skipAttrBody fuel s.advance (bb || id == "blackbox")
    | some _ => skipAttrBody fuel s.advance bb

@[expose] def skipAttributesAux (fuel : Nat) (st : PState) (isBb : Bool) :
    Except String (Bool × PState) :=
  match fuel with
  | 0 => .error s!"line {st.line}: parser fuel exhausted in attribute"
  | fuel + 1 =>
    match st.peek? with
    | some { kind := .attrOpen, .. } => do
      let (bb', st') ← skipAttrBody (fuel + 1) st.advance isBb
      skipAttributesAux fuel st' bb'
    | _ => .ok (isBb, st)

def parseOptionalRange (st : PState) : Except String (Option BitRange × PState) :=
  match st.peek? with
  | some { kind := .lbrack, .. } => do
    let (msb, st1) ← expectNat st.advance "range MSB"
    let st2 ← expectKind st1 .colon "`:` in bit range"
    let (lsb, st3) ← expectNat st2 "range LSB"
    let st4 ← expectKind st3 .rbrack "`]` in bit range"
    .ok (some { msb := msb, lsb := lsb }, st4)
  | _ => .ok (none, st)

def parsePortDir? (k : TokenKind) : Option PortDir :=
  match k with
  | .kw "input" => some .input
  | .kw "output" => some .output
  | .kw "inout" => some .inout
  | _ => none

mutual
def parseExprFuel (fuel : Nat) (st : PState) : Except String (Expr × PState) :=
  match fuel with
  | 0 => .error s!"line {st.line}: parser fuel exhausted in expression"
  | fuel + 1 =>
    match st.peek? with
    | some { kind := .litBits bits, .. } => .ok (.const bits, st.advance)
    | some { kind := .num n, line := ln } =>
      if n == 0 then .ok (.const [false], st.advance)
      else if n == 1 then .ok (.const [true], st.advance)
      else .error s!"line {ln}: unsized integer {n} in netlist expression"
    | some { kind := .lbrace, .. } => parseConcatFuel fuel st.advance []
    | some { kind := .ident name, .. } =>
      let st1 := st.advance
      match st1.peek? with
      | some { kind := .lbrack, .. } => do
        let (idx1, st2) ← expectNat st1.advance "bit index"
        match st2.peek? with
        | some { kind := .colon, .. } => do
          let (idx2, st3) ← expectNat st2.advance "part-select LSB"
          let st4 ← expectKind st3 .rbrack "`]`"
          .ok (.partSelect name idx1 idx2, st4)
        | _ => do
          let st3 ← expectKind st2 .rbrack "`]`"
          .ok (.bitSelect name idx1, st3)
      | _ => .ok (.ident name, st1)
    | some t => .error s!"line {t.line}: unexpected token {t.kind.describe} in expression"
    | none => .error s!"line {st.line}: unexpected EOF in expression"

def parseConcatFuel (fuel : Nat) (st : PState) (acc : List Expr) :
    Except String (Expr × PState) :=
  match fuel with
  | 0 => .error s!"line {st.line}: parser fuel exhausted in concatenation"
  | fuel + 1 => do
    let (e, cur1) ← parseExprFuel fuel st
    let acc' := e :: acc
    match cur1.peek? with
    | some { kind := .comma, .. } => parseConcatFuel fuel cur1.advance acc'
    | some { kind := .rbrace, .. } => .ok (.concat acc'.reverse, cur1.advance)
    | some t => .error s!"line {t.line}: expected `,` or `}}` in concatenation"
    | none => .error s!"line {cur1.line}: unexpected EOF in concatenation"
end

def parseHeaderPortsLoop :
    Nat → PState → Option PortDir → Option BitRange → Array String → Array NetDecl →
      Except String (List String × List NetDecl × PState)
  | 0, cur, _, _, _, _ =>
    .error s!"line {cur.line}: parser fuel exhausted in module header"
  | r + 1, cur, curDir, curRange, ports, decls =>
    match cur.peek? with
    | none => .error s!"line {cur.line}: unexpected EOF in module port list"
    | some t => do
      let (curDir', curRange', ports', decls', cur') ←
        match parsePortDir? t.kind with
        | some dir => do
          let st1 := match cur.advance.peek? with
            | some { kind := .kw "wire", .. }
            | some { kind := .kw "reg", .. } => cur.advance.advance
            | _ => cur.advance
          let (rng, st2) ← parseOptionalRange st1
          let (pName, st3) ← expectIdent st2 "port name"
          .ok (some dir, rng, ports.push pName,
            decls.push { dir := some dir, range := rng, name := pName }, st3)
        | none =>
          match t.kind with
          | .ident pName =>
            let decls' :=
              if curDir.isSome then
                decls.push { dir := curDir, range := curRange, name := pName }
              else decls
            .ok (curDir, curRange, ports.push pName, decls', cur.advance)
          | _ => .error s!"line {t.line}: expected port name in header"
      match cur'.peek? with
      | some { kind := .comma, .. } =>
        parseHeaderPortsLoop r cur'.advance curDir' curRange' ports' decls'
      | some { kind := .rparen, .. } => do
        let endSt ← expectKind cur'.advance .semi "`;` after module port list"
        .ok (ports'.toList, decls'.toList, endSt)
      | some tok => .error s!"line {tok.line}: expected `,` or `)` in module header"
      | none => .error s!"line {cur'.line}: unexpected EOF after port name"

def parseModuleHeaderPorts (fuel : Nat) (st : PState) :
    Except String (List String × List NetDecl × PState) := do
  match st.peek? with
  | some { kind := .semi, .. } => .ok ([], [], st.advance)
  | some { kind := .lparen, .. } =>
    let st0 := st.advance
    match st0.peek? with
    | some { kind := .rparen, .. } =>
      let st1 ← expectKind st0.advance .semi "`;` after module port list"
      .ok ([], [], st1)
    | _ => parseHeaderPortsLoop fuel st0 none none #[] #[]
  | some t => .error s!"line {t.line}: expected `(` or `;` after module name"
  | none => .error s!"line {st.line}: unexpected EOF in module header"

def parseDeclIdsLoop (dir : Option PortDir) (rng : Option BitRange) :
    Nat → PState → Array NetDecl → Except String (List NetDecl × PState)
  | 0, cur, _ => .error s!"line {cur.line}: parser fuel exhausted in net declaration"
  | r + 1, cur, decls => do
    let (nm, cur1) ← expectIdent cur "net identifier"
    let decls' := decls.push { dir := dir, range := rng, name := nm }
    match cur1.peek? with
    | some { kind := .comma, .. } => parseDeclIdsLoop dir rng r cur1.advance decls'
    | some { kind := .semi, .. } => .ok (decls'.toList, cur1.advance)
    | some t => .error s!"line {t.line}: expected `,` or `;` in declaration"
    | none => .error s!"line {cur1.line}: unexpected EOF in declaration"

def parseDeclStmt (fuel : Nat) (st : PState) (dir : Option PortDir) :
    Except String (List NetDecl × PState) := do
  let st0 :=
    if dir.isSome then
      match st.advance.peek? with
      | some { kind := .kw "wire", .. }
      | some { kind := .kw "reg", .. } => st.advance.advance
      | _ => st.advance
    else st.advance
  let (rng, st1) ← parseOptionalRange st0
  parseDeclIdsLoop dir rng fuel st1 #[]

def parsePortConnsLoop :
    Nat → PState → Array PortConn → Except String (List PortConn × PState)
  | 0, cur, _ => .error s!"line {cur.line}: parser fuel exhausted in port connections"
  | r + 1, cur, conns => do
    let cur1 ← expectKind cur .dot "`.` for named port connection"
    let (pName, cur2) ← expectIdent cur1 "port name"
    let cur3 ← expectKind cur2 .lparen "`(` after port name"
    let (expr?, cur4) ←
      match cur3.peek? with
      | some { kind := .rparen, .. } => .ok (none, cur3.advance)
      | _ => do
        let (e, curE) ← parseExprFuel r cur3
        let curC ← expectKind curE .rparen "`)` after port expression"
        .ok (some e, curC)
    let conns' := conns.push { port := pName, expr := expr? }
    match cur4.peek? with
    | some { kind := .comma, .. } => parsePortConnsLoop r cur4.advance conns'
    | some { kind := .rparen, .. } => .ok (conns'.toList, cur4.advance)
    | some t => .error s!"line {t.line}: expected `,` or `)` in port map"
    | none => .error s!"line {cur4.line}: unexpected EOF in port map"

def parsePortConns (fuel : Nat) (st : PState) :
    Except String (List PortConn × PState) := do
  let st0 ← expectKind st .lparen "`(` in cell instantiation"
  match st0.peek? with
  | some { kind := .rparen, .. } => .ok ([], st0.advance)
  | _ => parsePortConnsLoop fuel st0 #[]

@[expose] def parseModuleBodyLoop (m : NetlistModule) :
    Nat → PState → Array NetDecl → Array AssignStmt → Array CellInst →
      Except String (NetlistModule × PState)
  | 0, cur, _, _, _ => .error s!"line {cur.line}: parser fuel exhausted in module body"
  | r + 1, cur, decls, assigns, insts => do
    let (_, cur0) ← skipAttributesAux r cur false
    match cur0.peek? with
    | none => .error s!"line {cur0.line}: unexpected EOF before `endmodule`"
    | some { kind := .kw "endmodule", .. } =>
      .ok ({ m with decls := decls.toList, assigns := assigns.toList, insts := insts.toList },
        cur0.advance)
    | some { kind := .semi, .. } =>
      parseModuleBodyLoop m r cur0.advance decls assigns insts
    | some { kind := .kw "input", .. } =>
      let (ds, cur1) ← parseDeclStmt r cur0 (some .input)
      parseModuleBodyLoop m r cur1 (ds.foldl Array.push decls) assigns insts
    | some { kind := .kw "output", .. } =>
      let (ds, cur1) ← parseDeclStmt r cur0 (some .output)
      parseModuleBodyLoop m r cur1 (ds.foldl Array.push decls) assigns insts
    | some { kind := .kw "inout", .. } =>
      let (ds, cur1) ← parseDeclStmt r cur0 (some .inout)
      parseModuleBodyLoop m r cur1 (ds.foldl Array.push decls) assigns insts
    | some { kind := .kw "wire", .. } =>
      let (ds, cur1) ← parseDeclStmt r cur0 none
      parseModuleBodyLoop m r cur1 (ds.foldl Array.push decls) assigns insts
    | some { kind := .kw "assign", .. } =>
      let (lhs, cur1) ← parseExprFuel r cur0.advance
      let cur2 ← expectKind cur1 .eq "`=` in assign statement"
      let (rhs, cur3) ← parseExprFuel r cur2
      let cur4 ← expectKind cur3 .semi "`;` after assign statement"
      parseModuleBodyLoop m r cur4 decls (assigns.push { lhs := lhs, rhs := rhs }) insts
    | some { kind := .kw "parameter", line := ln }
    | some { kind := .kw "localparam", line := ln }
    | some { kind := .kw "defparam", line := ln } =>
      .error s!"line {ln}: parameterized modules/instances are not supported"
    | some { kind := .ident cellTy, .. } =>
      let stCell := cur0.advance
      match stCell.peek? with
      | some { kind := .hash, line := ln } =>
        .error s!"line {ln}: parameterized instances (#(...)) are not supported"
      | _ => pure ()
      let (instName, cur1) ← expectIdent stCell "instance name"
      let (conns, cur2) ← parsePortConns r cur1
      let cur3 ← expectKind cur2 .semi "`;` after cell instantiation"
      let inst : CellInst := { cellType := cellTy, instName := instName, conns := conns }
      parseModuleBodyLoop m r cur3 decls assigns (insts.push inst)
    | some t =>
      .error s!"line {t.line}: unexpected token {t.kind.describe} in module `{m.name}`"

@[expose] def parseModuleBody (fuel : Nat) (st : PState) (m : NetlistModule) :
    Except String (NetlistModule × PState) :=
  parseModuleBodyLoop m fuel st m.decls.toArray m.assigns.toArray m.insts.toArray

@[expose] def parseOneModule (fuel : Nat) (st : PState) :
    Except String (NetlistModule × PState) := do
  let (isBb, st0) ← skipAttributesAux fuel st false
  let st1 ← expectKind st0 (.kw "module") "`module`"
  let (modName, st2) ← expectIdent st1 "module name"
  match st2.peek? with
  | some { kind := .hash, line := ln } =>
    .error s!"line {ln}: parameterized modules (#(...)) are not supported"
  | _ => pure ()
  let (ports, hdrDecls, st4) ← parseModuleHeaderPorts fuel st2
  let initMod : NetlistModule :=
    { name := modName, ports := ports, decls := hdrDecls, isBlackbox := isBb }
  parseModuleBody fuel st4 initMod

private def parseModulesLoop (modFuel : Nat) :
    Nat → PState → Array NetlistModule → Except String (List NetlistModule)
  | 0, st, mods =>
    if st.idx < st.toks.size then
      .error s!"line {st.line}: parser fuel exhausted"
    else
      .ok mods.toList
  | r + 1, st, mods =>
    if st.idx < st.toks.size then do
      let (m, st') ← parseOneModule modFuel st
      parseModulesLoop modFuel r st' (mods.push m)
    else
      .ok mods.toList

end Detail

/-- Parse a structural Verilog source string containing one or more modules. -/
def parseDesign (src : String) : Except String VerilogDesign := do
  let toks ← tokenize src
  let fuel := toks.size * 2 + 16
  let mods ← Detail.parseModulesLoop fuel fuel { toks := toks, idx := 0 } #[]
  .ok { modules := mods }

/-- Parse a single structural Verilog module (returning an error if zero or multiple). -/
def parseModule (src : String) : Except String NetlistModule := do
  let d ← parseDesign src
  match d.modules with
  | [m] => .ok m
  | [] => .error "expected a Verilog module, found none"
  | _ => .error s!"expected a single Verilog module, found {d.modules.length}"

end

end LeanQbe.T.Examples.Cec.Netlist
