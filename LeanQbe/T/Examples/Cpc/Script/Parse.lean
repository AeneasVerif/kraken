/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Script.Ast

/-!
# Linear-Time S-Expression Lexer & Total Recursive-Descent Parser (`Cpc.Script.Parse`)

Fast, total (`0` `partial`, `0` `unsafe`, `<= std3`) parser for SMT-LIB 2.6 (`.smt2`) and
cvc5 Eunoia/CPC (`.cpc`) scripts:
1. `tokenizeBytes`: single-pass `O(n)` `ByteArray` lexer with line/column tracking, UTF-8
   `;` comments, SMT-LIB `""`-escaped strings, `|...|` quoted symbols, and bare atoms.
2. `parseSExprsBytes`: iterative explicit-stack `O(n)` S-expression builder (no recursion
   depth limit).
3. `parseScriptBytes` / `parseScript`: total recursive-descent parser into `Cpc.Script.Ast`
   supporting all SMT-LIB 2.6 + Eunoia/CPC commands, `@t` let-sharing, indexed identifiers,
   `#b`/`#x` bit-vectors, arbitrary-precision integers, decimals, rationals, binders
   (including Eunoia `(forall (@list ...) ...)`), and wrapped `(get-proof)` outputs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Script

@[expose] public section

/-! ## 1. Internal Positioned S-Expression -/

/-- Positioned S-expression used internally during parsing for accurate diagnostics. -/
inductive PSExpr where
  | atom (val : String) (quoted : Bool) (pos : SourcePos)
  | str (val : String) (pos : SourcePos)
  | list (items : List PSExpr) (pos : SourcePos)
  deriving Repr, BEq, Inhabited

/-- Source position of a positioned S-expression. -/
def PSExpr.pos : PSExpr → SourcePos
  | .atom _ _ p => p
  | .str _ p => p
  | .list _ p => p

mutual

/-- Strip source positions to obtain a canonical `SExpr`. -/
def PSExpr.toSExpr : PSExpr → SExpr
  | .atom v q _ => .atom v q
  | .str v _ => .str v
  | .list xs _ => .list (PSExpr.toSExprList xs)

/-- Strip source positions across a `List PSExpr`. -/
def PSExpr.toSExprList : List PSExpr → List SExpr
  | [] => []
  | x :: rest => x.toSExpr :: PSExpr.toSExprList rest

end

/-! ## 2. Linear-Time `ByteArray` Tokenizer -/

/-- Advance past a `;`-line comment until `'\n'` (consumed) or EOF. -/
def skipLineComment (bs : ByteArray) (i line col : Nat) : Nat → Nat × Nat × Nat
  | 0 => (i, line, col)
  | fuel + 1 =>
    if h : i < bs.size then
      if bs[i] == 10 then (i + 1, line + 1, 1)
      else skipLineComment bs (i + 1) line (col + 1) fuel
    else (i, line, col)

/-- Scan maximal unquoted atom starting at `i` (where `i` is already past the first byte). -/
def scanAtomEnd (bs : ByteArray) (i line col : Nat) : Nat → Nat × Nat × Nat
  | 0 => (i, line, col)
  | fuel + 1 =>
    if h : i < bs.size then
      if isDelimByte bs[i] then (i, line, col)
      else scanAtomEnd bs (i + 1) line (col + 1) fuel
    else (i, line, col)

/-- Scan an SMT-LIB 2.6 string literal after the opening `'"'`, unescaping `""` to `'"'`. -/
def scanStringLit (bs : ByteArray) (openPos : SourcePos)
    (i line col : Nat) (acc : ByteArray) :
    Nat → Except ParseError (Nat × Nat × Nat × ByteArray)
  | 0 => .error ⟨openPos, "unterminated string literal"⟩
  | fuel + 1 =>
    if h : i < bs.size then
      let b := bs[i]
      if b == 34 then
        if h2 : i + 1 < bs.size then
          if bs[i + 1] == 34 then
            scanStringLit bs openPos (i + 2) line (col + 2) (acc.push 34) fuel
          else
            .ok (i + 1, line, col + 1, acc)
        else
          .ok (i + 1, line, col + 1, acc)
      else
        let nextLine := if b == 10 then line + 1 else line
        let nextCol := if b == 10 then 1 else col + 1
        scanStringLit bs openPos (i + 1) nextLine nextCol (acc.push b) fuel
    else
      .error ⟨openPos, "unterminated string literal"⟩

/-- Scan an SMT-LIB 2.6 quoted symbol `|...|` after the opening `'|'`. -/
def scanQuotedSym (bs : ByteArray) (openPos : SourcePos)
    (i line col : Nat) : Nat → Except ParseError (Nat × Nat × Nat)
  | 0 => .error ⟨openPos, "unterminated quoted symbol"⟩
  | fuel + 1 =>
    if h : i < bs.size then
      let b := bs[i]
      if b == 124 then
        .ok (i + 1, line, col + 1)
      else if b == 92 then
        .error ⟨⟨i, line, col⟩, "backslash '\\' is not permitted inside quoted symbol"⟩
      else
        let nextLine := if b == 10 then line + 1 else line
        let nextCol := if b == 10 then 1 else col + 1
        scanQuotedSym bs openPos (i + 1) nextLine nextCol fuel
    else
      .error ⟨openPos, "unterminated quoted symbol"⟩

/-- Decode UTF-8 bytes or report a `ParseError` at `pos`. -/
def decodeUtf8At (pos : SourcePos) (bs : ByteArray) : Except ParseError String :=
  match String.fromUTF8? bs with
  | some s => .ok s
  | none => .error ⟨pos, "invalid UTF-8 sequence"⟩

/-- Core single-pass tail-recursive `ByteArray` tokenizer loop. -/
def tokenizeLoop (bs : ByteArray) (i line col : Nat)
    (acc : Array Token) : Nat → Except ParseError (Array Token)
  | 0 => .ok acc
  | fuel + 1 =>
    if h : i < bs.size then
      let b := bs[i]
      let pos : SourcePos := ⟨i, line, col⟩
      if b == 10 then
        tokenizeLoop bs (i + 1) (line + 1) 1 acc fuel
      else if isWsByte b then
        tokenizeLoop bs (i + 1) line (col + 1) acc fuel
      else if b == 59 then
        let (ni, nl, nc) := skipLineComment bs (i + 1) line (col + 1) fuel
        tokenizeLoop bs ni nl nc acc fuel
      else if b == 40 then
        tokenizeLoop bs (i + 1) line (col + 1) (acc.push ⟨.lparen, pos⟩) fuel
      else if b == 41 then
        tokenizeLoop bs (i + 1) line (col + 1) (acc.push ⟨.rparen, pos⟩) fuel
      else if b == 34 then
        match scanStringLit bs pos (i + 1) line (col + 1) ByteArray.empty fuel with
        | .error e => .error e
        | .ok (ni, nl, nc, content) =>
          match decodeUtf8At pos content with
          | .error e => .error e
          | .ok s =>
            tokenizeLoop bs ni nl nc (acc.push ⟨.str s, pos⟩) fuel
      else if b == 124 then
        match scanQuotedSym bs pos (i + 1) line (col + 1) fuel with
        | .error e => .error e
        | .ok (ni, nl, nc) =>
          let raw := bs.extract (i + 1) (ni - 1)
          match decodeUtf8At pos raw with
          | .error e => .error e
          | .ok s =>
            tokenizeLoop bs ni nl nc (acc.push ⟨.qsym s, pos⟩) fuel
      else
        let (ni, nl, nc) := scanAtomEnd bs (i + 1) line (col + 1) fuel
        let raw := bs.extract i ni
        match decodeUtf8At pos raw with
        | .error e => .error e
        | .ok s =>
          tokenizeLoop bs ni nl nc (acc.push ⟨.atom s, pos⟩) fuel
    else
      .ok acc

/-- Tokenize raw UTF-8 bytes into an array of positioned tokens in linear time. -/
def tokenizeBytes (bs : ByteArray) : Except ParseError (Array Token) :=
  tokenizeLoop bs 0 1 1 #[] (bs.size + 1)

/-- Tokenize a Lean `String` in linear time. -/
def tokenize (src : String) : Except ParseError (Array Token) :=
  tokenizeBytes src.toUTF8

/-! ## 3. Iterative Stack-Based S-Expression Parser -/

/-- Iterative `O(n)` S-expression builder over `toks` (no call-stack depth limit). -/
def buildPSExprsLoop (toks : Array Token) (i : Nat)
    (stack : List (SourcePos × Array PSExpr)) : Nat → Except ParseError (List PSExpr)
  | 0 => .error ⟨⟨0, 1, 1⟩, "internal parser fuel exhaustion"⟩
  | fuel + 1 =>
    if h : i < toks.size then
      let tok := toks[i]
      match tok.kind with
      | .lparen =>
        buildPSExprsLoop toks (i + 1) ((tok.pos, #[]) :: stack) fuel
      | .rparen =>
        match stack with
        | (openPos, items) :: (parentPos, parentItems) :: rest =>
          let node := PSExpr.list items.toList openPos
          buildPSExprsLoop toks (i + 1) ((parentPos, parentItems.push node) :: rest) fuel
        | _ =>
          .error ⟨tok.pos, "unexpected ')'"⟩
      | .atom v =>
        match stack with
        | (p, cur) :: rest =>
          buildPSExprsLoop toks (i + 1) ((p, cur.push (.atom v false tok.pos)) :: rest) fuel
        | [] => .error ⟨tok.pos, "internal parser stack underflow"⟩
      | .qsym v =>
        match stack with
        | (p, cur) :: rest =>
          buildPSExprsLoop toks (i + 1) ((p, cur.push (.atom v true tok.pos)) :: rest) fuel
        | [] => .error ⟨tok.pos, "internal parser stack underflow"⟩
      | .str v =>
        match stack with
        | (p, cur) :: rest =>
          buildPSExprsLoop toks (i + 1) ((p, cur.push (.str v tok.pos)) :: rest) fuel
        | [] => .error ⟨tok.pos, "internal parser stack underflow"⟩
    else
      match stack with
      | [(_, root)] => .ok root.toList
      | (openPos, _) :: _ :: _ => .error ⟨openPos, "unclosed '('"⟩
      | [] => .ok []

/-- Parse raw UTF-8 bytes into top-level positioned S-expressions. -/
def parsePSExprsBytes (bs : ByteArray) : Except ParseError (List PSExpr) := do
  let toks ← tokenizeBytes bs
  buildPSExprsLoop toks 0 [(⟨0, 1, 1⟩, #[])] (toks.size + 1)

/-- Parse raw UTF-8 bytes into top-level canonical S-expressions. -/
def parseSExprsBytes (bs : ByteArray) : Except ParseError (List SExpr) := do
  let xs ← parsePSExprsBytes bs
  .ok (xs.map PSExpr.toSExpr)

/-- Parse a `String` into top-level canonical S-expressions. -/
def parseSExprs (src : String) : Except ParseError (List SExpr) :=
  parseSExprsBytes src.toUTF8

/-! ## 4. Literal & Atomic Token Parsers -/

/-- Tail-recursive decimal accumulator over `rem` bytes starting at `i`. -/
def parseNatLoop (bs : ByteArray) (i acc : Nat) : Nat → Option Nat
  | 0 => some acc
  | rem + 1 =>
    if h : i < bs.size then
      let b := bs[i]
      if isDigitByte b then
        parseNatLoop bs (i + 1) (acc * 10 + (b - 48).toNat) rem
      else none
    else none

/-- Parse decimal digits in `bs[start ..< stop]` into a `Nat`. Rejects empty slices. -/
def parseNatRange? (bs : ByteArray) (start stop : Nat) : Option Nat :=
  if start >= stop || stop > bs.size then none
  else parseNatLoop bs start 0 (stop - start)

/-- Parse a non-negative SMT-LIB numeral (`0` or `[1-9][0-9]*`). -/
def parseNonNegNat? (s : String) : Option Nat :=
  let bs := s.toUTF8
  if bs.size == 0 then none
  else if bs.size > 1 && bs[0]! == 48 then none
  else parseNatRange? bs 0 bs.size

/-- Parse a hex digit byte into `0..15`. -/
def hexNibble? (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48).toNat
  else if 65 ≤ b && b ≤ 70 then some (b - 55).toNat
  else if 97 ≤ b && b ≤ 102 then some (b - 87).toNat
  else none

/-- Tail-recursive binary accumulator over `rem` bytes starting at `i`. -/
def parseBinLoop (bs : ByteArray) (i acc : Nat) : Nat → Option Nat
  | 0 => some acc
  | rem + 1 =>
    if h : i < bs.size then
      let b := bs[i]
      if b == 48 then parseBinLoop bs (i + 1) (acc * 2) rem
      else if b == 49 then parseBinLoop bs (i + 1) (acc * 2 + 1) rem
      else none
    else none

/-- Parse binary bit-vector digits after `#b`. -/
def parseBinDigits? (bs : ByteArray) (start : Nat) : Option (Nat × Nat) :=
  if start >= bs.size then none
  else (parseBinLoop bs start 0 (bs.size - start)).map fun v => (bs.size - start, v)

/-- Tail-recursive hexadecimal accumulator over `rem` bytes starting at `i`. -/
def parseHexLoop (bs : ByteArray) (i acc : Nat) : Nat → Option Nat
  | 0 => some acc
  | rem + 1 =>
    if h : i < bs.size then
      match hexNibble? bs[i] with
      | some d => parseHexLoop bs (i + 1) (acc * 16 + d) rem
      | none => none
    else none

/-- Parse hexadecimal bit-vector digits after `#x`. -/
def parseHexDigits? (bs : ByteArray) (start : Nat) : Option (Nat × Nat) :=
  if start >= bs.size then none
  else (parseHexLoop bs start 0 (bs.size - start)).map fun v => (bs.size - start, v)

/-- Scan maximal ASCII digit prefix starting at `start`. -/
def scanDigitsEnd (bs : ByteArray) (start : Nat) : Nat :=
  if start >= bs.size then start
  else scanDigitsFrom bs start (bs.size - start)

/-- Classify an unquoted atom token as a typed literal (`some`), a literal syntax error
(`some (.error ...)`), or a non-literal symbol (`none`). -/
def parseLitAtom? (s : String) : Option (Except String Lit) :=
  let bs := s.toUTF8
  if bs.size == 0 then none
  else
    let b0 := bs[0]!
    if b0 == 35 then
      -- `#b...` or `#x...` bit-vector literal
      if bs.size >= 2 && bs[1]! == 98 then
        match parseBinDigits? bs 2 with
        | some (w, v) => some (.ok (.bvBin w v))
        | none => some (.error s!"invalid binary bit-vector literal '{s}'")
      else if bs.size >= 2 && bs[1]! == 120 then
        match parseHexDigits? bs 2 with
        | some (n, v) => some (.ok (.bvHex n v))
        | none => some (.error s!"invalid hex bit-vector literal '{s}'")
      else
        some (.error s!"unsupported '#' literal '{s}'")
    else if isDigitByte b0 || (b0 == 45 && bs.size >= 2 && isDigitByte bs[1]!) then
      let neg := b0 == 45
      let dStart := if neg then 1 else 0
      let dEnd := scanDigitsEnd bs dStart
      let intLen := dEnd - dStart
      let hasLeadingZero := intLen > 1 && bs[dStart]! == 48
      if dEnd == bs.size then
        if hasLeadingZero then
          some (.error s!"leading zero in numeral '{s}'")
        else
          match parseNatRange? bs dStart dEnd with
          | some n =>
            let z : Int := if neg then -Int.ofNat n else Int.ofNat n
            some (.ok (.int z))
          | none => some (.error s!"invalid integer literal '{s}'")
      else
        let sep := bs[dEnd]!
        if sep == 46 && allDigitsRange bs (dEnd + 1) bs.size then
          if hasLeadingZero then
            some (.error s!"leading zero in decimal '{s}'")
          else
            match parseNatRange? bs dStart dEnd,
                  String.fromUTF8? (bs.extract (dEnd + 1) bs.size) with
            | some n, some frac => some (.ok (.dec neg n frac))
            | _, _ => some (.error s!"invalid decimal literal '{s}'")
        else if sep == 47 && allDigitsRange bs (dEnd + 1) bs.size then
          let denStart := dEnd + 1
          let denLeadingZero := bs.size - denStart > 1 && bs[denStart]! == 48
          if hasLeadingZero then
            some (.error s!"leading zero in rational numerator '{s}'")
          else if denLeadingZero then
            some (.error s!"leading zero in rational denominator '{s}'")
          else
            match parseNatRange? bs dStart dEnd, parseNatRange? bs denStart bs.size with
            | some num, some den =>
              if den == 0 then
                some (.error s!"zero denominator in rational literal '{s}'")
              else
                let z : Int := if neg then -Int.ofNat num else Int.ofNat num
                some (.ok (.rat z den))
            | _, _ => some (.error s!"invalid rational literal '{s}'")
        else if neg then
          -- Starts with `-` followed by non-numeric tail (e.g., `-1a`): valid SMT-LIB symbol.
          none
        else
          some (.error s!"invalid numeric token '{s}'")
    else
      none

/-! ## 5. Identifiers, Keywords, Attributes, and Sorts -/

/-- Parse an SMT-LIB symbol (quoted or valid simple symbol). -/
def parseSym (e : PSExpr) : Except ParseError String :=
  match e with
  | .atom s true _ => .ok s
  | .atom s false pos =>
    if isSimpleSymbol s then .ok s
    else .error ⟨pos, s!"expected symbol, got '{s}'"⟩
  | _ => .error ⟨e.pos, "expected symbol"⟩

/-- True if `e` is an unquoted keyword `:name`. -/
def isKeywordExpr : PSExpr → Bool
  | .atom s false _ =>
    let bs := s.toUTF8
    bs.size > 1 && bs[0]! == 58
  | _ => false

/-- Parse an unquoted keyword `:name` and return `name` (without leading `':'`). -/
def parseKeyword (e : PSExpr) : Except ParseError String :=
  match e with
  | .atom s false pos =>
    let bs := s.toUTF8
    if bs.size >= 2 && bs[0]! == 58 then
      match String.fromUTF8? (bs.extract 1 bs.size) with
      | some kw => .ok kw
      | none => .error ⟨pos, "invalid UTF-8 in keyword"⟩
    else
      .error ⟨pos, s!"expected keyword starting with ':', got '{s}'"⟩
  | _ => .error ⟨e.pos, "expected keyword"⟩

/-- Parse a non-negative integer numeral. -/
def parseNatExpr (e : PSExpr) : Except ParseError Nat :=
  match e with
  | .atom s false pos =>
    match parseNonNegNat? s with
    | some n => .ok n
    | none => .error ⟨pos, s!"expected non-negative numeral, got '{s}'"⟩
  | _ => .error ⟨e.pos, "expected non-negative numeral"⟩

/-- Parse a string literal. -/
def parseStrExpr (e : PSExpr) : Except ParseError String :=
  match e with
  | .str s _ => .ok s
  | _ => .error ⟨e.pos, "expected string literal"⟩

/-- Parse an indexed identifier index (numeral or symbol). -/
def parseIndex (e : PSExpr) : Except ParseError Index :=
  match e with
  | .atom s false _ =>
    match parseNonNegNat? s with
    | some n => .ok (.num n)
    | none => Index.sym <$> parseSym e
  | _ => Index.sym <$> parseSym e

/-- Parse an SMT-LIB 2.6 identifier (`foo` or `(_ op idx1 ...)`). -/
def parseIdent (e : PSExpr) : Except ParseError Ident :=
  match e with
  | .list (.atom "_" false _ :: nameE :: idxEs) pos => do
    if idxEs.isEmpty then
      throw ⟨pos, "indexed identifier requires at least one index"⟩
    let name ← parseSym nameE
    let idxs ← idxEs.mapM parseIndex
    .ok (.indexed name idxs)
  | .list (.atom "_" false _ :: _) pos =>
    .error ⟨pos, "malformed indexed identifier '(_ ...)'"⟩
  | _ => Ident.simple <$> parseSym e

/-- Structural helper for `parseAttrs`. -/
def parseAttrsLoop : Nat → List PSExpr → Except ParseError (List Attr)
  | 0, _ => .ok []
  | _ + 1, [] => .ok []
  | fuel + 1, e :: rest => do
    let kw ← parseKeyword e
    match rest with
    | [] => .ok [⟨kw, none⟩]
    | next :: rest2 =>
      if isKeywordExpr next then
        let tail ← parseAttrsLoop fuel (next :: rest2)
        .ok (⟨kw, none⟩ :: tail)
      else
        let tail ← parseAttrsLoop fuel rest2
        .ok (⟨kw, some next.toSExpr⟩ :: tail)

/-- Parse a sequence of `:kw [val]` attributes (used in `!` term annotations and Eunoia vars). -/
def parseAttrs (es : List PSExpr) : Except ParseError (List Attr) :=
  parseAttrsLoop (es.length + 1) es

mutual

/-- Parse an SMT-LIB 2.6 + Eunoia sort expression. -/
def parseSmtSort (e : PSExpr) : Except ParseError SmtSort :=
  match e with
  | .list (.atom "_" false _ :: _) _ =>
    SmtSort.id <$> parseIdent e
  | .list (headE :: argEs) pos => do
    if argEs.isEmpty then
      throw ⟨pos, "sort application requires at least one argument"⟩
    let head ← parseIdent headE
    let args ← parseSmtSortList argEs
    .ok (.app head args)
  | .list [] pos =>
    .error ⟨pos, "empty list is not a valid sort"⟩
  | _ =>
    SmtSort.id <$> parseIdent e

/-- Parse a list of sort expressions. -/
def parseSmtSortList (es : List PSExpr) : Except ParseError (List SmtSort) :=
  match es with
  | [] => .ok []
  | e :: rest => do
    let s ← parseSmtSort e
    let ss ← parseSmtSortList rest
    .ok (s :: ss)

end

/-- Parse a qualified identifier (`id` or `(as id Sort)`). -/
def parseQualIdent (e : PSExpr) : Except ParseError QualIdent :=
  match e with
  | .list [.atom "as" false _, idE, sortE] _ => do
    let id ← parseIdent idE
    let sort ← parseSmtSort sortE
    .ok (.as id sort)
  | .list (.atom "as" false _ :: _) pos =>
    .error ⟨pos, "malformed qualified identifier '(as id sort)'"⟩
  | _ => QualIdent.id <$> parseIdent e

/-- Parse a sorted variable `(x S [:attr ...])`. -/
def parseSortedVar (e : PSExpr) : Except ParseError SortedVar :=
  match e with
  | .list (nameE :: sortE :: attrEs) _ => do
    let name ← parseSym nameE
    let sort ← parseSmtSort sortE
    let attrs ← parseAttrs attrEs
    .ok ⟨name, sort, attrs⟩
  | _ => .error ⟨e.pos, "expected sorted variable '(name sort)'"⟩

/-- Parse a list of sorted variables `((x1 S1) ...)`. -/
def parseSortedVars (e : PSExpr) : Except ParseError (List SortedVar) :=
  match e with
  | .list items _ => items.mapM parseSortedVar
  | _ => .error ⟨e.pos, "expected sorted variable list"⟩

/-- Parse a `match` pattern (`x` or `(ctor x1 ...)`). -/
def parsePattern (e : PSExpr) : Except ParseError Pattern :=
  match e with
  | .list (ctorE :: argEs) _ => do
    let c ← parseSym ctorE
    let args ← argEs.mapM parseSym
    .ok (.ctor c args)
  | .list [] pos => .error ⟨pos, "empty match pattern"⟩
  | _ => Pattern.var <$> parseSym e

/-! ## 6. Total Recursive-Descent Term Parser -/

/-- True if `e` is a `PSExpr.list`. -/
def isListPSExpr : PSExpr → Bool
  | .list _ _ => true
  | _ => false

/-- True if `e` has the shape of a standard SMT-LIB sorted-variable list `((x S) ...)` or `()`. -/
def isSortedVarListPSExpr : PSExpr → Bool
  | .list vs _ => vs.all isListPSExpr
  | _ => false

/-- True if `e` can be the `QualIdent` head of a standard `Term.app`. -/
def isQualIdentHead : PSExpr → Bool
  | .atom _ _ _ => true
  | .list (.atom "_" false _ :: _) _ => true
  | .list (.atom "as" false _ :: _) _ => true
  | _ => false

mutual

/-- Parse an SMT-LIB 2.6 + Eunoia/CPC term expression. -/
def parseTerm (e : PSExpr) : Except ParseError Term :=
  match e with
  | .str s _ => .ok (.lit (.str s))
  | .atom s true _ => .ok (.qid (.id (.simple s)))
  | .atom s false pos =>
    match parseLitAtom? s with
    | some (.ok lit) => .ok (.lit lit)
    | some (.error msg) => .error ⟨pos, msg⟩
    | none =>
      if isSimpleSymbol s then .ok (.qid (.id (.simple s)))
      else .error ⟨pos, s!"invalid term atom '{s}'"⟩
  | .list [] pos => .error ⟨pos, "empty list is not a valid term"⟩
  | .list (.atom "_" false _ :: _) _ =>
    Term.qid <$> parseQualIdent e
  | .list (.atom "as" false _ :: _) _ =>
    Term.qid <$> parseQualIdent e
  | .list [.atom "let" false _, .list bindEs _, bodyE] _ => do
    let binds ← parseBindings bindEs
    let body ← parseTerm bodyE
    .ok (.letE binds body)
  | .list (.atom "let" false _ :: _) pos =>
    .error ⟨pos, "malformed 'let' expression: expected '(let ((x t) ...) body)'"⟩
  | .list [.atom "forall" false _, varsE, bodyE] _ => do
    let body ← parseTerm bodyE
    if isSortedVarListPSExpr varsE then
      let svs ← parseSortedVars varsE
      .ok (.forallE svs body)
    else
      let vt ← parseTerm varsE
      .ok (.binderTerm .forallK vt body)
  | .list (.atom "forall" false _ :: _) pos =>
    .error ⟨pos, "malformed 'forall' expression"⟩
  | .list [.atom "exists" false _, varsE, bodyE] _ => do
    let body ← parseTerm bodyE
    if isSortedVarListPSExpr varsE then
      let svs ← parseSortedVars varsE
      .ok (.existsE svs body)
    else
      let vt ← parseTerm varsE
      .ok (.binderTerm .existsK vt body)
  | .list (.atom "exists" false _ :: _) pos =>
    .error ⟨pos, "malformed 'exists' expression"⟩
  | .list [.atom "lambda" false _, varsE, bodyE] _ => do
    let body ← parseTerm bodyE
    if isSortedVarListPSExpr varsE then
      let svs ← parseSortedVars varsE
      .ok (.lambdaE svs body)
    else
      let vt ← parseTerm varsE
      .ok (.binderTerm .lambdaK vt body)
  | .list (.atom "lambda" false _ :: _) pos =>
    .error ⟨pos, "malformed 'lambda' expression"⟩
  | .list (.atom "!" false _ :: bodyE :: attrEs) pos => do
    if attrEs.isEmpty then
      throw ⟨pos, "annotated term '(! ...)' requires at least one attribute"⟩
    let body ← parseTerm bodyE
    let attrs ← parseAttrs attrEs
    .ok (.annot body attrs)
  | .list (.atom "!" false _ :: _) pos =>
    .error ⟨pos, "malformed annotated term '(! ...)'"⟩
  | .list [.atom "match" false _, scrutE, .list caseEs _] pos => do
    if caseEs.isEmpty then
      throw ⟨pos, "'match' requires at least one case"⟩
    let scrut ← parseTerm scrutE
    let cases ← parseMatchCases caseEs
    .ok (.matchE scrut cases)
  | .list (.atom "match" false _ :: _) pos =>
    .error ⟨pos, "malformed 'match' expression"⟩
  | .list (headE :: argEs) pos => do
    if argEs.isEmpty then
      throw ⟨pos, "application requires at least one argument"⟩
    let args ← parseTermList argEs
    if isQualIdentHead headE then
      let fn ← parseQualIdent headE
      .ok (.app fn args)
    else
      let fn ← parseTerm headE
      .ok (.hoApp fn args)

/-- Parse a list of term expressions. -/
def parseTermList (es : List PSExpr) : Except ParseError (List Term) :=
  match es with
  | [] => .ok []
  | e :: rest => do
    let t ← parseTerm e
    let ts ← parseTermList rest
    .ok (t :: ts)

/-- Parse `let` bindings `((x1 t1) ...)`. -/
def parseBindings (es : List PSExpr) : Except ParseError (List (String × Term)) :=
  match es with
  | [] => .ok []
  | .list [nameE, valE] _ :: rest => do
    let nm ← parseSym nameE
    let val ← parseTerm valE
    let tail ← parseBindings rest
    .ok ((nm, val) :: tail)
  | e :: _ =>
    .error ⟨e.pos, "expected let binding '(sym term)'"⟩

/-- Parse `match` cases `((pat body) ...)`. -/
def parseMatchCases (es : List PSExpr) : Except ParseError (List (Pattern × Term)) :=
  match es with
  | [] => .ok []
  | .list [patE, bodyE] _ :: rest => do
    let pat ← parsePattern patE
    let body ← parseTerm bodyE
    let tail ← parseMatchCases rest
    .ok ((pat, body) :: tail)
  | e :: _ =>
    .error ⟨e.pos, "expected match case '(pattern term)'"⟩

end

/-! ## 7. Command & Script Parsers -/

/-- Parse keyword clauses of a CPC `(step ...)` or `(step-pop ...)` command. -/
def parseStepClauses (pos : SourcePos) (es : List PSExpr)
    (rule? : Option String) (prems? : Option (List String)) (args? : Option (List Term)) :
    Except ParseError (String × Option (List String) × Option (List Term)) :=
  match es with
  | [] =>
    match rule? with
    | some r => .ok (r, prems?, args?)
    | none => .error ⟨pos, "step missing required ':rule' clause"⟩
  | kwE :: valE :: rest => do
    let kw ← parseKeyword kwE
    if kw == "rule" then
      if rule?.isSome then throw ⟨kwE.pos, "duplicate ':rule' clause"⟩
      let r ← parseSym valE
      parseStepClauses pos rest (some r) prems? args?
    else if kw == "premises" then
      if prems?.isSome then throw ⟨kwE.pos, "duplicate ':premises' clause"⟩
      match valE with
      | .list ps _ =>
        let names ← ps.mapM parseSym
        parseStepClauses pos rest rule? (some names) args?
      | _ => throw ⟨valE.pos, "':premises' expects a list of step names"⟩
    else if kw == "args" then
      if args?.isSome then throw ⟨kwE.pos, "duplicate ':args' clause"⟩
      match valE with
      | .list as_ _ =>
        let terms ← parseTermList as_
        parseStepClauses pos rest rule? prems? (some terms)
      | _ => throw ⟨valE.pos, "':args' expects a list of terms"⟩
    else
      throw ⟨kwE.pos, s!"unknown step clause ':{kw}'"⟩
  | [e] =>
    .error ⟨e.pos, "step keyword clause missing argument"⟩

/-- Parse the body of `(step ...)` or `(step-pop ...)` after the command name. -/
def parseStepData (pos : SourcePos) (args : List PSExpr) : Except ParseError StepData :=
  match args with
  | nameE :: rest => do
    let name ← parseSym nameE
    let (concl?, clauses) ←
      match rest with
      | [] => throw ⟨pos, "step missing ':rule' clause"⟩
      | e :: more =>
        if isKeywordExpr e then
          pure (none, e :: more)
        else do
          let t ← parseTerm e
          pure (some t, more)
    let (rule, prems?, stepArgs?) ← parseStepClauses pos clauses none none none
    .ok ⟨name, concl?, rule, prems?, stepArgs?⟩
  | [] => .error ⟨pos, "step requires a name and ':rule' clause"⟩

/-- Parse `:reqs ((t1 t2) ...)` pairs inside `declare-rule`. -/
def parseReqPairs (es : List PSExpr) : Except ParseError (List (Term × Term)) :=
  match es with
  | [] => .ok []
  | .list [a, b] _ :: rest => do
    let ta ← parseTerm a
    let tb ← parseTerm b
    let tail ← parseReqPairs rest
    .ok ((ta, tb) :: tail)
  | e :: _ => .error ⟨e.pos, "':reqs' entry must be a pair '(t1 t2)'"⟩

/-- Structural helper for `parseRuleClauses`. -/
def parseRuleClausesLoop : Nat → List PSExpr → Except ParseError (List RuleClause)
  | 0, _ => .ok []
  | _ + 1, [] => .ok []
  | fuel + 1, kwE :: rest => do
    let kw ← parseKeyword kwE
    if kw == "assumption" then
      match rest with
      | tE :: rest2 => do
        let t ← parseTerm tE
        let tail ← parseRuleClausesLoop fuel rest2
        .ok (.assumption t :: tail)
      | [] => throw ⟨kwE.pos, "':assumption' requires a term"⟩
    else if kw == "premises" then
      match rest with
      | .list ts _ :: rest2 => do
        let terms ← parseTermList ts
        let tail ← parseRuleClausesLoop fuel rest2
        .ok (.premises terms :: tail)
      | _ => throw ⟨kwE.pos, "':premises' requires a list of terms"⟩
    else if kw == "premise-list" then
      match rest with
      | patE :: opE :: rest2 => do
        let pat ← parseTerm patE
        let op ← parseTerm opE
        let tail ← parseRuleClausesLoop fuel rest2
        .ok (.premiseList pat op :: tail)
      | _ => throw ⟨kwE.pos, "':premise-list' requires pattern and operator terms"⟩
    else if kw == "args" then
      match rest with
      | .list ts _ :: rest2 => do
        let terms ← parseTermList ts
        let tail ← parseRuleClausesLoop fuel rest2
        .ok (.args terms :: tail)
      | _ => throw ⟨kwE.pos, "':args' requires a list of terms"⟩
    else if kw == "reqs" then
      match rest with
      | .list ps _ :: rest2 => do
        let pairs ← parseReqPairs ps
        let tail ← parseRuleClausesLoop fuel rest2
        .ok (.reqs pairs :: tail)
      | _ => throw ⟨kwE.pos, "':reqs' requires a list of term pairs"⟩
    else if kw == "conclusion" then
      match rest with
      | tE :: rest2 => do
        let t ← parseTerm tE
        let tail ← parseRuleClausesLoop fuel rest2
        .ok (.conclusion t :: tail)
      | [] => throw ⟨kwE.pos, "':conclusion' requires a term"⟩
    else if kw == "conclusion-explicit" then
      match rest with
      | tE :: rest2 => do
        let t ← parseTerm tE
        let tail ← parseRuleClausesLoop fuel rest2
        .ok (.conclusionExplicit t :: tail)
      | [] => throw ⟨kwE.pos, "':conclusion-explicit' requires a term"⟩
    else
      match rest with
      | [] => .ok [.flag kw]
      | next :: rest2 =>
        if isKeywordExpr next then
          let tail ← parseRuleClausesLoop fuel (next :: rest2)
          .ok (.flag kw :: tail)
        else
          let tail ← parseRuleClausesLoop fuel rest2
          .ok (.other kw next.toSExpr :: tail)

/-- Parse clauses of a Eunoia `(declare-rule ...)` command. -/
def parseRuleClauses (es : List PSExpr) : Except ParseError (List RuleClause) :=
  parseRuleClausesLoop (es.length + 1) es

/-- Parse a datatype selector `(name sort)`. -/
def parseSelectorDecl (e : PSExpr) : Except ParseError SelectorDecl :=
  match e with
  | .list [nameE, sortE] _ => do
    let nm ← parseSym nameE
    let s ← parseSmtSort sortE
    .ok ⟨nm, s⟩
  | _ => .error ⟨e.pos, "expected selector declaration '(name sort)'"⟩

/-- Parse a datatype constructor `(name (sel1 S1) ...)`. -/
def parseCtorDecl (e : PSExpr) : Except ParseError CtorDecl :=
  match e with
  | .list (nameE :: selEs) _ => do
    let nm ← parseSym nameE
    let sels ← selEs.mapM parseSelectorDecl
    .ok ⟨nm, sels⟩
  | _ => .error ⟨e.pos, "expected constructor declaration '(name selectors...)'"⟩

/-- Parse a datatype declaration body (with optional `(par (p1 ...) (...))`). -/
def parseDatatypeDecl (e : PSExpr) : Except ParseError DatatypeDecl :=
  match e with
  | .list [.atom "par" false _, .list paramEs _, .list ctorEs _] _ => do
    let params ← paramEs.mapM parseSym
    let ctors ← ctorEs.mapM parseCtorDecl
    .ok ⟨params, ctors⟩
  | .list ctorEs _ => do
    let ctors ← ctorEs.mapM parseCtorDecl
    .ok ⟨[], ctors⟩
  | _ => .error ⟨e.pos, "expected datatype declaration"⟩

/-- Parse a single top-level SMT-LIB 2.6 or Eunoia/CPC command. Unknown commands fail closed. -/
def parseCmd (e : PSExpr) : Except ParseError Cmd :=
  match e with
  | .list (.atom cmd false pos :: args) _ =>
    match cmd, args with
    | "set-logic", [logicE] =>
      Cmd.setLogic <$> parseSym logicE
    | "set-info", [kwE] => do
      let kw ← parseKeyword kwE
      .ok (.setInfo ⟨kw, none⟩)
    | "set-info", [kwE, valE] => do
      let kw ← parseKeyword kwE
      .ok (.setInfo ⟨kw, some valE.toSExpr⟩)
    | "set-option", [kwE] => do
      let kw ← parseKeyword kwE
      .ok (.setOption ⟨kw, none⟩)
    | "set-option", [kwE, valE] => do
      let kw ← parseKeyword kwE
      .ok (.setOption ⟨kw, some valE.toSExpr⟩)
    | "declare-sort", [nameE, arityE] => do
      let nm ← parseSym nameE
      let ar ← parseNatExpr arityE
      .ok (.declareSort nm ar)
    | "define-sort", [nameE, .list paramEs _, bodyE] => do
      let nm ← parseSym nameE
      let ps ← paramEs.mapM parseSym
      let b ← parseSmtSort bodyE
      .ok (.defineSort nm ps b)
    | "declare-const", [nameE, sortE] => do
      let nm ← parseSym nameE
      let s ← parseSmtSort sortE
      .ok (.declareConst nm s)
    | "declare-fun", [nameE, .list argSortEs _, retSortE] => do
      let nm ← parseSym nameE
      let argSorts ← parseSmtSortList argSortEs
      let retSort ← parseSmtSort retSortE
      .ok (.declareFun nm argSorts retSort)
    | "define-const", [nameE, sortE, bodyE] => do
      let nm ← parseSym nameE
      let s ← parseSmtSort sortE
      let b ← parseTerm bodyE
      .ok (.defineConst nm s b)
    | "define-fun", [nameE, paramsE, retSortE, bodyE] => do
      let nm ← parseSym nameE
      let ps ← parseSortedVars paramsE
      let rs ← parseSmtSort retSortE
      let b ← parseTerm bodyE
      .ok (.defineFun nm ps rs b)
    | "define-fun-rec", [nameE, paramsE, retSortE, bodyE] => do
      let nm ← parseSym nameE
      let ps ← parseSortedVars paramsE
      let rs ← parseSmtSort retSortE
      let b ← parseTerm bodyE
      .ok (.defineFunRec nm ps rs b)
    | "declare-datatype", [nameE, declE] => do
      let nm ← parseSym nameE
      let decl ← parseDatatypeDecl declE
      .ok (.declareDatatype nm decl)
    | "declare-datatypes", [.list sortEs _, .list declEs _] => do
      let sorts ← sortEs.mapM fun se =>
        match se with
        | .list [nE, aE] _ => do
          let nm ← parseSym nE
          let ar ← parseNatExpr aE
          .ok (nm, ar)
        | _ => .error ⟨se.pos, "expected sort declaration '(name arity)'"⟩
      let decls ← declEs.mapM parseDatatypeDecl
      .ok (.declareDatatypes sorts decls)
    | "assert", [termE] =>
      Cmd.assert <$> parseTerm termE
    | "check-sat", [] => .ok .checkSat
    | "check-sat-assuming", [.list termEs _] =>
      Cmd.checkSatAssuming <$> parseTermList termEs
    | "get-proof", [] => .ok .getProof
    | "get-model", [] => .ok .getModel
    | "get-unsat-core", [] => .ok .getUnsatCore
    | "get-assertions", [] => .ok .getAssertions
    | "get-value", [.list termEs _] =>
      Cmd.getValue <$> parseTermList termEs
    | "eval", [termE] =>
      Cmd.eval <$> parseTerm termE
    | "push", [] => .ok (.push none)
    | "push", [nE] => do
      let n ← parseNatExpr nE
      .ok (.push (some n))
    | "pop", [] => .ok (.pop none)
    | "pop", [nE] => do
      let n ← parseNatExpr nE
      .ok (.pop (some n))
    | "reset", [] => .ok .reset
    | "reset-assertions", [] => .ok .resetAssertions
    | "echo", [sE] =>
      Cmd.echo <$> parseStrExpr sE
    | "exit", [] => .ok .exit
    | "include", [sE] =>
      Cmd.includeFile <$> parseStrExpr sE
    | "define", [nameE, paramsE, bodyE] => do
      let nm ← parseSym nameE
      let ps ← parseSortedVars paramsE
      let b ← parseTerm bodyE
      .ok (.define nm ps b none)
    | "define", [nameE, paramsE, bodyE, .atom ":type" false _, sortE] => do
      let nm ← parseSym nameE
      let ps ← parseSortedVars paramsE
      let b ← parseTerm bodyE
      let s ← parseSmtSort sortE
      .ok (.define nm ps b (some s))
    | "assume", [nameE, formE] => do
      let nm ← parseSym nameE
      let f ← parseTerm formE
      .ok (.assume nm f)
    | "assume-push", [nameE, formE] => do
      let nm ← parseSym nameE
      let f ← parseTerm formE
      .ok (.assumePush nm f)
    | "step", _ =>
      Cmd.step <$> parseStepData pos args
    | "step-pop", _ =>
      Cmd.stepPop <$> parseStepData pos args
    | "declare-rule", nameE :: paramsE :: clauseEs => do
      let nm ← parseSym nameE
      let ps ← parseSortedVars paramsE
      let cls ← parseRuleClauses clauseEs
      .ok (.declareRule nm ps cls)
    | _, _ =>
      let known := cmd == "set-logic" || cmd == "set-info" || cmd == "set-option" ||
        cmd == "declare-sort" || cmd == "define-sort" || cmd == "declare-const" ||
        cmd == "declare-fun" || cmd == "define-const" || cmd == "define-fun" ||
        cmd == "define-fun-rec" || cmd == "declare-datatype" || cmd == "declare-datatypes" ||
        cmd == "assert" || cmd == "check-sat" || cmd == "check-sat-assuming" ||
        cmd == "get-proof" || cmd == "get-model" || cmd == "get-unsat-core" ||
        cmd == "get-assertions" || cmd == "get-value" || cmd == "eval" ||
        cmd == "push" || cmd == "pop" || cmd == "reset" || cmd == "reset-assertions" ||
        cmd == "echo" || cmd == "exit" || cmd == "include" || cmd == "define" ||
        cmd == "assume" || cmd == "assume-push" || cmd == "declare-rule"
      if known then
        .error ⟨pos, s!"malformed '{cmd}' command"⟩
      else
        .error ⟨pos, s!"unknown command '{cmd}'"⟩
  | _ =>
    .error ⟨e.pos, "expected command S-expression '(cmd ...)'"⟩

/-- Parse a complete `.smt2` or `.cpc` script from raw UTF-8 bytes.
Automatically detects cvc5 `(get-proof)` wrapped scripts `( (cmd1) (cmd2) ... )`. -/
def parseScriptBytes (bs : ByteArray) : Except ParseError Script := do
  let topEs ← parsePSExprsBytes bs
  match topEs with
  | [.list [] _] =>
    .ok ⟨[], true⟩
  | [.list innerEs _] =>
    match innerEs with
    | .list _ _ :: _ => do
      let cmds ← innerEs.mapM parseCmd
      .ok ⟨cmds, true⟩
    | _ => do
      let cmds ← topEs.mapM parseCmd
      .ok ⟨cmds, false⟩
  | _ => do
    let cmds ← topEs.mapM parseCmd
    .ok ⟨cmds, false⟩

/-- Parse a complete `.smt2` or `.cpc` script from a `String`. -/
def parseScript (src : String) : Except ParseError Script :=
  parseScriptBytes src.toUTF8

/-- Convenience helper to parse a single `Term` from source text. -/
def parseTermStr (src : String) : Except ParseError Term := do
  let es ← parsePSExprsBytes src.toUTF8
  match es with
  | [e] => parseTerm e
  | [] => .error ⟨⟨0, 1, 1⟩, "expected term, got empty input"⟩
  | _ :: e2 :: _ => .error ⟨e2.pos, "unexpected trailing expression after term"⟩

/-- Convenience helper to parse a single `SmtSort` from source text. -/
def parseSmtSortStr (src : String) : Except ParseError SmtSort := do
  let es ← parsePSExprsBytes src.toUTF8
  match es with
  | [e] => parseSmtSort e
  | [] => .error ⟨⟨0, 1, 1⟩, "expected sort, got empty input"⟩
  | _ :: e2 :: _ => .error ⟨e2.pos, "unexpected trailing expression after sort"⟩

end

end LeanQbe.T.Examples.Cpc.Script
