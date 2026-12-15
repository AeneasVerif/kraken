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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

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

/-- Token with 1-based source line number for diagnostics. -/
structure Token where
  kind : TokenKind
  line : Nat

end

public section

/-- Total `String` label for `TokenKind` without `Std.Format`. -/
def TokenKind.describe (k : TokenKind) : String :=
  TokenKind.casesOn (motive := fun _ => String) k
    (fun s => "keyword `" ++ s ++ "`")
    (fun s => "identifier `" ++ s ++ "`")
    (fun n => "number `" ++ toString n ++ "`")
    (fun bs => toString bs.length ++ "-bit literal")
    "`(`" "`)`" "`[`" "`]`" "`{`" "`}`" "`,`" "`;`" "`:`" "`.`" "`=`" "`#`" "`(*`" "`*)`"

private def TokenKind.key (k : TokenKind) : Nat × String × Nat × List Bool :=
  let mk (t : Nat) : Nat × String × Nat × List Bool := (t, "", 0, [])
  TokenKind.casesOn (motive := fun _ => Nat × String × Nat × List Bool) k
    (fun s => (0, s, 0, [])) (fun s => (1, s, 0, []))
    (fun n => (2, "", n, [])) (fun bs => (3, "", 0, bs))
    (mk 4) (mk 5) (mk 6) (mk 7) (mk 8) (mk 9) (mk 10)
    (mk 11) (mk 12) (mk 13) (mk 14) (mk 15) (mk 16) (mk 17)

private noncomputable def TokenKind.decode (k : Nat × String × Nat × List Bool) :
    Option TokenKind :=
  let nullary : List TokenKind :=
    [.lparen, .rparen, .lbrack, .rbrack, .lbrace, .rbrace, .comma, .semi,
     .colon, .dot, .eq, .hash, .attrOpen, .attrClose]
  if k.1 == 0 then some (.kw k.2.1)
  else if k.1 == 1 then some (.ident k.2.1)
  else if k.1 == 2 then some (.num k.2.2.1)
  else if k.1 == 3 then some (.litBits k.2.2.2)
  else nullary[k.1 - 4]?

private theorem TokenKind.decode_key (a : TokenKind) : TokenKind.decode a.key = some a := by
  cases a <;> rfl

private theorem TokenKind.key_inj {a b : TokenKind} (h : a.key = b.key) : a = b :=
  Option.some.inj (by rw [← decode_key a, ← decode_key b, h])

def TokenKind.decEq (a b : TokenKind) : Decidable (a = b) :=
  match _root_.decEq a.key b.key with
  | isTrue h => isTrue (TokenKind.key_inj h)
  | isFalse h => isFalse (fun hab => h (congrArg TokenKind.key hab))

instance : DecidableEq TokenKind := TokenKind.decEq

def Token.decEq (a b : Token) : Decidable (a = b) :=
  match _root_.decEq a.kind b.kind, _root_.decEq a.line b.line with
  | isTrue hk, isTrue hl => isTrue (by cases a; cases b; cases hk; cases hl; rfl)
  | isFalse hk, _ => isFalse (fun h => hk (congrArg Token.kind h))
  | _, isFalse hl => isFalse (fun h => hl (congrArg Token.line h))

instance : DecidableEq Token := Token.decEq
instance : Inhabited TokenKind := ⟨.semi⟩
instance : Inhabited Token := ⟨⟨.semi, 0⟩⟩
instance : Repr TokenKind := ⟨fun k _ => Std.Format.text k.describe⟩
instance : Repr Token := ⟨fun t _ => Std.Format.text (t.kind.describe ++ "@" ++ toString t.line)⟩

namespace Detail

@[noinline] def errMsg (ln : Nat) (msg : String) : String :=
  "line " ++ toString ln ++ ": " ++ msg

@[noinline] private def errAt {α : Type} (ln : Nat) (msg : String) : Except String α :=
  .error (errMsg ln msg)

@[noinline] private def loopFuel {σ α : Type} (fuel : Nat) (init : σ)
    (step : Nat → σ → Except α σ) (onExhaust : σ → α) : α :=
  match Nat.foldRevM (m := Except α) fuel (fun rem _ st => step rem st) init with
  | .error res => res
  | .ok st => onExhaust st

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
  loopFuel (chars.size - pos) pos
    (fun _ p =>
      if h : p < chars.size then
        if chars[p] == '\n' then .error (p + 1) else .ok (p + 1)
      else .error p)
    id

private def skipBlockComment (chars : Array Char) (pos line : Nat) :
    Except String (Nat × Nat) :=
  loopFuel (chars.size - pos) (pos, line)
    (fun _ st =>
      let (p, ln) := st
      if h : p + 1 < chars.size then
        have h0 : p < chars.size := Nat.lt_of_succ_lt h
        if chars[p]'h0 == '*' && chars[p + 1]'h == '/' then .error (.ok (p + 2, ln))
        else .ok (p + 1, if chars[p]'h0 == '\n' then ln + 1 else ln)
      else .error (errAt ln "unterminated block comment"))
    (fun st => errAt st.2 "unterminated block comment")

private def scanWhile (chars : Array Char) (pos : Nat) (p : Char → Bool)
    (acc : String) : Nat × String :=
  loopFuel (chars.size - pos) (pos, acc)
    (fun _ st =>
      if h : st.1 < chars.size then
        let c := chars[st.1]
        if p c then .ok (st.1 + 1, st.2.push c) else .error st
      else .error st)
    id

private def digitVal? (radix : Nat) (c : Char) : Option Nat :=
  let v? :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
    else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
    else none
  match v? with | some v => if v < radix then some v else none | none => none

private def padTruncBits (width : Nat) (msbBits : List Bool) : List Bool :=
  let len := msbBits.length
  if len == width then msbBits
  else if len < width then List.replicate (width - len) false ++ msbBits
  else msbBits.drop (len - width)

private def stripUnderscores (s : String) : List Char :=
  s.toList.filter (fun c => c != '_')

private def parseNatDigits (s : String) : Option Nat :=
  let cleaned := stripUnderscores s
  if cleaned.isEmpty then none
  else cleaned.foldlM (fun acc c =>
    if isDigit c then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

private def parseRadixBits (clean : List Char) (radix nBits line : Nat) (label : String) :
    Except String (List Bool) := do
  let acc ← clean.foldlM (fun (acc : Array Bool) c =>
    match digitVal? radix c with
    | none => errAt line ("invalid " ++ label ++ " digit '" ++ String.singleton c ++ "'")
    | some v =>
      .ok (Nat.fold nBits (fun i _ a => a.push ((v >>> (nBits - 1 - i)) % 2 == 1)) acc)) #[]
  .ok acc.toList

private def parseBasedLiteral (width : Nat) (baseChar : Char) (digits : String)
    (line : Nat) : Except String (List Bool) := do
  if width == 0 then errAt line "zero-width literal is not supported"
  let clean := stripUnderscores digits
  if clean.isEmpty then errAt line "empty literal digits"
  let b := baseChar.toLower
  if b == 'b' then .ok (padTruncBits width (← parseRadixBits clean 2 1 line "binary"))
  else if b == 'o' then .ok (padTruncBits width (← parseRadixBits clean 8 3 line "octal"))
  else if b == 'h' then .ok (padTruncBits width (← parseRadixBits clean 16 4 line "hex"))
  else if b == 'd' then
    match parseNatDigits digits with
    | none => errAt line ("invalid decimal literal '" ++ digits ++ "'")
    | some v => .ok (Nat.fold width (fun k _ acc => ((v >>> k) % 2 == 1) :: acc) [])
  else errAt line ("unsupported literal base '" ++ String.singleton baseChar ++ "'")

private def lexNumber (chars : Array Char) (pos line : Nat) (c0 : Char) :
    Except String (Nat × Token) := do
  let (p1, wStr) :=
    scanWhile chars (pos + 1) (fun c => isDigit c || c == '_') (String.singleton c0)
  let some n := parseNatDigits wStr | errAt line "invalid numeric literal"
  if h1 : p1 < chars.size then
    if chars[p1] == '\'' then
      let p2 := p1 + 1
      let p3 := if h2 : p2 < chars.size then
        if chars[p2] == 's' || chars[p2] == 'S' then p2 + 1 else p2 else p2
      if h3 : p3 < chars.size then
        let (p4, digStr) := scanWhile chars (p3 + 1) isIdentCont ""
        let bits ← parseBasedLiteral n chars[p3] digStr line
        .ok (p4, { kind := .litBits bits, line := line })
      else errAt line "truncated sized literal"
    else .ok (p1, { kind := .num n, line := line })
  else .ok (p1, { kind := .num n, line := line })

private def singleCharTok? (c : Char) : Option TokenKind :=
  if c == '(' then some .lparen else if c == ')' then some .rparen
  else if c == '[' then some .lbrack else if c == ']' then some .rbrack
  else if c == '{' then some .lbrace else if c == '}' then some .rbrace
  else if c == ',' then some .comma else if c == ';' then some .semi
  else if c == ':' then some .colon else if c == '.' then some .dot
  else if c == '=' then some .eq else if c == '#' then some .hash
  else none

private def mkTok (line : Nat) (k : TokenKind) : Option Token :=
  some { kind := k, line := line }

private def lexStep (chars : Array Char) (pos line : Nat) (h : pos < chars.size) :
    Except String (Nat × Nat × Option Token) := do
  let c := chars[pos]
  let c1 := if h1 : pos + 1 < chars.size then chars[pos + 1] else '\x00'
  if isWs c then
    .ok (pos + 1, if c == '\n' then line + 1 else line, none)
  else if c == '/' && c1 == '/' then
    .ok (skipLineComment chars (pos + 2), line + 1, none)
  else if c == '/' && c1 == '*' then
    let (nxt, line') ← skipBlockComment chars (pos + 2) line
    .ok (nxt, line', none)
  else if c == '(' && c1 == '*' then .ok (pos + 2, line, mkTok line .attrOpen)
  else if c == '*' && c1 == ')' then .ok (pos + 2, line, mkTok line .attrClose)
  else if c == '\\' then
    let (nxt, body) := scanWhile chars (pos + 1) (fun ch => !isWs ch) ""
    if body.isEmpty then errAt line "empty escaped identifier"
    else .ok (nxt, line, mkTok line (.ident ("\\" ++ body)))
  else if isDigit c then
    let (nxt, tok) ← lexNumber chars pos line c
    .ok (nxt, line, some tok)
  else if isIdentStart c then
    let (nxt, s) := scanWhile chars (pos + 1) isIdentCont (String.singleton c)
    .ok (nxt, line, mkTok line (if isKeyword s then .kw s else .ident s))
  else
    match singleCharTok? c with
    | some k => .ok (pos + 1, line, mkTok line k)
    | none => errAt line ("unexpected character '" ++ String.singleton c ++ "'")

private def lexLoop (chars : Array Char) (pos line : Nat) (acc : Array Token) :
    Except String (Array Token) :=
  loopFuel (chars.size - pos) (pos, line, acc)
    (fun _ st =>
      let (p, ln, toks) := st
      if h : p < chars.size then
        match lexStep chars p ln h with
        | .error e => .error (.error e)
        | .ok (nxt, ln', tok?) =>
          .ok (nxt, ln', match tok? with | some t => toks.push t | none => toks)
      else .error (.ok toks))
    (fun st => .ok st.2.2)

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

instance : Inhabited PState := ⟨⟨#[], 0⟩⟩

@[expose] def PState.peek? (st : PState) : Option Token :=
  st.toks[st.idx]?

def PState.line (st : PState) : Nat :=
  match st.peek? with
  | some t => t.line
  | none => match st.toks.back? with | some t => t.line | none => 1

@[expose] def PState.advance (st : PState) : PState :=
  { st with idx := st.idx + 1 }

@[noinline] def errExpect {α : Type} (st : PState) (msg : String) : Except String α :=
  match st.peek? with
  | some t => errAt t.line ("expected " ++ msg ++ ", got " ++ t.kind.describe)
  | none => errAt st.line ("expected " ++ msg ++ ", got EOF")

@[expose] def expectKind (st : PState) (want : TokenKind) (msg : String) :
    Except String PState :=
  Option.casesOn st.peek? (errExpect st msg) fun t =>
    if t.kind == want then .ok st.advance else errExpect st msg

@[expose] def expectIdent (st : PState) (msg : String) :
    Except String (String × PState) :=
  Option.casesOn st.peek? (errExpect st msg) fun t =>
    match t.kind with
    | .ident s => .ok (s, st.advance)
    | _ => errExpect st msg

private def expectNat (st : PState) (msg : String) : Except String (Nat × PState) :=
  match st.peek? with
  | some { kind := .num n, .. } => .ok (n, st.advance)
  | _ => errExpect st msg

@[noinline] private def loopParse {σ α : Type} (fuel : Nat) (st : PState) (init : σ)
    (exhaustMsg : String)
    (step : Nat → PState → σ → Except (Except String α) (PState × σ)) : Except String α :=
  loopFuel fuel (st, init) (fun rem p => step rem p.1 p.2) (fun p => errAt p.1.line exhaustMsg)

private def skipAttrBody (fuel : Nat) (s : PState) (bb : Bool) : Except String (Bool × PState) :=
  loopParse fuel s bb "unterminated attribute `(* ... *)`" fun _ cur b =>
    match cur.peek? with
    | none => .error (errAt cur.line "unterminated attribute `(* ... *)`")
    | some t =>
      match t.kind with
      | .attrClose => .error (.ok (b, cur.advance))
      | .ident id => .ok (cur.advance, b || id == "blackbox")
      | _ => .ok (cur.advance, b)

def skipAttributesAfterOpen (fuel : Nat) (st : PState) (isBb : Bool) :
    Except String (Bool × PState) := do
  let (bb', st') ← skipAttrBody (fuel + 1) st isBb
  loopParse fuel st' bb' "parser fuel exhausted in attribute" fun rem cur b =>
    match cur.peek? with
    | some { kind := .attrOpen, .. } =>
      match skipAttrBody (rem + 1) cur.advance b with
      | .error e => .error (.error e)
      | .ok (bb2, st2) => .ok (st2, bb2)
    | _ => .error (.ok (b, cur))

@[expose] def skipAttributesAux (fuel : Nat) (st : PState) (isBb : Bool) :
    Except String (Bool × PState) :=
  match fuel with
  | 0 => .error (errMsg st.line "parser fuel exhausted in attribute")
  | fuel + 1 =>
    Option.casesOn st.peek? (.ok (isBb, st)) fun t =>
      match t.kind with
      | .attrOpen => skipAttributesAfterOpen fuel st.advance isBb
      | _ => .ok (isBb, st)

private def parseOptionalRange (st : PState) : Except String (Option BitRange × PState) := do
  match st.peek? with
  | some { kind := .lbrack, .. } =>
    let (msb, st1) ← expectNat st.advance "range MSB"
    let st2 ← expectKind st1 .colon "`:` in bit range"
    let (lsb, st3) ← expectNat st2 "range LSB"
    let st4 ← expectKind st3 .rbrack "`]` in bit range"
    .ok (some { msb := msb, lsb := lsb }, st4)
  | _ => .ok (none, st)

private def parsePortDir? (k : TokenKind) : Option PortDir :=
  match k with
  | .kw s =>
    if s == "input" then some .input
    else if s == "output" then some .output
    else if s == "inout" then some .inout
    else none
  | _ => none

private def finishConcatFrames (cur : PState) (e : Expr) (frames : List (List Expr)) :
    Except (Except String (Expr × PState)) (PState × List (List Expr)) :=
  loopFuel (frames.length + 1) (cur, e, frames)
    (fun _ st =>
      let (c, ex, fs) := st
      match fs with
      | [] => .error (.error (.ok (ex, c)))
      | acc :: rest =>
        let acc' := ex :: acc
        match c.peek? with
        | some { kind := .comma, .. } => .error (.ok (c.advance, acc' :: rest))
        | some { kind := .rbrace, .. } => .ok (c.advance, .concat acc'.reverse, rest)
        | some t => .error (.error (errAt t.line "expected `,` or `}` in concatenation"))
        | none => .error (.error (errAt c.line "unexpected EOF in concatenation")))
    (fun st => .error (errAt st.1.line "parser fuel exhausted in concatenation"))

private def parseExprAtom (cur : PState) : Except String (Option (Expr × PState)) := do
  match cur.peek? with
  | some { kind := .litBits bits, .. } => .ok (some (.const bits, cur.advance))
  | some { kind := .num n, line := ln } =>
    if n == 0 then .ok (some (.const [false], cur.advance))
    else if n == 1 then .ok (some (.const [true], cur.advance))
    else errAt ln ("unsized integer " ++ toString n ++ " in netlist expression")
  | some { kind := .lbrace, .. } => .ok none
  | some { kind := .ident name, .. } =>
    let st1 := cur.advance
    match st1.peek? with
    | some { kind := .lbrack, .. } =>
      let (idx1, st2) ← expectNat st1.advance "bit index"
      match st2.peek? with
      | some { kind := .colon, .. } =>
        let (idx2, st3) ← expectNat st2.advance "part-select LSB"
        let st4 ← expectKind st3 .rbrack "`]`"
        .ok (some (.partSelect name idx1 idx2, st4))
      | _ =>
        let st3 ← expectKind st2 .rbrack "`]`"
        .ok (some (.bitSelect name idx1, st3))
    | _ => .ok (some (.ident name, st1))
  | some t => errAt t.line ("unexpected token " ++ t.kind.describe ++ " in expression")
  | none => errAt cur.line "unexpected EOF in expression"

private def parseExprFuel (fuel : Nat) (st : PState) : Except String (Expr × PState) :=
  loopFuel fuel (st, ([] : List (List Expr)))
    (fun _ s =>
      match parseExprAtom s.1 with
      | .error e => .error (.error e)
      | .ok none => .ok (s.1.advance, [] :: s.2)
      | .ok (some (ex, cur1)) => finishConcatFrames cur1 ex s.2)
    (fun s => errAt s.1.line (if s.2.isEmpty then "parser fuel exhausted in expression"
      else "parser fuel exhausted in concatenation"))

private def skipWireReg (st : PState) : PState :=
  match st.peek? with
  | some { kind := .kw s, .. } => if s == "wire" || s == "reg" then st.advance else st
  | _ => st

private def parseHeaderPortOne (cur : PState) (curDir : Option PortDir)
    (curRange : Option BitRange) (ports : Array String) (decls : Array NetDecl) :
    Except String (PState × Option PortDir × Option BitRange × Array String × Array NetDecl) := do
  match cur.peek? with
  | none => errAt cur.line "unexpected EOF in module port list"
  | some t =>
    match parsePortDir? t.kind with
    | some dir =>
      let (rng, st2) ← parseOptionalRange (skipWireReg cur.advance)
      let (pName, st3) ← expectIdent st2 "port name"
      .ok (st3, some dir, rng, ports.push pName,
        decls.push { dir := some dir, range := rng, name := pName })
    | none =>
      match t.kind with
      | .ident pName =>
        let decls' := if curDir.isSome then
          decls.push { dir := curDir, range := curRange, name := pName } else decls
        .ok (cur.advance, curDir, curRange, ports.push pName, decls')
      | _ => errAt t.line "expected port name in header"

private def parseModuleHeaderPorts (fuel : Nat) (st : PState) :
    Except String (List String × List NetDecl × PState) := do
  match st.peek? with
  | some { kind := .semi, .. } => .ok ([], [], st.advance)
  | some { kind := .lparen, .. } =>
    let st0 := st.advance
    match st0.peek? with
    | some { kind := .rparen, .. } =>
      .ok ([], [], ← expectKind st0.advance .semi "`;` after module port list")
    | _ =>
      loopParse fuel st0 ((none : Option PortDir), (none : Option BitRange), #[], #[])
        "parser fuel exhausted in module header" fun _ cur s =>
          let (curDir, curRange, ports, decls) := s
          match parseHeaderPortOne cur curDir curRange ports decls with
          | .error e => .error (.error e)
          | .ok (cur', curDir', curRange', ports', decls') =>
            match cur'.peek? with
            | some { kind := .comma, .. } =>
              .ok (cur'.advance, (curDir', curRange', ports', decls'))
            | some { kind := .rparen, .. } =>
              .error (do
                let endSt ← expectKind cur'.advance .semi "`;` after module port list"
                .ok (ports'.toList, decls'.toList, endSt))
            | some tok => .error (errAt tok.line "expected `,` or `)` in module header")
            | none => .error (errAt cur'.line "unexpected EOF after port name")
  | some t => errAt t.line "expected `(` or `;` after module name"
  | none => errAt st.line "unexpected EOF in module header"

private def parseDeclStmt (fuel : Nat) (st : PState) (dir : Option PortDir) :
    Except String (List NetDecl × PState) := do
  let st0 := if dir.isSome then skipWireReg st.advance else st.advance
  let (rng, st1) ← parseOptionalRange st0
  loopParse fuel st1 (#[] : Array NetDecl) "parser fuel exhausted in net declaration"
    fun _ cur decls =>
      match expectIdent cur "net identifier" with
      | .error e => .error (.error e)
      | .ok (nm, cur1) =>
        let decls' := decls.push { dir := dir, range := rng, name := nm }
        match cur1.peek? with
        | some { kind := .comma, .. } => .ok (cur1.advance, decls')
        | some { kind := .semi, .. } => .error (.ok (decls'.toList, cur1.advance))
        | some t => .error (errAt t.line "expected `,` or `;` in declaration")
        | none => .error (errAt cur1.line "unexpected EOF in declaration")

private def parsePortConnOne (rem : Nat) (cur : PState) : Except String (PortConn × PState) := do
  let cur1 ← expectKind cur .dot "`.` for named port connection"
  let (pName, cur2) ← expectIdent cur1 "port name"
  let cur3 ← expectKind cur2 .lparen "`(` after port name"
  match cur3.peek? with
  | some { kind := .rparen, .. } => .ok ({ port := pName, expr := none }, cur3.advance)
  | _ =>
    let (e, curE) ← parseExprFuel rem cur3
    let curC ← expectKind curE .rparen "`)` after port expression"
    .ok ({ port := pName, expr := some e }, curC)

private def parsePortConns (fuel : Nat) (st : PState) :
    Except String (List PortConn × PState) := do
  let st0 ← expectKind st .lparen "`(` in cell instantiation"
  match st0.peek? with
  | some { kind := .rparen, .. } => .ok ([], st0.advance)
  | _ =>
    loopParse fuel st0 (#[] : Array PortConn) "parser fuel exhausted in port connections"
      fun rem cur conns =>
        match parsePortConnOne rem cur with
        | .error e => .error (.error e)
        | .ok (conn, cur4) =>
          let conns' := conns.push conn
          match cur4.peek? with
          | some { kind := .comma, .. } => .ok (cur4.advance, conns')
          | some { kind := .rparen, .. } => .error (.ok (conns'.toList, cur4.advance))
          | some t => .error (errAt t.line "expected `,` or `)` in port map")
          | none => .error (errAt cur4.line "unexpected EOF in port map")

private def parseAssignStmt (r : Nat) (cur : PState) : Except String (PState × AssignStmt) := do
  let (lhs, cur1) ← parseExprFuel r cur
  let cur2 ← expectKind cur1 .eq "`=` in assign statement"
  let (rhs, cur3) ← parseExprFuel r cur2
  let cur4 ← expectKind cur3 .semi "`;` after assign statement"
  .ok (cur4, { lhs := lhs, rhs := rhs })

private def parseCellInstStmt (r : Nat) (cellTy : String) (stCell : PState) :
    Except String (PState × CellInst) := do
  match stCell.peek? with
  | some { kind := .hash, line := ln } =>
    errAt ln "parameterized instances (#(...)) are not supported"
  | _ =>
    let (instName, cur1) ← expectIdent stCell "instance name"
    let (conns, cur2) ← parsePortConns r cur1
    let cur3 ← expectKind cur2 .semi "`;` after cell instantiation"
    .ok (cur3, { cellType := cellTy, instName := instName, conns := conns })

private def parseModuleBodyStep (m : NetlistModule) (r : Nat) (cur0 : PState)
    (decls : Array NetDecl) (assigns : Array AssignStmt) (insts : Array CellInst) :
    Except (Except String (NetlistModule × PState))
      (PState × Array NetDecl × Array AssignStmt × Array CellInst) :=
  let pushDecl (dir : Option PortDir) :=
    match parseDeclStmt r cur0 dir with
    | .error e => .error (.error e)
    | .ok (ds, cur1) => .ok (cur1, decls ++ ds.toArray, assigns, insts)
  let unexp (t : Token) :=
    .error (errAt t.line
      ("unexpected token " ++ t.kind.describe ++ " in module `" ++ m.name ++ "`"))
  match cur0.peek? with
  | none => .error (errAt cur0.line "unexpected EOF before `endmodule`")
  | some t =>
    match t.kind with
    | .semi => .ok (cur0.advance, decls, assigns, insts)
    | .kw s =>
      if s == "endmodule" then
        .error (.ok ({ m with
          decls := decls.toList, assigns := assigns.toList, insts := insts.toList },
          cur0.advance))
      else if s == "assign" then
        match parseAssignStmt r cur0.advance with
        | .error e => .error (.error e)
        | .ok (cur4, stmt) => .ok (cur4, decls, assigns.push stmt, insts)
      else if s == "wire" then pushDecl none
      else match parsePortDir? t.kind with
        | some dir => pushDecl (some dir)
        | none =>
          if s == "parameter" || s == "localparam" || s == "defparam" then
            .error (errAt t.line "parameterized modules/instances are not supported")
          else unexp t
    | .ident cellTy =>
      match parseCellInstStmt r cellTy cur0.advance with
      | .error e => .error (.error e)
      | .ok (cur3, inst) => .ok (cur3, decls, assigns, insts.push inst)
    | _ => unexp t

def parseModuleBodyAfterFirst (m : NetlistModule) (r : Nat) (cur0 : PState)
    (decls : Array NetDecl) (assigns : Array AssignStmt) (insts : Array CellInst) :
    Except String (NetlistModule × PState) :=
  match parseModuleBodyStep m r cur0 decls assigns insts with
  | .error res => res
  | .ok (c1, ds1, as1, is1) =>
    loopParse r c1 (ds1, as1, is1) "parser fuel exhausted in module body" fun rem c s =>
      let (ds, as_, is_) := s
      match skipAttributesAux rem c false with
      | .error e => .error (.error e)
      | .ok (_, c0) =>
        match parseModuleBodyStep m rem c0 ds as_ is_ with
        | .error res => .error res
        | .ok (c', ds', as', is') => .ok (c', (ds', as', is'))

@[expose] def parseModuleBodyLoop (m : NetlistModule) :
    Nat → PState → Array NetDecl → Array AssignStmt → Array CellInst →
      Except String (NetlistModule × PState)
  | 0, cur, _, _, _ => .error (errMsg cur.line "parser fuel exhausted in module body")
  | r + 1, cur, decls, assigns, insts => do
    let (_, cur0) ← skipAttributesAux r cur false
    Option.casesOn cur0.peek?
      (.error (errMsg cur0.line "unexpected EOF before `endmodule`")) fun t =>
      match t.kind with
      | .ident _ =>
        Option.casesOn cur0.advance.peek?
          (parseModuleBodyAfterFirst m r cur0 decls assigns insts) fun t2 =>
          match t2.kind with
          | .hash =>
            .error (errMsg t2.line "parameterized instances (#(...)) are not supported")
          | _ => parseModuleBodyAfterFirst m r cur0 decls assigns insts
      | _ => parseModuleBodyAfterFirst m r cur0 decls assigns insts

@[expose] def parseModuleBody (fuel : Nat) (st : PState) (m : NetlistModule) :
    Except String (NetlistModule × PState) :=
  parseModuleBodyLoop m fuel st m.decls.toArray m.assigns.toArray m.insts.toArray

def parseOneModuleRest (fuel : Nat) (modName : String) (isBb : Bool) (st2 : PState) :
    Except String (NetlistModule × PState) := do
  let (ports, hdrDecls, st4) ← parseModuleHeaderPorts fuel st2
  parseModuleBody fuel st4
    { name := modName, ports := ports, decls := hdrDecls, isBlackbox := isBb }

@[expose] def parseOneModule (fuel : Nat) (st : PState) :
    Except String (NetlistModule × PState) := do
  let (isBb, st0) ← skipAttributesAux fuel st false
  let st1 ← expectKind st0 (.kw "module") "`module`"
  let (modName, st2) ← expectIdent st1 "module name"
  Option.casesOn st2.peek? (parseOneModuleRest fuel modName isBb st2) fun t =>
    match t.kind with
    | .hash => .error (errMsg t.line "parameterized modules (#(...)) are not supported")
    | _ => parseOneModuleRest fuel modName isBb st2

private def parseModulesLoop (modFuel fuel : Nat) (st : PState) (mods : Array NetlistModule) :
    Except String (List NetlistModule) :=
  loopFuel fuel (st, mods)
    (fun _ s =>
      if s.1.idx < s.1.toks.size then
        match parseOneModule modFuel s.1 with
        | .error e => .error (.error e)
        | .ok (m, st') => .ok (st', s.2.push m)
      else .error (.ok s.2.toList))
    (fun s =>
      if s.1.idx < s.1.toks.size then errAt s.1.line "parser fuel exhausted"
      else .ok s.2.toList)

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
  | _ => .error ("expected a single Verilog module, found " ++ toString d.modules.length)

end

end LeanQbe.T.Examples.Cec.Netlist
