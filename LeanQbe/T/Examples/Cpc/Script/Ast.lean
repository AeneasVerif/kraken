/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# SMT-LIB 2.6 + Eunoia/CPC Script AST (`Cpc.Script.Ast`)

Pure, zero-dependency abstract syntax tree for SMT-LIB 2.6 problem scripts (`.smt2`) and
cvc5 Eunoia/CPC proof scripts (`.cpc`), including:
- Source positions (`SourcePos`), parse diagnostics (`ParseError`), tokens (`Token`), and
  raw S-expressions (`SExpr`).
- Lexical predicates shared by the parser and canonical printer (`isSimpleSymbol`,
  `isReservedWord`).
- Identifiers (`Index`, `Ident`, `QualIdent`) with indexed operators `(_ op n ...)` and
  sort-qualified symbols `(as id Sort)`.
- Literals (`Lit`): arbitrary-precision signed integers, decimals, rationals (`5/2`, `-5/2`),
  binary (`#b...`) and hexadecimal (`#x...`) bit-vectors, and SMT-LIB strings.
- Sorts (`SmtSort`), terms (`Term`) including `let`, `forall`, `exists`, `lambda`, Eunoia
  list-term binders `(forall (@list ...) ...)`, higher-order application, `match`, and `!`
  term annotations.
- Commands (`Cmd`) for SMT-LIB 2.6 and Eunoia/CPC (`declare-const`, `declare-fun`,
  `declare-sort`, `define-fun`, `assert`, `assume`, `assume-push`, `step`, `step-pop`,
  `define` with `@t` let-sharing, `declare-rule`, etc.), plus top-level `Script`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Script

@[expose] public section

/-! ## 1. Source Positions, Errors, Tokens, and Raw S-Expressions -/

/-- Byte offset and 1-based line/column position within a source buffer. -/
structure SourcePos where
  offset : Nat
  line : Nat
  col : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Structured diagnostic returned by the lexer or parser. -/
structure ParseError where
  pos : SourcePos
  msg : String
  deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString ParseError where
  toString e := s!"{e.pos.line}:{e.pos.col}: {e.msg}"

/-- Lexical token kinds produced by the linear-time S-expression tokenizer. -/
inductive TokenKind where
  | lparen
  | rparen
  | atom (val : String)
  | qsym (val : String)
  | str (val : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Positioned lexical token. -/
structure Token where
  kind : TokenKind
  pos : SourcePos
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Position-free raw S-expression (also used for generic attribute values). -/
inductive SExpr where
  | atom (val : String) (quoted : Bool := false)
  | str (val : String)
  | list (items : List SExpr)
  deriving Repr, BEq, Inhabited

/-- Keyword attribute `:kw` with optional S-expression value. -/
structure Attr where
  keyword : String
  value : Option SExpr := none
  deriving Repr, BEq, Inhabited

/-! ## 2. Shared Lexical Predicates (SMT-LIB 2.6 + Eunoia) -/

/-- ASCII whitespace bytes (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isWsByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

/-- ASCII digit `'0'..'9'`. -/
def isDigitByte (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

/-- ASCII letter `'A'..'Z'` or `'a'..'z'`. -/
def isAlphaByte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- SMT-LIB 2.6 §3.1 extra characters permitted in simple symbols:
`~ ! @ $ % ^ & * _ - + = < > . ? /`. -/
def isSimpleSymExtraByte (b : UInt8) : Bool :=
  b == 126 || b == 33 || b == 64 || b == 36 || b == 37 || b == 94 ||
  b == 38  || b == 42 || b == 95 || b == 45 || b == 43 || b == 61 ||
  b == 60  || b == 62 || b == 46 || b == 63 || b == 47

/-- Valid first byte of an SMT-LIB 2.6 simple symbol (letter or extra symbol char). -/
def isSimpleSymStartByte (b : UInt8) : Bool :=
  isAlphaByte b || isSimpleSymExtraByte b

/-- Valid continuation byte of an SMT-LIB 2.6 simple symbol (letter, digit, or extra char). -/
def isSimpleSymContByte (b : UInt8) : Bool :=
  isAlphaByte b || isDigitByte b || isSimpleSymExtraByte b

/-- Delimiter bytes that terminate an unquoted atom token. -/
def isDelimByte (b : UInt8) : Bool :=
  isWsByte b || b == 40 || b == 41 || b == 59 || b == 34 || b == 124

/-- SMT-LIB 2.6 / Eunoia reserved words that cannot stand as unquoted symbols in term/id syntax. -/
def isReservedWord (s : String) : Bool :=
  s == "_" || s == "!" || s == "as" || s == "let" || s == "exists" ||
  s == "forall" || s == "lambda" || s == "match" || s == "par" ||
  s == "NUMERAL" || s == "DECIMAL" || s == "STRING"

/-- Tail-recursive digit check over `rem` consecutive bytes starting at `i`. -/
def allDigitsLoop (bs : ByteArray) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < bs.size then
      if isDigitByte bs[i] then allDigitsLoop bs (i + 1) rem else false
    else false

/-- Check whether `bs[start ..< stop]` consists of one or more ASCII digits. -/
def allDigitsRange (bs : ByteArray) (start stop : Nat) : Bool :=
  if start >= stop || stop > bs.size then false
  else allDigitsLoop bs start (stop - start)

/-- Tail-recursive scan of maximal ASCII digit prefix starting at `i` for up to `rem` bytes. -/
def scanDigitsFrom (bs : ByteArray) (i : Nat) : Nat → Nat
  | 0 => i
  | rem + 1 =>
    if h : i < bs.size then
      if isDigitByte bs[i] then scanDigitsFrom bs (i + 1) rem else i
    else i

/-- Check whether `bs` represents a signed numeric/decimal/rational token starting with `'-'`:
`-<digits>`, `-<digits>.<digits>`, or `-<digits>/<digits>`. -/
def isNegNumericBytes (bs : ByteArray) : Bool :=
  if bs.size < 2 then false
  else if bs[0]! != 45 then false
  else
    let j := scanDigitsFrom bs 1 (bs.size - 1)
    if j == 1 then false
    else if j == bs.size then true
    else
      let sep := bs[j]!
      if sep == 46 || sep == 47 then
        allDigitsRange bs (j + 1) bs.size
      else false

/-- Tail-recursive simple-symbol continuation check over `rem` bytes starting at `i`. -/
def allSimpleSymContLoop (bs : ByteArray) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < bs.size then
      if isSimpleSymContByte bs[i] then allSimpleSymContLoop bs (i + 1) rem else false
    else false

/-- True iff `s` can be printed bare without `|...|` quoting and still lex/parse as a symbol. -/
def isSimpleSymbol (s : String) : Bool :=
  let bs := s.toUTF8
  if bs.size == 0 then false
  else if isReservedWord s then false
  else if !isSimpleSymStartByte bs[0]! then false
  else if isNegNumericBytes bs then false
  else allSimpleSymContLoop bs 1 (bs.size - 1)

/-! ## 3. Identifiers, Sorts, and Literals -/

/-- Index element of an indexed identifier `(_ name idx1 ... idxn)`. -/
inductive Index where
  | num (n : Nat)
  | sym (s : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- SMT-LIB 2.6 identifier: simple `foo` or indexed `(_ op idx1 ...)`. -/
inductive Ident where
  | simple (name : String)
  | indexed (name : String) (indices : List Index)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- SMT-LIB 2.6 + Eunoia sort expression. -/
inductive SmtSort where
  | id (name : Ident)
  | app (name : Ident) (args : List SmtSort)
  deriving Repr, BEq, Inhabited

/-- Sorted variable binding `(x S)` with optional Eunoia parameter attributes (e.g., `:list`). -/
structure SortedVar where
  name : String
  sort : SmtSort
  attrs : List Attr := []
  deriving Repr, BEq, Inhabited

/-- Qualified identifier: bare `id` or sort-ascribed `(as id SmtSort)`. -/
inductive QualIdent where
  | id (name : Ident)
  | as (name : Ident) (sort : SmtSort)
  deriving Repr, BEq, Inhabited

/-- Typed literal values for SMT-LIB 2.6 and Eunoia/CPC. -/
inductive Lit where
  /-- Arbitrary-precision integer numeral (`0`, `42`, `-1`). -/
  | int (val : Int)
  /-- Decimal literal preserving exact fractional digits (`2.6`, `0.05`, `-2.5`). -/
  | dec (neg : Bool) (intPart : Nat) (fracDigits : String)
  /-- Eunoia/CPC rational literal preserving exact numerator/denominator (`5/2`, `-5/2`, `3/1`). -/
  | rat (num : Int) (den : Nat)
  /-- Binary bit-vector literal `#b...` with exact bit-width and unsigned value. -/
  | bvBin (width : Nat) (val : Nat)
  /-- Hexadecimal bit-vector literal `#x...` with nibble count (`width = 4 * nibbles`) and value. -/
  | bvHex (nibbles : Nat) (val : Nat)
  /-- SMT-LIB 2.6 string literal (unescaped content; `""` decoded to `"`). -/
  | str (val : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bit-width of a bit-vector literal (`#b` or `#x`), if applicable. -/
def Lit.bvWidth? : Lit → Option Nat
  | .bvBin w _ => some w
  | .bvHex n _ => some (4 * n)
  | _ => none

/-- Unsigned `Nat` value of a bit-vector literal (`#b` or `#x`), if applicable. -/
def Lit.bvVal? : Lit → Option Nat
  | .bvBin _ v => some v
  | .bvHex _ v => some v
  | _ => none

/-! ## 4. Terms, Binders, and Match Patterns -/

/-- Binder form for Eunoia term-headed binders like `(forall (@list @t2 @t1) body)`. -/
inductive BinderKind where
  | forallK
  | existsK
  | lambdaK
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pattern in an SMT-LIB 2.6 `match` expression. -/
inductive Pattern where
  | var (name : String)
  | ctor (name : String) (args : List String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- SMT-LIB 2.6 + Eunoia/CPC term AST. -/
inductive Term where
  /-- Constant literal (`42`, `-1`, `5/2`, `2.6`, `#b0101`, `#x0f`, `"a"`). -/
  | lit (l : Lit)
  /-- Nullary qualified identifier (`x`, `@t0`, `true`, `(_ bv42 64)`, `(as nil (List Int))`). -/
  | qid (q : QualIdent)
  /-- Standard SMT-LIB application `(f a1 ... an)`, `((_ extract 3 0) x)`, `((as const S) v)`. -/
  | app (fn : QualIdent) (args : List Term)
  /-- Higher-order application whose head is a compound term, e.g. `((lambda ...) 10 3)`. -/
  | hoApp (fn : Term) (args : List Term)
  /-- Local `let` binding `(let ((x1 t1) ...) body)`. -/
  | letE (bindings : List (String × Term)) (body : Term)
  /-- Universal quantifier `(forall ((x1 S1) ...) body)`. -/
  | forallE (vars : List SortedVar) (body : Term)
  /-- Existential quantifier `(exists ((x1 S1) ...) body)`. -/
  | existsE (vars : List SortedVar) (body : Term)
  /-- Lambda abstraction `(lambda ((x1 S1) ...) body)`. -/
  | lambdaE (vars : List SortedVar) (body : Term)
  /-- Eunoia binder with term-level variable list, e.g. `(forall (@list @t2 @t1) body)`. -/
  | binderTerm (kind : BinderKind) (vars : Term) (body : Term)
  /-- Term annotation `(! body :attr1 val1 ...)`. -/
  | annot (body : Term) (attrs : List Attr)
  /-- SMT-LIB 2.6 datatype pattern match `(match scrut ((pat body) ...))`. -/
  | matchE (scrut : Term) (cases : List (Pattern × Term))
  deriving Repr, BEq, Inhabited

/-- Smart constructor for a simple symbol term. -/
def Term.sym (s : String) : Term :=
  .qid (.id (.simple s))

/-- Smart constructor for a simple function application. -/
def Term.call (fn : String) (args : List Term) : Term :=
  .app (.id (.simple fn)) args

/-- True when `t` is an `@`-prefixed Eunoia/CPC shared-term reference (e.g., `@t0`). -/
def Term.isShareRef : Term → Bool
  | .qid (.id (.simple s)) =>
    let bs := s.toUTF8
    bs.size > 0 && bs[0]! == 64
  | _ => false

/-! ## 5. Proof Steps, Rule Declarations, Datatypes, and Commands -/

/-- Payload of a CPC `(step ...)` or `(step-pop ...)` command. -/
structure StepData where
  name : String
  conclusion : Option Term := none
  rule : String
  premises : Option (List String) := none
  args : Option (List Term) := none
  deriving Repr, BEq, Inhabited

/-- Clauses in a Eunoia `(declare-rule ...)` declaration. -/
inductive RuleClause where
  | assumption (term : Term)
  | premises (terms : List Term)
  | premiseList (pat : Term) (op : Term)
  | args (terms : List Term)
  | reqs (pairs : List (Term × Term))
  | conclusion (term : Term)
  | conclusionExplicit (term : Term)
  | flag (keyword : String)
  | other (keyword : String) (value : SExpr)
  deriving Repr, BEq, Inhabited

/-- Datatype selector `(sel SmtSort)`. -/
structure SelectorDecl where
  name : String
  sort : SmtSort
  deriving Repr, BEq, Inhabited

/-- Datatype constructor `(ctor (sel1 S1) ...)`. -/
structure CtorDecl where
  name : String
  selectors : List SelectorDecl
  deriving Repr, BEq, Inhabited

/-- Datatype declaration body, optionally parameterized by `(par (p1 ...) (...))`. -/
structure DatatypeDecl where
  params : List String := []
  ctors : List CtorDecl
  deriving Repr, BEq, Inhabited

/-- Top-level SMT-LIB 2.6 + Eunoia/CPC command. -/
inductive Cmd where
  -- SMT-LIB 2.6 metadata & declarations
  | setLogic (logic : String)
  | setInfo (attr : Attr)
  | setOption (attr : Attr)
  | declareSort (name : String) (arity : Nat)
  | defineSort (name : String) (params : List String) (body : SmtSort)
  | declareConst (name : String) (sort : SmtSort)
  | declareFun (name : String) (argSorts : List SmtSort) (retSort : SmtSort)
  | defineConst (name : String) (sort : SmtSort) (body : Term)
  | defineFun (name : String) (params : List SortedVar) (retSort : SmtSort) (body : Term)
  | defineFunRec (name : String) (params : List SortedVar) (retSort : SmtSort) (body : Term)
  | declareDatatype (name : String) (decl : DatatypeDecl)
  | declareDatatypes (sorts : List (String × Nat)) (decls : List DatatypeDecl)
  -- Assertions, evaluation & solver control
  | assert (term : Term)
  | checkSat
  | checkSatAssuming (assumptions : List Term)
  | getProof
  | getModel
  | getUnsatCore
  | getAssertions
  | getValue (terms : List Term)
  | eval (term : Term)
  | push (levels : Option Nat := none)
  | pop (levels : Option Nat := none)
  | reset
  | resetAssertions
  | echo (msg : String)
  | exit
  -- Eunoia / CPC proof & rule commands
  | includeFile (path : String)
  | define (name : String) (params : List SortedVar) (body : Term)
      (retSort : Option SmtSort := none)
  | assume (name : String) (formula : Term)
  | assumePush (name : String) (formula : Term)
  | step (data : StepData)
  | stepPop (data : StepData)
  | declareRule (name : String) (params : List SortedVar) (clauses : List RuleClause)
  deriving Repr, BEq, Inhabited

/-- True when `cmd` is a CPC `@t`-style zero-argument `define` let-sharing abbreviation. -/
def Cmd.isLetShare : Cmd → Bool
  | .define name [] _ none =>
    let bs := name.toUTF8
    bs.size > 0 && bs[0]! == 64
  | _ => false

/-- Top-level `.smt2` or `.cpc` script. `wrapped = true` records cvc5 `(get-proof)` outer
parentheses `( (cmd1) (cmd2) ... )` for lossless round-tripping. -/
structure Script where
  cmds : List Cmd
  wrapped : Bool := false
  deriving Repr, BEq, Inhabited

end

end LeanQbe.T.Examples.Cpc.Script
