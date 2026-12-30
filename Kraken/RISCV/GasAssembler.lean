module

public import Kraken.RISCV.Encode16

/-!
# Pure-Lean RV32IMC GAS Assembler (`Kraken.RISCV.GasAssembler`)

A clean, fast, pure-Lean two-pass GNU assembler for RV32IMC `.S`/`.inc` sources built
exclusively on the kernel-verified `Kraken.RISCV.Encode16.encode16` and
`Kraken.RISCV.Encode.encode32` codecs.

Pipeline:
1. **C Preprocessor (`preprocess`)**: strips `/* ... */` and `//` comments; handles
   `#include "..."`, `#define NAME [VAL]`, `#ifdef`/`#ifndef`/`#if`/`#elif`/`#else`/`#endif`
   (including `defined(...)`, `&&`, `||`, `!`), and object-like macro token substitution.
2. **GAS Macro & Control Expander (`expandGas`)**: strips `#` line comments; splits labels
   and `;`-separated statements; expands `.include`, `.macro`/`.endm` (positional, default,
   and `param=val` arguments, `\arg`, `\()`, `\@`), `.irp`/`.rept`/`.endr`,
   `.if`/`.elseif`/`.else`/`.endif`, and `.equ`/`.set`.
3. **Iterative Layout & Verified Codegen (`assembleItems`)**: handles `.text`,
   `.section .rodata`, `.globl`/`.global`, `.option rvc`/`.option norvc`,
   `.align`/`.p2align`/`.balign`, `.word`/`.half`/`.hword`/`.2byte`/`.byte`/`.zero`/`.space`,
   numeric local labels (`1:`/`1b`/`1f`), `%hi(expr)`/`%lo(expr)`, RV32IMC pseudo-instructions,
   and LLVM/clang RV32C auto-compression — emitting every legal instruction strictly through
   the verified `encode16` / `encode32` encoder.
-/

public section

namespace Kraken.RISCV.GasAssembler

open Kraken.RISCV

/-! ## Data Structures -/

/-- Target section within an assembled flat image. -/
inductive Section where
  | text
  | rodata
  deriving BEq, DecidableEq, Repr

/-- Assembled output: `.text` bytes, `.rodata` bytes, flat linked image, and symbol table. -/
structure AssembledImage where
  textBytes   : ByteArray
  padBytes    : Nat
  rodataBytes : ByteArray
  rodataBase  : Nat
  imageBytes  : ByteArray
  symbols     : List (String × Nat)
  elfSymbols  : List (String × Nat)

/-! ## String & Character Helpers -/

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isLabelChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '$'

private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r'

private def trimStr (s : String) : String :=
  s.trimAscii.toString

/-- Strip C `/* ... */` block comments (preserving newlines) and `// ...` line comments. -/
private def stripCComments (src : String) : String :=
  let cs := src.toList.toArray
  let rec skipLine (j : Nat) : Nat :=
    if h : j < cs.size then
      if cs[j] == '\n' then j else skipLine (j + 1)
    else j
  termination_by cs.size - j
  let rec go (f i : Nat) (inBlock inStr : Bool) (acc : Array Char) : Array Char :=
    match f with
    | 0 => acc
    | f + 1 =>
      if h : i < cs.size then
        let c := cs[i]
        let nxt := if i + 1 < cs.size then cs[i + 1]! else '\x00'
        if inBlock then
          if c == '*' && nxt == '/' then go f (i + 2) false false acc
          else
            let acc' := if c == '\n' then acc.push '\n' else acc
            go f (i + 1) true false acc'
        else if inStr then
          if c == '\\' && i + 1 < cs.size then
            go f (i + 2) false true ((acc.push c).push nxt)
          else
            go f (i + 1) false (c != '"') (acc.push c)
        else if c == '"' then
          go f (i + 1) false true (acc.push c)
        else if c == '/' && nxt == '*' then
          go f (i + 2) true false (acc.push ' ')
        else if c == '/' && nxt == '/' then
          go f (skipLine (i + 2)) false false acc
        else
          go f (i + 1) false false (acc.push c)
      else acc
  String.ofList (go (cs.size + 1) 0 false false #[]).toList

/-- Strip GAS `#` line comments outside double-quoted strings. -/
private def stripHashComment (line : String) : String :=
  let cs := line.toList.toArray
  let rec go (i : Nat) (inStr : Bool) (acc : Array Char) : Array Char :=
    if h : i < cs.size then
      let c := cs[i]
      if inStr then
        if h1 : c == '\\' && i + 1 < cs.size then
          go (i + 2) true ((acc.push c).push cs[i + 1]!)
        else
          go (i + 1) (c != '"') (acc.push c)
      else if c == '"' then
        go (i + 1) true (acc.push c)
      else if c == '#' then
        acc
      else
        go (i + 1) false (acc.push c)
    else acc
  termination_by cs.size - i
  String.ofList (go 0 false #[]).toList

/-- Split `s` on `sep` outside parentheses and double-quoted strings. -/
private def splitTopLevel (sep : Char) (s : String) : List String :=
  let cs := s.toList.toArray
  let rec go (i : Nat) (depth : Nat) (inStr : Bool) (cur : Array Char)
      (acc : List String) : List String :=
    if h : i < cs.size then
      let c := cs[i]
      if inStr then
        if c == '\\' && i + 1 < cs.size then
          go (i + 2) depth true ((cur.push c).push cs[i + 1]!) acc
        else
          go (i + 1) depth (c != '"') (cur.push c) acc
      else if c == '"' then
        go (i + 1) depth true (cur.push c) acc
      else if c == '(' then
        go (i + 1) (depth + 1) false (cur.push c) acc
      else if c == ')' then
        go (i + 1) (depth - 1) false (cur.push c) acc
      else if c == sep && depth == 0 then
        go (i + 1) 0 false #[] (String.ofList cur.toList :: acc)
      else
        go (i + 1) depth false (cur.push c) acc
    else
      (String.ofList cur.toList :: acc).reverse
  termination_by cs.size - i
  go 0 0 false #[] []

/-- Split off the first whitespace-delimited token and the trimmed remainder. -/
private def splitFirstWord (s : String) : String × String :=
  let t := trimStr s
  let cs := t.toList.toArray
  let rec findEnd (i : Nat) : Nat :=
    if h : i < cs.size then
      if isSpace cs[i] then i else findEnd (i + 1)
    else i
  termination_by cs.size - i
  let k := findEnd 0
  let head := String.ofList (cs.extract 0 k).toList
  let rest := trimStr (String.ofList (cs.extract k cs.size).toList)
  (head, rest)

/-- Extract the quoted filename from `"foo.inc"` or `<foo.inc>`. -/
private def extractQuoted (s : String) : Option String :=
  let t := trimStr s
  let cs := t.toList.toArray
  if cs.size >= 2 && ((cs[0]! == '"' && cs[cs.size - 1]! == '"') ||
      (cs[0]! == '<' && cs[cs.size - 1]! == '>')) then
    some (String.ofList (cs.extract 1 (cs.size - 1)).toList)
  else
    none

/-! ## Integer Expression Evaluator -/

private inductive ExprTok where
  | num (v : Int)
  | ident (s : String)
  | lparen | rparen
  | plus | minus | star | slash | percent
  | shl | shr | amp | pipe | caret | tilde | bang
  | eq | ne | lt | le | gt | ge | land | lor
  deriving BEq, Repr, Inhabited

private def parseDigitsBase (cs : Array Char) (i : Nat) (base : Nat) : Nat × Nat :=
  let rec go (j : Nat) (acc : Nat) : Nat × Nat :=
    if h : j < cs.size then
      let c := cs[j]
      let d? : Option Nat :=
        if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
        else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
        else none
      match d? with
      | some d => if d < base then go (j + 1) (acc * base + d) else (acc, j)
      | none => (acc, j)
    else (acc, j)
  termination_by cs.size - j
  go i 0

private def lexExpr (s : String) : Except String (Array ExprTok) := do
  let cs := s.toList.toArray
  let rec go (fuel i : Nat) (acc : Array ExprTok) : Except String (Array ExprTok) := do
    match fuel with
    | 0 => throw s!"expression lexer fuel exhausted on '{s}'"
    | fuel + 1 =>
      if h : i < cs.size then
        let c := cs[i]
        let nxt := if i + 1 < cs.size then cs[i + 1]! else '\x00'
        if isSpace c then go fuel (i + 1) acc
        else if c.isDigit then
          if c == '0' && (nxt == 'x' || nxt == 'X') then
            let (v, j) := parseDigitsBase cs (i + 2) 16
            go fuel j (acc.push (.num v))
          else if c == '0' && (nxt == 'b' || nxt == 'B') then
            let (v, j) := parseDigitsBase cs (i + 2) 2
            go fuel j (acc.push (.num v))
          else
            let (v, j) := parseDigitsBase cs i 10
            go fuel j (acc.push (.num v))
        else if isLabelChar c && !c.isDigit then
          let rec scanId (j : Nat) : Nat :=
            if hj : j < cs.size then
              if isLabelChar cs[j] then scanId (j + 1) else j
            else j
          termination_by cs.size - j
          let j := scanId (i + 1)
          let id := String.ofList (cs.extract i j).toList
          go fuel j (acc.push (.ident id))
        else if c == '=' && nxt == '=' then go fuel (i + 2) (acc.push .eq)
        else if c == '!' && nxt == '=' then go fuel (i + 2) (acc.push .ne)
        else if c == '<' && nxt == '=' then go fuel (i + 2) (acc.push .le)
        else if c == '>' && nxt == '=' then go fuel (i + 2) (acc.push .ge)
        else if c == '<' && nxt == '<' then go fuel (i + 2) (acc.push .shl)
        else if c == '>' && nxt == '>' then go fuel (i + 2) (acc.push .shr)
        else if c == '&' && nxt == '&' then go fuel (i + 2) (acc.push .land)
        else if c == '|' && nxt == '|' then go fuel (i + 2) (acc.push .lor)
        else if c == '(' then go fuel (i + 1) (acc.push .lparen)
        else if c == ')' then go fuel (i + 1) (acc.push .rparen)
        else if c == '+' then go fuel (i + 1) (acc.push .plus)
        else if c == '-' then go fuel (i + 1) (acc.push .minus)
        else if c == '*' then go fuel (i + 1) (acc.push .star)
        else if c == '/' then go fuel (i + 1) (acc.push .slash)
        else if c == '%' then go fuel (i + 1) (acc.push .percent)
        else if c == '&' then go fuel (i + 1) (acc.push .amp)
        else if c == '|' then go fuel (i + 1) (acc.push .pipe)
        else if c == '^' then go fuel (i + 1) (acc.push .caret)
        else if c == '~' then go fuel (i + 1) (acc.push .tilde)
        else if c == '!' then go fuel (i + 1) (acc.push .bang)
        else if c == '<' then go fuel (i + 1) (acc.push .lt)
        else if c == '>' then go fuel (i + 1) (acc.push .gt)
        else throw s!"unexpected character '{c}' in expression '{s}'"
      else pure acc
  go (cs.size + 1) 0 #[]

private def bitOp32 (f : UInt64 → UInt64 → UInt64) (a b : Int) : Int :=
  let ua : UInt64 := UInt64.ofNat (Int.toNat (a % (2 ^ 64 : Int) + (2 ^ 64 : Int)) % (2 ^ 64))
  let ub : UInt64 := UInt64.ofNat (Int.toNat (b % (2 ^ 64 : Int) + (2 ^ 64 : Int)) % (2 ^ 64))
  Int.ofNat (f ua ub).toNat

private def binOpPrec : ExprTok → Option Nat
  | .lor => some 1
  | .land => some 2
  | .pipe => some 3
  | .caret => some 4
  | .amp => some 5
  | .eq | .ne => some 6
  | .lt | .le | .gt | .ge => some 7
  | .shl | .shr => some 8
  | .plus | .minus => some 9
  | .star | .slash | .percent => some 10
  | _ => none

private def applyBinOp (op : ExprTok) (a b : Int) : Except String Int :=
  match op with
  | .lor => pure (if a != 0 || b != 0 then 1 else 0)
  | .land => pure (if a != 0 && b != 0 then 1 else 0)
  | .pipe => pure (bitOp32 (· ||| ·) a b)
  | .caret => pure (bitOp32 (· ^^^ ·) a b)
  | .amp => pure (bitOp32 (· &&& ·) a b)
  | .eq => pure (if a == b then 1 else 0)
  | .ne => pure (if a != b then 1 else 0)
  | .lt => pure (if a < b then 1 else 0)
  | .le => pure (if a ≤ b then 1 else 0)
  | .gt => pure (if a > b then 1 else 0)
  | .ge => pure (if a ≥ b then 1 else 0)
  | .shl => pure (a * (2 ^ b.toNat : Int))
  | .shr => pure (a / (2 ^ b.toNat : Int))
  | .plus => pure (a + b)
  | .minus => pure (a - b)
  | .star => pure (a * b)
  | .slash => if b == 0 then throw "division by zero" else pure (a / b)
  | .percent => if b == 0 then throw "modulo by zero" else pure (a % b)
  | _ => throw "invalid binary operator"

/-- Precedence-climbing expression evaluator with standard C/GAS precedence. -/
private def evalExprTokens (toks : Array ExprTok) (lookup : String → Option Int)
    (isDef : String → Bool := fun _ => false) : Except String Int := do
  let n := toks.size
  let rec parseExpr (fuel minPrec i : Nat) : Except String (Int × Nat) := do
    match fuel with
    | 0 => throw "expression recursion limit exceeded"
    | fuel + 1 =>
      -- Parse prefix / primary atom
      let (lhs0, j0) ←
        if h : i < n then
          match toks[i] with
          | .num v => pure (v, i + 1)
          | .ident "defined" =>
            if h1 : i + 1 < n then
              match toks[i + 1] with
              | .lparen =>
                if h2 : i + 3 < n then
                  match toks[i + 2]!, toks[i + 3] with
                  | .ident nm, .rparen => pure (if isDef nm then 1 else 0, i + 4)
                  | _, _ => throw "malformed defined(...)"
                else throw "malformed defined(...)"
              | .ident nm => pure (if isDef nm then 1 else 0, i + 2)
              | _ => throw "expected identifier after defined"
            else throw "expected identifier after defined"
          | .ident nm =>
            match lookup nm with
            | some v => pure (v, i + 1)
            | none => throw s!"unknown symbol '{nm}'"
          | .lparen =>
            let (v, j) ← parseExpr fuel 1 (i + 1)
            if hj : j < n then
              if toks[j] == .rparen then pure (v, j + 1)
              else throw "missing ')' in expression"
            else throw "missing ')' in expression"
          | .plus => parseExpr fuel 11 (i + 1)
          | .minus =>
            let (v, j) ← parseExpr fuel 11 (i + 1)
            pure (-v, j)
          | .bang =>
            let (v, j) ← parseExpr fuel 11 (i + 1)
            pure (if v == 0 then 1 else 0, j)
          | .tilde =>
            let (v, j) ← parseExpr fuel 11 (i + 1)
            pure (-v - 1, j)
          | t => throw s!"unexpected token {repr t} in expression"
        else throw "unexpected end of expression"
      -- Precedence-climbing infix loop
      let mut lhs := lhs0
      let mut k := j0
      for _ in List.range n do
        if hk : k < n then
          let op := toks[k]
          match binOpPrec op with
          | some p =>
            if p >= minPrec then
              let (rhs, k') ← parseExpr fuel (p + 1) (k + 1)
              lhs ← applyBinOp op lhs rhs
              k := k'
            else break
          | none => break
        else break
      pure (lhs, k)
  let (v, endIdx) ← parseExpr (n + 16) 1 0
  if endIdx == n then pure v
  else throw s!"trailing tokens in expression at index {endIdx}"

private def evalExpr (s : String) (lookup : String → Option Int := fun _ => none)
    (isDef : String → Bool := fun _ => false) : Except String Int := do
  let toks ← lexExpr s
  evalExprTokens toks lookup isDef

/-! ## Stage 1: C Preprocessor (`#include`, `#define`, `#if*`) -/

private def lookupAssoc {α : Type} (k : String) : List (String × α) → Option α
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupAssoc k rest

/-- Substitute object-like C macros on identifier token boundaries (single level). -/
private def substCppObjOnce (defs : List (String × String)) (line : String) : String × Bool :=
  let cs := line.toList.toArray
  let rec go (f i : Nat) (inStr : Bool) (changed : Bool) (acc : Array Char) :
      Array Char × Bool :=
    match f with
    | 0 => (acc, changed)
    | f + 1 =>
      if h : i < cs.size then
        let c := cs[i]
        if inStr then
          if c == '\\' && i + 1 < cs.size then
            go f (i + 2) true changed ((acc.push c).push cs[i + 1]!)
          else
            go f (i + 1) (c != '"') changed (acc.push c)
        else if c == '"' then
          go f (i + 1) true changed (acc.push c)
        else if isIdentStart c then
          let rec scanId (j : Nat) : Nat :=
            if hj : j < cs.size then
              if isIdentChar cs[j] then scanId (j + 1) else j
            else j
          termination_by cs.size - j
          let j := scanId (i + 1)
          let id := String.ofList (cs.extract i j).toList
          match lookupAssoc id defs with
          | some rep => go f j false true (acc ++ rep.toList.toArray)
          | none => go f j false changed (acc ++ cs.extract i j)
        else
          go f (i + 1) false changed (acc.push c)
      else (acc, changed)
  let (out, changed) := go (cs.size + 1) 0 false false #[]
  (String.ofList out.toList, changed)

/-- Substitute object-like and function-like C macros on identifier token boundaries. -/
private def substCppMacros (defs : List (String × String))
    (fnDefs : List (String × List String × String) := []) (line : String) : String :=
  let rec skipWs (cs : Array Char) (i : Nat) : Nat :=
    if h : i < cs.size then
      if isSpace cs[i] then skipWs cs (i + 1) else i
    else i
  termination_by cs.size - i
  let rec findCloseParen (cs : Array Char) (i depth : Nat) (inStr : Bool) : Option Nat :=
    if h : i < cs.size then
      let c := cs[i]
      if inStr then
        if c == '\\' && i + 1 < cs.size then findCloseParen cs (i + 2) depth true
        else findCloseParen cs (i + 1) depth (c != '"')
      else if c == '"' then findCloseParen cs (i + 1) depth true
      else if c == '(' then findCloseParen cs (i + 1) (depth + 1) false
      else if c == ')' then
        if depth == 0 then some i else findCloseParen cs (i + 1) (depth - 1) false
      else findCloseParen cs (i + 1) depth false
    else none
  termination_by cs.size - i
  let rec pass (fuel : Nat) (s : String) : String :=
    match fuel with
    | 0 => s
    | fuel + 1 =>
      let cs := s.toList.toArray
      let rec go (f i : Nat) (inStr : Bool) (changed : Bool) (acc : Array Char) :
          Array Char × Bool :=
        match f with
        | 0 => (acc, changed)
        | f + 1 =>
          if h : i < cs.size then
            let c := cs[i]
            if inStr then
              if c == '\\' && i + 1 < cs.size then
                go f (i + 2) true changed ((acc.push c).push cs[i + 1]!)
              else
                go f (i + 1) (c != '"') changed (acc.push c)
            else if c == '"' then
              go f (i + 1) true changed (acc.push c)
            else if isIdentStart c then
              let rec scanId (j : Nat) : Nat :=
                if hj : j < cs.size then
                  if isIdentChar cs[j] then scanId (j + 1) else j
                else j
              termination_by cs.size - j
              let j := scanId (i + 1)
              let id := String.ofList (cs.extract i j).toList
              let kOpen := skipWs cs j
              match lookupAssoc id fnDefs with
              | some (params, body) =>
                if hk : kOpen < cs.size then
                  if cs[kOpen] == '(' then
                    match findCloseParen cs (kOpen + 1) 0 false with
                    | some kClose =>
                      let inner := String.ofList (cs.extract (kOpen + 1) kClose).toList
                      let rawArgs :=
                        if trimStr inner == "" && params.isEmpty then []
                        else (splitTopLevel ',' inner).map trimStr
                      let pDefs := params.zip rawArgs
                      let rep := (substCppObjOnce pDefs body).1
                      go f (kClose + 1) false true (acc ++ rep.toList.toArray)
                    | none => go f j false changed (acc ++ cs.extract i j)
                  else
                    match lookupAssoc id defs with
                    | some rep => go f j false true (acc ++ rep.toList.toArray)
                    | none => go f j false changed (acc ++ cs.extract i j)
                else
                  match lookupAssoc id defs with
                  | some rep => go f j false true (acc ++ rep.toList.toArray)
                  | none => go f j false changed (acc ++ cs.extract i j)
              | none =>
                match lookupAssoc id defs with
                | some rep => go f j false true (acc ++ rep.toList.toArray)
                | none => go f j false changed (acc ++ cs.extract i j)
            else
              go f (i + 1) false changed (acc.push c)
          else (acc, changed)
      let (out, changed) := go (cs.size + 1) 0 false false #[]
      let s' := String.ofList out.toList
      if changed then pass fuel s' else s'
  pass 8 line

private structure CppState where
  defs   : List (String × String) := []
  fnDefs : List (String × List String × String) := []
  /-- Conditional stack: `(parentActive, thisActive, branchTaken)`. -/
  conds  : List (Bool × Bool × Bool) := []
  out    : Array String := #[]

private def parseCppDefine (arg : String) :
    Sum (String × String) (String × List String × String) :=
  let t := trimStr arg
  let cs := t.toList.toArray
  let rec scanId (i : Nat) : Nat :=
    if h : i < cs.size then
      if isIdentChar cs[i] then scanId (i + 1) else i
    else i
  termination_by cs.size - i
  let j := scanId 0
  let nm := String.ofList (cs.extract 0 j).toList
  if hj : j < cs.size then
    if cs[j] == '(' then
      let rec findClose (k : Nat) : Option Nat :=
        if hk : k < cs.size then
          if cs[k] == ')' then some k else findClose (k + 1)
        else none
      termination_by cs.size - k
      match findClose (j + 1) with
      | some kClose =>
        let pStr := String.ofList (cs.extract (j + 1) kClose).toList
        let params :=
          if trimStr pStr == "" then []
          else (splitTopLevel ',' pStr).map trimStr
        let body := trimStr (String.ofList (cs.extract (kClose + 1) cs.size).toList)
        Sum.inr (nm, params, body)
      | none =>
        let (n2, v2) := splitFirstWord arg
        Sum.inl (n2, v2)
    else
      let (n2, v2) := splitFirstWord arg
      Sum.inl (n2, v2)
  else
    Sum.inl (nm, "")

private def CppState.isActive (st : CppState) : Bool :=
  match st.conds with
  | [] => true
  | (_, a, _) :: _ => a

private def parseCppDirective (line : String) : Option (String × String) :=
  let t := trimStr line
  if t.startsWith "#" then
    let rest := trimStr (t.drop 1).toString
    let (kw, args) := splitFirstWord rest
    if kw == "include" || kw == "define" || kw == "undef" || kw == "ifdef" ||
        kw == "ifndef" || kw == "if" || kw == "elif" || kw == "else" || kw == "endif" then
      some (kw, args)
    else
      none
  else
    none

private def evalCppCond (defs : List (String × String)) (expr : String) : Except String Bool := do
  let isDef := fun nm => (lookupAssoc nm defs).isSome
  let lookup := fun nm =>
    match lookupAssoc nm defs with
    | some v =>
      match evalExpr v (fun _ => none) isDef with
      | .ok n => some n
      | .error _ => some 0
    | none => some 0
  let v ← evalExpr expr lookup isDef
  pure (v != 0)

/-- Run C preprocessing on `src` with an in-memory map of `#include`d files and initial `-D` defs. -/
private def preprocessCpp (src : String) (includes : List (String × String))
    (initDefs : List (String × String) := []) : Except String (Array String) := do
  let rec runLines (depth : Nat) (lines : List String) (st : CppState) :
      Except String CppState := do
    match depth with
    | 0 => throw "CPP #include depth limit exceeded"
    | depth + 1 =>
      let mut s := st
      for line in lines do
        match parseCppDirective line with
        | some ("ifdef", arg) =>
          let nm := (splitFirstWord arg).1
          let parent := s.isActive
          let take := parent && (lookupAssoc nm s.defs).isSome
          s := { s with conds := (parent, take, take) :: s.conds }
        | some ("ifndef", arg) =>
          let nm := (splitFirstWord arg).1
          let parent := s.isActive
          let take := parent && !(lookupAssoc nm s.defs).isSome
          s := { s with conds := (parent, take, take) :: s.conds }
        | some ("if", arg) =>
          let parent := s.isActive
          let take ← if parent then evalCppCond s.defs arg else pure false
          s := { s with conds := (parent, take, take) :: s.conds }
        | some ("elif", arg) =>
          match s.conds with
          | (parent, _, taken) :: rest =>
            let take ← if parent && !taken then evalCppCond s.defs arg else pure false
            s := { s with conds := (parent, take, taken || take) :: rest }
          | [] => throw "unmatched #elif"
        | some ("else", _) =>
          match s.conds with
          | (parent, _, taken) :: rest =>
            let take := parent && !taken
            s := { s with conds := (parent, take, true) :: rest }
          | [] => throw "unmatched #else"
        | some ("endif", _) =>
          match s.conds with
          | _ :: rest => s := { s with conds := rest }
          | [] => throw "unmatched #endif"
        | some ("define", arg) =>
          if s.isActive then
            match parseCppDefine arg with
            | .inl (nm, val) => s := { s with defs := (nm, val) :: s.defs }
            | .inr (nm, ps, body) => s := { s with fnDefs := (nm, ps, body) :: s.fnDefs }
        | some ("undef", arg) =>
          if s.isActive then
            let nm := (splitFirstWord arg).1
            s := { s with
              defs := s.defs.filter (·.1 != nm)
              fnDefs := s.fnDefs.filter (·.1 != nm) }
        | some ("include", arg) =>
          if s.isActive then
            match extractQuoted arg with
            | none => throw s!"malformed #include: {arg}"
            | some fname =>
              match lookupAssoc fname includes with
              | none => throw s!"missing included file '{fname}'"
              | some incSrc =>
                let incLines := (stripCComments incSrc).splitOn "\n"
                s ← runLines depth incLines s
        | _ =>
          if s.isActive then
            let expanded := substCppMacros s.defs s.fnDefs line
            s := { s with out := s.out.push expanded }
      pure s
  let initLines := (stripCComments src).splitOn "\n"
  let fin ← runLines 32 initLines { defs := initDefs }
  if !fin.conds.isEmpty then throw "unterminated #if/#ifdef block"
  pure fin.out

/-! ## Stage 2: GAS Macro, `.irp`/`.rept`, `.if`, and Statement Expander -/

private structure GasMacro where
  name   : String
  params : List (String × Option String)
  body   : List String

/-- Split a single statement line into `(leadingLabels, restStatement)`. -/
private def splitLeadingLabels (stmt : String) : List String × String :=
  let rec go (fuel : Nat) (s : String) (acc : List String) : List String × String :=
    match fuel with
    | 0 => (acc.reverse, s)
    | fuel + 1 =>
      let t := trimStr s
      let cs := t.toList.toArray
      let n := cs.size
      let rec scanLbl (i : Nat) : Option Nat :=
        if h : i < cs.size then
          let c := cs[i]
          if c == ':' then if i > 0 then some i else none
          else if isLabelChar c then scanLbl (i + 1)
          else none
        else none
      termination_by cs.size - i
      match scanLbl 0 with
      | some k =>
        let lbl := String.ofList (cs.extract 0 k).toList
        let rest := trimStr (String.ofList (cs.extract (k + 1) n).toList)
        go fuel rest (lbl :: acc)
      | none => (acc.reverse, t)
  go 16 stmt []

/-- Parse `.macro name p1, p2=def, ...` header. -/
private def parseMacroHeader (args : String) :
    Except String (String × List (String × Option String)) := do
  let (nm, rest) := splitFirstWord args
  if nm.isEmpty then throw "missing macro name"
  if rest.isEmpty then pure (nm, [])
  else
    let rawParams :=
      if rest.contains ',' then splitTopLevel ',' rest
      else (rest.splitOn " ").filter (fun s => !s.isEmpty)
    let params ← rawParams.mapM fun p => do
      let tp := trimStr p
      if tp.isEmpty then throw s!"empty parameter in .macro {nm}"
      match tp.splitOn "=" with
      | [k] => pure (trimStr k, none)
      | k :: vs => pure (trimStr k, some (trimStr (String.intercalate "=" vs)))
      | [] => throw s!"invalid parameter in .macro {nm}"
    pure (nm, params)

/-- Substitute `\param`, `\()`, and `\@` in a GAS macro/irp body line. -/
private def substGasParams (bindings : List (String × String)) (invId : Nat) (line : String) :
    String :=
  let cs := line.toList.toArray
  let rec go (f i : Nat) (acc : Array Char) : Array Char :=
    match f with
    | 0 => acc
    | f + 1 =>
      if h : i < cs.size then
        let c := cs[i]
        if c == '\\' && i + 1 < cs.size then
          let nxt := cs[i + 1]!
          if nxt == '@' then
            go f (i + 2) (acc ++ (toString invId).toList.toArray)
          else if nxt == '(' && i + 2 < cs.size && cs[i + 2]! == ')' then
            go f (i + 3) acc
          else if isIdentStart nxt then
            let rec scanId (j : Nat) : Nat :=
              if hj : j < cs.size then
                if isIdentChar cs[j] then scanId (j + 1) else j
              else j
            termination_by cs.size - j
            let j := scanId (i + 2)
            let id := String.ofList (cs.extract (i + 1) j).toList
            match lookupAssoc id bindings with
            | some v => go f j (acc ++ v.toList.toArray)
            | none => go f j (acc ++ cs.extract i j)
          else
            go f (i + 1) (acc.push c)
        else
          go f (i + 1) (acc.push c)
      else acc
  String.ofList (go (cs.size + 1) 0 #[]).toList

private structure GasExpState where
  macros : List (String × GasMacro) := []
  equs   : List (String × Int) := []
  nextId : Nat := 0
  out    : Array String := #[]

private def evalGasExpr (equs : List (String × Int)) (expr : String) : Except String Int :=
  evalExpr expr (fun nm => lookupAssoc nm equs)

/-- Collect lines inside a balanced `.if`/`.endif` or `.irp`/`.rept`/`.endr` block. -/
private def collectBlock (openKws closeKw : List String) (rest : List String) :
    Except String (List String × List String) := do
  let rec go (depth : Nat) (ls : List String) (acc : List String) :
      Except String (List String × List String) :=
    match ls with
    | [] => throw s!"unterminated block (expected {closeKw})"
    | l :: tl =>
      let (_, stmt) := splitLeadingLabels l
      let (kw, _) := splitFirstWord stmt
      let kwl := kw.toLower
      if openKws.contains kwl then
        go (depth + 1) tl (l :: acc)
      else if closeKw.contains kwl then
        if depth == 0 then pure (acc.reverse, tl)
        else go (depth - 1) tl (l :: acc)
      else
        go depth tl (l :: acc)
  go 0 rest []

/-- Split a `.if` block body into conditional branches `[(cond?, lines)]`. -/
private def splitIfBranches (initCond : String) (body : List String) :
    List (Option String × List String) :=
  let rec go (depth : Nat) (ls : List String) (curCond : Option String) (cur : List String)
      (acc : List (Option String × List String)) : List (Option String × List String) :=
    match ls with
    | [] => ((curCond, cur.reverse) :: acc).reverse
    | l :: tl =>
      let (_, stmt) := splitLeadingLabels l
      let (kw, rest) := splitFirstWord stmt
      let kwl := kw.toLower
      if kwl == ".if" || kwl == ".ifdef" || kwl == ".ifndef" then
        go (depth + 1) tl curCond (l :: cur) acc
      else if kwl == ".endif" then
        go (depth - 1) tl curCond (l :: cur) acc
      else if depth == 0 && kwl == ".elseif" then
        go 0 tl (some rest) [] ((curCond, cur.reverse) :: acc)
      else if depth == 0 && kwl == ".else" then
        go 0 tl none [] ((curCond, cur.reverse) :: acc)
      else
        go depth tl curCond (l :: cur) acc
  go 0 body (some initCond) [] []

/-- Expand GAS macros, `.irp`, `.rept`, `.if`, `.equ`/`.set`, `.include`, labels, and `;`. -/
private def expandGasLines (lines : List String) (includes : List (String × String)) :
    Except String (Array String × List (String × Int)) := do
  -- Split comments and `;` statements up front on raw preprocessed lines.
  let splitLine (raw : String) : List String :=
    let noCmt := trimStr (stripHashComment raw)
    if noCmt.isEmpty then []
    else
      (splitTopLevel ';' noCmt).map trimStr |>.filter (fun s => !s.isEmpty)
  let rec run (fuel : Nat) (ls : List String) (st : GasExpState) :
      Except String GasExpState := do
    match fuel with
    | 0 => throw "GAS macro expansion depth limit exceeded"
    | fuel + 1 =>
      match ls with
      | [] => pure st
      | line :: tl =>
        let (lbls, stmt) := splitLeadingLabels line
        let mut s := st
        for lbl in lbls do
          s := { s with out := s.out.push (lbl ++ ":") }
        if stmt.isEmpty then
          run fuel tl s
        else
          let (kw, args) := splitFirstWord stmt
          let kwl := kw.toLower
          if kwl == ".macro" then
            let (nm, params) ← parseMacroHeader args
            let (body, after) ← collectBlock [".macro"] [".endm"] tl
            let m : GasMacro := { name := nm, params := params, body := body }
            run fuel after { s with macros := (nm, m) :: s.macros }
          else if kwl == ".irp" then
            let parts := (splitTopLevel ',' args).map trimStr
            match parts with
            | [] => throw "malformed .irp directive"
            | var :: vals =>
              let (body, after) ← collectBlock [".irp", ".rept"] [".endr"] tl
              let mut s' := s
              for v in vals do
                let sub := body.map (substGasParams [(var, v)] s'.nextId)
                s' := { s' with nextId := s'.nextId + 1 }
                s' ← run fuel (sub.flatMap splitLine) s'
              run fuel after s'
          else if kwl == ".rept" then
            let cnt ← evalGasExpr s.equs args
            let (body, after) ← collectBlock [".irp", ".rept"] [".endr"] tl
            let mut s' := s
            for _ in List.range cnt.toNat do
              s' ← run fuel (body.flatMap splitLine) s'
            run fuel after s'
          else if kwl == ".if" then
            let (body, after) ← collectBlock [".if", ".ifdef", ".ifndef"] [".endif"] tl
            let branches := splitIfBranches args body
            let rec pickBranch : List (Option String × List String) → Except String (List String)
              | [] => pure []
              | (none, bls) :: _ => pure bls
              | (some cond, bls) :: rest => do
                let v ← evalGasExpr s.equs cond
                if v != 0 then pure bls else pickBranch rest
            let chosen ← pickBranch branches
            let s' ← run fuel (chosen.flatMap splitLine) s
            run fuel after s'
          else if kwl == ".equ" || kwl == ".set" then
            match (splitTopLevel ',' args).map trimStr with
            | [nm, expr] =>
              let v ← evalGasExpr s.equs expr
              run fuel tl { s with equs := (nm, v) :: s.equs }
            | _ => throw s!"malformed {kw}: {args}"
          else if kwl == ".include" then
            match extractQuoted args with
            | none => throw s!"malformed .include: {args}"
            | some fname =>
              match lookupAssoc fname includes with
              | none => throw s!"missing included file '{fname}'"
              | some incSrc =>
                let incLines := (stripCComments incSrc).splitOn "\n" |>.flatMap splitLine
                let s' ← run fuel incLines s
                run fuel tl s'
          else
            match lookupAssoc kw s.macros with
            | some mac =>
              let rawArgs :=
                if args.isEmpty then []
                else (splitTopLevel ',' args).map trimStr
              let invId := s.nextId
              -- Bind positional and optional `name=val` arguments, falling back to defaults.
              let mut posArgs : List String := []
              let mut namedArgs : List (String × String) := []
              for a in rawArgs do
                match a.splitOn "=" with
                | k :: v :: vs =>
                  let tk := trimStr k
                  if mac.params.any (·.1 == tk) then
                    namedArgs := (tk, trimStr (String.intercalate "=" (v :: vs))) :: namedArgs
                  else
                    posArgs := posArgs ++ [a]
                | _ => posArgs := posArgs ++ [a]
              let mut bindings : List (String × String) := []
              let mut idx := 0
              for (pnm, pdef) in mac.params do
                match lookupAssoc pnm namedArgs with
                | some v => bindings := (pnm, v) :: bindings
                | none =>
                  if idx < posArgs.length then
                    bindings := (pnm, posArgs[idx]!) :: bindings
                    idx := idx + 1
                  else
                    match pdef with
                    | some d => bindings := (pnm, d) :: bindings
                    | none => bindings := (pnm, "") :: bindings
              let expanded := mac.body.map (substGasParams bindings invId) |>.flatMap splitLine
              let s' ← run fuel expanded { s with nextId := invId + 1 }
              run fuel tl s'
            | none =>
              run fuel tl { s with out := s.out.push stmt }
  let flat := lines.flatMap splitLine
  let fin ← run 200000 flat {}
  pure (fin.out, fin.equs)

/-! ## Stage 3: Register, Operand, & Instruction Parsing -/

/-- Parse any RISC-V ABI or numeric register name (`x0`..`x31`, `zero`, `ra`, `sp`, etc.). -/
def parseReg (s : String) : Option Reg :=
  match (trimStr s).toLower with
  | "x0"  | "zero" => some .x0
  | "x1"  | "ra"   => some .x1
  | "x2"  | "sp"   => some .x2
  | "x3"  | "gp"   => some .x3
  | "x4"  | "tp"   => some .x4
  | "x5"  | "t0"   => some .x5
  | "x6"  | "t1"   => some .x6
  | "x7"  | "t2"   => some .x7
  | "x8"  | "s0" | "fp" => some .x8
  | "x9"  | "s1"   => some .x9
  | "x10" | "a0"   => some .x10
  | "x11" | "a1"   => some .x11
  | "x12" | "a2"   => some .x12
  | "x13" | "a3"   => some .x13
  | "x14" | "a4"   => some .x14
  | "x15" | "a5"   => some .x15
  | "x16" | "a6"   => some .x16
  | "x17" | "a7"   => some .x17
  | "x18" | "s2"   => some .x18
  | "x19" | "s3"   => some .x19
  | "x20" | "s4"   => some .x20
  | "x21" | "s5"   => some .x21
  | "x22" | "s6"   => some .x22
  | "x23" | "s7"   => some .x23
  | "x24" | "s8"   => some .x24
  | "x25" | "s9"   => some .x25
  | "x26" | "s10"  => some .x26
  | "x27" | "s11"  => some .x27
  | "x28" | "t3"   => some .x28
  | "x29" | "t4"   => some .x29
  | "x30" | "t5"   => some .x30
  | "x31" | "t6"   => some .x31
  | _ => none

private def parseRegE (s : String) : Except String Reg :=
  match parseReg s with
  | some r => pure r
  | none => throw s!"invalid register '{s}'"

/-- Parse a memory operand `offset(base)` (including `(expr)(base)` or `(base)`). -/
private def parseMemOp (s : String) : Except String (String × Reg) := do
  let t := trimStr s
  let cs := t.toList.toArray
  let n := cs.size
  if n < 3 || cs[n - 1]! != ')' then
    throw s!"invalid memory operand '{s}'"
  let rec findLastOpen : Nat → Option Nat
    | 0 => if cs[0]! == '(' then some 0 else none
    | k + 1 => if cs[k + 1]! == '(' then some (k + 1) else findLastOpen k
  match findLastOpen (n - 2) with
  | none => throw s!"missing '(' in memory operand '{s}'"
  | some k =>
    let offStr := trimStr (String.ofList (cs.extract 0 k).toList)
    let regStr := trimStr (String.ofList (cs.extract (k + 1) (n - 1)).toList)
    let base ← parseRegE regStr
    pure (if offStr.isEmpty then "0" else offStr, base)

/-- Relocation modifier on an immediate operand. -/
private inductive RelocMod where
  | none
  | hi (expr : String)
  | lo (expr : String)
  | pcrelHi (expr : String)
  | pcrelLo (lbl : String)
  deriving Repr

private def parseRelocExpr (s : String) : RelocMod :=
  let t := trimStr s
  if t.startsWith "%pcrel_hi(" && t.endsWith ")" then
    .pcrelHi (trimStr ((t.drop 10).dropEnd 1).toString)
  else if t.startsWith "%pcrel_lo(" && t.endsWith ")" then
    .pcrelLo (trimStr ((t.drop 10).dropEnd 1).toString)
  else if t.startsWith "%hi(" && t.endsWith ")" then
    .hi (trimStr ((t.drop 4).dropEnd 1).toString)
  else if t.startsWith "%lo(" && t.endsWith ")" then
    .lo (trimStr ((t.drop 4).dropEnd 1).toString)
  else
    .none

/-- Check if a string is a numeric local label definition (all digits). -/
private def isNumLabel (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

/-- Check if a string is a numeric local label reference (`1b`, `2f`, `93f`, etc.). -/
private def parseNumLabelRef (s : String) : Option (Nat × Bool) :=
  let t := trimStr s
  let cs := t.toList.toArray
  if cs.size >= 2 then
    let last := cs[cs.size - 1]!
    if last == 'b' || last == 'f' then
      let numStr := String.ofList (cs.extract 0 (cs.size - 1)).toList
      if numStr.all Char.isDigit then
        numStr.toNat?.map fun k => (k, last == 'f')
      else none
    else none
  else none

/-- Parsed assembly item inside a section. -/
private inductive AsmItem where
  | label (name : String)
  | numLabel (num : Nat)
  | align (bytes : Nat) (rvc : Bool)
  | org (addr : Nat)
  | wordData (exprs : List String)
  | halfData (exprs : List String)
  | byteData (exprs : List String)
  | zeroData (count : Nat) (fill : UInt8)
  | cUnimp
  | laPseudo (rd : Reg) (sym : String)
  | callPseudo (sym : String)
  | instr (mnemonic : String) (args : List String) (rvc : Bool)
  deriving Repr, Inhabited

/-- Parse expanded GAS statements into `.text` and `.rodata` item arrays plus `.globl` set. -/
private def parseItems (stmts : Array String) (equs : List (String × Int)) :
    Except String (Array AsmItem × Array AsmItem × List String) := do
  let mut curSec := Section.text
  let mut rvc := true
  let mut rvcStack : List Bool := []
  let mut textItems : Array AsmItem := #[]
  let mut roItems : Array AsmItem := #[]
  let mut globals : List String := []
  for stmt in stmts do
    let t := trimStr stmt
    if t.isEmpty then continue
    let mut emit? : Option AsmItem := none
    if t.endsWith ":" then
      let lbl := trimStr (t.dropEnd 1).toString
      emit? := some (if isNumLabel lbl then .numLabel (lbl.toNat!) else .label lbl)
    else
      let (kw, rest) := splitFirstWord t
      let kwl := kw.toLower
      if kwl == ".text" then
        curSec := .text
      else if kwl == ".rodata" then
        curSec := .rodata
      else if kwl == ".section" then
        let secName := (splitTopLevel ',' rest).headD "" |> trimStr
        if secName.startsWith ".rodata" then curSec := .rodata
        else if secName.startsWith ".text" then curSec := .text
        else throw s!"unsupported section '{secName}'"
      else if kwl == ".globl" || kwl == ".global" then
        for sym in (splitTopLevel ',' rest).map trimStr do
          if !sym.isEmpty then globals := sym :: globals
      else if kwl == ".option" then
        let opt := (splitFirstWord rest).1.toLower
        if opt == "rvc" then rvc := true
        else if opt == "norvc" then rvc := false
        else if opt == "push" then rvcStack := rvc :: rvcStack
        else if opt == "pop" then
          match rvcStack with
          | prev :: tl =>
            rvc := prev
            rvcStack := tl
          | [] => pure ()
      else if kwl == ".align" || kwl == ".p2align" then
        let p ← evalGasExpr equs ((splitTopLevel ',' rest).headD "0" |> trimStr)
        emit? := some (.align (2 ^ p.toNat) rvc)
      else if kwl == ".balign" then
        let bytes ← evalGasExpr equs ((splitTopLevel ',' rest).headD "1" |> trimStr)
        emit? := some (.align bytes.toNat rvc)
      else if kwl == ".org" then
        let addr ← evalGasExpr equs ((splitTopLevel ',' rest).headD "0" |> trimStr)
        emit? := some (.org addr.toNat)
      else if kwl == ".word" || kwl == ".4byte" then
        let exprs := (splitTopLevel ',' rest).map trimStr |>.filter (fun s => !s.isEmpty)
        emit? := some (.wordData exprs)
      else if kwl == ".half" || kwl == ".hword" || kwl == ".2byte" then
        let exprs := (splitTopLevel ',' rest).map trimStr |>.filter (fun s => !s.isEmpty)
        emit? := some (.halfData exprs)
      else if kwl == ".byte" then
        let exprs := (splitTopLevel ',' rest).map trimStr |>.filter (fun s => !s.isEmpty)
        emit? := some (.byteData exprs)
      else if kwl == ".zero" || kwl == ".space" then
        let parts := (splitTopLevel ',' rest).map trimStr
        let cnt ← evalGasExpr equs (parts.headD "0")
        let fill ← if parts.length >= 2 then evalGasExpr equs parts[1]! else pure 0
        emit? := some (.zeroData cnt.toNat (UInt8.ofNat fill.toNat))
      else if kwl == ".type" || kwl == ".size" || kwl == ".file" || kwl == ".loc" then
        continue
      else if kwl == "c.unimp" then
        emit? := some .cUnimp
      else if kwl == "la" then
        match (splitTopLevel ',' rest).map trimStr with
        | [rStr, sym] =>
          let rd ← parseRegE rStr
          emit? := some (.laPseudo rd sym)
        | _ => throw s!"malformed la: {t}"
      else if kwl == "call" then
        emit? := some (.callPseudo (trimStr rest))
      else
        let args :=
          if rest.isEmpty then []
          else (splitTopLevel ',' rest).map trimStr
        emit? := some (.instr kwl args rvc)
    if let some it := emit? then
      match curSec with
      | .text => textItems := textItems.push it
      | .rodata => roItems := roItems.push it
  pure (textItems, roItems, globals)

/-! ## Stage 4: RV32IMC Canonicalization & Verified Instruction Lowering -/

private def signExtend12 (x : Int) : Int :=
  let m := ((x % 4096) + 4096) % 4096
  if m >= 2048 then m - 4096 else m

private def signExtend32 (x : Int) : Int :=
  let m := ((x % (2 ^ 32 : Int)) + (2 ^ 32 : Int)) % (2 ^ 32 : Int)
  if m >= (2 ^ 31 : Int) then m - (2 ^ 32 : Int) else m

private def splitHiLo (addr : Int) : Int × Int :=
  let lo := signExtend12 addr
  let hi := (((addr - lo) / 4096) % (2 ^ 20 : Int) + (2 ^ 20 : Int)) % (2 ^ 20 : Int)
  (hi, lo)

/-- Check if `v32` is representable as `c.li rd, imm6; c.slli rd, shamt` (LLVM `RISCVMatInt`:
strips all trailing zeros via `ctz`, then checks `isInt<6>(v32 >> ctz)`). -/
private def tryCLiCSlli (v32 : Int) : Option (Int × Nat) :=
  let rec go (sh : Nat) : Option (Int × Nat) :=
    if sh > 31 then none
    else
      let d : Int := 2 ^ sh
      if v32 % d == 0 then
        let k := v32 / d
        if k % 2 != 0 then
          if -32 ≤ k && k < 32 then some (k, sh) else none
        else go (sh + 1)
      else none
  termination_by 32 - sh
  if (v32 % 4096) == 0 then none else go 1

/-- Apply LLVM/clang's RV32C commutative & alias canonicalizations before calling verified
`encode16 .RV32`. Preserves exact RV32I semantics. -/
def clangCanonicalizeForRvc (ins : Instr) : Instr :=
  match ins.op with
  | .ADDI rd rs1 (.int64 i) =>
    if i == 0 && rd != .x0 && rs1 != .x0 then ⟨.ADD rd .x0 rs1⟩ else ins
  | .ADD rd rs1 rs2 =>
    if rd != .x0 && rs1 != .x0 then
      if rs2 == .x0 then ⟨.ADD rd .x0 rs1⟩
      else if rs2 == rd && rs1 != rd then ⟨.ADD rd rd rs1⟩
      else ins
    else ins
  | .XOR rd rs1 rs2 =>
    if rs2 == rd && rs1 != rd && rd.toPrime?.isSome && rs1.toPrime?.isSome then
      ⟨.XOR rd rd rs1⟩
    else ins
  | .OR rd rs1 rs2 =>
    if rs2 == rd && rs1 != rd && rd.toPrime?.isSome && rs1.toPrime?.isSome then
      ⟨.OR rd rd rs1⟩
    else ins
  | .AND rd rs1 rs2 =>
    if rs2 == rd && rs1 != rd && rd.toPrime?.isSome && rs1.toPrime?.isSome then
      ⟨.AND rd rd rs1⟩
    else ins
  | .BEQ .x0 rs2 tgt =>
    if rs2.toPrime?.isSome then ⟨.BEQ rs2 .x0 tgt⟩ else ins
  | .BNE .x0 rs2 tgt =>
    if rs2.toPrime?.isSome then ⟨.BNE rs2 .x0 tgt⟩ else ins
  | _ => ins

/-- Encode a single `Instr` via the verified `encodeHalfwordsWithRvc .RV32`, applying clang's
RV32C canonicalization when `rvc = true` and `allowCompress = true`. -/
private def encodeInstrVerified (rvc allowCompress : Bool) (ins : Instr) :
    Except String (List (BitVec 16)) :=
  let ins' := if rvc && allowCompress then clangCanonicalizeForRvc ins else ins
  match encodeHalfwordsWithRvc .RV32 (rvc && allowCompress) ins' with
  | some hws => pure hws
  | none => throw s!"failed to encode instruction {repr ins'}"

/-- Resolve a numeric local label reference (`1b`, `2f`) to its byte address. -/
private def resolveNumLabelAddr (num : Nat) (isFwd : Bool) (itemIdx : Nat)
    (numLabels : Array (Nat × Nat × Nat)) : Except String Nat := do
  if isFwd then
    match numLabels.find? (fun (idx, k, _) => k == num && idx > itemIdx) with
    | some (_, _, addr) => pure addr
    | none => throw s!"unresolved forward numeric label {num}f"
  else
    let mut best : Option Nat := none
    for (idx, k, addr) in numLabels do
      if k == num && idx ≤ itemIdx then best := some addr
    match best with
    | some addr => pure addr
    | none => throw s!"unresolved backward numeric label {num}b"

/-- Resolve a branch/jump target expression to a PC-relative byte offset. -/
private def resolveTargetOffset (expr : String) (itemIdx : Nat) (pc : Nat)
    (symAddr : String → Option Nat) (numLabels : Array (Nat × Nat × Nat))
    (equs : List (String × Int)) : Except String Int := do
  match parseNumLabelRef expr with
  | some (num, isFwd) =>
    let addr ← resolveNumLabelAddr num isFwd itemIdx numLabels
    pure ((addr : Int) - (pc : Int))
  | none =>
    let lookup (nm : String) : Option Int :=
      match symAddr nm with
      | some a => some (a : Int)
      | none => lookupAssoc nm equs
    let target ← evalExpr expr lookup
    pure (target - (pc : Int))

/-- Lower a parsed instruction (mnemonic + operands) to verified halfwords at `(itemIdx, pc)`. -/
private def lowerInstr (mn : String) (args : List String) (rvc : Bool) (itemIdx pc : Nat)
    (symAddr : String → Option Nat) (numLabels : Array (Nat × Nat × Nat))
    (equs : List (String × Int)) (allowRelocCompress : Bool := false)
    (pcrelTargets : Nat → Option String := fun _ => none) :
    Except String (List (BitVec 16)) := do
  let lookupSym (nm : String) : Option Int :=
    match symAddr nm with
    | some a => some (a : Int)
    | none => lookupAssoc nm equs
  let evalImm (e : String) : Except String Int := evalExpr e lookupSym
  let evalPcrelLo (lbl : String) : Except String Int := do
    let auipcPc ← match parseNumLabelRef lbl with
      | some (num, isFwd) => resolveNumLabelAddr num isFwd itemIdx numLabels
      | none =>
        match symAddr lbl with
        | some a => pure a
        | none => throw s!"unknown %pcrel_lo label '{lbl}'"
    match pcrelTargets auipcPc with
    | none => pure 0
    | some targetExpr =>
      let target ← evalImm targetExpr
      let (_, lo) := splitHiLo (target - (auipcPc : Int))
      pure lo
  let evalTarget (e : String) : Except String Int :=
    resolveTargetOffset e itemIdx pc symAddr numLabels equs
  let enc (ins : Instr) (allowC : Bool := true) := encodeInstrVerified rvc allowC ins
  let enc16Only (ins : Instr) : Except String (List (BitVec 16)) :=
    match encode16 .RV32 ins with
    | some h => pure [h]
    | none => throw s!"instruction '{mn}' is not RV32C-encodable: {repr ins}"
  let reg2 (a b : String) (f : Reg → Reg → Operation) (allowC : Bool := true) := do
    let r1 ← parseRegE a
    let r2 ← parseRegE b
    enc ⟨f r1 r2⟩ allowC
  let reg3 (a b c : String) (f : Reg → Reg → Reg → Operation) (allowC : Bool := false) := do
    let r1 ← parseRegE a
    let r2 ← parseRegE b
    let r3 ← parseRegE c
    enc ⟨f r1 r2 r3⟩ allowC
  let reg2Imm (a b imm : String) (f : Reg → Reg → ConstExpr → Operation)
      (allowC : Bool := false) := do
    let r1 ← parseRegE a
    let r2 ← parseRegE b
    let v ← evalImm imm
    enc ⟨f r1 r2 (.int64 (Int64.ofInt v))⟩ allowC
  let reg2Sh (a b sh : String) (f : Reg → Reg → Nat → Operation) := do
    let r1 ← parseRegE a
    let r2 ← parseRegE b
    let v ← evalImm sh
    enc ⟨f r1 r2 v.toNat⟩
  let branch2 (a b tgt : String) (f : Reg → Reg → ConstExpr → Operation) := do
    let r1 ← parseRegE a
    let r2 ← parseRegE b
    let d ← evalTarget tgt
    enc ⟨f r1 r2 (.int64 (Int64.ofInt d))⟩
  let branch1 (a tgt : String) (f : Reg → ConstExpr → Operation) := do
    let r1 ← parseRegE a
    let d ← evalTarget tgt
    enc ⟨f r1 (.int64 (Int64.ofInt d))⟩
  let memOp (r m : String) (f : Reg → MemExpr → Operation) (allowC : Bool := false) := do
    let reg ← parseRegE r
    let (offS, base) ← parseMemOp m
    let off ← evalImm offS
    enc ⟨f reg { base := base, offset := .int64 (Int64.ofInt off) }⟩ allowC
  let cReg2 (a b : String) (f : Reg → Reg → Operation) := do
    let r1 ← parseRegE a
    let r2 ← parseRegE b
    enc16Only ⟨f r1 r2⟩
  let cMem (r m : String) (f : Reg → MemExpr → Operation) := do
    let reg ← parseRegE r
    let (offS, base) ← parseMemOp m
    let off ← evalImm offS
    enc16Only ⟨f reg { base := base, offset := .int64 (Int64.ofInt off) }⟩
  match mn, args with
  -- Pseudo-instructions
  | "nop", [] => enc ⟨.ADDI .x0 .x0 (.int64 0)⟩
  | "c.nop", [] => enc16Only ⟨.ADDI .x0 .x0 (.int64 0)⟩
  | "ret", [] => enc ⟨.JALR .x0 .x1 (.int64 0)⟩
  | "ebreak", [] => enc ⟨.EBREAK⟩
  | "c.ebreak", [] => enc16Only ⟨.EBREAK⟩
  | "ecall", [] => enc ⟨.ECALL⟩ false
  | "fence.i", [] => enc ⟨.FENCE_I⟩ false
  | "mv", [rdS, rsS] => reg2 rdS rsS (fun rd rs => .ADDI rd rs (.int64 0))
  | "not", [rdS, rsS] => reg2 rdS rsS (fun rd rs => .XORI rd rs (.int64 (-1)))
  | "neg", [rdS, rsS] => reg2 rdS rsS (fun rd rs => .SUB rd .x0 rs)
  | "seqz", [rdS, rsS] => reg2 rdS rsS (fun rd rs => .SLTIU rd rs (.int64 1))
  | "snez", [rdS, rsS] => reg2 rdS rsS (fun rd rs => .SLTU rd .x0 rs)
  | "sltz", [rdS, rsS] => reg2 rdS rsS (fun rd rs => .SLT rd rs .x0)
  | "sgtz", [rdS, rsS] => reg2 rdS rsS (fun rd rs => .SLT rd .x0 rs)
  | "li", [rdS, immS] =>
    let rd ← parseRegE rdS
    let v ← evalImm immS
    let v32 := signExtend32 v
    if -2048 ≤ v32 && v32 < 2048 then
      enc ⟨.ADDI rd .x0 (.int64 (Int64.ofInt v32))⟩
    else
      match if rd != .x0 then tryCLiCSlli v32 else none with
      | some (k, sh) =>
        let h1 ← enc ⟨.ADDI rd .x0 (.int64 (Int64.ofInt k))⟩
        let h2 ← enc ⟨.SLLI rd rd sh⟩
        pure (h1 ++ h2)
      | none =>
        let (hi, lo) := splitHiLo v32
        let h1 ← enc ⟨.LUI rd (.int64 (Int64.ofInt hi))⟩
        if lo == 0 then pure h1
        else
          let h2 ← enc ⟨.ADDI rd rd (.int64 (Int64.ofInt lo))⟩
          pure (h1 ++ h2)
  | "j", [tgt] =>
    let d ← evalTarget tgt
    enc ⟨.JAL .x0 (.int64 (Int64.ofInt d))⟩
  | "jr", [rsS] =>
    let rs ← parseRegE rsS
    enc ⟨.JALR .x0 rs (.int64 0)⟩
  | "jal", [tgt] =>
    let d ← evalTarget tgt
    enc ⟨.JAL .x1 (.int64 (Int64.ofInt d))⟩
  | "jal", [rdS, tgt] => branch1 rdS tgt .JAL
  | "jalr", [rsS] =>
    let rs ← parseRegE rsS
    enc ⟨.JALR .x1 rs (.int64 0)⟩
  | "jalr", [rdS, rsS] =>
    let rd ← parseRegE rdS
    match parseMemOp rsS with
    | .ok (offS, base) =>
      let off ← evalImm offS
      enc ⟨.JALR rd base (.int64 (Int64.ofInt off))⟩
    | .error _ =>
      let rs ← parseRegE rsS
      enc ⟨.JALR rd rs (.int64 0)⟩
  | "jalr", [rdS, rsS, offS] => reg2Imm rdS rsS offS .JALR true
  -- Upper immediates
  | "lui", [rdS, immS] =>
    let rd ← parseRegE rdS
    match parseRelocExpr immS with
    | .hi expr =>
      let target ← evalImm expr
      let (hi, _) := splitHiLo target
      enc ⟨.LUI rd (.int64 (Int64.ofInt hi))⟩ allowRelocCompress
    | _ =>
      let v ← evalImm immS
      let u := ((v % (2 ^ 20 : Int)) + (2 ^ 20 : Int)) % (2 ^ 20 : Int)
      enc ⟨.LUI rd (.int64 (Int64.ofInt u))⟩
  | "auipc", [rdS, immS] =>
    let rd ← parseRegE rdS
    match parseRelocExpr immS with
    | .pcrelHi expr =>
      let target ← evalImm expr
      let (hi, _) := splitHiLo (target - (pc : Int))
      enc ⟨.AUIPC rd (.int64 (Int64.ofInt hi))⟩ false
    | _ =>
      let v ← evalImm immS
      let u := ((v % (2 ^ 20 : Int)) + (2 ^ 20 : Int)) % (2 ^ 20 : Int)
      enc ⟨.AUIPC rd (.int64 (Int64.ofInt u))⟩ false
  -- Branches (base + pseudo)
  | "beq", [r1, r2, tgt] => branch2 r1 r2 tgt .BEQ
  | "bne", [r1, r2, tgt] => branch2 r1 r2 tgt .BNE
  | "blt", [r1, r2, tgt] => branch2 r1 r2 tgt .BLT
  | "bge", [r1, r2, tgt] => branch2 r1 r2 tgt .BGE
  | "bltu", [r1, r2, tgt] => branch2 r1 r2 tgt .BLTU
  | "bgeu", [r1, r2, tgt] => branch2 r1 r2 tgt .BGEU
  | "beqz", [r1, tgt] => branch1 r1 tgt (fun rs d => .BEQ rs .x0 d)
  | "bnez", [r1, tgt] => branch1 r1 tgt (fun rs d => .BNE rs .x0 d)
  | "blez", [r1, tgt] => branch1 r1 tgt (fun rs d => .BGE .x0 rs d)
  | "bgez", [r1, tgt] => branch1 r1 tgt (fun rs d => .BGE rs .x0 d)
  | "bltz", [r1, tgt] => branch1 r1 tgt (fun rs d => .BLT rs .x0 d)
  | "bgtz", [r1, tgt] => branch1 r1 tgt (fun rs d => .BLT .x0 rs d)
  | "bgt", [r1, r2, tgt] => branch2 r2 r1 tgt .BLT
  | "ble", [r1, r2, tgt] => branch2 r2 r1 tgt .BGE
  | "bgtu", [r1, r2, tgt] => branch2 r2 r1 tgt .BLTU
  | "bleu", [r1, r2, tgt] => branch2 r2 r1 tgt .BGEU
  -- Loads
  | "lb", [rdS, memS] => memOp rdS memS .LB
  | "lh", [rdS, memS] => memOp rdS memS .LH
  | "lw", [rdS, memS] =>
    let rd ← parseRegE rdS
    let (offS, base) ← parseMemOp memS
    match parseRelocExpr offS with
    | .lo expr =>
      let target ← evalImm expr
      let (_, lo) := splitHiLo target
      enc ⟨.LW rd { base := base, offset := .int64 (Int64.ofInt lo) }⟩ allowRelocCompress
    | .pcrelLo lbl =>
      let lo ← evalPcrelLo lbl
      enc ⟨.LW rd { base := base, offset := .int64 (Int64.ofInt lo) }⟩ allowRelocCompress
    | _ =>
      let off ← evalImm offS
      enc ⟨.LW rd { base := base, offset := .int64 (Int64.ofInt off) }⟩
  | "lbu", [rdS, memS] => memOp rdS memS .LBU
  | "lhu", [rdS, memS] => memOp rdS memS .LHU
  -- Stores
  | "sb", [rs2S, memS] => memOp rs2S memS .SB
  | "sh", [rs2S, memS] => memOp rs2S memS .SH
  | "sw", [rs2S, memS] =>
    let rs2 ← parseRegE rs2S
    let (offS, base) ← parseMemOp memS
    match parseRelocExpr offS with
    | .lo expr =>
      let target ← evalImm expr
      let (_, lo) := splitHiLo target
      enc ⟨.SW rs2 { base := base, offset := .int64 (Int64.ofInt lo) }⟩ allowRelocCompress
    | .pcrelLo lbl =>
      let lo ← evalPcrelLo lbl
      enc ⟨.SW rs2 { base := base, offset := .int64 (Int64.ofInt lo) }⟩ allowRelocCompress
    | _ =>
      let off ← evalImm offS
      enc ⟨.SW rs2 { base := base, offset := .int64 (Int64.ofInt off) }⟩
  -- Register-Immediate ALU
  | "addi", [rdS, rs1S, immS] =>
    let rd ← parseRegE rdS
    let rs1 ← parseRegE rs1S
    match parseRelocExpr immS with
    | .lo expr =>
      let target ← evalImm expr
      let (_, lo) := splitHiLo target
      enc ⟨.ADDI rd rs1 (.int64 (Int64.ofInt lo))⟩ allowRelocCompress
    | .pcrelLo lbl =>
      let lo ← evalPcrelLo lbl
      enc ⟨.ADDI rd rs1 (.int64 (Int64.ofInt lo))⟩ allowRelocCompress
    | _ =>
      let v ← evalImm immS
      enc ⟨.ADDI rd rs1 (.int64 (Int64.ofInt v))⟩
  | "slti", [rdS, rs1S, immS] => reg2Imm rdS rs1S immS .SLTI
  | "sltiu", [rdS, rs1S, immS] => reg2Imm rdS rs1S immS .SLTIU
  | "xori", [rdS, rs1S, immS] => reg2Imm rdS rs1S immS .XORI
  | "ori", [rdS, rs1S, immS] => reg2Imm rdS rs1S immS .ORI
  | "andi", [rdS, rs1S, immS] => reg2Imm rdS rs1S immS .ANDI true
  | "slli", [rdS, rs1S, shS] => reg2Sh rdS rs1S shS .SLLI
  | "srli", [rdS, rs1S, shS] => reg2Sh rdS rs1S shS .SRLI
  | "srai", [rdS, rs1S, shS] => reg2Sh rdS rs1S shS .SRAI
  -- Register-Register ALU & M extension
  | "add", [rdS, r1, r2] => reg3 rdS r1 r2 .ADD true
  | "sub", [rdS, r1, r2] => reg3 rdS r1 r2 .SUB true
  | "sll", [rdS, r1, r2] => reg3 rdS r1 r2 .SLL
  | "slt", [rdS, r1, r2] => reg3 rdS r1 r2 .SLT
  | "sltu", [rdS, r1, r2] => reg3 rdS r1 r2 .SLTU
  | "xor", [rdS, r1, r2] => reg3 rdS r1 r2 .XOR true
  | "srl", [rdS, r1, r2] => reg3 rdS r1 r2 .SRL
  | "sra", [rdS, r1, r2] => reg3 rdS r1 r2 .SRA
  | "or", [rdS, r1, r2] => reg3 rdS r1 r2 .OR true
  | "and", [rdS, r1, r2] => reg3 rdS r1 r2 .AND true
  | "mul", [rdS, r1, r2] => reg3 rdS r1 r2 .MUL
  | "mulh", [rdS, r1, r2] => reg3 rdS r1 r2 .MULH
  | "mulhsu", [rdS, r1, r2] => reg3 rdS r1 r2 .MULHSU
  | "mulhu", [rdS, r1, r2] => reg3 rdS r1 r2 .MULHU
  | "div", [rdS, r1, r2] => reg3 rdS r1 r2 .DIV
  | "divu", [rdS, r1, r2] => reg3 rdS r1 r2 .DIVU
  | "rem", [rdS, r1, r2] => reg3 rdS r1 r2 .REM
  | "remu", [rdS, r1, r2] => reg3 rdS r1 r2 .REMU
  -- Explicit C.* instructions (all routed through verified `encode16`)
  | "c.li", [rdS, immS] =>
    let rd ← parseRegE rdS
    let v ← evalImm immS
    enc16Only ⟨.ADDI rd .x0 (.int64 (Int64.ofInt v))⟩
  | "c.lui", [rdS, immS] =>
    let rd ← parseRegE rdS
    let v ← evalImm immS
    let u := ((v % (2 ^ 20 : Int)) + (2 ^ 20 : Int)) % (2 ^ 20 : Int)
    enc16Only ⟨.LUI rd (.int64 (Int64.ofInt u))⟩
  | "c.addi", [rdS, immS] =>
    let rd ← parseRegE rdS
    let v ← evalImm immS
    enc16Only ⟨.ADDI rd rd (.int64 (Int64.ofInt v))⟩
  | "c.addi16sp", [_, immS] =>
    let v ← evalImm immS
    enc16Only ⟨.ADDI .x2 .x2 (.int64 (Int64.ofInt v))⟩
  | "c.addi4spn", [rdS, _, immS] =>
    let rd ← parseRegE rdS
    let v ← evalImm immS
    enc16Only ⟨.ADDI rd .x2 (.int64 (Int64.ofInt v))⟩
  | "c.mv", [rdS, rs2S] => cReg2 rdS rs2S (fun rd rs2 => .ADD rd .x0 rs2)
  | "c.add", [rdS, rs2S] => cReg2 rdS rs2S (fun rd rs2 => .ADD rd rd rs2)
  | "c.sub", [rdS, rs2S] => cReg2 rdS rs2S (fun rd rs2 => .SUB rd rd rs2)
  | "c.xor", [rdS, rs2S] => cReg2 rdS rs2S (fun rd rs2 => .XOR rd rd rs2)
  | "c.or", [rdS, rs2S] => cReg2 rdS rs2S (fun rd rs2 => .OR rd rd rs2)
  | "c.and", [rdS, rs2S] => cReg2 rdS rs2S (fun rd rs2 => .AND rd rd rs2)
  | "c.andi", [rdS, immS] =>
    let rd ← parseRegE rdS
    let v ← evalImm immS
    enc16Only ⟨.ANDI rd rd (.int64 (Int64.ofInt v))⟩
  | "c.slli", [rdS, shS] =>
    let rd ← parseRegE rdS
    let v ← evalImm shS
    enc16Only ⟨.SLLI rd rd v.toNat⟩
  | "c.srli", [rdS, shS] =>
    let rd ← parseRegE rdS
    let v ← evalImm shS
    enc16Only ⟨.SRLI rd rd v.toNat⟩
  | "c.srai", [rdS, shS] =>
    let rd ← parseRegE rdS
    let v ← evalImm shS
    enc16Only ⟨.SRAI rd rd v.toNat⟩
  | "c.lw", [rdS, memS] => cMem rdS memS .LW
  | "c.sw", [rs2S, memS] => cMem rs2S memS .SW
  | "c.lwsp", [rdS, memS] => cMem rdS memS .LW
  | "c.swsp", [rs2S, memS] => cMem rs2S memS .SW
  | "c.j", [tgt] =>
    let d ← evalTarget tgt
    encodeInstrVerified true true ⟨.JAL .x0 (.int64 (Int64.ofInt d))⟩
  | "c.jal", [tgt] =>
    let d ← evalTarget tgt
    encodeInstrVerified true true ⟨.JAL .x1 (.int64 (Int64.ofInt d))⟩
  | "c.jr", [rs1S] =>
    let rs1 ← parseRegE rs1S
    enc16Only ⟨.JALR .x0 rs1 (.int64 0)⟩
  | "c.jalr", [rs1S] =>
    let rs1 ← parseRegE rs1S
    enc16Only ⟨.JALR .x1 rs1 (.int64 0)⟩
  | "c.beqz", [r1, tgt] =>
    let rs1 ← parseRegE r1
    let d ← evalTarget tgt
    encodeInstrVerified true true ⟨.BEQ rs1 .x0 (.int64 (Int64.ofInt d))⟩
  | "c.bnez", [r1, tgt] =>
    let rs1 ← parseRegE r1
    let d ← evalTarget tgt
    encodeInstrVerified true true ⟨.BNE rs1 .x0 (.int64 (Int64.ofInt d))⟩
  | _, _ => throw s!"unsupported instruction '{mn}' with args {repr args}"

/-! ## Stage 5: Iterative Relaxation Layout & Byte Emission -/

private def pushU16LE (ba : ByteArray) (h : BitVec 16) : ByteArray :=
  (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push (UInt8.ofBitVec (h.extractLsb' 8 8))

private def pushU32LE (ba : ByteArray) (w : BitVec 32) : ByteArray :=
  let b0 := UInt8.ofBitVec (w.extractLsb' 0 8)
  let b1 := UInt8.ofBitVec (w.extractLsb' 8 8)
  let b2 := UInt8.ofBitVec (w.extractLsb' 16 8)
  let b3 := UInt8.ofBitVec (w.extractLsb' 24 8)
  (((ba.push b0).push b1).push b2).push b3

private def pushHalfwords (ba : ByteArray) (hws : List (BitVec 16)) : ByteArray :=
  hws.foldl pushU16LE ba

private def alignUp (off align : Nat) : Nat :=
  if align ≤ 1 then off else ((off + align - 1) / align) * align

/-- Optimistic initial byte-size estimate for an item in `.text` (used before layout converges). -/
private def initItemSize (it : AsmItem) (equs : List (String × Int)) : Except String Nat := do
  match it with
  | .label _ | .numLabel _ | .align _ _ | .org _ => pure 0
  | .wordData es => pure (es.length * 4)
  | .halfData es => pure (es.length * 2)
  | .byteData es => pure es.length
  | .zeroData cnt _ => pure cnt
  | .cUnimp => pure 2
  | .laPseudo _ _ | .callPseudo _ => pure 8
  | .instr mn args rvc =>
    -- Evaluate with dummy target offset 0 to get optimistic compressed size.
    let hws ← lowerInstr mn args rvc 0 0 (fun _ => some 0) #[(0, 0, 0)] equs
    pure (hws.length * 2)

/-- Layout a section given current per-item instruction sizes, returning item offsets,
symbol table, numeric label positions, and total byte size. -/
private def layoutSection (items : Array AsmItem) (sizes : Array Nat) :
    Array Nat × List (String × Nat) × Array (Nat × Nat × Nat) × Nat :=
  let rec go (i pc : Nat) (offs : Array Nat) (syms : List (String × Nat))
      (nums : Array (Nat × Nat × Nat)) :
      Array Nat × List (String × Nat) × Array (Nat × Nat × Nat) × Nat :=
    if h : i < items.size then
      match items[i] with
      | .label nm => go (i + 1) pc (offs.push pc) ((nm, pc) :: syms) nums
      | .numLabel k => go (i + 1) pc (offs.push pc) syms (nums.push (i, k, pc))
      | .align a _ =>
        let pc' := alignUp pc a
        go (i + 1) pc' (offs.push pc) syms nums
      | .org target =>
        let pc' := if target > pc then target else pc
        go (i + 1) pc' (offs.push pc) syms nums
      | _ =>
        let sz := sizes[i]!
        go (i + 1) (pc + sz) (offs.push pc) syms nums
    else
      (offs, syms.reverse, nums, pc)
  termination_by items.size - i
  go 0 0 #[] [] #[]

/-- Emit bytes for `.rodata` (no code instructions, zero-byte alignment padding). -/
private def emitRodata (items : Array AsmItem) (equs : List (String × Int))
    (symAddr : String → Option Nat) : Except String (ByteArray × List (String × Nat)) := do
  let lookup (nm : String) : Option Int :=
    match symAddr nm with
    | some a => some (a : Int)
    | none => lookupAssoc nm equs
  let mut ba := ByteArray.empty
  let mut syms : List (String × Nat) := []
  for it in items do
    match it with
    | .label nm => syms := (nm, ba.size) :: syms
    | .numLabel _ => pure ()
    | .align a _ =>
      let target := alignUp ba.size a
      while ba.size < target do ba := ba.push 0
    | .org target =>
      while ba.size < target do ba := ba.push 0
    | .wordData es =>
      for e in es do
        let v ← evalExpr e lookup
        let u := ((v % (2 ^ 32 : Int)) + (2 ^ 32 : Int)) % (2 ^ 32 : Int)
        ba := pushU32LE ba (BitVec.ofNat 32 u.toNat)
    | .halfData es =>
      for e in es do
        let v ← evalExpr e lookup
        let u := ((v % (2 ^ 16 : Int)) + (2 ^ 16 : Int)) % (2 ^ 16 : Int)
        ba := pushU16LE ba (BitVec.ofNat 16 u.toNat)
    | .byteData es =>
      for e in es do
        let v ← evalExpr e lookup
        let u := ((v % 256) + 256) % 256
        ba := ba.push (UInt8.ofNat u.toNat)
    | .zeroData cnt fill =>
      for _ in List.range cnt do ba := ba.push fill
    | _ => throw "code instruction found in .rodata section"
  pure (ba, syms.reverse)

/-- Order public symbols matching ELF32 / LLVM `MCAssembler` `.symtab` order:
local symbols in order of first mention (label definition or operand reference), followed by
`.globl` symbols in order of first mention. -/
private def orderElfSymbols (stmts : Array String) (globals : List String)
    (pubSyms : List (String × Nat)) : List (String × Nat) := Id.run do
  let isPub (nm : String) : Bool := pubSyms.any (fun p => p.1 == nm)
  let mut seen : Array String := #[]
  let record (seen : Array String) (nm : String) : Array String :=
    if isPub nm && !seen.contains nm then seen.push nm else seen
  for stmt in stmts do
    let t := trimStr stmt
    if t.isEmpty then continue
    if t.endsWith ":" then
      seen := record seen (trimStr (t.dropEnd 1).toString)
    else
      let (_, rest) := splitFirstWord t
      let cs := rest.toList.toArray
      let mut i := 0
      while i < cs.size do
        if isIdentStart cs[i]! || cs[i]! == '.' then
          let start := i
          while i < cs.size && isLabelChar cs[i]! do
            i := i + 1
          seen := record seen (String.ofList (cs.extract start i).toList)
        else
          i := i + 1
  for (nm, _) in pubSyms do
    seen := record seen nm
  let locals := seen.filter (fun nm => !globals.contains nm)
  let globs := seen.filter (fun nm => globals.contains nm)
  return (locals ++ globs).toList.filterMap fun nm => pubSyms.find? (fun p => p.1 == nm)

/-- Assemble a complete RV32IMC `.S` source string with an in-memory include table into a flat
linked Bao1x image (`.text` + 4B-align pad + `.rodata` + 4B tail pad) using exclusively the
verified `encode16` / `encode32` codec. -/
def assembleSource (src : String) (includes : List (String × String) := [])
    (rodataAlign : Nat := 4) (defs : List (String × String) := []) :
    Except String AssembledImage := do
  let ppLines ← preprocessCpp src includes defs
  let (stmts, equs) ← expandGasLines ppLines.toList includes
  let (textItems, roItems, globals) ← parseItems stmts equs
  -- Pre-compute `.rodata` local offsets (independent of `.text` size; dummy 0 for forward symbols).
  let (roBytes, roLocalSyms) ← emitRodata roItems equs (fun _ => some 0)
  -- Initialize optimistic sizes for `.text`.
  let mut sizes : Array Nat := Array.mkEmpty textItems.size
  for it in textItems do
    -- Handle symbolic branch/jump targets cleanly during initial estimate.
    let sz ←
      match it with
      | .instr mn args rvc =>
        match lowerInstr mn args rvc 0 0 (fun _ => some 0)
            ((List.range 100).toArray.map fun k => (0, k, 0)) equs with
        | .ok hws => pure (hws.length * 2)
        | .error _ =>
          -- Forward numeric labels need a second dummy entry at `idx = 1`.
          let dummyNums :=
            ((List.range 100).toArray.map fun k => (0, k, 0)) ++
            ((List.range 100).toArray.map fun k => (1, k, 0))
          let hws ← lowerInstr mn args rvc 0 0 (fun _ => some 0) dummyNums equs
          pure (hws.length * 2)
      | _ => initItemSize it equs
    sizes := sizes.push sz
  -- Iterative relaxation to fixed point (exact LLVM MCAssembler layout semantics).
  let mut textOffs : Array Nat := #[]
  let mut textSyms : List (String × Nat) := []
  let mut numLabels : Array (Nat × Nat × Nat) := #[]
  let mut textLen : Nat := 0
  let mut converged := false
  let buildPcrelTargets (offs : Array Nat) : Nat → Option String :=
    let pairs := (List.range textItems.size).filterMap fun i =>
      match textItems[i]! with
      | .instr "auipc" [_, immS] _ =>
        match parseRelocExpr immS with
        | .pcrelHi expr => some (offs[i]!, expr)
        | _ => none
      | _ => none
    fun pc => (pairs.find? (fun p => p.1 == pc)).map Prod.snd
  for _ in List.range 16 do
    if !converged then
      let (offs, syms, nums, tLen) := layoutSection textItems sizes
      textOffs := offs
      textSyms := syms
      numLabels := nums
      textLen := tLen
      let roBase := if roBytes.size > 0 then alignUp tLen rodataAlign else 0
      let allSyms := syms ++ roLocalSyms.map (fun (nm, o) => (nm, roBase + o))
      let symAddr (nm : String) : Option Nat := lookupAssoc nm allSyms
      let pcrelTargets := buildPcrelTargets offs
      let mut changed := false
      let mut newSizes := sizes
      for i in List.range textItems.size do
        match textItems[i]! with
        | .instr mn args rvc =>
          let hws ← lowerInstr mn args rvc i offs[i]! symAddr nums equs false pcrelTargets
          let sz := hws.length * 2
          if sz != sizes[i]! then
            newSizes := newSizes.set! i sz
            changed := true
        | _ => pure ()
      sizes := newSizes
      if !changed then converged := true
  if !converged then throw "assembler relaxation did not converge within 16 iterations"
  let rodataBase := if roBytes.size > 0 then alignUp textLen rodataAlign else 0
  let padBytes := if roBytes.size > 0 then rodataBase - textLen else 0
  let allSyms := textSyms ++ roLocalSyms.map (fun (nm, o) => (nm, rodataBase + o))
  let symAddr (nm : String) : Option Nat := lookupAssoc nm allSyms
  let pcrelTargets := buildPcrelTargets textOffs
  let lookup (nm : String) : Option Int :=
    match symAddr nm with
    | some a => some (a : Int)
    | none => lookupAssoc nm equs
  -- Final pass: emit verified bytes for `.text`.
  let mut textBa := ByteArray.empty
  for i in List.range textItems.size do
    let pc := textOffs[i]!
    match textItems[i]! with
    | .label _ | .numLabel _ => pure ()
    | .align a rvc =>
      let target := alignUp textBa.size a
      let mut rem := target - textBa.size
      while rem >= 4 do
        let hws ← encodeInstrVerified false false ⟨.ADDI .x0 .x0 (.int64 0)⟩
        textBa := pushHalfwords textBa hws
        rem := rem - 4
      if rem == 2 then
        if rvc then
          let hws ← encodeInstrVerified true true ⟨.ADDI .x0 .x0 (.int64 0)⟩
          textBa := pushHalfwords textBa hws
        else
          textBa := pushU16LE textBa 0x0000#16
      else if rem > 0 then
        for _ in List.range rem do textBa := textBa.push 0
    | .org target =>
      if target < textBa.size then
        throw s!".org target {target} < current offset {textBa.size}"
      while textBa.size < target do textBa := textBa.push 0
    | .wordData es =>
      for e in es do
        let v ← evalExpr e lookup
        let u := ((v % (2 ^ 32 : Int)) + (2 ^ 32 : Int)) % (2 ^ 32 : Int)
        textBa := pushU32LE textBa (BitVec.ofNat 32 u.toNat)
    | .halfData es =>
      for e in es do
        let v ← evalExpr e lookup
        let u := ((v % (2 ^ 16 : Int)) + (2 ^ 16 : Int)) % (2 ^ 16 : Int)
        textBa := pushU16LE textBa (BitVec.ofNat 16 u.toNat)
    | .byteData es =>
      for e in es do
        let v ← evalExpr e lookup
        let u := ((v % 256) + 256) % 256
        textBa := textBa.push (UInt8.ofNat u.toNat)
    | .zeroData cnt fill =>
      for _ in List.range cnt do textBa := textBa.push fill
    | .cUnimp =>
      textBa := pushU16LE textBa 0x0000#16
    | .laPseudo rd sym =>
      let target ← evalExpr sym lookup
      let delta := target - (pc : Int)
      let (hi, lo) := splitHiLo delta
      let h1 ← encodeInstrVerified false false ⟨.AUIPC rd (.int64 (Int64.ofInt hi))⟩
      let h2 ← encodeInstrVerified false false ⟨.ADDI rd rd (.int64 (Int64.ofInt lo))⟩
      textBa := pushHalfwords textBa (h1 ++ h2)
    | .callPseudo sym =>
      let target ← evalExpr sym lookup
      let delta := target - (pc : Int)
      let (hi, lo) := splitHiLo delta
      let h1 ← encodeInstrVerified false false ⟨.AUIPC .x1 (.int64 (Int64.ofInt hi))⟩
      let h2 ← encodeInstrVerified false false ⟨.JALR .x1 .x1 (.int64 (Int64.ofInt lo))⟩
      textBa := pushHalfwords textBa (h1 ++ h2)
    | .instr mn args rvc =>
      let hws ← lowerInstr mn args rvc i pc symAddr numLabels equs false pcrelTargets
      textBa := pushHalfwords textBa hws
  -- Re-emit `.rodata` with full symbol table in case `.rodata` references symbols.
  let (roBytesFinal, _) ← emitRodata roItems equs symAddr
  let mut img := textBa
  for _ in List.range padBytes do img := img.push 0
  img := img ++ roBytesFinal
  while img.size % 4 != 0 do img := img.push 0
  let pubSyms := allSyms.filter (fun (nm, _) => !nm.startsWith ".L" && !nm.startsWith "$")
  pure {
    textBytes := textBa
    padBytes := padBytes
    rodataBytes := roBytesFinal
    rodataBase := rodataBase
    imageBytes := img
    symbols := pubSyms
    elfSymbols := orderElfSymbols stmts globals pubSyms
  }

/-! ## IO File Driver -/

private def loadIncludesRec (fuel : Nat) (dir : System.FilePath) (rel : String)
    (acc : List (String × String)) : IO (List (String × String)) := do
  match fuel with
  | 0 => pure acc
  | fuel + 1 =>
    if !(← dir.isDir) then pure acc
    else
      let mut out := acc
      for e in (← dir.readDir) do
        let relPath := if rel.isEmpty then e.fileName else s!"{rel}/{e.fileName}"
        if ← e.path.isDir then
          out ← loadIncludesRec fuel e.path relPath out
        else if e.fileName.endsWith ".inc" || e.fileName.endsWith ".h" ||
            e.fileName.endsWith ".S" then
          let content ← IO.FS.readFile e.path
          out := (relPath, content) :: out
      pure out

/-- Load `.inc`/`.h`/`.S` files from multiple search directories (recursively) and assemble
`srcPath` via `assembleSource`. Earlier directories in `includeDirs` take precedence. -/
def assembleFileWithDirs (srcPath : System.FilePath) (includeDirs : List System.FilePath)
    (rodataAlign : Nat := 4) (defs : List (String × String) := []) :
    IO (Except String AssembledImage) := do
  let src ← IO.FS.readFile srcPath
  let mut incs : List (String × String) := []
  for d in includeDirs.reverse do
    incs ← loadIncludesRec 8 d "" incs
  pure (assembleSource src incs rodataAlign defs)

/-- Load all `.inc` files from `dir` and assemble `srcPath` via `assembleSource`. -/
def assembleFile (srcPath : System.FilePath) (includeDir : Option System.FilePath := none)
    (rodataAlign : Nat := 4) (defs : List (String × String) := []) :
    IO (Except String AssembledImage) := do
  let dir := includeDir.getD (srcPath.parent.getD ".")
  assembleFileWithDirs srcPath [dir] rodataAlign defs

end Kraken.RISCV.GasAssembler
