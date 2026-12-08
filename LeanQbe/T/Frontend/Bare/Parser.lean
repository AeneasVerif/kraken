/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Syntax

/-!
# Exact BARE (`draft-devault-bare-15`) ABNF Lexer & Parser (`Frontend.Bare.Parser`)

Pure `Init`-only, total recursive-descent parser implementing Sections 3.1 and 3.2 of
IETF `draft-devault-bare-15` verbatim:
* `#` (`%x23`) comments discarded up to `%x0A` (LF) or EOF.
* Strict `WS = 1*(%x0A / %x09 / " ")` (LF, HTAB, SP; rejects `%x0D` CR outside comments).
* Strictly case-sensitive lowercase keywords (`type`, `uint`, `int`, `u8..u64`, `i8..i64`,
  `f32`, `f64`, `bool`, `str`, `data`, `void`, `enum`, `optional`, `list`, `map`, `union`,
  `struct`).
* Exact identifier classes: `user-type-name = UPPER *(ALPHA / DIGIT)`,
  `enum-value-name = UPPER *(UPPER / DIGIT / "_")`, `struct-field = 1*ALPHA`.
* Exact `draft-devault-bare-15` aggregate syntax (`data[N]`, `list<T>`, `list<T>[N]`,
  `map<K><V>`, `optional<T>`, `union { [|] members [|] }`, `struct { fields }`, `enum { vals }`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare

structure PState where
  bs   : ByteArray
  pos  : Nat := 0
  line : Nat := 1
  col  : Nat := 1

abbrev ParserM := StateT PState (Except ParseError)

def curPos (st : PState) : Pos :=
  { offset := st.pos, line := st.line, col := st.col }

def failAt {α : Type} (msg : String) : ParserM α := fun st =>
  .error { pos := curPos st, msg := msg }

def peekByte? : ParserM (Option UInt8) := fun st =>
  if h : st.pos < st.bs.size then .ok (some st.bs[st.pos], st) else .ok (none, st)

def advanceOne (st : PState) : PState :=
  if h : st.pos < st.bs.size then
    let b := st.bs[st.pos]
    if b == 0x0A then
      { st with pos := st.pos + 1, line := st.line + 1, col := 1 }
    else
      { st with pos := st.pos + 1, col := st.col + 1 }
  else st

def bump : ParserM Unit := fun st => .ok ((), advanceOne st)

def isWsByte (b : UInt8) : Bool :=
  b == 0x0A || b == 0x09 || b == 0x20

def isUpperByte (b : UInt8) : Bool :=
  0x41 ≤ b && b ≤ 0x5A

def isLowerByte (b : UInt8) : Bool :=
  0x61 ≤ b && b ≤ 0x7A

def isAlphaByte (b : UInt8) : Bool :=
  isUpperByte b || isLowerByte b

def isDigitByte (b : UInt8) : Bool :=
  0x30 ≤ b && b ≤ 0x39

def isIdentRestByte (b : UInt8) : Bool :=
  isAlphaByte b || isDigitByte b

def isEnumRestByte (b : UInt8) : Bool :=
  isUpperByte b || isDigitByte b || b == 0x5F

def isKeywordWordByte (b : UInt8) : Bool :=
  isAlphaByte b || isDigitByte b || b == 0x5F

def byteDesc (b : UInt8) : String :=
  if b == 0x0D then
    "'\\r' (0x0D; strict Section 3.2 WS permits only LF, HTAB, SP)"
  else if b == 0x0A then "'\\n'"
  else if b == 0x09 then "'\\t'"
  else if 0x20 ≤ b && b ≤ 0x7E then
    s!"'{String.ofList [Char.ofNat b.toNat]}'"
  else
    s!"byte {b.toNat}"

def skipCommentBody : Nat → PState → PState
  | 0, st => st
  | n + 1, st =>
    if h : st.pos < st.bs.size then
      if st.bs[st.pos] == 0x0A then st
      else skipCommentBody n (advanceOne st)
    else st

def skipWsLoop : Nat → Bool → PState → Bool × PState
  | 0, saw, st => (saw, st)
  | n + 1, saw, st =>
    if h : st.pos < st.bs.size then
      let b := st.bs[st.pos]
      if isWsByte b then
        skipWsLoop n true (advanceOne st)
      else if b == 0x23 then
        skipWsLoop n saw (skipCommentBody n (advanceOne st))
      else
        (saw, st)
    else (saw, st)

def skipOptWs : ParserM Unit := fun st =>
  let (_, st') := skipWsLoop (st.bs.size - st.pos + 1) false st
  .ok ((), st')

def skipWsCount : ParserM Bool := fun st =>
  let (saw, st') := skipWsLoop (st.bs.size - st.pos + 1) false st
  .ok (saw, st')

def expectReqWs (ctx : String) : ParserM Unit := do
  let saw ← skipWsCount
  if !saw then
    let got := match (← peekByte?) with
      | some b => byteDesc b
      | none => "EOF"
    failAt s!"expected whitespace ({ctx}) per §3.2 ABNF, got {got}"

def expectByte (ch : UInt8) (lbl : String) : ParserM Unit := do
  match ← peekByte? with
  | some b =>
    if b == ch then bump
    else failAt s!"expected {lbl}, got {byteDesc b}"
  | none => failAt s!"expected {lbl}, got EOF"

def collectWhile (pred : UInt8 → Bool) :
    Nat → PState → List Char → List Char × PState
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    if h : st.pos < st.bs.size then
      let b := st.bs[st.pos]
      if pred b then
        collectWhile pred n (advanceOne st) (Char.ofNat b.toNat :: acc)
      else
        (acc.reverse, st)
    else (acc.reverse, st)

def readWhile1 (pred : UInt8 → Bool) (desc : String) : ParserM String := fun st =>
  let (cs, st') := collectWhile pred (st.bs.size - st.pos + 1) st []
  if cs.isEmpty then
    let got := if h : st.pos < st.bs.size then byteDesc st.bs[st.pos] else "EOF"
    .error { pos := curPos st, msg := s!"expected {desc}, got {got}" }
  else
    .ok (String.ofList cs, st')

def readUserTypeName : ParserM String := do
  match ← peekByte? with
  | some b =>
    if isUpperByte b then
      bump
      let rest ← fun st =>
        let (cs, st') := collectWhile isIdentRestByte (st.bs.size - st.pos + 1) st []
        .ok (cs, st')
      let name := String.ofList (Char.ofNat b.toNat :: rest)
      match ← peekByte? with
      | some nb =>
        if nb == 0x5F then
          failAt s!"'_' is forbidden in user-type-name '{name}_...' (§3.2 ABNF)"
        else pure name
      | none => pure name
    else
      failAt s!"user-type-name must begin with uppercase A-Z, got {byteDesc b}"
  | none => failAt "expected user-type-name, got EOF"

def readEnumValueName : ParserM String := do
  match ← peekByte? with
  | some b =>
    if isUpperByte b then
      bump
      let rest ← fun st =>
        let (cs, st') := collectWhile isEnumRestByte (st.bs.size - st.pos + 1) st []
        .ok (cs, st')
      let name := String.ofList (Char.ofNat b.toNat :: rest)
      match ← peekByte? with
      | some nb =>
        if isLowerByte nb then
          failAt s!"lowercase letter {byteDesc nb} is forbidden in enum-value-name (§3.2)"
        else pure name
      | none => pure name
    else
      failAt s!"enum-value-name must begin with uppercase A-Z, got {byteDesc b}"
  | none => failAt "expected enum-value-name, got EOF"

def readStructFieldName : ParserM String := do
  let name ← readWhile1 isAlphaByte "struct field name (1*ALPHA)"
  match ← peekByte? with
  | some nb =>
    if isDigitByte nb || nb == 0x5F then
      failAt s!"{byteDesc nb} is forbidden in struct field name (must be 1*ALPHA per §3.2)"
    else pure name
  | none => pure name

def readIntegerLoop : Nat → Nat → PState → Nat × PState
  | 0, acc, st => (acc, st)
  | n + 1, acc, st =>
    if h : st.pos < st.bs.size then
      let b := st.bs[st.pos]
      if isDigitByte b then
        readIntegerLoop n (acc * 10 + (b.toNat - 0x30)) (advanceOne st)
      else (acc, st)
    else (acc, st)

def readInteger : ParserM Nat := fun st =>
  if h : st.pos < st.bs.size then
    if isDigitByte st.bs[st.pos] then
      .ok (readIntegerLoop (st.bs.size - st.pos + 1) 0 st)
    else
      .error { pos := curPos st
               msg := s!"expected integer (1*DIGIT), got {byteDesc st.bs[st.pos]}" }
  else
    .error { pos := curPos st, msg := "expected integer (1*DIGIT), got EOF" }

def parseLength : ParserM Nat := do
  skipOptWs
  expectByte 0x5B "'['"
  skipOptWs
  let lenVal ← readInteger
  skipOptWs
  expectByte 0x5D "']'"
  pure lenVal

def parseOptLength : ParserM (Option Nat) := do
  let saved ← get
  skipOptWs
  if (← peekByte?) == some 0x5B then
    set saved
    let n ← parseLength
    pure (some n)
  else
    set saved
    pure none

def parseEnumValues : Nat → List EnumValDecl → ParserM (List EnumValDecl)
  | 0, _ => failAt "internal parser fuel exhausted in enum"
  | fuel + 1, acc => do
    let vname ← readEnumValueName
    let saw1 ← skipWsCount
    if (← peekByte?) == some 0x3D then
      bump
      skipOptWs
      let vnum ← readInteger
      let saw2 ← skipWsCount
      let decl : EnumValDecl := { name := vname, val? := some vnum }
      if (← peekByte?) == some 0x7D then
        bump
        pure (decl :: acc).reverse
      else if saw2 then
        parseEnumValues fuel (decl :: acc)
      else
        let got := match (← peekByte?) with
          | some b => byteDesc b
          | none => "EOF"
        failAt s!"expected whitespace or '}}' after enum value, got {got}"
    else
      let decl : EnumValDecl := { name := vname, val? := none }
      if (← peekByte?) == some 0x7D then
        bump
        pure (decl :: acc).reverse
      else if saw1 then
        parseEnumValues fuel (decl :: acc)
      else
        let got := match (← peekByte?) with
          | some b => byteDesc b
          | none => "EOF"
        failAt s!"expected '=', whitespace, or '}}' after enum name, got {got}"

def parseEnumTy (fuel : Nat) : ParserM RawTy := do
  skipOptWs
  expectByte 0x7B "'{'"
  skipOptWs
  if (← peekByte?) == some 0x7D then
    failAt "enum must contain at least one value (§3.2 ABNF)"
  else
    let vals ← parseEnumValues fuel []
    pure (.enum vals)

def primOrNone? : String → Option RawTy
  | "uint" => some .uint
  | "int" => some .int
  | "u8" => some .u8
  | "u16" => some .u16
  | "u32" => some .u32
  | "u64" => some .u64
  | "i8" => some .i8
  | "i16" => some .i16
  | "i32" => some .i32
  | "i64" => some .i64
  | "f32" => some .f32
  | "f64" => some .f64
  | "bool" => some .bool
  | "str" => some .str
  | "void" => some .void
  | _ => none

mutual
  def parseAngleType (fuel : Nat) : ParserM RawTy :=
    match fuel with
    | 0 => failAt "internal parser fuel exhausted in '<type>'"
    | fuel' + 1 => do
      skipOptWs
      expectByte 0x3C "'<'"
      skipOptWs
      let ty ← parseAnyType fuel'
      skipOptWs
      expectByte 0x3E "'>'"
      pure ty

  def parseUnionMembers (fuel : Nat) (acc : List UnionArmDecl) :
      ParserM (List UnionArmDecl) :=
    match fuel with
    | 0 => failAt "internal parser fuel exhausted in union"
    | fuel' + 1 => do
      let ty ← parseAnyType fuel'
      let saved ← get
      skipOptWs
      let tag? ←
        if (← peekByte?) == some 0x3D then
          bump
          skipOptWs
          let n ← readInteger
          skipOptWs
          pure (some n)
        else
          set saved
          skipOptWs
          pure none
      let arm : UnionArmDecl := { ty := ty, tag? := tag? }
      match ← peekByte? with
      | some 0x7D =>
        bump
        pure (arm :: acc).reverse
      | some 0x7C =>
        bump
        skipOptWs
        if (← peekByte?) == some 0x7D then
          bump
          pure (arm :: acc).reverse
        else
          parseUnionMembers fuel' (arm :: acc)
      | some b =>
        failAt s!"expected '|', '=', or '}}' in union, got {byteDesc b}"
      | none =>
        failAt "expected '|' or '}}' in union, got EOF"

  def parseUnionTy (fuel : Nat) : ParserM RawTy :=
    match fuel with
    | 0 => failAt "internal parser fuel exhausted in union"
    | fuel' + 1 => do
      skipOptWs
      expectByte 0x7B "'{'"
      skipOptWs
      if (← peekByte?) == some 0x7C then
        bump
        skipOptWs
      if (← peekByte?) == some 0x7D then
        failAt "union must contain at least one member (§3.2 ABNF)"
      else
        let arms ← parseUnionMembers fuel' []
        pure (.union arms)

  def parseStructFields (fuel : Nat) (acc : List StructFieldDecl) :
      ParserM (List StructFieldDecl) :=
    match fuel with
    | 0 => failAt "internal parser fuel exhausted in struct"
    | fuel' + 1 => do
      let fname ← readStructFieldName
      skipOptWs
      expectByte 0x3A "':'"
      skipOptWs
      let fty ← parseAnyType fuel'
      let sawWs ← skipWsCount
      let fld : StructFieldDecl := { name := fname, ty := fty }
      if (← peekByte?) == some 0x7D then
        bump
        pure (fld :: acc).reverse
      else if sawWs then
        parseStructFields fuel' (fld :: acc)
      else
        let got := match (← peekByte?) with
          | some b => byteDesc b
          | none => "EOF"
        failAt s!"expected whitespace or '}}' after struct field, got {got}"

  def parseStructTy (fuel : Nat) : ParserM RawTy :=
    match fuel with
    | 0 => failAt "internal parser fuel exhausted in struct"
    | fuel' + 1 => do
      skipOptWs
      expectByte 0x7B "'{'"
      skipOptWs
      if (← peekByte?) == some 0x7D then
        failAt "struct must contain at least one field (§3.2 ABNF)"
      else
        let fields ← parseStructFields fuel' []
        pure (.struct fields)

  def parseAnyType (fuel : Nat) : ParserM RawTy :=
    match fuel with
    | 0 => failAt "internal parser fuel exhausted in type"
    | fuel' + 1 => do
      match ← peekByte? with
      | none => failAt "expected type, got EOF"
      | some b =>
        if isUpperByte b then do
          let uname ← readUserTypeName
          pure (.userRef uname)
        else if isLowerByte b then do
          let kw ← readWhile1 isKeywordWordByte "BARE type keyword"
          match primOrNone? kw with
          | some pty => pure pty
          | none =>
            match kw with
            | "data" =>
              let len? ← parseOptLength
              pure (.data len?)
            | "enum" => parseEnumTy fuel'
            | "optional" =>
              let inner ← parseAngleType fuel'
              pure (.optional inner)
            | "list" =>
              let elem ← parseAngleType fuel'
              let len? ← parseOptLength
              pure (.list elem len?)
            | "map" =>
              let kty ← parseAngleType fuel'
              let vty ← parseAngleType fuel'
              pure (.map kty vty)
            | "union" => parseUnionTy fuel'
            | "struct" => parseStructTy fuel'
            | _ =>
              failAt
                s!"unknown BARE type '{kw}' (note §3.2 ABNF is strictly case-sensitive)"
        else
          failAt s!"expected type, got {byteDesc b}"
end

def parseUserType (fuel : Nat) : ParserM RawTypeDecl := do
  let kw ← readWhile1 isKeywordWordByte "\"type\""
  if kw != "type" then
    failAt s!"expected keyword \"type\" (§3.2 case-sensitive), got '{kw}'"
  else
    expectReqWs "after \"type\""
    let uname ← readUserTypeName
    expectReqWs s!"after user type name '{uname}'"
    let ty ← parseAnyType fuel
    pure { name := uname, ty := ty }

def parseUserTypes : Nat → List RawTypeDecl → ParserM (List RawTypeDecl)
  | 0, _ => failAt "internal parser fuel exhausted in schema"
  | fuel + 1, acc => do
    let decl ← parseUserType fuel
    let sawWs ← skipWsCount
    match ← peekByte? with
    | none => pure (decl :: acc).reverse
    | some b =>
      if sawWs then
        parseUserTypes fuel (decl :: acc)
      else
        failAt s!"expected whitespace before next declaration or EOF, got {byteDesc b}"

/-- Parse a complete `draft-devault-bare-15` schema string into `RawSchema`. -/
def parseSchema (src : String) : Except ParseError RawSchema :=
  let bs := src.toUTF8
  let fuel := bs.size + 2
  let action : ParserM RawSchema := do
    skipOptWs
    match ← peekByte? with
    | none => failAt "empty schema (§3.2 requires 1+ user-type)"
    | some _ =>
      let decls ← parseUserTypes fuel []
      pure { decls := decls }
  (action.run { bs := bs }).map Prod.fst

/-- Parse a single `draft-devault-bare-15` `any-type` expression (used by tests & tools). -/
def parseTypeExpr (src : String) : Except ParseError RawTy :=
  let bs := src.toUTF8
  let fuel := bs.size + 2
  let action : ParserM RawTy := do
    skipOptWs
    let ty ← parseAnyType fuel
    skipOptWs
    match ← peekByte? with
    | none => pure ty
    | some b => failAt s!"trailing {byteDesc b} after type"
  (action.run { bs := bs }).map Prod.fst

end LeanQbe.T.Frontend.Bare

end
