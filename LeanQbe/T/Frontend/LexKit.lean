/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shared Frontend Lexer Character Primitives (`LeanQbe.T.Frontend.LexKit`)

Common ASCII identifier and radix-digit predicates and digit-value decoders shared across
`Frontend/C0/Lexer.lean` and `Frontend/Hare/Surface/Lexer.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.LexKit

/-- ASCII decimal digit `'0'..'9'`. -/
@[expose] public def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- ASCII identifier start (`'a'..'z'`, `'A'..'Z'`, or `'_'`). -/
@[expose] public def isIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- ASCII identifier continuation (`isIdentStart` or `'0'..'9'`). -/
@[expose] public def isIdentCont (c : Char) : Bool :=
  isIdentStart c || isAsciiDigit c

/-- ASCII hexadecimal digit `'0'..'9'`, `'a'..'f'`, or `'A'..'F'`. -/
@[expose] public def isHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- ASCII octal digit `'0'..'7'`. -/
@[expose] public def isOctDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '7'

/-- ASCII binary digit `'0'` or `'1'`. -/
@[expose] public def isBinDigit (c : Char) : Bool :=
  c == '0' || c == '1'

/-- Numeric value of an ASCII decimal/hexadecimal digit (`0..15`). -/
@[expose] public def hexVal (c : Char) : Nat :=
  if isAsciiDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else 10 + (c.toNat - 'A'.toNat)

end LeanQbe.T.Frontend.LexKit
