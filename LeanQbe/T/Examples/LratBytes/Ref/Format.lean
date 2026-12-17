/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Basic
public import LeanQbe.T.Examples.Dimacs.Format

/-!
# Pure ASCII DIMACS & Binary LRAT Format Definitions (`LratBytes.Ref.Format`)

Layer-A pure format specification (`0` theorems, `0` C0/Kraken/Logic imports):
- Thin `@[expose] abbrev` re-exports of the canonical DIMACS parser, encoders, and
  `ValidDimacsCnf` from `LeanQbe.T.Examples.Dimacs.Format`.
- Binary LRAT encoder (`LratStep`, `encodeLrat`) and concrete non-vacuity test vectors
  (`nvBytesCnf`, `nvDimacsBytes`, `nvLratAcceptBytes`, `nvLratRejectBytes`, `lratBytesPayload`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.LratBytes

open Std.Internal.Sat

/-! ## Pure specification of ASCII DIMACS CNF & encoder (`Dimacs.Format`) -/

export LeanQbe.T.Examples.Dimacs (
  isDimacsWs isDimacsDigit dimacsBound
  skipWsCommentsAux skipWsComments skipWs skipWs1
  parseDigitsAux parseNat parseHeader parseClauseAux parseClause parseClauses parseDimacs
  asciiSpace asciiNewline asciiMinus asciiZero asciiP asciiC asciiN asciiF
  dimacsHeaderPrefix natToBytesAux natToBytes encodeDimacsLit encodeDimacsClause
  cnfMaxVar encodeDimacsWithMv encodeDimacs ValidDimacsCnf
)

/-! ## Binary LRAT encoder -/

def encodeLeb128Aux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [n.toUInt8]
    else (n % 128 + 128).toUInt8 :: encodeLeb128Aux fuel (n / 128)

/-- Unsigned LEB128 encoding of `n`. -/
def encodeLeb128 (n : Nat) : List UInt8 :=
  encodeLeb128Aux (n + 1) n

/-- Binary LRAT zig-zag + LEB128 encoding of a signed literal (`2 * |lit| + sign`). -/
def encodeLratLit (lit : Int) : List UInt8 :=
  if lit == 0 then [0]
  else if lit > 0 then encodeLeb128 (2 * lit.natAbs)
  else encodeLeb128 (2 * lit.natAbs + 1)

/-- A step in a Binary LRAT proof: `'a'` (RUP addition), `'a'` with signed RAT hints,
    or `'d'` (clause deletion). -/
inductive LratStep
  | add (id : Nat) (lits : List Int) (hints : List Nat)
  | addRat (id : Nat) (lits : List Int) (hints : List Int)
  | del (ids : List Nat)
  deriving Repr, DecidableEq

def encodeLratStep : LratStep → List UInt8
  | .add id lits hints =>
    [0x61] ++ encodeLeb128 (2 * id) ++
      (lits.flatMap encodeLratLit) ++ [0] ++
      (hints.flatMap (fun aid => encodeLeb128 (2 * aid))) ++ [0]
  | .addRat id lits hints =>
    [0x61] ++ encodeLeb128 (2 * id) ++
      (lits.flatMap encodeLratLit) ++ [0] ++
      (hints.flatMap encodeLratLit) ++ [0]
  | .del ids =>
    [0x64] ++ (ids.flatMap (fun did => encodeLeb128 (2 * did))) ++ [0]

/-- Encode a list of LRAT steps into standard Binary LRAT bytes. -/
def encodeLrat (steps : List LratStep) : List UInt8 :=
  steps.flatMap encodeLratStep

/-! ## Concrete test instances and payload layout -/

/-- Unsatisfiable 2-clause formula `(x₁) ∧ (¬x₁)` for concrete accepting non-vacuity. -/
def nvBytesCnf : CNF Nat :=
  (CNF.empty.add (CNF.Clause.ofLiterals [(1, true)])).add (CNF.Clause.ofLiterals [(1, false)])

/-- Concrete ASCII DIMACS bytes `"p cnf 1 2\n1 0\n-1 0\n"` (19 bytes). -/
def nvDimacsBytes : List UInt8 :=
  encodeDimacs nvBytesCnf

/-- Concrete 3-step Binary LRAT proof exercising both `'a'` and `'d'` (15 bytes). -/
def nvLratAcceptBytes : List UInt8 :=
  encodeLrat [.add 3 [1] [1], .del [1], .add 4 [] [3, 2]]

/-- Concrete invalid Binary LRAT proof (5 bytes): attempts to derive `[]` from `[1]` alone. -/
def nvLratRejectBytes : List UInt8 :=
  encodeLrat [.add 3 [] [1]]

/-- Unsatisfiable 6-clause CNF whose unit `[-1]` is non-RUP but genuine 2-candidate RAT:
    `1..4: (-1, ±2, ±3)`, `5: (1, 2)`, `6: (1, -2)`. -/
def nvRatCnf : CNF Nat :=
  let addCl := fun (cnf : CNF Nat) lits => cnf.add (CNF.Clause.ofLiterals lits)
  let c0 := addCl CNF.empty [(1, false), (2, true), (3, true)]
  let c1 := addCl c0 [(1, false), (2, true), (3, false)]
  let c2 := addCl c1 [(1, false), (2, false), (3, true)]
  let c3 := addCl c2 [(1, false), (2, false), (3, false)]
  let c4 := addCl c3 [(1, true), (2, true)]
  addCl c4 [(1, true), (2, false)]

/-- Concrete ASCII DIMACS bytes for `nvRatCnf`. -/
def nvRatDimacsBytes : List UInt8 :=
  encodeDimacs nvRatCnf

/-- Concrete genuine non-RUP Binary LRAT proof using negative RAT hints `-5` and `-6`. -/
def nvRatAcceptBytes : List UInt8 :=
  encodeLrat [.addRat 7 [-1] [-5, 1, 2, -6, 3, 4], .add 8 [] [7, 5, 6]]

/-- Concrete malformed Binary LRAT proof omitting active resolution clause `6` (`1 ∈ C₆`). -/
def nvRatRejectOmitBytes : List UInt8 :=
  encodeLrat [.addRat 7 [-1] [-5, 1, 2], .add 8 [] [7, 5, 6]]

abbrev nvCnfPtr : BitVec 64 := 0x1000#64
abbrev nvPrfPtr (cnfBytes : List UInt8) : BitVec 64 :=
  nvCnfPtr + BitVec.ofNat 64 cnfBytes.length
abbrev nvWorkPtr (cnfBytes prfBytes : List UInt8) : BitVec 64 :=
  nvPrfPtr cnfBytes + BitVec.ofNat 64 prfBytes.length

def lratBytesPayload (cnfBytes prfBytes : List UInt8) : List UInt8 :=
  (cnfBytes ++ prfBytes) ++ List.replicate 512 0

end LeanQbe.T.Examples.LratBytes
