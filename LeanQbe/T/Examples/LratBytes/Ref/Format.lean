/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Sat.CNF

/-!
# Pure ASCII DIMACS & Binary LRAT Format Definitions (`LratBytes.Ref.Format`)

Layer-A pure format specification (`0` theorems, `0` C0/Kraken/Logic imports):
- ASCII DIMACS CNF parser (`parseDimacs` and helpers) and validity predicate (`ValidDimacsCnf`).
- Canonical ASCII DIMACS and Binary LRAT encoders (`encodeDimacs`, `LratStep`, `encodeLrat`).
- Concrete non-vacuity test vectors (`nvBytesCnf`, `nvDimacsBytes`, `nvLratAcceptBytes`,
  `nvLratRejectBytes`, `lratBytesPayload`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.LratBytes

open Std.Sat

/-! ## Pure specification of ASCII DIMACS CNF (`parseDimacs`) -/

/-- Standard ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\v'`, `'\f'`, `'\r'`). -/
def isDimacsWs (b : UInt8) : Bool :=
  b == 32 || (9 ≤ b && b ≤ 13)

/-- ASCII decimal digit `'0'..'9'`. -/
def isDimacsDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

/-- Upper bound (`2^28`) on DIMACS header counts and variable indices. -/
def dimacsBound : Nat := 2 ^ 28

/-- Two-state structural scanner (`inComment = true` inside `'c' .. '\n'`) skipping ASCII
whitespace and `'c'` comment lines. -/
def skipWsCommentsAux : Bool → List UInt8 → List UInt8
  | true, [] => []
  | true, 10 :: bs => skipWsCommentsAux false bs
  | true, _ :: bs => skipWsCommentsAux true bs
  | false, [] => []
  | false, b :: bs =>
    if isDimacsWs b then skipWsCommentsAux false bs
    else if b == 99 then skipWsCommentsAux true bs
    else b :: bs

/-- Skip ASCII whitespace and `'c'` (`99`) comment lines. -/
def skipWsComments (bs : List UInt8) : List UInt8 :=
  skipWsCommentsAux false bs

/-- Skip zero or more whitespace bytes. -/
def skipWs : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if isDimacsWs b then skipWs bs else b :: bs

/-- Require at least one whitespace byte and skip any following whitespace. -/
def skipWs1 : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: bs => if isDimacsWs b then some (skipWs bs) else none

/-- Accumulate remaining digits of an unsigned decimal integer `< 2^28`, terminated by ws or EOF. -/
def parseDigitsAux (acc : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => some (acc, [])
  | b :: bs =>
    if isDimacsDigit b then
      let acc' := acc * 10 + (b.toNat - 48)
      if acc' < dimacsBound then parseDigitsAux acc' bs else none
    else if isDimacsWs b then
      some (acc, b :: bs)
    else
      none

/-- Parse a non-empty unsigned decimal integer `< 2^28`, terminated by whitespace or EOF. -/
def parseNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: bs =>
    if isDimacsDigit b then parseDigitsAux (b.toNat - 48) bs else none

/-- Parse leading comments/whitespace and the `p cnf <max_var> <num_clauses>` header. -/
def parseHeader (bs : List UInt8) : Option (Nat × Nat × List UInt8) := do
  match skipWsComments bs with
  | 112 :: bs1 =>
    let bs2 ← skipWs1 bs1
    match bs2 with
    | 99 :: 110 :: 102 :: bs3 =>
      let bs4 ← skipWs1 bs3
      let (mv, bs5) ← parseNat bs4
      let bs6 ← skipWs1 bs5
      let (nc, bs7) ← parseNat bs6
      some (mv, nc, bs7)
    | _ => none
  | _ => none

/-- Structural helper for `parseClause`: each literal consumes ≥ 1 byte, so `bs.length + 1` steps
suffice for any input `bs` without truncation. -/
def parseClauseAux : Nat → Nat → List (Literal Nat) → List UInt8 →
    Option (CNF.Clause Nat × List UInt8)
  | 0, _, _, _ => none
  | fuel + 1, mv, acc, bs =>
    match skipWsComments bs with
    | [] => none
    | 45 :: rest =>
      match parseNat rest with
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
      | none => none
    | b :: rest =>
      match parseNat (b :: rest) with
      | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
      | none => none

/-- Parse one `0`-terminated clause of signed decimal literals with variables in `1..mv`. -/
def parseClause (mv : Nat) (bs : List UInt8) : Option (CNF.Clause Nat × List UInt8) :=
  parseClauseAux (bs.length + 1) mv [] bs

/-- Parse `k` `0`-terminated clauses and require only whitespace/comments until EOF. -/
def parseClauses (mv : Nat) : Nat → CNF Nat → List UInt8 → Option (CNF Nat)
  | 0, cnf, bs => if (skipWsComments bs).isEmpty then some cnf else none
  | k + 1, cnf, bs => do
    let (cl, bs') ← parseClause mv bs
    parseClauses mv k (cnf.add cl) bs'

/-- Total pure specification of standard ASCII DIMACS CNF. -/
def parseDimacs (bs : List UInt8) : Option (CNF Nat) := do
  let (mv, nc, rest) ← parseHeader bs
  parseClauses mv nc CNF.empty rest

/-! ## DIMACS and Binary LRAT encoders -/

/-- ASCII space `' '` (`32 : UInt8`). -/
abbrev asciiSpace : UInt8 := ' '.toNat.toUInt8

/-- ASCII newline `'\n'` (`10 : UInt8`). -/
abbrev asciiNewline : UInt8 := '\n'.toNat.toUInt8

/-- ASCII minus `'-'` (`45 : UInt8`). -/
abbrev asciiMinus : UInt8 := '-'.toNat.toUInt8

/-- ASCII digit zero `'0'` (`48 : UInt8`). -/
abbrev asciiZero : UInt8 := '0'.toNat.toUInt8

/-- ASCII `'p'` (`112 : UInt8`). -/
abbrev asciiP : UInt8 := 'p'.toNat.toUInt8

/-- ASCII `'c'` (`99 : UInt8`). -/
abbrev asciiC : UInt8 := 'c'.toNat.toUInt8

/-- ASCII `'n'` (`110 : UInt8`). -/
abbrev asciiN : UInt8 := 'n'.toNat.toUInt8

/-- ASCII `'f'` (`102 : UInt8`). -/
abbrev asciiF : UInt8 := 'f'.toNat.toUInt8

/-- DIMACS problem header prefix `"p cnf "` (`[112, 32, 99, 110, 102, 32] : List UInt8`). -/
abbrev dimacsHeaderPrefix : List UInt8 :=
  [asciiP, asciiSpace, asciiC, asciiN, asciiF, asciiSpace]

/-- Structural helper for decimal ASCII integer encoding `natToBytes`. -/
def natToBytesAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d : UInt8 := (asciiZero.toNat + n % 10).toUInt8
    if n < 10 then d :: acc
    else natToBytesAux fuel (n / 10) (d :: acc)

/-- Decimal ASCII representation of `n : Nat`. -/
def natToBytes (n : Nat) : List UInt8 :=
  natToBytesAux (n + 1) n []

/-- Encode a single `Std.Sat.Literal Nat = Nat × Bool` as DIMACS ASCII bytes with trailing space. -/
def encodeDimacsLit (l : Literal Nat) : List UInt8 :=
  (if l.2 then [] else [asciiMinus]) ++ natToBytes l.1 ++ [asciiSpace]

/-- Encode a `CNF.Clause Nat` as DIMACS ASCII clause bytes terminated with `"0\n"`. -/
def encodeDimacsClause (cl : CNF.Clause Nat) : List UInt8 :=
  (cl.literals.flatMap encodeDimacsLit) ++ [asciiZero, asciiNewline]

/-- Compute the maximum variable index appearing across all literals in `cnf`. -/
def cnfMaxVar (cnf : CNF Nat) : Nat :=
  cnf.clauses.foldl (fun m cl => cl.literals.foldl (fun m' l => Nat.max m' l.1) m) 0

/-- Canonical ASCII DIMACS encoding of a `CNF Nat` into standard DIMACS CNF format bytes. -/
def encodeDimacs (cnf : CNF Nat) : List UInt8 :=
  dimacsHeaderPrefix ++
    natToBytes (cnfMaxVar cnf) ++ [asciiSpace] ++
    natToBytes cnf.clauses.size ++ [asciiNewline] ++
    (cnf.clauses.toList.flatMap encodeDimacsClause)

/-- Validity predicate for DIMACS round-trip (`cnfMaxVar`, clause count `< 2^28`, vars `≥ 1`). -/
def ValidDimacsCnf (cnf : CNF Nat) : Prop :=
  cnfMaxVar cnf < dimacsBound ∧ cnf.clauses.size < dimacsBound ∧
  ∀ cl ∈ cnf.clauses.toList, ∀ l ∈ cl.literals, 1 ≤ l.1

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
