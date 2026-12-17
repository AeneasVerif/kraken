/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Basic

/-!
# Pure Canonical ASCII DIMACS CNF Format (`Dimacs.Format`)

Single `@[expose]` pure source of truth (`0` theorems, `0` C0/Kraken/Logic imports) for:
- ASCII DIMACS CNF parser (`isDimacsWs`, `isDimacsDigit`, `dimacsBound`, `skipWsCommentsAux`,
  `skipWsComments`, `skipWs`, `skipWs1`, `parseDigitsAux`, `parseNat`, `parseHeader`,
  `parseClauseAux`, `parseClause`, `parseClauses`, `parseDimacs`).
- ASCII decimal/literal/clause/header encoders (`ascii*`, `dimacsHeaderPrefix`, `natToBytesAux`,
  `natToBytes`, `encodeDimacsLit`, `encodeDimacsClause`, `cnfMaxVar`, `encodeDimacsWithMv`,
  `encodeDimacs`).
- Canonical validity predicate (`ValidDimacsCnf`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Dimacs

open Std.Internal.Sat

/-! ## 1. Pure specification of ASCII DIMACS CNF (`parseDimacs`) -/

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

/-! ## 2. Canonical ASCII DIMACS encoder & validity predicate -/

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

/-- Generalized ASCII DIMACS encoder parameterized by an explicit header variable count `nv` and
clause list `cls`. -/
def encodeDimacsWithMv (nv : Nat) (cls : List (CNF.Clause Nat)) : List UInt8 :=
  dimacsHeaderPrefix ++
    natToBytes nv ++ [asciiSpace] ++
    natToBytes cls.length ++ [asciiNewline] ++
    (cls.flatMap encodeDimacsClause)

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

end LeanQbe.T.Examples.Dimacs
