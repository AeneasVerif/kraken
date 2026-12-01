module

public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.LratBytes
public import LeanQbe.T.Examples.DimacsLratBridge
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsRoundTrip

/-!
# ASCII DIMACS CNF Decoder & Round-Trip TCB (`LeanQbe/Claims/Core/Dimacs.lean`)

## Plain-English Claim
Arch-neutral `KeyDefinitions` and equivalence/round-trip theorems for the trusted ASCII DIMACS
CNF byte decoder shared across Kissat (`KissatFidelity`, `KissatPlain`, `ExportCnf`), `Vibesat`,
and `LratBytes`:
1. **Inline TCB restatement**: `isDimacsWs`, `isDimacsDigit`, `dimacsBound` (`2^28`),
   `skipWsComments`, `skipWs`, `skipWs1`, `parseDigitsAux`, `parseNat`, `parseHeader`,
   `parseClause`, `parseClauses`, `parseDimacs`, `encodeDimacs`, and `ValidDimacsCnf` are restated
   via kernel-checked `rfl` / `Iff.rfl` equations.
2. **Decoder deduplication (`ref_parseDimacs_eq_lratBytes`)**: The two pure copies of the DIMACS
   decoder (`Kissat.Ref.parseDimacs` and `LratBytes.parseDimacs`) are extensionally identical on
   all byte lists `bs : List UInt8`.
3. **Encoder-decoder round-trip (`parseDimacs_encodeDimacs`, `ref_parseDimacs_encodeDimacs`)**:
   Every valid `CNF Nat` (`ValidDimacsCnf cnf`, variables in `1 .. 2^28 - 1`, `< 2^28` clauses)
   round-trips cleanly through `encodeDimacs` into both `LratBytes.parseDimacs` and
   `Kissat.Ref.parseDimacs`.
4. **In-kernel non-vacuity**: Concrete byte inputs parsed to a recognizable UNSAT CNF and rejected
   when malformed.

## Trusted Definitions (TCB)
* `Std.Sat.CNF`, `Std.Sat.CNF.Unsat`, `Std.Sat.CNF.Sat`.
* `LratBytes.parseDimacs` / `Kissat.Ref.parseDimacs`, `LratBytes.encodeDimacs`, `ValidDimacsCnf`
  (restated inline below).

## Explicit Non-Claims / Known Gaps
* **Header limits**: Variable indices and header clause counts are bounded strictly below `2^28`
  (`dimacsBound`); larger values return `none`.
* **Trailing content**: Only ASCII whitespace and `'c'` comment lines may appear before `p cnf`,
  between clauses, or after the final clause; non-comment trailing bytes return `none`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Dimacs

open Std.Sat
open LeanQbe.T.Examples

public section

section KeyDefinitions

/-- ASCII whitespace bytes (`' '` or `9..13`). -/
theorem isDimacsWs_def (b : UInt8) :
    LratBytes.isDimacsWs b = (b == 32 || (9 ≤ b && b ≤ 13)) := rfl

/-- ASCII decimal digit bytes (`'0'..'9'`). -/
theorem isDimacsDigit_def (b : UInt8) :
    LratBytes.isDimacsDigit b = (48 ≤ b && b ≤ 57) := rfl

/-- Strict upper bound (`2^28`) on DIMACS header counts and variable indices. -/
theorem dimacsBound_def : LratBytes.dimacsBound = 2 ^ 28 := rfl

/-- Skip ASCII whitespace and `'c'` (`99`) comment lines until `'\n'` (`10`). -/
theorem skipWsComments_def (bs : List UInt8) :
    LratBytes.skipWsComments bs = LratBytes.skipWsCommentsAux false bs := rfl

/-- Skip zero or more whitespace bytes. -/
theorem skipWs_nil_def : LratBytes.skipWs [] = [] := rfl

theorem skipWs_cons_def (b : UInt8) (bs : List UInt8) :
    LratBytes.skipWs (b :: bs) =
      if LratBytes.isDimacsWs b then LratBytes.skipWs bs else b :: bs := rfl

/-- Require at least one whitespace byte and skip any following whitespace. -/
theorem skipWs1_cons_def (b : UInt8) (bs : List UInt8) :
    LratBytes.skipWs1 (b :: bs) =
      if LratBytes.isDimacsWs b then some (LratBytes.skipWs bs) else none := rfl

/-- Parse a non-empty unsigned decimal integer `< 2^28`, terminated by whitespace or EOF. -/
theorem parseNat_cons_def (b : UInt8) (bs : List UInt8) :
    LratBytes.parseNat (b :: bs) =
      if LratBytes.isDimacsDigit b then LratBytes.parseDigitsAux (b.toNat - 48) bs else none := rfl

/-- Parse leading comments/whitespace and the `p cnf <max_var> <num_clauses>` header. -/
theorem parseHeader_def (bs : List UInt8) :
    LratBytes.parseHeader bs =
      (match LratBytes.skipWsComments bs with
      | 112 :: bs1 => do
        let bs2 ← LratBytes.skipWs1 bs1
        match bs2 with
        | 99 :: 110 :: 102 :: bs3 =>
          let bs4 ← LratBytes.skipWs1 bs3
          let (mv, bs5) ← LratBytes.parseNat bs4
          let bs6 ← LratBytes.skipWs1 bs5
          let (nc, bs7) ← LratBytes.parseNat bs6
          some (mv, nc, bs7)
        | _ => none
      | _ => none) := rfl

/-- Parse one `0`-terminated clause of signed decimal literals with variables in `1..mv`. -/
theorem parseClause_def (mv : Nat) (bs : List UInt8) :
    LratBytes.parseClause mv bs = LratBytes.parseClauseAux (bs.length + 1) mv [] bs := rfl

/-- Parse `k` clauses (`0`: require only trailing whitespace/comments; `k + 1`: parse one clause
and recurse). -/
theorem parseClauses_zero_def (mv : Nat) (cnf : CNF Nat) (bs : List UInt8) :
    LratBytes.parseClauses mv 0 cnf bs =
      if (LratBytes.skipWsComments bs).isEmpty then some cnf else none := rfl

theorem parseClauses_succ_def (mv k : Nat) (cnf : CNF Nat) (bs : List UInt8) :
    LratBytes.parseClauses mv (k + 1) cnf bs = (do
      let (cl, bs') ← LratBytes.parseClause mv bs
      LratBytes.parseClauses mv k (cnf.add cl) bs') := rfl

/-- Total ASCII DIMACS CNF decoder (`LratBytes.parseDimacs`): parse `p cnf mv nc`, then `nc`
clauses into `CNF.empty`. -/
theorem parseDimacs_def (bs : List UInt8) :
    LratBytes.parseDimacs bs = (do
      let (mv, nc, rest) ← LratBytes.parseHeader bs
      LratBytes.parseClauses mv nc CNF.empty rest) := rfl

/-- Total ASCII DIMACS CNF decoder (`Kissat.Ref.parseDimacs`). -/
theorem ref_parseDimacs_def (bs : List UInt8) :
    Kissat.Ref.parseDimacs bs = (do
      let (mv, nc, rest) ← Kissat.Ref.parseHeader bs
      Kissat.Ref.parseClauses mv nc CNF.empty rest) := rfl

/-- Validity side-condition for DIMACS round-trip: `cnfMaxVar < 2^28`, `clauses.size < 2^28`,
and every literal uses a 1-based variable index (`1 ≤ l.1`). -/
theorem ValidDimacsCnf_def (cnf : CNF Nat) :
    LratBytes.ValidDimacsCnf cnf ↔
      LratBytes.cnfMaxVar cnf < LratBytes.dimacsBound ∧
      cnf.clauses.size < LratBytes.dimacsBound ∧
      ∀ cl ∈ cnf.clauses.toList, ∀ l ∈ cl.literals, 1 ≤ l.1 := Iff.rfl

/-- Canonical ASCII DIMACS encoder `LratBytes.encodeDimacs`. -/
theorem encodeDimacs_def (cnf : CNF Nat) :
    LratBytes.encodeDimacs cnf =
      LratBytes.dimacsHeaderPrefix ++
        LratBytes.natToBytes (LratBytes.cnfMaxVar cnf) ++ [LratBytes.asciiSpace] ++
        LratBytes.natToBytes cnf.clauses.size ++ [LratBytes.asciiNewline] ++
        (cnf.clauses.toList.flatMap LratBytes.encodeDimacsClause) := rfl

end KeyDefinitions

/-! ## Decoder Equivalence & Round-Trip Theorems -/

/-- Exact extensional equivalence between the two pure ASCII DIMACS parsers
(`Kissat.Ref.parseDimacs` and `LratBytes.parseDimacs`). -/
theorem ref_parseDimacs_eq_lratBytes (bs : List UInt8) :
    Kissat.Ref.parseDimacs bs = LratBytes.parseDimacs bs :=
  DimacsLratBridge.ref_parseDimacs_eq_lratBytes bs

/-- Exact round-trip: `LratBytes.parseDimacs (encodeDimacs cnf) = some cnf` for every
`ValidDimacsCnf cnf`. -/
theorem parseDimacs_encodeDimacs {cnf : CNF Nat} (h : LratBytes.ValidDimacsCnf cnf) :
    LratBytes.parseDimacs (LratBytes.encodeDimacs cnf) = some cnf :=
  LratBytes.parseDimacs_encodeDimacs h

/-- Exact round-trip corollary for `Kissat.Ref.parseDimacs`. -/
theorem ref_parseDimacs_encodeDimacs {cnf : CNF Nat} (h : LratBytes.ValidDimacsCnf cnf) :
    Kissat.Ref.parseDimacs (LratBytes.encodeDimacs cnf) = some cnf := by
  rw [ref_parseDimacs_eq_lratBytes]
  exact parseDimacs_encodeDimacs h

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete UNSAT CNF `"p cnf 1 2\n1 0\n-1 0\n"` (`(x1) ∧ (¬x1)`) as literal ASCII bytes. -/
@[expose] def sampleUnsatDimacs : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 50, 10, 49, 32, 48, 10, 45, 49, 32, 48, 10]

/-- `parseDimacs` decodes `sampleUnsatDimacs` into the 2-clause UNSAT formula `[[+1], [-1]]`. -/
theorem parseDimacs_sample_accept :
    LratBytes.parseDimacs sampleUnsatDimacs =
      some (CNF.mk #[CNF.Clause.ofLiterals [(1, true)], CNF.Clause.ofLiterals [(1, false)]]) :=
  rfl

/-- `parseDimacs` rejects malformed ASCII input `"not dimacs\n"` without a `p cnf` header. -/
theorem parseDimacs_sample_reject :
    LratBytes.parseDimacs [110, 111, 116, 32, 100, 105, 109, 97, 99, 115, 10] = none :=
  rfl

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/--
info: 'LeanQbe.Claims.Core.Dimacs.parseDimacs_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Dimacs.parseDimacs_def

/--
info: 'LeanQbe.Claims.Core.Dimacs.ref_parseDimacs_eq_lratBytes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Dimacs.ref_parseDimacs_eq_lratBytes

/--
info: 'LeanQbe.Claims.Core.Dimacs.parseDimacs_encodeDimacs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Dimacs.parseDimacs_encodeDimacs

/--
info: 'LeanQbe.Claims.Core.Dimacs.ref_parseDimacs_encodeDimacs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Dimacs.ref_parseDimacs_encodeDimacs

/--
info: 'LeanQbe.Claims.Core.Dimacs.parseDimacs_sample_accept' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Dimacs.parseDimacs_sample_accept

/--
info: 'LeanQbe.Claims.Core.Dimacs.parseDimacs_sample_reject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Dimacs.parseDimacs_sample_reject

end LeanQbe.Claims.Core.Dimacs
