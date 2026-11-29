/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.LratBytes

/-!
# `Kissat.Ref.parseDimacs` <-> `LratBytes.parseDimacs` Equivalence Bridge (`DimacsLratBridge`)

Single shared proof of extensional equality between the pure `Kissat.Ref` ASCII DIMACS parser
and `LratBytes`'s parser (`skipWsCommentsAux` .. `parseDimacs`), imported privately by
`Bitblast.FidelityBridgeLemmas`, `BvDecideBridge`, and `Kissat.ExportCnfEntryProof0`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.DimacsLratBridge

open Std.Sat
open LeanQbe.T.Examples

private theorem ref_isDimacsWs_eq (b : UInt8) :
    Kissat.Ref.isDimacsWs b = LratBytes.isDimacsWs b := rfl

private theorem ref_isDimacsDigit_eq (b : UInt8) :
    Kissat.Ref.isDimacsDigit b = LratBytes.isDimacsDigit b := rfl

private theorem ref_dimacsBound_eq :
    Kissat.Ref.dimacsBound = LratBytes.dimacsBound := rfl

theorem ref_skipWsCommentsAux_eq (inComment : Bool) (bs : List UInt8) :
    Kissat.Ref.skipWsCommentsAux inComment bs =
      LratBytes.skipWsCommentsAux inComment bs := by
  induction bs generalizing inComment with
  | nil => cases inComment <;> rfl
  | cons b bs ih =>
    cases inComment
    · by_cases hw : LratBytes.isDimacsWs b
      · simp [Kissat.Ref.skipWsCommentsAux, LratBytes.skipWsCommentsAux,
          ref_isDimacsWs_eq, hw, ih]
      · by_cases hc : b == 99 <;>
          simp [Kissat.Ref.skipWsCommentsAux, LratBytes.skipWsCommentsAux,
            ref_isDimacsWs_eq, hw, hc, ih]
    · by_cases h10 : b = 10
      · subst h10
        simp [Kissat.Ref.skipWsCommentsAux, LratBytes.skipWsCommentsAux, ih false]
      · rw [Kissat.Ref.skipWsCommentsAux.eq_3, LratBytes.skipWsCommentsAux.eq_3] <;>
          first | exact ih true | exact h10

theorem ref_skipWsComments_eq (bs : List UInt8) :
    Kissat.Ref.skipWsComments bs = LratBytes.skipWsComments bs :=
  ref_skipWsCommentsAux_eq false bs

theorem ref_skipWs_eq (bs : List UInt8) :
    Kissat.Ref.skipWs bs = LratBytes.skipWs bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases hw : LratBytes.isDimacsWs b <;>
      simp [Kissat.Ref.skipWs, LratBytes.skipWs, ref_isDimacsWs_eq, hw, ih]

theorem ref_skipWs1_eq (bs : List UInt8) :
    Kissat.Ref.skipWs1 bs = LratBytes.skipWs1 bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [Kissat.Ref.skipWs1, LratBytes.skipWs1, ref_isDimacsWs_eq, ref_skipWs_eq]

theorem ref_parseDigitsAux_eq (acc : Nat) (bs : List UInt8) :
    Kissat.Ref.parseDigitsAux acc bs = LratBytes.parseDigitsAux acc bs := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    by_cases hd : LratBytes.isDimacsDigit b
    · by_cases hlt : acc * 10 + (b.toNat - 48) < LratBytes.dimacsBound <;>
        simp [Kissat.Ref.parseDigitsAux, LratBytes.parseDigitsAux,
          ref_isDimacsDigit_eq, ref_dimacsBound_eq, hd, hlt, ih]
    · by_cases hw : LratBytes.isDimacsWs b <;>
        simp [Kissat.Ref.parseDigitsAux, LratBytes.parseDigitsAux,
          ref_isDimacsDigit_eq, ref_isDimacsWs_eq, hd, hw]

theorem ref_parseNat_eq (bs : List UInt8) :
    Kissat.Ref.parseNat bs = LratBytes.parseNat bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [Kissat.Ref.parseNat, LratBytes.parseNat, ref_isDimacsDigit_eq,
      ref_parseDigitsAux_eq]

theorem ref_parseHeader_eq (bs : List UInt8) :
    Kissat.Ref.parseHeader bs = LratBytes.parseHeader bs := by
  simp only [Kissat.Ref.parseHeader, LratBytes.parseHeader,
    ref_skipWsComments_eq, ref_skipWs1_eq, ref_parseNat_eq]
  rfl

theorem ref_parseClauseAux_eq (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) :
    Kissat.Ref.parseClauseAux fuel mv acc bs = LratBytes.parseClauseAux fuel mv acc bs := by
  induction fuel generalizing acc bs with
  | zero => rfl
  | succ fuel ih =>
    simp only [Kissat.Ref.parseClauseAux, LratBytes.parseClauseAux,
      ref_skipWsComments_eq, ref_parseNat_eq, ih]
    rfl

theorem ref_parseClause_eq (mv : Nat) (bs : List UInt8) :
    Kissat.Ref.parseClause mv bs = LratBytes.parseClause mv bs :=
  ref_parseClauseAux_eq (bs.length + 1) mv [] bs

theorem ref_parseClauses_eq (mv k : Nat) (cnf : CNF Nat) (bs : List UInt8) :
    Kissat.Ref.parseClauses mv k cnf bs = LratBytes.parseClauses mv k cnf bs := by
  induction k generalizing cnf bs with
  | zero =>
    simp only [Kissat.Ref.parseClauses, LratBytes.parseClauses, ref_skipWsComments_eq]
  | succ k ih =>
    simp only [Kissat.Ref.parseClauses, LratBytes.parseClauses, ref_parseClause_eq, ih]

/-- Extensional equality between `Kissat.Ref.parseDimacs` and `LratBytes.parseDimacs`. -/
theorem ref_parseDimacs_eq_lratBytes (bs : List UInt8) :
    Kissat.Ref.parseDimacs bs = LratBytes.parseDimacs bs := by
  simp only [Kissat.Ref.parseDimacs, LratBytes.parseDimacs, ref_parseHeader_eq]
  cases LratBytes.parseHeader bs with
  | none => rfl
  | some hdr => exact ref_parseClauses_eq hdr.1 hdr.2.1 CNF.empty hdr.2.2

end LeanQbe.T.Examples.DimacsLratBridge
