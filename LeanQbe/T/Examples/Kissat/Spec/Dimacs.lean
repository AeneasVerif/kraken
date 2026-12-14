/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws_comments
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_next_lit
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model

/-!
# Canonical Upward-Only Specification Module for `Dimacs` (`Spec.Dimacs`)

Coalesced specification module defining `Dimacs` contracts and `specs` matching
`Src.Dimacs.fns` 1-to-1 (`0` `Src.*` / `Proof.*` imports, `4` protected-caller projections).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Specification of `kissat_is_ws(b)`. -/
@[expose] def kissatIsWsSpec : Spec [i64] [.bool] := fun (b, ()) m Q _ =>
  Q (isWsWord b, ()) m

/-- Specification of `kissat_is_digit(b)`. -/
@[expose] def kissatIsDigitSpec : Spec [i64] [.bool] := fun (b, ()) m Q _ =>
  Q (isDigitWord b, ()) m

/-- Specification of `kissat_skip_ws1(end, d)`. -/
@[expose] def kissatSkipWs1Spec : Spec [i64, i64] [.bool] := fun (cend, d_ptr, ()) m Q _ =>
  ∃ (d : KissatDimacs) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (R : Mem 64 → Prop),
    d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ R) m ∧
    match skipWs1 (cnfBytes.drop i0) with
    | none => Q (false, ()) m
    | some rest =>
      ∀ j m', i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j }.At d_ptr) ⋆ R) m' →
        Q (true, ()) m'

/-- Specification of `kissat_read_nat(end, d)`. -/
@[expose] def kissatReadNatSpec : Spec [i64, i64] [.bool] := fun (cend, d_ptr, ()) m Q _ =>
  ∃ (d : KissatDimacs) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (R : Mem 64 → Prop),
    d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ R) m ∧
    match parseNat (cnfBytes.drop i0) with
    | none => Q (false, ()) m
    | some (v, rest) =>
      ∀ j m', v < dimacsBound → i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j,
                       val := BitVec.ofNat 64 v }.At d_ptr) ⋆ R) m' →
        Q (true, ()) m'

/-- Specification of `kissat_skip_clause(cnf_end, d)`. -/
@[expose] def kissatSkipClauseSpec : Spec [i64, i64] [.bool] := fun (cend, d_ptr, ()) m Q _ =>
  ∃ (d : KissatDimacs) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (R : Mem 64 → Prop),
    d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ R) m ∧
    match parseClause d.mv.toNat (cnfBytes.drop i0) with
    | none =>
      ∀ cur' val' m',
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cur', val := val' }.At d_ptr) ⋆ R) m' →
        Q (false, ()) m'
    | some (cl, rest) =>
      ∀ j m', (∀ lit ∈ cl.literals, 1 ≤ lit.1) → i0 < j → j ≤ cnfBytes.length →
        cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j, val := 0#64 }.At d_ptr) ⋆ R) m' →
        Q (true, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Dimacs.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_is_ws", [i64], [.bool], kissatIsWsSpec, true⟩
  , ⟨"kissat_is_digit", [i64], [.bool], kissatIsDigitSpec, true⟩
  , ⟨"kissat_skip_ws_comments", [i64, i64], [i64], kissatSkipWsCommentsSpec, true⟩
  , ⟨"kissat_skip_ws1", [i64, i64], [.bool], kissatSkipWs1Spec, true⟩
  , ⟨"kissat_read_nat", [i64, i64], [.bool], kissatReadNatSpec, true⟩
  , ⟨"kissat_parse_header", [i64, i64, i64], [.bool], kissatParseHeaderSpec, true⟩
  , ⟨"kissat_next_lit", [i64, i64], [i64], kissatNextLitSpec, true⟩
  , ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], kissatCheckModelSpec, true⟩
  , ⟨"kissat_skip_clause", [i64, i64], [.bool], kissatSkipClauseSpec, true⟩ ]

theorem mem_kissat_parse_header :
    ⟨"kissat_parse_header", [i64, i64, i64], [.bool], kissatParseHeaderSpec, true⟩ ∈ specs := by
  simp [specs]

theorem has_kissat_skip_ws_comments {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_skip_ws_comments" kissatSkipWsCommentsSpec :=
  Env.Sat.has h (List.mem_of_getElem? (rfl : specs[2]? = some _)) kissatSkipWsCommentsSpec_xfree

theorem has_kissat_parse_header {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_parse_header" kissatParseHeaderSpec :=
  Env.Sat.has h mem_kissat_parse_header kissatParseHeaderSpec_xfree

theorem has_kissat_check_model {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_check_model" kissatCheckModelSpec :=
  Env.Sat.has h (List.mem_of_getElem? (rfl : specs[7]? = some _)) kissatCheckModelSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
