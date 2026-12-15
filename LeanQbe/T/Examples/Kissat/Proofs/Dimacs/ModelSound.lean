/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic

/-!
# Pure Soundness of `runKissatCheckModel` (`Proofs.Dimacs.ModelSound`)

Self-contained `FullMem`-free, `LratBytes`-free soundness proof bridging
`Spec.Dimacs.runKissatCheckModel` directly to `Ref.parseDimacs`, `Ref.checkModel_sound`,
and `∃ α, cnf.Sat α` (`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dimacs

/-- Extract a `1`-based `Bool` model array of size `mv + 1` from `valsBytes`, matching the
`1`-based variable indexing of `Ref.parseDimacs`. -/
@[expose] public def modelOfVals (mv : Nat) (valsBytes : List UInt8) : Array Bool :=
  Array.ofFn (n := mv + 1) fun i =>
    if i.1 == 0 then false else i8BytePos (valsBytes.getD (2 * (i.1 - 1)) 0)

private theorem evalLitVals_implies_model {mv l : Nat} {valsBytes : List UInt8}
    (hlt : l < 2 * mv) (h : evalLitVals valsBytes l = true) :
    evalVar (modelOfVals mv valsBytes) (kissatLitToDimacsLiteral l).1 =
      (kissatLitToDimacsLiteral l).2 := by
  have hvlt : litVar l < mv := by unfold litVar; omega
  have hev : evalVar (modelOfVals mv valsBytes) (litVar l + 1) =
      i8BytePos (valsBytes.getD (2 * litVar l) 0) := by
    simp [evalVar, modelOfVals, hvlt]
  unfold evalLitVals at h
  simp only [kissatLitToDimacsLiteral, hev]
  cases hs : litSign l
  · rw [hs] at h; simpa using h
  · rw [hs] at h; dsimp only at h
    unfold i8ByteNeg at h; unfold i8BytePos
    grind

private theorem checkClauseValsAux_sound {fuel mv : Nat} {valsBytes : List UInt8}
    {sat sat' : Bool} {acc : List (Literal Nat)} {bs rest : List UInt8}
    (hsat : sat = true → ∃ lit ∈ acc, evalVar (modelOfVals mv valsBytes) lit.1 = lit.2)
    (h : checkClauseValsAux fuel mv valsBytes sat bs = some (sat', rest)) :
    ∃ cl, parseClauseAux fuel mv acc bs = some (cl, rest) ∧
      (sat' = true → cl.Sat (evalVar (modelOfVals mv valsBytes))) := by
  induction fuel generalizing sat acc bs with
  | zero => simp [checkClauseValsAux] at h
  | succ fuel ih =>
    rw [checkClauseValsAux] at h
    rw [parseClauseAux_eq_nextLitPure]
    cases hn : nextLitPure mv bs with
    | err => rw [hn] at h; cases h
    | endClause rest' =>
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨CNF.Clause.ofLiterals acc.reverse, rfl, fun ht => ?_⟩
      obtain ⟨lit, hmem, heq⟩ := hsat ht
      rw [CNF.Clause.sat_iff_exists_mem_eq]
      exact ⟨lit, by rw [← CNF.Clause.mem_literals_iff]; simp [hmem], heq⟩
    | lit l rest' =>
      rw [hn] at h
      have ⟨hlt, _, _⟩ := nextLitPure_lit_bounds hn
      refine ih (fun ht => ?_) h
      simp only [Bool.or_eq_true] at ht
      rcases ht with h1 | h2
      · obtain ⟨lit, hmem, heq⟩ := hsat h1
        exact ⟨lit, List.mem_cons_of_mem _ hmem, heq⟩
      · exact ⟨kissatLitToDimacsLiteral l, List.mem_cons_self,
          evalLitVals_implies_model hlt h2⟩

private theorem checkClausesVals_sound {mv k : Nat} {valsBytes bs : List UInt8}
    {accCnf : CNF Nat}
    (hacc : accCnf.Sat (evalVar (modelOfVals mv valsBytes)))
    (h : checkClausesVals mv valsBytes k bs = true) :
    ∃ cnf, parseClauses mv k accCnf bs = some cnf ∧
      cnf.Sat (evalVar (modelOfVals mv valsBytes)) := by
  induction k generalizing accCnf bs with
  | zero =>
    simp only [checkClausesVals] at h
    exact ⟨accCnf, by
      dsimp only [parseClauses]
      simp [Dimacs.parseClauses, show Dimacs.skipWsComments = skipWsComments from rfl, h], hacc⟩
  | succ k ih =>
    simp only [checkClausesVals] at h
    cases hc : checkClauseValsAux (bs.length + 1) mv valsBytes false bs with
    | none => rw [hc] at h; cases h
    | some p =>
      rcases p with ⟨sat, rest⟩
      rw [hc] at h
      cases sat with
      | false => cases h
      | true =>
        obtain ⟨cl, hcl, hcl_sat⟩ := checkClauseValsAux_sound (acc := []) (by simp) hc
        have hpc : parseClause mv bs = some (cl, rest) := hcl
        have hadd_sat : (accCnf.add cl).Sat (evalVar (modelOfVals mv valsBytes)) :=
          CNF.sat_add.mpr ⟨hcl_sat rfl, hacc⟩
        obtain ⟨cnf, hpc', hsat'⟩ := ih hadd_sat h
        exact ⟨cnf, by
          dsimp only [parseClauses]
          simp [Dimacs.parseClauses, show Dimacs.parseClause = parseClause from rfl, hpc,
            hpc'], hsat'⟩

/-- Pure soundness of `Spec.Dimacs.runKissatCheckModel`, bridging `Ref.parseDimacs` directly to
`Ref.checkModel_sound`. -/
public theorem runKissatCheckModel_sound {cnfBytes valsBytes : List UInt8} {mv_max : Nat}
    (h : runKissatCheckModel cnfBytes valsBytes mv_max = true) :
    ∃ cnf mv, parseDimacs cnfBytes = some cnf ∧
      checkModel cnf (modelOfVals mv valsBytes) = true ∧
      ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α := by
  unfold runKissatCheckModel at h
  cases hh : parseHeader cnfBytes with
  | none => rw [hh] at h; cases h
  | some p =>
    rcases p with ⟨mv, nc, rest⟩
    rw [hh] at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨cnf, hcls, hsat⟩ := checkClausesVals_sound (accCnf := CNF.empty) (by simp) h
      have hcm : checkModel cnf (modelOfVals mv valsBytes) = true :=
        (checkModel_iff_sat cnf (modelOfVals mv valsBytes)).mpr hsat
      have hsound := checkModel_sound hcm
      exact ⟨cnf, mv, by simp [parseDimacs, hh, hcls], hcm, hsound.1, hsound.2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
