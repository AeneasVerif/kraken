/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_next_lit
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_skip_clause` (`Proofs.Dimacs.kissat_skip_clause`)
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

private theorem loadVal_dimacs_cur (d : KissatDimacs) (d_ptr : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 (d_ptr + 16#64) = some d.cur := by
  have hcell : ∃ F : Mem 64 → Prop, (cell64 (d_ptr + 16#64) d.cur ⋆ F) m := by
    framecalc using hm
  obtain ⟨F, hF⟩ := hcell
  exact loadVal_cell64 hF

theorem kissat_skip_clause_wp (Γ : Env)
    (hNL : Γ.Has "kissat_next_lit" kissatNextLitSpec) :
    ∀ xs m Q X, kissatSkipClauseSpec xs m Q X →
      Func.wp Γ kissat_skip_clause_body xs m Q X := by
  rintro ⟨cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, cnf_ptr, bs, i0, R, hcur, rfl, hbound, hi0, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [])
        (fun _ mL =>
          ∃ (j : Nat) (curVal : BitVec 64) (acc : List (Literal Nat)),
            i0 ≤ j ∧ j ≤ bs.length ∧
            (∀ lit ∈ acc, 1 ≤ lit.1) ∧
            parseClauseAux ((bs.drop j).length + 1) d.mv.toNat acc (bs.drop j) =
              parseClause d.mv.toNat (bs.drop i0) ∧
            (bytes cnf_ptr bs ⋆
              Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j, val := curVal }.At d_ptr) ⋆ R) mL)
        (fun _ mL =>
          ((cnf_ptr + BitVec.ofNat 64 bs.length) -
            (loadVal mL i64 (d_ptr + 16#64)).getD 0#64).toNat)
        (fun J hLoop => ?_)
        (fun J _ mL ⟨j, curVal, acc, hij, hjl, hacc, hpc, hmL⟩ hLoop => ?_)
      · sym =>
          fsteps
          ftactic =>
            refine ⟨i0, d.val, [], Nat.le_refl _, hi0, (fun _ h => by nomatch h), rfl, ?_⟩
            rw [← hcur]
            exact hm
      · rw [Blocks.get_here]; dsimp only
        have hload_j :
            (loadVal mL i64 (d_ptr + 16#64)).getD 0#64 = cnf_ptr + BitVec.ofNat 64 j := by
          have hl := loadVal_dimacs_cur
            ({ d with cur := cnf_ptr + BitVec.ofNat 64 j, val := curVal })
            d_ptr (bytes cnf_ptr bs ⋆ R) mL (by framecalc)
          rw [hl]; rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            c0_hcall hNL
            · refine ⟨{ d with cur := cnf_ptr + BitVec.ofNat 64 j, val := curVal },
                cnf_ptr, bs, j, R, rfl, rfl, hbound, hjl, hmL, ?_⟩
              rw [parseClauseAux_eq_nextLitPure] at hpc
              cases hn : nextLitPure d.mv.toNat (bs.drop j) with
              | err =>
                rw [hn] at hpc; dsimp only at hpc
                rw [← hpc] at hQ; dsimp only at hQ
                intro cur' val' m' hm'
                dsimp only
                sym =>
                  fsteps
                  ftactic => exact hQ cur' val' m' hm'
              | endClause rest' =>
                rw [hn] at hpc; dsimp only at hpc
                rw [← hpc] at hQ; dsimp only at hQ
                intro j' m' hjj' hj'l hdrop' hm'
                dsimp only
                sym =>
                  fsteps
                  ftactic =>
                    refine hQ j' m' ?_ (by omega) hj'l hdrop' hm'
                    intro lit hmem
                    simp only [CNF.Clause.literals_ofLiterals, List.mem_reverse] at hmem
                    exact hacc lit hmem
              | lit l rest' =>
                rw [hn] at hpc; dsimp only at hpc
                intro j' m' hl1 hl2 hjj' hj'l hdrop' hm'
                dsimp only
                sym =>
                  fsteps
                  · ftactic =>
                      have hload_j' :
                          (loadVal m' i64 (d_ptr + 16#64)).getD 0#64 =
                            cnf_ptr + BitVec.ofNat 64 j' := by
                        let d' : KissatDimacs :=
                          { d with
                            cur := cnf_ptr + BitVec.ofNat 64 j',
                            val := BitVec.ofNat 64 l }
                        have hl := loadVal_dimacs_cur d' d_ptr (bytes cnf_ptr bs ⋆ R) m'
                          (by framecalc)
                        rw [hl]; rfl
                      rw [hload_j, hload_j', cursor_sub_eq hbound hj'l, cursor_sub_eq hbound hjl,
                        BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : bs.length - j' < 2 ^ 64),
                        BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : bs.length - j < 2 ^ 64)]
                      omega
                  · ftactic =>
                      have hacc' : ∀ lit ∈ kissatLitToDimacsLiteral l :: acc, 1 ≤ lit.1 := by
                        intro lit hmem
                        rcases List.mem_cons.mp hmem with rfl | hmem'
                        · unfold kissatLitToDimacsLiteral; dsimp only; omega
                        · exact hacc lit hmem'
                      have hpc' :
                          parseClauseAux ((bs.drop j').length + 1) d.mv.toNat
                            (kissatLitToDimacsLiteral l :: acc) (bs.drop j') =
                            parseClause d.mv.toNat (bs.drop i0) := by
                        rw [← hpc, ← hdrop']
                        exact parseClauseAux_fuel_irrel
                          (by simp only [List.length_drop]; omega)
                          (by simp only [List.length_drop]; omega)
                      exact ⟨j', BitVec.ofNat 64 l, kissatLitToDimacsLiteral l :: acc,
                        by omega, hj'l, hacc', hpc', hm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
