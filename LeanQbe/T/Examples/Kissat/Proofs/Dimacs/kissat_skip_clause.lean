/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `kissat_skip_clause` (`Proofs.Dimacs.kissat_skip_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

private theorem loadVal_dimacs_cur (d : KissatDimacs) (d_ptr : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 (d_ptr + 16#64) = some d.cur := by
  have hm_c : (bytes d_ptr d.toBytes ⋆ R) m := hm
  rw [FC.bytes_slice d_ptr d.toBytes 16 8 (by rw [KissatDimacs.toBytes_length]; decide)
    (by rw [KissatDimacs.toBytes_length]; decide), KissatDimacs.slice_cur] at hm_c
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 64)
    (by rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l,
      Std.ExtHashMap.sep_comm_l] at hm_c; exact hm_c) (by decide)

public theorem kissat_skip_clause_wp (Γ : Env)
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
            d_ptr (bytes cnf_ptr bs ⋆ R) mL
            (by rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l] at hmL; exact hmL)
          rw [hl]; rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ ?_
            dsimp only [LeanQbe.T.vals, Arg.val]
            apply hNL
            · refine ⟨{ d with cur := cnf_ptr + BitVec.ofNat 64 j, val := curVal },
                cnf_ptr, bs, j, R, rfl, rfl, hbound, hjl, hmL, ?_⟩
              rw [show Dimacs.parseClauseAux = parseClauseAux from rfl] at hpc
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
                          (by rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l] at hm'
                              exact hm')
                        rw [hl]; rfl
                      rw [hload_j, hload_j']; grind (instances := 0)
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
