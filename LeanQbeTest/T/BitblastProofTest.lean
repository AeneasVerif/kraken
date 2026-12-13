/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Proofs.Full
import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_validate
import LeanQbe.T.Examples.Bitblast.Proofs.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_coi_mark
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dimacs_write
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_solve_bytes
import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
meta import LeanQbe.T.Examples.Bitblast.Proofs.Full
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Smoke Tests & Axiom Audit for `Bitblast.Proof` (`S2c`)

Verifies concrete `Mem 64` non-vacuity (`nvProgBytes`), `BVProg.parse` parity, and single-line
`#print axioms` (`<= std3`, `< 115c`) for `bitblast_moduleOk`, `bv_solve_bytes_unsat_wp`,
`nv_bv_solve_bytes_unsat`, and core component WP theorems (`Validate`, `Aig`, `Tseitin`, `Driver`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.BitblastProofTest

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Proofs.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Aig
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Driver

#guard nvProgBytes.length == 52
#guard BVProg.parse nvProgBytes == some (.const false)
#guard bitblastModule.fns.length == 64
#guard bitblastSpecTable.length == 65

/-- `kissatSolveBytesUnsatSpec` refines `Kissat.Spec.Solver.solveBytesSpec`. -/
theorem kissatSolveBytesUnsatSpec_refines_solveBytesSpec :
    ∀ {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost},
      kissatSolveBytesUnsatSpec xs m Q X →
      LeanQbe.T.Examples.Kissat.Spec.Solver.solveBytesSpec xs m Q X := by
  rintro ⟨cnfPtr, cnfLen, workPtr, workCap, _fuel, ⟨⟩⟩ m Q _X
    ⟨cnfBytes, R, hcl, hcfit, hwfit, hm, hQ⟩
  refine ⟨(cnfBytes, workCap.toNat), R, ⟨?_, by simp, hcfit, hwfit⟩, hm,
    fun ⟨r, ()⟩ () m' ⟨_, hr20, _⟩ hm' => hQ r m' hm' hr20⟩
  apply BitVec.eq_of_toNat_eq
  rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``kissatSolveBytesUnsatSpec_refines_solveBytesSpec, ``bitblast_moduleOk,
  ``bv_solve_bytes_unsat_wp, ``nv_bv_solve_bytes_unsat, ``nvProgBytes_valid,
  ``nvProgBytes_trivialUnsat, ``nvMem_ok, ``bv_validate_wp,
  ``LeanQbe.T.Examples.Bitblast.Proofs.Aig.cert, ``bv_coi_mark_wp,
  ``bv_dimacs_write_wp, ``bv_solve_bytes_wp]
end LeanQbeTest.T.BitblastProofTest
