/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm_fuel
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_commit_vxg1
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes
import LeanQbe.T.Examples.Vibesat.Proofs.Full
import LeanQbe.T.Examples.Vibesat.Link.Common

/-!
# Architecture-Neutral Certificate & Axiom Audit for `Vibesat` (`WasmVibesatAuditSpec`)

Verifies strictly standard axioms (`[propext, Classical.choice, Quot.sound]`) across
`Vibesat.Proofs.{XorGaussWasm,Search,Full}` and arch-neutral `Vibesat.Link.Common`,
keeping `0` `public import`s (`[M6]` leaf-test hygiene).
-/

set_option autoImplicit false

namespace AuditVibesatSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.entailsClause_filter_vals_false'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.entailsClause_filter_vals_false

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.xorVarsSound_of_mrkToggle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.xorVarsSound_of_mrkToggle

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.xorVarsSound_of_gotMask'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.xorVarsSound_of_gotMask

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm_wp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm_wp

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm_fuel_wp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_xorgauss_wasm_fuel_wp

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_commit_vxg1_wp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.vibesat_commit_vxg1_wp

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes_wp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes_wp

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostModule_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostModule_ok

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesat_solve_bytes_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesat_solve_bytes_unsat

/--
info: 'LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatUnsatPkg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatUnsatPkg

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod_ok

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_scc_chunks_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_scc_chunks_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_certScc_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_closed_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_closed_linked_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_solve_bytes_unsat_of_fnspec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_solve_bytes_unsat_of_fnspec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_unsat_correct_of_fnspec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_unsat_correct_of_fnspec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_run_unsat_of_fnspec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_run_unsat_of_fnspec

end AuditVibesatSpec
