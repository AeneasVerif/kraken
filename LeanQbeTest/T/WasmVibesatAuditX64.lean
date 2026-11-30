/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Examples.Vibesat.Link.Amd64

/-!
# SysV x64 Certificate & Axiom Audit for `Vibesat` (`WasmVibesatAuditX64`)

Kept strictly isolated from `WasmVibesatAuditArm64.lean` (`0` `public import` for `[M6]`).
Verifies `<= std3` axioms on `Vibesat.Link.Amd64` headlines and confirms binary-host bridge
composition with `vibesatX64HostCert.{labelsUnique_of_prog, code_infix_of_prog}`.
-/

set_option autoImplicit false

namespace AuditVibesatX64

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Vibesat.Link.Amd64

theorem bridge_ok (h : _root_.Host)
    (hprog : @_root_.Host.prog h = vibesatX64HostCert.code) :
    @_root_.Host.LabelsUnique h ∧
      vibesatX64HostCert.code.IsInfixAt (@_root_.Host.prog h) 0 :=
  ⟨vibesatX64HostCert.labelsUnique_of_prog h hprog,
   vibesatX64HostCert.code_infix_of_prog h hprog⟩

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesatX64HostCert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesatX64HostCert

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_bound

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_bound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_bound_le

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_scc_chunks_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_scc_chunks_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_certScc_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_linked_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_closed_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_closed_linked_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_unsat

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_unsat_correct

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_run_unsat

/--
info: '_private.LeanQbeTest.T.WasmVibesatAuditX64.0.AuditVibesatX64.bridge_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bridge_ok

end AuditVibesatX64
