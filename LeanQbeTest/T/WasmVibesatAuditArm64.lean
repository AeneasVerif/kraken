/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Examples.Vibesat.Link.Arm64

/-!
# AAPCS64 Arm64 Certificate & Axiom Audit for `Vibesat` (`WasmVibesatAuditArm64`)

Kept strictly isolated from `WasmVibesatAuditX64.lean` (`0` `public import` for `[M6]`).
Verifies `<= std3` axioms on `Vibesat.Link.Arm64` headlines and confirms binary-host bridge
composition with `vibesatArm64HostCert.{labelsUnique_of_prog, code_infix_of_prog}`.
-/

set_option autoImplicit false

namespace AuditVibesatArm64

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Vibesat.Link.Arm64

theorem bridge_ok (h : _root_.Host)
    (hprog : @_root_.Host.prog h = vibesatArm64HostCert.code) :
    @_root_.Host.LabelsUnique h ∧
      vibesatArm64HostCert.code.IsInfixAt (@_root_.Host.prog h) 0 :=
  ⟨vibesatArm64HostCert.labelsUnique_of_prog h hprog,
   vibesatArm64HostCert.code_infix_of_prog h hprog⟩

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesatArm64HostCert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesatArm64HostCert

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_solve_bytes_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_solve_bytes_bound

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_solve_bytes_bound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_solve_bytes_bound_le

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_linked_scc_chunks_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_linked_scc_chunks_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_linked_certScc_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_linked_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_closed_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_closed_linked_fnSpec

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_solve_bytes_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_solve_bytes_unsat

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_unsat_correct

/--
info: 'LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Vibesat.Link.Arm64.vibesat_arm64_run_unsat

/--
info: '_private.LeanQbeTest.T.WasmVibesatAuditArm64.0.AuditVibesatArm64.bridge_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bridge_ok

end AuditVibesatArm64
