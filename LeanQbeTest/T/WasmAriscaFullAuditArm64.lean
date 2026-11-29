/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Arm64.AriscaCertWasmFull

/-!
# AAPCS64 Arm64 Certificate & Axiom Audit for Track-1B Full Wasm-ARiSCA (`WasmAriscaFullAuditArm64`)

Kept strictly isolated from `WasmAriscaFullAuditX64.lean` (`0` `public import` for `[M6]`).
Verifies `<= std3` axioms on `Arm64.AriscaCertWasmFull` headlines and confirms binary-host bridge
composition with `ariscaArm64WasmFullCert.{labelsUnique_of_prog, code_infix_of_prog}`.
-/

set_option autoImplicit false

namespace AuditArm64

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AriscaCertWasmFull

theorem bridge_ok (h : _root_.Host)
    (hprog : @_root_.Host.prog h = ariscaArm64WasmFullCert.code) :
    @_root_.Host.LabelsUnique h ∧
      ariscaArm64WasmFullCert.code.IsInfixAt (@_root_.Host.prog h) 0 :=
  ⟨ariscaArm64WasmFullCert.labelsUnique_of_prog h hprog,
   ariscaArm64WasmFullCert.code_infix_of_prog h hprog⟩

/--
info: 'LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64Relinked_preserves_code_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64Relinked_preserves_code_bounds

/--
info: 'LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_code_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_code_eq

/--
info: 'LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_bounds_len'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_bounds_len

/--
info: 'LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_legalSigAll'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_legalSigAll

/--
info: 'LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_linked_scc_chunks_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_linked_scc_chunks_fnSpec

/--
info: 'LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_linked_certScc_fnSpec

/--
info: 'LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_bytes_eventually'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Arm64.AriscaCertWasmFull.ariscaArm64WasmFull_bytes_eventually

/--
info: '_private.LeanQbeTest.T.WasmAriscaFullAuditArm64.0.AuditArm64.bridge_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bridge_ok

end AuditArm64
