/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Examples.Arisca.WasmFull.Link

/-!
# Arch-Free Soundness & Axiom Audit for Track-1B Full Wasm-ARiSCA (`WasmAriscaFullAuditSpec`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0` `public import`
for `[M6]` compliance). Verifies that all `MainCertBinaryHost.LinkedCertScc.*`, `WasmFull/Proof*`,
and `WasmFull/Link` headline theorems depend only on standard Lean axioms (`<= std3`, `0` `sorry`,
`0` `native_decide`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaFullAuditSpec

open LeanQbe.T LeanQbe.T.Examples.Arisca.WasmFull

theorem hostAriscaFullMod_shape :
    hostAriscaFullMod.fns.length = 47 ∧
      hostAriscaFullMod.externs = [wasmGuestExtern] ∧
      hostAriscaFullMod.exits = [] :=
  ⟨rfl, rfl, rfl⟩

/--
info: 'LeanQbe.T.LinkedCertScc.labelsUnique_of_prog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LinkedCertScc.labelsUnique_of_prog

/--
info: 'LeanQbe.T.LinkedCertScc.code_infix_of_prog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LinkedCertScc.code_infix_of_prog

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.arisca_full_solve_and_check_aig_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.arisca_full_solve_and_check_aig_wp

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.arisca_full_solve_and_check_bytes_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.arisca_full_solve_and_check_bytes_wp

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.hostAriscaFullMod_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.hostAriscaFullMod_ok

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.bitblast_to_arisca_full_solve_and_check_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.bitblast_to_arisca_full_solve_and_check_sound

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.wasmSandboxEnv_le_semChunks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.wasmSandboxEnv_le_semChunks

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.linked_full_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.linked_full_fnSpec

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.linked_scc_chunks_full_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.linked_scc_chunks_full_fnSpec

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.linked_certScc_full_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.linked_certScc_full_fnSpec

/--
info: 'LeanQbe.T.Examples.Arisca.WasmFull.linked_full_bytes_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Arisca.WasmFull.linked_full_bytes_sound

end LeanQbeTest.T.WasmAriscaFullAuditSpec
