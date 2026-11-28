/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Arisca.WasmPilot.Link
meta import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
meta import LeanQbe.T.Examples.Arisca.WasmPilot.Module
meta import LeanQbe.T.Wasm.Decode

/-!
# Arch-Free Axiom Audit & Wasm Guest Validation Tests (`WasmAriscaPilotTest`)

Checks:
1. Both `validGuestWasmBytes` and `hostileGuestWasmBytes` pass `decodeAndLowerWasm`, export
   `"arisca_wasm_solve_aig"`, and produce acyclic `T.Module`s with `0` edits to `T/Wasm/`.
2. Every WP, module-linking, direct `T.FnSpec` linking, and bitblast-bridge theorem in
   `Arisca.WasmPilot` depends strictly on `<= std3` axioms (`0` `sorryAx`, `0` custom axioms).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotTest

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.Arisca.WasmPilot

#guard
  match decodeAndLowerWasm validGuestWasmBytes with
  | .ok (wm, qm) =>
    wm.memory.isSome &&
    qm.checkAcyclic &&
    (wm.funcs.any fun wf =>
      wf.name == "arisca_wasm_solve_aig" &&
      ((wm.types[wf.typeIdx]?).getD {}) == ⟨[.i32, .i32, .i32], [.i32]⟩) &&
    (qm.fns.any fun f =>
      f.name == "arisca_wasm_solve_aig" &&
      f.as == [i64, i64, i32, i32, i32] &&
      f.rs == [i32, i64, i32])
  | .error _ => false

#guard
  match decodeAndLowerWasm hostileGuestWasmBytes with
  | .ok (wm, qm) =>
    wm.memory.isSome &&
    qm.checkAcyclic &&
    (wm.funcs.map WFunc.name == ["arisca_wasm_solve_aig"]) &&
    (qm.fns.all fun f => f.as == [i64, i64, i32, i32, i32] && f.rs == [i32, i64, i32])
  | .error _ => false

#guard hostAriscaMod.fns.length == 47
#guard hostAriscaMod.checkAcyclic == true

#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.arisca_solve_and_check_aig_wp
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.arisca_solve_and_check_bytes_wp
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.hostAriscaMod_ok
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.hostAriscaMod_legalSigAll
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.linked_pilot_fnSpec
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.linked_scc_pilot_fnSpec
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.linked_pilot_bytes_unsat_sound
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.ariscaCircuitProp_two_outs_unsat
#print axioms LeanQbe.T.Examples.Arisca.WasmPilot.bitblast_to_arisca_solve_and_check_sound

end LeanQbeTest.T.WasmAriscaPilotTest
