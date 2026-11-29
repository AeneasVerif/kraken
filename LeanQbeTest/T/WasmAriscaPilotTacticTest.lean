/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.WasmAriscaPilotTacticCore
meta import LeanQbeTest.T.WasmAriscaPilotTactic

/-!
# End-to-End `arisca_wasm_decide` Tactic Tests (`WasmAriscaPilotTacticTest`)

Proves `BitVec` arithmetic equivalence theorems end-to-end inside Lean via the live
single-C0-call Wasm-sandboxed ARiSCA `.so` (`arisca_full_solve_and_check_bytes`) and checks
`#print axioms` shows strictly per-goal `_leanqbe.arisca_wasm.ax_*` + standard 3 Lean axioms.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotTacticTest

theorem bv2_add_comm (a b : BitVec 2) : a + b = b + a := by
  arisca_wasm_decide

theorem bv2_mul_comm (a b : BitVec 2) : a * b = b * a := by
  arisca_wasm_decide

theorem bv4_add_comm (a b : BitVec 4) : a + b = b + a := by
  arisca_wasm_decide

theorem bv4_mul_comm (a b : BitVec 4) : a * b = b * a := by
  arisca_wasm_decide

theorem bv2_mul_add_distrib (a b c : BitVec 2) : a * (b + c) = a * b + a * c := by
  arisca_wasm_decide

theorem bv4_xor_add_identity (a : BitVec 4) : (a + 1#4) ^^^ 0#4 = 1#4 + a := by
  arisca_wasm_decide

#print axioms bv2_add_comm
#print axioms bv2_mul_comm
#print axioms bv4_add_comm
#print axioms bv4_mul_comm
#print axioms bv2_mul_add_distrib
#print axioms bv4_xor_add_identity

end LeanQbeTest.T.WasmAriscaPilotTacticTest
