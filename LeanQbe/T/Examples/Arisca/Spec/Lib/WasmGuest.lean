/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# External Wasm Guest Specification (`Arisca.Spec.Lib.WasmGuest`)

External guest contract `wasmSolveAigSpec` for `arisca_wasm_solve_aig` matching
`LeanQbe.T.Wasm.Contract` (`WasmMemInv` + `WasmPost`).
Zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Lib

open LeanQbe.T LeanQbe.T.Wasm

/-- External Wasm guest contract matching `T/Wasm/Contract` (`WasmMemInv` + `WasmPost`). -/
@[expose] def wasmSolveAigSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun ⟨vmCtx, fuel, _, _, _, ⟨⟩⟩ mem Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap R mem ∧
      ∀ ys mem', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem'

theorem wasmSolveAigSpec_xfree : Spec.XFree wasmSolveAigSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Lib

end
