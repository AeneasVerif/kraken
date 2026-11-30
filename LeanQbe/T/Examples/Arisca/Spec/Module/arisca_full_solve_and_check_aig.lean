/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Module.Base

/-!
# Specification of `arisca_full_solve_and_check_aig`
(`Arisca.Spec.Module.arisca_full_solve_and_check_aig`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Module

open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec

/-- TOCTOU-free WP contract for
`arisca_full_solve_and_check_aig(desc, spec, vm_ctx, fuel, work, wlen)`:
host owns `ArAigDesc` + `aig` + `olit` strictly outside `wasm_mem`, and regardless of guest
outcome (`0`/`1`/`2`), `WasmMemInv` and all host resources are preserved; `ret = 20#64`
certifies `spec ≤ 2` and `ariscaCircuitProp (spec.setWidth 32) g` (`spec ∈ {0, 1, 2}`). -/
@[expose] def ariscaFullSolveAndCheckAigSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨descPtr, spec, vmCtx, _fuel, workPtr, workLen, ⟨⟩⟩ mem Q _ =>
    ∃ (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (hostAigPtr hostOlitPtr memBase memLen memCap : BitVec 64)
      (M I A O : BitVec 32) (R : Mem 64 → Prop),
      AigArraysRep g aig olit ∧
      M.toNat = g.M ∧ I.toNat = g.I ∧ A.toNat = g.ands.length ∧ O.toNat = g.outs.length ∧
      let Rhost :=
        arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
        array64 hostAigPtr aig ⋆
        array (t := i32) hostOlitPtr olit ⋆
        region workPtr workLen.toNat ⋆
        R
      WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧
      (∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → spec.toNat ≤ 2 ∧ ariscaCircuitProp (spec.setWidth 32) g) →
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
        Q (ret, ⟨⟩) m')

theorem ariscaFullSolveAndCheckAigSpec_xfree : Spec.XFree ariscaFullSolveAndCheckAigSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Module

end
