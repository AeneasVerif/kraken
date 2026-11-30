/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Module.Base

/-!
# Specification of `arisca_full_solve_and_check_bytes`
(`Arisca.Spec.Module.arisca_full_solve_and_check_bytes`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Module

open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec

/-- WP contract for `arisca_full_solve_and_check_bytes(bytes_desc_ptr, vm_ctx, fuel, work, wlen)`
where `bytes_desc_ptr` points to a 24-byte `ArBytesDesc { aig_ptr, aig_len, spec }`. -/
@[expose] def ariscaFullSolveAndCheckBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨bytesDescPtr, vmCtx, _fuel, workPtr, workLen, ⟨⟩⟩ mem Q _ =>
    ∃ (aigPtr aigLen spec : BitVec 64) (aigBytes : List UInt8)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      let Rhost :=
        arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆
        region workPtr workLen.toNat ⋆
        R
      WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧
      (∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → spec.toNat ≤ 2 ∧ ∃ g : Aig,
          parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (spec.setWidth 32) g) →
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
        Q (ret, ⟨⟩) m')

theorem ariscaFullSolveAndCheckBytesSpec_xfree :
    Spec.XFree ariscaFullSolveAndCheckBytesSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Module

end
