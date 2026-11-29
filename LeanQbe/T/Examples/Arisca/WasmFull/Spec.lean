/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wasm.Safety
public import LeanQbe.T.Examples.Arisca.Proof.Full

/-!
# Specifications & Environment for Track-1B Full Wasm-ARiSCA (`Arisca.WasmFull.Spec`)

Defines:
- `arAigDescMem`: separation predicate for `ArAigDesc` (`32` bytes: `[aig, olit, M, I, A, O]`)
- `arBytesDescMem`: separation predicate for `ArBytesDesc` (`24` bytes: `[aig, aig_len, spec]`)
- `wasmSolveAigSpec`: `T/Wasm/Safety` (`WasmMemInv` + `WasmPost`) external guest contract
- `ariscaFullSolveAndCheckAigSpec`: TOCTOU-free single-C0-call spec at host-owned `ArAigDesc`
  covering `spec ∈ {0, 1, 2}` (`UnsignedMul`, `SignedMul`, `Miter`)
- `ariscaFullSolveAndCheckBytesSpec`: 5-arg `ArBytesDesc` binary-AIGER wrapper spec
- `fullSpecTable` and `fullEnv`: `48`-row `SpecEntry` table (`ariscaSpecTable` + `2` Track-1B
  host wrappers + `1` external Wasm guest).

Strictly arch-neutral (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Proof

public section

/-- Separation predicate for the 32-byte host `ArAigDesc` struct (`[aig, olit, M, I, A, O]`). -/
@[expose] def arAigDescMem (p aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32) : Mem 64 → Prop :=
  cell64 p aigPtr ⋆
  cell64 (p + 8#64) olitPtr ⋆
  cell (t := i32) (p + 16#64) M ⋆
  cell (t := i32) (p + 20#64) I ⋆
  cell (t := i32) (p + 24#64) A ⋆
  cell (t := i32) (p + 28#64) O

/-- Separation predicate for the 24-byte host `ArBytesDesc` struct (`[aig, aig_len, spec]`). -/
@[expose] def arBytesDescMem (p aigPtr aigLen spec : BitVec 64) : Mem 64 → Prop :=
  cell64 p aigPtr ⋆
  cell64 (p + 8#64) aigLen ⋆
  cell64 (p + 16#64) spec

/-- External Wasm guest contract matching `T/Wasm/Safety` (`WasmMemInv` + `WasmPost`). -/
@[expose] def wasmSolveAigSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun ⟨vmCtx, fuel, _, _, _, ⟨⟩⟩ mem Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap R mem ∧
      ∀ ys mem', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem'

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

/-- Closed `48`-row specification table (`45` ARiSCA fns + `2` Track-1B wrappers + `1` extern). -/
@[expose] def fullSpecTable : List SpecEntry :=
  ariscaSpecTable ++
  [ ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩
  , ⟨"arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckBytesSpec, true⟩
  , ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
      wasmSolveAigSpec, true⟩ ]

/-- Closed canonical `Env` for `hostAriscaFullMod`. -/
@[expose] def fullEnv : T.Env := T.Env.ofTable fullSpecTable

end

end LeanQbe.T.Examples.Arisca.WasmFull
