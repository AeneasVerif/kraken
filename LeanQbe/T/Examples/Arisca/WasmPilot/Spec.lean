/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wasm.Safety
public import LeanQbe.T.Examples.Arisca.Proof.Full

/-!
# Specifications & Environment for Wasm-Sandboxed ARiSCA Pilot (`Arisca.WasmPilot.Spec`)

Defines:
- `arAigDescMem`: separation predicate for `ArAigDesc` (`32` bytes: `[aig, olit, M, I, A, O]`)
- `wasmSolveAigSpec`: `T/Wasm/Safety` (`WasmMemInv` + `WasmPost`) external guest contract
- `ariscaSolveAndCheckAigSpec`: TOCTOU-free single-C0-call spec at host-owned `ArAigDesc`
- `ariscaSolveAndCheckBytesSpec`: binary-AIGER wrapper spec
- `pilotSpecTable` and `pilotEnv`: `48`-row `SpecEntry` table (`ariscaSpecTable` + `2` pilot fns +
  `1` external Wasm guest).

Strictly arch-neutral (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmPilot

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Proof

@[expose] public section

/-- Separation predicate for the 32-byte host `ArAigDesc` struct (`[aig, olit, M, I, A, O]`). -/
def arAigDescMem (p aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32) : Mem 64 → Prop :=
  cell64 p aigPtr ⋆
  cell64 (p + 8#64) olitPtr ⋆
  cell (t := i32) (p + 16#64) M ⋆
  cell (t := i32) (p + 20#64) I ⋆
  cell (t := i32) (p + 24#64) A ⋆
  cell (t := i32) (p + 28#64) O

/-- External Wasm guest contract matching `T/Wasm/Safety` (`WasmMemInv` + `WasmPost`). -/
def wasmSolveAigSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun ⟨vmCtx, fuel, _, _, _, ⟨⟩⟩ mem Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap R mem ∧
      ∀ ys mem', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem'

/-- TOCTOU-free WP contract for `arisca_solve_and_check_aig(desc, vm_ctx, fuel, work, wlen)`:
host owns `ArAigDesc` + `aig` + `olit` strictly outside `wasm_mem`, and regardless of guest
outcome (`0`/`1`/`2`), `WasmMemInv` and all host resources are preserved; `ret = 20#64`
certifies `ariscaCircuitProp 2#32 g` (`SPEC_MITER`). -/
def ariscaSolveAndCheckAigSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨descPtr, vmCtx, _fuel, workPtr, workLen, ⟨⟩⟩ mem Q _ =>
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
        (ret = 20#64 → ariscaCircuitProp 2#32 g) →
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
        Q (ret, ⟨⟩) m')

/-- WP contract for `arisca_solve_and_check_bytes(aig, aig_len, vm_ctx, fuel, work, wlen)`. -/
def ariscaSolveAndCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨aigPtr, aigLen, vmCtx, _fuel, workPtr, workLen, ⟨⟩⟩ mem Q _ =>
    ∃ (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      let Rhost := bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R
      WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧
      (∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → ∃ g : Aig,
          parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp 2#32 g) →
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
        Q (ret, ⟨⟩) m')

/-- Closed `48`-row specification table (`45` ARiSCA fns + `2` pilot wrappers + `1` Wasm extern). -/
def pilotSpecTable : List SpecEntry :=
  ariscaSpecTable ++
  [ ⟨"arisca_solve_and_check_aig", [i64, i64, i64, i64, i64], [i64],
      ariscaSolveAndCheckAigSpec, true⟩
  , ⟨"arisca_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaSolveAndCheckBytesSpec, true⟩
  , ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
      wasmSolveAigSpec, true⟩ ]

/-- Closed canonical `Env` for `hostAriscaMod`. -/
def pilotEnv : T.Env := T.Env.ofTable pilotSpecTable

end

end LeanQbe.T.Examples.Arisca.WasmPilot
