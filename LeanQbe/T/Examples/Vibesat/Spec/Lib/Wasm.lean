/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.BulkSafety
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Bytes
public import Kraken.Mem
public import Kraken.Separation

/-!
# Host-Guest Wasm VM Frame & Extern Contract (`Vibesat.Spec.Lib.Wasm`)

Defines `WasmVmFrame`, `WasmVmCellMem`, `wasmOptFrame`, `wasmMemBytes`, and the canonical
`XFree` contract `vibesatWasmExternSpec` for lowered Wasm `vibesat_wasm_xorgauss`
(`0` `Proof.*` imports, `0` `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open Kraken.Bedrock2.Test

/-- Host-guest linear-memory separation invariant for `WasmMemInv true`:
`vmCtx` stores `[memBase, memLen, memCap]` (`cell64` at `+0`, `+8`, `+16`),
`memLen ≤ memCap`, and `region memBase memCap.toNat` is separated (`⋆`) from host `R`. -/
@[expose] def WasmVmFrame (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  WasmMemInv true vmCtx memBase memLen memCap R m

/-- Spatial footprint of the 3-word `WasmVmCtx` header plus guest linear-memory region. -/
@[expose] def WasmVmCellMem (vmCtx memBase memLen memCap : BitVec 64) :
    Mem 64 → Prop :=
  cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat

/-- Conditional `WasmVmCellMem` frame: present iff `vmCtx ≠ 0#64`. -/
@[expose] def wasmOptFrame (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if vmCtx = 0#64 then R else WasmVmCellMem vmCtx memBase memLen memCap ⋆ R

/-- `BitVec`-addressed byte-list representation of Wasm linear memory `region memBase memCap`. -/
@[expose] def wasmMemBytes (memBase : BitVec 64) (wmem : List UInt8) : Mem 64 → Prop :=
  bytes memBase wmem

/-- Canonical `XFree` contract for the external lowered Wasm guest entrypoint
`vibesat_wasm_xorgauss(vm_ctx, fuel, vin_off, out_off, max_out) -> (status, rem_fuel, out_len)`.
Preserves arbitrary host frame `R`, advances `memLen ≤ memLen'`, and bounds `rem_fuel ≤ fuel`. -/
@[expose] def vibesatWasmExternSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun (vmCtx, fuel, _, _, _, ()) m Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmVmFrame vmCtx memBase memLen memCap R m ∧
      ∀ ys m', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m'

theorem vibesatWasmExternSpec_xfree : vibesatWasmExternSpec.XFree := by
  unfold vibesatWasmExternSpec
  xfree

end LeanQbe.T.Examples.Vibesat.Spec
