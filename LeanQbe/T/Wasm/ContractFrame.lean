/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Contract
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve

/-!
# WebAssembly `WasmMemInv` Frame Carving & Re-Merging (`LeanQbe.T.Wasm.ContractFrame`)

Window carving and re-merging combinators (`<= std3`) for `WasmMemInv true` linear memory over
`bytes`, `array (t := i32)`, and `array64`:
* `wasmMemInv_carve_bytes` / `wasmMemInv_merge_bytes`
* `wasmMemInv_carve_array32` / `wasmMemInv_merge_array32`
* `wasmMemInv_carve_array64` / `wasmMemInv_merge_array64`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Wasm

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.SliceCarve

private theorem wasmMemInv_carve_with {α : Type} {vmCtx memBase memLen memCap : BitVec 64}
    {off len : Nat} {P : α → Prop} {Q : α → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + len ≤ memCap.toNat)
    (hconv : ∀ m', region (memBase + BitVec.ofNat 64 off) len m' → ∃ xs : α, P xs ∧ Q xs m')
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    memLen.toNat ≤ memCap.toNat ∧
    ∃ xs : α, P xs ∧
      (Q xs ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  rcases hm with ⟨hLenCap, hmSep⟩
  have hmF : (region memBase memCap.toNat ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
       cell64 (vmCtx + 16#64) memCap ⋆ R)) m := by
    framecalc using hmSep
  have hmW := region_carve_window hfit hcap hmF
  rcases sep_iff.mp hmW with ⟨mL, mR, hun, hd, hReg, hRest⟩
  obtain ⟨xs, hxs, hQ⟩ := hconv mL hReg
  refine ⟨hLenCap, xs, hxs, ?_⟩
  simpa only [sep_assoc] using sep_iff.mpr ⟨mL, mR, hun, hd, hQ, hRest⟩

private theorem wasmMemInv_merge_region {vmCtx memBase memLen memCap : BitVec 64}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenCap : memLen.toNat ≤ memCap.toNat) (hfit : off + len ≤ memCap.toNat)
    (hm : (region (memBase + BitVec.ofNat 64 off) len ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m) :
    WasmMemInv true vmCtx memBase memLen memCap R m := by
  have hcap : memCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt memCap.isLt
  have hmReg : (region (memBase + BitVec.ofNat 64 off) len ⋆
      (region memBase off ⋆
       region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
       (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R))) m := by
    framecalc using hm
  have hmM := region_merge_window hfit hcap hmReg
  exact ⟨hLenCap, by framecalc using hmM⟩

/-- Carve a `[off, off + len)` `bytes` window out of
`WasmMemInv true vmCtx memBase memLen memCap R`. -/
public theorem wasmMemInv_carve_bytes {vmCtx memBase memLen memCap : BitVec 64}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + len ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    memLen.toNat ≤ memCap.toNat ∧
    ∃ bs : List UInt8, bs.length = len ∧
      (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m :=
  wasmMemInv_carve_with hfit (fun _ ⟨bs, hbs, hb⟩ => ⟨bs, hbs, hb.symm⟩) hm

/-- Carve a `[off, off + 4 * words)` `array (t := i32)` window out of `WasmMemInv true ...`. -/
public theorem wasmMemInv_carve_array32 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + 4 * words ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    memLen.toNat ≤ memCap.toNat ∧
    ∃ ws : List (BitVec 32), ws.length = words ∧
      (array (t := i32) (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 4 * words))
           (memCap.toNat - (off + 4 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m :=
  wasmMemInv_carve_with hfit (fun _ h => region_to_array_i32 words (by omega) h) hm

/-- Carve a `[off, off + 8 * words)` `array64` window out of `WasmMemInv true ...`. -/
public theorem wasmMemInv_carve_array64 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + 8 * words ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    memLen.toNat ≤ memCap.toNat ∧
    ∃ ws : List (BitVec 64), ws.length = words ∧
      (array64 (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 8 * words))
           (memCap.toNat - (off + 8 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m :=
  wasmMemInv_carve_with hfit (fun _ h => region_to_array64_len words (by omega) h) hm

/-- Re-merge a `bytes` window back into `WasmMemInv true ...`. -/
public theorem wasmMemInv_merge_bytes {vmCtx memBase memLen memCap : BitVec 64}
    {off len : Nat} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenCap : memLen.toNat ≤ memCap.toNat)
    (hfit : off + len ≤ memCap.toNat) (hbs : bs.length = len)
    (hm : (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + len)) (memCap.toNat - (off + len)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m) :
    WasmMemInv true vmCtx memBase memLen memCap R m :=
  wasmMemInv_merge_region hLenCap hfit (sep_mono (fun _ h => hbs ▸ bytes_to_region h) hm)

/-- Re-merge an `array (t := i32)` window back into `WasmMemInv true ...`. -/
public theorem wasmMemInv_merge_array32 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenCap : memLen.toNat ≤ memCap.toNat)
    (hfit : off + 4 * words ≤ memCap.toNat) (hws : ws.length = words)
    (hm : (array (t := i32) (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 4 * words))
           (memCap.toNat - (off + 4 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m) :
    WasmMemInv true vmCtx memBase memLen memCap R m :=
  wasmMemInv_merge_region hLenCap hfit
    (sep_mono (fun _ h => array_i32_to_region_len hws (by omega) h) hm)

/-- Re-merge an `array64` window back into `WasmMemInv true ...`. -/
public theorem wasmMemInv_merge_array64 {vmCtx memBase memLen memCap : BitVec 64}
    {off words : Nat} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenCap : memLen.toNat ≤ memCap.toNat)
    (hfit : off + 8 * words ≤ memCap.toNat) (hws : ws.length = words)
    (hm : (array64 (memBase + BitVec.ofNat 64 off) ws ⋆
        (region memBase off ⋆
         region (memBase + BitVec.ofNat 64 (off + 8 * words))
           (memCap.toNat - (off + 8 * words)) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ R)) m) :
    WasmMemInv true vmCtx memBase memLen memCap R m :=
  wasmMemInv_merge_region hLenCap hfit
    (sep_mono (fun _ h => array64_to_region_len hws (by omega) h) hm)

end LeanQbe.T.Wasm
