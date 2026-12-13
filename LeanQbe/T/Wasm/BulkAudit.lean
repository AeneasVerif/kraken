/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Safety
public import LeanQbe.T.Main
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainLinkScc
import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Target-Abstract Wasm Bulk-Memory & Growth Audit Fixture (`LeanQbe.T.Wasm.BulkAudit`)

Arch-free (`0` `Kraken.*` / `Amd64` / `Arm64` imports, `0` `LeanQbeTest` imports, `0` `MainHints` /
`Spill` / `Live` imports) WebAssembly 1.0 bulk-memory and growth guest module (`wasmBulkMod`:
`test_mem_size`, `test_mem_grow`, `test_mem_fill`, `test_mem_copy`) matching the real
`clang --target=wasm32 -O2 -mbulk-memory` binary, together with target-abstract `ArgsIn` and
void-return `WasmPost` unpacking lemmas used by `Claims/{X64,Arm64}/WasmSfiBulk.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm.BulkAudit

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm

/-! ## 1. Validated Bulk-Memory & Growth Guest Module (`4` Functions) -/

/-- `test_mem_size () -> i32`: returns current linear memory size in 64 KiB pages. -/
@[expose] def fnSize : WFunc :=
  { name := "test_mem_size", typeIdx := 0, locals := [], body := [.memory_size] }

/-- `test_mem_grow (delta : i32) -> i32`: grows linear memory by `delta` pages or returns `-1`. -/
@[expose] def fnGrow : WFunc :=
  { name := "test_mem_grow", typeIdx := 1, locals := [], body := [.local_get 0, .memory_grow] }

/-- `test_mem_fill (dst val n : i32) -> ()`: guards `n == 0` then executes `memory.fill`. -/
@[expose] def fnFill : WFunc :=
  { name := "test_mem_fill", typeIdx := 2, locals := [], body :=
      [.block .empty [.local_get 2, .eqz .i32, .br_if 0,
        .local_get 0, .local_get 1, .local_get 2, .memory_fill]] }

/-- `test_mem_copy (dst src n : i32) -> ()`: guards `n == 0` then executes `memory.copy`. -/
@[expose] def fnCopy : WFunc :=
  { name := "test_mem_copy", typeIdx := 2, locals := [], body :=
      [.block .empty [.local_get 2, .eqz .i32, .br_if 0,
        .local_get 0, .local_get 1, .local_get 2, .memory_copy]] }

/-- Validated 4-function WebAssembly bulk-memory & growth guest (`2` initial pages, `0` aux). -/
@[expose] def wasmBulkMod : WModule :=
  { types := [{ params := [], results := [.i32] }, { params := [.i32], results := [.i32] },
      { params := [.i32, .i32, .i32], results := [] }]
    funcs := [fnSize, fnGrow, fnFill, fnCopy]
    memory := some { initPages := 2, maxPages := none }
    globals := [{ ty := .i32, mut_ := false, init := 66560#64 }] }

/-- Lowered QBE-IR module for `wasmBulkMod`. -/
@[expose] def wasmBulkQbe : Module := lowerModule wasmBulkMod

/-- Kernel-checked validation of `wasmBulkMod`. -/
theorem wasmBulkMod_valid : validateModule wasmBulkMod = true := by decide

/-- Kernel-checked acyclicity of `wasmBulkQbe` via `lowerModule_checkAcyclic`. -/
theorem wasmBulkQbe_acyclic : wasmBulkQbe.checkAcyclic = true :=
  lowerModule_checkAcyclic wasmBulkMod_valid (by decide)

/-! ## 2. Target-Abstract 2/3/5-Argument & Void-Return Unpacking Lemmas -/

theorem wasm_argsIn_2 {T : Target} {s : T.mach.MData} {r0 r1 : T.Reg}
    (ha : T.toIsa.assignArgs [i64, i64] = some (.gpr r0, .gpr r1, ()))
    {v0 v1 : BitVec 64} (h0 : T.mach.getGpr s r0 = v0) (h1 : T.mach.getGpr s r1 = v1) :
    T.ArgsIn (as := [i64, i64]) (v0, v1, ()) s :=
  ⟨_, ha, .cons ⟨by decide, h0⟩ (.cons ⟨by decide, h1⟩ .nil)⟩

theorem wasm_argsIn_3 {T : Target} {s : T.mach.MData} {r0 r1 r2 : T.Reg}
    (ha : T.toIsa.assignArgs [i64, i64, i32] = some (.gpr r0, .gpr r1, .gpr r2, ()))
    {v0 v1 : BitVec 64} {v2 : BitVec 32}
    (h0 : T.mach.getGpr s r0 = v0) (h1 : T.mach.getGpr s r1 = v1)
    (h2 : T.mach.getGpr s r2 = BitVec.setWidth 64 v2) :
    T.ArgsIn (as := [i64, i64, i32]) (v0, v1, v2, ()) s :=
  ⟨_, ha, .cons ⟨by decide, h0⟩ (.cons ⟨by decide, h1⟩ (.cons ⟨by decide, h2⟩ .nil))⟩

theorem wasm_argsIn_5 {T : Target} {s : T.mach.MData} {r0 r1 r2 r3 r4 : T.Reg}
    (ha : T.toIsa.assignArgs [i64, i64, i32, i32, i32] =
      some (.gpr r0, .gpr r1, .gpr r2, .gpr r3, .gpr r4, ()))
    {v0 v1 : BitVec 64} {v2 v3 v4 : BitVec 32}
    (h0 : T.mach.getGpr s r0 = v0) (h1 : T.mach.getGpr s r1 = v1)
    (h2 : T.mach.getGpr s r2 = BitVec.setWidth 64 v2)
    (h3 : T.mach.getGpr s r3 = BitVec.setWidth 64 v3)
    (h4 : T.mach.getGpr s r4 = BitVec.setWidth 64 v4) :
    T.ArgsIn (as := [i64, i64, i32, i32, i32]) (v0, v1, v2, v3, v4, ()) s :=
  ⟨_, ha, .cons ⟨by decide, h0⟩ (.cons ⟨by decide, h1⟩
    (.cons ⟨by decide, h2⟩ (.cons ⟨by decide, h3⟩ (.cons ⟨by decide, h4⟩ .nil))))⟩

theorem wasm_of_returns_void {T : Target} {State : Type}
    {step : State → (State → Prop) → Prop} {pc : State → T.mach.Addr}
    {data : State → T.mach.MData} {mem : State → Mem 64} {calPred spPred : State → Prop}
    {init : State} {ra : T.mach.Addr} {vmCtx memBase memLen memCap fuel : BitVec 64}
    {exitFrame R : Mem 64 → Prop} {r0 r1 : T.Reg}
    (hassignRets : T.toIsa.assignRets [i32, i64] = some (.gpr r0, .gpr r1, ()))
    (hrun : Eventually step (fun st => pc st = ra ∧ calPred st ∧ spPred st ∧
      ∃ (rets : Tup Val [i32, i64]) (m' : Mem 64),
        WasmPost true vmCtx memBase memLen memCap fuel [] emp rets m' ∧
        T.RetsIn rets (data st) ∧ (mem st =⋆ Eq m' ⋆ exitFrame ⋆ R)) init) :
    Eventually step (fun st => pc st = ra ∧ calPred st ∧ spPred st ∧
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
        WasmMemInv true vmCtx memBase memLen' memCap (exitFrame ⋆ R) (mem st)) ∧
      ∃ (status : BitVec 32) (remFuel : BitVec 64),
        (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
        (T.mach.getGpr (data st) r0).truncate 32 = status ∧
        T.mach.getGpr (data st) r1 = remFuel) init := by
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, hcal, hsp, ⟨st0, rf, ⟨⟩⟩, m', ⟨hst, hrf, ml', hlen', hcap', hsep⟩,
    ⟨_, hlocR, hrelR⟩, hmem'⟩
  simp only [sep_emp] at hsep
  have hmem'' : ((cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) ml' ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat) ⋆ exitFrame ⋆ R) (mem st) :=
    sep_mono (fun _ => sep_mono fun _ e => e ▸ hsep) hmem'
  have hdmem : ∃ ml', memLen.toNat ≤ ml'.toNat ∧
      WasmMemInv true vmCtx memBase ml' memCap (exitFrame ⋆ R) (mem st) :=
    ⟨ml', hlen', hcap', by fperm hmem''⟩
  rw [hassignRets] at hlocR; injection hlocR with h1; subst h1
  cases hrelR; rename_i hr0 h1; cases h1; rename_i hr1 _
  exact ⟨hpc, hcal, hsp, hdmem, st0, rf, hst, hrf,
    by simpa [BitVec.truncate] using congrArg (BitVec.setWidth 32) hr0.2,
    by simpa using hr1.2⟩

end LeanQbe.T.Wasm.BulkAudit
