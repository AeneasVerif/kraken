/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.Claims.Core.WasmSfi
public import LeanQbe.T.Wasm.BulkAudit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.WasmBulkOracle
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Wasm.BulkAudit
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.WasmBulkOracle
meta import Kraken.X64.Syntax

/-!
# SysV x86-64 Closed Wasm Bulk-Memory & Growth SFI (`LeanQbe/Claims/X64/WasmSfiBulk.lean`)

## Plain-English Claim
Compiles the `4`-function WebAssembly bulk-memory & growth guest `wasmBulkMod` (`test_mem_size`,
`test_mem_grow`, `test_mem_fill`, `test_mem_copy`; matching `clang --target=wasm32 -O2
-mbulk-memory`) across `4` linked chunks (`chunkSize := 1`) onto SysV x86-64 (`x64Target`) using
precomputed static hints (`Amd64.WasmBulkOracle.hints`, `0` `MainHints`/`Spill`/`Live` imports)
and proves closed arbitrary-`Host` Kraken x86-64 `Eventually (step1 Host.exe)` memory-safety and
host-isolation theorems (`0` residual program hypotheses, `0` `LeanQbeTest` imports, `≤ std3`):
1. `x64_bm_fnspec` & `x64_bm_host`: Whole-module `x64Target.FnSpec` for all `4` lowered bulk-memory
   functions on any `Host` containing `x64BulkCert.code` (and on `x64BulkCert.host`).
2. `x64_bm_size`, `x64_bm_grow`, `x64_bm_fill`, `x64_bm_copy`: Closed arbitrary-`Host` SysV
   register/stack `Eventually` theorems for `memory.size`, `memory.grow`, `memory.fill`, and
   `memory.copy`: returns to `ra`, restores `rbx, rbp, r12..r15` and `rsp + 8`, preserves arbitrary
   disjoint host heap `R`, grows `memLen` monotonically, bounds `remFuel ≤ fuel`, and restricts
   status in `eax` to `{0#32, 1#32, 2#32}`.
3. `x64_bm_oob`: Adversarial `u32` wraparound call (`dst = 0xFFFFFFF0, n = 32`) on `test_mem_copy`
   still returns safely to `ra` preserving arbitrary host memory `R`.

## Trusted Definitions (TCB)
* Kraken x86-64 `Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64` (`Claims/X64/Machine.lean`).
* `WModule`, `validateModule`, `lowerModule`, `WasmMemInv`, `WasmPost`, `WasmSandboxEnvAny`
  (restated inline in `LeanQbe/Claims/Core/WasmSfi.lean`).

## Explicit Non-Claims / Known Gaps
* **Assembly directive level**: Governs `step1 Host.exe` over directives (`code.IsInfixAt`), not
  byte-fetching `stepB`.
* **SFI memory safety ONLY**: Proves memory safety and host isolation, not functional Wasm spec
  conformance.
* **ISA isolation**: Imports only `Kraken.X64.*` / `LeanQbe.T.Amd64.*` (`0` Arm64 imports).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.WasmSfiBulk

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.BulkAudit LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbe.Claims.Core.WasmSfi

public section

section KeyDefinitions

/-- Single x86-64 omnisemantic step `step1 e s post` evaluates `Executable.step` under
`Effects.All`. -/
theorem step1_def (e : Executable) (s : MachineState) (post : MachineState → Prop) :
    step1 e s post ↔ (Executable.step e s .done).All post := Iff.rfl

end KeyDefinitions

/-! ## 1. Multi-Chunk SysV x86-64 Static-Oracle Certificate (`wasmBulkMod`) -/

open scoped LeanQbe.T in
linked_seg_cert! x64BulkCert
  x64Target x64Layout x64LegalTarget x64LabelClean wasmBulkQbe
  (hints := LeanQbe.T.Amd64.WasmBulkOracle.hints) (chunkSize := 1)

/-- Certificate links `4` chunks (`test_mem_size`, `test_mem_grow`, `test_mem_fill`,
`test_mem_copy`). -/
theorem x64BulkCert_chunks : x64BulkCert.numChunks = 4 := rfl

/-- Explicit stack bound certificate for `test_mem_copy` (`≤ 2048` B). -/
theorem x64BulkCert_bound_le : x64BulkCert.bound "test_mem_copy" ≤ 2048 :=
  x64BulkCert.bound_le_max "test_mem_copy"

/-- All lowered signatures in `wasmBulkQbe` are x86-64 legal. -/
theorem x64_bm_legalSig : LegalSigAll x64LegalTarget wasmBulkQbe.fns :=
  wasm_legalSigAll wasmBulkMod rfl rfl

/-! ## 2. Closed Arbitrary-`Host` Kraken x86-64 Bulk-Memory SFI Theorems -/

/-- Arbitrary-`Host` whole-module `FnSpec` for all `4` Wasm bulk-memory functions on x86-64. -/
theorem x64_bm_fnspec [hh : Host] (k₀ : Nat)
    (hc : x64BulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ wasmBulkQbe.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (WasmSandboxEnvAny wasmBulkMod f.name f.as f.rs)
        (x64BulkCert.bound f.name) 0 :=
  wasm_fnSpec_noExit x64BulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic x64_bm_legalSig
    hh k₀ hc hu hf

/-- Closed linked-host `FnSpec` for `test_mem_copy` on `x64BulkCert.host`. -/
theorem x64_bm_host :
    x64Target.Defined x64BulkCert.host "test_mem_copy" ∧
      x64Target.FnSpec x64BulkCert.host "test_mem_copy"
        (WasmSandboxEnvAny wasmBulkMod "test_mem_copy"
          [i64, i64, i32, i32, i32] [i32, i64])
        (x64BulkCert.bound "test_mem_copy") 0 :=
  x64_bm_fnspec (hh := x64BulkCert.host) 0 x64BulkCert.code_infix_host
    x64BulkCert.labelsUnique (List.mem_map.mpr ⟨fnCopy, by simp [wasmBulkMod], rfl⟩)

/-- Closed Kraken x86-64 memory safety theorem for `test_mem_size` (`memory.size`). -/
theorem x64_bm_size [hh : Host] (k₀ : Nat)
    (hc : x64BulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx) (hrsi : s.regs.get64 .rsi = fuel)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_size"))
          (x64BulkCert.bound "test_mem_size") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_size"))
              (x64BulkCert.bound "test_mem_size" + 8) ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          (st.data.regs.get64 .rax).truncate 32 = status ∧
          st.data.regs.get64 .rdx = remFuel ∧ (st.data.regs.get64 .rcx).truncate 32 = res)
      ⟨s, Labels.label! "test_mem_size"⟩ :=
  wasm_of_returns_ret1_i32 (T := x64Target) rfl
    (x64_of_returns
      (wasm_fnSpec_wf x64BulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic x64_bm_legalSig
        hh k₀ hc hu (wf := fnSize) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel () hm₀)
      s ra R (wasm_argsIn_2 rfl hrdi hrsi) hsp hmem)

/-- Closed Kraken x86-64 memory safety theorem for `test_mem_grow` (`memory.grow`). -/
theorem x64_bm_grow [hh : Host] (k₀ : Nat)
    (hc : x64BulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (delta : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx) (hrsi : s.regs.get64 .rsi = fuel)
    (hrdx : s.regs.get64 .rdx = BitVec.setWidth 64 delta)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_grow"))
          (x64BulkCert.bound "test_mem_grow") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_grow"))
              (x64BulkCert.bound "test_mem_grow" + 8) ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          (st.data.regs.get64 .rax).truncate 32 = status ∧
          st.data.regs.get64 .rdx = remFuel ∧ (st.data.regs.get64 .rcx).truncate 32 = res)
      ⟨s, Labels.label! "test_mem_grow"⟩ :=
  wasm_of_returns_ret1_i32 (T := x64Target) rfl
    (x64_of_returns
      (wasm_fnSpec_wf x64BulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic x64_bm_legalSig
        hh k₀ hc hu (wf := fnGrow) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (delta, ()) hm₀)
      s ra R (wasm_argsIn_3 rfl hrdi hrsi hrdx) hsp hmem)

/-- Closed Kraken x86-64 memory safety theorem for `test_mem_fill` (`memory.fill`). -/
theorem x64_bm_fill [hh : Host] (k₀ : Nat)
    (hc : x64BulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (dst val n : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx) (hrsi : s.regs.get64 .rsi = fuel)
    (hrdx : s.regs.get64 .rdx = BitVec.setWidth 64 dst)
    (hrcx : s.regs.get64 .rcx = BitVec.setWidth 64 val)
    (hr8 : s.regs.get64 .r8 = BitVec.setWidth 64 n)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_fill"))
          (x64BulkCert.bound "test_mem_fill") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_fill"))
              (x64BulkCert.bound "test_mem_fill" + 8) ⋆ R) st.data.dmem) ∧
        ∃ (status : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          (st.data.regs.get64 .rax).truncate 32 = status ∧ st.data.regs.get64 .rdx = remFuel)
      ⟨s, Labels.label! "test_mem_fill"⟩ :=
  wasm_of_returns_void (T := x64Target) rfl
    (x64_of_returns
      (wasm_fnSpec_wf x64BulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic x64_bm_legalSig
        hh k₀ hc hu (wf := fnFill) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (dst, val, n, ()) hm₀)
      s ra R (wasm_argsIn_5 rfl hrdi hrsi hrdx hrcx hr8) hsp hmem)

/-- Closed Kraken x86-64 memory safety theorem for `test_mem_copy` (`memory.copy`). -/
theorem x64_bm_copy [hh : Host] (k₀ : Nat)
    (hc : x64BulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (dst src n : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx) (hrsi : s.regs.get64 .rsi = fuel)
    (hrdx : s.regs.get64 .rdx = BitVec.setWidth 64 dst)
    (hrcx : s.regs.get64 .rcx = BitVec.setWidth 64 src)
    (hr8 : s.regs.get64 .r8 = BitVec.setWidth 64 n)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_copy"))
          (x64BulkCert.bound "test_mem_copy") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_copy"))
              (x64BulkCert.bound "test_mem_copy" + 8) ⋆ R) st.data.dmem) ∧
        ∃ (status : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          (st.data.regs.get64 .rax).truncate 32 = status ∧ st.data.regs.get64 .rdx = remFuel)
      ⟨s, Labels.label! "test_mem_copy"⟩ :=
  wasm_of_returns_void (T := x64Target) rfl
    (x64_of_returns
      (wasm_fnSpec_wf x64BulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic x64_bm_legalSig
        hh k₀ hc hu (wf := fnCopy) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (dst, src, n, ()) hm₀)
      s ra R (wasm_argsIn_5 rfl hrdi hrsi hrdx hrcx hr8) hsp hmem)

/-- Adversarial `u32` wraparound call (`dst = 0xFFFFFFF0, n = 32`) on `test_mem_copy` returns
safely on x86-64 and preserves arbitrary host memory `R`. -/
theorem x64_bm_oob [hh : Host] (k₀ : Nat)
    (hc : x64BulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memCap fuel : BitVec 64)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx) (hrsi : s.regs.get64 .rsi = fuel)
    (hrdx : s.regs.get64 .rdx = BitVec.setWidth 64 0xFFFFFFF0#32)
    (hrcx : s.regs.get64 .rcx = BitVec.setWidth 64 0#32)
    (hr8 : s.regs.get64 .r8 = BitVec.setWidth 64 32#32)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase 65536#64 memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_copy"))
          (x64BulkCert.bound "test_mem_copy") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∃ memLen', (65536#64 : BitVec 64).toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64BulkCert.bound "test_mem_copy"))
              (x64BulkCert.bound "test_mem_copy" + 8) ⋆ R) st.data.dmem) ∧
        ∃ status : BitVec 32,
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          (st.data.regs.get64 .rax).truncate 32 = status)
      ⟨s, Labels.label! "test_mem_copy"⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (x64_bm_copy k₀ hc hu vmCtx memBase 65536#64 memCap fuel 0xFFFFFFF0#32 0#32 32#32 s ra m₀ R
      hrdi hrsi hrdx hrcx hr8 hsp hm₀ hmem)
  rintro st ⟨hpc, _, _, hdmem, status, _, hst, _, hrax, _⟩
  exact ⟨hpc, hdmem, status, hst, hrax⟩

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/-- info: 'LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_fnspec
/-- info: 'LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_host
/-- info: 'LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_size
/-- info: 'LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_grow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_grow
/-- info: 'LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_fill' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_fill
/-- info: 'LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_copy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_copy
/-- info: 'LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_oob' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfiBulk.x64_bm_oob

end LeanQbe.Claims.X64.WasmSfiBulk
