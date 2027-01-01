/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.Claims.Core.WasmSfi
public import LeanQbe.T.Wasm.BulkAudit
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.WasmBulkOracle
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Wasm.BulkAudit
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.WasmBulkOracle
meta import Kraken.AArch64.Syntax

/-!
# AAPCS64 AArch64 Closed Wasm Bulk-Memory & Growth SFI (`LeanQbe/Claims/Arm64/WasmSfiBulk.lean`)

## Plain-English Claim
Compiles the `4`-function WebAssembly bulk-memory & growth guest `wasmBulkMod` (`test_mem_size`,
`test_mem_grow`, `test_mem_fill`, `test_mem_copy`; matching `clang --target=wasm32 -O2
-mbulk-memory`) across `4` linked chunks (`chunkSize := 1`) onto AAPCS64 AArch64 (`armTarget`)
using precomputed static hints (`Arm64.WasmBulkOracle.hints`, `0` `MainHints`/`Spill`/`Live`
imports) and proves closed arbitrary-`Host` Kraken AArch64 `Eventually (step1 Host.exe)`
memory-safety and host-isolation theorems (`0` residual program hypotheses, `0` `LeanQbeTest`
imports, `≤ std3`):
1. `arm_bm_fnspec` & `arm_bm_host`: Whole-module `armTarget.FnSpec` for all `4` lowered bulk-memory
   functions on any `Host` containing `armBulkCert.code` (and on `armBulkCert.host`).
2. `arm_bm_size`, `arm_bm_grow`, `arm_bm_fill`, `arm_bm_copy`: Closed arbitrary-`Host` AAPCS64
   register/stack `Eventually` theorems for `memory.size`, `memory.grow`, `memory.fill`, and
   `memory.copy`: returns to `ra` (`X30`), restores `X19..X29` and `SP`, preserves arbitrary
   disjoint host heap `R`, grows `memLen` monotonically, bounds `remFuel ≤ fuel`, and restricts
   status in `W0` to `{0#32, 1#32, 2#32}`.
3. `arm_bm_oob`: Adversarial `u32` wraparound call (`dst = 0xFFFFFFF0, n = 32`) on `test_mem_copy`
   still returns safely to `ra` preserving arbitrary host memory `R`.

## Trusted Definitions (TCB)
* Kraken AArch64 `Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64`
  (`Claims/Arm64/Machine.lean`).
* `WModule`, `validateModule`, `lowerModule`, `WasmMemInv`, `WasmPost`, `WasmSandboxEnvAny`
  (restated inline in `LeanQbe/Claims/Core/WasmSfi.lean`).

## Explicit Non-Claims / Known Gaps
* **Assembly directive level**: Governs `step1 Host.exe` over directives (`code.IsInfixAt`), not
  byte-fetching `stepB`.
* **SFI memory safety ONLY**: Proves memory safety and host isolation, not functional Wasm spec
  conformance.
* **ISA isolation**: Imports only `Kraken.AArch64.*` / `LeanQbe.T.Arm64.*` (`0` x86-64 imports).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.WasmSfiBulk

open Std Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.BulkAudit LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbe.Claims.Core.WasmSfi

public section

section KeyDefinitions

/-- Single AArch64 omnisemantic step `step1 e s post` evaluates `Executable.step` under
`Effects.All`. -/
theorem step1_def (e : Executable) (s : MachineState) (post : MachineState → Prop) :
    step1 e s post ↔ (Executable.step e s .done).All post := Iff.rfl

end KeyDefinitions

/-! ## 1. Multi-Chunk AAPCS64 Static-Oracle Certificate (`wasmBulkMod`) -/

open scoped LeanQbe.T in
linked_seg_cert! armBulkCert
  armTarget armLayout armLegalTarget armLabelClean wasmBulkQbe
  (hints := LeanQbe.T.Arm64.WasmBulkOracle.hints) (chunkSize := 1)

/-- Certificate links `4` chunks (`test_mem_size`, `test_mem_grow`, `test_mem_fill`,
`test_mem_copy`). -/
theorem armBulkCert_chunks : armBulkCert.numChunks = 4 := rfl

/-- Explicit stack bound certificate for `test_mem_copy` (`≤ 2048` B). -/
theorem armBulkCert_bound_le : armBulkCert.bound "test_mem_copy" ≤ 2048 :=
  armBulkCert.bound_le_max "test_mem_copy"

/-- All lowered signatures in `wasmBulkQbe` are AAPCS64 legal. -/
theorem arm_bm_legalSig : LegalSigAll armLegalTarget wasmBulkQbe.fns :=
  wasm_legalSigAll wasmBulkMod rfl rfl

/-! ## 2. Closed Arbitrary-`Host` Kraken AArch64 Bulk-Memory SFI Theorems -/

/-- Arbitrary-`Host` whole-module `FnSpec` for all `4` Wasm bulk-memory functions on AArch64. -/
theorem arm_bm_fnspec [hh : Host] (k₀ : Nat)
    (hc : armBulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ wasmBulkQbe.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (WasmSandboxEnvAny wasmBulkMod f.name f.as f.rs)
        (armBulkCert.bound f.name) 0 :=
  wasm_fnSpec_noExit armBulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic arm_bm_legalSig
    hh k₀ hc hu hf

/-- Closed linked-host `FnSpec` for `test_mem_copy` on `armBulkCert.host`. -/
theorem arm_bm_host :
    armTarget.Defined armBulkCert.host "test_mem_copy" ∧
      armTarget.FnSpec armBulkCert.host "test_mem_copy"
        (WasmSandboxEnvAny wasmBulkMod "test_mem_copy"
          [i64, i64, i32, i32, i32] [i32, i64])
        (armBulkCert.bound "test_mem_copy") 0 :=
  arm_bm_fnspec (hh := armBulkCert.host) 0 armBulkCert.code_infix_host
    armBulkCert.labelsUnique (List.mem_map.mpr ⟨fnCopy, by simp [wasmBulkMod], rfl⟩)

/-- Closed Kraken AArch64 memory safety theorem for `test_mem_size` (`memory.size`). -/
theorem arm_bm_size [hh : Host] (k₀ : Nat)
    (hc : armBulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx) (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_size"))
        (armBulkCert.bound "test_mem_size") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_size"))
              (armBulkCert.bound "test_mem_size") ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status ∧
          (st.data.regs.getXReg .X1).toBitVec = remFuel ∧
          ((st.data.regs.getXReg .X2).toBitVec).truncate 32 = res)
      ⟨s, Labels.label! "test_mem_size"⟩ :=
  wasm_of_returns_ret1_i32 (T := armTarget) rfl
    (arm64_of_returns
      (wasm_fnSpec_wf armBulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic arm_bm_legalSig
        hh k₀ hc hu (wf := fnSize) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel () hm₀)
      s ra R (wasm_argsIn_2 rfl hx0 hx1) hra hsp hmem)

/-- Closed Kraken AArch64 memory safety theorem for `test_mem_grow` (`memory.grow`). -/
theorem arm_bm_grow [hh : Host] (k₀ : Nat)
    (hc : armBulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (delta : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx) (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hx2 : (s.regs.getXReg .X2).toBitVec = BitVec.setWidth 64 delta)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_grow"))
        (armBulkCert.bound "test_mem_grow") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_grow"))
              (armBulkCert.bound "test_mem_grow") ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status ∧
          (st.data.regs.getXReg .X1).toBitVec = remFuel ∧
          ((st.data.regs.getXReg .X2).toBitVec).truncate 32 = res)
      ⟨s, Labels.label! "test_mem_grow"⟩ :=
  wasm_of_returns_ret1_i32 (T := armTarget) rfl
    (arm64_of_returns
      (wasm_fnSpec_wf armBulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic arm_bm_legalSig
        hh k₀ hc hu (wf := fnGrow) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (delta, ()) hm₀)
      s ra R (wasm_argsIn_3 rfl hx0 hx1 hx2) hra hsp hmem)

/-- Closed Kraken AArch64 memory safety theorem for `test_mem_fill` (`memory.fill`). -/
theorem arm_bm_fill [hh : Host] (k₀ : Nat)
    (hc : armBulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (dst val n : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx) (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hx2 : (s.regs.getXReg .X2).toBitVec = BitVec.setWidth 64 dst)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.setWidth 64 val)
    (hx4 : (s.regs.getXReg .X4).toBitVec = BitVec.setWidth 64 n)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_fill"))
        (armBulkCert.bound "test_mem_fill") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_fill"))
              (armBulkCert.bound "test_mem_fill") ⋆ R) st.data.dmem) ∧
        ∃ (status : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status ∧
          (st.data.regs.getXReg .X1).toBitVec = remFuel)
      ⟨s, Labels.label! "test_mem_fill"⟩ :=
  wasm_of_returns_void (T := armTarget) rfl
    (arm64_of_returns
      (wasm_fnSpec_wf armBulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic arm_bm_legalSig
        hh k₀ hc hu (wf := fnFill) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (dst, val, n, ()) hm₀)
      s ra R (wasm_argsIn_5 rfl hx0 hx1 hx2 hx3 hx4) hra hsp hmem)

/-- Closed Kraken AArch64 memory safety theorem for `test_mem_copy` (`memory.copy`). -/
theorem arm_bm_copy [hh : Host] (k₀ : Nat)
    (hc : armBulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (dst src n : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx) (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hx2 : (s.regs.getXReg .X2).toBitVec = BitVec.setWidth 64 dst)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.setWidth 64 src)
    (hx4 : (s.regs.getXReg .X4).toBitVec = BitVec.setWidth 64 n)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_copy"))
        (armBulkCert.bound "test_mem_copy") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_copy"))
              (armBulkCert.bound "test_mem_copy") ⋆ R) st.data.dmem) ∧
        ∃ (status : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧ remFuel.toNat ≤ fuel.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status ∧
          (st.data.regs.getXReg .X1).toBitVec = remFuel)
      ⟨s, Labels.label! "test_mem_copy"⟩ :=
  wasm_of_returns_void (T := armTarget) rfl
    (arm64_of_returns
      (wasm_fnSpec_wf armBulkCert wasmBulkMod_valid rfl wasmBulkQbe_acyclic arm_bm_legalSig
        hh k₀ hc hu (wf := fnCopy) (by simp [wasmBulkMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmBulkMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (dst, src, n, ()) hm₀)
      s ra R (wasm_argsIn_5 rfl hx0 hx1 hx2 hx3 hx4) hra hsp hmem)

/-- Adversarial `u32` wraparound call (`dst = 0xFFFFFFF0, n = 32`) on `test_mem_copy` returns
safely on AArch64 and preserves arbitrary host memory `R`. -/
theorem arm_bm_oob [hh : Host] (k₀ : Nat)
    (hc : armBulkCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memCap fuel : BitVec 64)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx) (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hx2 : (s.regs.getXReg .X2).toBitVec = BitVec.setWidth 64 0xFFFFFFF0#32)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.setWidth 64 0#32)
    (hx4 : (s.regs.getXReg .X4).toBitVec = BitVec.setWidth 64 32#32)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase 65536#64 memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_copy"))
        (armBulkCert.bound "test_mem_copy") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∃ memLen', (65536#64 : BitVec 64).toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armBulkCert.bound "test_mem_copy"))
              (armBulkCert.bound "test_mem_copy") ⋆ R) st.data.dmem) ∧
        ∃ status : BitVec 32,
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status)
      ⟨s, Labels.label! "test_mem_copy"⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (arm_bm_copy k₀ hc hu vmCtx memBase 65536#64 memCap fuel 0xFFFFFFF0#32 0#32 32#32 s ra m₀ R
      hx0 hx1 hx2 hx3 hx4 hra hsp hm₀ hmem)
  rintro st ⟨hpc, _, _, hdmem, status, _, hst, _, hx0', _⟩
  exact ⟨hpc, hdmem, status, hst, hx0'⟩

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/-- info: 'LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_fnspec
/-- info: 'LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_host
/-- info: 'LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_size
/-- info: 'LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_grow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_grow
/-- info: 'LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_fill' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_fill
/-- info: 'LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_copy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_copy
/-- info: 'LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_oob' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfiBulk.arm_bm_oob

end LeanQbe.Claims.Arm64.WasmSfiBulk
