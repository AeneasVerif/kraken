module

public import LeanQbe.Claims.Core.WasmSfi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.WasmSfiOracle
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.Claims.Core.WasmSfi
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.WasmSfiOracle
meta import Kraken.AArch64.Syntax

/-!
# AAPCS64 AArch64 Closed WebAssembly SFI Memory Safety (`LeanQbe/Claims/Arm64/WasmSfi.lean`)

## Plain-English Claim
Compiles the multi-function validated WebAssembly guest `wasmAuditMod` (`mix32`, `write_hash`,
`sum_mix`) across 3 linked chunks (`chunkSize := 1`) onto AAPCS64 AArch64 (`armTarget`) via
`linked_seg_cert!` and proves closed arbitrary-`Host` Kraken AArch64
`Eventually (step1 Host.exe)` memory-safety and host-isolation theorems (`0` residual program
hypotheses, `0` `LeanQbeTest` imports, `≤ std3` axioms):
1. `arm_wasm_fnspec` & `arm_wasm_host`: Whole-module `armTarget.FnSpec` for all 3 lowered
   guest functions on any `Host` containing `armWasmCert.code` (and on `armWasmCert.host`).
2. `arm_wasm_sum_safe` & `arm_wasm_write_safe`: Closed arbitrary-`Host` AAPCS64 register/stack
   `Eventually` theorems for looping SFI loads (`sum_mix`) and conditional calls + SFI stores
   (`write_hash`): returns to `ra` (`X30`), restores `X19..X29` and `SP`, preserves arbitrary
   disjoint host heap `R`, grows `memLen` monotonically, bounds `remFuel ≤ fuel`, and restricts
   status in `W0` to `{0#32, 1#32, 2#32}`.
3. `arm_wasm_oob_safe`: Out-of-bounds guest call (`memLen = 4`, `len = 16`) still returns
   safely to `ra` preserving arbitrary host memory `R`.

## Trusted Definitions (TCB)
* Kraken AArch64 `Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64`
  (`Claims/Arm64/Machine.lean`).
* `WModule`, `validateModule`, `lowerModule`, `WasmMemInv`, `WasmPost`, `WasmSandboxEnvAny`
  (restated inline in `LeanQbe/Claims/Core/WasmSfi.lean`).

## Explicit Non-Claims / Known Gaps
* **Assembly directive level**: Governs `step1 Host.exe` over directives
  (`code.IsInfixAt`), not byte-fetching `stepB`.
* **SFI memory safety ONLY**: Does not prove functional conformance to the Wasm specification.
* **Specific guest certificate**: Proves closed Assembly safety for `wasmAuditMod` (`3` fns, stack
  bound `≤ 2048` B); universal IR safety for all validated guests lives in
  `Claims/Core/WasmSfi.lean`.
* **ISA isolation**: Imports only `Kraken.AArch64.*` / `LeanQbe.T.Arm64.*` (`0` x86-64 imports).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.WasmSfi

open Std Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbe.Claims.Core.WasmSfi

public section

section KeyDefinitions

/-- Single AArch64 omnisemantic step `step1 e s post` evaluates `Executable.step` under
`Effects.All`. -/
theorem step1_def (e : Executable) (s : MachineState) (post : MachineState → Prop) :
    step1 e s post ↔ (Executable.step e s .done).All post := Iff.rfl

end KeyDefinitions

/-! ## 1. Multi-Chunk AAPCS64 Compilation Certificate (`wasmAuditMod`) -/

open scoped LeanQbe.T in
linked_seg_cert! armWasmCert
  armTarget armLayout armLegalTarget armLabelClean wasmQbeMod
  (hints := LeanQbe.T.Arm64.WasmSfiOracle.hints) (chunkSize := 1)

/-- Certificate links 3 chunks (one per guest function: `mix32`, `write_hash`, `sum_mix`). -/
theorem armWasmCert_chunks : armWasmCert.numChunks = 3 := rfl

/-- Explicit stack bound certificate for `sum_mix` (`≤ 2048` B). -/
theorem armWasmCert_bound_le : armWasmCert.bound "sum_mix" ≤ 2048 :=
  armWasmCert.bound_le_max "sum_mix"

/-- All lowered signatures in `wasmQbeMod` are AAPCS64 legal. -/
theorem arm_wasm_legalSig : LegalSigAll armLegalTarget wasmQbeMod.fns :=
  wasm_legalSigAll wasmAuditMod rfl rfl

/-! ## 2. Closed Arbitrary-`Host` Kraken AArch64 SFI Theorems -/

/-- Arbitrary-`Host` whole-module `FnSpec` for all 3 Wasm guest functions on AArch64. -/
theorem arm_wasm_fnspec [hh : Host] (k₀ : Nat)
    (hc : armWasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ wasmQbeMod.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (WasmSandboxEnvAny wasmAuditMod f.name f.as f.rs)
        (armWasmCert.bound f.name) 0 :=
  wasm_fnSpec_noExit armWasmCert wasmAuditMod_valid rfl wasmQbeMod_acyclic arm_wasm_legalSig
    hh k₀ hc hu hf

/-- Closed linked-host `FnSpec` for `sum_mix` on `armWasmCert.host`. -/
theorem arm_wasm_host :
    armTarget.Defined armWasmCert.host "sum_mix" ∧
      armTarget.FnSpec armWasmCert.host "sum_mix"
        (WasmSandboxEnvAny wasmAuditMod "sum_mix"
          [i64, i64, i32, i32] [i32, i64, i32])
        (armWasmCert.bound "sum_mix") 0 :=
  arm_wasm_fnspec (hh := armWasmCert.host) 0 armWasmCert.code_infix_host
    armWasmCert.labelsUnique (List.mem_map.mpr ⟨fnSumMix, by simp [wasmAuditMod], rfl⟩)

/-- Closed Kraken AArch64 memory safety theorem for Wasm loop kernel `sum_mix`. -/
theorem arm_wasm_sum_safe [hh : Host] (k₀ : Nat)
    (hc : armWasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (ptr len : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx)
    (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hx2 : (s.regs.getXReg .X2).toBitVec = BitVec.setWidth 64 ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.setWidth 64 len)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armWasmCert.bound "sum_mix"))
        (armWasmCert.bound "sum_mix") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armWasmCert.bound "sum_mix"))
              (armWasmCert.bound "sum_mix") ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          remFuel.toNat ≤ fuel.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status ∧
          (st.data.regs.getXReg .X1).toBitVec = remFuel ∧
          ((st.data.regs.getXReg .X2).toBitVec).truncate 32 = res)
      ⟨s, Labels.label! "sum_mix"⟩ :=
  wasm_of_returns_ret1_i32 (T := armTarget) rfl
    (arm64_of_returns
      (wasm_fnSpec_wf armWasmCert wasmAuditMod_valid rfl wasmQbeMod_acyclic arm_wasm_legalSig
        hh k₀ hc hu (wf := fnSumMix) (by simp [wasmAuditMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmAuditMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (ptr, len, ()) hm₀)
      s ra R (wasm_argsIn_4 rfl hx0 hx1 hx2 hx3) hra hsp hmem)

/-- Closed Kraken AArch64 memory safety theorem for Wasm store/if kernel `write_hash`. -/
theorem arm_wasm_write_safe [hh : Host] (k₀ : Nat)
    (hc : armWasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (ptr word : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx)
    (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hx2 : (s.regs.getXReg .X2).toBitVec = BitVec.setWidth 64 ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.setWidth 64 word)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armWasmCert.bound "write_hash"))
        (armWasmCert.bound "write_hash") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armWasmCert.bound "write_hash"))
              (armWasmCert.bound "write_hash") ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          remFuel.toNat ≤ fuel.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status ∧
          (st.data.regs.getXReg .X1).toBitVec = remFuel ∧
          ((st.data.regs.getXReg .X2).toBitVec).truncate 32 = res)
      ⟨s, Labels.label! "write_hash"⟩ :=
  wasm_of_returns_ret1_i32 (T := armTarget) rfl
    (arm64_of_returns
      (wasm_fnSpec_wf armWasmCert wasmAuditMod_valid rfl wasmQbeMod_acyclic arm_wasm_legalSig
        hh k₀ hc hu (wf := fnWriteHash) (by simp [wasmAuditMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmAuditMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (ptr, word, ()) hm₀)
      s ra R (wasm_argsIn_4 rfl hx0 hx1 hx2 hx3) hra hsp hmem)

/-- Out-of-bounds Wasm guest call (`memLen = 4`, `len = 16`) still returns safely on AArch64 and
preserves arbitrary host memory `R`. -/
theorem arm_wasm_oob_safe [hh : Host] (k₀ : Nat)
    (hc : armWasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memCap fuel : BitVec 64)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = vmCtx)
    (hx1 : (s.regs.getXReg .X1).toBitVec = fuel)
    (hx2 : (s.regs.getXReg .X2).toBitVec = BitVec.setWidth 64 0#32)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.setWidth 64 16#32)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase 4#64 memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armWasmCert.bound "sum_mix"))
        (armWasmCert.bound "sum_mix") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∃ memLen', (4#64 : BitVec 64).toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armWasmCert.bound "sum_mix"))
              (armWasmCert.bound "sum_mix") ⋆ R) st.data.dmem) ∧
        ∃ status : BitVec 32,
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          ((st.data.regs.getXReg .X0).toBitVec).truncate 32 = status)
      ⟨s, Labels.label! "sum_mix"⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (arm_wasm_sum_safe k₀ hc hu vmCtx memBase 4#64 memCap fuel 0#32 16#32 s ra m₀ R
      hx0 hx1 hx2 hx3 hra hsp hm₀ hmem)
  rintro st ⟨hpc, _, _, hdmem, status, _, _, hst, _, hx0', _, _⟩
  exact ⟨hpc, hdmem, status, hst, hx0'⟩

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/--
info: 'LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_fnspec
/--
info: 'LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_host' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_host
/--
info: 'LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_sum_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_sum_safe
/--
info: 'LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_write_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_write_safe
/--
info: 'LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_oob_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.WasmSfi.arm_wasm_oob_safe

end LeanQbe.Claims.Arm64.WasmSfi
