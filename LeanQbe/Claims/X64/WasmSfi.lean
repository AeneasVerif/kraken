module

public import LeanQbe.Claims.Core.WasmSfi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.WasmSfiOracle
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.Claims.Core.WasmSfi
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.WasmSfiOracle
meta import Kraken.X64.Syntax

/-!
# SysV x86-64 Closed WebAssembly SFI Memory Safety (`LeanQbe/Claims/X64/WasmSfi.lean`)

## Plain-English Claim
Compiles the multi-function validated WebAssembly guest `wasmAuditMod` (`mix32`, `write_hash`,
`sum_mix`) across 3 linked chunks (`chunkSize := 1`) onto SysV x86-64 (`x64Target`) via
`linked_seg_cert!` and proves closed arbitrary-`Host` Kraken x86-64
`Eventually (step1 Host.exe)` memory-safety and host-isolation theorems (`0` residual program
hypotheses, `0` `LeanQbeTest` imports, `≤ std3` axioms):
1. `x64_wasm_fnspec` & `x64_wasm_host`: Whole-module `x64Target.FnSpec` for all 3 lowered
   guest functions on any `Host` containing `x64WasmCert.code` (and on `x64WasmCert.host`).
2. `x64_wasm_sum_safe` & `x64_wasm_write_safe`: Closed arbitrary-`Host` SysV register/stack
   `Eventually` theorems for looping SFI loads (`sum_mix`) and conditional calls + SFI stores
   (`write_hash`): returns to `ra`, restores `rbx, rbp, r12..r15` and `rsp + 8`, preserves
   arbitrary disjoint host heap `R`, grows `memLen` monotonically, bounds `remFuel ≤ fuel`,
   and restricts status in `eax` to `{0#32, 1#32, 2#32}`.
3. `x64_wasm_oob_safe`: Out-of-bounds guest call (`memLen = 4`, `len = 16`) still returns
   safely to `ra` preserving arbitrary host memory `R`.

## Trusted Definitions (TCB)
* Kraken x86-64 `Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64` (`Claims/X64/Machine.lean`).
* `WModule`, `validateModule`, `lowerModule`, `WasmMemInv`, `WasmPost`, `WasmSandboxEnvAny`
  (restated inline in `LeanQbe/Claims/Core/WasmSfi.lean`).

## Explicit Non-Claims / Known Gaps
* **Assembly directive level**: Governs `step1 Host.exe` over directives
  (`code.IsInfixAt`), not byte-fetching `stepB`.
* **SFI memory safety ONLY**: Does not prove functional conformance to the Wasm specification.
* **Specific guest certificate**: Proves closed Assembly safety for `wasmAuditMod` (`3` fns, stack
  bound `≤ 2048` B); universal IR safety for all validated guests lives in
  `Claims/Core/WasmSfi.lean`.
* **ISA isolation**: Imports only `Kraken.X64.*` / `LeanQbe.T.Amd64.*` (`0` Arm64 imports).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.WasmSfi

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbe.Claims.Core.WasmSfi

public section

section KeyDefinitions

/-- Single x86-64 omnisemantic step `step1 e s post` evaluates `Executable.step` under
`Effects.All`. -/
theorem step1_def (e : Executable) (s : MachineState) (post : MachineState → Prop) :
    step1 e s post ↔ (Executable.step e s .done).All post := Iff.rfl

end KeyDefinitions

/-! ## 1. Multi-Chunk SysV x86-64 Compilation Certificate (`wasmAuditMod`) -/

open scoped LeanQbe.T in
linked_seg_cert! x64WasmCert
  x64Target x64Layout x64LegalTarget x64LabelClean wasmQbeMod
  (hints := LeanQbe.T.Amd64.WasmSfiOracle.hints) (chunkSize := 1)

/-- Certificate links 3 chunks (one per guest function: `mix32`, `write_hash`, `sum_mix`). -/
theorem x64WasmCert_chunks : x64WasmCert.numChunks = 3 := rfl

/-- Explicit stack bound certificate for `sum_mix` (`≤ 2048` B). -/
theorem x64WasmCert_bound_le : x64WasmCert.bound "sum_mix" ≤ 2048 :=
  x64WasmCert.bound_le_max "sum_mix"

/-- All lowered signatures in `wasmQbeMod` are x86-64 legal. -/
theorem x64_wasm_legalSig : LegalSigAll x64LegalTarget wasmQbeMod.fns :=
  wasm_legalSigAll wasmAuditMod rfl rfl

/-! ## 2. Closed Arbitrary-`Host` Kraken x86-64 SFI Theorems -/

/-- Arbitrary-`Host` whole-module `FnSpec` for all 3 Wasm guest functions on x86-64. -/
theorem x64_wasm_fnspec [hh : Host] (k₀ : Nat)
    (hc : x64WasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ wasmQbeMod.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (WasmSandboxEnvAny wasmAuditMod f.name f.as f.rs)
        (x64WasmCert.bound f.name) 0 :=
  wasm_fnSpec_noExit x64WasmCert wasmAuditMod_valid rfl wasmQbeMod_acyclic x64_wasm_legalSig
    hh k₀ hc hu hf

/-- Closed linked-host `FnSpec` for `sum_mix` on `x64WasmCert.host`. -/
theorem x64_wasm_host :
    x64Target.Defined x64WasmCert.host "sum_mix" ∧
      x64Target.FnSpec x64WasmCert.host "sum_mix"
        (WasmSandboxEnvAny wasmAuditMod "sum_mix"
          [i64, i64, i32, i32] [i32, i64, i32])
        (x64WasmCert.bound "sum_mix") 0 :=
  x64_wasm_fnspec (hh := x64WasmCert.host) 0 x64WasmCert.code_infix_host
    x64WasmCert.labelsUnique (List.mem_map.mpr ⟨fnSumMix, by simp [wasmAuditMod], rfl⟩)

/-- Closed Kraken x86-64 memory safety theorem for Wasm loop kernel `sum_mix`. -/
theorem x64_wasm_sum_safe [hh : Host] (k₀ : Nat)
    (hc : x64WasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (ptr len : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx)
    (hrsi : s.regs.get64 .rsi = fuel)
    (hrdx : s.regs.get64 .rdx = BitVec.setWidth 64 ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.setWidth 64 len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64WasmCert.bound "sum_mix"))
          (x64WasmCert.bound "sum_mix") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64WasmCert.bound "sum_mix"))
              (x64WasmCert.bound "sum_mix" + 8) ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          remFuel.toNat ≤ fuel.toNat ∧
          (st.data.regs.get64 .rax).truncate 32 = status ∧
          st.data.regs.get64 .rdx = remFuel ∧
          (st.data.regs.get64 .rcx).truncate 32 = res)
      ⟨s, Labels.label! "sum_mix"⟩ :=
  wasm_of_returns_ret1_i32 (T := x64Target) rfl
    (x64_of_returns
      (wasm_fnSpec_wf x64WasmCert wasmAuditMod_valid rfl wasmQbeMod_acyclic x64_wasm_legalSig
        hh k₀ hc hu (wf := fnSumMix) (by simp [wasmAuditMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmAuditMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (ptr, len, ()) hm₀)
      s ra R (wasm_argsIn_4 rfl hrdi hrsi hrdx hrcx) hsp hmem)

/-- Closed Kraken x86-64 memory safety theorem for Wasm store/if kernel `write_hash`. -/
theorem x64_wasm_write_safe [hh : Host] (k₀ : Nat)
    (hc : x64WasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memLen memCap fuel : BitVec 64) (ptr word : BitVec 32)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx)
    (hrsi : s.regs.get64 .rsi = fuel)
    (hrdx : s.regs.get64 .rdx = BitVec.setWidth 64 ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.setWidth 64 word)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase memLen memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64WasmCert.bound "write_hash"))
          (x64WasmCert.bound "write_hash") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64WasmCert.bound "write_hash"))
              (x64WasmCert.bound "write_hash" + 8) ⋆ R) st.data.dmem) ∧
        ∃ (status res : BitVec 32) (remFuel : BitVec 64),
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          remFuel.toNat ≤ fuel.toNat ∧
          (st.data.regs.get64 .rax).truncate 32 = status ∧
          st.data.regs.get64 .rdx = remFuel ∧
          (st.data.regs.get64 .rcx).truncate 32 = res)
      ⟨s, Labels.label! "write_hash"⟩ :=
  wasm_of_returns_ret1_i32 (T := x64Target) rfl
    (x64_of_returns
      (wasm_fnSpec_wf x64WasmCert wasmAuditMod_valid rfl wasmQbeMod_acyclic x64_wasm_legalSig
        hh k₀ hc hu (wf := fnWriteHash) (by simp [wasmAuditMod]) rfl rfl)
      (wasm_sandbox_spec rfl (by simp [wasmAuditMod]) rfl rfl
        vmCtx memBase memLen memCap fuel (ptr, word, ()) hm₀)
      s ra R (wasm_argsIn_4 rfl hrdi hrsi hrdx hrcx) hsp hmem)

/-- Out-of-bounds Wasm guest call (`memLen = 4`, `len = 16`) still returns safely on x86-64 and
preserves arbitrary host memory `R`. -/
theorem x64_wasm_oob_safe [hh : Host] (k₀ : Nat)
    (hc : x64WasmCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (vmCtx memBase memCap fuel : BitVec 64)
    (s : MachineData) (ra : Int64) (m₀ : Mem 64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = vmCtx)
    (hrsi : s.regs.get64 .rsi = fuel)
    (hrdx : s.regs.get64 .rdx = BitVec.setWidth 64 0#32)
    (hrcx : s.regs.get64 .rcx = BitVec.setWidth 64 16#32)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hm₀ : WasmMemInv true vmCtx memBase 4#64 memCap emp m₀)
    (hmem : s.dmem =⋆ Eq m₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64WasmCert.bound "sum_mix"))
          (x64WasmCert.bound "sum_mix") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∃ memLen', (4#64 : BitVec 64).toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64WasmCert.bound "sum_mix"))
              (x64WasmCert.bound "sum_mix" + 8) ⋆ R) st.data.dmem) ∧
        ∃ status : BitVec 32,
          (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) ∧
          (st.data.regs.get64 .rax).truncate 32 = status)
      ⟨s, Labels.label! "sum_mix"⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (x64_wasm_sum_safe k₀ hc hu vmCtx memBase 4#64 memCap fuel 0#32 16#32 s ra m₀ R
      hrdi hrsi hrdx hrcx hsp hm₀ hmem)
  rintro st ⟨hpc, _, _, hdmem, status, _, _, hst, _, hrax, _, _⟩
  exact ⟨hpc, hdmem, status, hst, hrax⟩

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/--
info: 'LeanQbe.Claims.X64.WasmSfi.x64_wasm_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfi.x64_wasm_fnspec
/--
info: 'LeanQbe.Claims.X64.WasmSfi.x64_wasm_host' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfi.x64_wasm_host
/--
info: 'LeanQbe.Claims.X64.WasmSfi.x64_wasm_sum_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfi.x64_wasm_sum_safe
/--
info: 'LeanQbe.Claims.X64.WasmSfi.x64_wasm_write_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfi.x64_wasm_write_safe
/--
info: 'LeanQbe.Claims.X64.WasmSfi.x64_wasm_oob_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.X64.WasmSfi.x64_wasm_oob_safe

end LeanQbe.Claims.X64.WasmSfi
