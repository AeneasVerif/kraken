module

public import LeanQbe.T.Wasm.Safety

/-!
# WebAssembly SFI Memory Safety (`LeanQbe/Claims/Core/WasmSfi.lean`)

## Plain-English Claim
1. `wasm_preserves_host_mem`: Every validated WebAssembly module `m` (`validateModule m = true`)
   lowered via `lowerModule m` executes safely under `Env.semScc` on IR `Mem 64`: any host
   separation-logic frame `R` disjoint from the VM context and guest backing memory region
   `(vmCtx, memBase, memCap)` is preserved unchanged, linear memory length grows monotonically
   (`memLen ≤ memLen'`), no OOB guest accesses or division-by-zero / `INT_MIN / -1` traps
   escape, and returns lie in `{0#32, 1#32, 2#32}`.
2. `lowerModule_moduleOk`: When the lowered guest is acyclic (`checkAcyclic = true`),
   the whole lowered module satisfies `ModuleOk (WasmSandboxEnvAny m) (lowerModule m)`.

## Trusted Definitions (TCB)
* `WModule`, `WFunc`, `validateModule`, `lowerModule` (`LeanQbe.T.Wasm.*`).
* `WasmMemInv`, `WasmPost`, `wasmAbiParams`, `wasmAbiResults`, `WasmSandboxEnvAny`.
* Typed IR semantics `Env.semScc`, `ModuleOk`, `Mem 64` (`LeanQbe.T.*`).

## Explicit Non-Claims / Known Gaps (at `03105688`)
* **SFI memory safety and host isolation ONLY, NOT functional Wasm conformance**: Neither theorem
  equates lowered execution with the WebAssembly specification semantics on guest memory/values;
  functional correctness of any guest computation must be proved separately.
* **IR-level guarantee only**: These theorems govern the lowered QBE IR module (`Env.semScc` /
  `ModuleOk`), not compiled machine bytes; concrete x86-64/AArch64 `LinkedCert`s live outside
  `Claims/Core/`.
* **Validator scope**: Single linear memory only; floats, SIMD, and unvalidated instructions are
  rejected by `validateModule`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.WasmSfi

open LeanQbe.T
open LeanQbe.T.Wasm
open Kraken

public section

/-- Primary Wasm SFI safety theorem: validated Wasm modules preserve disjoint host memory `R`. -/
theorem wasm_preserves_host_mem {m : WModule} (hv : validateModule m = true)
    (Γext : Env) {f : WFunc} (hf : f ∈ m.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((m.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv m.memory.isSome vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmPost m.memory.isSome vmCtx memBase memLen memCap fuel
      ((m.types[f.typeIdx]?).getD {}).results R ys mem' → Q ys mem') :
    Env.semScc (lowerModule m) Γext f.name
      (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  LeanQbe.T.Wasm.wasm_preserves_host_mem hv Γext hf vmCtx memBase memLen memCap fuel args
    hmem Q X hpost

/-- Acyclic validated Wasm modules satisfy `ModuleOk` under `WasmSandboxEnvAny`. -/
theorem lowerModule_moduleOk {m : WModule} (hv : validateModule m = true)
    (hacyc : (lowerModule m).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny m) (lowerModule m) :=
  LeanQbe.T.Wasm.lowerModule_moduleOk hv hacyc

end

#print axioms LeanQbe.Claims.Core.WasmSfi.wasm_preserves_host_mem
#print axioms LeanQbe.Claims.Core.WasmSfi.lowerModule_moduleOk

end LeanQbe.Claims.Core.WasmSfi
