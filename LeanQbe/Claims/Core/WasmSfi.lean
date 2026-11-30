module

public import LeanQbe.T.Wasm.Safety

/-!
# WebAssembly SFI Memory Safety (`LeanQbe/Claims/Core/WasmSfi.lean`)

## Plain-English Claim
1. `wasm_preserves_host_mem`: Every validated WebAssembly module `m` (`validateModule m = true`)
   lowered via `lowerModule m` executes safely under `Env.semScc` on IR `Mem 64`: any host
   separation-logic frame `R` disjoint from the VM context and guest backing memory region
   `(vmCtx, memBase, memCap)` is preserved unchanged, linear memory length grows monotonically
   (`memLen ≤ memLen'`), fuel never increases (`remFuel ≤ fuel`), no OOB guest accesses or
   division-by-zero / `INT_MIN / -1` traps escape, and return status lies in `{0#32, 1#32, 2#32}`.
2. `lowerModule_moduleOk`: When the lowered guest is acyclic (`checkAcyclic = true`),
   the whole lowered module satisfies `ModuleOk (WasmSandboxEnvAny m) (lowerModule m)`.

## Trusted Definitions (TCB)
* `WModule`, `WFunc`, `validateModule`, `lowerModule` (`LeanQbe.T.Wasm.*`).
* `WasmMemInv`, `WasmPost`, `wasmAbiParams`, `wasmAbiResults`, `WasmSandboxEnvAny` (restated
  inline in `section KeyDefinitions` below via kernel-checked equivalences).
* Typed IR semantics `Env.semScc`, `ModuleOk`, `Mem 64` (`LeanQbe.T.*`).

## Explicit Non-Claims / Known Gaps (at `d0ed72e5`)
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

section KeyDefinitions

/-- Lowered parameter ABI: `(vmCtx : i64, fuel : i64, ...params)`. -/
theorem wasmAbiParams_def (ft : WFuncTy) :
    wasmAbiParams ft = [T.i64, T.i64] ++ ft.params.map WValTy.toTy := rfl

/-- Lowered return ABI: `(status : i32, remFuel : i64, ...results)`. -/
theorem wasmAbiResults_def (ft : WFuncTy) :
    wasmAbiResults ft = T.i32 :: T.i64 :: ft.results.map WValTy.toTy := rfl

/-- Host-guest separation invariant: when `hasMem = true`, `memLen ≤ memCap` and `vmCtx` holds
`[memBase, memLen, memCap]` alongside pre-allocated guest `region memBase memCap.toNat`, disjoint
(`⋆`) from arbitrary host frame `R`. When `hasMem = false`, all memory belongs to `R`. -/
theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      (if hasMem then
        memLen.toNat ≤ memCap.toNat ∧
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
           cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem) := Iff.rfl

/-- Sandbox postcondition: status `ys.1 ∈ {0#32, 1#32, 2#32}`, fuel `ys.2.1 ≤ fuel`, monotone
live length `memLen ≤ memLen'`, and `WasmMemInv` (preserving host frame `R`). -/
theorem WasmPost_def (hasMem : Bool) (vmCtx memBase memLen memCap fuel : BitVec 64)
    (retTys : List WValTy) (R : Mem 64 → Prop)
    (ys : Tup Val (wasmRetSig retTys)) (mem' : Mem 64) :
    WasmPost hasMem vmCtx memBase memLen memCap fuel retTys R ys mem' ↔
      ((ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) ∧
       ys.2.1.toNat ≤ fuel.toNat ∧
       ∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
         WasmMemInv hasMem vmCtx memBase memLen' memCap R mem') := Iff.rfl

/-- Function-level sandbox contract at fuel bound `i`: `xs.2.1 ≤ i`, entry `WasmMemInv` with
some host frame `R`, and any `WasmPost` output implies `Q` (with `X` unused: no escaping traps). -/
theorem WasmFnSpec_def (hasMem : Bool) (ft : WFuncTy) (i : Nat)
    (xs : Tup Val (wasmAbiParams ft)) (mem : Mem 64) (Q : Post (wasmAbiResults ft))
    (X : XPost) :
    WasmFnSpec hasMem ft i xs mem Q X ↔
      (xs.2.1.toNat ≤ i ∧
       ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
         WasmMemInv hasMem xs.1 memBase memLen memCap R mem ∧
         ∀ ys mem', WasmPost hasMem xs.1 memBase memLen memCap xs.2.1 ft.results R ys mem' →
           Q ys mem') := Iff.rfl

/-- Existential fuel-bounded sandbox environment mapping every `fn ∈ m.funcs` to `WasmFnSpec`. -/
theorem WasmSandboxEnvAny_def (m : WModule) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (mem : Mem 64) (Q : Post bs) (X : XPost) :
    WasmSandboxEnvAny m f as bs xs mem Q X ↔
      ∃ i, ∃ fn ∈ m.funcs,
        ∃ (ha : as = wasmAbiParams ((m.types[fn.typeIdx]?).getD {}))
          (hb : bs = wasmAbiResults ((m.types[fn.typeIdx]?).getD {})),
          f = fn.name ∧
          WasmFnSpec m.memory.isSome ((m.types[fn.typeIdx]?).getD {}) i
            (ha ▸ xs) mem (hb ▸ Q) X := Iff.rfl

/-- One-step callee environment inside `Env.semScc`: internal `M.fns` take contracts from `Γ`,
and declared `M.externs` take contracts from `Γext`. -/
theorem Env.sccStep_def (M : Module) (Γ Γext : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.sccStep M Γ Γext f as bs xs m Q X ↔
      (((f, as, bs) ∈ M.fns.map Fn.sig ∧ Γ f as bs xs m Q X) ∨
       ((f, as, bs) ∈ M.externs.map Extern.sig ∧ Γext f as bs xs m Q X)) := Iff.rfl

/-- Least fixed point `Env.semScc M Γext` is the Knaster–Tarski lfp of `Env.sccOp M Γext`
(below every pre-fixpoint `Γ` satisfying `Env.le (Env.sccOp M Γext Γ) Γ`). -/
theorem Env.semScc_def (M : Module) (Γext : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.semScc M Γext f as bs xs m Q X ↔
      ∀ Γ : Env, Env.le (Env.sccOp M Γext Γ) Γ → Γ f as bs xs m Q X := Iff.rfl

/-- Unfolded fixed-point equation for `Env.semScc`: every call satisfies `Func.wp` of its body
with internal callees resolved in `Env.semScc M Γext` and externs in `Γext`. -/
theorem Env.semScc_fix (M : Module) (Γext : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.semScc M Γext f as bs xs m Q X ↔
      ((f, as, bs) ∈ M.fns.map Fn.sig ∧ ∃ fn ∈ M.fns, fn.name = f ∧
        ∃ (ha : fn.as = as) (hr : fn.rs = bs),
          Func.wp (Env.sccStep M (Env.semScc M Γext) Γext) fn.body (ha ▸ xs) m (hr ▸ Q) X) := by
  have hfix : Env.semScc M Γext = Env.sccOp M Γext (Env.semScc M Γext) := by
    simpa [Env.semScc] using Env.lfp_fix (sccOp_mono M Γext)
  exact iff_of_eq (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrFun hfix f) as) bs) xs) m) Q) X)

/-- Acyclic module soundness `ModuleOk Γ M`: unique names, and every `fn` is `Wf`, calls only
earlier functions or declared externs (`M.exits` for exits), and satisfies `Γ → Func.wp`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end KeyDefinitions

/-- Primary Wasm SFI safety theorem: validated Wasm modules preserve disjoint host memory `R`,
restrict return status to `{0#32, 1#32, 2#32}`, bound remaining fuel (`≤ fuel`), and grow
linear memory monotonically (`memLen ≤ memLen'`; `WasmMemInv` & `Env.semScc` unfolded above). -/
theorem wasm_preserves_host_mem {m : WModule} (hv : validateModule m = true)
    (Γext : Env) {f : WFunc} (hf : f ∈ m.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((m.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv m.memory.isSome vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem',
      (ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) →
      ys.2.1.toNat ≤ fuel.toNat →
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
        WasmMemInv m.memory.isSome vmCtx memBase memLen' memCap R mem') →
      Q ys mem') :
    Env.semScc (lowerModule m) Γext f.name
      (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  LeanQbe.T.Wasm.wasm_preserves_host_mem hv Γext hf vmCtx memBase memLen memCap fuel args
    hmem Q X fun ys mem' hp => hpost ys mem' hp.1 hp.2.1 hp.2.2

/-- Acyclic validated Wasm modules satisfy `ModuleOk` under `WasmSandboxEnvAny`
(see `ModuleOk_def` and `WasmSandboxEnvAny_def` above). -/
theorem lowerModule_moduleOk {m : WModule} (hv : validateModule m = true)
    (hacyc : (lowerModule m).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny m) (lowerModule m) :=
  LeanQbe.T.Wasm.lowerModule_moduleOk hv hacyc

end

#print axioms LeanQbe.Claims.Core.WasmSfi.wasm_preserves_host_mem
#print axioms LeanQbe.Claims.Core.WasmSfi.lowerModule_moduleOk

end LeanQbe.Claims.Core.WasmSfi
