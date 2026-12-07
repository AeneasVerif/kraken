module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Wasm.Validate
public import LeanQbe.T.Wasm.Decode
public import LeanQbe.T.Wasm.Normalize
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Wasm.Safety

/-!
# End-to-End WebAssembly Decode, Normalize, Validate, and Lower Pipeline (`LeanQbe.T.Wasm.Pipeline`)

Connects pure binary decoding (`LeanQbe.T.Wasm.Decode`) and untrusted AST normalization
(`LeanQbe.T.Wasm.Normalize`) to verified core validation (`validateModule`), IR lowering
(`lowerModule`), and universal `Env.semScc` SFI soundness (`LeanQbe.T.Wasm.Safety`):
* `decodeAndLowerWasm` & `decodeAndLowerWasm_semScc`: core binary `.wasm` -> verified `Module`.
* `decodeNormalizeAndLowerWasm`, `decodeNormalizeAndLowerWasm_ok`, and
  `decodeNormalizeAndLowerWasm_semScc`: normalized binary `.wasm` -> verified `Module`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T

/-! ## Core Binary Decode + Lower Bridge -/

/-- Combined total entry point: decode `.wasm` binary bytes into a `WModule`, validate that
it satisfies all core sandbox memory-safety and structured control-flow invariants
(`validateModule m = true`), and lower it directly into a verified `LeanQbe.T.Module`. -/
@[expose] def decodeAndLowerWasm (bs : ByteArray) : Except String (WModule × Module) :=
  match decodeWasmBytes bs with
  | .error e => .error e
  | .ok m =>
    if validateModule m then
      .ok (m, lowerModule m)
    else
      .error "decodeAndLowerWasm: module validation failed"

/-- Soundness corollary: ANY binary WebAssembly module accepted by `decodeAndLowerWasm`
inherits the universal `WasmMemInv` / host-memory preservation and sandbox isolation theorems
guaranteed by `LeanQbe.T.Wasm.lowerModule_semScc`. -/
theorem decodeAndLowerWasm_semScc {bs : ByteArray} {m : WModule} {qm : Module}
    (h : decodeAndLowerWasm bs = .ok (m, qm)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv m i) (qm.fns.map Fn.sig))
      (Env.semScc qm Γext) := by
  simp only [decodeAndLowerWasm] at h
  cases hdec : decodeWasmBytes bs <;> simp_all
  split at h <;> simp_all
  obtain ⟨rfl, rfl⟩ := h
  exact lowerModule_semScc (by assumption) (decodeWasmBytes_auxBytes hdec) Γext

/-! ## Normalized Binary Decode + Validate + Lower Bridge -/

/-- Decode raw `.wasm` binary bytes, normalize to core `WModule`, validate via
`validateModule`, and lower into a verified `LeanQbe.T.Module`. -/
@[expose] def decodeNormalizeAndLowerWasm (cfg : WNormConfig := {}) (bs : ByteArray) :
    Except String (WModule × Module) :=
  match decodeNormalizeWasm cfg bs with
  | .error e => .error e
  | .ok wm =>
    if validateModule wm then
      .ok (wm, lowerModule wm)
    else
      .error "decodeNormalizeAndLowerWasm: module validation failed"

/-- Soundness bridge: any module accepted by `decodeNormalizeAndLowerWasm` satisfies
`validateModule wm = true` and `mod = lowerModule wm`, connecting directly to
`wasm_preserves_host_mem` and `lowerModule_semScc`. -/
theorem decodeNormalizeAndLowerWasm_ok {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {mod : Module}
    (h : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, mod)) :
    validateModule wm = true ∧ mod = lowerModule wm := by
  simp only [decodeNormalizeAndLowerWasm] at h
  cases hdec : decodeNormalizeWasm cfg bs <;> simp_all
  split at h <;> simp_all
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- State-general universal `Env.semScc` soundness corollary for normalized WebAssembly binaries
(supports both `auxBytes = 0` and isolated auxiliary buffer `auxBytes > 0`). -/
theorem decodeNormalizeAndLowerWasm_state_semScc {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {mod : Module}
    (h : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxStateEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) := by
  obtain ⟨hv, rfl⟩ := decodeNormalizeAndLowerWasm_ok h
  exact lowerModule_state_semScc hv Γext

/-- Universal `Env.semScc` soundness corollary (`auxBytes = 0`) for normalized WebAssembly
binaries targeting 24-byte `WasmVmCtx` hosts. -/
theorem decodeNormalizeAndLowerWasm_semScc {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {mod : Module}
    (h : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, mod))
    (haux : wm.auxBytes = 0) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) := by
  obtain ⟨hv, rfl⟩ := decodeNormalizeAndLowerWasm_ok h
  exact lowerModule_semScc hv haux Γext

/-- Specialization of `decodeNormalizeAndLowerWasm_ok` discharging `wm.auxBytes = 0` when
`cfg.isolatedState = false`. -/
theorem decodeNormalizeAndLowerWasm_auxBytes_of_false {cfg : WNormConfig}
    (hiso : cfg.isolatedState = false) {bs : ByteArray} {wm : WModule} {mod : Module}
    (h : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, mod)) : wm.auxBytes = 0 := by
  simp only [decodeNormalizeAndLowerWasm] at h
  cases hdec : decodeNormalizeWasm cfg bs with
  | error e => simp [hdec] at h
  | ok wm' =>
    simp only [hdec] at h; split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact decodeNormalizeWasm_auxBytes_of_false hiso hdec
    · simp at h

/-- Specialization of `decodeNormalizeAndLowerWasm_semScc` when `cfg.isolatedState = false`. -/
theorem decodeNormalizeAndLowerWasm_semScc_false {cfg : WNormConfig}
    (hiso : cfg.isolatedState = false) {bs : ByteArray} {wm : WModule} {mod : Module}
    (h : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  decodeNormalizeAndLowerWasm_semScc h (decodeNormalizeAndLowerWasm_auxBytes_of_false hiso h) Γext

end LeanQbe.T.Wasm
