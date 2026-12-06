module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Logic.Mem

/-!
# WebAssembly SFI Sandbox ABI & Separation Contract (`LeanQbe.T.Wasm.Contract`)

Lightweight specification contract shared by `Spec/` modules (`Arisca`, `Bitblast`, `Cec`,
`Vibesat`) and `LeanQbe.T.Wasm.{BulkLower,BulkSafety,Safety}` without depending on lowering or
weakest-precondition proofs:
* ABI signature helpers (`wasmRetSig`, `wasmAbiParams`, `wasmAbiResults`).
* Host-guest VM-context separation invariant (`WasmMemInv`), universal sandbox postcondition
  (`WasmPost`, `WasmPost.mono`), function contract (`WasmFnSpec`), and sandbox environments
  (`WasmSandboxEnv`, `WasmSandboxEnvAny`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T

/-! ## Lowered Sandbox ABI Signatures -/

/-- Return signature of a lowered WebAssembly function: `(status, remFuel, ...results)`. -/
@[expose, reducible] def wasmRetSig (rs : List WValTy) : List Ty :=
  T.i32 :: T.i64 :: rs.map WValTy.toTy

/-- Lowered `LeanQbe.T` parameter signature: `(vmCtx, fuel, ...params)`. -/
@[expose, reducible] def wasmAbiParams (ft : WFuncTy) : List Ty :=
  [T.i64, T.i64] ++ ft.params.map WValTy.toTy

/-- Lowered `LeanQbe.T` result signature matching `wasmRetSig ft.results`. -/
@[expose, reducible] def wasmAbiResults (ft : WFuncTy) : List Ty :=
  wasmRetSig ft.results

/-! ## Sandbox Invariant, Postcondition & Environment Contracts -/

/-- Host-guest VM-context separation invariant: when linear memory is enabled (`hasMem = true`),
`vmCtx` holds `[memBase, memLen, memCap]` (`cell64` at `+0`, `+8`, `+16`), `memLen ≤ memCap`,
and the pre-allocated guest backing region `region memBase memCap.toNat` is separated (`⋆`)
from the arbitrary host frame `R`. When `hasMem = false`, all memory belongs to `R`. -/
@[expose] def WasmMemInv (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) : Prop :=
  if hasMem then
    memLen.toNat ≤ memCap.toNat ∧
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
       cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
  else R mem

/-- Universal WebAssembly sandbox return postcondition: status is in `{0#32, 1#32, 2#32}`,
remaining fuel never exceeds entry `fuel`, live memory length never shrinks (`memLen ≤ memLen'`),
and `WasmMemInv` (including host frame `R`) is preserved. -/
@[expose] def WasmPost (hasMem : Bool) (vmCtx memBase memLen memCap fuel : BitVec 64)
    (retTys : List WValTy) (R : Mem 64 → Prop) : Post (wasmRetSig retTys) :=
  fun ys mem' =>
    (ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) ∧ ys.2.1.toNat ≤ fuel.toNat ∧
    ∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv hasMem vmCtx memBase memLen' memCap R mem'

theorem WasmPost.mono {hasMem : Bool} {vmCtx memBase l₁ l₂ memCap f₁ f₂ : BitVec 64}
    (hleLen : l₁.toNat ≤ l₂.toNat) (hleFuel : f₁.toNat ≤ f₂.toNat)
    {retTys : List WValTy} {R : Mem 64 → Prop} {ys mem'}
    (h : WasmPost hasMem vmCtx memBase l₂ memCap f₁ retTys R ys mem') :
    WasmPost hasMem vmCtx memBase l₁ memCap f₂ retTys R ys mem' :=
  let ⟨m', hm', hinv⟩ := h.2.2
  ⟨h.1, Nat.le_trans h.2.1 hleFuel, m', Nat.le_trans hleLen hm', hinv⟩

/-- Function-level sandbox specification at recursion bound `i` (fuel cap). -/
@[expose] def WasmFnSpec (hasMem : Bool) (ft : WFuncTy) (i : Nat) :
    Spec (wasmAbiParams ft) (wasmAbiResults ft) :=
  fun xs mem Q _ =>
    xs.2.1.toNat ≤ i ∧
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv hasMem xs.1 memBase memLen memCap R mem ∧
      ∀ ys mem', WasmPost hasMem xs.1 memBase memLen memCap xs.2.1 ft.results R ys mem' → Q ys mem'

/-- Parameterized sandbox environment mapping each lowered Wasm function at fuel bound `i` to
`WasmFnSpec`. -/
@[expose] def WasmSandboxEnv (m : WModule) (i : Nat) : Env :=
  fun f as bs xs mem Q X =>
    ∃ fn ∈ m.funcs,
      ∃ (ha : as = wasmAbiParams ((m.types[fn.typeIdx]?).getD {}))
        (hb : bs = wasmAbiResults ((m.types[fn.typeIdx]?).getD {})),
        f = fn.name ∧
        WasmFnSpec m.memory.isSome ((m.types[fn.typeIdx]?).getD {}) i
          (ha ▸ xs) mem (hb ▸ Q) X

/-- Existential fuel-quantified sandbox environment for acyclic `ModuleOk` modules. -/
@[expose] def WasmSandboxEnvAny (m : WModule) : Env :=
  fun f as bs xs mem Q X => ∃ i, WasmSandboxEnv m i f as bs xs mem Q X

/-- Auxiliary state separation frame (`hasAux = true` isolates `[vmCtx + 24] ↦ auxBase`
and `region auxBase auxBytes`, empty when `hasAux = false`). -/
@[expose, reducible] def wasmStateFrame (hasAux : Bool) (vmCtx auxBase : BitVec 64)
    (auxBytes : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if hasAux then cell64 (vmCtx + 24#64) auxBase ⋆ region auxBase auxBytes ⋆ R else R

/-- Full host-guest separation invariant covering both linear memory (`hasMem`) and isolated
auxiliary state (`hasAux`). Reduces to `WasmMemInv` when `hasAux = false`. -/
@[expose, reducible] def WasmStateMemInv (hasMem hasAux : Bool)
    (vmCtx memBase memLen memCap auxBase : BitVec 64) (auxBytes : Nat)
    (R : Mem 64 → Prop) (mem : Mem 64) : Prop :=
  WasmMemInv hasMem vmCtx memBase memLen memCap
    (wasmStateFrame hasAux vmCtx auxBase auxBytes R) mem

/-- Full sandbox postcondition tracking both linear memory growth and host frame `R` outside
`(vmCtx, memBase, memCap, auxBase, auxBytes)`. Reduces to `WasmPost` when `hasAux = false`. -/
@[expose, reducible] def WasmStatePost (hasMem hasAux : Bool)
    (vmCtx memBase memLen memCap auxBase fuel : BitVec 64) (auxBytes : Nat)
    (retTys : List WValTy) (R : Mem 64 → Prop) : Post (wasmRetSig retTys) :=
  WasmPost hasMem vmCtx memBase memLen memCap fuel retTys
    (wasmStateFrame hasAux vmCtx auxBase auxBytes R)

/-- Function-level sandbox specification at fuel bound `i` covering linear memory and isolated
auxiliary state. -/
@[expose] def WasmStateFnSpec (hasMem hasAux : Bool) (auxBytes : Nat)
    (ft : WFuncTy) (i : Nat) : Spec (wasmAbiParams ft) (wasmAbiResults ft) :=
  fun xs mem Q _ =>
    xs.2.1.toNat ≤ i ∧
    ∃ (memBase memLen memCap auxBase : BitVec 64) (R : Mem 64 → Prop),
      WasmStateMemInv hasMem hasAux xs.1 memBase memLen memCap auxBase auxBytes R mem ∧
      ∀ ys mem',
        WasmStatePost hasMem hasAux xs.1 memBase memLen memCap auxBase xs.2.1 auxBytes
          ft.results R ys mem' → Q ys mem'

theorem WasmStateFnSpec_false_iff {hasMem : Bool} {ft : WFuncTy} {i : Nat}
    {xs : Tup Val (wasmAbiParams ft)} {mem : Mem 64} {Q : Post (wasmAbiResults ft)} {X : XPost} :
    WasmStateFnSpec hasMem false 0 ft i xs mem Q X ↔ WasmFnSpec hasMem ft i xs mem Q X :=
  ⟨fun ⟨hf, mb, ml, mc, _, R, hm, hp⟩ => ⟨hf, mb, ml, mc, R, hm, hp⟩,
   fun ⟨hf, mb, ml, mc, R, hm, hp⟩ => ⟨hf, mb, ml, mc, 0#64, R, hm, hp⟩⟩

/-- Parameterized state sandbox environment mapping each lowered Wasm function at fuel bound `i`
to `WasmStateFnSpec`. -/
@[expose] def WasmSandboxStateEnv (m : WModule) (i : Nat) : Env :=
  fun f as bs xs mem Q X =>
    ∃ fn ∈ m.funcs,
      ∃ (ha : as = wasmAbiParams ((m.types[fn.typeIdx]?).getD {}))
        (hb : bs = wasmAbiResults ((m.types[fn.typeIdx]?).getD {})),
        f = fn.name ∧
        WasmStateFnSpec m.memory.isSome (decide (0 < m.auxBytes)) m.auxBytes
          ((m.types[fn.typeIdx]?).getD {}) i (ha ▸ xs) mem (hb ▸ Q) X

/-- Existential fuel-quantified state sandbox environment for acyclic `ModuleOk` modules. -/
@[expose] def WasmSandboxStateEnvAny (m : WModule) : Env :=
  fun f as bs xs mem Q X => ∃ i, WasmSandboxStateEnv m i f as bs xs mem Q X

/-- Lexicographic `(depth, fuel)` wrapper around `WasmSandboxEnv` (for `auxBytes = 0`). -/
@[expose] def WasmSandboxLexEnv (m : WModule) (i : Nat × Nat) : Env :=
  WasmSandboxEnv m i.2

/-- Lexicographic `(depth, fuel)` wrapper around `WasmSandboxStateEnv` (general `auxBytes`). -/
@[expose] def WasmSandboxStateLexEnv (m : WModule) (i : Nat × Nat) : Env :=
  WasmSandboxStateEnv m i.2

/-- Rank-bounded lexicographic environment for `strict = true` acyclic stack-frame linking:
requires `rank fn.name ≤ i.1` and `fuel ≤ i.2`. -/
@[expose] def WasmDepthLexEnv (rank : Sym → Nat) (m : WModule) (i : Nat × Nat) : Env :=
  fun f as bs xs mem Q X =>
    rank f ≤ i.1 ∧ WasmSandboxEnv m i.2 f as bs xs mem Q X

/-- State-general rank-bounded lexicographic environment for `strict = true` acyclic stack
linking. -/
@[expose] def WasmStateDepthLexEnv (rank : Sym → Nat) (m : WModule) (i : Nat × Nat) : Env :=
  fun f as bs xs mem Q X =>
    rank f ≤ i.1 ∧ WasmSandboxStateEnv m i.2 f as bs xs mem Q X

/-- Auxiliary `WasmMemWidth` corresponding to `WValTy` (`i32 ↦ w32`, `i64 ↦ w64`). -/
@[expose, reducible] def WValTy.memWidth : WValTy → WMemWidth
  | .i32 => .w32
  | .i64 => .w64

end LeanQbe.T.Wasm
