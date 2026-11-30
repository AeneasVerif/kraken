module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
public import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.Examples.Vibesat.Proof.XorF2

/-!
# Vibesat GF(2) XOR Soundness & Wasm Pilot (`LeanQbe/Claims/Core/VibesatGf2.lean`)

## Plain-English Claim
1. `unsat_of_xorVars_nil` and `xorPackedRowSound_xor`: Bitwise XOR of two sound packed 64-bit GF(2)
   parity rows yields another sound packed row with respect to CNF `F`, and deriving an empty XOR
   row with parity `true` (`0 = 1` over GF(2)) witnesses `F.Unsat`.
2. `valid_wasm_semScc`: The decoded, normalized, and lowered valid XorGauss Wasm guest satisfies
   SFI sandbox safety (`Env.le (Env.restrict (WasmSandboxEnv wm i) ...) (Env.semScc mod Γext)`).
3. `host_wf`: Every function in `vibesatHostModule` satisfies `Fn.Wf`.

## Trusted Definitions (TCB)
* `CNF`, `CNF.Unsat`, `XorVarsSound`, `XorPackedRowSound`, `rowU64` (`Vibesat.Ref.XorF2`,
  restated inline in `section KeyDefinitions` below via kernel-checked equivalences).
* `WModule`, `WasmSandboxEnv`, `validLoweredRes`, `Env.semScc`, `Env.le`, `Env.restrict`
  (`Vibesat.Wasm.GuestBytes`, `LinkLfp`, `Module`, restated inline below).
* `vibesatHostModule`, `Fn.Wf` (`Vibesat.Src.Full`, `LeanQbe.T.Wf`).

## Explicit Non-Claims / Known Gaps (at `d0ed72e5`)
* **C0 host WP refinement & `LinkedCert`s are WIP**: Host solver (`vibesatHostModule`) functional
  WP correctness, end-to-end equivalence between the Wasm XorGauss guest and `XorPackedRowSound`,
  and compiled x86-64/AArch64 `LinkedCert`s remain in progress and are NOT claimed here.
* **Wasm SFI safety != functional Wasm conformance**: `valid_wasm_semScc` proves SFI memory
  isolation (`WasmSandboxEnv`), not that the Wasm guest implements Gaussian elimination.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.VibesatGf2

open Std.Sat
open Kraken
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Src.Full

public section

section KeyDefinitions

/-- Sparse GF(2) equation soundness: every satisfying assignment `α` of `F` gives XOR parity
`vs.foldl (fun acc v => acc != α v) false = rhs`. -/
theorem XorVarsSound_def (F : CNF Nat) (vs : List Nat) (rhs : Bool) :
    XorVarsSound F vs rhs ↔
      ∀ α : Nat → Bool, F.Sat α → vs.foldl (fun acc v => acc != α v) false = rhs := Iff.rfl

/-- Logical `64`-bit row word decoded from two `u32` words `(lo, hi)` at `scr[rbase + 2 * w]`. -/
theorem rowU64_def (scr : List (BitVec 32)) (rbase w : Nat) :
    rowU64 scr rbase w =
      ((scr[rbase + 2 * w]?.getD 0#32).setWidth 64 |||
        (((scr[rbase + 2 * w + 1]?.getD 0#32).setWidth 64) <<< 32)) := rfl

/-- Column bit `c` in packed `64`-bit words starting at `scr[rbase ..]`. -/
theorem rowBit_def (scr : List (BitVec 32)) (rbase c : Nat) :
    rowBit scr rbase c = (rowU64 scr rbase (c / 64)).getLsbD (c % 64) := rfl

/-- Packed GF(2) row soundness: every satisfying assignment `α` of `F` evaluates the XOR of active
column variables (`0 ..< ncols` via `c2v`) equal to the RHS bit at column `ncols`. -/
theorem XorPackedRowSound_def (F : CNF Nat) (c2v scr : List (BitVec 32)) (rbase ncols : Nat) :
    XorPackedRowSound F c2v scr rbase ncols ↔
      ∀ α : Nat → Bool, F.Sat α →
        (((List.range ncols).foldl (fun acc c =>
            if rowBit scr rbase c then acc != α (c2v[c]?.getD 0#32).toNat else acc) false) !=
          rowBit scr rbase ncols) = false := Iff.rfl

/-- Host-guest Wasm separation invariant (`WasmMemInv`): separates VM context `[memBase, memLen,
memCap]` and `region memBase memCap.toNat` from host frame `R` when `hasMem = true`. -/
theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      (if hasMem then
        memLen.toNat ≤ memCap.toNat ∧
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
           cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem) := Iff.rfl

/-- Wasm sandbox postcondition (`WasmPost`): status in `{0#32, 1#32, 2#32}`, fuel ≤ entry fuel,
monotone `memLen ≤ memLen'`, and preserved `WasmMemInv`. -/
theorem WasmPost_def (hasMem : Bool) (vmCtx memBase memLen memCap fuel : BitVec 64)
    (retTys : List WValTy) (R : Mem 64 → Prop)
    (ys : Tup Val (wasmRetSig retTys)) (mem' : Mem 64) :
    WasmPost hasMem vmCtx memBase memLen memCap fuel retTys R ys mem' ↔
      ((ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) ∧
       ys.2.1.toNat ≤ fuel.toNat ∧
       ∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
         WasmMemInv hasMem vmCtx memBase memLen' memCap R mem') := Iff.rfl

/-- Fuel-bounded Wasm sandbox environment `WasmSandboxEnv m i`: maps each `fn ∈ m.funcs` to
`WasmFnSpec` (fuel `≤ i`, entry `WasmMemInv`, `WasmPost → Q`, no escaping traps). -/
theorem WasmSandboxEnv_def (m : WModule) (i : Nat) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (mem : Mem 64) (Q : Post bs) (X : XPost) :
    WasmSandboxEnv m i f as bs xs mem Q X ↔
      ∃ fn ∈ m.funcs,
        ∃ (ha : as = wasmAbiParams ((m.types[fn.typeIdx]?).getD {}))
          (hb : bs = wasmAbiResults ((m.types[fn.typeIdx]?).getD {})),
          f = fn.name ∧
          (ha ▸ xs).2.1.toNat ≤ i ∧
          ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
            WasmMemInv m.memory.isSome (ha ▸ xs).1 memBase memLen memCap R mem ∧
            ∀ ys mem',
              WasmPost m.memory.isSome (ha ▸ xs).1 memBase memLen memCap (ha ▸ xs).2.1
                ((m.types[fn.typeIdx]?).getD {}).results R ys mem' →
              (hb ▸ Q) ys mem' := Iff.rfl

/-- Pointwise contract refinement `Env.le Γ₁ Γ₂`: every valid call in `Γ₁` is valid in `Γ₂`. -/
theorem Env.le_def (Γ₁ Γ₂ : Env) :
    Env.le Γ₁ Γ₂ ↔ ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X := Iff.rfl

/-- Signature restriction `Env.restrict Γ allowed`: filters `Γ` to `(f, as, bs) ∈ allowed`. -/
theorem Env.restrict_def (Γ : Env) (allowed : List SigEntry) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.restrict Γ allowed f as bs xs m Q X ↔
      ((f, as, bs) ∈ allowed ∧ Γ f as bs xs m Q X) := Iff.rfl

/-- Unfolded fixed-point equation for `Env.semScc`: least fixed point of `Env.sccOp M Γext`
running `Func.wp` over internal calls in `Env.semScc M Γext` and externs in `Γext`. -/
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

/-- PHOAS parametricity well-formedness: two instantiations of `fn.body` on related arguments
remain `Wf`-related. -/
theorem Fn.Wf_def (fn : Fn) :
    fn.Wf ↔
      ∀ (V₁ V₂ : Ty → Type) (L₁ L₂ : List Ty → Type)
        (xs₁ : Tup V₁ fn.as) (xs₂ : Tup V₂ fn.as),
        _root_.LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : Ctx L₁ L₂)
          (fn.body V₁ L₁ xs₁) (fn.body V₂ L₂ xs₂) := Iff.rfl

end KeyDefinitions

/-- An empty GF(2) XOR parity constraint (`0 = 1`) proves `F.Unsat` (`XorVarsSound_def`). -/
theorem unsat_of_xorVars_nil {F : CNF Nat} (h : XorVarsSound F [] true) : F.Unsat :=
  LeanQbe.T.Examples.Vibesat.Ref.unsat_of_xorVars_nil h

/-- Bitwise XOR of two sound packed GF(2) rows preserves `XorPackedRowSound`
(see `XorPackedRowSound_def` and `rowU64_def` above). -/
theorem xorPackedRowSound_xor {F : CNF Nat} {c2v scr1 scr2 scr' : List (BitVec 32)}
    {b1 b2 b' ncols words64 : Nat} (hw : words64 = (ncols + 64) / 64)
    (h1 : XorPackedRowSound F c2v scr1 b1 ncols)
    (h2 : XorPackedRowSound F c2v scr2 b2 ncols)
    (hxor : ∀ w < words64, rowU64 scr' b' w = rowU64 scr1 b1 w ^^^ rowU64 scr2 b2 w) :
    XorPackedRowSound F c2v scr' b' ncols :=
  LeanQbe.T.Examples.Vibesat.Ref.xorPackedRowSound_xor hw h1 h2 hxor

/-- Decoded/lowered valid XorGauss Wasm guest satisfies `Env.semScc` SFI containment
(see `WasmSandboxEnv_def`, `Env.le_def`, `Env.restrict_def`, and `Env.semScc_fix` above). -/
theorem valid_wasm_semScc {wm : WModule} {mod : Module}
    (h : validLoweredRes = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  valid_decodeNormalizeAndLowerWasm_semScc h Γext

/-- Structural `Fn.Wf` (`Fn.Wf_def`) for every function in `vibesatHostModule`. -/
theorem host_wf : ∀ f ∈ vibesatHostModule.fns, f.Wf :=
  vibesatHostModule_wf

end

#print axioms LeanQbe.Claims.Core.VibesatGf2.unsat_of_xorVars_nil
#print axioms LeanQbe.Claims.Core.VibesatGf2.xorPackedRowSound_xor
#print axioms LeanQbe.Claims.Core.VibesatGf2.valid_wasm_semScc
#print axioms LeanQbe.Claims.Core.VibesatGf2.host_wf

end LeanQbe.Claims.Core.VibesatGf2
