/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

/-!
# Vibesat GF(2) XOR, `VXG1` Verifier & Wasm SFI Definitions (`Core/VibesatGf2Defs.lean`)

Restated `KeyDefinitions` for `LeanQbe/Claims/Core/VibesatGf2.lean`: `XorVarsSound`,
`xorMaskClause`, `parityMask`, `vibesatVerifyVxg1Spec`, `WasmMemInv`, `WasmPost`, `WasmSandboxEnv`,
`Env.le`, `Env.restrict`, `Env.semScc`, `Fn.Wf`, and `ModuleOk` (`<= std3` axioms).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.VibesatGf2Defs

open Std.Sat Kraken
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Wasm LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

public section

section KeyDefinitions

/-- Sparse GF(2) equation soundness: every satisfying assignment `α` of `F` gives XOR parity
`vs.foldl (fun acc v => acc != α v) false = rhs`. -/
theorem XorVarsSound_def (F : CNF Nat) (vs : List Nat) (rhs : Bool) :
    XorVarsSound F vs rhs ↔
      ∀ α : Nat → Bool, F.Sat α → vs.foldl (fun acc v => acc != α v) false = rhs := Iff.rfl

/-- Polarity bit-mask clause over `vs`: falsified by the assignment matching `mask`'s lower bits.
-/
theorem xorMaskClause_def (vs : List Nat) (mask : Nat) :
    xorMaskClause vs mask =
      (List.range vs.length).map fun i => mkLit (vs[i]?.getD 0) (!((mask >>> i) % 2 == 1)) := rfl

/-- Canonical `u32` truth-table parity mask for `k ∈ 3..5` and forbidden parity `p`. -/
theorem parityMask_def (k : Nat) (p : Bool) :
    parityMask k p =
      if k = 3 then if p then 0x96#32 else 0x69#32
      else if k = 4 then if p then 0x6996#32 else 0x9669#32
      else if k = 5 then if p then 0x96696996#32 else 0x69969669#32
      else 0#32 := rfl

/-- Phase-3 `VXG1` witness verifier contract (`res = 0` rejects with frame preserved; `res = 2`
certifies `Unsat`; `res ≠ 0` certifies `CommitStepTableOk` when `nSteps ≠ 0`). -/
theorem vibesatVerifyVxg1Spec_def
    (hp memBase memBytes outOff : BitVec 64) (outLen : BitVec 32)
    (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost) :
    vibesatVerifyVxg1Spec (hp, memBase, memBytes, outOff, outLen, ()) m Q X ↔
      ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
        (vs : ArrVals) (memCap : BitVec 64) (R : Mem 64 → Prop),
        XgHdrInv F0 F_cur hp h ext vs ∧
        memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧ outOff.toNat < 2 ^ 32 ∧
        (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m ∧
        ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
          (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
          (res = 0#32 → (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m') →
          (res ≠ 0#32 →
            ∃ wmem : List UInt8,
              wmem.length = memCap.toNat ∧
              (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
              (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
              (nSteps.toNat = 0 ∨
                ∃ off : Nat,
                  stepOffAddr = memBase + BitVec.ofNat 64 off ∧
                  CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur h.cur_vars.toNat)) →
          Q (res, stepOffAddr, nSteps, ()) m' := Iff.rfl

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

end

/-- info: 'LeanQbe.Claims.Core.VibesatGf2Defs.XorVarsSound_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2Defs.XorVarsSound_def
/-- info: 'LeanQbe.Claims.Core.VibesatGf2Defs.WasmSandboxEnv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2Defs.WasmSandboxEnv_def
/-- info: 'LeanQbe.Claims.Core.VibesatGf2Defs.ModuleOk_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2Defs.ModuleOk_def

end LeanQbe.Claims.Core.VibesatGf2Defs
