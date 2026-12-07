/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Wasm.Safety
public import LeanQbe.T.Examples.Arisca.WasmFull.Spec
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_bytes_hybrid
import LeanQbe.T.Examples.Cec.Proofs.HybFull

/-!
# CEC v2 Hybrid Miter, Wasm SFI & Module Definitions (`LeanQbe/Claims/Core/CecHybridDefs.lean`)

Restated `KeyDefinitions` for `LeanQbe/Claims/Core/CecHybrid.lean`: `MiterEquiv`, `MiterNonEquiv`,
`CecProb.toMiter`, `bytesMem`, `WasmMemInv`, `WasmPost`, `wasmSolveAigSpec`, `cecWasmMem`,
`cecHybDescMem`, `Env.Has`, `ModuleOk`, and `Env.semScc` (`<= std3` axioms).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.CecHybridDefs

open Kraken
open Std.ExtHashMap (emp)
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge

public section

section KeyDefinitions

/-- Combinational equivalence of a dual-output AIG miter: under every primary-input assignment `ρ`,
every output pair `(lhs, rhs)` in `m.outs` evaluates identically in `m.orig`. -/
theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m ↔
      ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2 :=
  Iff.rfl

/-- Combinational non-equivalence: existence of a primary-input assignment distinguishing some
output pair in `m.outs`. -/
theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m ↔
      ∃ ρ : Nat → Bool, ∃ p ∈ m.outs, m.orig.evalLit ρ p.1 ≠ m.orig.evalLit ρ p.2 :=
  Iff.rfl

/-- Projection of a parsed `CEC2` problem `CecProb` to its `CecMiter` target. -/
theorem CecProb.toMiter_def (p : CecProb) :
    p.toMiter = ⟨p.orig, p.outs⟩ :=
  rfl

/-- Separation-logic byte-slice predicate `bytesMem ptr bs` (`array (t := i8)`). -/
theorem bytesMem_def (ptr : BitVec 64) (bs : List UInt8) :
    bytesMem ptr bs = array (t := i8) ptr (bs.map UInt8.toBitVec) :=
  rfl

/-- Host-guest Wasm separation invariant (`WasmMemInv`): separates VM context
`[memBase, memLen, memCap]` and `region memBase memCap.toNat` from host frame `R`. -/
theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      (if hasMem then
        memLen.toNat ≤ memCap.toNat ∧
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
           cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem) :=
  Iff.rfl

/-- Wasm sandbox postcondition (`WasmPost`): status in `{0#32, 1#32, 2#32}`, fuel ≤ entry fuel,
monotone `memLen ≤ memLen'`, and preserved `WasmMemInv`. -/
theorem WasmPost_def (hasMem : Bool) (vmCtx memBase memLen memCap fuel : BitVec 64)
    (retTys : List WValTy) (R : Mem 64 → Prop)
    (ys : Tup Val (wasmRetSig retTys)) (mem' : Mem 64) :
    WasmPost hasMem vmCtx memBase memLen memCap fuel retTys R ys mem' ↔
      ((ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) ∧
       ys.2.1.toNat ≤ fuel.toNat ∧
       ∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
         WasmMemInv hasMem vmCtx memBase memLen' memCap R mem') :=
  Iff.rfl

/-- External Wasm guest SFI contract `wasmSolveAigSpec` for `arisca_wasm_solve_aig`. -/
theorem wasmSolveAigSpec_def (vmCtx fuel : BitVec 64) (a2 a3 a4 : BitVec 32)
    (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost) :
    wasmSolveAigSpec (vmCtx, fuel, a2, a3, a4, ()) m Q X ↔
      ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
        WasmMemInv true vmCtx memBase memLen memCap R m ∧
        ∀ ys m', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m' :=
  Iff.rfl

/-- Certificate-opaque Wasm sandbox linear-memory ownership at `vmCtx`. -/
theorem cecWasmMem_def (vmCtx memBase memCap : BitVec 64) (m : Mem 64) :
    cecWasmMem vmCtx memBase memCap m ↔
      ∃ memLen : BitVec 64, WasmMemInv true vmCtx memBase memLen memCap emp m :=
  Iff.rfl

/-- Separation-logic footprint of the `48`-byte `CecHybDesc` struct (`6 × cell64`). -/
theorem cecHybDescMem_def (hdPtr : BitVec 64) (d : CecHybDescState) :
    cecHybDescMem hdPtr d =
      (cell64 hdPtr d.work_ptr ⋆
       cell64 (hdPtr + 8#64) d.work_cap ⋆
       cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆
       cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
       cell64 (hdPtr + 32#64) d.wasm_fuel ⋆
       cell64 (hdPtr + 40#64) d.reserved) :=
  rfl

/-- Environment capability `Γ.Has f S`: `Γ` honors contract `S` at symbol `f`. -/
theorem Env.Has_def (Γ : Env) (f : Sym) {as bs : List Ty} (S : Spec as bs) :
    Γ.Has f S ↔ ∀ xs m Q X, S xs m Q X → Γ f as bs xs m Q X :=
  Iff.rfl

/-- Acyclic module soundness `ModuleOk Γ M`: unique names, and every function is `Wf`, calls only
earlier functions or declared externs (`M.exits` for exits), and satisfies `Γ → Func.wp`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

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

end KeyDefinitions

end

/-- info: 'LeanQbe.Claims.Core.CecHybridDefs.MiterEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybridDefs.MiterEquiv_def
/-- info: 'LeanQbe.Claims.Core.CecHybridDefs.wasmSolveAigSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybridDefs.wasmSolveAigSpec_def
/-- info: 'LeanQbe.Claims.Core.CecHybridDefs.Env.semScc_fix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybridDefs.Env.semScc_fix

end LeanQbe.Claims.Core.CecHybridDefs
