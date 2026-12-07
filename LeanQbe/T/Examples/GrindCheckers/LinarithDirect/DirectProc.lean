/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.GuestBytes
public import LeanQbe.T.Examples.GrindCheckers.WasmHost.WasmElab
public import LeanQbe.T.Examples.GrindCheckers.WasmHost.HostCompose
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
meta import LeanQbe.T.Examples.GrindCheckers.WasmHost.WasmElab

/-!
# `GrindCheckers.LinarithDirect.DirectProc`: Self-Certifying `LFK1-Direct` Solver (`<= std3`)

Plugs the freestanding C++20 acyclic Dual-Simplex Wasm32 guest (`simplexWMod`) and the already
verified `LFK1` Farkas checker (`lfkModule`, `lfkModule_ok`) into the generic reusable
`GrindWasmHost` TOCTOU wrapper (`HostCompose`) with **0 solver WP proof LOC**!

Exports (arch-free, `<= std3`, `0` sorry, `0` unsafe):
1. `simplexWMod` (+ kernel-checked `simplexWMod_valid`, `simplexWMod_acyclic`).
2. `lfkDirectMod`, `lfkDirectUnit`, `lfkDirectInterpReal` (114-fn acyclic module: 96 Wasm guest
   fns + 17 `lfkModule` fns + 1 TOCTOU host wrapper, `0` externs).
3. `lfkDirectProc` (zero-copyback `NativeProc` for `LeanQbeNative` W^X JIT) and
   `lfkDirectCanon3Proc` (`canon3BufAbi`).
4. `lfkDirectVerified6` (`SlotAlloc` + `Fuse` + `Pack64` + `LimbKernel` `FastInterp` bundle).
5. Top-level soundness theorems `lfk_direct_unsat_sound` and `lfk_direct_fastinterp_sound`
   bridging directly to `Init.Grind.Ordered.Linarith` (`hypsHoldK ctx prob.n → False`) with
   **ZERO certificate input from Lean**!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.LinarithDirect

open Lean.Grind Lean.Grind.Linarith
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost

public section

/-! ## 1. Materialized Concrete `WModule` (`<= std3`, Zero Runtime Decode Hypotheses) -/

materialize_wasm_mod! simplexWMod simplexWNormCfg simplexWasmBytes

/-! ## 2. `GrindWasmHyps` Instantiation (`0` Solver WP LOC!) -/

/-- Byte-level `LFK1` UNSAT proposition carried by the TOCTOU wrapper. -/
@[expose] public def LfkDirectProp (pb : List UInt8) : Prop :=
  ∃ pws : List (BitVec 64), bytes64 pws = pb ∧ LfkUnsatWitness pws

private theorem lfkDirect_disjGC :
    ∀ s ∈ lfkModule.fns.map Fn.name, s ∉ simplexWMod.funcs.map WFunc.name := by
  decide

private theorem lfkDirect_entryNotG :
    "lfk_direct_check_bytes" ∉ simplexWMod.funcs.map WFunc.name := by
  decide

private theorem lfkDirect_entryNotC :
    "lfk_direct_check_bytes" ∉ lfkModule.fns.map Fn.name := by
  decide

/-- Full `GrindWasmHyps` bundle composing `simplexWMod` + `lfkModule` behind `GrindWasmHost`. -/
public theorem lfkDirectHyps :
    GrindWasmHyps simplexWMod lfkModule lfkEnv
      "lfk_direct_check_bytes" "simplex_wasm_solve" "lfk_check_bytes" LfkDirectProp where
  hv := simplexWMod_valid
  haux := rfl
  hacyc := simplexWMod_acyclic
  hmem := rfl
  guestFn := ⟨simplexWMod_fn_95, by simp [simplexWMod], rfl, rfl⟩
  hChkOk := lfkModule_ok
  hChkExt := rfl
  hChkExits := rfl
  hChkSig := by simp [lfkModule, lfkFns, lfkCore_fns, lfk_check_bytes, Fn.sig]
  hChkRef := fun _ _ _ _ h => h
  hDisjGC := lfkDirect_disjGC
  hEntryNotG := lfkDirect_entryNotG
  hEntryNotC := lfkDirect_entryNotC
  hEG := by decide
  hEC := by decide
  hGC := by decide

/-! ## 3. Self-Contained `LFK1-Direct` Module, `QbeUnit`, `NativeProc` & `FastInterp` -/

/-- Self-contained 3-way linked `LFK1-Direct` QBE module (`0` externs, acyclic). -/
@[expose] public def lfkDirectMod : Module :=
  grindWasmLinkedMod simplexWMod lfkModule
    "lfk_direct_check_bytes" "simplex_wasm_solve" "lfk_check_bytes"

/-- Verified self-contained `QbeUnit` for `LFK1-Direct`. -/
@[expose] public def lfkDirectUnit : QbeUnit :=
  grindWasmUnit lfkDirectHyps

/-- Certified interpreter realization of `lfkDirectUnit`. -/
@[expose, interp_realization] public def lfkDirectInterpReal :
    InterpRealization lfkDirectUnit :=
  grindWasmInterpReal lfkDirectHyps

/-- Byte-level UNSAT postcondition for `lfk_direct_check_bytes`. -/
@[expose] public def lfkDirectPost : NativePost :=
  grindWasmPost LfkDirectProp

/-- Zero-copyback `NativeProc` for `lfk_direct_check_bytes` (for `LeanQbeNative` W^X JIT). -/
@[expose] public def lfkDirectProc (workLen : Nat) : NativeProc :=
  grindWasmProc lfkDirectHyps workLen

/-- `canon3BufAbi` `NativeProc` for `lfk_direct_check_bytes`. -/
@[expose] public def lfkDirectCanon3Proc (workLen : Nat) : NativeProc :=
  grindWasmCanon3Proc lfkDirectHyps workLen

/-- Slot-allocated + superinstruction-fused `FastInterp` `Verified6` bundle (`<= std3`). -/
@[expose] public def lfkDirectVerified6 {P : Prog}
    (hc : FastInterp.compile lfkDirectMod = .ok P) : Verified6 :=
  grindWasmVerified6 lfkDirectHyps hc

/-- Recommended scratch buffer size (in bytes) for `lfk_direct_check_bytes`:
reserves Wasm sandbox linear memory (stack + problem + cert + Dual-Simplex tableau & BigRat
heap) plus `lfkWorkBytes` for the verified `LFK1` checker. -/
@[expose] public def lfkDirectWorkBytes (nVars : Nat) (maxLimbs : Nat := 1) : Nat :=
  let chkNeed := 4 * lfkWorkBytes nVars maxLimbs
  let wasmNeed := 262176 + 192 * nVars * nVars
  max 262176 (max chkNeed wasmNeed)

/-! ## 4. Top-Level Kernel Soundness Theorems Bridging Directly to `Init.Grind.Ordered.Linarith` -/

private theorem lfkDirectProp_unsat_sound {prob : SizedBytes}
    (hp : LfkDirectProp prob.toList)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  obtain ⟨pws, hbytes, nVars, hyps, ws, endOff, hp2, hdec, hlen, hvars, hnn, hst, hzero⟩ := hp
  rw [hypsHoldK_sized_eq ctx prob pws hbytes hp2 hdec] at hhyps
  exact farkas_unsat_sound ctx nVars hyps ws hlen hvars hnn hst hzero hhyps

/-- **Top-level `LFK1-Direct` `NativeProc` / `LeanQbeNative` W^X JIT soundness (`<= std3`)**:
Takes ONLY `(prob, aux)` (NO certificate from Lean!). If `lfk_direct_check_bytes` returns `1#64`,
then `hypsHoldK ctx prob.n → False` in every ordered `IntModule`. -/
public theorem lfk_direct_unsat_sound {prob aux : SizedBytes} {rc : BitVec 64}
    {outs : NativeOutputs}
    (hpost : lfkDirectPost (sizedInputs #[prob, aux]) ⟨rc, outs⟩)
    (hrc : rc = 1#64)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  have hp := hpost hrc (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hp
  exact lfkDirectProp_unsat_sound hp ctx hhyps

/-- **Top-level `LFK1-Direct` `FastInterp` (`Pack64` + `LimbKernel`) soundness (`<= std3`)**:
Directly connects `runFastInterpPackedRc (lfkDirectVerified6 hc) ... = 1` on `(prob, aux)`
(ZERO certificate from Lean, ZERO Lean Meta solver time!) to `False` via `hypsHoldK`. -/
public theorem lfk_direct_fastinterp_sound {P : Prog}
    (hc : FastInterp.compile lfkDirectMod = .ok P)
    (pp : PackedProg := (lfkDirectVerified6 hc).pack64)
    (prob aux : SizedBytes) (workLen : Nat)
    (hPre : GrindWasmFiPre prob.toList aux.toList workLen)
    (hFit : (ByteArray.mk prob.toList.toArray).size +
      (ByteArray.mk aux.toList.toArray).size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (lfkDirectVerified6 hc) pp
      ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ workLen hPre hFit = 1)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  have hp := grindWasm_fastinterp_rc_sound lfkDirectHyps hc pp
    ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ workLen hPre hFit h1
  exact lfkDirectProp_unsat_sound (by simpa using hp) ctx hhyps

end

end LeanQbe.T.Examples.GrindCheckers.LinarithDirect
