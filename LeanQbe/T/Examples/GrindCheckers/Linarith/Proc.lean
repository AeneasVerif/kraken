/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofs
public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProofs
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# `GrindCheckers.Linarith.Proc`: Arch-Free Verified Procedures & Soundness (`<= std3`)

Packages BOTH verified C0 modules as arch-free `QbeUnit`s + `NativeProc`s compatible with
BOTH `FastInterp` (`Pack64` + `LimbKernel` via `NativeAbi.buf2Work`) AND `LeanQbeNative` W^X JIT
(zero-copyback `lfkAbi`/`orderAbi` + `LeanQbe.Attest.runExec`):

1. **`lfkUnit` / `lfkProc`**:
   - Verified `LFK1` Farkas checker (`i64`/`i128` fast path + `LcnfC0BigNum` fallback).
   - `lfk_unsat_sound`: if `lfk_check_bytes` returns `1#64` on `prob` (denoted once linearly via
     `hypsHoldK ctx prob.n`) and opaque `cert` (`O(1)` sentinel), then `False` follows in every
     `[IntModule α] [LE α] [LT α] [LawfulOrderLT α] [IsPreorder α] [OrderedAdd α]`.
2. **`orderUnit` / `orderProc`**:
   - Verified direct C0 Bellman-Ford difference-logic negative-cycle solver (`ORD1`, no cert).
   - `order_neg_cycle_sound`: if `order_check_unsat_bytes` returns `1#64` on `prob` (denoted once
     linearly via `orderHypsHoldK ctx prob.n`), then `False` follows in every
     `[LE α] [LT α] [LawfulOrderLT α] [IsPreorder α] [Ring α] [OrderedRing α]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.GrindCheckers.Common
open Lean.Grind Lean.Grind.Linarith

/-! ## 1. Verified `QbeUnit`s & Interpreter Realizations -/

/-- Verified self-contained QBE unit for `LFK1` (`7` `LcnfC0BigNum` fns + `10` `lfk_*` fns). -/
@[expose] public def lfkUnit : QbeUnit := ⟨lfkModule, lfkEnv, lfkModule_ok⟩

/-- Certified interpreter realization of `lfkUnit`. -/
@[expose, interp_realization] public def lfkInterpReal : InterpRealization lfkUnit :=
  InterpRealization.ofUnit lfkUnit rfl

/-- Verified self-contained QBE unit for `ORD1` direct Bellman-Ford negative-cycle detection. -/
@[expose] public def orderUnit : QbeUnit := ⟨ordC0_module, orderEnv, orderModule_ok⟩

/-- Certified interpreter realization of `orderUnit`. -/
@[expose, interp_realization] public def orderInterpReal : InterpRealization orderUnit :=
  InterpRealization.ofUnit orderUnit rfl

/-! ## 2. ABIs, Domains & Postconditions -/

/-- Zero-copyback 6-argument ABI for `lfk_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
@[expose] public def lfkAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.buf2Work workLen

/-- Length-only arena domain for `lfkAbi`. -/
@[expose] public def lfkDom (workLen : Nat) : NativeDom :=
  nativeArenaDom (lfkAbi workLen) maxNativeArenaBytes

/-- Byte-level UNSAT postcondition for `lfk_check_bytes`. -/
@[expose] public def lfkPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → (h : 0 < ins.size) →
    ∃ pws : List (BitVec 64), bytes64 pws = ins[0] ∧ LfkUnsatWitness pws

/-- Zero-copyback 6-arg ABI for `order_check_unsat_bytes(prob, plen, aux, alen, work, wlen)`. -/
@[expose] public def orderAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.buf2Work workLen

/-- Length-only arena domain for `orderAbi`. -/
@[expose] public def orderDom (workLen : Nat) : NativeDom :=
  nativeArenaDom (orderAbi workLen) maxNativeArenaBytes

/-- Byte-level UNSAT postcondition for `order_check_unsat_bytes`. -/
@[expose] public def orderPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → (h : 0 < ins.size) →
    ∃ pws : List (BitVec 64), bytes64 pws = ins[0] ∧ OrderUnsatWitness pws

/-! ## 3. Shared `QbeCallSpec` Proofs -/

/-- Arch-free `QbeCallSpec` for `lfk_check_bytes` under zero-copyback `lfkAbi`. -/
public theorem lfk_callSpec (workLen : Nat) :
    QbeCallSpec lfkUnit "lfk_check_bytes" (lfkAbi workLen) (lfkDom workLen) lfkPost :=
  callSpec_of_bytes3_wp (body := lfk_check_bytes_body)
    (by simp [lfkUnit, lfkModule, lfkFns, lfkCore_fns, lfk_check_bytes])
    (fun _ h => h) fun _ _ _ _ _ _ _ h0 h1 hw _ _ _ hm =>
      lfk_check_bytes_wp lfkEnv (fun _ _ _ _ h => h) _ _ _ _
        ⟨_, _, _, _, hm, h0, h1, hw, by omega, by omega, by omega,
          fun _ _ _ _ _ hrc h1 _ => hrc h1⟩

/-- Arch-free `QbeCallSpec` for `order_check_unsat_bytes` under zero-copyback `orderAbi`. -/
public theorem order_callSpec (workLen : Nat) :
    QbeCallSpec orderUnit "order_check_unsat_bytes"
      (orderAbi workLen) (orderDom workLen) orderPost :=
  callSpec_of_bytes3_wp (body := order_check_unsat_bytes_body)
    (by simp [orderUnit, ordC0_module, ordC0_fns, order_check_unsat_bytes])
    (fun _ h => h) fun _ _ _ _ _ _ _ h0 h1 hw _ _ _ hm =>
      order_check_unsat_bytes_wp orderEnv (fun _ _ _ _ h => h) _ _ _ _
        ⟨_, _, _, _, hm, h0, h1, hw, by omega, by omega, by omega,
          fun _ _ _ _ _ hrc h1 _ => hrc h1⟩

/-! ## 4. Packaged `NativeProc`s -/

/-- Zero-copyback `NativeProc` for `lfk_check_bytes`. -/
@[expose] public def lfkProc (workLen : Nat) : NativeProc where
  unit := lfkUnit
  fn := "lfk_check_bytes"
  abi := lfkAbi workLen
  dom := lfkDom workLen
  post := lfkPost
  spec := lfk_callSpec workLen

/-- Zero-copyback `NativeProc` for `order_check_unsat_bytes`. -/
@[expose] public def orderProc (workLen : Nat) : NativeProc where
  unit := orderUnit
  fn := "order_check_unsat_bytes"
  abi := orderAbi workLen
  dom := orderDom workLen
  post := orderPost
  spec := order_callSpec workLen

/-! ## 5. Top-Level Kernel Soundness Theorems (`<= std3`) -/

/-- **Top-level `LFK1` Farkas soundness (`<= std3`)**:
If `lfk_check_bytes` returns `1#64` on `SizedBytes` problem `prob` and opaque `SizedBytes`
certificate `cert`, then `hypsHoldK ctx prob.n` implies `False` in every ordered `IntModule`. -/
public theorem lfk_unsat_sound {prob cert : SizedBytes} {rc : BitVec 64} {outs : NativeOutputs}
    (hpost : lfkPost (sizedInputs #[prob, cert]) ⟨rc, outs⟩)
    (hrc : rc = 1#64)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  obtain ⟨pws, hbytes, nVars, hyps, ws, endOff, hp2, hdec, hlen, hvars, hnn, hst, hzero⟩ :=
    hpost hrc (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hbytes
  rw [hypsHoldK_sized_eq ctx prob pws hbytes hp2 hdec] at hhyps
  exact farkas_unsat_sound ctx nVars hyps ws hlen hvars hnn hst hzero hhyps

/-- **Top-level `ORD1` direct Bellman-Ford negative-cycle soundness (`<= std3`)**:
If `order_check_unsat_bytes` returns `1#64` on `SizedBytes` problem `prob` (no certificate!),
then `orderHypsHoldK ctx prob.n` implies `False` in every ordered ring (`Init.Grind.Order`). -/
public theorem order_neg_cycle_sound {prob aux : SizedBytes} {rc : BitVec 64} {outs : NativeOutputs}
    (hpost : orderPost (sizedInputs #[prob, aux]) ⟨rc, outs⟩)
    (hrc : rc = 1#64)
    {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α]
    [Ring α] [OrderedRing α]
    (ctx : Context α)
    (hhyps : orderHypsHoldK ctx prob.n) : False := by
  obtain ⟨pws, hbytes, nVars, nEdges, dist, hlen, hne, hvalid, hbound, hneg⟩ :=
    hpost hrc (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hbytes
  rw [orderHypsHoldK_sized_eq ctx prob pws hbytes (by omega), hne] at hhyps
  exact bellman_ford_unsat_sound ctx nVars (decodeEdges pws 2 nEdges) dist
    hvalid hbound hneg hhyps

/-! ## 6. Scratch Buffer Sizing Helpers -/

/-- Recommended scratch buffer size (in bytes) for `lfk_check_bytes`. -/
@[expose] public def lfkWorkBytes (nVars : Nat) (maxLimbs : Nat := 1) : Nat :=
  let accCap := max 4 (maxLimbs + 2)
  8 * (2 * nVars * accCap + 2 * nVars + 2 + 2 * accCap)

/-- Recommended scratch buffer size (in bytes) for `order_check_unsat_bytes`. -/
@[expose] public def orderWorkBytes (nVars : Nat) : Nat :=
  8 * nVars

end LeanQbe.T.Examples.GrindCheckers.Linarith
