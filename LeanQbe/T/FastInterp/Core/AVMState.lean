/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Core.Slot
public import Kraken.Mem

/-!
# FastInterp Core Abstract Bytecode Machine State (`Core.AVMState`)

M1-clean abstract VM state, step/run result types, frame-slice helpers, and partial little-endian
memory operations (`AVM.{SavedFrame, State, StepResult, RunResult, frameGet, frameSet, initFrame,
readSlice, writeSlice, memLoad, memStore}`) shared by `FastInterp.Descr`, `RB64.Sem`, and `RB64S`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

namespace AVM

/-- Saved caller continuation on the abstract call stack. -/
structure SavedFrame where
  pc : Nat
  frame : List UInt64
  retCount : Nat
  retBase : Slot
  deriving Repr, Inhabited

/-- Abstract bytecode machine state over `List UInt64` frame and `Kraken.Mem 64`. -/
structure State where
  pc : Nat
  frame : List UInt64
  retCount : Nat
  mem : Mem 64
  stk : List SavedFrame

/-- Single-step transition outcome of `AVM`. -/
inductive StepResult where
  | next (s : State)
  | done (res : List UInt64) (m : Mem 64)
  | trap

/-- Fuel-bounded execution outcome of `AVM`. -/
inductive RunResult where
  | done (res : List UInt64) (m : Mem 64)
  | outOfFuel
  | trap

/-- Read a slot from an abstract frame (`0` if out of bounds). -/
def frameGet (f : List UInt64) (s : Slot) : UInt64 :=
  f.getD s.toNat 0

/-- Write a slot in an abstract frame. -/
def frameSet (f : List UInt64) (s : Slot) (v : UInt64) : List UInt64 :=
  f.set s.toNat v

/-- Initialize a frame of length `numSlots` from argument list `args` (zero-padded). -/
def initFrame (numSlots : Nat) (args : List UInt64) : List UInt64 :=
  args.take numSlots ++ List.replicate (numSlots - args.length) 0

/-- Read `count` consecutive slots starting at `base`. -/
def readSlice (f : List UInt64) (base : Nat) : Nat → List UInt64
  | 0 => []
  | k + 1 => f.getD base 0 :: readSlice f (base + 1) k

/-- Write a list of values into consecutive slots starting at `base`. -/
def writeSlice (f : List UInt64) (base : Nat) : List UInt64 → List UInt64
  | [] => f
  | v :: vs => writeSlice (f.set base v) (base + 1) vs

/-- Exact little-endian load against `Mem 64` matching `LeanQbe.T.loadVal`. -/
def memLoad (m : Mem 64) (bytes : Nat) (isBool : Bool) (addr mask : UInt64) :
    Option UInt64 :=
  (m.loadInt addr.toBitVec bytes).bind fun i =>
    if isBool then
      if i == 0 || i == 1 then some (if i == 1 then 1 else 0) else none
    else
      some (UInt64.ofNat i.toNat &&& mask)

/-- Exact little-endian store against `Mem 64` matching `LeanQbe.T.storeOk` / `storeMem`. -/
def memStore (m : Mem 64) (bytes : Nat) (addr val : UInt64) : Option (Mem 64) :=
  match m.loadInt addr.toBitVec bytes with
  | some _ => some (m.storeInt addr.toBitVec bytes val.toNat)
  | none => none

end AVM

end LeanQbe.T.FastInterp
