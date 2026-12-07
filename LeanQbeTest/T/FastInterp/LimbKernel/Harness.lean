/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.LimbKernel

/-!
# FastInterp LimbKernel Shared Test Helpers (`LimbKernel.Harness`)

Shared concrete byte-array / `Mem 64` / `AVM.step` / carry-chain reference helpers used by
`LeanQbeTest.T.FastInterp.LimbKernel.*` shards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.LimbKernel

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp

@[expose] public def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

@[expose] public def writeLimbsBA (ba : ByteArray) (baseOff : Nat) (xs : List UInt64) :
    ByteArray := Id.run do
  let mut out := ba
  let mut idx := 0
  for v in xs do
    let addr := baseOff + idx * 8
    for j in [:8] do
      let byte := UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256)
      out := out.set! (addr + j) byte
    idx := idx + 1
  return out

@[expose] public def readU64LEBA (ba : ByteArray) (addr : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for j in [:8] do
    let b : UInt64 := UInt64.ofNat (ba.get! (addr + j)).toNat
    acc := acc ||| (b <<< UInt64.ofNat (8 * j))
  return acc

@[expose] public def readLimbsBA (ba : ByteArray) (base : UInt64) (n : Nat) : List UInt64 :=
  (List.range n).map fun k => readU64LEBA ba (base.toNat + k * 8)

@[expose] public def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

@[expose] public def readLimbsMem64 (m : Mem 64) (base : UInt64) (n : Nat) :
    Option (List UInt64) :=
  (List.range n).mapM fun k =>
    AVM.memLoad m 8 false (limbAddr base (UInt64.ofNat k)) 0xffffffffffffffff

@[expose] public def stepAVMUntil (P : Prog) (stopPC : Nat) (fuel : Nat) (s : AVM.State) :
    Option AVM.State :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if s.pc == stopPC then
      some s
    else
      match AVM.step P s with
      | .next s' => stepAVMUntil P stopPC fuel' s'
      | _ => none

@[expose] public def stepAVMTraps (P : Prog) (stopPC : Nat) (fuel : Nat) (s : AVM.State) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if s.pc == stopPC then
      false
    else
      match AVM.step P s with
      | .next s' => stepAVMTraps P stopPC fuel' s'
      | .trap => true
      | .done _ _ => false

@[expose] public def refCarryChain (op : CarryOp) (kA kB : LimbSrcKind) (i lim : Nat)
    (c : UInt64) (a b initOut : List UInt64) : List UInt64 × UInt64 := Id.run do
  let mut out := initOut.toArray
  let mut carry := c
  for k in [i:lim] do
    let av := match kA with
      | .zero => 0
      | _ => a.getD k 0
    let bv := match kB with
      | .zero => 0
      | _ => b.getD k 0
    let (sum, cout) := stepCarry op av bv carry
    if k < out.size then
      out := out.set! k sum
    carry := cout
  return (out.toList, carry)

@[expose] public def setFrameSlot (f : List UInt64) (s : Slot) (v : UInt64) : List UInt64 :=
  f.set s.toNat v

@[expose] public def mkKernelFrame (numSlots : Nat) (desc : LimbKernelDesc)
    (i lim c pA na pB nb pOut : UInt64) : List UInt64 := Id.run do
  let mut f := List.replicate numSlots 0
  f := setFrameSlot f desc.sOut pOut
  f := setFrameSlot f desc.sIdx i
  f := setFrameSlot f desc.sLim lim
  f := setFrameSlot f desc.sCarry c
  match desc.srcA with
  | .zero => pure ()
  | .uncond pa => f := setFrameSlot f pa pA
  | .cond pa la =>
    f := setFrameSlot f pa pA
    f := setFrameSlot f la na
  match desc.srcB with
  | .zero => pure ()
  | .uncond pb => f := setFrameSlot f pb pB
  | .cond pb lb =>
    f := setFrameSlot f pb pB
    f := setFrameSlot f lb nb
  return f

@[expose] public def findFnKernel (P : Prog) (name : String) :
    Option (FnInfo × LimbKernelDesc) :=
  match P.findFn name with
  | none => none
  | some fi =>
    match P.fns[fi]? with
    | none => none
    | some fn =>
      match (recognizeFnLimbKernels P fn)[0]? with
      | none => none
      | some d => some (fn, d)

end LeanQbeTest.T.FastInterp.LimbKernel
