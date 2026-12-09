/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Lower
public import LeanQbe.T.FastInterp.SlotAlloc
public import LeanQbe.T.FastInterp.Fuse
public import LeanQbe.T.FastInterp.Pack64

/-!
# Public RB64 Virtual Machine Facade (`LeanQbe.T.FastInterp.RB64.VM`)

Exposes `RB64` as FastInterp's public virtual-machine ISA (`RB64.Prog`, `RB64.Sem`) while
encapsulating FastInterp's existing verified 256-slot register allocator (`SlotAlloc`),
superinstruction/amode fusion (`Fuse`), and 8-byte packed VM image (`Pack64`) as the internal
lowering and packing backend:

```text
RB64.Prog ──▶ RB64.lower ──▶ FI SlotAlloc/CopyProp ──▶ FI Fuse/Amode ──▶ Pack64 (checkPacked)
```

This module is M1-clean (zero proof imports). Refinement of `CompiledProg` execution against
`RB64.Sem` is stated in `RB64.Statements` (`VMBackendSound`) and closed in PR6 via
`RB64.LowerProgLemmas` + `SlotAllocLemmas` + `FuseLemmas` + `Pack64Lemmas`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-- Compiled RB64 virtual-machine artifact bundling the public `RB64.Prog` together with its
lowered, 256-slot allocated, fused, and 8-byte packed internal LIR backend images. -/
structure CompiledProg where
  /-- Public RB64 program defining the reference semantics (`RB64.Sem`). -/
  src : RB64.Prog
  /-- Directly lowered internal FastInterp LIR (`RB64.lower src`). -/
  lir : FastInterp.Prog
  /-- 256-slot register-allocated and copy-propagated internal LIR (`slotAlloc lir`). -/
  allocLir : FastInterp.Prog
  /-- Fused, CFG-cleaned, and CISC-amode-fused internal LIR (`fuse allocLir`). -/
  optLir : FastInterp.Prog
  /-- 8-byte packed VM bytecode image (`packProg optLir`). -/
  packed : PackedProg
  /-- Translation-validator result `checkPacked optLir packed`. -/
  packedValid : Bool
  /-- Uninit-entry liveness gate `packed.dirtyOk` (enables dirty-frame reuse and kernels). -/
  dirtyOk : Bool
  /-- Lowering window hit statistics collected by `RB64.lowerWithStats`. -/
  windowStats : WindowStats

/-- Lower, 256-slot allocate, fuse, and pack an `RB64.Prog` into a `CompiledProg`. -/
def compileVM (R : RB64.Prog) : Except LowerError CompiledProg :=
  match lowerWithStats R with
  | .error e => .error e
  | .ok (lir, st) =>
    let allocLir := FastInterp.slotAlloc lir
    let optLir := FastInterp.fuse allocLir
    let packed := FastInterp.packProg optLir
    let packedValid := FastInterp.checkPacked optLir packed
    .ok {
      src := R
      lir := lir
      allocLir := allocLir
      optLir := optLir
      packed := packed
      packedValid := packedValid
      dirtyOk := packed.dirtyOk
      windowStats := st
    }

/-- Parallel lowering variant of `compileVM` using `RB64.lowerParWithStats`. -/
def compileVMPar (R : RB64.Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    Except LowerError CompiledProg :=
  match lowerParWithStats R workers threshold with
  | .error e => .error e
  | .ok (lir, st) =>
    let allocLir := FastInterp.slotAlloc lir
    let optLir := FastInterp.fuse allocLir
    let packed := FastInterp.packProg optLir
    let packedValid := FastInterp.checkPacked optLir packed
    .ok {
      src := R
      lir := lir
      allocLir := allocLir
      optLir := optLir
      packed := packed
      packedValid := packedValid
      dirtyOk := packed.dirtyOk
      windowStats := st
    }

namespace CompiledProg

/-- Execute the public RB64 reference VM semantics (`RB64.run`). -/
def runSem (cp : CompiledProg) (fuel : Nat) (entry : String) (args : List UInt64)
    (m : Mem 64) : AVM.RunResult :=
  RB64.run cp.src fuel (RB64.init cp.src entry args m)

/-- Execute the optimized internal LIR (`optLir`) via `FastInterp.AVM.run`. -/
def runLIR (cp : CompiledProg) (fuel : Nat) (entry : String) (args : List UInt64)
    (m : Mem 64) : AVM.RunResult :=
  FastInterp.AVM.run cp.optLir fuel (FastInterp.AVM.init cp.optLir entry args m)

/-- Execute the unoptimized directly-lowered LIR (`lir`) via `FastInterp.AVM.run`. -/
def runLIRRaw (cp : CompiledProg) (fuel : Nat) (entry : String) (args : List UInt64)
    (m : Mem 64) : AVM.RunResult :=
  FastInterp.AVM.run cp.lir fuel (FastInterp.AVM.init cp.lir entry args m)

/-- Look up a function index by symbol name in the public RB64 program. -/
def findFn (cp : CompiledProg) (name : String) : Option Nat :=
  cp.src.findFn name

/-- Number of compiled functions. -/
def fnCount (cp : CompiledProg) : Nat :=
  cp.src.fns.size

/-- Packed bytecode word-stream size in bytes. -/
def p64Bytes (cp : CompiledProg) : Nat :=
  cp.packed.words.size

/-- Number of cold-table (`op 255`) escape entries in `packed`. -/
def coldCount (cp : CompiledProg) : Nat :=
  cp.packed.cold.size

/-- Check structural validity of every stage
(`src`, `lir`, `allocLir`, `optLir`, `checkPacked`). -/
def isValid (cp : CompiledProg) : Bool :=
  cp.src.wf && cp.src.closed &&
  cp.lir.wf && cp.allocLir.wf && cp.optLir.wf &&
  cp.packedValid

/-- Full production readiness check: `isValid` plus `dirtyOk = true`
(uninit-entry liveness gate). -/
def isReady (cp : CompiledProg) : Bool :=
  cp.isValid && cp.dirtyOk

/-- One-line diagnostic summary of an RB64 `CompiledProg`. -/
def summary (cp : CompiledProg) : String :=
  s!"fns={cp.fnCount} rb64={cp.src.code.size} lir={cp.lir.code.size} " ++
  s!"opt={cp.optLir.code.size} p64B={cp.p64Bytes} cold={cp.coldCount} " ++
  s!"valid={cp.packedValid} dirtyOk={cp.dirtyOk} wins={cp.windowStats.total}"

end CompiledProg

end LeanQbe.T.FastInterp.RB64
