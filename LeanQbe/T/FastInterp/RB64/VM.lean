/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.SlotAlloc
public import LeanQbe.T.FastInterp.RB64.BlockOpt
public import LeanQbe.T.FastInterp.RB64.ToFI
public import LeanQbe.T.FastInterp.Pack64KernelProt
public import LeanQbe.T.FastInterp.Pack64

/-!
# Public RB64 Virtual Machine Facade (`LeanQbe.T.FastInterp.RB64.VM`)

Exposes `RB64` as FastInterp's public virtual-machine ISA (`RB64.Prog`, `RB64.Sem`) with native
verified `RB64S` mid-tier optimization (`RB64.slotAlloc` + `RB64.optProg` / `checkProgOpt`) and
total 1-to-1 lowering (`Prog.toFI`) into the 8-byte packed VM image (`Pack64`):

```text
RB64.Prog ──▶ RB64.slotAlloc ──▶ RB64.optProg (checkProgOpt) ──▶ Prog.toFI ──▶ Pack64 (checkPacked)
```

This module is M1-clean (zero proof imports) and A7-bridge-allowlisted. Backend refinement of
`CompiledProg` execution against `RB64.Sem` (`compileVM_runLIR_sound` unconditionally, and
`compileVM_runPackedSafe_sound` gated on `cp.packedValid = true`) is proved in `RB64.E2ELemmas` via
`RB64.SlotAllocLemmas` + `RB64.BlockOptLemmas` + `RB64.ToFILemmas` + `Pack64Lemmas`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-- Compute `FastInterp` macro-kernel protection masks on an `RB64.Prog` via `Prog.toFI` for
untrusted `RB64.optProg` / `RB64.optProgPar` (keeps core `RB64/` strictly A7-clean). -/
def fiKernelProt (P : Prog) : Array (Array Bool) × Array Bool :=
  FastInterp.computeKernelProt P.toFI

/-- Compiled RB64 virtual-machine artifact bundling the public `RB64.Prog` together with its
natively slot-allocated, block-optimized, 1-to-1 lowered, and 8-byte packed VM images. -/
structure CompiledProg where
  /-- Public RB64 program defining the reference semantics (`RB64.Sem`). -/
  src : RB64.Prog
  /-- Directly lowered internal FastInterp LIR (`src.toFI`). -/
  lir : FastInterp.Prog
  /-- Natively 256-slot allocated & copy-propagated LIR (`(RB64.slotAlloc src).toFI`). -/
  allocLir : FastInterp.Prog
  /-- Natively block-optimized (`RB64.optProg` + `checkProgOpt`) LIR. -/
  optLir : FastInterp.Prog
  /-- 8-byte packed VM bytecode image (`packProg optLir`). -/
  packed : PackedProg
  /-- Translation-validator result `checkPacked optLir packed`. -/
  packedValid : Bool
  /-- Lowering window hit statistics (retained for reporting compatibility). -/
  windowStats : WindowStats

/-- Optimize (`RB64.slotAlloc ≫ RB64.optProg`), lower (`Prog.toFI`), and pack an `RB64.Prog`
into a `CompiledProg`. -/
def compileVM (R : RB64.Prog) : Except LowerError CompiledProg :=
  if !R.wf then .error .badProg
  else
    let allocRb := RB64.slotAlloc R
    let optRb := RB64.optProg allocRb true fiKernelProt
    let lir := R.toFI
    let allocLir := allocRb.toFI
    let optLir := optRb.toFI
    let packed := FastInterp.packProg optLir
    let packedValid := FastInterp.checkPacked optLir packed
    .ok {
      src := R
      lir := lir
      allocLir := allocLir
      optLir := optLir
      packed := packed
      packedValid := packedValid
      windowStats := {}
    }

/-- Parallel variant of `compileVM` using `RB64.slotAllocPar ≫ RB64.optProgPar`. -/
def compileVMPar (R : RB64.Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    Except LowerError CompiledProg :=
  if !R.wf then .error .badProg
  else
    let allocRb := RB64.slotAllocPar R workers threshold
    let optRb := RB64.optProgPar allocRb true fiKernelProt workers threshold
    let lir := R.toFI
    let allocLir := allocRb.toFI
    let optLir := optRb.toFI
    let packed := FastInterp.packProg optLir
    let packedValid := FastInterp.checkPacked optLir packed
    .ok {
      src := R
      lir := lir
      allocLir := allocLir
      optLir := optLir
      packed := packed
      packedValid := packedValid
      windowStats := {}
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

/-- Full production readiness check (alias for `cp.isValid`; `checkMeta` enforces uninit-entry
liveness unconditionally). -/
def isReady (cp : CompiledProg) : Bool :=
  cp.isValid

/-- One-line diagnostic summary of an RB64 `CompiledProg`. -/
def summary (cp : CompiledProg) : String :=
  s!"fns={cp.fnCount} rb64={cp.src.code.size} lir={cp.lir.code.size} " ++
  s!"opt={cp.optLir.code.size} p64B={cp.p64Bytes} cold={cp.coldCount} " ++
  s!"valid={cp.packedValid} wins={cp.windowStats.total}"

end CompiledProg

end LeanQbe.T.FastInterp.RB64
