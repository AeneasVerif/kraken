/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.SlotAllocCopyProp
public import LeanQbe.T.FastInterp.RB64.SlotAlloc
public import LeanQbe.T.FastInterp.RB64.BlockOptCheck
public import LeanQbe.T.FastInterp.RB64.OptPasses
public import LeanQbe.T.FastInterp.RB64.BlockOpt
public import LeanQbe.T.FastInterp.RB64.ToFI
public import LeanQbe.T.FastInterp.RB64.Emit
public import LeanQbe.T.FastInterp.RB64.Compile
public import LeanQbe.T.FastInterp.RB64.CompileRo
public import LeanQbe.T.FastInterp.RB64.VM

/-!
# RB64 Virtual Machine & QBE → RB64 Compiler Entrypoint (`LeanQbe.T.FastInterp.RB64`)

M1-clean public entry module re-exporting the RB64 VM ISA (`Isa`), reference operational
semantics (`Sem`), analysis-free lowering (`Lower`), direct QBE IR → RB64 compiler (`Emit`,
`Compile`), and public VM backend facade (`VM`).

Proof interfaces and core semantic lemmas live separately in `RB64.Statements` and
`RB64.SemLemmas` so runtime callers remain zero-proof-import M1-clean.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-- Unified error type for the `Module → RB64.Prog → FastInterp.Prog / CompiledProg` pipeline. -/
inductive PipelineError where
  | compile (e : CompileError)
  | lower (e : LowerError)
  deriving DecidableEq, Repr

/-- Compile `M` to `RB64.Prog` and lower sequentially to internal FastInterp LIR. -/
def compileModuleToLIR (M : Module) : Except PipelineError FastInterp.Prog :=
  match QbeToRB64.compileModule M with
  | .error e => .error (.compile e)
  | .ok R =>
    match RB64.lower R with
    | .error e => .error (.lower e)
    | .ok P => .ok P

/-- Compile `M` to `RB64.Prog` and lower in parallel to internal FastInterp LIR. -/
def compileModuleToLIRPar (M : Module) (workers : Nat := 24) (threshold : Nat := 16) :
    Except PipelineError FastInterp.Prog :=
  match QbeToRB64.compileModulePar M workers threshold with
  | .error e => .error (.compile e)
  | .ok R =>
    match RB64.lowerPar R workers threshold with
    | .error e => .error (.lower e)
    | .ok P => .ok P

/-- Optimize an `RB64.Prog` natively through `RB64.slotAlloc` and `RB64.optProg`
(with `checkProgOpt` validation and `fiKernelProt` kernel-region masks). -/
def optRB64 (R : Prog) (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true)
    (truncSt4 : Bool := true) : Prog :=
  let r1 := if useSlotAlloc then RB64.slotAlloc R else R
  if useBlockOpt then RB64.optProg r1 truncSt4 fiKernelProt else r1

/-- Parallel variant of `optRB64` (`RB64.slotAllocPar` + `RB64.optProgPar`). -/
def optRB64Par (R : Prog) (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true)
    (truncSt4 : Bool := true) (workers : Nat := 24) (threshold : Nat := 16) : Prog :=
  let r1 := if useSlotAlloc then RB64.slotAllocPar R workers threshold else R
  if useBlockOpt then RB64.optProgPar r1 truncSt4 fiKernelProt workers threshold else r1

/-- Compile `M` through the full native `RB64S` pipeline
(`QbeToRB64.compileModule ≫ RB64.slotAlloc ≫ RB64.optProg ≫ Prog.toFI`). -/
def compileModuleOpt (M : Module) (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true)
    (truncSt4 : Bool := true) : Except CompileError FastInterp.Prog :=
  match QbeToRB64.compileModule M with
  | .error e => .error e
  | .ok R => .ok (optRB64 R useSlotAlloc useBlockOpt truncSt4).toFI

/-- Parallel variant of `compileModuleOpt`
(`QbeToRB64.compileModulePar ≫ RB64.slotAllocPar ≫ RB64.optProgPar ≫ Prog.toFI`). -/
def compileModuleOptPar (M : Module) (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true)
    (truncSt4 : Bool := true) (workers : Nat := 24) (threshold : Nat := 16) :
    Except CompileError FastInterp.Prog :=
  match QbeToRB64.compileModulePar M workers threshold with
  | .error e => .error e
  | .ok R => .ok (optRB64Par R useSlotAlloc useBlockOpt truncSt4 workers threshold).toFI

/-- Compile `M` uniformly with SLRO (`.roAddr`), `.fnAddr`, `.callInd`, `.callTable`, `.call`,
and `.stackalloc` through the full native `RB64S` pipeline
(`QbeToRB64.compileModuleRo ≫ RB64.slotAlloc ≫ RB64.optProg ≫ Prog.toFI`). -/
def compileModuleRoOpt (M : Module) (roBase : UInt64 := 0)
    (spInit : UInt64 := defaultFastStackSp) (useSlotAlloc : Bool := true)
    (useBlockOpt : Bool := true) (truncSt4 : Bool := true) : Except CompileError FastInterp.Prog :=
  match QbeToRB64.compileModuleRo M roBase spInit with
  | .error e => .error e
  | .ok R => .ok (optRB64 R useSlotAlloc useBlockOpt truncSt4).toFI

/-- Parallel variant of `compileModuleRoOpt`. -/
def compileModuleRoOptPar (M : Module) (roBase : UInt64 := 0)
    (spInit : UInt64 := defaultFastStackSp) (useSlotAlloc : Bool := true)
    (useBlockOpt : Bool := true) (truncSt4 : Bool := true)
    (workers : Nat := 24) (threshold : Nat := 16) : Except CompileError FastInterp.Prog :=
  match QbeToRB64.compileModuleRo M roBase spInit with
  | .error e => .error e
  | .ok R => .ok (optRB64Par R useSlotAlloc useBlockOpt truncSt4 workers threshold).toFI

/-- Compile `M` end-to-end into a `CompiledProg`
(RB64 + native `RB64.slotAlloc` + `RB64.optProg` + `Prog.toFI` + Pack64). -/
def compileModuleToVM (M : Module) : Except PipelineError CompiledProg :=
  match QbeToRB64.compileModule M with
  | .error e => .error (.compile e)
  | .ok R =>
    match RB64.compileVM R with
    | .error e => .error (.lower e)
    | .ok cp => .ok cp

/-- Parallel variant of `compileModuleToVM`. -/
def compileModuleToVMPar (M : Module) (workers : Nat := 24) (threshold : Nat := 16) :
    Except PipelineError CompiledProg :=
  match QbeToRB64.compileModulePar M workers threshold with
  | .error e => .error (.compile e)
  | .ok R =>
    match RB64.compileVMPar R workers threshold with
    | .error e => .error (.lower e)
    | .ok cp => .ok cp

end LeanQbe.T.FastInterp.RB64

@[expose] public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-- Primary verified FastInterp compiler: QBE IR → `RB64` → `RB64.slotAlloc` → `RB64.optProg` →
`Prog.toFI`. -/
def compile (M : Module) : Except CompileError Prog :=
  RB64.compileModuleOpt M true true true

/-- Parallel verified FastInterp compiler (`Task.spawn`-parallel `RB64S` pipeline). -/
def compilePar (M : Module) (workers : Nat := 24) (threshold : Nat := 16) :
    Except CompileError Prog :=
  RB64.compileModuleOptPar M true true true workers threshold

/-- Direct pre-reified `TFlatFn` verified FastInterp compiler (`0` `reifyFunc` calls). -/
def compileFlat (externs : List Extern) (fns : List TFlatFn) : Except CompileError Prog :=
  match QbeToRB64.compileFlat externs fns with
  | .error e => .error e
  | .ok R => .ok (RB64.optRB64 R true true true).toFI

/-- Unified verified FastInterp compiler supporting `.roAddr` (`.rodata`/`.data.rel.ro`),
`.fnAddr`, `.callInd`, `.callTable`, `.call`, and `.stackalloc` (no `ModuleNoStackAlloc` gate). -/
def compileRo (M : Module) (roBase : UInt64 := 0)
    (spInit : UInt64 := defaultFastStackSp) : Except CompileError Prog :=
  RB64.compileModuleRoOpt M roBase spInit true true true

/-- Direct pre-reified `TFlatFn` unified compiler with SLRO, `fnAddr`, `callInd`, & `stackalloc`. -/
def compileFlatRo (externs : List Extern) (rodata : List RodataDef) (fns : List TFlatFn)
    (roBase : UInt64 := 0) (spInit : UInt64 := defaultFastStackSp) : Except CompileError Prog :=
  match QbeToRB64.compileFlatRo externs rodata fns roBase spInit with
  | .error e => .error e
  | .ok R => .ok (RB64.optRB64 R true true true).toFI

end LeanQbe.T.FastInterp
