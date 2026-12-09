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

/-- Compile `M` end-to-end into a `CompiledProg`
(RB64 + lowered + 256-slot alloc + fuse + Pack64). -/
def compileModuleToVM (M : Module) : Except PipelineError CompiledProg :=
  match QbeToRB64.compileModule M with
  | .error e => .error (.compile e)
  | .ok R =>
    match RB64.compileVM R with
    | .error e => .error (.lower e)
    | .ok cp => .ok cp

/-- Compute legacy `FastInterp` macro-kernel protection masks on an `RB64.Prog` via `Prog.toFI`
for untrusted `RB64.optProg` / `RB64.optProgPar` (keeps `RB64/` strictly A7-clean). -/
def fiKernelProt (P : Prog) : Array (Array Bool) × Array Bool :=
  FastInterp.computeKernelProt P.toFI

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
