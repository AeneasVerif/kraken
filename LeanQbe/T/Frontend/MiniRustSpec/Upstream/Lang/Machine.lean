/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.LangStep

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

namespace Machine

/-- Initialize a `Machine` by validating `prog`, allocating globals/functions/vtables, and
spawning `prog.start` (`spec/lang/machine.md`). -/
def new (M : Type) [inst : Memory M] (prog : Program)
    (mem_params : inst.Params) (stdout stderr : DynWrite) :
    NdResultM inst.Provenance (Machine M) := do
  if let .error msg := prog.checkWf inst.T then
    throwIllFormed msg
  let mut mem : ConcurrentMemory M := ConcurrentMemory.new mem_params
  let mut global_ptrs : SpecMap GlobalName (ThinPointer inst.Provenance) := SpecMap.empty
  let mut fn_ptrs : SpecMap FnName (ThinPointer inst.Provenance) := SpecMap.empty
  let mut vtable_ptrs : SpecMap VTableName (ThinPointer inst.Provenance) := SpecMap.empty

  -- Allocate every global.
  for (global_name, global) in prog.globals.entries do
    let size ← liftM ((Size.fromBytes (SpecList.len global.bytes)).unwrapM
      "Machine.new: negative global bytes length")
    let (alloc, mem') ← mem.allocate .Global size global.align
    mem := mem'
    global_ptrs := global_ptrs.insertOnly global_name alloc

  -- Fill global allocations with initial bytes and relocations.
  for (global_name, global) in prog.globals.entries do
    let mut bytes : SpecList (AbstractByte inst.Provenance) := global.bytes.map fun b =>
      match b with
      | some x => .Init x none
      | none => .Uninit
    for (i, relocation) in global.relocations do
      let base ← liftM (global_ptrs.indexAtM relocation.name)
      let ptr := base.wrappingOffset inst.T relocation.offset.bytes
      let encoded_ptr ← liftM (encodePtr inst.T ptr)
      bytes ← liftM (SpecList.writeSubsliceAtIndexM bytes i.bytes encoded_ptr)
    let gptr ← liftM (global_ptrs.indexAtM global_name)
    mem ← liftM (ResultPanicM.unwrapM (mem.store gptr bytes global.align .None))

  -- Allocate functions.
  for (fn_name, _) in prog.functions.entries do
    let (alloc, mem') ← mem.allocate .Function Size.ZERO Align.ONE
    mem := mem'
    fn_ptrs := fn_ptrs.insertOnly fn_name alloc

  -- Allocate vtables.
  for (vtable_name, _) in prog.vtables.entries do
    let (alloc, mem') ← mem.allocate .VTable Size.ZERO Align.ONE
    mem := mem'
    vtable_ptrs := vtable_ptrs.insertOnly vtable_name alloc

  let machine : Machine M := {
    prog := prog
    mem := mem
    intptrcast := IntPtrCast.new
    global_ptrs := global_ptrs
    fn_ptrs := fn_ptrs
    vtable_ptrs := vtable_ptrs
    threads := []
    pending := []
    locks := []
    active_thread := 0
    stdout := stdout
    stderr := stderr
  }

  let start_fn ← liftM (prog.functions.indexAtM prog.start)
  let (_, machine') ← machine.newThread start_fn []
  return machine'

/-- Perform one small step of the MiniRust abstract machine with split-step SC-DRF
data-race semantics (`Thread.stepLang` → `expandNonAtomic` → `stepUntilYield`). -/
def step {M : Type} [inst : Memory M] (self : Machine M) :
    NdResultM inst.Provenance (Machine M) := do
  if !(self.threads.any (fun thread => thread.state == .Enabled)) then
    throwDeadlock

  -- Pick an enabled thread nondeterministically.
  let distr : IntDistribution := {
    start := 0
    «end» := SpecList.len self.threads
    divisor := 1
  }
  let active ← liftM (pickInt (Prov := inst.Provenance) distr fun id =>
    match SpecList.get? self.threads id with
    | some thread => thread.state == .Enabled
    | none => false)
  let self1 : Machine M := { self with active_thread := active }

  let env := self1.toGlobalEnv
  let shared0 : SharedMem M := { mem := self1.mem, intptrcast := self1.intptrcast }
  let pool0 := self1.toSchedulerPool
  let pendOpt ← liftM (SpecList.indexAtM self1.pending active)
  let tr : PendingStep M ← match pendOpt with
    | some k => pure k
    | none => do
      let thread0 ← liftM (SpecList.indexAtM self1.threads active)
      pure (expandNonAtomic (thread0.stepLang env).run)

  let (outcome, shared1, pool1) ← ExceptT.mk (stepUntilYield tr shared0 pool0)
  let (threads', pending') := match outcome with
    | .inl thread1 =>
      (pool1.threads.set pool1.active_thread.toNat thread1,
       pool1.pending.set pool1.active_thread.toNat none)
    | .inr k' =>
      (pool1.threads,
       pool1.pending.set pool1.active_thread.toNat (some k'))
  return {
    prog := env.prog
    mem := shared1.mem
    intptrcast := shared1.intptrcast
    threads := threads'
    pending := pending'
    active_thread := pool1.active_thread
    locks := pool1.locks
    global_ptrs := env.global_ptrs
    fn_ptrs := env.fn_ptrs
    vtable_ptrs := env.vtable_ptrs
    stdout := env.stdout
    stderr := env.stderr
  }

/-- Acceptable program termination condition for coinductive safety proofs (strictly
leak-free). -/
def TermOk : TerminationInfo → Prop
  | .MachineStop => True
  | _ => False

/-- Acceptable program termination condition for affine separation logic (ignoring memory
leaks). -/
def TermOkModLeak : TerminationInfo → Prop
  | .MachineStop | .MemoryLeak => True
  | _ => False

/-- Acceptable termination condition for multi-threaded affine separation logic
(ignoring memory leaks and lock/join deadlocks). -/
def TermOkModLeakAndDeadlock : TerminationInfo → Prop
  | .MachineStop | .MemoryLeak | .Deadlock => True
  | _ => False

/-- Coinductive safety predicate starting from an already-initialized `Machine M`. -/
def SafeExec (M : Type) [inst : Memory M] (m0 : Machine M) : Prop :=
  SafeRun (fun m => (Machine.step m).run) TermOk m0

/-- Coinductive whole-program safety starting from
`Machine.new M prog params .Stdout .Stderr`. -/
def SafeProgram (M : Type) [inst : Memory M] (prog : Program) (params : inst.Params) : Prop :=
  SafeSteps (fun m => (Machine.step m).run) TermOk
    (Machine.new M prog params .Stdout .Stderr).run

/-- Coinductive whole-program safety ignoring memory leaks (target of affine Iris adequacy). -/
def SafeProgramModLeak (M : Type) [inst : Memory M] (prog : Program) (params : inst.Params) :
    Prop :=
  SafeSteps (fun m => (Machine.step m).run) TermOkModLeak
    (Machine.new M prog params .Stdout .Stderr).run

end Machine

end

end MiniRust
