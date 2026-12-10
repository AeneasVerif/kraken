/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.IntPtrCast
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Concurrent
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Representation
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.WellFormed

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- Lock identifier indexing into `Machine.locks` (`spec/lang/step/locks.md`). -/
abbrev LockId := Int

/-- State of a system lock. -/
inductive LockState where
  | Unlocked
  | LockedBy : ThreadId → LockState
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Action performed when a stack frame finishes (`spec/lang/machine.md`). -/
inductive StackPopAction (Prov : Type) where
  | BottomOfStack
  | BackToCaller
      (next_block : Option BbName)
      (unwind_block : Option BbName)
      (ret_val_ptr : ThinPointer Prov)
  deriving Repr, BEq, Inhabited

/-- A single activation record on a thread's call stack. -/
structure StackFrame (M : Type) [inst : Memory M] where
  func : Function
  locals : SpecMap LocalName (ThinPointer inst.Provenance)
  stack_pop_action : StackPopAction inst.Provenance
  next_block : BbName
  next_stmt : Int
  extra : inst.FrameExtra

/-- Execution status of a thread. -/
inductive ThreadState where
  | Enabled
  | BlockedOnJoin : ThreadId → ThreadState
  | BlockedOnLock : LockId → ThreadState
  | Terminated
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- A thread of execution (`spec/lang/machine.md`). -/
structure Thread (M : Type) [inst : Memory M] where
  stack : SpecList (StackFrame M)
  state : ThreadState
  unwind_payloads : SpecList (ThinPointer inst.Provenance)

/-- Immutable global execution environment fixed once `Machine.new` completes. -/
structure GlobalEnv (M : Type) [inst : Memory M] where
  prog : Program
  global_ptrs : SpecMap GlobalName (ThinPointer inst.Provenance)
  fn_ptrs : SpecMap FnName (ThinPointer inst.Provenance)
  vtable_ptrs : SpecMap VTableName (ThinPointer inst.Provenance)
  stdout : DynWrite
  stderr : DynWrite

/-- Algebraic concurrency requests emitted by a single thread (`Thread.stepLang`). -/
inductive ConcReq (M : Type) [inst : Memory M] : Type where
  | spawn (initFrame : StackFrame M)
  | join (target : ThreadId)
  | lockCreate
  | lockAcquire (lockId : LockId)
  | lockRelease (lockId : LockId)
  | finishBottomFrame

@[reducible]
def ConcResp {M : Type} [Memory M] : ConcReq M → Type
  | .spawn _ => ThreadId
  | .join _ => Bool
  | .lockCreate => LockId
  | .lockAcquire _ => Bool
  | .lockRelease _ => Unit
  | .finishBottomFrame => Unit

/-- Effect signature for concurrency operations handled by `SchedulerPool`. -/
def ConcSig (M : Type) [Memory M] : EffectSig := ⟨ConcReq M, ConcResp⟩

/-- Combined effect signature for single-threaded execution with algebraic concurrency events. -/
abbrev ThreadStepSig (M : Type) [inst : Memory M] : EffectSig :=
  MiniRustSig inst.Provenance ⊕ₑ ConcSig M

/-- Monadic stack for single-threaded steps emitting `MiniRustSig ⊕ₑ ConcSig`. -/
abbrev ThreadStepM (M : Type) [inst : Memory M] :=
  ExceptT TerminationInfo (ITree (ThreadStepSig M))

/-- Lift an `NdResultM` computation (`MiniRustSig`) into `ThreadStepM`. -/
@[inline] def liftSpec {M : Type} [inst : Memory M] {α : Type}
    (m : NdResultM inst.Provenance α) : ThreadStepM M α :=
  ExceptT.mk (ITree.inl m.run)

/-- Emit an algebraic `ConcReq` event in `ThreadStepM`. -/
@[inline] def triggerConc {M : Type} [inst : Memory M] (q : ConcReq M) :
    ThreadStepM M (ConcResp q) :=
  ExceptT.mk (.vis (.inr q) (fun r => .ret (.ok r)))

/-- Algebraic request signature for `ConcurrentMemory M` operations (`spec/mem/interface.md`). -/
inductive MemReq (Prov FrameExtra : Type) : Type where
  | allocate (kind : AllocationKind) (size : Size) (align : Align)
  | deallocate (ptr : ThinPointer Prov) (kind : AllocationKind) (size : Size) (align : Align)
  | store (ptr : ThinPointer Prov) (bytes : SpecList (AbstractByte Prov))
      (align : Align) (atomicity : Atomicity)
  | storeUnwrap (ptr : ThinPointer Prov) (bytes : SpecList (AbstractByte Prov))
      (align : Align) (atomicity : Atomicity)
  | load (ptr : ThinPointer Prov) (len : Size) (align : Align) (atomicity : Atomicity)
  | atomicRmw (ptr : ThinPointer Prov) (len : Size) (align : Align)
      (f : SpecList (AbstractByte Prov) → ResultPanicM (Option (SpecList (AbstractByte Prov))))
  | isDereferenceable (ptr : ThinPointer Prov) (len : Size)
  | dereferenceable (ptr : ThinPointer Prov) (len : Size)
  | retagPtr (fe : FrameExtra) (ptr : Pointer Prov) (ptrTy : PtrType)
      (fnEntry implicitWrites : Bool) (vtableLookup : ThinPointer Prov → PanicM VTable)
  | endCall (fe : FrameExtra)
  | leakCheck

@[reducible]
def MemResp (Prov FrameExtra : Type) : MemReq Prov FrameExtra → Type
  | .allocate _ _ _ => ThinPointer Prov
  | .deallocate _ _ _ _ => Unit
  | .store _ _ _ _ => Unit
  | .storeUnwrap _ _ _ _ => Unit
  | .load _ _ _ _ => SpecList (AbstractByte Prov)
  | .atomicRmw _ _ _ _ => SpecList (AbstractByte Prov)
  | .isDereferenceable _ _ => Bool
  | .dereferenceable _ _ => Unit
  | .retagPtr _ _ _ _ _ _ => Pointer Prov × FrameExtra
  | .endCall _ => Unit
  | .leakCheck => Unit

/-- Effect signature for memory operations (`MemReq` / `MemResp`). -/
def MemSig (Prov FrameExtra : Type) : EffectSig :=
  ⟨MemReq Prov FrameExtra, MemResp Prov FrameExtra⟩

/-- Algebraic request signature for integer-pointer provenance casts (`spec/mem/intptrcast.md`). -/
inductive CastReq (Prov : Type) : Type where
  | expose (ptr : ThinPointer Prov)
  | int2ptr (addr : Int)

@[reducible]
def CastResp (Prov : Type) : CastReq Prov → Type
  | .expose _ => Unit
  | .int2ptr _ => ThinPointer Prov

/-- Effect signature for integer-pointer cast operations (`CastReq` / `CastResp`). -/
def CastSig (Prov : Type) : EffectSig :=
  ⟨CastReq Prov, CastResp Prov⟩

/-- Combined memory + provenance-cast effect signature for `SharedMem M`. -/
abbrev MemCastSig (M : Type) [inst : Memory M] : EffectSig :=
  MemSig inst.Provenance inst.FrameExtra ⊕ₑ CastSig inst.Provenance

/-- Full uninterpreted effect signature for pure-language single-thread execution:
`ThreadStepSig M` (`MiniRustSig ⊕ₑ ConcSig`) on the left (providing `HasPanic`) plus
`MemSig ⊕ₑ CastSig`. -/
abbrev LangStepSig (M : Type) [inst : Memory M] : EffectSig :=
  ThreadStepSig M ⊕ₑ MemCastSig M

/-- Monadic stack for pure-language single-thread transitions (`Thread.stepLang`) with zero memory
state. -/
abbrev LangStepM (M : Type) [inst : Memory M] :=
  ExceptT TerminationInfo (ITree (LangStepSig M))

/-- Split-step memory request signature adding `beginNa*` and `endAccess` around `MemReq`. -/
inductive RaceMemReq (Prov FrameExtra : Type) : Type where
  | beginNaStore (ptr : ThinPointer Prov) (bytes : SpecList (AbstractByte Prov)) (align : Align)
  | beginNaStoreUnwrap (ptr : ThinPointer Prov) (bytes : SpecList (AbstractByte Prov))
      (align : Align)
  | beginNaLoad (ptr : ThinPointer Prov) (len : Size) (align : Align)
  | endAccess (tok : AccessId)
  | base (q : MemReq Prov FrameExtra)

@[reducible]
def RaceMemResp (Prov FrameExtra : Type) : RaceMemReq Prov FrameExtra → Type
  | .beginNaStore _ _ _ => Option AccessId
  | .beginNaStoreUnwrap _ _ _ => Option AccessId
  | .beginNaLoad _ _ _ => SpecList (AbstractByte Prov) × Option AccessId
  | .endAccess _ => Unit
  | .base q => MemResp Prov FrameExtra q

/-- Effect signature for split-step race-checking memory operations. -/
def RaceMemSig (Prov FrameExtra : Type) : EffectSig :=
  ⟨RaceMemReq Prov FrameExtra, RaceMemResp Prov FrameExtra⟩

/-- Combined split-step memory + provenance-cast effect signature. -/
abbrev RaceMemCastSig (M : Type) [inst : Memory M] : EffectSig :=
  RaceMemSig inst.Provenance inst.FrameExtra ⊕ₑ CastSig inst.Provenance

/-- Concurrency request signature extended with cooperative scheduler `.yield` (emitted between
`beginNa*` and `endAccess` during non-atomic loads/stores). -/
inductive RaceConcReq (M : Type) [Memory M] : Type where
  | yield
  | base (q : ConcReq M)

@[reducible]
def RaceConcResp {M : Type} [Memory M] : RaceConcReq M → Type
  | .yield => Unit
  | .base q => ConcResp q

/-- Effect signature for concurrency operations plus `.yield`. -/
def RaceConcSig (M : Type) [Memory M] : EffectSig := ⟨RaceConcReq M, RaceConcResp⟩

/-- Combined effect signature for split-step execution
(`MiniRustSig ⊕ₑ RaceConcSig ⊕ₑ RaceMemCastSig`). -/
abbrev RaceLangSig (M : Type) [inst : Memory M] : EffectSig :=
  (MiniRustSig inst.Provenance ⊕ₑ RaceConcSig M) ⊕ₑ RaceMemCastSig M

/-- Suspended continuation of a thread paused mid-step at a non-atomic `.yield`. -/
abbrev PendingStep (M : Type) [Memory M] : Type :=
  ITree (RaceLangSig M) (Except TerminationInfo (Thread M))

/-- Multi-threaded scheduler pool and lock table managed by the concurrency handler. -/
structure SchedulerPool (M : Type) [inst : Memory M] where
  threads : SpecList (Thread M)
  pending : SpecList (Option (PendingStep M))
  active_thread : ThreadId
  locks : SpecList LockState

/-- Full MiniRust Abstract Machine state (`spec/lang/machine.md`), extended with per-thread
suspended continuations (`pending`) for split-step SC-DRF data race detection. -/
structure Machine (M : Type) [inst : Memory M] where
  prog : Program
  mem : ConcurrentMemory M
  intptrcast : IntPtrCast inst.Provenance
  threads : SpecList (Thread M)
  pending : SpecList (Option (PendingStep M))
  active_thread : ThreadId
  locks : SpecList LockState
  global_ptrs : SpecMap GlobalName (ThinPointer inst.Provenance)
  fn_ptrs : SpecMap FnName (ThinPointer inst.Provenance)
  vtable_ptrs : SpecMap VTableName (ThinPointer inst.Provenance)
  stdout : DynWrite
  stderr : DynWrite

namespace StackFrame

def jumpToBlock {M : Type} [Memory M] (self : StackFrame M) (b : BbName) : StackFrame M :=
  { self with next_block := b, next_stmt := 0 }

def storageDead {M : Type} [inst : Memory M]
    (self : StackFrame M) (mem : ConcurrentMemory M) (loc : LocalName) :
    ResultPanicM (StackFrame M × ConcurrentMemory M) := do
  let ty ← liftM (self.func.locals.indexAtM loc)
  let lay ← liftM (ty.layout inst.T)
  let pointee_size ← liftM (lay.expectSize "WF ensures all locals are sized")
  let pointee_align ← liftM (lay.expectAlign "WF ensures all locals are sized")
  let (removed, locals') := self.locals.remove loc
  let mem' ← match removed with
    | some ptr => mem.deallocate ptr .Stack pointee_size pointee_align
    | none => pure mem
  return ({ self with locals := locals' }, mem')

def storageLive {M : Type} [inst : Memory M]
    (self : StackFrame M) (mem : ConcurrentMemory M) (loc : LocalName) :
    NdResultM inst.Provenance (StackFrame M × ConcurrentMemory M) := do
  let (frame1, mem1) ← liftM (self.storageDead mem loc)
  let ty ← liftM (frame1.func.locals.indexAtM loc)
  let lay ← liftM (ty.layout inst.T)
  let pointee_size ← liftM (lay.expectSize "WF ensures all locals are sized")
  let pointee_align ← liftM (lay.expectAlign "WF ensures all locals are sized")
  let (ptr, mem2) ← mem1.allocate .Stack pointee_size pointee_align
  let locals' := frame1.locals.insertOnly loc ptr
  return ({ frame1 with locals := locals' }, mem2)

end StackFrame

namespace Thread

def curFrame {M : Type} [Memory M] (self : Thread M) : PanicM (StackFrame M) :=
  (SpecList.last self.stack).unwrapM "Thread.curFrame called on empty stack"

def mutateCurFrame {M : Type} [Memory M]
    {m : Type → Type} [Monad m] [MonadLiftT PanicM m] {O : Type}
    (self : Thread M) (f : StackFrame M → m (O × StackFrame M)) : m (O × Thread M) := do
  if self.stack.isEmpty then
    liftM (specPanic "`mutate_cur_frame` called on empty stack!")
  else
    let last_idx := SpecList.len self.stack - 1
    let (out, stack') ← SpecList.mutateAtM self.stack last_idx f
    return (out, { self with stack := stack' })

end Thread

namespace GlobalEnv

def fnFromPtr {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : Value inst.Provenance) : ResultPanicM Function := do
  match ptr with
  | .Ptr { thin_pointer := thin_ptr, metadata := metaOpt } =>
    if metaOpt.isSome then
      throwUb "invalid pointer for function lookup"
    let some (func_name, _) :=
        self.fn_ptrs.entries.find? (fun (_, fn_ptr) => fn_ptr == thin_ptr)
      | throwUb "invalid pointer for function lookup"
    liftM (self.prog.functions.indexAtM func_name)
  | _ => throwUb "trying to look up a function based on a non-pointer value"

def vtableFromPtr {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) : ResultPanicM VTable := do
  let some (vtable_name, _) :=
      self.vtable_ptrs.entries.find? (fun (_, vtable_ptr) => vtable_ptr == ptr)
    | throwUb "invalid pointer for vtable lookup"
  liftM (self.prog.vtables.indexAtM vtable_name)

def vtableLookup {M : Type} [inst : Memory M] (self : GlobalEnv M) :
    ThinPointer inst.Provenance → PanicM VTable :=
  fun ptr => do
    let (name, _) ←
      (self.vtable_ptrs.entries.find? (fun (_, vtable_ptr) => vtable_ptr == ptr)).unwrapM
        "vtable_lookup: invalid vtable pointer"
    self.prog.vtables.indexAtM name

def computeSize {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (layout : LayoutStrategy) (metaOpt : Option (PointerMeta inst.Provenance)) :
    PanicM Size := do
  let (size, _) ← layout.computeSizeAndAlign metaOpt self.vtableLookup
  return size

def computeAlign {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (layout : LayoutStrategy) (metaOpt : Option (PointerMeta inst.Provenance)) :
    PanicM Align := do
  let (_, align) ← layout.computeSizeAndAlign metaOpt self.vtableLookup
  return align

def checkPtrMetadata {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (metaOpt : Option (PointerMeta inst.Provenance)) (kind : PointerMetaKind) :
    ResultPanicM Unit := do
  match metaOpt, kind with
  | none, .None => pure ()
  | some (.ElementCount num), .ElementCount =>
    ensureElseUb ((IntType.usizeTy inst.T).canRepresent num) "Value::Int: invalid integer value"
  | some (.VTablePointer ptr), .VTablePointer trait_name =>
    ensureElseUb (SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize inst.T))
      "Value::Ptr: pointer out-of-bounds"
    let vtable ← self.vtableFromPtr ptr
    ensureElseUb (vtable.trait_name == trait_name) "Value::Ptr: invalid vtable in metadata"
  | _, _ => throwUb "Value::Ptr: invalid metadata"

def checkPtr {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) : ResultPanicM Unit := do
  ensureElseUb (SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize inst.T))
    "Value::Ptr: pointer out-of-bounds"
  checkPtrMetadata self ptr.metadata ptr_ty.metaKind
  if let some pointee := ptr_ty.safePointee then
    let size ← liftM (self.computeSize pointee.layout ptr.metadata)
    let align ← liftM (self.computeAlign pointee.layout ptr.metadata)
    ensureElseUb (SpecInt.inBounds size.bytes .Signed (Target.ptrSize inst.T))
      "Value::Ptr: total size exeeds isize::MAX"
    ensureElseUb (ptr.thin_pointer.addr != 0) "Value::Ptr: null safe pointer"
    ensureElseUb (align.isAligned ptr.thin_pointer.addr) "Value::Ptr: unaligned safe pointer"
    ensureElseUb pointee.inhabited "Value::Ptr: safe pointer to uninhabited type"
  else if let .VTablePtr trait_name := ptr_ty then
    let vtable ← self.vtableFromPtr ptr.thin_pointer
    ensureElseUb (vtable.trait_name == trait_name) "Value::Ptr: invalid vtable in metadata"
  else if let .FnPtr := ptr_ty then
    ensureElseUb (ptr.thin_pointer.addr != 0) "Value::Ptr: null function pointer"

mutual
  def checkValue {M : Type} [inst : Memory M] (self : GlobalEnv M)
      (value : Value inst.Provenance) (ty : Ty) : ResultPanicM Unit := do
    match value, ty with
    | .Int i, .Int int_ty =>
      ensureElseUb (int_ty.canRepresent i) "Value::Int: invalid integer value"
    | .Bool _, .Bool => pure ()
    | .Ptr ptr, .Ptr ptr_ty => checkPtr self ptr ptr_ty
    | val, .PatternedPrim innerTy pat =>
      checkValue self val innerTy
      match val, pat with
      | .Int i, .PatternedInt niches =>
        ensureElseUb (!(niches.any (fun (s, e) => s ≤ i && i < e)))
          "Value::Int: integer value in niche"
      | .Ptr ptr, .PatternedPtrNonNull =>
        ensureElseUb (ptr.thin_pointer.addr != 0) "Value::Ptr: null non-null raw pointer"
      | _, _ => liftM (specPanic "Value: value does not match pattern")
    | .Tuple vals, .Tuple sized_fields _ unsized_field =>
      liftM (assertM unsized_field.isNone
        "Value: unsized structs cannot be represented as values")
      ensureElseUb (SpecList.len vals == SpecList.len sized_fields)
        "Value::Tuple: invalid number of fields"
      checkTupleFields self vals sized_fields
    | .Tuple vals, .Array elem count =>
      ensureElseUb (SpecList.len vals == count) "Value::Tuple: invalid number of elements"
      checkArrayVals self elem vals
    | .Union chunk_data, .Union _ chunks _ _ =>
      ensureElseUb (SpecList.len chunk_data == SpecList.len chunks)
        "Value::Union: invalid chunk size"
      for (data, (_, csize)) in chunk_data.zip chunks do
        ensureElseUb (SpecList.len data == csize.bytes) "Value::Union: invalid chunk data"
    | .Variant discriminant data, .Enum variants _ _ _ _ =>
      match hvar : variants.get discriminant with
      | none => throwUb "Value::Variant: invalid discrimant"
      | some ⟨vty, _vtagger⟩ =>
        have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
        checkValue self data vty
    | _, .Slice _ => liftM (specPanic "Value: slices cannot be represented as values")
    | _, .TraitObject _ =>
      liftM (specPanic "Value: trait objects cannot be represented as values")
    | _, _ => liftM (specPanic "Value: value does not match type")
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def checkTupleFields {M : Type} [inst : Memory M] (self : GlobalEnv M) :
      List (Value inst.Provenance) → (fields : List (Offset × Ty)) → ResultPanicM Unit
    | [], _ => pure ()
    | _, [] => pure ()
    | v :: vs, (_, fty) :: rest => do
      checkValue self v fty
      checkTupleFields self vs rest
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def checkArrayVals {M : Type} [inst : Memory M] (self : GlobalEnv M)
      (elem : Ty) : (vals : List (Value inst.Provenance)) → ResultPanicM Unit
    | [] => pure ()
    | v :: vs => do
      checkValue self v elem
      checkArrayVals self elem vs
  termination_by vals => (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

def typedStore {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance) (ty : Ty)
    (align : Align) (atomicity : Atomicity) : ResultPanicM (ConcurrentMemory M) := do
  let ok ← liftM (ResultPanicM.isOk (self.checkValue val ty))
  liftM (assertM ok "trying to store ill-formed value for type")
  let bytes ← liftM (ty.encode inst.T val)
  mem.store ptr bytes align atomicity

end GlobalEnv

namespace Machine

@[inline] def toGlobalEnv {M : Type} [Memory M] (self : Machine M) : GlobalEnv M := {
  prog := self.prog
  global_ptrs := self.global_ptrs
  fn_ptrs := self.fn_ptrs
  vtable_ptrs := self.vtable_ptrs
  stdout := self.stdout
  stderr := self.stderr
}

@[inline] def toSchedulerPool {M : Type} [Memory M] (self : Machine M) : SchedulerPool M := {
  threads := self.threads
  pending := self.pending
  active_thread := self.active_thread
  locks := self.locks
}

end Machine

end

end MiniRust
