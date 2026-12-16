/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Representation
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.WellFormed
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Pointer
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Basic

set_option autoImplicit false

namespace MiniRust

open Specr

section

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

end

section

@[expose] public section

mutual
  /-- Check whether two types have compatible ABIs in function calls
  (`spec/lang/step/terminators.md`). -/
  def checkAbiCompatibility (caller callee : Ty) : PanicM Bool := do
    match caller, callee with
    | .PatternedPrim caller_ty _, callee' => checkAbiCompatibility caller_ty callee'
    | caller', .PatternedPrim callee_ty _ => checkAbiCompatibility caller' callee_ty
    | .Int caller_int, .Int callee_int => return caller_int == callee_int
    | .Bool, .Bool => return true
    | .Ptr caller_ptr, .Ptr callee_ptr => return caller_ptr.metaKind == callee_ptr.metaKind
    | .Tuple cFields cHead cUnsized, .Tuple kFields kHead kUnsized =>
      let (caller_size, caller_align) := cHead.headSizeAndAlign
      let (callee_size, callee_align) := kHead.headSizeAndAlign
      assertM cUnsized.isNone "wf ensures all arugments are sized"
      assertM kUnsized.isNone "wf ensures all arugments are sized"
      if cFields.length != kFields.length then
        return false
      let fieldsOk ← checkFieldsAbi cFields kFields
      return fieldsOk && caller_size == callee_size && caller_align == callee_align
    | .Array cElem cCount, .Array kElem kCount =>
      let elemOk ← checkAbiCompatibility cElem kElem
      return elemOk && cCount == kCount
    | .Union cFields cChunks cSize cAlign, .Union kFields kChunks kSize kAlign =>
      if cFields.length != kFields.length then
        return false
      let fieldsOk ← checkFieldsAbi cFields kFields
      return fieldsOk && cChunks == kChunks && cSize == kSize && cAlign == kAlign
    | .Enum ⟨cEntries⟩ cDiscTy cDisc cSize cAlign,
      .Enum ⟨kEntries⟩ kDiscTy kDisc kSize kAlign =>
      if cEntries.length != kEntries.length then
        return false
      let varsOk ← checkVariantsAbi cEntries kEntries
      return varsOk && cDisc == kDisc && cDiscTy == kDiscTy && cSize == kSize && cAlign == kAlign
    | _, _ => return false
  termination_by sizeOf caller + sizeOf callee
  decreasing_by all_goals (simp_wf; omega)

  /-- Field-by-field helper for `checkAbiCompatibility`. -/
  def checkFieldsAbi (cFields kFields : List (Offset × Ty)) : PanicM Bool :=
    match cFields, kFields with
    | [], [] => return true
    | (cOff, cTy) :: cRest, (kOff, kTy) :: kRest => do
      if cOff != kOff then
        return false
      let ok ← checkAbiCompatibility cTy kTy
      if !ok then
        return false
      checkFieldsAbi cRest kRest
    | _, _ => return false
  termination_by sizeOf cFields + sizeOf kFields
  decreasing_by all_goals (simp_wf; omega)

  /-- Enum-variant helper for `checkAbiCompatibility`. -/
  def checkVariantsAbi (cEntries kEntries : List (_root_.Int × Variant)) : PanicM Bool :=
    match cEntries with
    | [] => return true
    | (disc, ⟨cVarTy, cVarTagger⟩) :: rest =>
      match h : kEntries.find? (fun (ek, _) => compare ek disc == .eq) with
      | none => return false
      | some (_ek, ⟨kVarTy, kVarTagger⟩) => do
        have _hlt := list_find?_sizeOf_lt (fun (ek, _) => compare ek disc == .eq) kEntries h
        let ok ← checkAbiCompatibility cVarTy kVarTy
        if !(ok && cVarTagger == kVarTagger) then
          return false
        checkVariantsAbi rest kEntries
  termination_by sizeOf cEntries + sizeOf kEntries
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *
      simp_wf; omega
end

/-- Wake all threads blocked on joining `finished`. -/
def wakeJoinersAux {M : Type} [Memory M] (finished : ThreadId) :
    List (Thread M) → List (Thread M)
  | [] => []
  | t :: ts =>
    if t.state == .BlockedOnJoin finished then
      { t with state := .Enabled } :: wakeJoinersAux finished ts
    else
      t :: wakeJoinersAux finished ts

namespace GlobalEnv

def evalCountOnes (operand : Int) (int_ty : IntType) : PanicM Int := do
  let mut ones : Int := 0
  let mut remaining_bits := operand
  for _ in List.range int_ty.size.bits.toNat do
    ones := ones + SpecInt.bitAnd remaining_bits 1
    remaining_bits ← SpecInt.shrM remaining_bits 1
  return ones

def evalIntUnOp (op : IntUnOp) (operand : Int) (operand_ty : IntType) : ResultPanicM Int := do
  match op with
  | .Neg => return operand_ty.bringInBounds (-operand)
  | .BitNot => return operand_ty.bringInBounds (SpecInt.bitNot operand)
  | .CountOnes => liftM (evalCountOnes operand operand_ty)

def evalIntBinOp (op : IntBinOp) (left right : Int) (left_ty : IntType) : ResultPanicM Int := do
  match op with
  | .Add => return left + right
  | .AddUnchecked =>
    let result := left + right
    if !left_ty.canRepresent result then
      throwUb "overflow in unchecked add"
    return result
  | .Sub => return left - right
  | .SubUnchecked =>
    let result := left - right
    if !left_ty.canRepresent result then
      throwUb "overflow in unchecked sub"
    return result
  | .Mul => return left * right
  | .MulUnchecked =>
    let result := left * right
    if !left_ty.canRepresent result then
      throwUb "overflow in unchecked mul"
    return result
  | .Div =>
    if right == 0 then
      throwUb "division by zero"
    let result := SpecInt.tdiv left right
    if !left_ty.canRepresent result then
      throwUb "overflow in division"
    return result
  | .DivExact =>
    if right == 0 then
      throwUb "division by zero"
    let result := SpecInt.tdiv left right
    if !left_ty.canRepresent result then
      throwUb "overflow in division"
    if SpecInt.tmod left right != 0 then
      throwUb "non-zero remainder in exact division"
    return result
  | .Rem =>
    if right == 0 then
      throwUb "modulus of remainder is zero"
    if !left_ty.canRepresent (SpecInt.tdiv left right) then
      throwUb "overflow in remainder"
    return SpecInt.tmod left right
  | .Shl | .Shr =>
    let bits := left_ty.size.bits
    let offset := SpecInt.remEuclid right bits
    match op with
    | .Shl => liftM (SpecInt.shlM left offset)
    | .Shr => liftM (SpecInt.shrM left offset)
    | _ => liftM (specPanic "unreachable")
  | .ShlUnchecked | .ShrUnchecked =>
    let bits := left_ty.size.bits
    if right < 0 || right ≥ bits then
      throwUb "overflow in unchecked shift"
    match op with
    | .ShlUnchecked => liftM (SpecInt.shlM left right)
    | .ShrUnchecked => liftM (SpecInt.shrM left right)
    | _ => liftM (specPanic "unreachable")
  | .BitAnd => return SpecInt.bitAnd left right
  | .BitOr => return SpecInt.bitOr left right
  | .BitXor => return SpecInt.bitXor left right

def evalRelOp {Prov : Type} (rel : RelOp) (ord : Ordering) : Value Prov × Ty :=
  match rel with
  | .Lt => (.Bool (ord == .lt), .Bool)
  | .Gt => (.Bool (ord == .gt), .Bool)
  | .Le => (.Bool (ord != .gt), .Bool)
  | .Ge => (.Bool (ord != .lt), .Bool)
  | .Eq => (.Bool (ord == .eq), .Bool)
  | .Ne => (.Bool (ord != .eq), .Bool)
  | .Cmp =>
    let val : Int := match ord with
      | .lt => -1
      | .eq => 0
      | .gt => 1
    (.Int val, .Int IntType.I8)

def comparePtr {Prov : Type} (left right : Pointer Prov) : PanicM Ordering := do
  let thin_cmp := compare left.thin_pointer.addr right.thin_pointer.addr
  let meta_cmp ← match left.metadata, right.metadata with
    | none, none => pure .eq
    | some (.ElementCount l), some (.ElementCount r) => pure (compare l r)
    | some (.VTablePointer l), some (.VTablePointer r) => pure (compare l.addr r.addr)
    | _, _ => specPanic "unmatching metadata in wide pointer comparasion"
  return if thin_cmp != .eq then thin_cmp else meta_cmp

def ptrOffsetWrapping {M : Type} [inst : Memory M] (_self : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (offset : Int) : ThinPointer inst.Provenance :=
  ptr.wrappingOffset inst.T offset

/-- Convert a compile-time `Constant` to its runtime `Value`
(`spec/lang/step/expressions.md`). -/
def evalConstant {M : Type} [inst : Memory M] (self : GlobalEnv M) (constant : Constant) :
    ResultPanicM (Value inst.Provenance) := do
  match constant with
  | .Int i => return .Int i
  | .Bool b => return .Bool b
  | .GlobalPointer relocation =>
    let ptr ← liftM (self.global_ptrs.indexAtM relocation.name)
    return .Ptr ((ptr.wrappingOffset inst.T relocation.offset.bytes).widen none)
  | .FnPointer fn_name =>
    let ptr ← liftM (self.fn_ptrs.indexAtM fn_name)
    return .Ptr (ptr.widen none)
  | .VTablePointer vtable_name =>
    let ptr ← liftM (self.vtable_ptrs.indexAtM vtable_name)
    return .Ptr (ptr.widen none)
  | .PointerWithoutProvenance addr =>
    return .Ptr (ThinPointer.mk addr none |>.widen none)

/-- Create a new stack frame and verify calling-convention and ABI compatibility
(`spec/lang/step/terminators.md`). -/
def createFrame {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem0 : ConcurrentMemory M)
    (func : Function) (stack_pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    NdResultM inst.Provenance (StackFrame M × ConcurrentMemory M) := do
  let frame0 : StackFrame M := {
    func := func
    locals := SpecMap.empty
    stack_pop_action := stack_pop_action
    next_block := func.start
    next_stmt := 0
    extra := inst.new_call
  }
  let (frame1, mem1) ← frame0.storageLive mem0 func.ret
  let mut frame := frame1
  let mut mem := mem1
  for arg_local in func.args do
    (frame, mem) ← frame.storageLive mem arg_local
  if caller_conv != func.calling_convention then
    throwUb "call ABI violation: calling conventions are not the same"
  let callee_ret_ty ← liftM (func.locals.indexAtM func.ret)
  let retCompat ← liftM (checkAbiCompatibility caller_ret_ty callee_ret_ty)
  if !retCompat then
    throwUb "call ABI violation: return types are not compatible"
  if SpecList.len func.args != SpecList.len caller_args then
    throwUb "call ABI violation: number of arguments does not agree"
  for (callee_local, (caller_val, caller_ty)) in func.args.zip caller_args do
    let callee_arg_ty ← liftM (func.locals.indexAtM callee_local)
    let argCompat ← liftM (checkAbiCompatibility caller_ty callee_arg_ty)
    if !argCompat then
      throwUb "call ABI violation: argument types are not compatible"
    let caller_lay ← liftM (caller_ty.layout inst.T)
    let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
    let local_ptr ← liftM (frame.locals.indexAtM callee_local)
    mem ← liftM
      (ResultPanicM.unwrapM (self.typedStore mem local_ptr caller_val caller_ty align .None))
  return (frame, mem)

/-- Print integer and boolean arguments to `stream` (`spec/lang/step/intrinsics.md`). -/
def evalPrint {Prov : Type} (stream : DynWrite) (arguments : SpecList (Value Prov × Ty)) :
    NdResultM Prov Unit := do
  for (arg, _) in arguments do
    match arg with
    | .Int i => liftM (DynWrite.writeStr (Prov := Prov) stream s!"{i}\n")
    | .Bool b =>
      liftM (DynWrite.writeStr (Prov := Prov) stream (if b then "true\n" else "false\n"))
    | _ => throwUb "unsupported value for printing"

end GlobalEnv

namespace Machine

/-- Create a new stack frame and verify calling-convention and ABI compatibility
(`spec/lang/step/terminators.md`). -/
def createFrame {M : Type} [inst : Memory M] (self : Machine M)
    (func : Function) (stack_pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    NdResultM inst.Provenance (StackFrame M × Machine M) := do
  let (frame, mem') ←
    self.toGlobalEnv.createFrame self.mem func stack_pop_action
      caller_conv caller_ret_ty caller_args
  return (frame, { self with mem := mem' })

/-- Create a new thread executing `func` with `args` at the bottom of its stack
(`spec/lang/machine.md`). -/
def newThread {M : Type} [inst : Memory M] (self : Machine M)
    (func : Function) (args : SpecList (Value inst.Provenance × Ty)) :
    NdResultM inst.Provenance (ThreadId × Machine M) := do
  let (init_frame, self1) ← self.createFrame func .BottomOfStack .C unitTy args
  let thread : Thread M := {
    stack := [init_frame]
    state := .Enabled
    unwind_payloads := []
  }
  let thread_id : ThreadId := SpecList.len self1.threads
  return (thread_id, {
    self1 with
      threads := SpecList.push self1.threads thread
      pending := SpecList.push self1.pending none
  })

end Machine

end

end

end MiniRust
