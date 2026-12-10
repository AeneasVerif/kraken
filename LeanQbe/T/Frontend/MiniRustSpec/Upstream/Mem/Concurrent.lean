/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Interface

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- Thread identifier indexing into the machine's thread list (`spec/mem/concurrent.md`). -/
abbrev ThreadId := Int

/-- Monotonic identifier for an in-flight non-atomic memory access. -/
abbrev AccessId := Nat

/-- Atomicity classification of a memory access. -/
inductive Atomicity where
  | Atomic
  | None
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Kind of memory access for data race detection. -/
inductive AccessType where
  | Store
  | Load
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Recorded in-flight memory access for split-step SC-DRF data race detection. -/
structure Access where
  ty : AccessType
  atomicity : Atomicity
  alloc_id : AllocId
  addr : Address
  len : Size
  deriving Repr, BEq, DecidableEq, Ord

namespace Access

def races (self other : Access) : Bool :=
  if self.ty == .Load && other.ty == .Load then false
  else if self.atomicity == .Atomic && other.atomicity == .Atomic then false
  else if self.alloc_id != other.alloc_id then false
  else if self.len.isZero || other.len.isZero then false
  else
    let end_addr := self.addr + self.len.bytes
    let other_end_addr := other.addr + other.len.bytes
    end_addr > other.addr && other_end_addr > self.addr

end Access

/-- Concurrency/data-race wrapper around any `Memory` implementation.
Tracks currently in-progress non-atomic accesses (`active_accesses`) across scheduler yields
for exact SC-DRF data race detection (`beginNa*` → `yield` → `endAccess`). -/
structure ConcurrentMemory (M : Type) where
  memory : M
  active_accesses : SpecList (AccessId × Access)
  next_access_id : AccessId
  deriving Repr, BEq

instance {M : Type} [Inhabited M] : Inhabited (ConcurrentMemory M) where
  default := { memory := default, active_accesses := [], next_access_id := 0 }

namespace ConcurrentMemory

def new {M : Type} [inst : Memory M] (params : inst.Params) : ConcurrentMemory M :=
  { memory := inst.new params, active_accesses := [], next_access_id := 0 }

def allocate {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (kind : AllocationKind) (size : Size) (align : Align) :
    NdResultM inst.Provenance (ThinPointer inst.Provenance × ConcurrentMemory M) := do
  let (ptr, mem') ← inst.allocate self.memory kind size align
  return (ptr, { self with memory := mem' })

def deallocate {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (kind : AllocationKind) (size : Size) (align : Align) :
    ResultPanicM (ConcurrentMemory M) := do
  let mem' ← inst.deallocate self.memory ptr kind size align
  if let some prov := ptr.provenance then
    let id := inst.allocId prov
    if self.active_accesses.any (fun (_, other) => other.alloc_id == id) then
      throwUb "Data race"
  return { self with memory := mem' }

/-- Begin a non-atomic store: perform the underlying store, check for data races against
in-flight accesses, and (for non-zero sizes) register an active write lock token. -/
def beginNaStore {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (bytes : SpecList (AbstractByte inst.Provenance))
    (align : Align) :
    ResultPanicM (Option AccessId × ConcurrentMemory M) := do
  let len ← liftM ((Size.fromBytes bytes.len).unwrapM
    "ConcurrentMemory.beginNaStore: negative bytes length")
  let mem' ← inst.store self.memory ptr bytes align
  if len.isZero then
    return (none, { self with memory := mem' })
  let some prov := ptr.provenance
    | liftM (specPanic "ConcurrentMemory.beginNaStore: non-zero store without provenance")
  let access : Access := {
    ty := .Store
    atomicity := .None
    alloc_id := inst.allocId prov
    addr := ptr.addr
    len := len
  }
  if self.active_accesses.any (fun (_, other) => access.races other) then
    throwUb "Data race"
  let tok := self.next_access_id
  return (some tok, {
    memory := mem'
    active_accesses := self.active_accesses.push (tok, access)
    next_access_id := tok + 1
  })

/-- Begin a non-atomic load: perform the underlying load, check for data races against
in-flight stores, and (for non-zero sizes) register an active read lock token. -/
def beginNaLoad {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    ResultPanicM
      (SpecList (AbstractByte inst.Provenance) × Option AccessId × ConcurrentMemory M) := do
  let (bytes, mem') ← inst.load self.memory ptr len align
  if len.isZero then
    return (bytes, none, { self with memory := mem' })
  let some prov := ptr.provenance
    | liftM (specPanic "ConcurrentMemory.beginNaLoad: non-zero load without provenance")
  let access : Access := {
    ty := .Load
    atomicity := .None
    alloc_id := inst.allocId prov
    addr := ptr.addr
    len := len
  }
  if self.active_accesses.any (fun (_, other) => access.races other) then
    throwUb "Data race"
  let tok := self.next_access_id
  return (bytes, some tok, {
    memory := mem'
    active_accesses := self.active_accesses.push (tok, access)
    next_access_id := tok + 1
  })

/-- Finish an in-flight non-atomic load or store, releasing its active access lock token. -/
def endAccess {M : Type} [Memory M] (self : ConcurrentMemory M) (tok : AccessId) :
    ResultPanicM (ConcurrentMemory M) := do
  if !(self.active_accesses.any (fun (id, _) => id == tok)) then
    liftM (specPanic "ConcurrentMemory.endAccess: unknown access token")
  let active' := self.active_accesses.filter (fun (id, _) => id != tok)
  return { self with active_accesses := active' }

/-- Perform a single-step atomic store, checking for data races against any overlapping
in-flight non-atomic load or store. -/
def atomicStore {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (bytes : SpecList (AbstractByte inst.Provenance))
    (align : Align) :
    ResultPanicM (ConcurrentMemory M) := do
  let len ← liftM ((Size.fromBytes bytes.len).unwrapM
    "ConcurrentMemory.atomicStore: negative bytes length")
  let mem' ← inst.store self.memory ptr bytes align
  if len.isZero then
    return { self with memory := mem' }
  let some prov := ptr.provenance
    | liftM (specPanic "ConcurrentMemory.atomicStore: non-zero store without provenance")
  let access : Access := {
    ty := .Store
    atomicity := .Atomic
    alloc_id := inst.allocId prov
    addr := ptr.addr
    len := len
  }
  if self.active_accesses.any (fun (_, other) => access.races other) then
    throwUb "Data race"
  return { self with memory := mem' }

/-- Perform a single-step atomic load, checking for data races against any overlapping
in-flight non-atomic store. -/
def atomicLoad {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    ResultPanicM (SpecList (AbstractByte inst.Provenance) × ConcurrentMemory M) := do
  let (bytes, mem') ← inst.load self.memory ptr len align
  if len.isZero then
    return (bytes, { self with memory := mem' })
  let some prov := ptr.provenance
    | liftM (specPanic "ConcurrentMemory.atomicLoad: non-zero load without provenance")
  let access : Access := {
    ty := .Load
    atomicity := .Atomic
    alloc_id := inst.allocId prov
    addr := ptr.addr
    len := len
  }
  if self.active_accesses.any (fun (_, other) => access.races other) then
    throwUb "Data race"
  return (bytes, { self with memory := mem' })

/-- Perform a single-step atomic read-modify-write (CAS / FetchAndOp).
If `f before_bytes` returns `none` (failing CAS), no store is performed so a failing CAS
does not race with concurrent non-atomic loads. -/
def atomicRmw {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align)
    (f : SpecList (AbstractByte inst.Provenance) →
      ResultPanicM (Option (SpecList (AbstractByte inst.Provenance)))) :
    ResultPanicM (SpecList (AbstractByte inst.Provenance) × ConcurrentMemory M) := do
  let (before_bytes, mem1) ← self.atomicLoad ptr len align
  let nextOpt ← f before_bytes
  match nextOpt with
  | none => return (before_bytes, mem1)
  | some next_bytes =>
    let mem2 ← mem1.atomicStore ptr next_bytes align
    return (before_bytes, mem2)

/-- Direct single-step store (used during `Machine.new` global initialization and atomic
stores). -/
def store {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (bytes : SpecList (AbstractByte inst.Provenance))
    (align : Align) (_atomicity : Atomicity) :
    ResultPanicM (ConcurrentMemory M) :=
  self.atomicStore ptr bytes align

/-- Direct single-step load. -/
def load {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) (_atomicity : Atomicity) :
    ResultPanicM (SpecList (AbstractByte inst.Provenance) × ConcurrentMemory M) :=
  self.atomicLoad ptr len align

/-- Replace memory contents with `AbstractByte.Uninit` (`spec/lang/step/statements.md`). -/
def deinit {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    ResultPanicM (ConcurrentMemory M) :=
  self.store ptr (List.replicate len.bytesNat .Uninit) align .None

def isDereferenceable {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Size) : PanicM Bool :=
  inst.is_dereferenceable self.memory ptr len

def dereferenceable {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Size) : ResultPanicM Unit :=
  inst.dereferenceable self.memory ptr len

def signedDereferenceable {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (len : Int) : ResultPanicM Unit :=
  Memory.signedDereferenceable self.memory ptr len

def retagPtr {M : Type} [inst : Memory M] (self : ConcurrentMemory M)
    (frame_extra : inst.FrameExtra) (ptr : Pointer inst.Provenance)
    (ptr_type : PtrType) (fn_entry : Bool) (fn_implicit_writes : Bool)
    (vtable_lookup : ThinPointer inst.Provenance → PanicM VTable) :
    ResultPanicM (Pointer inst.Provenance × ConcurrentMemory M × inst.FrameExtra) := do
  let (ptr', mem', fe') ←
    inst.retag_ptr self.memory frame_extra ptr ptr_type fn_entry fn_implicit_writes vtable_lookup
  return (ptr', { self with memory := mem' }, fe')

def endCall {M : Type} [inst : Memory M] (self : ConcurrentMemory M) (extra : inst.FrameExtra) :
    ResultPanicM (ConcurrentMemory M) := do
  let mem' ← inst.end_call self.memory extra
  return { self with memory := mem' }

def leakCheck {M : Type} [inst : Memory M] (self : ConcurrentMemory M) : ResultPanicM Unit :=
  inst.leak_check self.memory

end ConcurrentMemory

end

end MiniRust
