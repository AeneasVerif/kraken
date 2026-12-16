/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Syntax

set_option autoImplicit false

namespace MiniRust

open Specr

section

@[expose] public section

/-- Allocation identifier in the basic memory model (`spec/mem/basic.md`). -/
structure AllocId where
  id : Int
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord AllocId where compare a b := compare a.id b.id

/-- Memory model interface (`spec/mem/interface.md`). -/
class Memory (M : Type) where
  T : Type
  Provenance : Type
  FrameExtra : Type
  Params : Type
  [targetInst : Target T]
  [provDecEq : DecidableEq Provenance]
  [provOrd : Ord Provenance]
  [provRepr : Repr Provenance]
  [paramsInhabited : Inhabited Params]
  allocId : Provenance → AllocId
  new : Params → M
  allocate : M → AllocationKind → Size → Align →
    NdResultM Provenance (ThinPointer Provenance × M)
  deallocate : M → ThinPointer Provenance → AllocationKind → Size → Align → ResultPanicM M
  store : M → ThinPointer Provenance → SpecList (AbstractByte Provenance) → Align →
    ResultPanicM M
  load : M → ThinPointer Provenance → Size → Align →
    ResultPanicM (SpecList (AbstractByte Provenance) × M)
  is_dereferenceable : M → ThinPointer Provenance → Size → PanicM Bool
  dereferenceable : M → ThinPointer Provenance → Size → ResultPanicM Unit :=
    fun m ptr len => do
      let ok ← liftM (is_dereferenceable m ptr len)
      ensureElseUb ok "dereferencing invalid pointer"
  retag_ptr :
    M → FrameExtra → Pointer Provenance → PtrType → Bool → Bool →
    (ThinPointer Provenance → PanicM VTable) →
    ResultPanicM (Pointer Provenance × M × FrameExtra) :=
      fun m fe ptr _ _ _ _ => pure (ptr, m, fe)
  new_call : FrameExtra
  end_call : M → FrameExtra → ResultPanicM M :=
    fun m _ => pure m
  leak_check : M → ResultPanicM Unit

attribute [instance_reducible, instance]
  Memory.targetInst Memory.provDecEq Memory.provOrd Memory.provRepr Memory.paramsInhabited

namespace Memory

/-- Derived signed dereferenceability check (`spec/mem/interface.md`). -/
def signedDereferenceable {M : Type} [inst : Memory M]
    (m : M) (ptr : ThinPointer inst.Provenance) (len : Int) : ResultPanicM Unit := do
  if len > 0 then
    let sz ← (Size.fromBytes len).unwrapM "signed_dereferenceable: negative size"
    inst.dereferenceable m ptr sz
  else
    let beginPtr : ThinPointer inst.Provenance := { ptr with addr := ptr.addr + len }
    let sz ← (Size.fromBytes (-len)).unwrapM "signed_dereferenceable: negative negated size"
    inst.dereferenceable m beginPtr sz

end Memory

end

end

section

@[expose] public section

/-- Provenance of `BasicMemory`: an allocation ID paired with optional extra metadata. -/
abbrev BasicProvenance (Extra : Type) := AllocId × Extra

/-- A single memory allocation in `BasicMemory`. -/
structure Allocation (ProvExtra AllocExtra : Type) where
  data : SpecList (AbstractByte (BasicProvenance ProvExtra))
  addr : Address
  align : Align
  kind : AllocationKind
  live : Bool
  extra : AllocExtra
  deriving Repr, BEq, Inhabited

namespace AllocationKind

def debugName : AllocationKind → String
  | .Stack => "Stack"
  | .Heap => "Heap"
  | .Global => "Global"
  | .Function => "Function"
  | .VTable => "VTable"

end AllocationKind

namespace Allocation

@[inline] def size {ProvExtra AllocExtra : Type} (self : Allocation ProvExtra AllocExtra) : Size :=
  ⟨self.data.length⟩

def overlaps {ProvExtra AllocExtra : Type} (self : Allocation ProvExtra AllocExtra)
    (other_addr : Address) (other_size : Size) : Bool :=
  let end_addr := self.addr + self.size.bytes
  let other_end_addr := other_addr + other_size.bytes
  if end_addr ≤ other_addr || other_end_addr ≤ self.addr then
    self.addr == other_addr
  else
    true

end Allocation

/-- Parameterized basic memory model (`spec/mem/basic.md`), shared with aliasing models. -/
structure BasicMemory (T : Type) (ProvExtra AllocExtra : Type) where
  allocations : SpecList (Allocation ProvExtra AllocExtra)
  deriving Repr, BEq

instance {T ProvExtra AllocExtra : Type} :
    Inhabited (BasicMemory T ProvExtra AllocExtra) := ⟨⟨[]⟩⟩

end

namespace BasicMemory

@[expose] public section

def new {T ProvExtra AllocExtra : Type} : BasicMemory T ProvExtra AllocExtra :=
  { allocations := SpecList.empty }

def allocate {T : Type} [Target T] {ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (kind : AllocationKind) (size : Size) (align : Align)
    (prov_extra : ProvExtra) (alloc_extra : AllocExtra) :
    NdResultM (BasicProvenance ProvExtra)
      (ThinPointer (BasicProvenance ProvExtra) × BasicMemory T ProvExtra AllocExtra) := do
  if !(Target.validSize T size) then
    throwUb "asking for a too large allocation"
  let distr : IntDistribution := {
    start := 1
    «end» := (2 : Int) ^ (Target.ptrSize T).bits.toNat
    divisor := align.bytes
  }
  let addr ← liftM <| pickInt (Prov := BasicProvenance ProvExtra) distr fun addr =>
    if addr ≤ 0 then false
    else if !(align.isAligned addr) then false
    else if !(SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T)) then false
    else if self.allocations.any (fun a => a.live && a.overlaps addr size) then false
    else true
  let allocation : Allocation ProvExtra AllocExtra := {
    data := List.replicate size.bytesNat .Uninit
    addr := addr
    align := align
    kind := kind
    live := true
    extra := alloc_extra
  }
  let id : AllocId := ⟨self.allocations.len⟩
  let allocations := self.allocations.push allocation
  return ({ addr := addr, provenance := some (id, prov_extra) }, { allocations := allocations })

def deallocate {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra))
    (kind : AllocationKind) (size : Size) (align : Align)
    (handle_extra : AllocExtra → ProvExtra → ResultPanicM AllocExtra) :
    ResultPanicM (BasicMemory T ProvExtra AllocExtra) := do
  let some (id, prov_extra) := ptr.provenance
    | throwUb "deallocating invalid pointer"
  let allocation ← liftM (self.allocations.indexAtM id.id)
  if !allocation.live then
    throwUb "double-free"
  if ptr.addr != allocation.addr then
    throwUb "deallocating with pointer not to the beginning of its allocation"
  if kind != allocation.kind then
    throwUb
      (s!"deallocating {allocation.kind.debugName} memory with " ++
       s!"{kind.debugName} deallocation operation")
  if size != allocation.size then
    throwUb "deallocating with incorrect size information"
  if align != allocation.align then
    throwUb "deallocating with incorrect alignment information"
  let extra' ← handle_extra allocation.extra prov_extra
  let allocation' := { allocation with live := false, extra := extra' }
  let allocations' ← liftM (self.allocations.setM id.id allocation')
  return { allocations := allocations' }

def checkPtr {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra)) (len : Size) :
    ResultPanicM (Option (AllocId × ProvExtra × Offset)) := do
  if len.isZero then
    return none
  let some (id, prov_extra) := ptr.provenance
    | throwUb "dereferencing pointer without provenance"
  let allocation ← liftM (self.allocations.indexAtM id.id)
  if !allocation.live then
    throwUb "dereferencing pointer to dead allocation"
  let offset_in_alloc := ptr.addr - allocation.addr
  if offset_in_alloc < 0 || offset_in_alloc + len.bytes > allocation.size.bytes then
    throwUb "dereferencing pointer outside the bounds of its allocation"
  let off ← liftM ((Size.fromBytes offset_in_alloc).unwrapM
    "BasicMemory.checkPtr: negative offset")
  return some (id, prov_extra, off)

/-- Total boolean dereferenceability query matching `checkPtr` without throwing `Ub`. -/
def isDereferenceable {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra)) (len : Size) :
    PanicM Bool := do
  if len.isZero then
    return true
  let some (id, _) := ptr.provenance
    | return false
  let allocation ← self.allocations.indexAtM id.id
  if !allocation.live then
    return false
  let offset_in_alloc := ptr.addr - allocation.addr
  if offset_in_alloc < 0 || offset_in_alloc + len.bytes > allocation.size.bytes then
    return false
  let _ ← (Size.fromBytes offset_in_alloc).unwrapM "BasicMemory.checkPtr: negative offset"
  return true

end

public section

theorem isOk_dereferenceable {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra)) (len : Size) :
    ResultPanicM.isOk (do let _ ← self.checkPtr ptr len; pure ()) =
      self.isDereferenceable ptr len := by
  unfold checkPtr isDereferenceable ResultPanicM.isOk ResultM.isOk
  by_cases hz : len.isZero = true
  · simp [hz]
  · have hzF : len.isZero = false := Bool.not_eq_true _ ▸ hz
    simp only [hzF, Bool.false_eq_true, ↓reduceIte]
    cases ptr.provenance with
    | none => rfl
    | some pair =>
      rcases pair with ⟨id, prov_extra⟩
      dsimp only
      cases hal : self.allocations.indexAtM id.id with
      | vis q k =>
        cases q with
        | panic msg =>
          dsimp [MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, ITree.liftPanic,
            HasPanic.mkPanic, Bind.bind, Monad.toBind, ExceptT.bind, ExceptT.bindCont,
            ExceptT.run, ITree.bind]
          exact congrArg (ITree.vis (E := PanicSig) (PanicReq.panic msg))
            (funext fun r => Empty.elim r)
      | ret allocation =>
        have hl1 :
            (liftM (ITree.ret allocation : PanicM _) : ResultPanicM _) = pure allocation := rfl
        rw [hl1]
        simp only [pure_bind]
        change ITree.bind _ _ = ITree.bind (ITree.ret allocation) _
        dsimp only [ITree.bind]
        cases hlive : allocation.live
        · rfl
        · by_cases hb : (ptr.addr - allocation.addr < 0 ||
              ptr.addr - allocation.addr + len.bytes > allocation.size.bytes) = true
          · simp only [hb, ↓reduceIte]; rfl
          · have hbF : (ptr.addr - allocation.addr < 0 ||
                ptr.addr - allocation.addr + len.bytes > allocation.size.bytes) = false :=
              Bool.not_eq_true _ ▸ hb
            simp only [hbF, Bool.false_eq_true, ↓reduceIte]
            cases hsz : (Size.fromBytes (ptr.addr - allocation.addr)).unwrapM
                "BasicMemory.checkPtr: negative offset" with
            | vis q k =>
              cases q with
              | panic msg =>
                dsimp [MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, ITree.liftPanic,
                  HasPanic.mkPanic, Bind.bind, Monad.toBind, ExceptT.bind, ExceptT.bindCont,
                  ExceptT.run, ITree.bind]
                exact congrArg (ITree.vis (E := PanicSig) (PanicReq.panic msg))
                  (funext fun r => Empty.elim r)
            | ret off => rfl

end

@[expose] public section

def store {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra))
    (bytes : SpecList (AbstractByte (BasicProvenance ProvExtra)))
    (align : Align)
    (handle_extra : AllocExtra → ProvExtra → Offset → ResultPanicM AllocExtra) :
    ResultPanicM (BasicMemory T ProvExtra AllocExtra) := do
  if !(align.isAligned ptr.addr) then
    throwUb "store to a misaligned pointer"
  let size ← liftM ((Size.fromBytes bytes.len).unwrapM
    "BasicMemory.store: negative bytes length")
  let some (id, prov_extra, offset) ← self.checkPtr ptr size
    | return self
  let allocation ← liftM (self.allocations.indexAtM id.id)
  let extra' ← handle_extra allocation.extra prov_extra offset
  let data' ← liftM (allocation.data.writeSubsliceAtIndexM offset.bytes bytes)
  let allocation' := { allocation with data := data', extra := extra' }
  let allocations' ← liftM (self.allocations.setM id.id allocation')
  return { allocations := allocations' }

def load {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra)
    (ptr : ThinPointer (BasicProvenance ProvExtra))
    (len : Size) (align : Align)
    (handle_extra : AllocExtra → ProvExtra → Offset → ResultPanicM AllocExtra) :
    ResultPanicM
      (SpecList (AbstractByte (BasicProvenance ProvExtra)) ×
        BasicMemory T ProvExtra AllocExtra) := do
  if !(align.isAligned ptr.addr) then
    throwUb "load from a misaligned pointer"
  let some (id, prov_extra, offset) ← self.checkPtr ptr len
    | return ([], self)
  let allocation ← liftM (self.allocations.indexAtM id.id)
  let extra' ← handle_extra allocation.extra prov_extra offset
  let slice ← liftM (allocation.data.subsliceWithLengthM offset.bytes len.bytes)
  let allocation' := { allocation with extra := extra' }
  let allocations' ← liftM (self.allocations.setM id.id allocation')
  return (slice, { allocations := allocations' })

def leakCheck {T ProvExtra AllocExtra : Type}
    (self : BasicMemory T ProvExtra AllocExtra) : ResultPanicM Unit := do
  for allocation in self.allocations do
    if allocation.live then
      match allocation.kind with
      | .Heap => throwMemoryLeak
      | .Global | .Function | .Stack | .VTable => pure ()

end

end BasicMemory

@[expose] public section

/-- Unparameterized basic memory instance (`BasicMemory<T, (), ()>`). -/
abbrev BasicMem (T : Type) := BasicMemory T Unit Unit

instance {T : Type} [Target T] : Memory (BasicMem T) where
  T := T
  Provenance := BasicProvenance Unit
  FrameExtra := Unit
  Params := Unit
  allocId := Prod.fst
  new _ := BasicMemory.new
  allocate m kind size align := m.allocate kind size align () ()
  deallocate m ptr kind size align := m.deallocate ptr kind size align (fun () () => pure ())
  store m ptr bytes align := m.store ptr bytes align (fun () () _ => pure ())
  load m ptr len align := m.load ptr len align (fun () () _ => pure ())
  is_dereferenceable m ptr len := m.isDereferenceable ptr len
  dereferenceable m ptr len := do
    let _ ← m.checkPtr ptr len
    pure ()
  new_call := ()
  leak_check m := m.leakCheck

end

end

section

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

end

end MiniRust
