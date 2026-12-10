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

end MiniRust
