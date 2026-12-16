/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.StepHelpers

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-! ## Shared Memory, Split-Step Race Handlers, & Concurrency Handler -/

/-- Shared memory and exposed-provenance state used by split-step race and concurrency
handlers. -/
structure SharedMem (M : Type) [inst : Memory M] where
  mem : ConcurrentMemory M
  intptrcast : IntPtrCast inst.Provenance

instance {M : Type} [inst : Memory M] : HasPanic (LangStepSig M) where
  mkPanic msg := .inl (.inl (MiniRustReq.panic msg))
  elimPanicResp r := r

instance {M : Type} [inst : Memory M] {ε : Type} :
    MonadLift (ExceptT ε (ITree PanicSig)) (ExceptT ε (ITree (LangStepSig M))) where
  monadLift m := ExceptT.mk (ITree.liftPanic m.run)

/-- Lift a `ThreadStepM M` computation into `LangStepM M`. -/
@[inline] def liftThreadStep {M : Type} [Memory M] {α : Type}
    (m : ThreadStepM M α) : LangStepM M α :=
  ExceptT.mk (ITree.inl m.run)

/-- Lift an `NdResultM` (`MiniRustSig`) computation into `LangStepM M`. -/
@[inline] def liftSpecLang {M : Type} [inst : Memory M] {α : Type}
    (m : NdResultM inst.Provenance α) : LangStepM M α :=
  liftThreadStep (liftSpec m)

/-- Emit an algebraic `ConcReq` event in `LangStepM M`. -/
@[inline] def triggerConcLang {M : Type} [Memory M] (q : ConcReq M) :
    LangStepM M (ConcResp q) :=
  liftThreadStep (triggerConc q)

/-- Emit an algebraic `MemReq` event in `LangStepM M`. -/
@[inline] def triggerMem {M : Type} [inst : Memory M]
    (q : MemReq inst.Provenance inst.FrameExtra) :
    LangStepM M (MemResp inst.Provenance inst.FrameExtra q) :=
  ExceptT.mk (.vis (.inr (.inl q)) (fun r => .ret (.ok r)))

/-- Emit an algebraic `CastReq` event in `LangStepM M`. -/
@[inline] def triggerCast {M : Type} [inst : Memory M]
    (q : CastReq inst.Provenance) :
    LangStepM M (CastResp inst.Provenance q) :=
  ExceptT.mk (.vis (.inr (.inr q)) (fun r => .ret (.ok r)))

namespace SharedMem

/-- Operational handler for a single `MemReq` against `SharedMem M` (atomic/single-step ops). -/
def handleMemReq {M : Type} [inst : Memory M] (shared : SharedMem M) :
    (q : MemReq inst.Provenance inst.FrameExtra) →
    NdResultM inst.Provenance (MemResp inst.Provenance inst.FrameExtra q × SharedMem M)
  | .allocate kind size align => do
    let (ptr, mem') ← shared.mem.allocate kind size align
    return (ptr, { shared with mem := mem' })
  | .deallocate ptr kind size align => do
    let mem' ← liftM (shared.mem.deallocate ptr kind size align)
    return ((), { shared with mem := mem' })
  | .store ptr bytes align _atomicity => do
    let mem' ← liftM (shared.mem.atomicStore ptr bytes align)
    return ((), { shared with mem := mem' })
  | .storeUnwrap ptr bytes align _atomicity => do
    let mem' ← liftM (ResultPanicM.unwrapM (shared.mem.atomicStore ptr bytes align))
    return ((), { shared with mem := mem' })
  | .load ptr len align _atomicity => do
    let (bytes, mem') ← liftM (shared.mem.atomicLoad ptr len align)
    return (bytes, { shared with mem := mem' })
  | .atomicRmw ptr len align f => do
    let (bytes, mem') ← liftM (shared.mem.atomicRmw ptr len align f)
    return (bytes, { shared with mem := mem' })
  | .isDereferenceable ptr len => do
    let ok ← liftM (shared.mem.isDereferenceable ptr len)
    return (ok, shared)
  | .dereferenceable ptr len => do
    liftM (shared.mem.dereferenceable ptr len)
    return ((), shared)
  | .retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup => do
    let (ptr', mem', fe') ←
      liftM (shared.mem.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup)
    return ((ptr', fe'), { shared with mem := mem' })
  | .endCall fe => do
    let mem' ← liftM (shared.mem.endCall fe)
    return ((), { shared with mem := mem' })
  | .leakCheck => do
    liftM shared.mem.leakCheck
    return ((), shared)

/-- Operational handler for a single split-step `RaceMemReq` against `SharedMem M`. -/
def handleRaceMemReq {M : Type} [inst : Memory M] (shared : SharedMem M) :
    (q : RaceMemReq inst.Provenance inst.FrameExtra) →
    NdResultM inst.Provenance (RaceMemResp inst.Provenance inst.FrameExtra q × SharedMem M)
  | .beginNaStore ptr bytes align => do
    let (tokOpt, mem') ← liftM (shared.mem.beginNaStore ptr bytes align)
    return (tokOpt, { shared with mem := mem' })
  | .beginNaStoreUnwrap ptr bytes align => do
    let (tokOpt, mem') ← liftM (ResultPanicM.unwrapM (shared.mem.beginNaStore ptr bytes align))
    return (tokOpt, { shared with mem := mem' })
  | .beginNaLoad ptr len align => do
    let (bytes, tokOpt, mem') ← liftM (shared.mem.beginNaLoad ptr len align)
    return ((bytes, tokOpt), { shared with mem := mem' })
  | .endAccess tok => do
    let mem' ← liftM (shared.mem.endAccess tok)
    return ((), { shared with mem := mem' })
  | .base mq => handleMemReq shared mq

/-- Operational handler for a single `CastReq` against `SharedMem M`. -/
def handleCastReq {M : Type} [inst : Memory M] (shared : SharedMem M) :
    (q : CastReq inst.Provenance) →
    NdResultM inst.Provenance (CastResp inst.Provenance q × SharedMem M)
  | .expose ptr =>
    pure ((), { shared with intptrcast := shared.intptrcast.expose ptr })
  | .int2ptr addr => do
    let ptr ← shared.intptrcast.int2ptr addr
    return (ptr, shared)

/-- Operational handler for `MemCastSig M` (`MemSig ⊕ₑ CastSig`). -/
def handleMemCastReq {M : Type} [inst : Memory M] (shared : SharedMem M) :
    (q : (MemCastSig M).Req) → NdResultM inst.Provenance ((MemCastSig M).Resp q × SharedMem M)
  | .inl mq => handleMemReq shared mq
  | .inr cq => handleCastReq shared cq

/-- Operational handler for `RaceMemCastSig M` (`RaceMemSig ⊕ₑ CastSig`). -/
def handleRaceMemCastReq {M : Type} [inst : Memory M] (shared : SharedMem M) :
    (q : (RaceMemCastSig M).Req) →
    NdResultM inst.Provenance ((RaceMemCastSig M).Resp q × SharedMem M)
  | .inl mq => handleRaceMemReq shared mq
  | .inr cq => handleCastReq shared cq

end SharedMem

namespace SchedulerPool

/-- Handle a single algebraic concurrency request against `SchedulerPool M`. -/
def handleConcReq {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) : (q : ConcReq M) →
    NdResultM inst.Provenance (ConcResp q × SchedulerPool M)
  | .spawn initFrame => do
    let child : Thread M := {
      stack := [initFrame]
      state := .Enabled
      unwind_payloads := []
    }
    let tid : ThreadId := SpecList.len pool.threads
    let threads' := SpecList.push pool.threads child
    let pending' := SpecList.push pool.pending none
    return (tid, { pool with threads := threads', pending := pending' })
  | .join target => do
    let some targetThread := SpecList.get? pool.threads target
      | throwUb "`Join` intrinsic: join non existing thread"
    match targetThread.state with
    | .Terminated => return (true, pool)
    | _ => return (false, pool)
  | .lockCreate => do
    let id := SpecList.len pool.locks
    return (id, { pool with locks := SpecList.push pool.locks .Unlocked })
  | .lockAcquire lockId => do
    let some lock := SpecList.get? pool.locks lockId
      | throwUb "acquiring non-existing lock"
    match lock with
    | .Unlocked =>
      let ((), locks') ← liftM
        (SpecList.mutateAtM (m := PanicM) pool.locks lockId
          (fun _ => pure ((), .LockedBy pool.active_thread)))
      return (true, { pool with locks := locks' })
    | .LockedBy _ =>
      return (false, pool)
  | .lockRelease lockId => do
    let active := pool.active_thread
    let some lock := SpecList.get? pool.locks lockId
      | throwUb "releasing non-existing lock"
    match lock with
    | .LockedBy thread_id =>
      if thread_id != active then
        throwUb "releasing non-acquired lock"
      if pool.threads.any (fun thread => thread.state == .BlockedOnLock lockId) then
        let distr : IntDistribution := {
          start := 0
          «end» := SpecList.len pool.threads
          divisor := 1
        }
        let acquirer_id : ThreadId ← liftM (pickInt (Prov := inst.Provenance) distr fun id =>
          match SpecList.get? pool.threads id with
          | some thread => thread.state == .BlockedOnLock lockId
          | none => false)
        let ((), threads') ← liftM
          (SpecList.mutateAtM (m := PanicM) pool.threads acquirer_id (fun thread =>
            pure ((), { thread with state := .Enabled })))
        let ((), locks') ← liftM
          (SpecList.mutateAtM (m := PanicM) pool.locks lockId (fun _ =>
            pure ((), .LockedBy acquirer_id)))
        return ((), { pool with threads := threads', locks := locks' })
      else
        let ((), locks') ← liftM
          (SpecList.mutateAtM (m := PanicM) pool.locks lockId (fun _ =>
            pure ((), .Unlocked)))
        return ((), { pool with locks := locks' })
    | .Unlocked =>
      throwUb "releasing non-acquired lock"
  | .finishBottomFrame => do
    let active := pool.active_thread
    if active == 0 then
      throwUb "the start function must not return"
    let threads' := wakeJoinersAux active pool.threads
    return ((), { pool with threads := threads' })

end SchedulerPool

/-! ## Pure-Language Single-Threaded Semantics
(`GlobalEnv.*Lang`, `StackFrame.*Lang`, `Thread.stepLang`) -/

/-- Derived signed dereferenceability check over `MemSig` (`spec/mem/interface.md`). -/
def signedDereferenceableLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Int) : LangStepM M Unit := do
  if len > 0 then
    let sz ← liftM ((Size.fromBytes len).unwrapM "signed_dereferenceable: negative size")
    triggerMem (.dereferenceable ptr sz)
  else
    let beginPtr : ThinPointer inst.Provenance := { ptr with addr := ptr.addr + len }
    let sz ← liftM
      ((Size.fromBytes (-len)).unwrapM "signed_dereferenceable: negative negated size")
    triggerMem (.dereferenceable beginPtr sz)

/-- De-initialize `len` bytes at `ptr` with `AbstractByte.Uninit` over `MemSig`. -/
def deinitLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) : LangStepM M Unit :=
  triggerMem (.store ptr (List.replicate len.bytesNat .Uninit) align .None)

namespace StackFrame

def storageDeadLang {M : Type} [inst : Memory M]
    (self : StackFrame M) (loc : LocalName) : LangStepM M (StackFrame M) := do
  let ty ← liftM (self.func.locals.indexAtM loc)
  let lay ← liftM (ty.layout inst.T)
  let pointee_size ← liftM (lay.expectSize "WF ensures all locals are sized")
  let pointee_align ← liftM (lay.expectAlign "WF ensures all locals are sized")
  let (removed, locals') := self.locals.remove loc
  match removed with
  | some ptr => triggerMem (.deallocate ptr .Stack pointee_size pointee_align)
  | none => pure ()
  return { self with locals := locals' }

def storageLiveLang {M : Type} [inst : Memory M]
    (self : StackFrame M) (loc : LocalName) : LangStepM M (StackFrame M) := do
  let frame1 ← self.storageDeadLang loc
  let ty ← liftM (frame1.func.locals.indexAtM loc)
  let lay ← liftM (ty.layout inst.T)
  let pointee_size ← liftM (lay.expectSize "WF ensures all locals are sized")
  let pointee_align ← liftM (lay.expectAlign "WF ensures all locals are sized")
  let ptr ← triggerMem (.allocate .Stack pointee_size pointee_align)
  let locals' := frame1.locals.insertOnly loc ptr
  return { frame1 with locals := locals' }

def teardownLocalsLang {M : Type} [Memory M]
    (frame : StackFrame M) : LangStepM M Unit := do
  let mut fr := frame
  for loc in frame.locals.keys do
    fr ← fr.storageDeadLang loc
  triggerMem (.endCall fr.extra)

end StackFrame

namespace GlobalEnv

def checkPtrDerefLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) : LangStepM M Unit := do
  if let some pointee := ptr_ty.safePointee then
    let size ← liftM (self.computeSize pointee.layout ptr.metadata)
    let derefOk ← triggerMem (.isDereferenceable ptr.thin_pointer size)
    ensureElseUb derefOk "Value::Ptr: non-dereferenceable safe pointer"

def checkArrayValsDerefLangWith {M : Type} [inst : Memory M]
    (chkElem : Value inst.Provenance → LangStepM M Unit)
    (vals : List (Value inst.Provenance)) : LangStepM M Unit :=
  vals.forM chkElem

mutual
  def checkValueDerefLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
      (value : Value inst.Provenance) (ty : Ty) : LangStepM M Unit := do
    match value, ty with
    | .Ptr ptr, .Ptr ptr_ty => checkPtrDerefLang self ptr ptr_ty
    | val, .PatternedPrim innerTy _ => checkValueDerefLang self val innerTy
    | .Tuple vals, .Tuple sized_fields _ none =>
      checkTupleFieldsDerefLang self vals sized_fields
    | .Tuple _, .Tuple _ _ (some _) =>
      liftM (specPanic "Value: unsized structs cannot be represented as values")
    | .Tuple vals, .Array elem _ =>
      checkArrayValsDerefLangWith (checkValueDerefLang self · elem) vals
    | .Variant discriminant data, .Enum ⟨entries⟩ _ _ _ _ =>
      checkEnumVariantDerefLang self discriminant data entries
    | .Int _, .Int _ | .Bool _, .Bool | .Union _, .Union _ _ _ _ => pure ()
    | _, .Slice _ => liftM (specPanic "Value: slices cannot be represented as values")
    | _, .TraitObject _ =>
      liftM (specPanic "Value: trait objects cannot be represented as values")
    | _, _ => liftM (specPanic "Value: value does not match type")
  termination_by structural ty

  def checkTupleFieldsDerefLang {M : Type} [inst : Memory M] (self : GlobalEnv M) :
      List (Value inst.Provenance) → (fields : List (Offset × Ty)) → LangStepM M Unit
    | [], _ => pure ()
    | _, [] => pure ()
    | v :: vs, (_, fty) :: rest => do
      checkValueDerefLang self v fty
      checkTupleFieldsDerefLang self vs rest
  termination_by structural _ fields => fields

  def checkEnumVariantDerefLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
      (discriminant : _root_.Int) (data : Value inst.Provenance) :
      List (_root_.Int × Variant) → LangStepM M Unit
    | [] => throwUb "Value::Variant: invalid discrimant"
    | (ek, ⟨vty, _vtagger⟩) :: rest =>
      if compare ek discriminant == .eq then
        checkValueDerefLang self data vty
      else
        checkEnumVariantDerefLang self discriminant data rest
  termination_by structural entries => entries
end

def checkArrayValsDerefLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (elem : Ty) (vals : List (Value inst.Provenance)) : LangStepM M Unit :=
  checkArrayValsDerefLangWith (checkValueDerefLang self · elem) vals

def typedStoreLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance) (ty : Ty)
    (align : Align) (atomicity : Atomicity) : LangStepM M Unit := do
  let ok ← liftM (ResultPanicM.isOk (self.checkValue val ty))
  liftM (assertM ok "trying to store ill-formed value for type")
  let bytes ← liftM (ty.encode inst.T val)
  triggerMem (.store ptr bytes align atomicity)

def typedStoreUnwrapLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance) (ty : Ty)
    (align : Align) (atomicity : Atomicity) : LangStepM M Unit := do
  let ok ← liftM (ResultPanicM.isOk (self.checkValue val ty))
  liftM (assertM ok "trying to store ill-formed value for type")
  let bytes ← liftM (ty.encode inst.T val)
  triggerMem (.storeUnwrap ptr bytes align atomicity)

/-- Total constructor tag for `Ty` in UB diagnostic strings (avoiding `partial` `Std.Format.be`
and `instReprTy` so all operational transitions satisfy `--strict-std3`). -/
def _root_.MiniRust.Ty.tagName : Ty → String
  | .Int _ => "Int"
  | .Bool => "Bool"
  | .Ptr _ => "Ptr"
  | .PatternedPrim _ _ => "PatternedPrim"
  | .Tuple _ _ _ => "Tuple"
  | .Array _ _ => "Array"
  | .Slice _ => "Slice"
  | .Union _ _ _ _ => "Union"
  | .Enum _ _ _ _ _ => "Enum"
  | .TraitObject _ => "TraitObject"

def typedLoadLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (ty : Ty)
    (align : Align) (atomicity : Atomicity) : LangStepM M (Value inst.Provenance) := do
  let lay ← liftM (ty.layout inst.T)
  let size ← liftM (lay.expectSize "the callers ensure `ty` is sized")
  let bytes ← triggerMem (.load ptr size align atomicity)
  match ← liftM (OptionT.run (ty.decode inst.T bytes)) with
  | some val =>
    liftM (self.checkValue val ty)
    self.checkValueDerefLang val ty
    return val
  | none =>
    throwUb ("load at type " ++ ty.tagName ++
      " but the data in memory violates the language invariant")

def transmuteLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (val : Value inst.Provenance) (type1 type2 : Ty) : LangStepM M (Value inst.Provenance) := do
  let lay1 ← liftM (type1.layout inst.T)
  let lay2 ← liftM (type2.layout inst.T)
  let sz1 ← liftM (lay1.expectSize "WF ensures sized operands")
  let sz2 ← liftM (lay2.expectSize "WF ensures sized operands")
  liftM (assertM (sz1 == sz2) "transmute: sizes differ")
  let bytes ← liftM (type1.encode inst.T val)
  match ← liftM (OptionT.run (type2.decode inst.T bytes)) with
  | some raw_value =>
    liftM (self.checkValue raw_value type2)
    self.checkValueDerefLang raw_value type2
    return raw_value
  | none => throwUb "transmuted value is not valid at new type"

def ptrOffsetInboundsLang {M : Type} [inst : Memory M] (_self : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (offset : Int) :
    LangStepM M (ThinPointer inst.Provenance) := do
  signedDereferenceableLang ptr offset
  liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize inst.T))
    "ptr_offset_inbounds: offset out of isize")
  liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize inst.T))
    "ptr_offset_inbounds: ptr + offset out of usize")
  return { ptr with addr := ptr.addr + offset }

def evalCastOpLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (cast_op : CastOp) : Value inst.Provenance × Ty → LangStepM M (Value inst.Provenance × Ty)
  | (operand, old_ty) =>
    match cast_op with
    | .IntToInt int_ty => do
      let .Int opInt := operand | liftM (specPanic "non-integer input to int-to-int cast")
      return (.Int (int_ty.bringInBounds opInt), .Int int_ty)
    | .Transmute new_ty => do
      let oldLay ← liftM (old_ty.layout inst.T)
      let newLay ← liftM (new_ty.layout inst.T)
      let oldSize ← liftM (oldLay.expectSize "WF ensures transmutes are sized")
      let newSize ← liftM (newLay.expectSize "WF ensures transmutes are sized")
      if oldSize != newSize then
        throwUb "transmute between types of different size"
      let val ← self.transmuteLang operand old_ty new_ty
      return (val, new_ty)

def evalUnOpLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (operator : UnOp) : Value inst.Provenance × Ty → LangStepM M (Value inst.Provenance × Ty)
  | (operand, op_ty) =>
    match operator with
    | .Int op => do
      let .Int int_ty := op_ty | liftM (specPanic "non-integer input to integer operation")
      let .Int opInt := operand | liftM (specPanic "non-integer input to integer operation")
      let ret_ty := match op with
        | .CountOnes => { signed := .Unsigned, size := Size.fromBytesConst 4 }
        | _ => int_ty
      let resInt ← liftM (evalIntUnOp op opInt int_ty)
      let result : Value inst.Provenance := .Int resInt
      let _ ← liftM (ResultPanicM.unwrapM (self.checkValue result (.Int ret_ty)))
      return (result, .Int ret_ty)
    | .Cast cast_op =>
      self.evalCastOpLang cast_op (operand, op_ty)
    | .GetThinPointer => do
      let .Ptr ptr := operand | liftM (specPanic "non-pointer GetThinPointer")
      let thin_ptr := { ptr with metadata := none }
      return (.Ptr thin_ptr, .Ptr (.Raw .None))
    | .GetMetadata => do
      let .Ptr ptr := operand | liftM (specPanic "non-pointer GetMetadata")
      let .Ptr ptr_ty := op_ty | liftM (specPanic "non-pointer GetMetadata")
      let meta_value ← liftM (ptr_ty.metaKind.encodeAsValue ptr.metadata)
      let meta_ty := ptr_ty.metaKind.ty inst.T
      let _ ← liftM (ResultPanicM.unwrapM (self.checkValue meta_value meta_ty))
      return (meta_value, meta_ty)
    | .ComputeSize ty => do
      let metaVal ← liftM (ty.metaKind.decodeValue operand)
      let lay ← liftM (ty.layout inst.T)
      let sz ← liftM (self.computeSize lay metaVal)
      return (.Int sz.bytes, .Int (IntType.usizeTy inst.T))
    | .ComputeAlign ty => do
      let metaVal ← liftM (ty.metaKind.decodeValue operand)
      let lay ← liftM (ty.layout inst.T)
      let al ← liftM (self.computeAlign lay metaVal)
      return (.Int al.bytes, .Int (IntType.usizeTy inst.T))
    | .VTableMethodLookup method => do
      let (.Ptr ptr, .Ptr _) := (operand, op_ty)
        | liftM (specPanic "vtable lookup on non-pointer")
      let vtable ← liftM (self.vtableLookup ptr.thin_pointer)
      let fn_name ← liftM (vtable.methods.indexAtM method)
      let fn_thin ← liftM (self.fn_ptrs.indexAtM fn_name)
      return (.Ptr (fn_thin.widen none), .Ptr .FnPtr)

def evalBinOpLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (operator : BinOp) :
    Value inst.Provenance × Ty → Value inst.Provenance × Ty →
    LangStepM M (Value inst.Provenance × Ty)
  | (left, l_ty), (right, _r_ty) =>
    match operator with
    | .Int op => do
      let .Int int_ty := l_ty | liftM (specPanic "non-integer input to integer operation")
      let .Int leftInt := left | liftM (specPanic "non-integer input to integer operation")
      let .Int rightInt := right | liftM (specPanic "non-integer input to integer operation")
      let result ← liftM (evalIntBinOp op leftInt rightInt int_ty)
      let result := int_ty.bringInBounds result
      return (.Int result, .Int int_ty)
    | .IntWithOverflow op => do
      let .Int int_ty := l_ty | liftM (specPanic "non-integer input to integer operation")
      let .Int leftInt := left | liftM (specPanic "non-integer input to integer operation")
      let .Int rightInt := right | liftM (specPanic "non-integer input to integer operation")
      let result := match op with
        | .Add => leftInt + rightInt
        | .Sub => leftInt - rightInt
        | .Mul => leftInt * rightInt
      let overflow := !int_ty.canRepresent result
      let result := int_ty.bringInBounds result
      let value : Value inst.Provenance := .Tuple [.Int result, .Bool overflow]
      let ty ← liftM (int_ty.withOverflow inst.T)
      return (value, ty)
    | .Rel rel_op => do
      let ord ← match l_ty, left, right with
        | .Int _, .Int l, .Int r => pure (compare l r)
        | .Bool, .Bool l, .Bool r =>
          pure (match l, r with
            | false, false | true, true => .eq
            | false, true => .lt
            | true, false => .gt)
        | .Ptr _, .Ptr l, .Ptr r => liftM (comparePtr l r)
        | _, _, _ =>
          liftM (specPanic "relational operator on incomparable type or value-type mismatch")
      return evalRelOp rel_op ord
    | .PtrOffset inbounds => do
      let .Ptr { thin_pointer := leftPtr, metadata := none } := left
        | liftM (specPanic "non-thin-pointer left input to `PtrOffset`")
      let .Int rightInt := right | liftM (specPanic "non-integer right input to `PtrOffset`")
      let offset_ptr ←
        if inbounds then self.ptrOffsetInboundsLang leftPtr rightInt
        else pure (self.ptrOffsetWrapping leftPtr rightInt)
      return (.Ptr (offset_ptr.widen none), l_ty)
    | .PtrOffsetFrom inbounds nonneg => do
      let .Ptr { thin_pointer := leftPtr, metadata := none } := left
        | liftM (specPanic "non-thin-pointer left input to `PtrOffsetFrom`")
      let .Ptr { thin_pointer := rightPtr, metadata := none } := right
        | liftM (specPanic "non-thin-pointer right input to `PtrOffsetFrom`")
      let raw_distance := leftPtr.addr - rightPtr.addr
      let distance ←
        if inbounds then
          signedDereferenceableLang (M := M) leftPtr (-raw_distance)
          signedDereferenceableLang (M := M) rightPtr raw_distance
          pure raw_distance
        else
          pure (SpecInt.bringInBounds raw_distance .Signed (Target.ptrSize inst.T))
      if nonneg && distance < 0 then
        throwUb "PtrOffsetFrom: negative result with `nonneg` flag set"
      let isize_int : IntType := { signed := .Signed, size := Target.ptrSize inst.T }
      return (.Int distance, .Int isize_int)
    | .ConstructWidePointer ptr_ty => do
      let .Ptr { thin_pointer := thin_ptr, metadata := none } := left
        | liftM (specPanic "non-thin-pointer left input to `ConstructWidePointer`")
      let metadata ← liftM (ptr_ty.metaKind.decodeValue right)
      let wide_ptr : Value inst.Provenance :=
        .Ptr { thin_pointer := thin_ptr, metadata := metadata }
      liftM (self.checkValue wide_ptr (.Ptr ptr_ty))
      self.checkPtrDerefLang { thin_pointer := thin_ptr, metadata := metadata } ptr_ty
      return (wide_ptr, .Ptr ptr_ty)

def placeLoadLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (place : Place inst.Provenance) (ty : Ty) : LangStepM M (Value inst.Provenance) := do
  if !place.aligned then
    throwUb "loading from a place based on a misaligned pointer"
  self.typedLoadLang place.ptr.thin_pointer ty Align.ONE .None

def placeStoreLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    LangStepM M Unit := do
  if !place.aligned then
    throwUb "storing to a place based on a misaligned pointer"
  self.typedStoreLang place.ptr.thin_pointer val ty Align.ONE .None

def prepareForInplacePassingLang {M : Type} [inst : Memory M] (_self : GlobalEnv M)
    (place : Place inst.Provenance) (ty : Ty) : LangStepM M Unit := do
  let lay ← liftM (ty.layout inst.T)
  let sz ← liftM (lay.expectSize "WF ensures arguments and return types are sized")
  let al ← liftM (lay.expectAlign "WF ensures arguments and return types are sized")
  deinitLang (M := M) place.ptr.thin_pointer sz al

def createFrameLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (func : Function) (stack_pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    LangStepM M (StackFrame M) := do
  let frame0 : StackFrame M := {
    func := func
    locals := SpecMap.empty
    stack_pop_action := stack_pop_action
    next_block := func.start
    next_stmt := 0
    extra := inst.new_call
  }
  let frame1 ← frame0.storageLiveLang func.ret
  let mut frame := frame1
  for arg_local in func.args do
    frame ← frame.storageLiveLang arg_local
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
    self.typedStoreUnwrapLang local_ptr caller_val caller_ty align .None
  return frame

def exitLang {M : Type} [Memory M] {α : Type} : LangStepM M α := do
  triggerMem .leakCheck
  throwMachineStop

def loadRawDataLang {M : Type} [inst : Memory M]
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) : LangStepM M (SpecList UInt8) := do
  let .Ref _ pointee := ptr_ty
    | throwUb "invalid argument to `RawEq` intrinsic: not a reference"
  let .Sized size align := pointee.layout
    | throwUb "invalid argument to `RawEq` intrinsic: unsized pointee"
  let bytes ← triggerMem (.load ptr.thin_pointer size align .None)
  let some data := bytes.mapM AbstractByte.data
    | throwUb "invalid argument to `RawEq` intrinsic: byte is uninitialized"
  return data

def evalSharedIntrinsicLang {M : Type} [inst : Memory M] (self : GlobalEnv M)
    (intrinsic : IntrinsicOp) (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    LangStepM M (Value inst.Provenance) := do
  match intrinsic with
  | .PointerExposeProvenance =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `PointerExposeProvenance` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid argument for `PointerExposeProvenance` intrinsic: not a thin pointer"
    if ret_ty != .Int { signed := .Unsigned, size := Target.ptrSize inst.T } then
      throwUb "invalid return type for `PointerExposeProvenance` intrinsic"
    triggerCast (.expose ptr)
    return (.Int ptr.addr)
  | .PointerWithExposedProvenance =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `PointerWithExposedProvenance` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int addr := arg0
      | throwUb "invalid argument for `PointerWithExposedProvenance` intrinsic: not an integer"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUb "invalid return type for `PointerWithExposedProvenance` intrinsic"
    if ret_ptr_ty.metaKind != .None then
      throwUb "unsized pointee requested for `PointerWithExposedProvenance` intrinsic"
    let ptr ← triggerCast (.int2ptr addr)
    return (.Ptr (ptr.widen none))
  | .Exit =>
    exitLang
  | .Abort =>
    throwAbort
  | .Assume =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Assume` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Bool b := arg0
      | throwUb "invalid argument for `Assume` intrinsic: not a Boolean"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Assume` intrinsic"
    if !b then
      throwUb "`Assume` intrinsic called on condition that is violated"
    return unitValue
  | .PrintStdout =>
    if ret_ty != unitTy then
      throwUb "invalid return type for `PrintStdout` intrinsic"
    liftSpecLang (evalPrint self.stdout arguments)
    return unitValue
  | .PrintStderr =>
    if ret_ty != unitTy then
      throwUb "invalid return type for `PrintStderr` intrinsic"
    liftSpecLang (evalPrint self.stderr arguments)
    return unitValue
  | .Allocate =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `Allocate` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int sizeBytes := arg0
      | throwUb "invalid first argument to `Allocate` intrinsic: not an integer"
    let some size := Size.fromBytes sizeBytes
      | throwUb "invalid size for `Allocate` intrinsic: negative size"
    let (arg1, _) ← liftM (SpecList.indexAtM arguments 1)
    let .Int alignBytes := arg1
      | throwUb "invalid second argument to `Allocate` intrinsic: not an integer"
    let some align := Align.fromBytes alignBytes
      | throwUb "invalid alignment for `Allocate` intrinsic: not a power of 2"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUb "invalid return type for `Allocate` intrinsic"
    if ret_ptr_ty.metaKind != .None then
      throwUb "unsized pointee requested for `Allocate` intrinsic"
    let alloc ← triggerMem (.allocate .Heap size align)
    return (.Ptr (alloc.widen none))
  | .Deallocate =>
    if SpecList.len arguments != 3 then
      throwUb "invalid number of arguments for `Deallocate` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `Deallocate` intrinsic: not a thin pointer"
    let (arg1, _) ← liftM (SpecList.indexAtM arguments 1)
    let .Int sizeBytes := arg1
      | throwUb "invalid second argument to `Deallocate` intrinsic: not an integer"
    let some size := Size.fromBytes sizeBytes
      | throwUb "invalid size for `Deallocate` intrinsic: negative size"
    let (arg2, _) ← liftM (SpecList.indexAtM arguments 2)
    let .Int alignBytes := arg2
      | throwUb "invalid third argument to `Deallocate` intrinsic: not an integer"
    let some align := Align.fromBytes alignBytes
      | throwUb "invalid alignment for `Deallocate` intrinsic: not a power of 2"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Deallocate` intrinsic"
    triggerMem (.deallocate ptr .Heap size align)
    return unitValue
  | .RawEq =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `RawEq` intrinsic"
    if ret_ty != .Bool then
      throwUb "invalid return type for `RawEq` intrinsic"
    let (leftVal, l_ty) ← liftM (SpecList.indexAtM arguments 0)
    let (rightVal, r_ty) ← liftM (SpecList.indexAtM arguments 1)
    if l_ty != r_ty then
      throwUb "invalid arguments to `RawEq` intrinsic: types of arguments are not identical"
    let .Ptr leftPtr := leftVal
      | throwUb "invalid first argument to `RawEq` intrinsic: not a pointer"
    let .Ptr rightPtr := rightVal
      | throwUb "invalid second argument to `RawEq` intrinsic: not a pointer"
    let .Ptr l_ptr_ty := l_ty
      | throwUb "invalid argument type to `RawEq` intrinsic: not a pointer"
    let left_data ← loadRawDataLang (M := M) leftPtr l_ptr_ty
    let right_data ← loadRawDataLang (M := M) rightPtr l_ptr_ty
    return (.Bool (left_data == right_data))
  | .AtomicStore =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `AtomicStore` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicStore` intrinsic: not a thin pointer"
    let (val, ty) ← liftM (SpecList.indexAtM arguments 1)
    let lay ← liftM (ty.layout inst.T)
    let .Sized size _ := lay
      | throwUb "invalid second argument to `AtomicStore` intrinsic: unsized type"
    let some align := Align.fromBytes size.bytes
      | throwUb "invalid second argument to `AtomicStore` intrinsic: size not power of two"
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid second argument to `AtomicStore` intrinsic: size too big"
    if ret_ty != unitTy then
      throwUb "invalid return type for `AtomicStore` intrinsic"
    self.typedStoreLang ptr val ty align .Atomic
    return unitValue
  | .AtomicLoad =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `AtomicLoad` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicLoad` intrinsic: not a thin pointer"
    let lay ← liftM (ret_ty.layout inst.T)
    let size ← liftM (lay.expectSize "WF ensures intrinsic return types are sized")
    let some align := Align.fromBytes size.bytes
      | throwUb "invalid return type for `AtomicLoad` intrinsic: size not power of two"
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid return type for `AtomicLoad` intrinsic: size too big"
    self.typedLoadLang ptr ret_ty align .Atomic
  | .AtomicCompareExchange =>
    if SpecList.len arguments != 3 then
      throwUb "invalid number of arguments for `AtomicCompareExchange` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicCompareExchange` intrinsic: not a thin pointer"
    let (current, curr_ty) ← liftM (SpecList.indexAtM arguments 1)
    if curr_ty != ret_ty then
      throwUb
        ("invalid second argument to `AtomicCompareExchange` intrinsic: " ++
         "not same type as return value")
    let (next, next_ty) ← liftM (SpecList.indexAtM arguments 2)
    if next_ty != ret_ty then
      throwUb
        ("invalid third argument to `AtomicCompareExchange` intrinsic: " ++
         "not same type as return value")
    let .Int _ := ret_ty
      | throwUb
          "invalid return type for `Intrinis::AtomicCompareExchange`: only works with integers"
    let lay ← liftM (ret_ty.layout inst.T)
    let size ← liftM (lay.expectSize "`ret_ty` is an integer")
    let align ← liftM
      ((Align.fromBytes size.bytes).unwrapM "AtomicCompareExchange: non-power-of-two integer")
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid return type for `AtomicCompareExchange` intrinsic: size too big"
    let f : SpecList (AbstractByte inst.Provenance) →
        ResultPanicM (Option (SpecList (AbstractByte inst.Provenance))) := fun before_bytes => do
      let before ← match ← liftM (OptionT.run (ret_ty.decode inst.T before_bytes)) with
        | some val =>
          self.checkValue val ret_ty
          pure val
        | none =>
          throwUb ("load at type " ++ ret_ty.tagName ++
            " but the data in memory violates the language invariant")
      if current == before then
        let ok ← liftM (ResultPanicM.isOk (self.checkValue next ret_ty))
        liftM (assertM ok "trying to store ill-formed value for type")
        let next_bytes ← liftM (ret_ty.encode inst.T next)
        return some next_bytes
      else
        return none
    let before_bytes ← triggerMem (.atomicRmw ptr size align f)
    let some before ← liftM (OptionT.run (ret_ty.decode inst.T before_bytes))
      | liftM (specPanic "AtomicCompareExchange: decode failed after atomicRmw")
    return before
  | .AtomicFetchAndOp op =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `AtomicFetchAndOp` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicFetchAndOp` intrinsic: not a thin pointer"
    let (other, other_ty) ← liftM (SpecList.indexAtM arguments 1)
    if other_ty != ret_ty then
      throwUb
        "invalid second argument to `AtomicFetchAndOp` intrinsic: not same type as return value"
    let .Int int_ty := ret_ty
      | throwUb "invalid return type for `AtomicFetchAndOp` intrinsic: only works with integers"
    let lay ← liftM (ret_ty.layout inst.T)
    let size ← liftM (lay.expectSize "`ret_ty` is an integer")
    let align ← liftM
      ((Align.fromBytes size.bytes).unwrapM "AtomicFetchAndOp: non-power-of-two integer")
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid return type for `AtomicFetchAndOp` intrinsic: size too big"
    let f : SpecList (AbstractByte inst.Provenance) →
        ResultPanicM (Option (SpecList (AbstractByte inst.Provenance))) := fun before_bytes => do
      let previous ← match ← liftM (OptionT.run (ret_ty.decode inst.T before_bytes)) with
        | some val =>
          self.checkValue val ret_ty
          pure val
        | none =>
          throwUb ("load at type " ++ ret_ty.tagName ++
            " but the data in memory violates the language invariant")
      let .Int other_int := other | liftM (specPanic "AtomicFetchAndOp: non-integer other")
      let .Int previous_int := previous
        | liftM (specPanic "AtomicFetchAndOp: non-integer previous")
      let next_int ← liftM (evalIntBinOp op previous_int other_int int_ty)
      let next : Value inst.Provenance := .Int next_int
      let ok ← liftM (ResultPanicM.isOk (self.checkValue next ret_ty))
      liftM (assertM ok "trying to store ill-formed value for type")
      let next_bytes ← liftM (ret_ty.encode inst.T next)
      return some next_bytes
    let before_bytes ← triggerMem (.atomicRmw ptr size align f)
    let some previous ← liftM (OptionT.run (ret_ty.decode inst.T before_bytes))
      | liftM (specPanic "AtomicFetchAndOp: decode failed after atomicRmw")
    return previous
  | .Lock _ | .Spawn | .Join | .GetUnwindPayload =>
    liftM (specPanic "evalSharedIntrinsic called on thread/concurrency intrinsic")

end GlobalEnv

namespace Thread

def mutateCurStack {M : Type} [Memory M]
    {m : Type → Type} [Monad m] {O : Type}
    (self : Thread M) (f : SpecList (StackFrame M) → m (O × SpecList (StackFrame M))) :
    m (O × Thread M) := do
  let (out, stack') ← f self.stack
  return (out, { self with stack := stack' })

def jumpToBlock {M : Type} [Memory M] (self : Thread M) (block : BbName) :
    PanicM (Thread M) := do
  let ((), thread') ← self.mutateCurFrame fun frame =>
    pure ((), frame.jumpToBlock block)
  return thread'

mutual
  /-- Evaluate a `ValueExpr` on `Thread M` with uninterpreted `MemSig` effects. -/
  def evalValueLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
      (val : ValueExpr) : LangStepM M ((Value inst.Provenance × Ty) × Thread M) := do
    match val with
    | .Constant constant ty =>
      let v ← liftM (env.evalConstant constant)
      return ((v, ty), self)
    | .Tuple exprs ty =>
      let (vals, self') ← evalValueListLang self env exprs
      return ((.Tuple vals, ty), self')
    | .Union field expr union_ty =>
      let .Union fields _ size _ := union_ty
        | liftM (specPanic "ValueExpr::Union requires union type")
      let (offset, expr_ty) ← liftM (SpecList.indexAtM fields field)
      let data0 : SpecList (AbstractByte inst.Provenance) :=
        List.replicate size.bytesNat .Uninit
      let ((v, _), self') ← evalValueLang self env expr
      let enc ← liftM (expr_ty.encode inst.T v)
      let data1 ← liftM (SpecList.writeSubsliceAtIndexM data0 offset.bytes enc)
      let decOpt ← liftM (OptionT.run (union_ty.decode inst.T data1))
      let dec ← liftM (decOpt.unwrapM "ValueExpr::Union: decode failed")
      return ((dec, union_ty), self')
    | .Variant discriminant data enum_ty =>
      let ((v, _), self') ← evalValueLang self env data
      return ((.Variant discriminant v, enum_ty), self')
    | .GetDiscriminant placeExpr =>
      let ((place, ty), self1) ← evalPlaceLang self env placeExpr
      let .Enum _ discriminant_ty discriminator _ _ := ty
        | liftM (specPanic "ValueExpr::GetDiscriminant requires enum type")
      if !place.aligned then
        throwUb "Getting the discriminant of a place based on a misaligned pointer."
      let accessor : Offset → Size → LangStepM M (SpecList (AbstractByte inst.Provenance)) :=
        fun idx size => do
          let ptr ← env.ptrOffsetInboundsLang place.ptr.thin_pointer idx.bytes
          triggerMem (.load ptr size Align.ONE .None)
      let discOpt ← decodeDiscriminant inst.T accessor discriminator
      let some discriminant := discOpt
        | throwUb "ValueExpr::GetDiscriminant encountered invalid discriminant."
      return ((.Int discriminant, .Int discriminant_ty), self1)
    | .Load source =>
      let ((place, ty), self1) ← evalPlaceLang self env source
      let v ← env.placeLoadLang place ty
      return ((v, ty), self1)
    | .AddrOf target ptr_ty =>
      let ((place, _ty), self1) ← evalPlaceLang self env target
      liftM (env.checkValue (.Ptr place.ptr) (.Ptr ptr_ty))
      env.checkPtrDerefLang place.ptr ptr_ty
      let lookup := env.vtableLookup
      let (ptr, self2) ← self1.mutateCurFrame fun frame => do
        let (ptr', extra') ←
          triggerMem (.retagPtr frame.extra place.ptr ptr_ty false true lookup)
        return (ptr', { frame with extra := extra' })
      return ((.Ptr ptr, .Ptr ptr_ty), self2)
    | .UnOp operator operand =>
      let (operandVal, self1) ← evalValueLang self env operand
      let res ← env.evalUnOpLang operator operandVal
      return (res, self1)
    | .BinOp operator left right =>
      let (leftVal, self1) ← evalValueLang self env left
      let (rightVal, self2) ← evalValueLang self1 env right
      let res ← env.evalBinOpLang operator leftVal rightVal
      return (res, self2)

  def evalValueListLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M) :
      List ValueExpr → LangStepM M (List (Value inst.Provenance) × Thread M)
    | [] => return ([], self)
    | e :: rest => do
      let ((v, _), self1) ← evalValueLang self env e
      let (vs, self2) ← evalValueListLang self1 env rest
      return (v :: vs, self2)

  /-- Evaluate a `PlaceExpr` on `Thread M` with uninterpreted `MemSig` effects. -/
  def evalPlaceLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
      (place : PlaceExpr) : LangStepM M ((Place inst.Provenance × Ty) × Thread M) := do
    match place with
    | .Local name =>
      let cur ← liftM self.curFrame
      let ty ← liftM (cur.func.locals.indexAtM name)
      let some ptr := cur.locals.get name
        | throwUb "access to a dead local"
      return (({ ptr := ptr.widen none, aligned := true }, ty), self)
    | .Deref operand ty =>
      let ((val, opTy), self1) ← evalValueLang self env operand
      let (.Ptr ptr, .Ptr ptr_type) := (val, opTy)
        | liftM (specPanic "dereferencing a non-pointer")
      if let some pointee := ptr_type.safePointee then
        let pAlign ← liftM (env.computeAlign pointee.layout ptr.metadata)
        liftM (assertM (pAlign.isAligned ptr.thin_pointer.addr)
          "evalPlace Deref: unaligned safe pointer")
        let pSize ← liftM (env.computeSize pointee.layout ptr.metadata)
        triggerMem (.dereferenceable ptr.thin_pointer pSize)
      let tyLay ← liftM (ty.layout inst.T)
      let tyAlign ← liftM (env.computeAlign tyLay ptr.metadata)
      let aligned := tyAlign.isAligned ptr.thin_pointer.addr
      return (({ ptr := ptr, aligned := aligned }, ty), self1)
    | .Field rootExpr field =>
      let ((root, ty), self1) ← evalPlaceLang self env rootExpr
      let (offset, field_ty) ← match ty with
        | .Tuple sized_fields sized_head_layout unsized_field =>
          if field ≥ 0 && field < SpecList.len sized_fields then
            liftM (SpecList.indexAtM sized_fields field)
          else if field == SpecList.len sized_fields then
            let tail_ty ← liftM
              (unsized_field.unwrapM "field projection to non-existing unsized tail")
            let tailLay ← liftM (tail_ty.layout inst.T)
            let tail_align ← liftM (env.computeAlign tailLay root.ptr.metadata)
            let offset := sized_head_layout.tailOffset tail_align
            pure (offset, tail_ty)
          else
            liftM (specPanic "field projection to invalid field")
        | .Union fields _ _ _ =>
          liftM (SpecList.indexAtM fields field)
        | _ => liftM (specPanic "field projection on non-projectable type")
      let tyLay ← liftM (ty.layout inst.T)
      let totalSize ← liftM (env.computeSize tyLay root.ptr.metadata)
      liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size")
      let ptr ← env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes
      let fieldLay ← liftM (field_ty.layout inst.T)
      let ptr' := if !fieldLay.isSized then ptr.widen root.ptr.metadata else ptr.widen none
      return (({ root with ptr := ptr' }, field_ty), self1)
    | .Index rootExpr indexExpr =>
      let ((root, ty), self1) ← evalPlaceLang self env rootExpr
      let ((idxVal, _), self2) ← evalValueLang self1 env indexExpr
      let .Int index := idxVal
        | liftM (specPanic "non-integer operand for array index")
      let (elem_ty, count) ← match ty with
        | .Array elem count => pure (elem, count)
        | .Slice elem =>
          let some (.ElementCount count) := root.ptr.metadata
            | liftM (specPanic
              ("eval_place should always return a ptr which matches meta " ++
               "for the LayoutStrategy of ty"))
          pure (elem, count)
        | _ => liftM (specPanic "index projection on non-indexable type")
      if index < 0 || index ≥ count then
        throwUb "access to out-of-bounds index"
      let elemLay ← liftM (elem_ty.layout inst.T)
      let elem_size ← liftM (elemLay.expectSize "WF ensures array & slice elements are sized")
      let offset ← liftM (elem_size.mulM index)
      let tyLay ← liftM (ty.layout inst.T)
      let totalSize ← liftM (env.computeSize tyLay root.ptr.metadata)
      liftM (assertM (offset ≤ totalSize)
        "sanity check: the indexed offset should not be outside what the type allows.")
      let ptr ← env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes
      return (({ root with ptr := ptr.widen none }, elem_ty), self2)
    | .Downcast rootExpr discriminant =>
      let ((root, ty), self1) ← evalPlaceLang self env rootExpr
      let var_ty ← match ty with
        | .Enum variants _ _ _ _ =>
          let v ← liftM (variants.indexAtM discriminant)
          pure v.ty
        | _ => liftM (specPanic "enum downcast on non-enum")
      return ((root, var_ty), self1)
end

def retagArrayValsLangWith {M : Type} [inst : Memory M]
    (retagElem : Thread M → Value inst.Provenance → LangStepM M (Value inst.Provenance × Thread M))
    (self : Thread M) (vals : List (Value inst.Provenance)) :
    LangStepM M (List (Value inst.Provenance) × Thread M) := do
  let (rev, thEnd) ← vals.foldlM (init := ([], self)) fun (acc, th) v => do
    let (v', th') ← retagElem th v
    return (v' :: acc, th')
  return (rev.reverse, thEnd)

mutual
  def retagValLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
      (val : Value inst.Provenance) (ty : Ty) (fn_entry : Bool) :
      LangStepM M (Value inst.Provenance × Thread M) := do
    match val, ty with
    | .Int _, _ | .Bool _, _ | .Union _, _ => return (val, self)
    | .Ptr ptr, .Ptr ptr_type =>
      let lookup := env.vtableLookup
      let (newPtr, self') ← self.mutateCurFrame fun frame => do
        let (ptr', extra') ←
          triggerMem
            (.retagPtr frame.extra ptr ptr_type fn_entry frame.func.implicit_writes lookup)
        return (ptr', { frame with extra := extra' })
      return (.Ptr newPtr, self')
    | v, .PatternedPrim innerTy _ =>
      retagValLang self env v innerTy fn_entry
    | .Tuple vals, .Tuple sized_fields _ _ =>
      let (vals', self') ← retagTupleFieldsLang self env vals sized_fields fn_entry
      return (.Tuple vals', self')
    | .Tuple vals, .Array elem _ =>
      let (vals', self') ←
        retagArrayValsLangWith (fun th v => retagValLang th env v elem fn_entry) self vals
      return (.Tuple vals', self')
    | .Variant discriminant data, .Enum ⟨entries⟩ _ _ _ _ =>
      retagEnumVariantLang self env discriminant data entries fn_entry
    | _, _ => liftM (specPanic "this value does not have that type")
  termination_by structural ty

  def retagTupleFieldsLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M) :
      List (Value inst.Provenance) → (fields : List (Offset × Ty)) → Bool →
      LangStepM M (List (Value inst.Provenance) × Thread M)
    | [], _, _ => pure ([], self)
    | _, [], _ => pure ([], self)
    | v :: vs, (_off, fty) :: fs, fn_entry => do
      let (v', self1) ← retagValLang self env v fty fn_entry
      let (vs', self2) ← retagTupleFieldsLang self1 env vs fs fn_entry
      return (v' :: vs', self2)
  termination_by structural _ fields _ => fields

  def retagEnumVariantLang {M : Type} [inst : Memory M] (self : Thread M)
      (env : GlobalEnv M) (discriminant : _root_.Int) (data : Value inst.Provenance) :
      List (_root_.Int × Variant) → Bool → LangStepM M (Value inst.Provenance × Thread M)
    | [], _ => liftM (specPanic "Map::index_at: missing key")
    | (ek, ⟨vty, _vtagger⟩) :: rest, fn_entry =>
      if compare ek discriminant == .eq then do
        let (data', self') ← retagValLang self env data vty fn_entry
        return (.Variant discriminant data', self')
      else
        retagEnumVariantLang self env discriminant data rest fn_entry
  termination_by structural entries _ => entries
end

def retagArrayValsLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
    (vals : List (Value inst.Provenance)) (elem : Ty) (fn_entry : Bool) :
    LangStepM M (List (Value inst.Provenance) × Thread M) :=
  retagArrayValsLangWith (fun th v => retagValLang th env v elem fn_entry) self vals

/-- Evaluate a single MIR-level `Statement` on `Thread M` with uninterpreted `MemSig` effects. -/
def evalStatementLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
    (stmt : Statement) : LangStepM M (Thread M) := do
  match stmt with
  | .Assign destination source =>
    let ((place, ty), self1) ← self.evalPlaceLang env destination
    let ((val, _), self2) ← self1.evalValueLang env source
    env.placeStoreLang place val ty
    return self2
  | .PlaceMention place =>
    let (_, self1) ← self.evalPlaceLang env place
    return self1
  | .SetDiscriminant destination value =>
    let ((place, ty), self1) ← self.evalPlaceLang env destination
    let .Enum variants _ _ _ _ := ty
      | liftM (specPanic "setting the discriminant type of a non-enum contradicts well-formedness")
    if !place.aligned then
      throwUb "setting the discriminant of a place based on a misaligned pointer"
    let some variant := variants.get value
      | liftM (specPanic s!"setting an invalid discriminant ({value})")
    let accessor : Offset → SpecList (AbstractByte inst.Provenance) → LangStepM M Unit :=
      fun offset bytes => do
        let ptr ← env.ptrOffsetInboundsLang place.ptr.thin_pointer offset.bytes
        triggerMem (.store ptr bytes Align.ONE .None)
    encodeDiscriminant inst.T accessor variant.tagger
    return self1
  | .Validate place fn_entry =>
    let ((p, ty), self1) ← self.evalPlaceLang env place
    let val0 ← env.placeLoadLang p ty
    let (val1, self2) ← self1.retagValLang env val0 ty fn_entry
    env.placeStoreLang p val1 ty
    return self2
  | .Deinit place =>
    let ((p, ty), self1) ← self.evalPlaceLang env place
    if !p.aligned then
      throwUb "de-initializing a place based on a misaligned pointer"
    let lay ← liftM (ty.layout inst.T)
    let sz ← liftM (lay.expectSize "WF ensures deinits are sized")
    deinitLang (M := M) p.ptr.thin_pointer sz Align.ONE
    return self1
  | .StorageLive loc =>
    let ((), self1) ← self.mutateCurFrame fun frame => do
      let frame' ← frame.storageLiveLang loc
      return ((), frame')
    return self1
  | .StorageDead loc =>
    let ((), self1) ← self.mutateCurFrame fun frame => do
      let frame' ← frame.storageDeadLang loc
      return ((), frame')
    return self1

/-- Evaluate an intrinsic on `Thread M` over uninterpreted `MemSig`, `CastSig`, and `ConcSig`. -/
def evalIntrinsicLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
    (intrinsic : IntrinsicOp) (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    LangStepM M (Value inst.Provenance × Thread M) := do
  match intrinsic with
  | .Lock .Create =>
    if !arguments.isEmpty then
      throwUb "invalid number of arguments for `Create` lock intrinsic"
    let .Int _ := ret_ty
      | throwUb "invalid return type for `Create` lock intrinsic"
    let lock_id ← triggerConcLang .lockCreate
    return (.Int lock_id, self)
  | .Lock .Acquire =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Acquire` lock intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int lock_id := arg0
      | throwUb "invalid first argument to `Acquire` lock intrinsic"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Acquire` lock intrinsic"
    let acquired ← triggerConcLang (.lockAcquire lock_id)
    let self1 :=
      if acquired then self
      else { self with state := .BlockedOnLock lock_id }
    return (unitValue, self1)
  | .Lock .Release =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Release` lock intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int lock_id := arg0
      | throwUb "invalid first argument to `Release` lock intrinsic"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Release` lock intrinsic"
    triggerConcLang (.lockRelease lock_id)
    return (unitValue, self)
  | .Spawn =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `Spawn` intrinsic"
    let (fn_ptr, _) ← liftM (SpecList.indexAtM arguments 0)
    let func ← liftM (env.fnFromPtr fn_ptr)
    let (data_ptr, data_ptr_ty) ← liftM (SpecList.indexAtM arguments 1)
    let .Ptr _ := data_ptr_ty
      | throwUb "invalid second argument to `Spawn` intrinsic: not a pointer"
    let .Int _ := ret_ty
      | throwUb "invalid return type for `Spawn` intrinsic"
    let init_frame ←
      env.createFrameLang func .BottomOfStack .C unitTy [(data_ptr, data_ptr_ty)]
    let thread_id ← triggerConcLang (.spawn init_frame)
    return (.Int thread_id, self)
  | .Join =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Join` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int thread_id := arg0
      | throwUb "invalid first argument to `Join` intrinsic: not an integer"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Join` intrinsic"
    let done ← triggerConcLang (.join thread_id)
    let self1 :=
      if done then self
      else { self with state := .BlockedOnJoin thread_id }
    return (unitValue, self1)
  | .GetUnwindPayload =>
    if !arguments.isEmpty then
      throwUb "invalid number of arguments for `GetUnwindPayload` intrinsic"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUb "invalid return type for `GetUnwindPayload` intrinsic"
    if ret_ptr_ty.metaKind != .None then
      throwUb "invalid return type for `GetUnwindPayload` intrinsic"
    let some thin_pointer := SpecList.last self.unwind_payloads
      | throwUb "GetUnwindPayload: the payload stack is empty"
    return (.Ptr (thin_pointer.widen none), self)
  | other =>
    let val ← env.evalSharedIntrinsicLang other arguments ret_ty
    return (val, self)

def evalArgumentLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
    (val : ArgumentExpr) : LangStepM M ((Value inst.Provenance × Ty) × Thread M) := do
  match val with
  | .ByValue value => self.evalValueLang env value
  | .InPlace placeExpr =>
    let ((place, ty), self1) ← self.evalPlaceLang env placeExpr
    let value ← env.placeLoadLang place ty
    env.prepareForInplacePassingLang place ty
    return ((value, ty), self1)

def evalCallLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
    (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (Value inst.Provenance × Ty))
    (caller_ret : Place inst.Provenance × Ty)
    (next_block unwind_block : Option BbName) :
    LangStepM M (Thread M) := do
  let (caller_ret_place, caller_ret_ty) := caller_ret
  let stack_pop_action : StackPopAction inst.Provenance :=
    .BackToCaller next_block unwind_block caller_ret_place.ptr.thin_pointer
  let frame ← env.createFrameLang callee stack_pop_action caller_conv caller_ret_ty arguments
  let ((), self1) ← self.mutateCurStack (m := LangStepM M) fun stack =>
    pure ((), SpecList.push stack frame)
  return self1

/-- Evaluate a `Terminator` on `Thread M` with zero concrete memory or threadpool state. -/
def evalTerminatorLang {M : Type} [inst : Memory M] (self : Thread M) (env : GlobalEnv M)
    (terminator : Terminator) : LangStepM M (Thread M) := do
  match terminator with
  | .Goto block_name =>
    liftM (self.jumpToBlock block_name)
  | .Switch value cases fallback =>
    let ((val, _), self1) ← self.evalValueLang env value
    let .Int v := val
      | liftM (specPanic "switch on a non-integer")
    let next := (cases.get v).getD fallback
    liftM (self1.jumpToBlock next)
  | .Unreachable =>
    throwUb "reached unreachable code"
  | .Call callee caller_conv arguments ret_expr next_block unwind_block =>
    let ((ret_place, ret_ty), self1) ← self.evalPlaceLang env ret_expr
    env.prepareForInplacePassingLang ret_place ret_ty
    let ((callee_val, _), self2) ← self1.evalValueLang env callee
    let callee_fn ← liftM (env.fnFromPtr callee_val)
    let (evalArgs, self3) ←
      SpecList.mapStateM arguments self2 fun arg th => th.evalArgumentLang env arg
    self3.evalCallLang env callee_fn caller_conv evalArgs (ret_place, ret_ty)
      next_block unwind_block
  | .Return =>
    let (frame, self1) ← self.mutateCurStack (m := LangStepM M) fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
      pure (fr, rest)
    let callee_ty ← liftM (frame.func.locals.indexAtM frame.func.ret)
    let callee_lay ← liftM (callee_ty.layout inst.T)
    let align ← liftM (callee_lay.expectAlign "the return value is a local and thus sized")
    let ret_local_ptr ← liftM (frame.locals.indexAtM frame.func.ret)
    let ret_val ← env.typedLoadLang ret_local_ptr callee_ty align .None
    frame.teardownLocalsLang
    match frame.stack_pop_action with
    | .BottomOfStack =>
      triggerConcLang .finishBottomFrame
      liftM (assertM (SpecList.len self1.stack == 0) "terminateActiveThread: non-empty stack")
      return { self1 with state := .Terminated }
    | .BackToCaller next_block _ caller_ret_ptr =>
      liftM (assertM (!self1.stack.isEmpty) "evalTerminator Return: empty caller stack")
      env.typedStoreLang caller_ret_ptr ret_val callee_ty align .None
      match next_block with
      | some nb => liftM (self1.jumpToBlock nb)
      | none => throwUb "return from a function where caller did not specify next block"
  | .StartUnwind unwind_payload unwind_block =>
    let ((payloadVal, payloadTy), self1) ← self.evalValueLang env unwind_payload
    let (.Ptr payloadPtr, .Ptr (.Raw .None)) := (payloadVal, payloadTy)
      | liftM (specPanic "StartUnwind: the unwind payload is not a raw pointer")
    let self2 : Thread M := {
      self1 with unwind_payloads := SpecList.push self1.unwind_payloads payloadPtr.thin_pointer
    }
    liftM (self2.jumpToBlock unwind_block)
  | .StopUnwind block_name =>
    let (popped, rest) := SpecList.pop self.unwind_payloads
    match popped with
    | none => throwUb "StopUnwind: the payload stack is empty"
    | some _ =>
      let self1 : Thread M := { self with unwind_payloads := rest }
      liftM (self1.jumpToBlock block_name)
  | .ResumeUnwind =>
    let (frame, self1) ← self.mutateCurStack (m := LangStepM M) fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr ← liftM (popped.unwrapM "evalTerminator ResumeUnwind: empty stack")
      pure (fr, rest)
    frame.teardownLocalsLang
    match frame.stack_pop_action with
    | .BottomOfStack =>
      throwUb "the function at the bottom of the stack must not unwind"
    | .BackToCaller _ unwind_block _ =>
      match unwind_block with
      | some ub => liftM (self1.jumpToBlock ub)
      | none =>
        throwUb "unwinding from a function where the caller did not specify an unwind_block"
  | .Intrinsic intrinsic arguments ret_expr next_block =>
    let ((ret_place, ret_ty), self1) ← self.evalPlaceLang env ret_expr
    let (evalArgs, self2) ←
      SpecList.mapStateM arguments self1 fun arg th => th.evalValueLang env arg
    let (value, self3) ← self2.evalIntrinsicLang env intrinsic evalArgs ret_ty
    env.placeStoreLang ret_place value ret_ty
    match next_block with
    | some nb => liftM (self3.jumpToBlock nb)
    | none => throwUb "return from an intrinsic where caller did not specify next block"

/-- **Pure-Language Single-Threaded Small Step (`Thread.stepLang`)**:
Executes one statement or terminator on `self : Thread M` and `env : GlobalEnv M`,
emitting uninterpreted `MemSig`, `CastSig`, `ConcSig`, and `MiniRustSig` events without
referencing `ConcurrentMemory M`, `IntPtrCast`, or `SchedulerPool M`. -/
def stepLang {M : Type} [Memory M] (self : Thread M) (env : GlobalEnv M) :
    LangStepM M (Thread M) := do
  let frame ← liftM self.curFrame
  let block ← liftM (frame.func.blocks.indexAtM frame.next_block)
  if frame.next_stmt == SpecList.len block.statements then
    self.evalTerminatorLang env block.terminator
  else do
    let stmt ← liftM (SpecList.indexAtM block.statements frame.next_stmt)
    let self1 ← self.evalStatementLang env stmt
    let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
      pure ((), { fr with next_stmt := fr.next_stmt + 1 })
    return self2

end Thread

/-! ## Split-Step Expansion & Combined Interpreter (`expandNonAtomic`, `stepUntilYield`) -/

/-- Expand every non-atomic `MemReq` (`.store`, `.storeUnwrap`, `.load` with `.None`) in a
`LangStepSig` tree into `beginNa* → yield → endAccess` in `RaceLangSig`.
Zero-sized non-atomic accesses return `none` from `beginNa*` and do not yield. -/
def expandNonAtomic {M : Type} [inst : Memory M] {α : Type} :
    ITree (LangStepSig M) α → ITree (RaceLangSig M) α
  | .ret a => .ret a
  | .vis (.inl (.inl q)) k => .vis (.inl (.inl q)) (fun r => expandNonAtomic (k r))
  | .vis (.inl (.inr q)) k => .vis (.inl (.inr (.base q))) (fun r => expandNonAtomic (k r))
  | .vis (.inr (.inr q)) k => .vis (.inr (.inr q)) (fun r => expandNonAtomic (k r))
  | .vis (.inr (.inl (.store ptr bytes align .None))) k =>
    .vis (.inr (.inl (.beginNaStore ptr bytes align))) fun
      | some tok =>
        .vis (.inl (.inr .yield)) fun () =>
          .vis (.inr (.inl (.endAccess tok))) fun () =>
            expandNonAtomic (k ())
      | none => expandNonAtomic (k ())
  | .vis (.inr (.inl (.storeUnwrap ptr bytes align .None))) k =>
    .vis (.inr (.inl (.beginNaStoreUnwrap ptr bytes align))) fun
      | some tok =>
        .vis (.inl (.inr .yield)) fun () =>
          .vis (.inr (.inl (.endAccess tok))) fun () =>
            expandNonAtomic (k ())
      | none => expandNonAtomic (k ())
  | .vis (.inr (.inl (.load ptr len align .None))) k =>
    .vis (.inr (.inl (.beginNaLoad ptr len align))) fun (bytes, tokOpt) =>
      match tokOpt with
      | some tok =>
        .vis (.inl (.inr .yield)) fun () =>
          .vis (.inr (.inl (.endAccess tok))) fun () =>
            expandNonAtomic (k bytes)
      | none => expandNonAtomic (k bytes)
  | .vis (.inr (.inl mq)) k =>
    .vis (.inr (.inl (.base mq))) (fun r => expandNonAtomic (k r))

/-- Interpret a `PendingStep M` against `(shared, pool)` in a single pass, handling
`RaceMemCastSig` against `shared` and `RaceConcSig` against `pool`, and stopping
immediately at the first `.yield` so the scheduler may interleave other threads. -/
def stepUntilYield {M : Type} [inst : Memory M] :
    PendingStep M → SharedMem M → SchedulerPool M →
    SpecTree inst.Provenance
      (Except TerminationInfo ((Thread M ⊕ PendingStep M) × SharedMem M × SchedulerPool M))
  | .ret (.ok th), shared, pool => .ret (.ok (.inl th, shared, pool))
  | .ret (.error info), _, _ => .ret (.error info)
  | .vis (.inl (.inl q)) k, shared, pool =>
    .vis q (fun r => stepUntilYield (k r) shared pool)
  | .vis (.inl (.inr .yield)) k, shared, pool =>
    .ret (.ok (.inr (k ()), shared, pool))
  | .vis (.inl (.inr (.base cq))) k, shared, pool =>
    (pool.handleConcReq cq).run >>= fun
      | .ok (resp, pool') => stepUntilYield (k resp) shared pool'
      | .error info => .ret (.error info)
  | .vis (.inr q) k, shared, pool =>
    (shared.handleRaceMemCastReq q).run >>= fun
      | .ok (resp, shared') => stepUntilYield (k resp) shared' pool
      | .error info => .ret (.error info)

end

end MiniRust
