/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.MachineState

set_option autoImplicit false

namespace MiniRust

open Specr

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

end MiniRust
