/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundMem

/-!
# Promoted-Local Semantics, Static Typing & AeneasBelt `Machine` Specs (`MiniRustSpec.CompileSound`)

Connects the verbatim AeneasBelt `Upstream` (`Specr` + `MiniRust`) operational TCB to
promoted-local `RegFrameState` semantics and `LeanQbe.T` (`<= std3`, `0` sorry, `0` axiom):
- **`initLocalVal`, `RegFrameState`, `regEvalVal`, `regStep`, `RegSafeExec`, `RegFuncWp`**:
  promoted-local frame semantics faithfully mirroring `Upstream/Lang/LangStep.lean`
  (including zero-sized `unitTy` initialization, `Transmute(bool -> 1-byte Int)`,
  `StorageDead` declared-local validation, and `Intrinsic` return-place validation).
- **`inferCoreExprTy`, `CoreStmtWf`, `CoreTermWf`, `CoreFnOk`**: pure decidable type/CFG checker
  for the compiled scalar-local fragment (`u64`, `u8`, `bool`, `unitTy`, raw thin `ptr`).
- **`MachineStepWp`, `AeneasMachineReach`, `AeneasMachineCallWp`**: total-correctness call
  specification directly over unmodified `MiniRust.Machine.step` and `MiniRust.Machine.createFrame`
  (with `ConcurrentMemory`, `Thread.stepLang`, `expandNonAtomic`, and `stepUntilYield`).
- **`LocalKeysSorted` & `SpecMap` / `findLocalIdx` helpers**: canonical sorted-key invariants.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Sym Fn Module)

@[expose] public section

/-! ## 1. Promoted-Local Operational Semantics (`RegFrameState`, `RegSafeExec`, `RegFuncWp`) -/

/-- Typed value pair (`Value BasicProv × Ty`). -/
structure TypedValue where
  val : Value BasicProv
  ty : Ty
  deriving Repr

/-- Function contract environment for modular call verification. -/
abbrev FnSpecEnv (T : Type) :=
  FnName → List (Value BasicProv) → BasicMem T →
    (Value BasicProv → BasicMem T → Prop) → (BasicMem T → Prop) → Prop

def FnSpecEnv.empty (T : Type) : FnSpecEnv T :=
  fun _ _ _ _ _ => False

/-- Initial value of a newly allocated or deinitialized stack slot in `BasicMem X86_64`:
zero-sized `MiniRust.unitTy` (`List.replicate 0 .Uninit = []`) decodes immediately to
`some MiniRust.unitValue`, whereas positive-sized scalars decode to `none` until initialized. -/
def initLocalVal (ty : Ty) : Option (Value BasicProv) :=
  if ty == MiniRust.unitTy then some MiniRust.unitValue else none

/-- Frame state with non-address-taken locals promoted to typed values alongside
`BasicMem X86_64`. -/
structure RegFrameState where
  bb : BbName
  stmtIdx : Nat
  locals : SpecMap LocalName (Option (Value BasicProv))
  mem : BasicMem X86_64
  deriving Repr

/-- Pure value evaluator on `(fn, locals)` matching `Thread.evalValueLang` on scalar
expressions. -/
def regEvalVal (fn : Function)
    (locals : SpecMap LocalName (Option (Value BasicProv))) : ValueExpr → Option TypedValue
  | .Constant (.Int i) (.Int it) =>
      if it.canRepresent i then some ⟨.Int i, .Int it⟩ else none
  | .Constant (.Bool b) .Bool => some ⟨.Bool b, .Bool⟩
  | .Constant (.PointerWithoutProvenance addr) (.Ptr pt) =>
      if pt == .Raw .None && SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8) then
        some ⟨.Ptr ⟨⟨addr, none⟩, none⟩, .Ptr pt⟩
      else none
  | .Tuple [] ty =>
      if ty == MiniRust.unitTy then some ⟨MiniRust.unitValue, ty⟩ else none
  | .Load (.Local nm) => do
      let ty ← fn.locals.get nm
      let optV ← locals.get nm
      let v ← optV
      some ⟨v, ty⟩
  | .UnOp (.Int .Neg) arg => do
      let ⟨.Int v, .Int it⟩ ← regEvalVal fn locals arg | none
      some ⟨.Int (it.bringInBounds (-v)), .Int it⟩
  | .UnOp (.Cast (.Transmute (.Int dst))) arg => do
      let ⟨.Bool b, .Bool⟩ ← regEvalVal fn locals arg | none
      if dst.size.raw == 1 then
        some ⟨.Int (if b then 1 else 0), .Int dst⟩
      else none
  | .BinOp op lhs rhs => do
      let lv ← regEvalVal fn locals lhs
      let rv ← regEvalVal fn locals rhs
      match op, lv.val, lv.ty, rv.val, rv.ty with
      | .Int iop, .Int l, .Int it1, .Int r, .Int it2 =>
          if it2 == it1 then do
            let res ← evalPureIntBinOp iop it1 l r
            some ⟨.Int res, .Int it1⟩
          else none
      | .Rel rop, .Int l, .Int it1, .Int r, .Int it2 =>
          if it2 == it1 then do
            let b ← evalPureRelOp rop l r
            some ⟨.Bool b, .Bool⟩
          else none
      | .Rel rop, .Ptr lp, .Ptr pt1, .Ptr rp, .Ptr pt2 =>
          if pt1 == .Raw .None && pt2 == .Raw .None &&
              lp.metadata.isNone && rp.metadata.isNone then do
            let b ← evalPureRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr
            some ⟨.Bool b, .Bool⟩
          else none
      | _, _, _, _, _ => none
  | _ => none

/-- Outcome of one `RegFrameState` step. -/
inductive RegOutcome where
  | next (st : RegFrameState)
  | call (callee : FnName) (args : List (Value BasicProv)) (dest : LocalName) (nextBb : BbName)
      (locals : SpecMap LocalName (Option (Value BasicProv))) (mem : BasicMem X86_64)
  | returned (val : Value BasicProv) (mem : BasicMem X86_64)
  | abort (mem : BasicMem X86_64)
  | ub
  deriving Repr

/-- Single statement transition on `RegFrameState` (aligned line-by-line with `LangStep.lean`). -/
def regStepStmt (fn : Function) (st : RegFrameState) : Statement → Option RegFrameState
  | .StorageLive nm =>
      match fn.locals.get nm with
      | none => none
      | some ty =>
          some { st with stmtIdx := st.stmtIdx + 1,
                         locals := st.locals.insertOnly nm (initLocalVal ty) }
  | .StorageDead nm =>
      if (fn.locals.get nm).isNone then none
      else
        let (_, locals') := st.locals.remove nm
        some { st with stmtIdx := st.stmtIdx + 1, locals := locals' }
  | .Validate (.Local nm) _ =>
      match fn.locals.get nm, st.locals.get nm with
      | some _, some (some _) => some { st with stmtIdx := st.stmtIdx + 1 }
      | _, _ => none
  | .PlaceMention (.Local nm) =>
      if (fn.locals.get nm).isSome && st.locals.containsKey nm then
        some { st with stmtIdx := st.stmtIdx + 1 }
      else none
  | .Deinit (.Local nm) =>
      match fn.locals.get nm with
      | some ty =>
          if st.locals.containsKey nm then
            some { st with stmtIdx := st.stmtIdx + 1,
                           locals := st.locals.insertOnly nm (initLocalVal ty) }
          else none
      | none => none
  | .Assign (.Local nm) rhs => do
      let dstTy ← fn.locals.get nm
      if !st.locals.containsKey nm then none
      let tv ← regEvalVal fn st.locals rhs
      if tv.ty != dstTy then none
      some { st with stmtIdx := st.stmtIdx + 1,
                     locals := st.locals.insertOnly nm (some tv.val) }
  | _ => none

/-- Single terminator transition on `RegFrameState` (aligned line-by-line with `LangStep.lean`). -/
def regStepTerm (fn : Function) (st : RegFrameState) : Terminator → RegOutcome
  | .Goto target =>
      if (fn.blocks.get target).isSome then
        .next { st with bb := target, stmtIdx := 0 }
      else .ub
  | .Switch val cases fallback =>
      match regEvalVal fn st.locals val with
      | some ⟨.Int i, .Int _⟩ =>
          let target := (cases.get i).getD fallback
          if (fn.blocks.get target).isSome then
            .next { st with bb := target, stmtIdx := 0 }
          else .ub
      | _ => .ub
  | .Unreachable => .ub
  | .Intrinsic .Abort [] (.Local retLoc) _ =>
      if (fn.locals.get retLoc).isSome && st.locals.containsKey retLoc then
        .abort st.mem
      else .ub
  | .Intrinsic .Assume [condExpr] (.Local retLoc) (some nb) =>
      if fn.locals.get retLoc == some MiniRust.unitTy &&
          st.locals.containsKey retLoc &&
          (fn.blocks.get nb).isSome then
        match regEvalVal fn st.locals condExpr with
        | some ⟨.Bool true, .Bool⟩ =>
            .next { st with bb := nb, stmtIdx := 0,
                            locals := st.locals.insertOnly retLoc (some MiniRust.unitValue) }
        | _ => .ub
      else .ub
  | .Return =>
      match fn.locals.get fn.ret, st.locals.get fn.ret with
      | some _, some (some v) => .returned v st.mem
      | _, _ => .ub
  | _ => .ub

/-- Single small step on `RegFrameState`. -/
def regStep (fn : Function) (st : RegFrameState) : RegOutcome :=
  match fn.blocks.get st.bb with
  | none => .ub
  | some blk =>
      match blk.statements[st.stmtIdx]? with
      | some s =>
          match regStepStmt fn st s with
          | some st' => .next st'
          | none => .ub
      | none => regStepTerm fn st blk.terminator

/-- Initial `RegFrameState` with `fn.ret` set to `initLocalVal retTy` and `fn.args` bound. -/
def initRegFrame (fn : Function) (argVals : List (Value BasicProv))
    (mem : BasicMem X86_64) : RegFrameState :=
  let retInit := match fn.locals.get fn.ret with
    | some ty => initLocalVal ty
    | none => none
  let locs0 : SpecMap LocalName (Option (Value BasicProv)) :=
    SpecMap.empty.insertOnly fn.ret retInit
  let locs1 := (fn.args.zip argVals).foldl (fun m (nm, v) => m.insertOnly nm (some v)) locs0
  ⟨fn.start, 0, locs1, mem⟩

/-- Inductive total-correctness WP for `regStep fn` (Knaster-Tarski least fixed point). -/
def RegSafeExec (calleeEnv : FnSpecEnv X86_64) (fn : Function)
    (Q : Value BasicProv → BasicMem X86_64 → Prop) (A : BasicMem X86_64 → Prop)
    (st0 : RegFrameState) : Prop :=
  ∀ (Inv : RegFrameState → Prop),
    (∀ st,
      (match regStep fn st with
       | .next st' => Inv st'
       | .call callee args dest nb locals mem =>
           ∃ P E, calleeEnv callee args mem P E ∧
             (∀ rv mem', P rv mem' → Inv ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
             (∀ mem', E mem' → A mem')
       | .returned v mem => Q v mem
       | .abort mem => A mem
       | .ub => False) →
      Inv st) →
    Inv st0

/-- Function-level WP for `RegFrameState`. -/
def RegFuncWp (calleeEnv : FnSpecEnv X86_64) (fn : Function)
    (args : List (Value BasicProv)) (mem : BasicMem X86_64)
    (Q : Value BasicProv → BasicMem X86_64 → Prop) (A : BasicMem X86_64 → Prop) : Prop :=
  RegSafeExec calleeEnv fn Q A (initRegFrame fn args mem)

/-- Pointwise relation between `RegFrameState.locals` and QBE `SEnv QVal pf.localSTys`. -/
def RegEnvRel (pf : ParsedFn) (locals : SpecMap LocalName (Option (Value BasicProv)))
    (qEnv : SEnv QVal pf.localSTys) : Prop :=
  ∀ nm idx s,
    findLocalIdx pf.localEntries nm = some (idx, s) →
    ∀ v, locals.get nm = some (some v) →
      ∃ sv : SVal QVal s, qEnv.get idx = some ⟨s, sv⟩ ∧ ValRel s v sv.eval

/-! ## 2. Static Type & CFG Checker (`inferCoreExprTy`, `CoreStmtWf`, `CoreTermWf`, `CoreFnOk`) -/

/-- Supported integer binary operators in the verified scalar fragment
(`Div`/`DivExact`/`Rem` restricted to `.Unsigned`). -/
def coreIntBinOpAllowed (op : IntBinOp) (it : IntType) : Bool :=
  match op with
  | .Add | .AddUnchecked | .Sub | .SubUnchecked | .Mul | .MulUnchecked => true
  | .Div | .DivExact | .Rem => it.signed == .Unsigned
  | _ => false

/-- Pure fuel-bounded static type inference for scalar `ValueExpr`s.
Guarantees all referenced locals exist in `fn.locals`, integer constants are in bounds,
binary operands have matching types, and `Div`/`DivExact`/`Rem` are unsigned. -/
def inferCoreExprTy (fn : Function) : Nat → ValueExpr → Option Ty
  | 0, _ => none
  | _ + 1, .Constant (.Int i) (.Int it) =>
      if (STy.ofTy (.Int it)).isSome && it.canRepresent i then some (.Int it) else none
  | _ + 1, .Constant (.Bool _) .Bool => some .Bool
  | _ + 1, .Constant (.PointerWithoutProvenance addr) (.Ptr pt) =>
      if pt == .Raw .None && SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8) then
        some (.Ptr pt)
      else none
  | _ + 1, .Tuple [] ty =>
      if ty == MiniRust.unitTy then some ty else none
  | _ + 1, .Load (.Local nm) => fn.locals.get nm
  | fuel + 1, .UnOp (.Int .Neg) arg => do
      let .Int it ← inferCoreExprTy fn fuel arg | none
      some (.Int it)
  | fuel + 1, .UnOp (.Cast (.Transmute (.Int dst))) arg => do
      let .Bool ← inferCoreExprTy fn fuel arg | none
      if dst.size.raw == 1 then some (.Int dst) else none
  | fuel + 1, .BinOp (.Int op) lhs rhs => do
      let .Int it1 ← inferCoreExprTy fn fuel lhs | none
      let .Int it2 ← inferCoreExprTy fn fuel rhs | none
      if it2 == it1 && coreIntBinOpAllowed op it1 then some (.Int it1) else none
  | fuel + 1, .BinOp (.Rel rop) lhs rhs =>
      if rop == .Cmp then none
      else do
        let lty ← inferCoreExprTy fn fuel lhs
        let rty ← inferCoreExprTy fn fuel rhs
        match lty, rty with
        | .Int it1, .Int it2 => if it2 == it1 then some .Bool else none
        | .Ptr pt1, .Ptr pt2 =>
            if pt1 == .Raw .None && pt2 == .Raw .None then some .Bool else none
        | _, _ => none
  | _, _ => none

/-- Decidable syntactic + type well-formedness for a statement in the core scalar fragment. -/
def CoreStmtWf (fn : Function) : Statement → Bool
  | .StorageLive nm | .StorageDead nm | .Validate (.Local nm) _
  | .PlaceMention (.Local nm) | .Deinit (.Local nm) =>
      (fn.locals.get nm).isSome
  | .Assign (.Local nm) rhs =>
      match fn.locals.get nm, inferCoreExprTy fn 32 rhs with
      | some dstTy, some rhsTy => rhsTy == dstTy
      | _, _ => false
  | _ => false

/-- Decidable syntactic + type + target-block well-formedness for a terminator. -/
def CoreTermWf (fn : Function) : Terminator → Bool
  | .Goto target => (fn.blocks.get target).isSome
  | .Unreachable | .Return => true
  | .Intrinsic .Abort [] (.Local retLoc) _ => (fn.locals.get retLoc).isSome
  | .Intrinsic .Assume [cond] (.Local retLoc) (some nb) =>
      (fn.locals.get retLoc == some MiniRust.unitTy) &&
      (fn.blocks.get nb).isSome &&
      (inferCoreExprTy fn 32 cond == some .Bool)
  | .Switch val cases fallback =>
      match inferCoreExprTy fn 32 val with
      | some (.Int it) =>
          (fn.blocks.get fallback).isSome &&
          cases.entries.all (fun (k, bb) => it.canRepresent k && (fn.blocks.get bb).isSome)
      | _ => false
  | _ => false

/-- Static well-formedness predicate on a `ParsedFn` for compiler & machine equivalence. -/
def CoreFnOk (pf : ParsedFn) : Prop :=
  (∀ nm ty, pf.fn.locals.get nm = some ty →
    ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s) ∧
  (∀ nm blk, pf.fn.blocks.get nm = some blk →
    ∃ idx, findBbIdx pf.bbEntries nm = some idx ∧ pf.bbEntries[idx]? = some (nm, blk)) ∧
  (∀ p ∈ pf.bbEntries,
    (∀ s ∈ p.2.statements, CoreStmtWf pf.fn s = true) ∧
    CoreTermWf pf.fn p.2.terminator = true)

/-! ## 3. Direct AeneasBelt `MiniRust.Machine.step` Function-Call Specification -/

/-- One-step total-correctness WP for unmodified `MiniRust.Machine.step` on `BasicMem X86_64`. -/
def MachineStepWp
    (Next : Machine (BasicMem X86_64) → Prop)
    (AbortPost : BasicMem X86_64 → Prop)
    (m : Machine (BasicMem X86_64)) : Prop :=
  SpecTreeWp
    (fun
      | .ok m' => Next m'
      | .error .Abort => AbortPost m.mem.memory
      | .error _ => False)
    (Machine.step m).run

/-- Inductive (Knaster-Tarski least fixed point) multi-step reachability over unmodified
`MiniRust.Machine.step` (covering thread-scheduler `pickInt`, stack-allocation `pickInt`,
and split-step `expandNonAtomic` `.yield`/`endAccess` continuations in `m.pending`). -/
def AeneasMachineReach
    (Stop : Machine (BasicMem X86_64) → Prop)
    (AbortPost : BasicMem X86_64 → Prop)
    (m0 : Machine (BasicMem X86_64)) : Prop :=
  ∀ (Inv : Machine (BasicMem X86_64) → Prop),
    (∀ m, Stop m → Inv m) →
    (∀ m, MachineStepWp Inv AbortPost m → Inv m) →
    Inv m0

/-- Reconstruct a `Machine` after one `stepUntilYield` pass in `Machine.step`. -/
def commitStepOutcome (env : GlobalEnv (BasicMem X86_64))
    (outcome : Thread (BasicMem X86_64) ⊕ PendingStep (BasicMem X86_64))
    (shared1 : SharedMem (BasicMem X86_64))
    (pool1 : SchedulerPool (BasicMem X86_64)) : Machine (BasicMem X86_64) :=
  let (threads', pending') := match outcome with
    | .inl thread1 =>
      (pool1.threads.set pool1.active_thread.toNat thread1,
       pool1.pending.set pool1.active_thread.toNat none)
    | .inr k' =>
      (pool1.threads,
       pool1.pending.set pool1.active_thread.toNat (some k'))
  { prog := env.prog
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
    stderr := env.stderr }

/-- Exact AeneasBelt function-call WP directly over unmodified `MiniRust.Machine.createFrame`
and `MiniRust.Machine.step` (`Upstream/Lang/{StepHelpers,LangStep,Machine}.lean`):
1. Positively requires `fn.locals.get fn.ret = some retTy` with a sized `X86_64` layout
   (eliminating standalone vacuity on mistyped or unsized `retTy`).
2. Starting from *any* single-threaded caller `Machine (BasicMem X86_64)` `m0` with caller stack
   `callers ++ [callerFr]`, `pending = [none]`, `mem.active_accesses = []`, headroom `HasFreeAddr`,
   and a valid live aligned caller return slot `callerRetPtr` for `retTy`:
   initializing `fn`'s frame via `m0.createFrame` and pushing it onto thread `0` steps safely via
   `MiniRust.Machine.step` (with zero `Stdout`/`Stderr` I/O) until `fn` pops its frame, tears down
   all its locals (`teardownLocalsLang`), preserves `m0.toGlobalEnv`, `m0.locks`, and all pre-call
   caller allocations `i ≠ retId`, writes `rv` (`Qmr rv`) encoded at `retTy` into `callerRetPtr`,
   and jumps `callerFr` to `nextBb` (`pending = [none]`, `active_accesses = []`), or halts with
   `.Abort` (`Amr`). -/
def AeneasMachineCallWp
    (fn : Function)
    (typedArgs : List (Value BasicProv × Ty))
    (retTy : Ty)
    (Qmr : Value BasicProv → Prop)
    (Amr : Prop) : Prop :=
  fn.locals.get fn.ret = some retTy ∧
  (∃ retSz retAl, retTy.layout? X86_64 = some (.Sized retSz retAl)) ∧
  ∀ (m0 : Machine (BasicMem X86_64))
    (callers : List (StackFrame (BasicMem X86_64)))
    (callerFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (nextBb : BbName)
    (callerRetPtr : ThinPointer BasicProv)
    (retId : Nat) (retSz : Size) (retAl : Align),
    m0.threads = [{ stack := callers ++ [callerFr], state := .Enabled, unwind_payloads := up }] →
    m0.pending = [none] →
    m0.active_thread = 0 →
    m0.mem.active_accesses = [] →
    retTy.layout? X86_64 = some (.Sized retSz retAl) →
    retAl.isAligned callerRetPtr.addr = true →
    (0 < retSz.raw →
      ∃ (hk : retId < m0.mem.memory.allocations.length),
        callerRetPtr = ⟨(m0.mem.memory.allocations[retId]'hk).addr,
                        some (⟨Int.ofNat retId⟩, ())⟩ ∧
        (m0.mem.memory.allocations[retId]'hk).live = true ∧
        (m0.mem.memory.allocations[retId]'hk).data.length = retSz.raw) →
    HasFreeAddr m0.mem.memory →
    NdResultMWp
      (fun (calleeFr, m1) =>
        let thCall : Thread (BasicMem X86_64) :=
          { stack := (callers ++ [callerFr]) ++ [calleeFr],
            state := .Enabled, unwind_payloads := up }
        let mCall := { m1 with threads := [thCall] }
        AeneasMachineReach
          (fun mRet =>
            mRet.threads = [{ stack := callers ++ [callerFr.jumpToBlock nextBb],
                              state := .Enabled, unwind_payloads := up }] ∧
            mRet.pending = [none] ∧
            mRet.mem.active_accesses = [] ∧
            mRet.toGlobalEnv = m0.toGlobalEnv ∧
            mRet.locks = m0.locks ∧
            (∀ i (hi0 : i < m0.mem.memory.allocations.length),
              i ≠ retId →
              ∃ (hi1 : i < mRet.mem.memory.allocations.length),
                mRet.mem.memory.allocations[i]'hi1 = m0.mem.memory.allocations[i]'hi0) ∧
            ∃ rv bs,
              Qmr rv ∧
              retTy.encode X86_64 rv = .ret bs ∧
              (0 < retSz.raw →
                ∃ (hk' : retId < mRet.mem.memory.allocations.length),
                  (mRet.mem.memory.allocations[retId]'hk').live = true ∧
                  (mRet.mem.memory.allocations[retId]'hk').data = bs))
          (fun _ => Amr)
          mCall)
      Amr
      (m0.createFrame fn (.BackToCaller (some nextBb) none callerRetPtr)
        fn.calling_convention retTy typedArgs)

/-! ## 4. Canonical `LocalName` Key-Order Invariant (`LocalKeysSorted`) -/

def lnNat (a : LocalName) : Nat := a.raw.raw.toNat

/-- Strictly ascending key order invariant on `SpecMap LocalName V`. -/
def LocalKeysSorted {V : Type} (m : SpecMap LocalName V) : Prop :=
  List.Pairwise (fun a b => lnNat a < lnNat b) (m.entries.map Prod.fst)

end

/-! ## 5. Foundational `RegSafeExec`, `AeneasMachineReach`, `SpecMap` & `slotAddr` Lemmas -/

public section

theorem RegSafeExec.step_intro {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState}
    (h : match regStep fn st with
      | .next st' => RegSafeExec calleeEnv fn Q A st'
      | .call callee args dest nb locals mem =>
          ∃ P E, calleeEnv callee args mem P E ∧
            (∀ rv mem', P rv mem' →
              RegSafeExec calleeEnv fn Q A ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
            (∀ mem', E mem' → A mem')
      | .returned v mem => Q v mem
      | .abort mem => A mem
      | .ub => False) :
    RegSafeExec calleeEnv fn Q A st := by
  intro Inv hInv
  apply hInv
  cases hs : regStep fn st <;> rw [hs] at h
  · exact h Inv hInv
  · obtain ⟨P, E, hcall, hP, hE⟩ := h
    exact ⟨P, E, hcall, fun rv mem' hp => hP rv mem' hp Inv hInv, hE⟩
  · exact h
  · exact h
  · exact h

theorem RegSafeExec.mono {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q Q' : Value BasicProv → BasicMem X86_64 → Prop}
    {A A' : BasicMem X86_64 → Prop} {st0 : RegFrameState}
    (hQ : ∀ v m, Q v m → Q' v m) (hA : ∀ m, A m → A' m)
    (h : RegSafeExec calleeEnv fn Q A st0) :
    RegSafeExec calleeEnv fn Q' A' st0 := by
  intro Inv hInv
  apply h Inv
  intro st hst
  apply hInv
  cases hs : regStep fn st <;> rw [hs] at hst
  · exact hst
  · obtain ⟨P, E, hcall, hP, hE⟩ := hst
    exact ⟨P, E, hcall, hP, fun m hm => hA m (hE m hm)⟩
  · exact hQ _ _ hst
  · exact hA _ hst
  · exact hst

theorem AeneasMachineReach.here {Stop : Machine (BasicMem X86_64) → Prop}
    {AbortPost : BasicMem X86_64 → Prop} {m : Machine (BasicMem X86_64)}
    (hs : Stop m) : AeneasMachineReach Stop AbortPost m :=
  fun _ hHere _ => hHere m hs

theorem AeneasMachineReach.step {Stop : Machine (BasicMem X86_64) → Prop}
    {AbortPost : BasicMem X86_64 → Prop} {m : Machine (BasicMem X86_64)}
    (hstep : MachineStepWp (AeneasMachineReach Stop AbortPost) AbortPost m) :
    AeneasMachineReach Stop AbortPost m := by
  intro Inv hHere hStep
  apply hStep m
  refine SpecTreeWp.mono ?_ hstep
  intro r hr
  cases r with
  | ok m' => exact hr Inv hHere hStep
  | error e => cases e <;> exact hr

theorem AeneasMachineReach.mono {Stop Stop' : Machine (BasicMem X86_64) → Prop}
    {AbortPost AbortPost' : BasicMem X86_64 → Prop}
    (hS : ∀ m, Stop m → Stop' m) (hA : ∀ mm, AbortPost mm → AbortPost' mm)
    {m : Machine (BasicMem X86_64)} (h : AeneasMachineReach Stop AbortPost m) :
    AeneasMachineReach Stop' AbortPost' m := by
  intro Inv hHere hStep
  refine h Inv (fun m' hs => hHere m' (hS m' hs)) fun m' hst => hStep m' ?_
  refine SpecTreeWp.mono ?_ hst
  intro r hr
  cases r with
  | ok _ => exact hr
  | error e =>
      cases e with
      | Abort => exact hA _ hr
      | _ => exact hr

theorem AeneasMachineReach.trans {Mid Stop : Machine (BasicMem X86_64) → Prop}
    {AbortPost : BasicMem X86_64 → Prop}
    {m : Machine (BasicMem X86_64)}
    (h1 : AeneasMachineReach Mid AbortPost m)
    (h2 : ∀ m', Mid m' → AeneasMachineReach Stop AbortPost m') :
    AeneasMachineReach Stop AbortPost m := by
  intro Inv hHere hStep
  exact h1 Inv (fun m' hm => h2 m' hm Inv hHere hStep) hStep

/-! ## 6. `LocalName` Comparison, `SpecMap` & `findLocalIdx` Lemmas -/

private theorem localName_compare_eq_u32 (r1 r2 : UInt32) :
    compare (LocalName.mk (Name.mk r1)) (LocalName.mk (Name.mk r2)) = compare r1 r2 := rfl

theorem localName_compare_lt_iff (a b : LocalName) :
    compare a b = .lt ↔ lnNat a < lnNat b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  rw [localName_compare_eq_u32]
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, lnNat]
  by_cases hlt : r1.toNat < r2.toNat
  · simp [hlt]
  · by_cases heq : r1 = r2
    · simp [heq]
    · simp [hlt, heq]

theorem localName_compare_eq_iff (a b : LocalName) :
    compare a b = .eq ↔ a = b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  rw [localName_compare_eq_u32]
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt]
  by_cases hlt : r1.toNat < r2.toNat
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro h; cases h; omega
  · by_cases heq : r1 = r2
    · subst heq; simp [hlt]
    · simp only [hlt, heq, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; cases h; exact (heq rfl).elim

theorem localName_compare_gt_iff (a b : LocalName) :
    compare a b = .gt ↔ lnNat b < lnNat a := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  rw [localName_compare_eq_u32]
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, lnNat]
  by_cases hlt : r1.toNat < r2.toNat
  · simp only [hlt, ↓reduceIte]; constructor <;> intro h <;> (try cases h) <;> omega
  · by_cases heq : r1 = r2
    · subst heq; simp [hlt]
    · simp only [hlt, heq, ↓reduceIte, true_iff]
      have hne : r1.toNat ≠ r2.toNat := fun h =>
        heq (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega

theorem localName_beq_iff (a b : LocalName) : (a == b) = true ↔ a = b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  constructor
  · intro h
    have : (r1 == r2) = true := h
    have : r1 = r2 := beq_iff_eq.mp this
    subst this; rfl
  · intro h; cases h; change (r1 == r1) = true; exact beq_iff_eq.mpr rfl

theorem localKeysSorted_empty {V : Type} :
    LocalKeysSorted (SpecMap.empty (K := LocalName) (V := V)) :=
  List.Pairwise.nil

theorem localKeysSorted_insertOnly {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k : LocalName) (v : V) :
    LocalKeysSorted (m.insertOnly k v) := by
  unfold LocalKeysSorted at hs ⊢
  unfold SpecMap.insertOnly SpecMap.insert
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      List.Pairwise (fun a b => lnNat a < lnNat b)
        ((SpecMap.insertSorted k v xs).2.map Prod.fst) ∧
      ∀ x ∈ (SpecMap.insertSorted k v xs).2.map Prod.fst,
        x = k ∨ x ∈ xs.map Prod.fst := by
    intro xs
    induction xs with
    | nil =>
        intro _
        refine ⟨by simp [SpecMap.insertSorted],
          fun x hx => by simp [SpecMap.insertSorted] at hx; exact Or.inl hx⟩
    | cons hd tl ih =>
        intro hpw
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt =>
            have hlt : lnNat k < lnNat ek := (localName_compare_lt_iff k ek).mp hc
            refine ⟨?_, ?_⟩
            · rw [List.map_cons, List.map_cons, List.pairwise_cons]
              refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hpw⟩
              rcases List.mem_cons.mp hy with rfl | htl
              · exact hlt
              · exact Nat.lt_trans hlt (hpw.1 y htl)
            · intro x hx
              simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | rfl | htl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr htl)
        | eq =>
            have heq : k = ek := (localName_compare_eq_iff k ek).mp hc
            subst heq
            refine ⟨List.pairwise_cons.mpr ⟨hpw.1, hpw.2⟩, ?_⟩
            intro x hx
            simp only [List.map_cons, List.mem_cons] at hx ⊢
            rcases hx with rfl | htl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl)
        | gt =>
            have hgt : lnNat ek < lnNat k := (localName_compare_gt_iff k ek).mp hc
            obtain ⟨ih_pw, ih_mem⟩ := ih hpw.2
            refine ⟨?_, ?_⟩
            · rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun y hy => ?_, ih_pw⟩
              rcases ih_mem y hy with rfl | htl
              · exact hgt
              · exact hpw.1 y htl
            · intro x hx
              simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | htl
              · exact Or.inr (Or.inl rfl)
              · rcases ih_mem x htl with rfl | htl'
                · exact Or.inl rfl
                · exact Or.inr (Or.inr htl')
  exact (go m.entries hs).1

theorem localKeysSorted_remove {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k : LocalName) :
    LocalKeysSorted (m.remove k).2 := by
  unfold LocalKeysSorted at hs ⊢
  unfold SpecMap.remove
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      List.Pairwise (fun a b => lnNat a < lnNat b)
        ((SpecMap.removeSorted k xs).2.map Prod.fst) ∧
      ∀ x ∈ (SpecMap.removeSorted k xs).2.map Prod.fst, x ∈ xs.map Prod.fst := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨List.Pairwise.nil, fun _ hx => nomatch hx⟩
    | cons hd tl ih =>
        intro hpw
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.removeSorted]
        cases compare k ek with
        | lt => exact ⟨List.pairwise_cons.mpr hpw, fun _ hx => hx⟩
        | eq => exact ⟨hpw.2, fun _ hx => List.mem_cons_of_mem _ hx⟩
        | gt =>
            obtain ⟨ih_pw, ih_mem⟩ := ih hpw.2
            refine ⟨List.pairwise_cons.mpr ⟨fun y hy => hpw.1 y (ih_mem y hy), ih_pw⟩, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih_mem x htl)
  exact (go m.entries hs).1

theorem specMap_get_insertOnly_eq {V : Type} (m : SpecMap LocalName V)
    (k : LocalName) (v : V) :
    (m.insertOnly k v).get k = some v := by
  unfold SpecMap.insertOnly SpecMap.insert SpecMap.get
  have hself : (compare k k == .eq) = true :=
    beq_iff_eq.mpr ((localName_compare_eq_iff k k).mpr rfl)
  have go : ∀ (xs : List (LocalName × V)),
      ((SpecMap.insertSorted k v xs).2.find? (fun (ek, _) => compare ek k == .eq)) =
        some (k, v) := by
    intro xs
    induction xs with
    | nil => simp [SpecMap.insertSorted, hself]
    | cons hd tl ih =>
        rcases hd with ⟨ek, ev⟩
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt => simp [hself]
        | eq => simp [hself]
        | gt =>
            have hne : (compare ek k == .eq) = false :=
              Bool.eq_false_iff.mpr fun h => by
                have heq : ek = k := (localName_compare_eq_iff ek k).mp (beq_iff_eq.mp h)
                subst heq
                rw [(localName_compare_eq_iff ek ek).mpr rfl] at hc; cases hc
            dsimp only; rw [List.find?_cons, hne]; exact ih
  dsimp only
  rw [go m.entries]

theorem specMap_get_insertOnly_ne {V : Type} (m : SpecMap LocalName V)
    {k k' : LocalName} (hne : k' ≠ k) (v : V) :
    (m.insertOnly k v).get k' = m.get k' := by
  unfold SpecMap.insertOnly SpecMap.insert SpecMap.get
  have hkf : (compare k k' == .eq) = false :=
    Bool.eq_false_iff.mpr fun h =>
      hne ((localName_compare_eq_iff k k').mp (beq_iff_eq.mp h)).symm
  have go : ∀ (xs : List (LocalName × V)),
      ((SpecMap.insertSorted k v xs).2.find? (fun (ek, _) => compare ek k' == .eq)) =
        xs.find? (fun (ek, _) => compare ek k' == .eq) := by
    intro xs
    induction xs with
    | nil => simp [SpecMap.insertSorted, hkf]
    | cons hd tl ih =>
        rcases hd with ⟨ek, ev⟩
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt => simp [hkf]
        | eq =>
            have heq : k = ek := (localName_compare_eq_iff k ek).mp hc
            subst heq; simp [hkf]
        | gt =>
            dsimp only [List.find?]
            cases compare ek k' == .eq with
            | true => rfl
            | false => exact ih
  dsimp only
  rw [go m.entries]

theorem specMap_get_remove_sub {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k k' : LocalName) (v : V)
    (h : (m.remove k).2.get k' = some v) : m.get k' = some v := by
  unfold LocalKeysSorted at hs
  unfold SpecMap.remove at h
  unfold SpecMap.get at h ⊢
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      ∀ (p : LocalName × V),
        ((SpecMap.removeSorted k xs).2.find? (fun (ek, _) => compare ek k' == .eq)) = some p →
        xs.find? (fun (ek, _) => compare ek k' == .eq) = some p := by
    intro xs
    induction xs with
    | nil => intro _ p hp; simp [SpecMap.removeSorted] at hp
    | cons hd tl ih =>
        intro hpw p hp
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.removeSorted] at hp
        cases hc : compare k ek with
        | lt => rw [hc] at hp; exact hp
        | eq =>
            rw [hc] at hp; dsimp only at hp
            have hp_mem : p ∈ tl := List.mem_of_find?_eq_some hp
            have hps := List.find?_some hp
            have hp_k : p.1 = k' := (localName_compare_eq_iff p.1 k').mp (beq_iff_eq.mp hps)
            have hlt : lnNat ek < lnNat k' := by
              rw [← hp_k]; exact hpw.1 p.1 (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)
            have hf : (compare ek k' == .eq) = false :=
              Bool.eq_false_iff.mpr fun hb => by
                have heq : ek = k' := (localName_compare_eq_iff ek k').mp (beq_iff_eq.mp hb)
                subst heq; exact Nat.lt_irrefl _ hlt
            simp only [List.find?, hf]
            exact hp
        | gt =>
            rw [hc] at hp; dsimp only [List.find?] at hp ⊢
            cases hf : compare ek k' == .eq with
            | true => rw [hf] at hp; exact hp
            | false => rw [hf] at hp; exact ih hpw.2 p hp
  cases hf : (SpecMap.removeSorted k m.entries).2.find?
      (fun (ek, _) => compare ek k' == .eq) with
  | none => rw [hf] at h; cases h
  | some p =>
      rw [hf] at h; cases h
      rw [go m.entries hs p hf]

private theorem findLocalIdx_go_le (nm : LocalName) :
    ∀ (m k : Nat) (s : STy) (ys : List (LocalName × STy)),
      findLocalIdx.go nm m ys = some (k, s) → m ≤ k
  | _, _, _, [], h => by simp [findLocalIdx.go] at h
  | m, k, s, (_, _) :: ys', h => by
      dsimp only [findLocalIdx.go] at h
      split at h
      · cases h; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (findLocalIdx_go_le nm (m + 1) k s ys' h)

theorem findLocalIdx_inj {locs : List (LocalName × STy)} {nm1 nm2 : LocalName}
    {idx : Nat} {s1 s2 : STy}
    (h1 : findLocalIdx locs nm1 = some (idx, s1))
    (h2 : findLocalIdx locs nm2 = some (idx, s2)) :
    nm1 = nm2 ∧ s1 = s2 := by
  unfold findLocalIdx at h1 h2
  have go : ∀ (k : Nat) (xs : List (LocalName × STy)),
      findLocalIdx.go nm1 k xs = some (idx, s1) →
      findLocalIdx.go nm2 k xs = some (idx, s2) →
      nm1 = nm2 ∧ s1 = s2 := by
    intro k xs
    induction xs generalizing k with
    | nil => intro h _; simp [findLocalIdx.go] at h
    | cons hd tl ih =>
        intro ha hb
        rcases hd with ⟨k', s'⟩
        dsimp only [findLocalIdx.go] at ha hb
        by_cases h1e : (k' == nm1) = true
        · simp only [h1e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩
          by_cases h2e : (k' == nm2) = true
          · simp only [h2e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
            rcases hb with ⟨_, rfl⟩
            exact ⟨((localName_beq_iff k' nm1).mp h1e).symm.trans
              ((localName_beq_iff k' nm2).mp h2e), rfl⟩
          · simp only [h2e] at hb
            have := findLocalIdx_go_le nm2 (k + 1) k s2 tl hb
            omega
        · simp only [h1e] at ha
          by_cases h2e : (k' == nm2) = true
          · simp only [h2e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
            rcases hb with ⟨rfl, rfl⟩
            have := findLocalIdx_go_le nm1 (k + 1) k s1 tl ha
            omega
          · simp only [h2e] at hb
            exact ih (k + 1) ha hb
  exact go 0 locs h1 h2

theorem findLocalIdx_lt {locs : List (LocalName × STy)} {nm : LocalName}
    {idx : Nat} {s : STy} (h : findLocalIdx locs nm = some (idx, s)) :
    idx < locs.length := by
  unfold findLocalIdx at h
  have go : ∀ (k : Nat) (xs : List (LocalName × STy)),
      findLocalIdx.go nm k xs = some (idx, s) → idx < k + xs.length := by
    intro k xs
    induction xs generalizing k with
    | nil => intro h0; simp [findLocalIdx.go] at h0
    | cons hd tl ih =>
        intro h0
        rcases hd with ⟨k', s'⟩
        dsimp only [findLocalIdx.go] at h0
        split at h0
        · cases h0; simp
        · have := ih (k + 1) h0
          simp only [List.length_cons]; omega
  simpa using go 0 locs h

end

end LeanQbe.T.Frontend.MiniRustSpec
