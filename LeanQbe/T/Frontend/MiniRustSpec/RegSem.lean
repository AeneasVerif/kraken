/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Compile
public import LeanQbe.T.Frontend.MiniRustSpec.StepKit

/-!
# QBE-Free Promoted-Local Semantics & AeneasBelt `Machine` Specs (`MiniRustSpec.RegSem`)

Pure source-side semantics and specifications over verbatim AeneasBelt `Upstream` (`Specr` +
`MiniRust`), with **zero `LeanQbe.T.WPLemmas` dependency** (`<= std3`, `0` sorry, `0` axiom):
- **`initLocalVal`, `RegFrameState`, `regEvalVal`, `regStep`, `RegSafeExec`, `RegFuncWp`**:
  promoted-local frame semantics faithfully mirroring `Upstream/Lang/LangStep.lean`
  (including zero-sized `unitTy` initialization, `Transmute(bool -> 1-byte Int)`,
  `StorageDead` declared-local validation, and `Intrinsic` return-place validation).
- **`inferCoreExprTy`, `CoreStmtWf`, `CoreTermWf`, `CoreFnOk`, `checkCoreFnOk`**: pure decidable
  type/CFG checker (`coreFnOk_of_check` reduces via `rfl` / `by decide`) for the compiled
  scalar-local fragment (`u64`, `u8`, `bool`, `unitTy`, raw thin `ptr`).
- **`HasFreeAddr`, `MachineStepWp`, `AeneasMachineReach`, `AeneasMachineCallWp`**:
  total-correctness call specification directly over unmodified `MiniRust.Machine.step` and
  `MiniRust.Machine.createFrame` (`ConcurrentMemory`, `Thread.stepLang`, `expandNonAtomic`,
  `stepUntilYield`).
- **Scalar `IntType`/`PtrType`/`STy` helpers**: `canRepresent_bringInBounds`,
  `bringInBounds_of_canRepresent`, `canRepresent_unsigned_bounds`, `canRepresent_ofNat_unsigned`,
  `intType_beq_iff`, `ptrType_beq_raw_none`, `sty_ofTy_int_inv`.
- **`LocalKeysSorted` & `SpecMap` / `findLocalIdx` / `RegStepKit` helpers**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

@[expose] public section

/-! ## 1. Promoted-Local Operational Semantics (`RegFrameState`, `RegSafeExec`, `RegFuncWp`) -/

/-- Typed value pair (`Value BasicProv × Ty`). -/
structure TypedValue where
  val : Value BasicProv
  ty : Ty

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

/-- Kernel-reducible structural equality for core scalar `MiniRust.Ty`s
(avoids well-founded `Ty.beq` so `rfl` / `decide` reduce directly). -/
def coreTyEq (t1 t2 : Ty) : Bool :=
  let tag : Ty → Option (Sum (Sum IntType Bool) (Sum PtrType TupleHeadLayout))
    | .Int a => some (.inl (.inl a))
    | .Bool => some (.inl (.inr true))
    | .Ptr a => some (.inr (.inl a))
    | .Tuple [] h none => some (.inr (.inr h))
    | _ => none
  match tag t1 with
  | some k1 =>
      match tag t2 with
      | some k2 => decide (k1 = k2)
      | none => false
  | none => false

/-- Kernel-reducible statement check matching `CoreStmtWf` (uses `coreTyEq` instead of `Ty.beq`). -/
def checkCoreStmtOk (fn : Function) (s : Statement) : Bool :=
  match s with
  | .StorageLive nm => (fn.locals.get nm).isSome
  | .StorageDead nm => (fn.locals.get nm).isSome
  | .Validate (.Local nm) _ => (fn.locals.get nm).isSome
  | .PlaceMention (.Local nm) => (fn.locals.get nm).isSome
  | .Deinit (.Local nm) => (fn.locals.get nm).isSome
  | .Assign (.Local nm) rhs =>
      match fn.locals.get nm with
      | some dstTy =>
          match inferCoreExprTy fn 32 rhs with
          | some rhsTy => coreTyEq rhsTy dstTy
          | none => false
      | none => false
  | _ => false

/-- Kernel-reducible terminator check matching `CoreTermWf` (avoids `Ty.beq`). -/
def checkCoreTermOk (fn : Function) (t : Terminator) : Bool :=
  match t with
  | .Goto target => (fn.blocks.get target).isSome
  | .Unreachable => true
  | .Return => true
  | .Intrinsic .Abort [] (.Local retLoc) _ => (fn.locals.get retLoc).isSome
  | .Intrinsic .Assume [cond] (.Local retLoc) (some nb) =>
      (match fn.locals.get retLoc with
       | some ty => coreTyEq ty MiniRust.unitTy
       | none => false) &&
      (fn.blocks.get nb).isSome &&
      (match inferCoreExprTy fn 32 cond with
       | some ty => coreTyEq ty .Bool
       | none => false)
  | .Switch val cases fallback =>
      match inferCoreExprTy fn 32 val with
      | some (.Int it) =>
          (fn.blocks.get fallback).isSome &&
          cases.entries.all (fun (k, bb) => it.canRepresent k && (fn.blocks.get bb).isSome)
      | _ => false
  | _ => false

/-- Kernel-reducible well-formedness check for a `BasicBlock`. -/
def checkCoreBlockOk (fn : Function) (blk : BasicBlock) : Bool :=
  blk.statements.all (checkCoreStmtOk fn) && checkCoreTermOk fn blk.terminator

/-- Check that every `(nm, _)` at index `i` in `bbs` maps via `findBbIdx bbs nm` to `some i`. -/
def checkBbIdxMap (bbs : List (BbName × BasicBlock)) : Bool :=
  let rec go (i : Nat) : List (BbName × BasicBlock) → Bool
    | [] => true
    | (nm, _) :: rest => (findBbIdx bbs nm == some i) && go (i + 1) rest
  go 0 bbs

/-- Kernel-reducible checker for `CoreFnOk pf` (discharged via `coreFnOk_of_check (by decide)`
or `coreFnOk_of_check rfl`). -/
def checkCoreFnOk (pf : ParsedFn) : Bool :=
  (pf.fn.locals.entries.all fun (nm, ty) =>
    match findLocalIdx pf.localEntries nm with
    | some (_, s1) =>
        match STy.ofTy ty with
        | some s2 => decide (s1 = s2)
        | none => false
    | none => false) &&
  checkBbIdxMap pf.bbEntries &&
  (pf.bbEntries.all fun (_, blk) => checkCoreBlockOk pf.fn blk)

/-! ## 3. Direct AeneasBelt `MiniRust.Machine.step` Function-Call Specification -/

/-- Finite-address-space headroom invariant ensuring `BasicMemory.allocate` can always
instantiate demonic `pickInt` for frame-local stack allocations. -/
def HasFreeAddr (mm : BasicMem X86_64) : Prop :=
  ∃ base : Int, 0 < base ∧ base + 65536 < (2 : Int) ^ 64 ∧
    ∀ a ∈ mm.allocations, a.live = true → a.addr + Int.ofNat a.data.length ≤ base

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

/-! ## 4b. Canonical Typed AST Derivations (`CoreExprTyped`, `CoreStmtTyped`, `CoreTermTyped`) -/

/-- Canonical fuel-indexed inductive derivation of `inferCoreExprTy fn fuel e = some ty`,
resolving all static type, width, and bound side conditions once so downstream simulation,
`checkWf`, and QBE lowering proofs induct on 10 clean constructors instead of repeating
250-line nested `ValueExpr` splits. -/
inductive CoreExprTyped (fn : Function) : Nat → ValueExpr → Ty → Prop where
  | constInt {fuel : Nat} {i : Int} {it : IntType} :
      (it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) →
      it.canRepresent i = true →
      CoreExprTyped fn (fuel + 1) (.Constant (.Int i) (.Int it)) (.Int it)
  | constBool {fuel : Nat} (b : Bool) :
      CoreExprTyped fn (fuel + 1) (.Constant (.Bool b) .Bool) .Bool
  | constPtr {fuel : Nat} {addr : Int} :
      SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8) = true →
      CoreExprTyped fn (fuel + 1) (.Constant (.PointerWithoutProvenance addr) (.Ptr (.Raw .None)))
        (.Ptr (.Raw .None))
  | unitTuple {fuel : Nat} :
      CoreExprTyped fn (fuel + 1) (.Tuple [] MiniRust.unitTy) MiniRust.unitTy
  | loadLocal {fuel : Nat} {nm : LocalName} {ty : Ty} :
      fn.locals.get nm = some ty →
      CoreExprTyped fn (fuel + 1) (.Load (.Local nm)) ty
  | intNeg {fuel : Nat} {arg : ValueExpr} {it : IntType} :
      CoreExprTyped fn fuel arg (.Int it) →
      CoreExprTyped fn (fuel + 1) (.UnOp (.Int .Neg) arg) (.Int it)
  | transmuteBool {fuel : Nat} {arg : ValueExpr} {dst : IntType} :
      dst.size.raw = 1 →
      CoreExprTyped fn fuel arg .Bool →
      CoreExprTyped fn (fuel + 1) (.UnOp (.Cast (.Transmute (.Int dst))) arg) (.Int dst)
  | binInt {fuel : Nat} {iop : IntBinOp} {lhs rhs : ValueExpr} {it : IntType} :
      coreIntBinOpAllowed iop it = true →
      CoreExprTyped fn fuel lhs (.Int it) →
      CoreExprTyped fn fuel rhs (.Int it) →
      CoreExprTyped fn (fuel + 1) (.BinOp (.Int iop) lhs rhs) (.Int it)
  | binRelInt {fuel : Nat} {rop : RelOp} {lhs rhs : ValueExpr} {it : IntType} :
      (rop == .Cmp) = false →
      CoreExprTyped fn fuel lhs (.Int it) →
      CoreExprTyped fn fuel rhs (.Int it) →
      CoreExprTyped fn (fuel + 1) (.BinOp (.Rel rop) lhs rhs) .Bool
  | binRelPtr {fuel : Nat} {rop : RelOp} {lhs rhs : ValueExpr} :
      (rop == .Cmp) = false →
      CoreExprTyped fn fuel lhs (.Ptr (.Raw .None)) →
      CoreExprTyped fn fuel rhs (.Ptr (.Raw .None)) →
      CoreExprTyped fn (fuel + 1) (.BinOp (.Rel rop) lhs rhs) .Bool

/-- Canonical inductive derivation of `CoreStmtWf fn s = true`. -/
inductive CoreStmtTyped (fn : Function) : Statement → Prop where
  | storageLive {nm : LocalName} {ty : Ty} :
      fn.locals.get nm = some ty → CoreStmtTyped fn (.StorageLive nm)
  | storageDead {nm : LocalName} {ty : Ty} :
      fn.locals.get nm = some ty → CoreStmtTyped fn (.StorageDead nm)
  | validateLocal {nm : LocalName} {ty : Ty} (fnEntry : Bool) :
      fn.locals.get nm = some ty → CoreStmtTyped fn (.Validate (.Local nm) fnEntry)
  | placeMentionLocal {nm : LocalName} {ty : Ty} :
      fn.locals.get nm = some ty → CoreStmtTyped fn (.PlaceMention (.Local nm))
  | deinitLocal {nm : LocalName} {ty : Ty} :
      fn.locals.get nm = some ty → CoreStmtTyped fn (.Deinit (.Local nm))
  | assignLocal {nm : LocalName} {rhs : ValueExpr} {dstTy rhsTy : Ty} :
      fn.locals.get nm = some dstTy →
      CoreExprTyped fn 32 rhs rhsTy →
      (rhsTy == dstTy) = true →
      CoreStmtTyped fn (.Assign (.Local nm) rhs)

/-- Canonical inductive derivation of `CoreTermWf fn t = true`. -/
inductive CoreTermTyped (fn : Function) : Terminator → Prop where
  | goto {target : BbName} :
      (fn.blocks.get target).isSome = true → CoreTermTyped fn (.Goto target)
  | unreachable : CoreTermTyped fn .Unreachable
  | return_ : CoreTermTyped fn .Return
  | abort {retLoc : LocalName} {nb : Option BbName} {rty : Ty} :
      fn.locals.get retLoc = some rty →
      CoreTermTyped fn (.Intrinsic .Abort [] (.Local retLoc) nb)
  | assume {cond : ValueExpr} {retLoc : LocalName} {nb : BbName} :
      fn.locals.get retLoc = some MiniRust.unitTy →
      (fn.blocks.get nb).isSome = true →
      CoreExprTyped fn 32 cond .Bool →
      CoreTermTyped fn (.Intrinsic .Assume [cond] (.Local retLoc) (some nb))
  | switchInt {val : ValueExpr} {cases : SpecMap Int BbName} {fallback : BbName} {it : IntType} :
      CoreExprTyped fn 32 val (.Int it) →
      (fn.blocks.get fallback).isSome = true →
      (∀ p ∈ cases.entries, it.canRepresent p.1 = true ∧ (fn.blocks.get p.2).isSome = true) →
      CoreTermTyped fn (.Switch val cases fallback)

end

/-! ## 5. Scalar `IntType` / `PtrType` / `STy` Bounds & Equality Helpers -/

public section

private theorem emod_eq_mod (a b : Int) : Int.emod a b = a % b := rfl
private theorem intOfNat_eq_cast (n : Nat) : Int.ofNat n = (n : Int) := rfl

theorem canRepresent_bringInBounds (it : IntType) (x : Int)
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8) :
    it.canRepresent (it.bringInBounds x) = true := by
  unfold IntType.canRepresent SpecInt.inBounds IntType.bringInBounds SpecInt.bringInBounds
  have hnz : it.size.isZero = false := by
    unfold Size.isZero; rcases hsz with h | h | h | h <;> (rw [h]; rfl)
  simp only [hnz, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, beq_iff_eq,
    emod_eq_mod]
  cases it.signed with
  | Unsigned => exact (Int.emod_emod x _).symm
  | Signed =>
      dsimp only
      split
      · rename_i hge
        rw [Int.sub_emod_right, Int.emod_emod]
        simp only [hge, ↓reduceIte]
      · rename_i hlt
        rw [Int.emod_emod]
        simp only [hlt, ↓reduceIte]

theorem bringInBounds_of_canRepresent {it : IntType} {x : Int}
    (hrep : it.canRepresent x = true) : it.bringInBounds x = x := by
  unfold IntType.canRepresent SpecInt.inBounds at hrep
  unfold IntType.bringInBounds
  rw [Bool.and_eq_true, beq_iff_eq] at hrep
  exact hrep.2.symm

/-- Pure bounds for representable unsigned integers: `0 ≤ x < 2 ^ (it.size.raw * 8)`. -/
theorem canRepresent_unsigned_bounds (it : IntType) (x : Int)
    (hs : it.signed = .Unsigned) (hrep : it.canRepresent x = true) :
    0 ≤ x ∧ x < (2 ^ (it.size.raw * 8) : Nat) := by
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds at hrep
  rw [hs] at hrep
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, emod_eq_mod, intOfNat_eq_cast] at hrep
  rcases hrep with ⟨hnz, hxeq⟩
  simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hxeq
  have hM : 0 < 2 ^ (it.size.raw * 8) := Nat.two_pow_pos _
  have hm : (0 : Int) < (2 ^ (it.size.raw * 8) : Nat) := by omega
  exact ⟨hxeq ▸ Int.emod_nonneg x (Int.ne_of_gt hm), hxeq ▸ Int.emod_lt_of_pos x hm⟩

/-- Any natural `n < 2 ^ (it.size.raw * 8)` is representable in an unsigned scalar `IntType`. -/
theorem canRepresent_ofNat_unsigned (it : IntType)
    (hs : it.signed = .Unsigned)
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    {n : Nat} (hlt : n < 2 ^ (it.size.raw * 8)) :
    it.canRepresent (Int.ofNat n) = true := by
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds
  rw [hs]
  have hnz : it.size.isZero = false := by
    unfold Size.isZero; rcases hsz with h | h | h | h <;> (rw [h]; rfl)
  simp only [hnz, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  change Int.ofNat n = Int.ofNat n % Int.ofNat (2 ^ (it.size.raw * 8))
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.natCast_emod, Nat.mod_eq_of_lt hlt]

theorem intType_beq_iff (a b : IntType) : (a == b) = true ↔ a = b := by
  rcases a with ⟨s1, ⟨n1⟩⟩
  rcases b with ⟨s2, ⟨n2⟩⟩
  change (s1 == s2 && n1 == n2) = true ↔ IntType.mk s1 ⟨n1⟩ = IntType.mk s2 ⟨n2⟩
  have hs : (s1 == s2) = true ↔ s1 = s2 := by cases s1 <;> cases s2 <;> decide
  rw [Bool.and_eq_true, hs, beq_iff_eq]
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro h; cases h; exact ⟨rfl, rfl⟩

theorem ptrType_beq_raw_none {pt : PtrType} (h : (pt == .Raw .None) = true) :
    pt = .Raw .None := by
  cases pt with
  | Raw mk => cases mk <;> first | rfl | cases h
  | _ => cases h

theorem sty_ofTy_int_inv {it : IntType} {s : STy} (h : STy.ofTy (.Int it) = some s) :
    ∃ hsz, s = .int it hsz := by
  change (if h1 : it.size.raw = 1 then some (.int it (Or.inl h1))
    else if h2 : it.size.raw = 2 then some (.int it (Or.inr (Or.inl h2)))
    else if h4 : it.size.raw = 4 then some (.int it (Or.inr (Or.inr (Or.inl h4))))
    else if h8 : it.size.raw = 8 then some (.int it (Or.inr (Or.inr (Or.inr h8))))
    else none) = some s at h
  by_cases h1 : it.size.raw = 1
  · rw [dite_eq_left h1] at h; cases h; exact ⟨Or.inl h1, rfl⟩
  · rw [dite_eq_right h1] at h
    by_cases h2 : it.size.raw = 2
    · rw [dite_eq_left h2] at h; cases h; exact ⟨Or.inr (Or.inl h2), rfl⟩
    · rw [dite_eq_right h2] at h
      by_cases h4 : it.size.raw = 4
      · rw [dite_eq_left h4] at h; cases h; exact ⟨Or.inr (Or.inr (Or.inl h4)), rfl⟩
      · rw [dite_eq_right h4] at h
        by_cases h8 : it.size.raw = 8
        · rw [dite_eq_left h8] at h; cases h; exact ⟨Or.inr (Or.inr (Or.inr h8)), rfl⟩
        · rw [dite_eq_right h8] at h; cases h

/-! ## 6. Foundational `RegSafeExec` & `AeneasMachineReach` Lemmas -/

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

/-! ## 7. `LocalName` Comparison, `SpecMap` & `findLocalIdx` Lemmas -/

private theorem localName_compare_eq_u32 (r1 r2 : UInt32) :
    compare (LocalName.mk (Name.mk r1)) (LocalName.mk (Name.mk r2)) = compare r1 r2 := rfl

theorem localName_compare_lt_iff (a b : LocalName) :
    compare a b = .lt ↔ lnNat a < lnNat b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  rw [localName_compare_eq_u32]
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, lnNat]
  by_cases hlt : r1.toNat < r2.toNat
  · simp only [hlt, ↓reduceIte]
  · by_cases heq : r1 = r2
    · subst heq
      simp only [hlt, ↓reduceIte]
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
    · simp only [hlt, heq, ↓reduceIte]
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)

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
    · subst heq; simp only [hlt, ↓reduceIte]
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
    · subst heq
      simp only [hlt, ↓reduceIte]
      exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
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
        refine ⟨List.pairwise_singleton _ _, fun x hx => Or.inl (List.mem_singleton.mp hx)⟩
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
    | nil => dsimp only [SpecMap.insertSorted, List.find?]; rw [hself]
    | cons hd tl ih =>
        rcases hd with ⟨ek, ev⟩
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt => dsimp only [List.find?]; rw [hself]
        | eq => dsimp only [List.find?]; rw [hself]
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
    | nil => dsimp only [SpecMap.insertSorted, List.find?]; rw [hkf]
    | cons hd tl ih =>
        rcases hd with ⟨ek, ev⟩
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt => dsimp only [List.find?]; rw [hkf]
        | eq =>
            have heq : k = ek := (localName_compare_eq_iff k ek).mp hc
            subst heq; dsimp only [List.find?]; rw [hkf]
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
    | nil => intro _ p hp; cases hp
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
      findLocalIdx.go nm m ys = some (k, s) → m ≤ k := by
  intro m k s ys
  induction ys generalizing m with
  | nil => intro h; cases h
  | cons hd tl ih =>
      intro h
      dsimp only [findLocalIdx.go] at h
      split at h
      · cases h; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih (m + 1) h)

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
    | nil => intro h _; cases h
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
    | nil => intro h0; cases h0
    | cons hd tl ih =>
        intro h0
        rcases hd with ⟨k', s'⟩
        dsimp only [findLocalIdx.go] at h0
        split at h0
        · cases h0; rw [List.length_cons]; omega
        · have := ih (k + 1) h0
          simp only [List.length_cons]; omega
  have := go 0 locs h
  omega

/-! ## 8. Core `Ty` Reflexive `BEq`, `initLocalVal`, `SpecMap Int` & Pure Operator Helpers -/

private theorem size_beq_refl (s : Size) : (s == s) = true := by
  rcases s with ⟨n⟩; exact beq_self_eq_true n

private theorem align_beq_refl (a : Align) : (a == a) = true := by
  rcases a with ⟨n⟩; exact beq_self_eq_true n

private theorem traitName_beq_refl (n : TraitName) : (n == n) = true := by
  rcases n with ⟨⟨r⟩⟩; exact beq_self_eq_true r

private theorem intType_beq_refl (it : IntType) : (it == it) = true := by
  rcases it with ⟨s, ⟨n⟩⟩
  change (s == s && n == n) = true
  have hs : (s == s) = true := by cases s <;> rfl
  rw [hs]; exact beq_self_eq_true n

private theorem tupleHeadLayout_beq_refl (h : TupleHeadLayout) : (h == h) = true := by
  rcases h with ⟨⟨e⟩, ⟨a⟩, p⟩
  cases p with
  | none =>
      change (e == e && a == a && true) = true
      rw [beq_self_eq_true e, beq_self_eq_true a]; rfl
  | some pa =>
      rcases pa with ⟨k⟩
      change (e == e && a == a && (k == k)) = true
      rw [beq_self_eq_true e, beq_self_eq_true a, beq_self_eq_true k]; rfl

private theorem layoutStrategy_beq_refl (l : LayoutStrategy) : (l == l) = true := by
  induction l with
  | Sized s a =>
      change (s == s && a == a) = true
      rw [size_beq_refl, align_beq_refl]; rfl
  | Slice s a =>
      change (s == s && a == a) = true
      rw [size_beq_refl, align_beq_refl]; rfl
  | TraitObject n => exact traitName_beq_refl n
  | Tuple h t ih =>
      change (h == h && t == t) = true
      rw [tupleHeadLayout_beq_refl, ih]; rfl

private theorem list_offset_size_beq_refl (xs : List (Offset × Size)) : (xs == xs) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      change ((a == a && b == b) && (tl == tl)) = true
      rw [size_beq_refl, size_beq_refl, ih]; rfl

private theorem unsafeCellStrategy_beq_refl (u : UnsafeCellStrategy) : (u == u) = true := by
  induction u with
  | Sized cs => exact list_offset_size_beq_refl cs
  | Slice cs => exact list_offset_size_beq_refl cs
  | TraitObject => rfl
  | Tuple cs t ih =>
      change (cs == cs && t == t) = true
      rw [list_offset_size_beq_refl, ih]; rfl

private theorem pointeeInfo_beq_refl (info : PointeeInfo) : (info == info) = true := by
  rcases info with ⟨lay, inh, uc, fr, unp⟩
  change (lay == lay && (inh == inh && (uc == uc && (fr == fr && unp == unp)))) = true
  rw [layoutStrategy_beq_refl, unsafeCellStrategy_beq_refl,
    beq_self_eq_true inh, beq_self_eq_true fr, beq_self_eq_true unp]; rfl

private theorem ptrType_beq_refl (p : PtrType) : (p == p) = true := by
  cases p with
  | Ref m info =>
      have hm : (m == m) = true := by cases m <;> rfl
      change (m == m && info == info) = true
      rw [hm, pointeeInfo_beq_refl]; rfl
  | Box info => exact pointeeInfo_beq_refl info
  | Raw mk =>
      cases mk with
      | None => rfl
      | ElementCount => rfl
      | VTablePointer n => exact traitName_beq_refl n
  | FnPtr => rfl
  | VTablePtr n => exact traitName_beq_refl n

private theorem primPattern_beq_refl (p : PrimPattern) : (p == p) = true := by
  cases p with
  | PatternedInt ns =>
      change (ns == ns) = true
      induction ns with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨a, b⟩
          change ((a == a && b == b) && (tl == tl)) = true
          rw [beq_self_eq_true a, beq_self_eq_true b, ih]; rfl
  | PatternedPtrNonNull => rfl

private theorem ty_beq_int (it : IntType) : (Ty.Int it == .Int it) = true := by
  show MiniRust.Ty.beq (.Int it) (.Int it) = true
  unfold MiniRust.Ty.beq; exact intType_beq_refl it

private theorem ty_beq_bool : (Ty.Bool == .Bool) = true := by
  show MiniRust.Ty.beq .Bool .Bool = true
  unfold MiniRust.Ty.beq; rfl

private theorem ty_beq_ptr (pt : PtrType) : (Ty.Ptr pt == .Ptr pt) = true := by
  show MiniRust.Ty.beq (.Ptr pt) (.Ptr pt) = true
  unfold MiniRust.Ty.beq; exact ptrType_beq_refl pt

private theorem ty_beq_tuple_empty (h : TupleHeadLayout) :
    (Ty.Tuple [] h none == .Tuple [] h none) = true := by
  show MiniRust.Ty.beq (.Tuple [] h none) (.Tuple [] h none) = true
  unfold MiniRust.Ty.beq MiniRust.Ty.beqFields MiniRust.Ty.beqOpt
  simp only [Bool.true_and, Bool.and_true]
  exact tupleHeadLayout_beq_refl h

theorem ty_beq_unit : (MiniRust.unitTy == MiniRust.unitTy) = true :=
  ty_beq_tuple_empty ⟨Size.ZERO, Align.ONE, none⟩

theorem ty_beq_bool_iff (t : Ty) : (t == .Bool) = true ↔ t = .Bool := by
  constructor
  · intro h; change MiniRust.Ty.beq t .Bool = true at h
    cases t with | Bool => rfl | _ => unfold MiniRust.Ty.beq at h; cases h
  · rintro rfl; exact ty_beq_bool

theorem ty_beq_unit_iff (t : Ty) :
    (t == MiniRust.unitTy) = true ↔ t = MiniRust.unitTy := by
  constructor
  · intro h
    change MiniRust.Ty.beq t MiniRust.unitTy = true at h
    unfold MiniRust.unitTy at h ⊢
    cases t with
    | Tuple fs hd uf =>
        unfold MiniRust.Ty.beq at h
        cases fs with
        | cons _ _ =>
            unfold MiniRust.Ty.beqFields at h
            rw [Bool.false_and, Bool.false_and] at h; cases h
        | nil =>
            unfold MiniRust.Ty.beqFields at h
            cases uf with
            | some _ =>
                unfold MiniRust.Ty.beqOpt at h; rw [Bool.and_false] at h; cases h
            | none =>
                unfold MiniRust.Ty.beqOpt at h
                rw [Bool.true_and, Bool.and_true] at h
                rcases hd with ⟨⟨sz⟩, ⟨al⟩, pa⟩
                cases pa with
                | some _ =>
                    change ((sz == 0 && al == 0) && false) = true at h
                    rw [Bool.and_false] at h; cases h
                | none =>
                    change ((sz == 0 && al == 0) && true) = true at h
                    rw [Bool.and_true, Bool.and_eq_true] at h
                    have hsz : sz = 0 := beq_iff_eq.mp h.1
                    have hal : al = 0 := beq_iff_eq.mp h.2
                    subst hsz hal; rfl
    | _ => unfold MiniRust.Ty.beq at h; cases h
  · rintro rfl; exact ty_beq_unit

theorem opt_ty_beq_some_unit {o : Option Ty} (h : (o == some MiniRust.unitTy) = true) :
    o = some MiniRust.unitTy := by
  cases o with
  | none => cases h
  | some t => exact congrArg some ((ty_beq_unit_iff t).mp h)

theorem opt_ty_beq_some_bool {o : Option Ty} (h : (o == some .Bool) = true) :
    o = some .Bool := by
  cases o with
  | none => cases h
  | some t => exact congrArg some ((ty_beq_bool_iff t).mp h)

theorem initLocalVal_int (it : IntType) : initLocalVal (.Int it) = none := by
  unfold initLocalVal
  have h : (Ty.Int it == MiniRust.unitTy) = false := by
    show MiniRust.Ty.beq (.Int it) MiniRust.unitTy = false
    unfold MiniRust.unitTy MiniRust.Ty.beq; rfl
  rw [h]; rfl

theorem initLocalVal_bool : initLocalVal .Bool = none := by
  unfold initLocalVal
  have h : (Ty.Bool == MiniRust.unitTy) = false := by
    show MiniRust.Ty.beq .Bool MiniRust.unitTy = false
    unfold MiniRust.unitTy MiniRust.Ty.beq; rfl
  rw [h]; rfl

theorem initLocalVal_unit : initLocalVal MiniRust.unitTy = some MiniRust.unitValue := by
  unfold initLocalVal; rw [ty_beq_unit]; rfl

private theorem specMap_int_get_cons_ne {V : Type} {k1 k2 : Int} {v : V} {rest : List (Int × V)}
    (hne : k1 ≠ k2) :
    (SpecMap.mk ((k1, v) :: rest)).get k2 = (SpecMap.mk rest).get k2 := by
  unfold SpecMap.get
  have h : (compare k1 k2 == .eq) = false := by
    unfold compare instOrdInt compareOfLessAndEq
    by_cases hlt : k1 < k2
    · simp only [hlt, ↓reduceIte]; rfl
    · simp only [hlt, hne, ↓reduceIte]; rfl
  dsimp only [List.find?]
  rw [h]

theorem specMap_int_getD_singleton_ne {V : Type} {k1 k2 : Int} {v fb : V} (hne : k1 ≠ k2) :
    ((SpecMap.mk [(k1, v)]).get k2).getD fb = fb := by
  rw [specMap_int_get_cons_ne hne]; rfl

theorem evalPureIntBinOp_rem_unsigned {it : IntType}
    (hs : it.signed = .Unsigned)
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    {a b : Nat} (ha : a < 2 ^ (it.size.raw * 8)) (hb0 : b ≠ 0) :
    evalPureIntBinOp .Rem it (Int.ofNat a) (Int.ofNat b) = some (Int.ofNat (a % b)) := by
  unfold evalPureIntBinOp
  dsimp only
  have hbne : (Int.ofNat b == 0) = false :=
    Bool.eq_false_iff.mpr fun h => hb0 (Int.ofNat.inj (beq_iff_eq.mp h))
  have htdiv : SpecInt.tdiv (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a / b) := rfl
  have hdivRep : it.canRepresent (Int.ofNat (a / b)) = true :=
    canRepresent_ofNat_unsigned it hs hsz (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  have htmod : SpecInt.tmod (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a % b) := rfl
  have hremRep : it.canRepresent (Int.ofNat (a % b)) = true :=
    canRepresent_ofNat_unsigned it hs hsz (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)
  rw [hbne, htdiv, hdivRep, htmod, bringInBounds_of_canRepresent hremRep]; rfl

theorem evalPureRelOp_ne_of_ne {l r : Int} (h : l ≠ r) :
    evalPureRelOp .Ne l r = some true := by
  unfold evalPureRelOp; dsimp only
  rw [bne_iff_ne.mpr h]

theorem evalPureRelOp_ne_of_eq {l r : Int} (h : l = r) :
    evalPureRelOp .Ne l r = some false := by
  subst h; unfold evalPureRelOp; dsimp only; rw [bne_self_eq_false]

/-! ## 8b. Soundness of `CoreExprTyped`, `CoreStmtTyped` & `CoreTermTyped` -/

theorem CoreExprTyped.of_infer {fn : Function} :
    ∀ {fuel : Nat} {e : ValueExpr} {ty : Ty},
      inferCoreExprTy fn fuel e = some ty → CoreExprTyped fn fuel e ty
  | 0, _, _, h => nomatch h
  | fuel + 1, e, ty, h => by
      cases e with
      | Constant c cty =>
          cases c <;> cases cty <;> dsimp only [inferCoreExprTy] at h <;> try (cases h; done)
          · rename_i i it
            cases hc : ((STy.ofTy (.Int it)).isSome && it.canRepresent i) <;> rw [hc] at h
            · cases h
            · injection h with hty; subst hty
              rw [Bool.and_eq_true] at hc
              obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp hc.1
              exact .constInt (sty_ofTy_int_inv hs).1 hc.2
          · injection h with hty; subst hty; exact .constBool _
          · rename_i addr pt
            cases hc : (pt == .Raw .None &&
                SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8)) <;> rw [hc] at h
            · cases h
            · injection h with hty; subst hty
              rw [Bool.and_eq_true] at hc
              have hpt := ptrType_beq_raw_none hc.1; subst hpt
              exact .constPtr hc.2
      | Tuple es tty =>
          cases es with
          | cons _ _ => exact nomatch h
          | nil =>
              dsimp only [inferCoreExprTy] at h
              cases hu : (tty == MiniRust.unitTy) <;> rw [hu] at h
              · cases h
              · injection h with hty; subst hty
                have huEq := (ty_beq_unit_iff tty).mp hu; subst huEq
                exact .unitTuple
      | Load pe =>
          cases pe with
          | Local nm => exact .loadLocal h
          | _ => exact nomatch h
      | UnOp uop arg =>
          cases uop with
          | Int iop =>
              cases iop with
              | Neg =>
                  dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at h
                  cases ha : inferCoreExprTy fn fuel arg <;> rw [ha] at h
                  · cases h
                  · rename_i aty; cases aty <;> try (cases h; done)
                    injection h with hty; subst hty
                    exact .intNeg (CoreExprTyped.of_infer ha)
              | _ => exact nomatch h
          | Cast cop =>
              cases cop with
              | Transmute dstTy =>
                  cases dstTy with
                  | Int dst =>
                      dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at h
                      cases ha : inferCoreExprTy fn fuel arg <;> rw [ha] at h
                      · cases h
                      · rename_i aty; cases aty <;> try (cases h; done)
                        dsimp only at h
                        cases hd : (dst.size.raw == 1) <;> rw [hd] at h
                        · cases h
                        · injection h with hty; subst hty
                          exact .transmuteBool (beq_iff_eq.mp hd) (CoreExprTyped.of_infer ha)
                  | _ => exact nomatch h
              | _ => exact nomatch h
          | _ => exact nomatch h
      | BinOp bop lhs rhs =>
          cases bop with
          | Int iop =>
              dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at h
              cases hl : inferCoreExprTy fn fuel lhs <;> rw [hl] at h
              · cases h
              · rename_i lty; cases lty with
                | Int it1 =>
                    cases hr : inferCoreExprTy fn fuel rhs <;> rw [hr] at h
                    · cases h
                    · rename_i rty; cases rty with
                      | Int it2 =>
                          dsimp only at h
                          cases hc : (it2 == it1 && coreIntBinOpAllowed iop it1) <;> rw [hc] at h
                          · cases h
                          · injection h with hty; subst hty
                            rw [Bool.and_eq_true] at hc
                            have hit := (intType_beq_iff it2 it1).mp hc.1; subst hit
                            exact .binInt hc.2 (CoreExprTyped.of_infer hl)
                              (CoreExprTyped.of_infer hr)
                      | _ => cases h
                | _ => cases h
          | Rel rop =>
              dsimp only [inferCoreExprTy, Bind.bind, Option.bind] at h
              cases hcmp : (rop == .Cmp) <;> rw [hcmp] at h
              · simp only [Bool.false_eq_true, ↓reduceIte] at h
                cases hl : inferCoreExprTy fn fuel lhs <;> rw [hl] at h
                · cases h
                · rename_i lty
                  cases hr : inferCoreExprTy fn fuel rhs <;> rw [hr] at h
                  · cases h
                  · rename_i rty
                    dsimp only at h
                    cases lty <;> cases rty <;> try (cases h; done)
                    · rename_i it1 it2
                      dsimp only at h
                      cases hc : (it2 == it1) <;> rw [hc] at h
                      · cases h
                      · injection h with hty; subst hty
                        have hit := (intType_beq_iff it2 it1).mp hc; subst hit
                        exact .binRelInt hcmp (CoreExprTyped.of_infer hl)
                          (CoreExprTyped.of_infer hr)
                    · rename_i pt1 pt2
                      dsimp only at h
                      cases hc : (pt1 == .Raw .None && pt2 == .Raw .None) <;> rw [hc] at h
                      · cases h
                      · injection h with hty; subst hty
                        rw [Bool.and_eq_true] at hc
                        have hp1 := ptrType_beq_raw_none hc.1
                        have hp2 := ptrType_beq_raw_none hc.2; subst hp1 hp2
                        exact .binRelPtr hcmp (CoreExprTyped.of_infer hl)
                          (CoreExprTyped.of_infer hr)
              · cases h
          | _ => exact nomatch h
      | _ => exact nomatch h

theorem CoreStmtTyped.of_wf {fn : Function} {s : Statement} (h : CoreStmtWf fn s = true) :
    CoreStmtTyped fn s := by
  cases s with
  | StorageLive nm =>
      obtain ⟨_, hty⟩ := Option.isSome_iff_exists.mp h; exact .storageLive hty
  | StorageDead nm =>
      obtain ⟨_, hty⟩ := Option.isSome_iff_exists.mp h; exact .storageDead hty
  | Validate pe fnEntry =>
      cases pe with
      | Local nm =>
          obtain ⟨_, hty⟩ := Option.isSome_iff_exists.mp h; exact .validateLocal fnEntry hty
      | _ => cases h
  | PlaceMention pe =>
      cases pe with
      | Local nm =>
          obtain ⟨_, hty⟩ := Option.isSome_iff_exists.mp h; exact .placeMentionLocal hty
      | _ => cases h
  | Deinit pe =>
      cases pe with
      | Local nm =>
          obtain ⟨_, hty⟩ := Option.isSome_iff_exists.mp h; exact .deinitLocal hty
      | _ => cases h
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [CoreStmtWf] at h
          cases hty : fn.locals.get nm <;> rw [hty] at h
          · cases h
          · cases hinf : inferCoreExprTy fn 32 rhs <;> rw [hinf] at h
            · cases h
            · exact .assignLocal hty (CoreExprTyped.of_infer hinf) h
      | _ => cases h
  | SetDiscriminant _ _ => cases h

theorem CoreTermTyped.of_wf {fn : Function} {t : Terminator} (h : CoreTermWf fn t = true) :
    CoreTermTyped fn t := by
  cases t with
  | Goto target => exact .goto h
  | Unreachable => exact .unreachable
  | Return => exact .return_
  | Intrinsic op args ret nb =>
      cases op with
      | Abort =>
          cases args with
          | nil =>
              cases ret with
              | Local retLoc =>
                  obtain ⟨_, hty⟩ := Option.isSome_iff_exists.mp h; exact .abort hty
              | _ => cases h
          | cons _ _ => cases h
      | Assume =>
          cases args with
          | cons cond rest =>
              cases rest with
              | nil =>
                  cases ret with
                  | Local retLoc =>
                      cases nb with
                      | some nextBb =>
                          dsimp only [CoreTermWf] at h
                          rw [Bool.and_eq_true, Bool.and_eq_true] at h
                          exact .assume (opt_ty_beq_some_unit h.1.1) h.1.2
                            (CoreExprTyped.of_infer (opt_ty_beq_some_bool h.2))
                      | none => cases h
                  | _ => cases h
              | cons _ _ => cases h
          | nil => cases h
      | _ => cases h
  | Switch val cases fallback =>
      dsimp only [CoreTermWf] at h
      cases hval : inferCoreExprTy fn 32 val <;> rw [hval] at h
      · cases h
      · rename_i vty; cases vty with
        | Int it =>
            rw [Bool.and_eq_true] at h
            exact .switchInt (CoreExprTyped.of_infer hval) h.1
              (fun p hp => (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h.2 p hp))
        | _ => cases h
  | Call _ _ _ _ _ _ | StartUnwind _ _ | StopUnwind _ | ResumeUnwind => cases h

/-! ## 9. Computable `checkCoreFnOk` Soundness (`coreFnOk_of_check`) -/

private theorem bbName_compare_eq_iff (a b : BbName) :
    compare a b = .eq ↔ a = b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  change compare r1 r2 = .eq ↔ BbName.mk ⟨r1⟩ = BbName.mk ⟨r2⟩
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt]
  by_cases hlt : r1.toNat < r2.toNat
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro h; cases h; omega
  · by_cases heq : r1 = r2
    · subst heq; simp only [hlt, ↓reduceIte]
    · simp only [hlt, heq, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; cases h; exact (heq rfl).elim

private theorem coreTyEq_eq_and_beq {t1 t2 : Ty} (h : coreTyEq t1 t2 = true) :
    t1 = t2 ∧ (t1 == t2) = true := by
  cases t1 with
  | Int a =>
      cases t2 with
      | Int b =>
          have hab : Sum.inl (Sum.inl a : Sum IntType Bool) =
              (Sum.inl (Sum.inl b) : Sum (Sum IntType Bool) (Sum PtrType TupleHeadLayout)) :=
            of_decide_eq_true h
          cases hab; exact ⟨rfl, ty_beq_int a⟩
      | Bool => cases h
      | Ptr _ => cases h
      | Tuple f2 _ u2 => cases f2 <;> cases u2 <;> cases h
      | PatternedPrim _ _ | Array _ _ | Slice _ | Union _ _ _ _ | Enum _ _ _ _ _
      | TraitObject _ => cases h
  | Bool =>
      cases t2 with
      | Bool => exact ⟨rfl, ty_beq_bool⟩
      | Int _ => cases h
      | Ptr _ => cases h
      | Tuple f2 _ u2 => cases f2 <;> cases u2 <;> cases h
      | PatternedPrim _ _ | Array _ _ | Slice _ | Union _ _ _ _ | Enum _ _ _ _ _
      | TraitObject _ => cases h
  | Ptr a =>
      cases t2 with
      | Ptr b =>
          have hab : Sum.inr (Sum.inl a : Sum PtrType TupleHeadLayout) =
              (Sum.inr (Sum.inl b) : Sum (Sum IntType Bool) (Sum PtrType TupleHeadLayout)) :=
            of_decide_eq_true h
          cases hab; exact ⟨rfl, ty_beq_ptr a⟩
      | Int _ => cases h
      | Bool => cases h
      | Tuple f2 _ u2 => cases f2 <;> cases u2 <;> cases h
      | PatternedPrim _ _ | Array _ _ | Slice _ | Union _ _ _ _ | Enum _ _ _ _ _
      | TraitObject _ => cases h
  | Tuple f1 h1 u1 =>
      cases f1 with
      | nil =>
          cases u1 with
          | none =>
              cases t2 with
              | Tuple f2 h2 u2 =>
                  cases f2 with
                  | nil =>
                      cases u2 with
                      | none =>
                          have hh : Sum.inr (Sum.inr h1 : Sum PtrType TupleHeadLayout) =
                              (Sum.inr (Sum.inr h2) :
                                Sum (Sum IntType Bool) (Sum PtrType TupleHeadLayout)) :=
                            of_decide_eq_true h
                          cases hh; exact ⟨rfl, ty_beq_tuple_empty h1⟩
                      | some _ => cases h
                  | cons _ _ => cases h
              | Int _ | Bool | Ptr _ => cases h
              | PatternedPrim _ _ | Array _ _ | Slice _ | Union _ _ _ _ | Enum _ _ _ _ _
              | TraitObject _ => cases h
          | some _ => cases h
      | cons _ _ => cases h
  | PatternedPrim _ _ | Array _ _ | Slice _ | Union _ _ _ _ | Enum _ _ _ _ _
  | TraitObject _ => cases h

theorem ty_beq_of_coreTyEq {t1 t2 : Ty} (h : coreTyEq t1 t2 = true) :
    (t1 == t2) = true :=
  (coreTyEq_eq_and_beq h).2

private theorem list_find?_exists_getElem {α : Type} (p : α → Bool) (xs : List α) {x : α}
    (h : xs.find? p = some x) :
    ∃ idx : Nat, xs[idx]? = some x := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
      dsimp only [List.find?] at h
      cases hp : p hd with
      | true =>
          rw [hp] at h; cases h
          exact ⟨0, rfl⟩
      | false =>
          rw [hp] at h
          obtain ⟨idx, hidx⟩ := ih h
          exact ⟨idx + 1, hidx⟩

private theorem checkBbIdxMap_getElem {bbs : List (BbName × BasicBlock)}
    (hmap : checkBbIdxMap bbs = true) {idx : Nat} {nm : BbName} {blk : BasicBlock}
    (hget : bbs[idx]? = some (nm, blk)) :
    findBbIdx bbs nm = some idx := by
  have go : ∀ (xs : List (BbName × BasicBlock)) (base k : Nat),
      checkBbIdxMap.go bbs base xs = true →
      xs[k]? = some (nm, blk) →
      findBbIdx bbs nm = some (base + k) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
        intro base k hgo hk
        rcases hd with ⟨nm', blk'⟩
        have hp := Bool.and_eq_true_iff.mp hgo
        cases k with
        | zero =>
            cases hk
            exact beq_iff_eq.mp hp.1
        | succ k' =>
            have hrec := ih (base + 1) k' hp.2 hk
            rw [Nat.add_right_comm] at hrec
            exact hrec
  have hres := go bbs 0 idx hmap hget
  rw [Nat.zero_add] at hres
  exact hres

private theorem coreStmtWf_of_check {fn : Function} {s : Statement}
    (h : checkCoreStmtOk fn s = true) : CoreStmtWf fn s = true := by
  cases s with
  | StorageLive _ | StorageDead _ => exact h
  | Validate p _ | PlaceMention p | Deinit p => cases p <;> exact h
  | Assign p rhs =>
      cases p with
      | Local nm =>
          change (match fn.locals.get nm with
            | some dstTy =>
                match inferCoreExprTy fn 32 rhs with
                | some rhsTy => coreTyEq rhsTy dstTy
                | none => false
            | none => false) = true at h
          change (match fn.locals.get nm, inferCoreExprTy fn 32 rhs with
            | some dstTy, some rhsTy => rhsTy == dstTy
            | _, _ => false) = true
          cases hloc : fn.locals.get nm with
          | none => rw [hloc] at h; cases h
          | some dstTy =>
              rw [hloc] at h; dsimp only at h
              cases hrhs : inferCoreExprTy fn 32 rhs with
              | none => rw [hrhs] at h; cases h
              | some rhsTy =>
                  rw [hrhs] at h
                  exact (coreTyEq_eq_and_beq h).2
      | _ => cases h
  | SetDiscriminant _ _ => cases h

private theorem coreTermWf_of_check {fn : Function} {t : Terminator}
    (h : checkCoreTermOk fn t = true) : CoreTermWf fn t = true := by
  cases t with
  | Goto _ | Unreachable | Return => exact h
  | Intrinsic op args ret nb =>
      cases op with
      | Abort =>
          cases args with
          | nil => cases ret <;> exact h
          | cons _ _ => cases h
      | Assume =>
          cases args with
          | cons cond tail =>
              cases tail with
              | nil =>
                  cases ret with
                  | Local retLoc =>
                      cases nb with
                      | some nb' =>
                          change ((match fn.locals.get retLoc with
                              | some ty => coreTyEq ty MiniRust.unitTy
                              | none => false) &&
                            (fn.blocks.get nb').isSome &&
                            (match inferCoreExprTy fn 32 cond with
                             | some ty => coreTyEq ty .Bool
                             | none => false)) = true at h
                          change ((fn.locals.get retLoc == some MiniRust.unitTy) &&
                            (fn.blocks.get nb').isSome &&
                            (inferCoreExprTy fn 32 cond == some .Bool)) = true
                          have h1 := Bool.and_eq_true_iff.mp h
                          have h2 := Bool.and_eq_true_iff.mp h1.1
                          cases hloc : fn.locals.get retLoc with
                          | none => rw [hloc] at h2; cases h2.1
                          | some ty =>
                              rw [hloc] at h2; dsimp only at h2
                              have hpair := coreTyEq_eq_and_beq h2.1
                              cases hty : inferCoreExprTy fn 32 cond with
                              | none => rw [hty] at h1; cases h1.2
                              | some cty =>
                                  rw [hty] at h1; dsimp only at h1
                                  have hc := coreTyEq_eq_and_beq h1.2
                                  have hretEq : (some ty == some MiniRust.unitTy) = true := by
                                    change (ty == MiniRust.unitTy) = true
                                    exact hpair.2
                                  have hboolEq : (some cty == some Ty.Bool) = true := by
                                    change (cty == Ty.Bool) = true
                                    exact hc.2
                                  rw [hretEq, h2.2, hboolEq]; rfl
                      | none => cases h
                  | _ => cases h
              | cons _ _ => cases h
          | nil => cases h
      | _ => cases h
  | Switch val cases fallback => exact h
  | Call _ _ _ _ _ _ | StartUnwind _ _ | StopUnwind _ | ResumeUnwind => cases h

/-- Soundness of the computable checker `checkCoreFnOk`: discharges `CoreFnOk pf` via
`coreFnOk_of_check (by decide)` or `coreFnOk_of_check rfl`. -/
theorem coreFnOk_of_check {pf : ParsedFn} (h : checkCoreFnOk pf = true)
    (hbb : pf.bbEntries = pf.fn.blocks.entries := by rfl) : CoreFnOk pf := by
  unfold checkCoreFnOk at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hLoc := h2.1
  have hBb := h2.2
  have hWf := h1.2
  refine ⟨?_, ?_, ?_⟩
  · intro nm ty hget
    unfold SpecMap.get at hget
    cases hf : pf.fn.locals.entries.find? (fun (ek, _) => compare ek nm == .eq) with
    | none => rw [hf] at hget; cases hget
    | some p =>
        rw [hf] at hget
        cases hget
        have hmem := List.mem_of_find?_eq_some hf
        have hps := List.find?_some hf
        have hnm : p.1 = nm := (localName_compare_eq_iff p.1 nm).mp (beq_iff_eq.mp hps)
        have hok := List.all_eq_true.mp hLoc p hmem
        dsimp only at hok
        rw [hnm] at hok
        cases hfi : findLocalIdx pf.localEntries nm with
        | none => rw [hfi] at hok; cases hok
        | some is =>
            rw [hfi] at hok; dsimp only at hok
            cases hst : STy.ofTy p.2 with
            | none => rw [hst] at hok; cases hok
            | some s2 =>
                rw [hst] at hok; dsimp only at hok
                rcases is with ⟨idx, s1⟩
                have heq : s1 = s2 := of_decide_eq_true hok
                subst heq
                exact ⟨idx, s1, rfl, rfl⟩
  · intro nm blk hget
    unfold SpecMap.get at hget
    rw [← hbb] at hget
    cases hf : pf.bbEntries.find? (fun (ek, _) => compare ek nm == .eq) with
    | none => rw [hf] at hget; cases hget
    | some p =>
        rw [hf] at hget
        cases hget
        have hps := List.find?_some hf
        have hnm : p.1 = nm := (bbName_compare_eq_iff p.1 nm).mp (beq_iff_eq.mp hps)
        obtain ⟨idx, hgetElem⟩ := list_find?_exists_getElem _ _ hf
        have hpEq : p = (nm, p.2) := by cases p; dsimp only at hnm; subst hnm; rfl
        rw [hpEq] at hgetElem
        exact ⟨idx, checkBbIdxMap_getElem hBb hgetElem, hgetElem⟩
  · intro p hp
    have hok := List.all_eq_true.mp hWf p hp
    unfold checkCoreBlockOk at hok
    have hp' := Bool.and_eq_true_iff.mp hok
    exact ⟨fun s hs => coreStmtWf_of_check (List.all_eq_true.mp hp'.1 s hs),
      coreTermWf_of_check hp'.2⟩

/-! ## 10. `RegStepKit` — `regEvalVal` & `RegSafeExec` Stepping Lemmas -/

theorem regEvalVal_const_int {fn : Function}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {i : Int} {it : IntType} (hrep : it.canRepresent i = true) :
    regEvalVal fn locals (.Constant (.Int i) (.Int it)) = some ⟨.Int i, .Int it⟩ := by
  change (if it.canRepresent i then some (TypedValue.mk (.Int i) (.Int it)) else none) = _
  rw [hrep]; rfl

theorem regEvalVal_load {fn : Function}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {nm : LocalName} {ty : Ty} {v : Value BasicProv}
    (hloc : fn.locals.get nm = some ty)
    (hval : locals.get nm = some (some v)) :
    regEvalVal fn locals (.Load (.Local nm)) = some ⟨v, ty⟩ := by
  change (Option.bind (fn.locals.get nm) fun ty =>
    Option.bind (locals.get nm) fun optV =>
      Option.bind optV fun v => some (TypedValue.mk v ty)) = _
  rw [hloc, hval]; rfl

private theorem regEvalUnOp_transmute_bool {fn : Function}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {arg : ValueExpr} {b : Bool} {dst : IntType}
    (harg : regEvalVal fn locals arg = some ⟨.Bool b, .Bool⟩)
    (hsz : dst.size.raw = 1) :
    regEvalVal fn locals (.UnOp (.Cast (.Transmute (.Int dst))) arg) =
      some ⟨.Int (if b then 1 else 0), .Int dst⟩ := by
  change (Option.bind (regEvalVal fn locals arg) fun tv =>
    match tv with
    | ⟨.Bool b, .Bool⟩ =>
        if dst.size.raw == 1 then
          some (TypedValue.mk (.Int (if b then 1 else 0)) (.Int dst))
        else none
    | _ => none) = _
  rw [harg, hsz]; rfl

private theorem regEvalVal_binOp_eq (fn : Function)
    (locals : SpecMap LocalName (Option (Value BasicProv)))
    (op : BinOp) (lhs rhs : ValueExpr) :
    regEvalVal fn locals (.BinOp op lhs rhs) =
      (Option.bind (regEvalVal fn locals lhs) fun lv =>
        Option.bind (regEvalVal fn locals rhs) fun rv =>
          match op, lv.val, lv.ty, rv.val, rv.ty with
          | .Int iop, .Int l, .Int it1, .Int r, .Int it2 =>
              if it2 == it1 then
                Option.bind (evalPureIntBinOp iop it1 l r) fun res =>
                  some (TypedValue.mk (.Int res) (.Int it1))
              else none
          | .Rel rop, .Int l, .Int it1, .Int r, .Int it2 =>
              if it2 == it1 then
                Option.bind (evalPureRelOp rop l r) fun b =>
                  some (TypedValue.mk (.Bool b) .Bool)
              else none
          | .Rel rop, .Ptr lp, .Ptr pt1, .Ptr rp, .Ptr pt2 =>
              if pt1 == .Raw .None && pt2 == .Raw .None &&
                  lp.metadata.isNone && rp.metadata.isNone then
                Option.bind (evalPureRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr) fun b =>
                  some (TypedValue.mk (.Bool b) .Bool)
              else none
          | _, _, _, _, _ => none) := rfl

theorem regEvalBinOp_int {fn : Function}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {iop : IntBinOp} {lhs rhs : ValueExpr} {l r res : Int} {it : IntType}
    (hl : regEvalVal fn locals lhs = some ⟨.Int l, .Int it⟩)
    (hr : regEvalVal fn locals rhs = some ⟨.Int r, .Int it⟩)
    (hop : evalPureIntBinOp iop it l r = some res) :
    regEvalVal fn locals (.BinOp (.Int iop) lhs rhs) = some ⟨.Int res, .Int it⟩ := by
  rw [regEvalVal_binOp_eq, hl, hr]; dsimp only [Option.bind]; rw [intType_beq_refl it, hop]; rfl

theorem regEvalBinOp_rel_int {fn : Function}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {rop : RelOp} {lhs rhs : ValueExpr} {l r : Int} {it : IntType} {b : Bool}
    (hl : regEvalVal fn locals lhs = some ⟨.Int l, .Int it⟩)
    (hr : regEvalVal fn locals rhs = some ⟨.Int r, .Int it⟩)
    (hop : evalPureRelOp rop l r = some b) :
    regEvalVal fn locals (.BinOp (.Rel rop) lhs rhs) = some ⟨.Bool b, .Bool⟩ := by
  rw [regEvalVal_binOp_eq, hl, hr]; dsimp only [Option.bind]; rw [intType_beq_refl it, hop]; rfl

theorem regFuncWp_of_init {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {argVals : List (Value BasicProv)} {mem : BasicMem X86_64}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {retTy : Ty} {retInit : Option (Value BasicProv)}
    (hret : fn.locals.get fn.ret = some retTy)
    (hinit : initLocalVal retTy = retInit)
    (h : RegSafeExec calleeEnv fn Q A
      ⟨fn.start, 0,
        (fn.args.zip argVals).foldl (fun m (nm, v) => m.insertOnly nm (some v))
          (SpecMap.empty.insertOnly fn.ret retInit),
        mem⟩) :
    RegFuncWp calleeEnv fn argVals mem Q A := by
  unfold RegFuncWp initRegFrame
  dsimp only
  rw [hret]; dsimp only; rw [hinit]
  exact h

theorem regSafe_validate {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {nm : LocalName} {fnEntry : Bool}
    {ty : Ty} {v : Value BasicProv}
    (hblk : fn.blocks.get st.bb = some blk)
    (hstmt : blk.statements[st.stmtIdx]? = some (.Validate (.Local nm) fnEntry))
    (hloc : fn.locals.get nm = some ty)
    (hval : st.locals.get nm = some (some v))
    (hk : RegSafeExec calleeEnv fn Q A { st with stmtIdx := st.stmtIdx + 1 }) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  unfold regStep; rw [hblk]; dsimp only; rw [hstmt]; dsimp only
  unfold regStepStmt; dsimp only; rw [hloc, hval]
  exact hk

theorem regSafe_storageLive {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {nm : LocalName} {ty : Ty}
    {initVal : Option (Value BasicProv)}
    (hblk : fn.blocks.get st.bb = some blk)
    (hstmt : blk.statements[st.stmtIdx]? = some (.StorageLive nm))
    (hloc : fn.locals.get nm = some ty)
    (hinit : initLocalVal ty = initVal)
    (hk : RegSafeExec calleeEnv fn Q A
      { st with stmtIdx := st.stmtIdx + 1,
                locals := st.locals.insertOnly nm initVal }) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  unfold regStep; rw [hblk]; dsimp only; rw [hstmt]; dsimp only
  unfold regStepStmt; dsimp only; rw [hloc]; dsimp only; rw [hinit]
  exact hk

theorem regSafe_storageDead {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {nm : LocalName}
    (hblk : fn.blocks.get st.bb = some blk)
    (hstmt : blk.statements[st.stmtIdx]? = some (.StorageDead nm))
    (hloc : (fn.locals.get nm).isSome = true)
    (hk : RegSafeExec calleeEnv fn Q A
      { st with stmtIdx := st.stmtIdx + 1,
                locals := (st.locals.remove nm).2 }) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  have hnone : (fn.locals.get nm).isNone = false := by
    cases h : fn.locals.get nm with
    | none => rw [h] at hloc; cases hloc
    | some _ => rfl
  unfold regStep; rw [hblk]; dsimp only; rw [hstmt]; dsimp only
  unfold regStepStmt; dsimp only; rw [hnone]
  exact hk

theorem regSafe_assign {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {nm : LocalName} {rhs : ValueExpr}
    {dstTy : Ty} {v : Value BasicProv}
    (hblk : fn.blocks.get st.bb = some blk)
    (hstmt : blk.statements[st.stmtIdx]? = some (.Assign (.Local nm) rhs))
    (hloc : fn.locals.get nm = some dstTy)
    (hlive : st.locals.containsKey nm = true)
    (heval : regEvalVal fn st.locals rhs = some ⟨v, dstTy⟩)
    (hk : RegSafeExec calleeEnv fn Q A
      { st with stmtIdx := st.stmtIdx + 1,
                locals := st.locals.insertOnly nm (some v) })
    (hty : (dstTy == dstTy) = true := by exact ty_beq_of_coreTyEq rfl) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  have hbne : (dstTy != dstTy) = false := by
    change (!(dstTy == dstTy)) = false; rw [hty]; rfl
  unfold regStep; rw [hblk]; dsimp only; rw [hstmt]; dsimp only
  unfold regStepStmt; dsimp only [Bind.bind, Option.bind]
  rw [hloc]; dsimp only; rw [hlive]
  rw [heval]; dsimp only; rw [hbne]
  exact hk

theorem regSafe_goto {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {target : BbName}
    (hblk : fn.blocks.get st.bb = some blk)
    (hend : blk.statements[st.stmtIdx]? = none)
    (hterm : blk.terminator = .Goto target)
    (htgt : (fn.blocks.get target).isSome = true)
    (hk : RegSafeExec calleeEnv fn Q A { st with bb := target, stmtIdx := 0 }) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  unfold regStep; rw [hblk]; dsimp only; rw [hend]; dsimp only; rw [hterm]
  unfold regStepTerm; dsimp only; rw [htgt]
  exact hk

theorem regSafe_switch {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {val : ValueExpr}
    {cases : SpecMap Int BbName} {fallback target : BbName}
    {i : Int} {it : IntType}
    (hblk : fn.blocks.get st.bb = some blk)
    (hend : blk.statements[st.stmtIdx]? = none)
    (hterm : blk.terminator = .Switch val cases fallback)
    (heval : regEvalVal fn st.locals val = some ⟨.Int i, .Int it⟩)
    (hcase : (cases.get i).getD fallback = target)
    (htgt : (fn.blocks.get target).isSome = true)
    (hk : RegSafeExec calleeEnv fn Q A { st with bb := target, stmtIdx := 0 }) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  unfold regStep; rw [hblk]; dsimp only; rw [hend]; dsimp only; rw [hterm]
  unfold regStepTerm; dsimp only; rw [heval]; dsimp only; rw [hcase, htgt]
  exact hk

theorem regSafe_switch_bool {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {cond : ValueExpr} {dst : IntType}
    {cases : SpecMap Int BbName} {fallback target : BbName} {b : Bool}
    (hblk : fn.blocks.get st.bb = some blk)
    (hend : blk.statements[st.stmtIdx]? = none)
    (hterm : blk.terminator =
      .Switch (.UnOp (.Cast (.Transmute (.Int dst))) cond) cases fallback)
    (hsz : dst.size.raw = 1)
    (hcond : regEvalVal fn st.locals cond = some ⟨.Bool b, .Bool⟩)
    (hcase : (cases.get (if b then 1 else 0)).getD fallback = target)
    (htgt : (fn.blocks.get target).isSome = true)
    (hk : RegSafeExec calleeEnv fn Q A { st with bb := target, stmtIdx := 0 }) :
    RegSafeExec calleeEnv fn Q A st :=
  regSafe_switch hblk hend hterm (regEvalUnOp_transmute_bool hcond hsz) hcase htgt hk

theorem regSafe_assume {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {condExpr : ValueExpr}
    {retLoc : LocalName} {nb : BbName}
    (hblk : fn.blocks.get st.bb = some blk)
    (hend : blk.statements[st.stmtIdx]? = none)
    (hterm : blk.terminator = .Intrinsic .Assume [condExpr] (.Local retLoc) (some nb))
    (hret : fn.locals.get retLoc = some MiniRust.unitTy)
    (hlive : st.locals.containsKey retLoc = true)
    (hnb : (fn.blocks.get nb).isSome = true)
    (hcond : regEvalVal fn st.locals condExpr = some ⟨.Bool true, .Bool⟩)
    (hk : RegSafeExec calleeEnv fn Q A
      { st with bb := nb, stmtIdx := 0,
                locals := st.locals.insertOnly retLoc (some MiniRust.unitValue) }) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  have hretEq : (fn.locals.get retLoc == some MiniRust.unitTy) = true := by
    rw [hret]
    change (MiniRust.unitTy == MiniRust.unitTy) = true
    exact ty_beq_unit
  unfold regStep; rw [hblk]; dsimp only; rw [hend]; dsimp only; rw [hterm]
  unfold regStepTerm; dsimp only; rw [hretEq, hlive, hnb]; rw [hcond]
  exact hk

theorem regSafe_return {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState} {blk : BasicBlock} {ty : Ty} {v : Value BasicProv}
    (hblk : fn.blocks.get st.bb = some blk)
    (hend : blk.statements[st.stmtIdx]? = none)
    (hterm : blk.terminator = .Return)
    (hret : fn.locals.get fn.ret = some ty)
    (hval : st.locals.get fn.ret = some (some v))
    (hQ : Q v st.mem) :
    RegSafeExec calleeEnv fn Q A st := by
  apply RegSafeExec.step_intro
  unfold regStep; rw [hblk]; dsimp only; rw [hend]; dsimp only; rw [hterm]
  unfold regStepTerm; dsimp only; rw [hret, hval]
  exact hQ

end

end LeanQbe.T.Frontend.MiniRustSpec
