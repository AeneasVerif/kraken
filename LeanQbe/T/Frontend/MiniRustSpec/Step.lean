/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Repr

/-!
# Curated MiniRust Operational Semantics (`MiniRustSpec.Step`)

Single-threaded `BasicMem` operational semantics directly matching
`minirust-lean/tcb/MiniRustSpec/Lang/LangStep.lean`:
- **Operators**: `evalIntUnOp`, `evalIntBinOp`, `evalIntBinOpWithOverflow`, `evalRelOp`.
- **Places & Values**: `evalPlace` (`Local`, `Deref`, `Field` via explicit `Tuple` byte offsets,
  `Index` via unsigned index * elem size, `Downcast` via `Enum` variant), `evalValue` (`Constant`,
  `Tuple`, `Variant`, `GetDiscriminant`, `Load`, `AddrOf`, `UnOp`, `BinOp`).
- **Statements**: `Assign`, `PlaceMention`, `SetDiscriminant`, `Validate` (place liveness,
  alignment, init & validity check on `BasicMem`), `Deinit`, `StorageLive`
  (`BasicMemory.allocate .Stack`), `StorageDead` (`BasicMemory.deallocate .Stack`).
- **Terminators**: `Goto`, `Switch`, `Unreachable`, `Intrinsic` (`.Abort` / `.Assume`), `Call`,
  `Return`.
- **Weakest Precondition & Coinductive Bridge**: `SafeExec`, `FuncWp`, and `SafeSteps` bridge.

Adaptations from upstream `LangStep.lean`:
1. Single-threaded specialization directly over `BasicMem T` (no `ConcurrentMemory` split-step
   yields or thread scheduler `pick`; `Validate` checks liveness/validity without Tree Borrows).
2. `FrameState` + `StepOutcome` factor `Call` and `Return` cleanly for modular per-function
   compilation and composition with `LeanQbe.T.ModuleOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr

@[expose] public section

/-! ## 1. Scalar Operator Semantics (`spec/lang/step/operators.md`) -/

/-- Evaluate integer unary operation (`Neg`, `BitNot`) with wrapping `bringInBounds`. -/
def evalIntUnOp (op : IntUnOp) (it : IntType) (v : Int) : Int :=
  match op with
  | .Neg => it.bringInBounds (-v)
  | .BitNot => it.bringInBounds (SpecInt.bitNot v)

/-- Evaluate integer binary operation (`Option Int`; `none` = UB such as div-by-zero,
signed `MIN / -1`, unchecked overflow, or OOB unchecked shift). -/
def evalIntBinOp (op : IntBinOp) (it : IntType) (l r : Int) : Option Int :=
  let bits : Int := it.size.bits
  match op with
  | .Add => some (it.bringInBounds (l + r))
  | .AddUnchecked => if it.canRepresent (l + r) then some (l + r) else none
  | .Sub => some (it.bringInBounds (l - r))
  | .SubUnchecked => if it.canRepresent (l - r) then some (l - r) else none
  | .Mul => some (it.bringInBounds (l * r))
  | .MulUnchecked => if it.canRepresent (l * r) then some (l * r) else none
  | .Div =>
      if r == 0 then none
      else
        let q := SpecInt.tdiv l r
        if it.canRepresent q then some q else none
  | .DivExact =>
      if r == 0 || SpecInt.tmod l r != 0 then none
      else
        let q := SpecInt.tdiv l r
        if it.canRepresent q then some q else none
  | .Rem =>
      if r == 0 then none
      else
        let q := SpecInt.tdiv l r
        if it.canRepresent q then some (SpecInt.tmod l r) else none
  | .Shl =>
      let shift := Int.emod r bits
      some (it.bringInBounds (SpecInt.shlNat l shift.toNat))
  | .ShlUnchecked =>
      if 0 ≤ r && r < bits then some (it.bringInBounds (SpecInt.shlNat l r.toNat))
      else none
  | .Shr =>
      let shift := Int.emod r bits
      some (it.bringInBounds (SpecInt.shrNat l shift.toNat))
  | .ShrUnchecked =>
      if 0 ≤ r && r < bits then some (it.bringInBounds (SpecInt.shrNat l r.toNat))
      else none
  | .BitAnd => some (it.bringInBounds (SpecInt.bitAnd l r))
  | .BitOr => some (it.bringInBounds (SpecInt.bitOr l r))
  | .BitXor => some (it.bringInBounds (SpecInt.bitXor l r))

/-- Evaluate overflowing integer binary op, returning `(wrapped_result, overflowed)`. -/
def evalIntBinOpWithOverflow (op : IntBinOpWithOverflow) (it : IntType) (l r : Int) :
    Int × Bool :=
  let exact := match op with
    | .Add => l + r
    | .Sub => l - r
    | .Mul => l * r
  (it.bringInBounds exact, !it.canRepresent exact)

/-- Evaluate integer / pointer relational comparison. -/
def evalRelOp (op : RelOp) (l r : Int) : Bool :=
  match op with
  | .Lt => l < r
  | .Gt => l > r
  | .Le => l ≤ r
  | .Ge => l ≥ r
  | .Eq => l == r
  | .Ne => l != r

/-! ## 2. Frame State & Expression Evaluation (`evalPlace`, `evalValue`) -/

/-- Single-threaded frame state with `BasicMem T` stack-allocated locals. -/
structure FrameState (T : Type) where
  bb : BbName
  stmtIdx : Nat
  locals : SpecMap LocalName (ThinPointer BasicProv)
  mem : BasicMem T
  deriving Repr

/-- Typed place evaluation result: concrete `Place BasicProv` plus its MiniRust `Ty`. -/
structure TypedPlace where
  place : Place BasicProv
  ty : Ty
  deriving Repr

/-- Typed value evaluation result: `Value BasicProv` plus its MiniRust `Ty`. -/
structure TypedValue where
  val : Value BasicProv
  ty : Ty
  deriving Repr

/-- Load bytes from `BasicMem T` and decode as `ty` (returns `none` on unaligned/UB/uninit). -/
def memLoadVal (T : Type) [Target T] (mem : BasicMem T) (p : Place BasicProv) (ty : Ty) :
    Option (Value BasicProv) := do
  if !p.aligned then none
  let lay ← ty.layout? T
  match lay with
  | .Sized sz al =>
      match runPanic (mem.load p.ptr.thin_pointer sz al).run with
      | .ok (.ok bytes) => decodeVal T ty bytes
      | _ => none
  | _ => none

/-- Encode `v : Value BasicProv` at `ty` and store into `BasicMem T` (requires `p.aligned`). -/
def memStoreVal (T : Type) [Target T] (mem : BasicMem T) (p : Place BasicProv) (ty : Ty)
    (v : Value BasicProv) : Option (BasicMem T) := do
  if !p.aligned then none
  let lay ← ty.layout? T
  match lay with
  | .Sized _ al =>
      let bytes ← encodeVal T ty v
      match runPanic (mem.store p.ptr.thin_pointer bytes al).run with
      | .ok (.ok mem') => some mem'
      | _ => none
  | _ => none

/-- Fuel-bounded place & value evaluator matching `spec/lang/step/expressions.md`. -/
def evalExprAux (T : Type) [Target T] (fn : Function)
    (locals : SpecMap LocalName (ThinPointer BasicProv)) (mem : BasicMem T) :
    Nat → Sum PlaceExpr ValueExpr → Option (Sum TypedPlace TypedValue)
  | 0, _ => none
  | fuel + 1, .inl pe =>
      match pe with
      | .Local name => do
          let ptr ← locals.get name
          let ty ← fn.locals.get name
          some (.inl ⟨⟨ptr.widen none, true⟩, ty⟩)
      | .Deref op ty => do
          let .inr ⟨.Ptr ptr, _⟩ ← evalExprAux T fn locals mem fuel (.inr op) | none
          some (.inl ⟨⟨ptr, true⟩, ty⟩)
      | .Field root idx => do
          if idx < 0 then none
          else
            let .inl ⟨pl, rty⟩ ← evalExprAux T fn locals mem fuel (.inl root) | none
            match rty with
            | .Tuple fields head none => do
                let (off, fty) ← fields[idx.toNat]?
                let ptr' := pl.ptr.thin_pointer.wrappingOffset T off.bytes
                let aligned' := pl.aligned && head.packed_align.isNone
                some (.inl ⟨⟨ptr'.widen none, aligned'⟩, fty⟩)
            | _ => none
      | .Index root idxExpr => do
          let .inl ⟨pl, rty⟩ ← evalExprAux T fn locals mem fuel (.inl root) | none
          let .inr ⟨.Int idx, .Int it⟩ ← evalExprAux T fn locals mem fuel (.inr idxExpr) | none
          if it.signed != .Unsigned || idx < 0 then none
          else
            match rty with
            | .Array elem count =>
                if idx ≥ count then none
                else
                  match elem.layout? T with
                  | some (.Sized esz _) =>
                      let ptr' := pl.ptr.thin_pointer.wrappingOffset T (idx * esz.bytes)
                      some (.inl ⟨⟨ptr'.widen none, pl.aligned⟩, elem⟩)
                  | _ => none
            | _ => none
      | .Downcast root disc => do
          let .inl ⟨pl, rty⟩ ← evalExprAux T fn locals mem fuel (.inl root) | none
          match rty with
          | .Enum variants _ _ _ _ => do
              let vinfo ← variants.get disc
              some (.inl ⟨pl, vinfo.ty⟩)
          | _ => none
  | fuel + 1, .inr ve =>
      match ve with
      | .Constant c ty =>
          match c, ty with
          | .Int i, .Int it =>
              if it.canRepresent i then some (.inr ⟨.Int i, .Int it⟩) else none
          | .Bool b, .Bool => some (.inr ⟨.Bool b, .Bool⟩)
          | .PointerWithoutProvenance addr, .Ptr pt =>
              if SpecInt.inBounds addr .Unsigned (Target.ptrSize T) then
                some (.inr ⟨.Ptr ⟨⟨addr, none⟩, none⟩, .Ptr pt⟩)
              else none
          | _, _ => none
      | .Tuple elems ty =>
          let vsOpt : Option (List (Value BasicProv)) := elems.mapM fun e =>
            match evalExprAux T fn locals mem fuel (.inr e) with
            | some (.inr tv) => some tv.val
            | _ => none
          vsOpt.map fun vs => .inr ⟨.Tuple vs, ty⟩
      | .Variant disc data enumTy => do
          let .inr tv ← evalExprAux T fn locals mem fuel (.inr data) | none
          some (.inr ⟨.Variant disc tv.val, enumTy⟩)
      | .GetDiscriminant pe => do
          let .inl ⟨pl, rty⟩ ← evalExprAux T fn locals mem fuel (.inl pe) | none
          match rty with
          | .Enum _ dty discTree sz al =>
              let effAlign := if pl.aligned then al else Align.ONE
              match runPanic (mem.load pl.ptr.thin_pointer sz effAlign).run with
              | .ok (.ok bytes) => do
                  let d ← evalDiscriminator T bytes discTree
                  some (.inr ⟨.Int d, .Int dty⟩)
              | _ => none
          | _ => none
      | .Load pe => do
          let .inl ⟨pl, ty⟩ ← evalExprAux T fn locals mem fuel (.inl pe) | none
          let v ← memLoadVal T mem pl ty
          some (.inr ⟨v, ty⟩)
      | .AddrOf pe pt => do
          let .inl ⟨pl, _⟩ ← evalExprAux T fn locals mem fuel (.inl pe) | none
          some (.inr ⟨.Ptr pl.ptr, .Ptr pt⟩)
      | .UnOp op arg => do
          let .inr tv ← evalExprAux T fn locals mem fuel (.inr arg) | none
          match op, tv.val, tv.ty with
          | .Int iop, .Int v, .Int it =>
              some (.inr ⟨.Int (evalIntUnOp iop it v), .Int it⟩)
          | .Cast (.IntToInt dst), .Int v, .Int _ =>
              some (.inr ⟨.Int (dst.bringInBounds v), .Int dst⟩)
          | .Cast (.IntToInt dst), .Bool b, .Bool =>
              some (.inr ⟨.Int (if b then 1 else 0), .Int dst⟩)
          | .Cast (.Transmute dst), v, srcTy => do
              let bs ← encodeVal T srcTy v
              let v' ← decodeVal T dst bs
              some (.inr ⟨v', dst⟩)
          | _, _, _ => none
      | .BinOp op lhs rhs => do
          let .inr lv ← evalExprAux T fn locals mem fuel (.inr lhs) | none
          let .inr rv ← evalExprAux T fn locals mem fuel (.inr rhs) | none
          match op, lv.val, lv.ty, rv.val, rv.ty with
          | .Int iop, .Int l, .Int it1, .Int r, .Int it2 => do
              if it2 != it1 then none
              let res ← evalIntBinOp iop it1 l r
              some (.inr ⟨.Int res, .Int it1⟩)
          | .IntWithOverflow iop, .Int l, .Int it1, .Int r, .Int it2 =>
              if it2 != it1 then none
              else
                let (res, ov) := evalIntBinOpWithOverflow iop it1 l r
                let ovTy : Ty := .Tuple [(Size.ZERO, .Int it1), (it1.size, .Bool)]
                  ⟨it1.size + Size.fromBytesConst 1, Align.ONE, none⟩ none
                some (.inr ⟨.Tuple [.Int res, .Bool ov], ovTy⟩)
          | .Rel rop, .Int l, .Int it1, .Int r, .Int it2 =>
              if it2 != it1 then none
              else some (.inr ⟨.Bool (evalRelOp rop l r), .Bool⟩)
          | .Rel rop, .Ptr lp, .Ptr _, .Ptr rp, .Ptr _ =>
              some (.inr ⟨.Bool (evalRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr), .Bool⟩)
          | .PtrOffset inbounds, .Ptr lp, .Ptr pt, .Int off, .Int _ =>
              if inbounds then
                let newAddr := lp.thin_pointer.addr + off
                if SpecInt.inBounds newAddr .Unsigned (Target.ptrSize T) then
                  some (.inr ⟨.Ptr ⟨⟨newAddr, lp.thin_pointer.provenance⟩, lp.metadata⟩, .Ptr pt⟩)
                else none
              else
                let tp' := lp.thin_pointer.wrappingOffset T off
                some (.inr ⟨.Ptr ⟨tp', lp.metadata⟩, .Ptr pt⟩)
          | _, _, _, _, _ => none

def evalPlace (T : Type) [Target T] (fn : Function)
    (locals : SpecMap LocalName (ThinPointer BasicProv)) (mem : BasicMem T)
    (pe : PlaceExpr) : Option TypedPlace :=
  match evalExprAux T fn locals mem 64 (.inl pe) with
  | some (.inl tp) => some tp
  | _ => none

def evalValue (T : Type) [Target T] (fn : Function)
    (locals : SpecMap LocalName (ThinPointer BasicProv)) (mem : BasicMem T)
    (ve : ValueExpr) : Option TypedValue :=
  match evalExprAux T fn locals mem 64 (.inr ve) with
  | some (.inr tv) => some tv
  | _ => none

/-! ## 3. Statement & Terminator Small-Step Transitions (`stepStmt`, `stepTerm`, `step`) -/

/-- Outcome of a single small step inside a function body. -/
inductive StepOutcome (T : Type) where
  | next (st : FrameState T)
  | call (callee : FnName) (args : List (Value BasicProv))
      (retPlace : TypedPlace) (nextBb : Option BbName)
      (locals : SpecMap LocalName (ThinPointer BasicProv)) (mem : BasicMem T)
  | returned (val : Value BasicProv) (mem : BasicMem T)
  deriving Repr

/-- Execute one MiniRust `Statement` in `NdResultM BasicProv` (emitting demonic `pickInt`
on `StorageLive` via `BasicMemory.allocate`, and UB on invalid ops). -/
def stepStmt (T : Type) [Target T] (fn : Function) (st : FrameState T) (s : Statement) :
    NdResultM BasicProv (FrameState T) := do
  match s with
  | .Assign dst src =>
      let some tp := evalPlace T fn st.locals st.mem dst
        | throwUb "Assign: invalid destination place"
      let some tv := evalValue T fn st.locals st.mem src
        | throwUb "Assign: invalid source value"
      if tp.ty != tv.ty then
        throwUb "Assign: destination and source types do not match"
      let some mem' := memStoreVal T st.mem tp.place tp.ty tv.val
        | throwUb "Assign: store failed"
      return { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
  | .PlaceMention pe =>
      let some _ := evalPlace T fn st.locals st.mem pe
        | throwUb "PlaceMention: invalid place"
      return { st with stmtIdx := st.stmtIdx + 1 }
  | .SetDiscriminant dst disc =>
      let some tp := evalPlace T fn st.locals st.mem dst
        | throwUb "SetDiscriminant: invalid destination place"
      match tp.ty with
      | .Enum variants _ _ _ _ =>
          let some vinfo := variants.get disc
            | throwUb "SetDiscriminant: unknown variant"
          let rec writeTags (m : BasicMem T) :
              List (Offset × (IntType × Int)) → Option (BasicMem T)
            | [] => some m
            | (off, (tagTy, tagVal)) :: ts => do
                let ptr' := tp.place.ptr.thin_pointer.wrappingOffset T off.bytes
                let m' ← memStoreVal T m ⟨ptr'.widen none, tp.place.aligned⟩
                  (.Int tagTy) (.Int tagVal)
                writeTags m' ts
          let some mem' := writeTags st.mem vinfo.tagger.entries
            | throwUb "SetDiscriminant: tag write failed"
          return { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
      | _ => throwUb "SetDiscriminant: non-enum place"
  | .Validate pe _ =>
      -- On `BasicMem` (no Tree Borrows), `Validate` still checks place liveness, alignment,
      -- initialization, and value validity via `memLoadVal` (matching upstream `LangStep.lean`).
      let some tp := evalPlace T fn st.locals st.mem pe
        | throwUb "Validate: invalid place"
      let some _ := memLoadVal T st.mem tp.place tp.ty
        | throwUb "Validate: invalid or uninitialized value"
      return { st with stmtIdx := st.stmtIdx + 1 }
  | .Deinit pe =>
      let some tp := evalPlace T fn st.locals st.mem pe
        | throwUb "Deinit: invalid place"
      if !tp.place.aligned then
        throwUb "Deinit: unaligned place"
      let some (.Sized sz al) := tp.ty.layout? T
        | throwUb "Deinit: unsized place"
      let uninitBytes : SpecList (AbstractByte BasicProv) := List.replicate sz.bytesNat .Uninit
      let mem' ← liftM (st.mem.store tp.place.ptr.thin_pointer uninitBytes al)
      return { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
  | .StorageLive name =>
      let some ty := fn.locals.get name
        | throwUb "StorageLive: unknown local"
      let some (.Sized sz al) := ty.layout? T
        | throwUb "StorageLive: unsized local"
      let (mem0, locals0) ← match st.locals.remove name with
        | (some oldPtr, locs') => do
            let m' ← liftM (st.mem.deallocate oldPtr .Stack sz al)
            pure (m', locs')
        | (none, locs') => pure (st.mem, locs')
      let (ptr, mem') ← mem0.allocate .Stack sz al () ()
      return { st with
        stmtIdx := st.stmtIdx + 1
        locals := locals0.insertOnly name ptr
        mem := mem' }
  | .StorageDead name =>
      match st.locals.remove name with
      | (none, _) =>
          -- Upstream `storageDeadLang` is a no-op when the local is already dead.
          return { st with stmtIdx := st.stmtIdx + 1 }
      | (some ptr, locals') =>
          let some ty := fn.locals.get name
            | throwUb "StorageDead: unknown local"
          let some (.Sized sz al) := ty.layout? T
            | throwUb "StorageDead: unsized local"
          let mem' ← liftM (st.mem.deallocate ptr .Stack sz al)
          return { st with stmtIdx := st.stmtIdx + 1, locals := locals', mem := mem' }

/-- Execute a basic-block `Terminator` in `NdResultM BasicProv`. -/
def stepTerm (T : Type) [Target T] (fn : Function) (st : FrameState T) (t : Terminator) :
    NdResultM BasicProv (StepOutcome T) := do
  match t with
  | .Goto target =>
      return .next { st with bb := target, stmtIdx := 0 }
  | .Switch val cases fallback =>
      let some tv := evalValue T fn st.locals st.mem val
        | throwUb "Switch: invalid discriminant expression"
      let some key := (match tv.val with
        | .Int i => some i
        | _ => none)
        | throwUb "Switch: non-integer discriminant"
      let target := match cases.get key with
        | some bb => bb
        | none => fallback
      return .next { st with bb := target, stmtIdx := 0 }
  | .Unreachable =>
      throwUb "Unreachable executed"
  | .Intrinsic intr args _ nextBb =>
      match intr with
      | .Abort => throwAbort
      | .Assume =>
          match args with
          | [condExpr] =>
              let some ⟨.Bool b, .Bool⟩ := evalValue T fn st.locals st.mem condExpr
                | throwUb "Assume: expected Bool"
              if !b then throwUb "Assume: condition false"
              let some nb := nextBb | throwUb "Assume: missing next block"
              return .next { st with bb := nb, stmtIdx := 0 }
          | _ => throwUb "Assume: arity mismatch"
  | .Call callee _ args ret nextBb =>
      let some calleeName := (match callee with
        | .Constant (.FnPointer nm) _ => some nm
        | _ => none)
        | throwUb "Call: indirect call unsupported"
      let some tp := evalPlace T fn st.locals st.mem ret
        | throwUb "Call: invalid return place"
      let rec evalArgs : List ArgumentExpr → Option (List (Value BasicProv))
        | [] => some []
        | .ByValue e :: rest => do
            let tv ← evalValue T fn st.locals st.mem e
            let rs ← evalArgs rest
            some (tv.val :: rs)
        | .InPlace pe :: rest => do
            let p ← evalPlace T fn st.locals st.mem pe
            let v ← memLoadVal T st.mem p.place p.ty
            let rs ← evalArgs rest
            some (v :: rs)
      let some argVals := evalArgs args
        | throwUb "Call: invalid argument"
      return .call calleeName argVals tp nextBb st.locals st.mem
  | .Return =>
      let some retPtr := st.locals.get fn.ret
        | throwUb "Return: return local not live"
      let some retTy := fn.locals.get fn.ret
        | throwUb "Return: unknown return local"
      let some retVal := memLoadVal T st.mem ⟨retPtr.widen none, true⟩ retTy
        | throwUb "Return: failed to load return local"
      -- Deallocate remaining live locals on frame exit (matching `LangStep.lean`).
      let rec freeAll (m : BasicMem T) :
          List (LocalName × ThinPointer BasicProv) → ResultPanicM (BasicMem T)
        | [] => pure m
        | (nm, ptr) :: rest => do
            let some ty := fn.locals.get nm | throwUb "Return: unknown local"
            let some (.Sized sz al) := ty.layout? T | throwUb "Return: unsized local"
            let m' ← m.deallocate ptr .Stack sz al
            freeAll m' rest
      let mem' ← liftM (freeAll st.mem st.locals.entries)
      return .returned retVal mem'

/-- Execute one small step of `fn` from `st`. -/
def step (T : Type) [Target T] (fn : Function) (st : FrameState T) :
    NdResultM BasicProv (StepOutcome T) := do
  let some block := fn.blocks.get st.bb
    | throwUb "step: missing basic block"
  match block.statements[st.stmtIdx]? with
  | some s =>
      let st' ← stepStmt T fn st s
      return .next st'
  | none =>
      stepTerm T fn st block.terminator

/-! ## 4. Function Initialization, Total-Correctness WP (`SafeExec`, `FuncWp`) & `SafeSteps` -/

/-- Allocate `fn.ret` and `fn.args` in `BasicMem T` and initialize `fn.args` with `argVals`
(matching `Machine.newThread` / `stepCall` in upstream `LangStep.lean`). -/
def initFrame (T : Type) [Target T] (fn : Function)
    (argVals : List (Value BasicProv)) (mem : BasicMem T) :
    NdResultM BasicProv (FrameState T) := do
  let some retTy := fn.locals.get fn.ret | throwUb "initFrame: missing ret local"
  let some (.Sized retSz retAl) := retTy.layout? T | throwUb "initFrame: unsized ret local"
  let (retPtr, mem0) ← mem.allocate .Stack retSz retAl () ()
  let locs0 := SpecMap.empty.insertOnly fn.ret retPtr
  let rec allocArgs (locs : SpecMap LocalName (ThinPointer BasicProv)) (m : BasicMem T) :
      List LocalName → List (Value BasicProv) →
      NdResultM BasicProv (SpecMap LocalName (ThinPointer BasicProv) × BasicMem T)
    | [], [] => pure (locs, m)
    | nm :: nms, v :: vs => do
        let some ty := fn.locals.get nm | throwUb "initFrame: missing arg local"
        let some (.Sized sz al) := ty.layout? T | throwUb "initFrame: unsized arg local"
        let (ptr, m1) ← m.allocate .Stack sz al () ()
        let some m2 := memStoreVal T m1 ⟨ptr.widen none, true⟩ ty v
          | throwUb "initFrame: failed to store arg"
        allocArgs (locs.insertOnly nm ptr) m2 nms vs
    | _, _ => throwUb "initFrame: arg arity mismatch"
  let (locs1, mem1) ← allocArgs locs0 mem0 fn.args argVals
  return ⟨fn.start, 0, locs1, mem1⟩

/-- Function contract environment for modular call verification. -/
abbrev FnSpecEnv (T : Type) :=
  FnName → List (Value BasicProv) → BasicMem T →
    (Value BasicProv → BasicMem T → Prop) → (BasicMem T → Prop) → Prop

def FnSpecEnv.empty (T : Type) : FnSpecEnv T :=
  fun _ _ _ _ _ => False

/-- Interpret `NdResultM BasicProv α` as a weakest precondition:
- `.ok a` ↦ `Q a`
- `.error .Abort` ↦ `A`
- `.error _` (including `.Ub`, `.IllFormed`, `.Deadlock`, `.MemoryLeak`) ↦ `False`. -/
def NdResultM.wp {α : Type} (Q : α → Prop) (A : Prop) (m : NdResultM BasicProv α) : Prop :=
  SpecTree.wp (fun r => match r with
    | .ok a => Q a
    | .error .Abort => A
    | .error _ => False) m.run

/-- Inductive (Knaster-Tarski) total-correctness weakest precondition for `step T fn`.
Matches `LeanQbe.T.wp` (demonic `pickInt` ↦ `∀`, angelic `predict` ↦ `∃`, UB ↦ `False`,
`Abort` ↦ `A st.mem`). -/
def SafeExec (T : Type) [Target T] (calleeEnv : FnSpecEnv T) (fn : Function)
    (Q : Value BasicProv → BasicMem T → Prop) (A : BasicMem T → Prop)
    (st0 : FrameState T) : Prop :=
  ∀ (Inv : FrameState T → Prop),
    (∀ st,
      NdResultM.wp
        (fun out =>
          match out with
          | .next st' => Inv st'
          | .call callee args retPlace nextBb locals mem =>
              ∃ P E, calleeEnv callee args mem P E ∧
                (∀ rv mem', P rv mem' →
                  ∃ nb mem'', nextBb = some nb ∧
                    memStoreVal T mem' retPlace.place retPlace.ty rv = some mem'' ∧
                    Inv ⟨nb, 0, locals, mem''⟩) ∧
                (∀ mem', E mem' → A mem')
          | .returned v mem => Q v mem)
        (A st.mem)
        (step T fn st) →
      Inv st) →
    Inv st0

/-- Function-level weakest precondition starting from `initFrame T fn args mem`. -/
def FuncWp (T : Type) [Target T] (calleeEnv : FnSpecEnv T) (fn : Function)
    (args : List (Value BasicProv)) (mem : BasicMem T)
    (Q : Value BasicProv → BasicMem T → Prop) (A : BasicMem T → Prop) : Prop :=
  NdResultM.wp (SafeExec T calleeEnv fn Q A) (A mem) (initFrame T fn args mem)

end

/-! ## 5. Foundational `NdResultM.wp` & `SafeExec` Lemmas -/

public section

theorem NdResultM.wp_mono {α : Type} {Q Q' : α → Prop} {A A' : Prop}
    (hQ : ∀ a, Q a → Q' a) (hA : A → A') {m : NdResultM BasicProv α}
    (h : NdResultM.wp Q A m) : NdResultM.wp Q' A' m := by
  refine SpecTree.wp_mono ?_ h
  intro r hr
  cases r with
  | ok a => exact hQ a hr
  | error e =>
      cases e with
      | Abort => exact hA hr
      | _ => exact hr

theorem SafeExec.step_intro {T : Type} [Target T] {calleeEnv : FnSpecEnv T} {fn : Function}
    {Q : Value BasicProv → BasicMem T → Prop} {A : BasicMem T → Prop} {st : FrameState T}
    (h : NdResultM.wp
      (fun out =>
        match out with
        | .next st' => SafeExec T calleeEnv fn Q A st'
        | .call callee args retPlace nextBb locals mem =>
            ∃ P E, calleeEnv callee args mem P E ∧
              (∀ rv mem', P rv mem' →
                ∃ nb mem'', nextBb = some nb ∧
                  memStoreVal T mem' retPlace.place retPlace.ty rv = some mem'' ∧
                  SafeExec T calleeEnv fn Q A ⟨nb, 0, locals, mem''⟩) ∧
              (∀ mem', E mem' → A mem')
        | .returned v mem => Q v mem)
      (A st.mem)
      (step T fn st)) :
    SafeExec T calleeEnv fn Q A st := by
  intro Inv hInv
  apply hInv
  refine NdResultM.wp_mono ?_ id h
  intro out hout
  cases out with
  | next st' => exact hout Inv hInv
  | call callee args retPlace nextBb locals mem =>
      obtain ⟨P, E, hcall, hP, hE⟩ := hout
      exact ⟨P, E, hcall, fun rv mem' hp =>
        let ⟨nb, mem'', hnb, hst, hnext⟩ := hP rv mem' hp
        ⟨nb, mem'', hnb, hst, hnext Inv hInv⟩, hE⟩
  | returned v mem => exact hout

end

end LeanQbe.T.Frontend.MiniRustSpec
