/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.Syntax

/-!
# AeneasBelt-Compatible MiniRust Operational & iTree Semantics (`MiniRust.Sem`)

Lightweight, self-contained operational semantics for monomorphic basic-block MiniRust
matching AeneasBelt's MiniRust foundation (Hostert, Zeng, Protzenko, Ho):

1. **1-Step Effectful iTree (`MrITree`, `MrEvent`)**: models demonic choice (`∀`), angelic
   choice (`∃`), undefined behavior (`ub` ↦ `False`), and deterministic `panic=abort`
   (`abort` ↦ `A`).
2. **Byte-Addressed Block Memory (`MrMem`)**: live allocations (`base`, `bytes : List MrByte`,
   `live`) with `alloc`, `free`, `loadBytes`, `storeBytes` checking bounds and initialized
   bytes, **eliding Stacked/Tree Borrows aliasing UB** so proofs compose directly with
   AeneasBelt.
3. **1-Step Function (`stepStmt`, `stepTerm`, `step`)** and **Total-Correctness Weakest
   Precondition (`MrSafeExec`, `MrWp`)** matching AeneasBelt's adequacy contract:
   `⊢ MrWp tgt calleeEnv f args mem Q A`.
4. **`MiniRustAdapter` Interface**: thin adapter record so swapping to AeneasBelt's exact
   Lean MiniRust AST when published is a drop-in adapter.

Zero external dependencies (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

@[expose] public section

/-! ## 1. Effectful iTree (`MrEvent`, `MrITree`, `MrITree.wp`) -/

/-- Choice domains for demonic and angelic non-determinism in MiniRust's 1-step iTree. -/
inductive ChoiceDom where
  | bool
  | byte
  | addr
  | nat
  deriving DecidableEq, Repr, Inhabited

/-- Semantic type of a `ChoiceDom`. -/
@[reducible] def ChoiceDom.ty : ChoiceDom → Type
  | .bool => Bool
  | .byte => UInt8
  | .addr => BitVec 64
  | .nat => Nat

/-- Events emitted by a 1-step MiniRust transition. -/
inductive MrEvent where
  | demonic (d : ChoiceDom)
  | angelic (d : ChoiceDom)
  | ub
  | abort
  deriving DecidableEq, Repr, Inhabited

/-- Answer type of a `MrEvent`. -/
@[reducible] def MrEvent.ans : MrEvent → Type
  | .demonic d => d.ty
  | .angelic d => d.ty
  | .ub => Empty
  | .abort => Empty

/-- Finite-depth interaction tree for a single MiniRust operational step. -/
inductive MrITree (R : Type) : Type where
  | ret (r : R)
  | tau (next : MrITree R)
  | vis (e : MrEvent) (k : e.ans → MrITree R)

namespace MrITree

/-- Emit undefined behavior (`False` in `MrITree.wp`). -/
def ub {R : Type} : MrITree R := .vis .ub Empty.elim

/-- Emit deterministic `panic=abort` (`A` in `MrITree.wp`). -/
def abort {R : Type} : MrITree R := .vis .abort Empty.elim

/-- Demonic non-deterministic choice (`∀` in `MrITree.wp`). -/
def demonic {R : Type} (d : ChoiceDom) (k : d.ty → MrITree R) : MrITree R :=
  .vis (.demonic d) k

/-- Angelic non-deterministic choice (`∃` in `MrITree.wp`). -/
def angelic {R : Type} (d : ChoiceDom) (k : d.ty → MrITree R) : MrITree R :=
  .vis (.angelic d) k

/-- Monadic bind on `MrITree`. -/
def bind {A B : Type} : MrITree A → (A → MrITree B) → MrITree B
  | .ret a, f => f a
  | .tau t, f => .tau (bind t f)
  | .vis e k, f => .vis e (fun x => bind (k x) f)

/-- Weakest-precondition interpretation of `MrITree R`:
- `ret r` ↦ `Q r`
- `demonic` ↦ `∀ x, ...`
- `angelic` ↦ `∃ x, ...`
- `ub` ↦ `False`
- `abort` ↦ `A`. -/
def wp {R : Type} (Q : R → Prop) (A : Prop) : MrITree R → Prop
  | .ret r => Q r
  | .tau t => wp Q A t
  | .vis .ub _ => False
  | .vis .abort _ => A
  | .vis (.demonic _) k => ∀ x, wp Q A (k x)
  | .vis (.angelic _) k => ∃ x, wp Q A (k x)

end MrITree

/-! ## 2. Byte-Addressed Block Memory (`MrMem`, No Aliasing UB) -/

/-- A single memory allocation in MiniRust: concrete base address, byte contents, and liveness.
Stacked/Tree Borrows provenance is intentionally elided to match AeneasBelt. -/
structure MrAlloc where
  allocId : Nat
  base : BitVec 64
  bytes : List MrByte
  live : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Byte-addressed block memory state. -/
structure MrMem where
  allocs : List MrAlloc
  nextId : Nat
  deriving DecidableEq, Repr, Inhabited

namespace MrMem

/-- Empty memory with no allocations. -/
def empty : MrMem := ⟨[], 0⟩

/-- Allocate a fresh live block of `size` uninitialized bytes at `base`. -/
def alloc (m : MrMem) (base : BitVec 64) (size : Nat) : MrMem × Nat :=
  let id := m.nextId
  let a : MrAlloc := ⟨id, base, List.replicate size .uninit, true⟩
  (⟨a :: m.allocs, id + 1⟩, id)

/-- Free allocation `id` (returns `none` if `id` is not a live allocation). -/
def free (m : MrMem) (id : Nat) : Option MrMem :=
  if m.allocs.any (fun a => a.allocId == id && a.live) then
    some ⟨m.allocs.map (fun a => if a.allocId == id then { a with live := false } else a),
      m.nextId⟩
  else
    none

/-- Whether interval `[addr, addr + len)` lies inside live allocation `a` without wraparound. -/
def inAlloc (a : MrAlloc) (addr : BitVec 64) (len : Nat) : Bool :=
  a.live &&
  decide (a.base.toNat ≤ addr.toNat) &&
  decide (addr.toNat + len ≤ a.base.toNat + a.bytes.length) &&
  decide (a.base.toNat + a.bytes.length < 2 ^ 64)

/-- Read `n` bytes starting at offset `off` from `bs`, returning `none` if any byte is `.uninit`. -/
def readSlice (bs : List MrByte) (off n : Nat) : Option (List UInt8) :=
  readInitBytes ((bs.drop off).take n)

/-- Replace bytes at `[off, off + newBs.length)` inside `bs` with `initBytes newBs`. -/
def writeSlice (bs : List MrByte) (off : Nat) (newBs : List UInt8) : List MrByte :=
  bs.take off ++ initBytes newBs ++ bs.drop (off + newBs.length)

/-- Load `n` initialized bytes from `[addr, addr + n)` in `m` (`none` if OOB or uninit). -/
def loadBytes (m : MrMem) (addr : BitVec 64) (n : Nat) : Option (List UInt8) :=
  match m.allocs.find? (fun a => inAlloc a addr n) with
  | none => none
  | some a =>
      let off := addr.toNat - a.base.toNat
      match readSlice a.bytes off n with
      | some bs => if bs.length == n then some bs else none
      | none => none

/-- Store `bs` at `[addr, addr + bs.length)` in `m` (`none` if OOB or freed). -/
def storeBytes (m : MrMem) (addr : BitVec 64) (bs : List UInt8) : Option MrMem :=
  match m.allocs.find? (fun a => inAlloc a addr bs.length) with
  | none => none
  | some target =>
      let off := addr.toNat - target.base.toNat
      let updated := m.allocs.map fun a =>
        if a.allocId == target.allocId then
          { a with bytes := writeSlice a.bytes off bs }
        else a
      some ⟨updated, m.nextId⟩

end MrMem

/-! ## 3. Runtime Values, Local Slots & Value/Memory Codec -/

/-- MiniRust runtime value. -/
inductive MrVal where
  | int (it : IntType) (v : BitVec it.bits)
  | bool (b : Bool)
  | ptr (addr : BitVec 64)
  | tuple (elems : List MrVal)
  | unit
  deriving Repr, Inhabited

/-- Byte offset of an enum variant's payload after a tag of type `tagTy`. -/
def enumPayloadOffset (tgt : TargetSpec) (tagTy : IntType) (payloadTy : MrType) : Nat :=
  alignUp tagTy.bytes (payloadTy.align tgt)

/-- Local variable slot state. -/
inductive MrSlot where
  | dead
  | uninit
  | val (v : MrVal)
  | inMem (addr : BitVec 64) (ty : MrType)
  deriving Repr, Inhabited

/-- Function local environment indexed by `LocalId`. -/
abbrev MrLocalEnv := List MrSlot

/-- Check whether a runtime `MrVal` matches a scalar `MrType`. -/
def MrVal.hasType : MrVal → MrType → Bool
  | .int it _, .int it' => it == it'
  | .bool _, .bool => true
  | .ptr _, .ptr => true
  | .unit, .tuple [] => true
  | _, _ => false

/-- Look up local `id` in `env`. -/
def getLocal (env : MrLocalEnv) (id : LocalId) : Option MrSlot :=
  env[id]?

/-- Update local `id` in `env` to `slot`. -/
def setLocal (env : MrLocalEnv) (id : LocalId) (slot : MrSlot) : MrLocalEnv :=
  env.set id slot

/-- Load a scalar `MrVal` of type `ty` from `m` at `addr` (little-endian). -/
def loadMrVal (tgt : TargetSpec) (m : MrMem) (ty : MrType) (addr : BitVec 64) : Option MrVal :=
  match ty with
  | .int it =>
      (m.loadBytes addr it.bytes).bind fun bs =>
        (decodeInt it.size bs).map (MrVal.int it)
  | .bool =>
      (m.loadBytes addr 1).bind fun bs =>
        match bs with
        | [b] =>
            if b == 0 then some (.bool false)
            else if b == 1 then some (.bool true)
            else none
        | _ => none
  | .ptr =>
      match tgt.ptrSize with
      | .p64 =>
          (m.loadBytes addr 8).bind fun bs =>
            (decodeInt .b64 bs).map MrVal.ptr
      | .p32 =>
          (m.loadBytes addr 4).bind fun bs =>
            (decodeInt .b32 bs).map (fun v => .ptr (v.zeroExtend 64))
  | .tuple [] => some .unit
  | _ => none

/-- Store a scalar `MrVal` of type `ty` into `m` at `addr` (little-endian). -/
def storeMrVal (tgt : TargetSpec) (m : MrMem) (ty : MrType) (addr : BitVec 64)
    (v : MrVal) : Option MrMem :=
  match ty, v with
  | .int it, .int it' bv =>
      if h : it' = it then
        m.storeBytes addr (encodeInt it.size (h ▸ bv))
      else none
  | .bool, .bool b =>
      m.storeBytes addr [if b then 1 else 0]
  | .ptr, .ptr p =>
      match tgt.ptrSize with
      | .p64 => m.storeBytes addr (encodeInt .b64 p)
      | .p32 => m.storeBytes addr (encodeInt .b32 (p.truncate 32))
  | .tuple [], .unit => some m
  | _, _ => none

/-! ## 4. Operator & Expression Evaluation -/

/-- Evaluate a unary operator (`none` = UB / type mismatch). -/
def evalUnOp (op : UnOp) (v : MrVal) : Option MrVal :=
  match op, v with
  | .neg it, .int it' x =>
      if h : it' = it then some (.int it (-(h ▸ x))) else none
  | .bitNot it, .int it' x =>
      if h : it' = it then some (.int it (~~~(h ▸ x))) else none
  | .boolNot, .bool b => some (.bool (!b))
  | _, _ => none

/-- Check that signed division `a / b` does not overflow (`b ≠ 0` and not `INT_MIN / -1`). -/
def signedDivSafe (n : Nat) (a b : BitVec n) : Bool :=
  (b != 0#n) && !((a == BitVec.intMin n) && (b == BitVec.allOnes n))

/-- Evaluate a binary operator (`none` = UB / type mismatch). -/
def evalBinOp (op : BinOp) (lhs rhs : MrVal) : Option MrVal :=
  match op, lhs, rhs with
  | .add it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.int it ((h.1 ▸ x) + (h.2 ▸ y)))
      else none
  | .sub it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.int it ((h.1 ▸ x) - (h.2 ▸ y)))
      else none
  | .mul it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.int it ((h.1 ▸ x) * (h.2 ▸ y)))
      else none
  | .div it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        if it.isSigned then
          if signedDivSafe it.bits a b then some (.int it (a.sdiv b)) else none
        else
          if b != 0#it.bits then some (.int it (a / b)) else none
      else none
  | .rem it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        if it.isSigned then
          if signedDivSafe it.bits a b then some (.int it (a.srem b)) else none
        else
          if b != 0#it.bits then some (.int it (a % b)) else none
      else none
  | .bitAnd it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.int it ((h.1 ▸ x) &&& (h.2 ▸ y)))
      else none
  | .bitOr it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.int it ((h.1 ▸ x) ||| (h.2 ▸ y)))
      else none
  | .bitXor it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.int it ((h.1 ▸ x) ^^^ (h.2 ▸ y)))
      else none
  | .shl it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        if b.toNat < it.bits then some (.int it (a <<< b.toNat)) else none
      else none
  | .shr it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        if b.toNat < it.bits then
          some (.int it (if it.isSigned then a.sshiftRight b.toNat else a >>> b.toNat))
        else none
      else none
  | .eq it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.bool ((h.1 ▸ x) == (h.2 ▸ y)))
      else none
  | .ne it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        some (.bool ((h.1 ▸ x) != (h.2 ▸ y)))
      else none
  | .lt it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        some (.bool (if it.isSigned then a.slt b else a.ult b))
      else none
  | .le it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        some (.bool (if it.isSigned then a.sle b else a.ule b))
      else none
  | .gt it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        some (.bool (if it.isSigned then b.slt a else b.ult a))
      else none
  | .ge it, .int it1 x, .int it2 y =>
      if h : it1 = it ∧ it2 = it then
        let a := h.1 ▸ x
        let b := h.2 ▸ y
        some (.bool (if it.isSigned then b.sle a else b.ule a))
      else none
  | .ptrAdd, .ptr p, .int it off =>
      if h : it = IntType.u64 ∨ it = IntType.i64 then
        have hbits : it.bits = 64 := by rcases h with rfl | rfl <;> rfl
        some (.ptr (p + (hbits ▸ off)))
      else none
  | _, _, _ => none

/-- Evaluate a scalar cast (`none` = UB / type mismatch). -/
def evalCast (op : CastOp) (v : MrVal) : Option MrVal :=
  match op, v with
  | .intToInt src dst, .int it x =>
      if h : it = src then
        let a := h ▸ x
        if src.bits = dst.bits then
          some (.int dst (BitVec.ofNat dst.bits a.toNat))
        else if src.bits < dst.bits then
          some (.int dst (if src.isSigned then a.signExtend dst.bits else a.zeroExtend dst.bits))
        else
          some (.int dst (a.truncate dst.bits))
      else none
  | .boolToInt dst, .bool b =>
      some (.int dst (if b then 1#dst.bits else 0#dst.bits))
  | .intToPtr src, .int it x =>
      if h : it = src then
        let a := h ▸ x
        some (.ptr (a.zeroExtend 64))
      else none
  | .ptrToInt dst, .ptr p =>
      some (.int dst (p.truncate dst.bits))
  | _, _ => none

mutual
  /-- Evaluate a `ValueExpr` under local environment `env` and memory `mem`. -/
  def evalValue (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem) :
      ValueExpr → Option MrVal
    | .constInt it v => some (.int it v)
    | .constBool b => some (.bool b)
    | .load p => evalPlaceLoad tgt env mem p
    | .addrOf p => (evalPlaceAddr tgt env mem p).map MrVal.ptr
    | .readDiscriminant p tagTy =>
        (evalPlaceAddr tgt env mem p).bind (loadMrVal tgt mem (.int tagTy))
    | .unOp op e => (evalValue tgt env mem e).bind (evalUnOp op)
    | .binOp op e1 e2 =>
        (evalValue tgt env mem e1).bind fun v1 =>
          (evalValue tgt env mem e2).bind fun v2 =>
            evalBinOp op v1 v2
    | .cast op e => (evalValue tgt env mem e).bind (evalCast op)
    | .tuple [] => some .unit
    | .tuple (e :: es) => (evalValueList tgt env mem (e :: es)).map MrVal.tuple

  /-- Evaluate a list of `ValueExpr`s left-to-right. -/
  def evalValueList (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem) :
      List ValueExpr → Option (List MrVal)
    | [] => some []
    | e :: es =>
        (evalValue tgt env mem e).bind fun v =>
          (evalValueList tgt env mem es).map (v :: ·)

  /-- Compute the memory address of an indirect or stack-allocated `PlaceExpr`. -/
  def evalPlaceAddr (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem) :
      PlaceExpr → Option (BitVec 64)
    | .local id =>
        match getLocal env id with
        | some (.inMem addr _) => some addr
        | _ => none
    | .deref ptrExpr _ =>
        match evalValue tgt env mem ptrExpr with
        | some (.ptr a) => some a
        | _ => none
    | .field base idx _ =>
        (evalPlaceAddr tgt env mem base).bind fun a =>
          some (a + BitVec.ofNat 64 idx)
    | .index base idxExpr elemTy bound =>
        (evalPlaceAddr tgt env mem base).bind fun a =>
          match evalValue tgt env mem idxExpr with
          | some (.int _ i) =>
              let okBound := match bound with
                | none => true
                | some n => decide (i.toNat < n)
              if okBound then
                some (a + BitVec.ofNat 64 (i.toNat * elemTy.elemStride tgt))
              else none
          | _ => none
    | .downcast base tagTy _ payloadTy =>
        (evalPlaceAddr tgt env mem base).map fun a =>
          a + BitVec.ofNat 64 (enumPayloadOffset tgt tagTy payloadTy)

  /-- Load the value stored at `PlaceExpr`. -/
  def evalPlaceLoad (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem) :
      PlaceExpr → Option MrVal
    | .local id =>
        match getLocal env id with
        | some (.val v) => some v
        | some (.inMem addr ty) => loadMrVal tgt mem ty addr
        | _ => none
    | .deref ptrExpr ty =>
        match evalValue tgt env mem ptrExpr with
        | some (.ptr a) => loadMrVal tgt mem ty a
        | _ => none
    | .field base idx ty =>
        (evalPlaceAddr tgt env mem (.field base idx ty)).bind (loadMrVal tgt mem ty)
    | .index base idxExpr elemTy bound =>
        (evalPlaceAddr tgt env mem (.index base idxExpr elemTy bound)).bind
          (loadMrVal tgt mem elemTy)
    | .downcast base tagTy variant payloadTy =>
        (evalPlaceAddr tgt env mem (.downcast base tagTy variant payloadTy)).bind
          (loadMrVal tgt mem payloadTy)
end

/-! ## 5. 1-Step Operational Semantics (`stepStmt`, `stepTerm`, `step`) -/

/-- Execution state of a single MiniRust stack frame. -/
structure MrFrameState where
  bb : BbId
  stmtIdx : Nat
  locals : MrLocalEnv
  mem : MrMem
  deriving Repr, Inhabited

/-- Outcome of a single MiniRust operational step. -/
inductive StepOutcome where
  | next (st : MrFrameState)
  | call (callee : FnName) (args : List MrVal) (dest : LocalId) (nextBb : BbId)
      (locals : MrLocalEnv) (mem : MrMem)
  | returned (val : MrVal) (mem : MrMem)
  deriving Repr, Inhabited

/-- Execute one MiniRust `Stmt`, producing a 1-step `MrITree MrFrameState`. -/
def stepStmt (tgt : TargetSpec) (localTys : List MrType) (st : MrFrameState) (s : Stmt) :
    MrITree MrFrameState :=
  match s with
  | .nop => .ret { st with stmtIdx := st.stmtIdx + 1 }
  | .storageLive id =>
      match getLocal st.locals id with
      | none | some .dead => .ub
      | some (.inMem addr ty) =>
          let locals' := setLocal st.locals id (.inMem addr ty)
          .ret { st with stmtIdx := st.stmtIdx + 1, locals := locals' }
      | some _ =>
          .ret { st with stmtIdx := st.stmtIdx + 1, locals := setLocal st.locals id .uninit }
  | .storageDead id =>
      if id < st.locals.length then
        .ret { st with stmtIdx := st.stmtIdx + 1, locals := setLocal st.locals id .dead }
      else .ub
  | .deinit (.local id) =>
      match getLocal st.locals id with
      | none | some .dead => .ub
      | some (.inMem addr ty) =>
          let locals' := setLocal st.locals id (.inMem addr ty)
          .ret { st with stmtIdx := st.stmtIdx + 1, locals := locals' }
      | some _ =>
          .ret { st with stmtIdx := st.stmtIdx + 1, locals := setLocal st.locals id .uninit }
  | .deinit _ => .ub
  | .setDiscriminant dst tagTy tagVal =>
      match evalPlaceAddr tgt st.locals st.mem dst with
      | some a =>
          match storeMrVal tgt st.mem (.int tagTy) a (.int tagTy tagVal) with
          | some mem' => .ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
          | none => .ub
      | none => .ub
  | .assign dst rhs =>
      match evalValue tgt st.locals st.mem rhs with
      | none => .ub
      | some v =>
          match dst with
          | .local id =>
              match getLocal st.locals id, localTys[id]? with
              | some .dead, _ | none, _ | _, none => .ub
              | some (.inMem addr _), some ty =>
                  match storeMrVal tgt st.mem ty addr v with
                  | some mem' => .ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
                  | none => .ub
              | some _, some ty =>
                  if v.hasType ty then
                    let locals' := setLocal st.locals id (.val v)
                    .ret { st with stmtIdx := st.stmtIdx + 1, locals := locals' }
                  else .ub
          | .deref ptrExpr ty =>
              match evalValue tgt st.locals st.mem ptrExpr with
              | some (.ptr a) =>
                  match storeMrVal tgt st.mem ty a v with
                  | some mem' => .ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
                  | none => .ub
              | _ => .ub
          | .field base idx ty =>
              match evalPlaceAddr tgt st.locals st.mem (.field base idx ty) with
              | some a =>
                  match storeMrVal tgt st.mem ty a v with
                  | some mem' => .ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
                  | none => .ub
              | none => .ub
          | .index base idxExpr elemTy bound =>
              match evalPlaceAddr tgt st.locals st.mem (.index base idxExpr elemTy bound) with
              | some a =>
                  match storeMrVal tgt st.mem elemTy a v with
                  | some mem' => .ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
                  | none => .ub
              | none => .ub
          | .downcast base tagTy variant payloadTy =>
              match evalPlaceAddr tgt st.locals st.mem
                  (.downcast base tagTy variant payloadTy) with
              | some a =>
                  match storeMrVal tgt st.mem payloadTy a v with
                  | some mem' => .ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
                  | none => .ub
              | none => .ub

/-- Look up the branch target for `val` in a `switchInt` target table. -/
def lookupSwitchTarget {n : Nat} (val : BitVec n) :
    List (BitVec n × BbId) → BbId → BbId
  | [], otherwise => otherwise
  | (pat, tgt) :: rest, otherwise =>
      if val == pat then tgt else lookupSwitchTarget val rest otherwise

/-- Execute one MiniRust `Terminator`, producing a 1-step `MrITree StepOutcome`. -/
def stepTerm (tgt : TargetSpec) (f : MrFunc) (st : MrFrameState)
    (t : Terminator) : MrITree StepOutcome :=
  match t with
  | .goto target =>
      .ret (.next ⟨target, 0, st.locals, st.mem⟩)
  | .switchInt discr it targets otherwise =>
      match evalValue tgt st.locals st.mem discr with
      | some (.int it' v) =>
          if h : it' = it then
            let target := lookupSwitchTarget (h ▸ v) targets otherwise
            .ret (.next ⟨target, 0, st.locals, st.mem⟩)
          else .ub
      | _ => .ub
  | .call callee argExprs dest nextBb =>
      if dest < st.locals.length && !f.stackLocals.contains dest then
        match evalValueList tgt st.locals st.mem argExprs with
        | some args => .ret (.call callee args dest nextBb st.locals st.mem)
        | none => .ub
      else .ub
  | .ret =>
      match getLocal st.locals f.retLocal, f.locals[f.retLocal]? with
      | some (.val v), some ty =>
          if v.hasType ty then .ret (.returned v st.mem) else .ub
      | some (.inMem addr ty), some _ =>
          match loadMrVal tgt st.mem ty addr with
          | some v => .ret (.returned v st.mem)
          | none => .ub
      | _, _ => .ub
  | .abort => .abort
  | .unreachable => .ub

/-- 1-step operational semantics of MiniRust function `f`: fetches the current basic block and
executes either the next statement (`stepStmt`) or the block terminator (`stepTerm`). -/
def step (tgt : TargetSpec) (f : MrFunc) (st : MrFrameState) : MrITree StepOutcome :=
  match f.blocks[st.bb]? with
  | none => .ub
  | some blk =>
      match blk.stmts[st.stmtIdx]? with
      | some s => (stepStmt tgt f.locals st s).bind (fun st' => .ret (.next st'))
      | none =>
          if st.stmtIdx == blk.stmts.length then
            stepTerm tgt f st blk.term
          else .ub

/-! ## 6. Total-Correctness Weakest Precondition (`MrSafeExec`, `MrWp`) -/

/-- Function specification environment for inter-procedural MiniRust calls:
`env name args mem Q A` holds when calling `name(args)` in `mem` is UB-free and either returns
`(rv, mem')` satisfying `Q rv mem'` or aborts in `mem'` satisfying `A mem'`. -/
abbrev MrFnEnv : Type :=
  FnName → List MrVal → MrMem → (MrVal → MrMem → Prop) → (MrMem → Prop) → Prop

/-- Empty callee environment (for leaf functions). -/
def MrFnEnv.empty : MrFnEnv := fun _ _ _ _ _ => False

/-- A single stack-frame slot: `(localId, byteOffset, mrType)`. -/
abbrev StackSlot := LocalId × Nat × MrType

/-- Computed stack-frame layout for a function's `stackLocals`. -/
structure FrameLayout where
  slots : List StackSlot
  totalSize : Nat
  deriving Repr, Inhabited

/-- Compute aligned byte offsets for `stackLocals` under `tgt` starting from `cursor`. -/
def computeFrameSlotsGo (tgt : TargetSpec) (localTys : List MrType) (cursor : Nat) :
    List LocalId → Option (List StackSlot × Nat)
  | [] => some ([], cursor)
  | id :: rest =>
      (localTys[id]?).bind fun ty =>
        let off := alignUp cursor (ty.align tgt)
        let nextCursor := off + ty.size tgt
        (computeFrameSlotsGo tgt localTys nextCursor rest).map fun (sl, tot) =>
          ((id, off, ty) :: sl, tot)

/-- Compute the `FrameLayout` for `f.stackLocals` under `tgt`. -/
def computeFrameLayout (tgt : TargetSpec) (f : MrFunc) : Option FrameLayout :=
  (computeFrameSlotsGo tgt f.locals 0 f.stackLocals).map fun (sl, tot) =>
    ⟨sl, alignUp tot 8⟩

/-- Look up a stack slot by `LocalId`. -/
def lookupStackSlot (slots : List StackSlot) (id : LocalId) : Option (Nat × MrType) :=
  (slots.find? (fun s => s.1 == id)).map Prod.snd

/-- Build the initial local environment for calling `f` with `argVals` and stack slots at
`frameBase`: register locals start `.uninit`, stack locals start `.inMem (frameBase + off) ty`,
and register parameter locals `f.args[i]` are initialized with `argVals[i]`. -/
def initLocalsWithFrame (f : MrFunc) (slots : List StackSlot) (frameBase : BitVec 64)
    (argVals : List MrVal) : MrLocalEnv :=
  let base := List.replicate f.locals.length MrSlot.uninit
  let withStack := slots.foldl
    (fun env (lid, off, ty) => setLocal env lid (.inMem (frameBase + BitVec.ofNat 64 off) ty))
    base
  (f.args.zip argVals).foldl (fun env (lid, v) => setLocal env lid (.val v)) withStack

/-- Initial frame state when entering `f` with `argVals` and stack frame at `frameBase`. -/
def initFrameWithFrame (f : MrFunc) (slots : List StackSlot) (frameBase : BitVec 64)
    (argVals : List MrVal) (mem : MrMem) : MrFrameState :=
  ⟨f.start, 0, initLocalsWithFrame f slots frameBase argVals, mem⟩

/-- Build the initial local environment for calling `f` with `argVals`:
all locals start `.uninit`, and each argument local `f.args[i]` is initialized with `argVals[i]`. -/
def initLocals (f : MrFunc) (argVals : List MrVal) : MrLocalEnv :=
  let base := List.replicate f.locals.length MrSlot.uninit
  (f.args.zip argVals).foldl (fun env (lid, v) => setLocal env lid (.val v)) base

/-- Initial frame state when entering `f` with `argVals` in memory `mem`. -/
def initFrame (f : MrFunc) (argVals : List MrVal) (mem : MrMem) : MrFrameState :=
  ⟨f.start, 0, initLocals f argVals, mem⟩

/-- Total-correctness weakest precondition for executing `f` from frame state `st0`:
least fixed point (Knaster-Tarski) of the 1-step iTree `step tgt f`.
Every demonic branch terminates without UB, returning `(v, mem')` in `Q` or aborting in `A`. -/
def MrSafeExec (tgt : TargetSpec) (calleeEnv : MrFnEnv) (f : MrFunc)
    (Q : MrVal → MrMem → Prop) (A : MrMem → Prop) (st0 : MrFrameState) : Prop :=
  ∀ (Inv : MrFrameState → Prop),
    (∀ st,
      (step tgt f st).wp
        (fun out =>
          match out with
          | .next st' => Inv st'
          | .call callee args dest nextBb locals mem =>
              ∃ P E, calleeEnv callee args mem P E ∧
                (∀ rv mem', P rv mem' →
                  ∃ ty, f.locals[dest]? = some ty ∧ rv.hasType ty = true ∧
                    Inv ⟨nextBb, 0, setLocal locals dest (.val rv), mem'⟩) ∧
                (∀ mem', E mem' → A mem')
          | .returned v mem => Q v mem)
        (A st.mem) →
      Inv st) →
    Inv st0

/-- Function-level AeneasBelt-compatible weakest precondition:
`MrWp tgt calleeEnv f args mem Q A` states that `f(args)` in `mem` is safe (UB-free) and
terminates with `(v, mem')` satisfying `Q v mem'` or aborts with `mem'` satisfying `A mem'`. -/
def MrWp (tgt : TargetSpec) (calleeEnv : MrFnEnv) (f : MrFunc)
    (args : List MrVal) (mem : MrMem)
    (Q : MrVal → MrMem → Prop) (A : MrMem → Prop) : Prop :=
  MrSafeExec tgt calleeEnv f Q A (initFrame f args mem)

/-- Frame-aware AeneasBelt-compatible weakest precondition for functions with stack-allocated
locals (`addrOf (.local id)` and aggregates). Reduces to `MrWp` when `slots = []`. -/
def MrWpFrame (tgt : TargetSpec) (calleeEnv : MrFnEnv) (f : MrFunc) (slots : List StackSlot)
    (frameBase : BitVec 64) (args : List MrVal) (mem : MrMem)
    (Q : MrVal → MrMem → Prop) (A : MrMem → Prop) : Prop :=
  MrSafeExec tgt calleeEnv f Q A (initFrameWithFrame f slots frameBase args mem)

/-! ## 7. `MiniRustAdapter` Interface (Drop-In Bridge for Upstream AeneasBelt) -/

/-- Drop-in adapter interface connecting an external Lean MiniRust formalization (e.g.,
AeneasBelt's published `MiniRust` AST & `wp_mdl` adequacy theorem) to `LeanQbe.T.Frontend.MiniRust`.
Once upstream AeneasBelt is pinned, instantiating this structure transfers AeneasBelt's
adequacy theorem directly through `compileFunc_sound` / `compileProgram_sound` to verified
`LeanQbe.T` IR and native x86-64 / AArch64 machine code. -/
structure MiniRustAdapter (ExtFunc ExtVal ExtMem : Type) where
  tgt : TargetSpec
  lowerFunc : ExtFunc → Option MrFunc
  valBridge : ExtVal → MrVal → Prop
  memBridge : ExtMem → MrMem → Prop
  extWp : ExtFunc → List ExtVal → ExtMem → (ExtVal → ExtMem → Prop) → (ExtMem → Prop) → Prop
  adequacy :
    ∀ (ef : ExtFunc) (mf : MrFunc) (calleeEnv : MrFnEnv)
      (eargs : List ExtVal) (margs : List MrVal) (emem : ExtMem) (mmem : MrMem)
      (Q : ExtVal → ExtMem → Prop) (A : ExtMem → Prop),
      lowerFunc ef = some mf →
      eargs.length = margs.length →
      (∀ i (h1 : i < eargs.length) (h2 : i < margs.length), valBridge eargs[i] margs[i]) →
      memBridge emem mmem →
      extWp ef eargs emem Q A →
      MrWp tgt calleeEnv mf margs mmem
        (fun mv mm => ∃ ev em, valBridge ev mv ∧ memBridge em mm ∧ Q ev em)
        (fun mm => ∃ em, memBridge em mm ∧ A em)

end

/-! ## 8. Foundational `MrITree` & `MrSafeExec` Lemmas -/

public section

theorem MrITree.wp_mono {R : Type} {Q Q' : R → Prop} {A A' : Prop}
    (hQ : ∀ r, Q r → Q' r) (hA : A → A') :
    ∀ {t : MrITree R}, t.wp Q A → t.wp Q' A'
  | .ret _, h => hQ _ h
  | .tau t, h => MrITree.wp_mono hQ hA (t := t) h
  | .vis .ub _, h => False.elim h
  | .vis .abort _, h => hA h
  | .vis (.demonic _) k, h => fun x => MrITree.wp_mono hQ hA (t := k x) (h x)
  | .vis (.angelic _) k, ⟨x, hx⟩ => ⟨x, MrITree.wp_mono hQ hA (t := k x) hx⟩

theorem MrITree.wp_bind {A B : Type} {Q : B → Prop} {E : Prop}
    {f : A → MrITree B} :
    ∀ {t : MrITree A}, t.wp (fun a => (f a).wp Q E) E → (t.bind f).wp Q E
  | .ret _, h => h
  | .tau t, h => MrITree.wp_bind (t := t) h
  | .vis .ub _, h => False.elim h
  | .vis .abort _, h => h
  | .vis (.demonic _) k, h => fun x => MrITree.wp_bind (t := k x) (h x)
  | .vis (.angelic _) k, ⟨x, hx⟩ => ⟨x, MrITree.wp_bind (t := k x) hx⟩

/-- One-step introduction rule for `MrSafeExec`: if a single `step` lands in `MrSafeExec`
(or `Q` / `A`), then `MrSafeExec` holds for `st`. -/
theorem MrSafeExec.step_intro {tgt : TargetSpec} {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop} {st : MrFrameState}
    (h : (step tgt f st).wp
      (fun out =>
        match out with
        | .next st' => MrSafeExec tgt calleeEnv f Q A st'
        | .call callee args dest nextBb locals mem =>
            ∃ P E, calleeEnv callee args mem P E ∧
              (∀ rv mem', P rv mem' →
                ∃ ty, f.locals[dest]? = some ty ∧ rv.hasType ty = true ∧
                  MrSafeExec tgt calleeEnv f Q A
                    ⟨nextBb, 0, setLocal locals dest (.val rv), mem'⟩) ∧
              (∀ mem', E mem' → A mem')
        | .returned v mem => Q v mem)
      (A st.mem)) :
    MrSafeExec tgt calleeEnv f Q A st := by
  intro Inv hInv
  apply hInv
  refine MrITree.wp_mono ?_ id h
  intro out hout
  cases out with
  | next st' => exact hout Inv hInv
  | call callee args dest nextBb locals mem =>
      obtain ⟨P, E, hcall, hP, hE⟩ := hout
      exact ⟨P, E, hcall, fun rv mem' hp =>
        let ⟨ty, hty, hht, hnext⟩ := hP rv mem' hp
        ⟨ty, hty, hht, hnext Inv hInv⟩, hE⟩
  | returned v mem => exact hout

end

end LeanQbe.T.Frontend.MiniRust
