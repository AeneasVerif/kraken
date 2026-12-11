module

public import LeanQbe.T.Rv32.Isel
public import LeanQbe.T.Module
public import Kraken.RISCV.LabelSet

/-!
# RV32IM `TFlat` → `Kraken.RISCV.Program` Compiler Definitions (`LeanQbe.T.Rv32.CompileDefs`)

Compiles verified first-order `TFlat` functions and acyclic `List TFlatFn` modules directly
into straight-line/structured `Kraken.RISCV.Program` RV32IM assembly with fixed 16-byte
aligned stack frames:

1. **Slot Counting & Frame Sizing (`maxSlotsFlat`, `maxSlotsBlocks`, `fnNumSlots`,
   `fnFrameBytes`)**:
   Pure structural recursion over `TFlat` / `TBlocks` sizing live SSA variable slots plus
   disjoint parallel-move scratch slots plus the saved `ra` slot at index `fnNumSlots f`.
2. **Acyclic Call-Chain Stack Bound (`calleesBound`, `moduleStackBounds`)**:
   Pure structural recursion on `fuel` (no well-founded recursion, no `HashMap`) computing
   the static worst-case stack consumption in bytes for every function in an acyclic module.
3. **Explicit Whitelist & Closure Check (`checkTFlat`, `checkTFlatFn`, `checkTFlatModule`)**:
   Enforces legal RV32 types, `≤ 8` args/rets, `rv32SupportedOp`, `< 2^32` `i64` immediates,
   byte-safe loads (`bool/i8/i16/i32`), `SW`-only stores (`i32`), zero `exit` instructions,
   callees-first internal call closure, unique non-colliding function labels, and `TFlat.wfCheck`.
4. **Direct Slot-Backed Lowering (`compileTFlat`, `compileTBlocks`, `compileTFlatFn`,
   `compileTFlatModule`)**:
   Lowers every construct directly to RV32IM instructions using `LeanQbe.T.Rv32.Isel`,
   with structural proofs of label uniqueness, RV32IM-only / `SW`-only instruction hygiene,
   completeness on checked inputs, and closed `usedLabels ⊆ labels`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV

/-! ## 1. Slot Counting & Frame Sizing -/

mutual
/-- Maximum SSA variable depth `nv` reached anywhere inside `tf`, starting from depth `nv`. -/
def maxSlotsFlat {rs : List Ty} : TFlat rs → Nat → Nat
  | .let_ (ts := ts) _ k, nv => maxSlotsFlat k (nv + ts.length)
  | .roAddr _ k, nv => maxSlotsFlat k (nv + 1)
  | .load _ _ k, nv => maxSlotsFlat k (nv + 1)
  | .store _ _ k, nv => maxSlotsFlat k nv
  | .call _ bs _ k _, nv => maxSlotsFlat k (nv + bs.length)
  | .callTable _ bs _ _ k, nv => maxSlotsFlat k (nv + bs.length)
  | .stackalloc _ _ ts body k, nv =>
    Nat.max (maxSlotsFlat body (nv + 1)) (maxSlotsFlat k (nv + ts.length))
  | .jnz _ t e, nv => Nat.max (maxSlotsFlat t nv) (maxSlotsFlat e nv)
  | .jump _ _, nv => nv
  | .ret _, nv => nv
  | .exit _ _, nv => nv
  | .hlt, nv => nv
  | .group bodies k, nv => Nat.max (maxSlotsBlocks bodies nv) (maxSlotsFlat k nv)

/-- Maximum SSA variable depth `nv` reached anywhere inside `bs`, starting from depth `nv`. -/
def maxSlotsBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat → Nat
  | _, .nil, nv => nv
  | _, .cons (ts := ts) b bs, nv =>
    Nat.max (maxSlotsFlat b (nv + ts.length)) (maxSlotsBlocks bs nv)
end

mutual
/-- Maximum argument tuple arity of any `jump` instruction inside `tf`. -/
def maxJumpArityFlat {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k => maxJumpArityFlat k
  | .roAddr _ k => maxJumpArityFlat k
  | .load _ _ k => maxJumpArityFlat k
  | .store _ _ k => maxJumpArityFlat k
  | .call _ _ _ k _ => maxJumpArityFlat k
  | .callTable _ _ _ _ k => maxJumpArityFlat k
  | .stackalloc _ _ _ body k => Nat.max (maxJumpArityFlat body) (maxJumpArityFlat k)
  | .jnz _ t e => Nat.max (maxJumpArityFlat t) (maxJumpArityFlat e)
  | .jump (ts := ts) _ _ => ts.length
  | .ret _ => 0
  | .exit _ _ => 0
  | .hlt => 0
  | .group bodies k => Nat.max (maxJumpArityBlocks bodies) (maxJumpArityFlat k)

/-- Maximum argument tuple arity of any `jump` instruction inside `bs`. -/
def maxJumpArityBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => Nat.max (maxJumpArityFlat b) (maxJumpArityBlocks bs)
end

/-- Number of live SSA variable slots needed by function `f` (excluding parallel-move temps
and the saved `ra` slot). All parallel-move temp slots start at index `fnVarSlots f`. -/
def fnVarSlots (f : TFlatFn) : Nat :=
  maxSlotsFlat f.body f.as.length

/-- Total number of local 32-bit stack slots for function `f`: live SSA slots plus
parallel-move scratch slots. The saved `ra` sits immediately above at slot `fnNumSlots f`. -/
def fnNumSlots (f : TFlatFn) : Nat :=
  fnVarSlots f + maxJumpArityFlat f.body

/-- 16-byte aligned stack frame size in bytes for function `f` (includes saved `ra` at
slot `fnNumSlots f`). -/
def fnFrameBytes (f : TFlatFn) : Nat :=
  frameBytes (fnNumSlots f)

mutual
theorem le_maxSlotsFlat {rs : List Ty} :
    (tf : TFlat rs) → (nv : Nat) → nv ≤ maxSlotsFlat tf nv
  | .let_ (ts := ts) _ k, nv =>
    Nat.le_trans (Nat.le_add_right nv ts.length) (le_maxSlotsFlat k (nv + ts.length))
  | .roAddr _ k, nv =>
    Nat.le_trans (Nat.le_add_right nv 1) (le_maxSlotsFlat k (nv + 1))
  | .load _ _ k, nv =>
    Nat.le_trans (Nat.le_add_right nv 1) (le_maxSlotsFlat k (nv + 1))
  | .store _ _ k, nv => le_maxSlotsFlat k nv
  | .call _ bs _ k _, nv =>
    Nat.le_trans (Nat.le_add_right nv bs.length) (le_maxSlotsFlat k (nv + bs.length))
  | .callTable _ bs _ _ k, nv =>
    Nat.le_trans (Nat.le_add_right nv bs.length) (le_maxSlotsFlat k (nv + bs.length))
  | .stackalloc _ _ ts _ k, nv =>
    Nat.le_trans (Nat.le_trans (Nat.le_add_right nv ts.length)
      (le_maxSlotsFlat k (nv + ts.length))) (Nat.le_max_right _ _)
  | .jnz _ t _, nv => Nat.le_trans (le_maxSlotsFlat t nv) (Nat.le_max_left _ _)
  | .jump _ _, _ => Nat.le_refl _
  | .ret _, _ => Nat.le_refl _
  | .exit _ _, _ => Nat.le_refl _
  | .hlt, _ => Nat.le_refl _
  | .group _ k, nv => Nat.le_trans (le_maxSlotsFlat k nv) (Nat.le_max_right _ _)

theorem le_maxSlotsBlocks {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (nv : Nat) → nv ≤ maxSlotsBlocks bs nv
  | _, .nil, _ => Nat.le_refl _
  | _, .cons _ bs, nv => Nat.le_trans (le_maxSlotsBlocks bs nv) (Nat.le_max_right _ _)
end

theorem fnArgs_le_fnVarSlots (f : TFlatFn) : f.as.length ≤ fnVarSlots f :=
  le_maxSlotsFlat f.body f.as.length

theorem fnVarSlots_le_fnNumSlots (f : TFlatFn) : fnVarSlots f ≤ fnNumSlots f :=
  Nat.le_add_right _ _

theorem fnFrameBytes_mod_16 (f : TFlatFn) : fnFrameBytes f % 16 = 0 :=
  frameBytes_mod_16 (fnNumSlots f)

theorem fnFrameBytes_ge (f : TFlatFn) : 4 * fnNumSlots f + 4 ≤ fnFrameBytes f :=
  frameBytes_ge (fnNumSlots f)

theorem fnFrameBytes_pos (f : TFlatFn) : 0 < fnFrameBytes f :=
  frameBytes_pos (fnNumSlots f)

/-! ## 2. Acyclic Call-Chain Stack Bound -/

mutual
/-- Symbols directly called inside `tf`. -/
def flatCallees {rs : List Ty} : TFlat rs → List Sym
  | .let_ _ k => flatCallees k
  | .roAddr _ k => flatCallees k
  | .load _ _ k => flatCallees k
  | .store _ _ k => flatCallees k
  | .call g _ _ k _ => g :: flatCallees k
  | .callTable tbl _ _ _ k => tbl.targets ++ flatCallees k
  | .stackalloc _ _ _ body k => flatCallees body ++ flatCallees k
  | .jnz _ t e => flatCallees t ++ flatCallees e
  | .jump _ _ => []
  | .ret _ => []
  | .exit _ _ => []
  | .hlt => []
  | .group bodies k => blocksCallees bodies ++ flatCallees k

/-- Symbols directly called inside `bs`. -/
def blocksCallees {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → List Sym
  | _, .nil => []
  | _, .cons b bs => flatCallees b ++ blocksCallees bs
end

/-- Structural lookup of a `TFlatFn` by function name. -/
def findFlatFn : List TFlatFn → Sym → Option TFlatFn
  | [], _ => none
  | f :: rest, name => if f.name == name then some f else findFlatFn rest name

/-- Pure structural maximum of `val` over a list. -/
def listMaxBy {α : Type} (val : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => Nat.max (val x) (listMaxBy val xs)

/-- Static worst-case stack consumption (in bytes) across a list of direct callee names `gs`,
unfolding up to `fuel` call edges by pure structural recursion on `fuel`. -/
def calleesBound (fns : List TFlatFn) : Nat → List Sym → Nat
  | 0, _ => 0
  | fuel + 1, gs =>
    listMaxBy (fun g =>
      match findFlatFn fns g with
      | some callee => fnFrameBytes callee + calleesBound fns fuel (flatCallees callee.body)
      | none => 0) gs

/-- Static stack bound (in bytes) for a single function `f` in an acyclic module `fns`. -/
def fnStackBound (fns : List TFlatFn) (f : TFlatFn) : Nat :=
  fnFrameBytes f + calleesBound fns (fns.length + 1) (flatCallees f.body)

/-- Static stack bounds `(f.name, stackBoundBytes)` for every function in `fns`. -/
def moduleStackBounds (fns : List TFlatFn) : List (Sym × Nat) :=
  fns.map fun f => (f.name, fnStackBound fns f)

theorem listMaxBy_le {α : Type} {val : α → Nat} {xs : List α} {x : α} (hx : x ∈ xs) :
    val x ≤ listMaxBy val xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listMaxBy]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem listMaxBy_mod_16 {α : Type} {val : α → Nat} (h : ∀ x, val x % 16 = 0) :
    ∀ xs : List α, listMaxBy val xs % 16 = 0
  | [] => rfl
  | x :: xs => by
    simp only [listMaxBy, Nat.max_def]
    split
    · exact listMaxBy_mod_16 h xs
    · exact h x

theorem calleesBound_mod_16 (fns : List TFlatFn) :
    ∀ (fuel : Nat) (gs : List Sym), calleesBound fns fuel gs % 16 = 0
  | 0, _ => rfl
  | fuel + 1, gs => by
    apply listMaxBy_mod_16
    intro g
    cases findFlatFn fns g with
    | none => rfl
    | some callee =>
      dsimp only
      have h1 := fnFrameBytes_mod_16 callee
      have h2 := calleesBound_mod_16 fns fuel (flatCallees callee.body)
      omega

theorem fnStackBound_mod_16 (fns : List TFlatFn) (f : TFlatFn) :
    fnStackBound fns f % 16 = 0 := by
  unfold fnStackBound
  have h1 := fnFrameBytes_mod_16 f
  have h2 := calleesBound_mod_16 fns (fns.length + 1) (flatCallees f.body)
  omega

theorem fnFrameBytes_le_fnStackBound (fns : List TFlatFn) (f : TFlatFn) :
    fnFrameBytes f ≤ fnStackBound fns f :=
  Nat.le_add_right _ _

theorem listMaxBy_congr {α : Type} {f g : α → Nat} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : listMaxBy f xs = listMaxBy g xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [listMaxBy]
    rw [h y (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem findFlatFn_of_append_nodup {pre post : List TFlatFn} {f : TFlatFn}
    (hnd : ((pre ++ f :: post).map TFlatFn.name).Nodup) :
    findFlatFn (pre ++ f :: post) f.name = some f := by
  induction pre with
  | nil => simp [findFlatFn]
  | cons g rest ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons, List.mem_map,
      not_exists, not_and] at hnd
    have hne : (g.name == f.name) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      exact hnd.1 f (by simp) heq.symm
    simp only [List.cons_append, findFlatFn, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hnd.2

/-! ## 3. Explicit Whitelist & Closure Check -/

/-- Check that an operand has a legal RV32 type and (if an immediate) fits in a canonical
32-bit word (rejecting `i64` immediates `≥ 2^32`). -/
def checkRv32Arg (t : Ty) : Arg K t → Bool
  | .var _ => rv32LegalTy t
  | .imm c => rv32LegalTy t && (rv32ValToWord t c).isSome

/-- Pointwise `checkRv32Arg` over an operand tuple `Tup (Arg K) ts`. -/
def checkRv32Args : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | t :: _, (a, as) => checkRv32Arg t a && checkRv32Args as

mutual
/-- Explicit RV32IM whitelist and call-signature checker for `TFlat rs`. -/
def checkTFlat (allowed : List SigEntry) {rs : List Ty} : TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    rv32SupportedOp op.code &&
    (ts.length == 1) &&
    ts.all rv32LegalTy &&
    checkRv32Args op.args &&
    checkTFlat allowed k
  | .load t a k =>
    rv32LoadLegalTy t &&
    checkRv32Arg i64 a &&
    checkTFlat allowed k
  | .store (t := t) v a k =>
    rv32StoreLegalTy t &&
    checkRv32Arg t v &&
    checkRv32Arg i64 a &&
    checkTFlat allowed k
  | .call g (as := as) bs args k _ =>
    decide (as.length ≤ 8) &&
    decide (bs.length ≤ 8) &&
    as.all rv32LegalTy &&
    bs.all rv32LegalTy &&
    allowed.any (SigEntry.beq (g, as, bs)) &&
    checkRv32Args args &&
    checkTFlat allowed k
  | .callTable .. => false
  | .roAddr .. => false
  | .stackalloc .. => false
  | .jnz c t e =>
    checkRv32Arg .bool c &&
    checkTFlat allowed t &&
    checkTFlat allowed e
  | .jump (ts := ts) _ args =>
    ts.all rv32LegalTy &&
    checkRv32Args args
  | .ret vs =>
    checkRv32Args vs
  | .exit _ _ => false
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (fun ts => ts.all rv32LegalTy) &&
    checkTBlocks allowed bodies &&
    checkTFlat allowed k

/-- Explicit RV32IM whitelist and call-signature checker for `TBlocks rs sig`. -/
def checkTBlocks (allowed : List SigEntry) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => checkTFlat allowed b && checkTBlocks allowed bs
end

/-- Complete RV32IM whitelist + `TFlat.wfCheck` check for a single function `f` against
allowed internal callee signatures `allowed`. -/
def checkTFlatFn (allowed : List SigEntry) (f : TFlatFn) : Bool :=
  f.as.all rv32LegalTy &&
  f.rs.all rv32LegalTy &&
  decide (f.as.length ≤ 8) &&
  decide (f.rs.length ≤ 8) &&
  f.wfCheck &&
  checkTFlat allowed f.body

/-- Structural prefix check on lists. -/
def listIsPrefixOf {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => (a == b) && listIsPrefixOf as bs

/-- True iff function name `name` cannot collide with any internal block label
`pfx ++ "_L" ++ Nat.repr id`. -/
def noInternalCollision (pfx name : Sym) : Bool :=
  !listIsPrefixOf (pfx ++ "_L").toList name.toList

/-- Acyclic callees-first check across a module function list `rest`, accumulating already
defined internal signatures in `allowed`. -/
def checkTFlatFnsAcyclic : List SigEntry → List TFlatFn → Bool
  | _, [] => true
  | allowed, f :: rest =>
    checkTFlatFn allowed f &&
    checkTFlatFnsAcyclic (allowed ++ [(f.name, f.as, f.rs)]) rest

/-- Full RV32IM whitelist, internal call-closure, acyclicity, and label-collision check
for a `List TFlatFn` module. -/
def checkTFlatModule (fns : List TFlatFn) : Bool :=
  listNodup (fns.map TFlatFn.name) &&
  (fns.all fun f1 => fns.all fun f2 => noInternalCollision f1.name f2.name) &&
  checkTFlatFnsAcyclic [] fns

/-! ## 4. Direct Slot-Backed Lowering -/

/-- Map de Bruijn index `idx` at current SSA depth `nv` to its 0-based stack slot `nv - 1 - idx`. -/
def slotOfDepth (nv idx : Nat) : Nat :=
  nv - 1 - idx

/-- Canonical unique internal block label for function `fnName` and monotonic counter `id`. -/
def mkBlockLabel (fnName : Sym) (id : Nat) : Label :=
  fnName ++ "_L" ++ Nat.repr id

/-- Contiguous list of `n` slot indices `[start, start + 1, ..., start + n - 1]`. -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

/-- Store the first `n` registers from `regs` into contiguous stack slots `[slot, slot + n)`.
Returns `none` if `regs.length < n`. -/
def emitStoreRegsToSlots : List Reg → Nat → Nat → Option (List Directive)
  | _, _, 0 => some []
  | r :: rs, slot, n + 1 =>
    (emitStoreRegsToSlots rs (slot + 1) n).map fun rest =>
      emitStoreSlot r slot ++ rest
  | [], _, _ + 1 => none

/-- Load a typed operand tuple `args` into consecutive registers from `regs`.
Returns `none` if `regs` is too short or any operand fails `emitLoadArg`. -/
def emitLoadArgsToRegs (slotOf : Nat → Nat) :
    List Reg → {ts : List Ty} → Tup (Arg K) ts → Option (List Directive)
  | _, [], () => some []
  | r :: rs, t :: _, (a, as) =>
    match emitLoadArg r t a slotOf, emitLoadArgsToRegs slotOf rs as with
    | some codeA, some codeRest => some (codeA ++ codeRest)
    | _, _ => none
  | [], _ :: _, _ => none

/-- Phase 1 of parallel jump-argument transfer: evaluate each operand in `args` via `emitLoadArg`
into `.t0` and store it to temp slot `tmpSlot, tmpSlot + 1, ...`. -/
def emitArgsToTmp (slotOf : Nat → Nat) :
    {ts : List Ty} → Tup (Arg K) ts → Nat → Option (List Directive)
  | [], (), _ => some []
  | t :: _, (a, as), tmpSlot =>
    match emitLoadArg .t0 t a slotOf, emitArgsToTmp slotOf as (tmpSlot + 1) with
    | some codeA, some codeRest =>
      some (codeA ++ emitStoreSlot .t0 tmpSlot ++ codeRest)
    | _, _ => none

/-- Build `n` destination-slot pairs `(0, dstBase + i)` for `emitCopyFromTmp`. -/
def dstSlotPairs (dstBase : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (0, dstBase) :: dstSlotPairs (dstBase + 1) n

/-- Two-phase parallel transfer of `args` into contiguous destination slots
`[dstBase, dstBase + ts.length)` via disjoint scratch slots `[tmpBase, tmpBase + ts.length)`,
reusing `emitCopyFromTmp` for Phase 2. -/
def emitParallelArgMoves {ts : List Ty} (args : Tup (Arg K) ts) (slotOf : Nat → Nat)
    (dstBase tmpBase : Nat) : Option (List Directive) :=
  (emitArgsToTmp slotOf args tmpBase).map fun phase1 =>
    phase1 ++ emitCopyFromTmp (dstSlotPairs dstBase ts.length) tmpBase

/-- Allocate `n` consecutive block label entries `(mkBlockLabel fnName (nextLbl + i), dstBase)`. -/
def allocBlockLabels (fnName : Sym) (dstBase : Nat) : Nat → Nat → List (Label × Nat)
  | _, 0 => []
  | nextLbl, n + 1 =>
    (mkBlockLabel fnName nextLbl, dstBase) :: allocBlockLabels fnName dstBase (nextLbl + 1) n

mutual
/-- Lower a `TFlat rs` expression into a `Kraken.RISCV.Program` while threading a monotonic
label counter `nextLbl`.
* `fnName`: enclosing function name for unique label generation.
* `tmpBase`: base index of parallel-move temp slots (`fnVarSlots f`).
* `numSlots`: saved-`ra` slot index (`fnNumSlots f`).
* `fb`: 16-byte aligned frame size in bytes (`fnFrameBytes f`).
* `nv`: current live SSA variable depth.
* `lblStack`: de Bruijn stack of `(blockLabel, dstBase)` entries matching `TFlat`'s `Δ`. -/
def compileTFlat (fnName : Sym) (tmpBase numSlots fb : Nat) {rs : List Ty} :
    TFlat rs → Nat → List (Label × Nat) → Nat → Option (Program × Nat)
  | .let_ (ts := ts) op k, nv, lblStack, nextLbl =>
    match emitOp op.code op.args (rangeFrom nv ts.length) (slotOfDepth nv),
          compileTFlat fnName tmpBase numSlots fb k (nv + ts.length) lblStack nextLbl with
    | some codeOp, some (codeK, nextLbl') => some (codeOp ++ codeK, nextLbl')
    | _, _ => none
  | .load t a k, nv, lblStack, nextLbl =>
    match emitLoadHeap t a nv (slotOfDepth nv),
          compileTFlat fnName tmpBase numSlots fb k (nv + 1) lblStack nextLbl with
    | some codeLoad, some (codeK, nextLbl') => some (codeLoad ++ codeK, nextLbl')
    | _, _ => none
  | .store (t := t) v a k, nv, lblStack, nextLbl =>
    match emitStoreHeap t v a (slotOfDepth nv),
          compileTFlat fnName tmpBase numSlots fb k nv lblStack nextLbl with
    | some codeStore, some (codeK, nextLbl') => some (codeStore ++ codeK, nextLbl')
    | _, _ => none
  | .call g bs args k _, nv, lblStack, nextLbl =>
    match emitLoadArgsToRegs (slotOfDepth nv) argRegs args,
          emitStoreRegsToSlots retRegs nv bs.length,
          compileTFlat fnName tmpBase numSlots fb k (nv + bs.length) lblStack nextLbl with
    | some codeArgs, some codeRets, some (codeK, nextLbl') =>
      some (codeArgs ++ [.instr ⟨.JAL .ra (.label g)⟩] ++ codeRets ++ codeK, nextLbl')
    | _, _, _ => none
  | .callTable .., _, _, _ => none
  | .roAddr .., _, _, _ => none
  | .stackalloc .., _, _, _ => none
  | .jnz c t e, nv, lblStack, nextLbl =>
    let lblT := mkBlockLabel fnName nextLbl
    match emitLoadArg .t0 .bool c (slotOfDepth nv),
          compileTFlat fnName tmpBase numSlots fb e nv lblStack (nextLbl + 1) with
    | some codeC, some (codeE, nextLbl1) =>
      match compileTFlat fnName tmpBase numSlots fb t nv lblStack nextLbl1 with
      | some (codeT, nextLbl2) =>
        some (codeC ++ [.instr ⟨.BNE .t0 .x0 (.label lblT)⟩] ++ codeE ++ [.label lblT] ++ codeT,
              nextLbl2)
      | none => none
    | _, _ => none
  | .jump j args, nv, lblStack, nextLbl =>
    match listGet? lblStack j with
    | some (lbl, dstBase) =>
      (emitParallelArgMoves args (slotOfDepth nv) dstBase tmpBase).map fun codeMoves =>
        (codeMoves ++ [.instr ⟨.JAL .x0 (.label lbl)⟩], nextLbl)
    | none => none
  | .ret vs, nv, _, nextLbl =>
    (emitLoadArgsToRegs (slotOfDepth nv) retRegs vs).map fun codeRets =>
      (codeRets ++
       emitLoadSlot .ra numSlots ++
       emitAddSpImm .sp .sp (fb : Int) ++
       [.instr ⟨.JALR .x0 .ra (.int64 0)⟩],
       nextLbl)
  | .exit _ _, _, _, _ => none
  | .hlt, _, _, nextLbl =>
    some ([.instr ⟨.EBREAK⟩], nextLbl)
  | .group (sig := sig) bodies k, nv, lblStack, nextLbl =>
    let newEntries := allocBlockLabels fnName nv nextLbl sig.length
    let lblStack' := pushTypes newEntries lblStack
    let nextLbl1 := nextLbl + sig.length
    match compileTFlat fnName tmpBase numSlots fb k nv lblStack' nextLbl1 with
    | some (codeK, nextLbl2) =>
      match compileTBlocks fnName tmpBase numSlots fb bodies nv lblStack' newEntries nextLbl2 with
      | some (codeBodies, nextLbl3) => some (codeK ++ codeBodies, nextLbl3)
      | none => none
    | none => none

/-- Lower `TBlocks rs sig`, emitting `.label lbl :: codeB` for each block body in order. -/
def compileTBlocks (fnName : Sym) (tmpBase numSlots fb : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → List (Label × Nat) →
    List (Label × Nat) → Nat → Option (Program × Nat)
  | _, .nil, _, _, [], nextLbl => some ([], nextLbl)
  | _, .cons (ts := ts) b bs, nv, lblStack, (lbl, _) :: restLbls, nextLbl =>
    match compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | some (codeB, nextLbl1) =>
      match compileTBlocks fnName tmpBase numSlots fb bs nv lblStack restLbls nextLbl1 with
      | some (codeBs, nextLbl2) =>
        some (.label lbl :: (codeB ++ codeBs), nextLbl2)
      | none => none
    | none => none
  | _, _, _, _, _, _ => none
end

/-- Compile a single `TFlatFn` into its RV32IM `Kraken.RISCV.Program` body (prologue + lowered
body, without the leading `.label f.name` directive). -/
def compileTFlatFn (f : TFlatFn) : Option Program :=
  let tmpBase := fnVarSlots f
  let numSlots := fnNumSlots f
  let fb := fnFrameBytes f
  match emitStoreRegsToSlots argRegs 0 f.as.length,
        compileTFlat f.name tmpBase numSlots fb f.body f.as.length [] 0 with
  | some storeArgs, some (codeBody, _) =>
    some (emitAddSpImm .sp .sp (-(fb : Int)) ++
          emitStoreSlot .ra numSlots ++
          storeArgs ++
          codeBody)
  | _, _ => none

/-- Compile an entire `List TFlatFn` module into a single `Kraken.RISCV.Program`, prefixing
each function body with `.label f.name`. -/
def compileTFlatModule : List TFlatFn → Option Program
  | [] => some []
  | f :: rest =>
    match compileTFlatFn f, compileTFlatModule rest with
    | some codeF, some codeRest => some (.label f.name :: (codeF ++ codeRest))
    | _, _ => none

/-! ## 5. RV32IM Instruction Hygiene (`all_instrs_rv32im`, `SW`-Only Stores) -/

/-- True iff `op` is a valid base RV32IM instruction (excluding RV64-only ops, `FENCE_I`,
and shift immediates `≥ 32`). -/
def isRv32imOp : Operation → Bool
  | .LUI _ _ | .AUIPC _ _
  | .JAL _ _ | .JALR _ _ _
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _
  | .SB _ _ | .SH _ _ | .SW _ _
  | .ADDI _ _ _ | .SLTI _ _ _ | .SLTIU _ _ _ | .XORI _ _ _ | .ORI _ _ _ | .ANDI _ _ _
  | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _ | .AND _ _ _
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _
  | .DIV _ _ _ | .DIVU _ _ _ | .REM _ _ _ | .REMU _ _ _
  | .FENCE _ _ | .ECALL | .EBREAK => true
  | .SLLI _ _ shamt | .SRLI _ _ shamt | .SRAI _ _ shamt => decide (shamt < 32)
  | _ => false

/-- True iff `d` is a label or a valid RV32IM instruction directive (no `.byteArray`/`.word`). -/
def isRv32imDirective : Directive → Bool
  | .instr ins => isRv32imOp ins.op
  | .label _ => true
  | .byteArray _ | .word _ _ => false

/-- True iff `op` is NOT a sub-word or 64-bit store (`SB`, `SH`, `SD` excluded; `SW` allowed). -/
def isWordOnlyStoreOp : Operation → Bool
  | .SB _ _ | .SH _ _ | .SD _ _ => false
  | _ => true

/-- True iff `d` is a label or an instruction with no sub-word stores (`SB`/`SH`/`SD`). -/
def isWordOnlyStoreDirective : Directive → Bool
  | .instr ins => isWordOnlyStoreOp ins.op
  | .label _ => true
  | .byteArray _ | .word _ _ => false

/-- Straight-line instruction sequence: only RV32IM instructions, no labels, no sub-word stores,
and zero `usedLabels`. -/
def IsStraightRv32im (ds : List Directive) : Prop :=
  (∀ d ∈ ds, isRv32imDirective d = true ∧ isWordOnlyStoreDirective d = true) ∧
  Kraken.Program.labels ds = [] ∧
  Program.usedLabels ds = []

private theorem isStraightRv32im_nil : IsStraightRv32im [] := by
  simp [IsStraightRv32im, Kraken.Program.labels, Program.usedLabels]

private theorem isStraightRv32im_append {a b : List Directive}
    (ha : IsStraightRv32im a) (hb : IsStraightRv32im b) : IsStraightRv32im (a ++ b) := by
  refine ⟨fun d hd => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hd with h | h
    · exact ha.1 d h
    · exact hb.1 d h
  · simp [Kraken.Program.labels, List.filterMap_append,
      show List.filterMap _ a = [] from ha.2.1, show List.filterMap _ b = [] from hb.2.1]
  · simp [Program.usedLabels, List.flatMap_append,
      show a.flatMap Directive.usedLabels = [] from ha.2.2,
      show b.flatMap Directive.usedLabels = [] from hb.2.2]

private theorem isStraightRv32im_emitLi32 (rd : Reg) (v : BitVec 32) :
    IsStraightRv32im (emitLi32 rd v) := by
  unfold emitLi32
  split <;>
    simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, ConstExpr.usedLabels]

theorem isStraightRv32im_emitAddSpImm (rd base : Reg) (off : Int) :
    IsStraightRv32im (emitAddSpImm rd base off) := by
  unfold emitAddSpImm
  split
  · simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, ConstExpr.usedLabels]
  · apply isStraightRv32im_append (isStraightRv32im_emitLi32 _ _)
    simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels]

theorem isStraightRv32im_emitLoadSlot (rd : Reg) (slotIdx : Nat) :
    IsStraightRv32im (emitLoadSlot rd slotIdx) := by
  unfold emitLoadSlot
  dsimp only
  split
  · simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]
  · apply isStraightRv32im_append (isStraightRv32im_emitLi32 _ _)
    simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]

theorem isStraightRv32im_emitStoreSlot (rs : Reg) (slotIdx : Nat) :
    IsStraightRv32im (emitStoreSlot rs slotIdx) := by
  unfold emitStoreSlot
  dsimp only
  split
  · simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]
  · apply isStraightRv32im_append (isStraightRv32im_emitLi32 _ _)
    simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]

theorem isStraightRv32im_emitLoadArg {rd : Reg} {t : Ty} {a : Arg K t}
    {slotOf : Nat → Nat} {ds : List Directive}
    (h : emitLoadArg rd t a slotOf = some ds) : IsStraightRv32im ds := by
  unfold emitLoadArg at h
  split at h
  · cases h
  · cases a with
    | var idx =>
      simp only [Option.some.injEq] at h
      subst h
      exact isStraightRv32im_emitLoadSlot rd (slotOf idx)
    | imm c =>
      cases hw : rv32ValToWord t c with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.map_some, Option.some.injEq] at h
        subst h
        exact isStraightRv32im_emitLi32 rd w

private theorem isStraightRv32im_emitMaskWidth (rd : Reg) (n : Nat) :
    IsStraightRv32im (emitMaskWidth rd n) := by
  unfold emitMaskWidth
  split <;>
    simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, ConstExpr.usedLabels]

private theorem isStraightRv32im_emitSextFrom (rd : Reg) (n : Nat) :
    IsStraightRv32im (emitSextFrom rd n) := by
  unfold emitSextFrom
  split <;>
    simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels]

private theorem isStraightRv32im_emitMaskShiftAmt (n : Nat) :
    IsStraightRv32im (emitMaskShiftAmt n) := by
  unfold emitMaskShiftAmt
  split <;>
    simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
      isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels, ConstExpr.usedLabels]

private theorem isStraightRv32im_emitCmp (o : CmpOp) (n : Nat) :
    IsStraightRv32im (emitCmp o n) := by
  cases o <;> simp only [emitCmp]
  all_goals
    repeat (apply isStraightRv32im_append)
    all_goals first
      | exact isStraightRv32im_emitSextFrom _ _
      | simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
          isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
          Instr.usedLabels, Operation.usedLabels, ConstExpr.usedLabels]

private theorem isStraightRv32im_emitBinOp {t : Ty} {a b : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat} {ds : List Directive}
    (hbody : IsStraightRv32im body)
    (h : emitBinOp t a b body dstSlot slotOf = some ds) : IsStraightRv32im ds := by
  unfold emitBinOp at h
  cases h0 : emitLoadArg .t0 t a slotOf with
  | none => simp [h0] at h
  | some c0 =>
    cases h1 : emitLoadArg .t1 t b slotOf with
    | none => simp [h0, h1] at h
    | some c1 =>
      simp only [h0, h1, Option.some.injEq] at h
      subst h
      exact isStraightRv32im_append
        (isStraightRv32im_append
          (isStraightRv32im_append (isStraightRv32im_emitLoadArg h0)
            (isStraightRv32im_emitLoadArg h1)) hbody)
        (isStraightRv32im_emitStoreSlot .t0 dstSlot)

private theorem isStraightRv32im_emitUnOp {t : Ty} {a : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat} {ds : List Directive}
    (hbody : IsStraightRv32im body)
    (h : emitUnOp t a body dstSlot slotOf = some ds) : IsStraightRv32im ds := by
  unfold emitUnOp at h
  cases h0 : emitLoadArg .t0 t a slotOf with
  | none => simp [h0] at h
  | some c0 =>
    simp only [h0, Option.some.injEq] at h
    subst h
    exact isStraightRv32im_append
      (isStraightRv32im_append (isStraightRv32im_emitLoadArg h0) hbody)
      (isStraightRv32im_emitStoreSlot .t0 dstSlot)

theorem isStraightRv32im_emitOp {sig rs : List Ty} {code : OpCode sig rs}
    {args : Tup (Arg K) sig} {dstSlots : List Nat} {slotOf : Nat → Nat} {ds : List Directive}
    (h : emitOp code args dstSlots slotOf = some ds) : IsStraightRv32im ds := by
  cases dstSlots with
  | nil => cases h
  | cons dstSlot rest =>
    cases rest with
    | cons _ _ => cases h
    | nil =>
      cases code with
      | copy t =>
        rcases args with ⟨a, ⟨⟩⟩
        exact isStraightRv32im_emitUnOp isStraightRv32im_nil h
      | add t | sub t | mul t | and t | or t | xor t | shl t | lshr t | ashr t =>
        rcases args with ⟨a, b, ⟨⟩⟩
        cases t with
        | bool =>
          first
            | cases h
            | (apply isStraightRv32im_emitBinOp _ h
               simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
                 isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels,
                 Directive.usedLabels, Instr.usedLabels, Operation.usedLabels])
        | bits n =>
          match n with
          | 8 | 16 | 32 =>
            apply isStraightRv32im_emitBinOp _ h
            repeat apply isStraightRv32im_append
            all_goals first
              | exact isStraightRv32im_emitMaskWidth _ _
              | exact isStraightRv32im_emitSextFrom _ _
              | exact isStraightRv32im_emitMaskShiftAmt _
              | simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
                  isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels,
                  Directive.usedLabels, Instr.usedLabels, Operation.usedLabels]
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | float _ | pair _ _ => cases h
      | neg t | not t =>
        rcases args with ⟨a, ⟨⟩⟩
        cases t with
        | bool =>
          first
            | cases h
            | (apply isStraightRv32im_emitUnOp _ h
               simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
                 isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels,
                 Directive.usedLabels, Instr.usedLabels, Operation.usedLabels,
                 ConstExpr.usedLabels])
        | bits n =>
          match n with
          | 8 | 16 | 32 =>
            apply isStraightRv32im_emitUnOp _ h
            repeat apply isStraightRv32im_append
            all_goals first
              | exact isStraightRv32im_emitMaskWidth _ _
              | simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
                  isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels,
                  Directive.usedLabels, Instr.usedLabels, Operation.usedLabels,
                  ConstExpr.usedLabels]
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | float _ | pair _ _ => cases h
      | udiv n | sdiv n | urem n | srem n =>
        rcases args with ⟨a, b, ⟨⟩⟩
        match n with
        | 8 | 16 | 32 =>
          apply isStraightRv32im_emitBinOp _ h
          repeat apply isStraightRv32im_append
          all_goals first
            | exact isStraightRv32im_emitMaskWidth _ _
            | exact isStraightRv32im_emitSextFrom _ _
            | simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
                isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels,
                Directive.usedLabels, Instr.usedLabels, Operation.usedLabels]
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
        | _ + 33 => cases h
      | cmp o t m hm =>
        rcases args with ⟨a, b, ⟨⟩⟩
        cases t with
        | bits n =>
          match n with
          | 8 => exact isStraightRv32im_emitBinOp (isStraightRv32im_emitCmp o 8) h
          | 16 => exact isStraightRv32im_emitBinOp (isStraightRv32im_emitCmp o 16) h
          | 32 => exact isStraightRv32im_emitBinOp (isStraightRv32im_emitCmp o 32) h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | bool | float _ | pair _ _ => cases h
      | select t =>
        rcases args with ⟨c, a, b, ⟨⟩⟩
        unfold emitOp at h
        cases h0 : emitLoadArg .t0 .bool c slotOf with
        | none => simp [h0] at h
        | some c0 =>
          cases h1 : emitLoadArg .t1 t a slotOf with
          | none => simp [h0, h1] at h
          | some c1 =>
            cases h2 : emitLoadArg .t2 t b slotOf with
            | none => simp [h0, h1, h2] at h
            | some c2 =>
              simp only [h0, h1, h2, Option.some.injEq] at h
              subst h
              refine isStraightRv32im_append
                (isStraightRv32im_append
                  (isStraightRv32im_append
                    (isStraightRv32im_append (isStraightRv32im_emitLoadArg h0)
                      (isStraightRv32im_emitLoadArg h1))
                    (isStraightRv32im_emitLoadArg h2)) ?_)
                (isStraightRv32im_emitStoreSlot .t0 dstSlot)
              simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
                isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels,
                Directive.usedLabels, Instr.usedLabels, Operation.usedLabels]
      | ofBool n =>
        rcases args with ⟨c, ⟨⟩⟩
        match n with
        | 8 | 16 | 32 => exact isStraightRv32im_emitUnOp isStraightRv32im_nil h
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
        | _ + 33 => cases h
      | zext m n =>
        rcases args with ⟨a, ⟨⟩⟩
        match m with
        | 8 =>
          match n with
          | 16 | 32 | 64 => exact isStraightRv32im_emitUnOp isStraightRv32im_nil h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
          | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
          | _ + 65 => cases h
        | 16 =>
          match n with
          | 32 | 64 => exact isStraightRv32im_emitUnOp isStraightRv32im_nil h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
          | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
          | _ + 65 => cases h
        | 32 =>
          match n with
          | 64 => exact isStraightRv32im_emitUnOp isStraightRv32im_nil h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
          | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
          | _ + 65 => cases h
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
        | _ + 33 => cases h
      | sext m n =>
        rcases args with ⟨a, ⟨⟩⟩
        match m with
        | 8 =>
          match n with
          | 16 =>
            exact isStraightRv32im_emitUnOp
              (isStraightRv32im_append (isStraightRv32im_emitSextFrom .t0 8)
                (isStraightRv32im_emitMaskWidth .t0 16)) h
          | 32 => exact isStraightRv32im_emitUnOp (isStraightRv32im_emitSextFrom .t0 8) h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | 16 =>
          match n with
          | 32 => exact isStraightRv32im_emitUnOp (isStraightRv32im_emitSextFrom .t0 16) h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | _ + 17 => cases h
      | trunc m n =>
        rcases args with ⟨a, ⟨⟩⟩
        match m with
        | 64 =>
          match n with
          | 32 => exact isStraightRv32im_emitUnOp isStraightRv32im_nil h
          | 16 => exact isStraightRv32im_emitUnOp (isStraightRv32im_emitMaskWidth .t0 16) h
          | 8 => exact isStraightRv32im_emitUnOp (isStraightRv32im_emitMaskWidth .t0 8) h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | 32 =>
          match n with
          | 16 => exact isStraightRv32im_emitUnOp (isStraightRv32im_emitMaskWidth .t0 16) h
          | 8 => exact isStraightRv32im_emitUnOp (isStraightRv32im_emitMaskWidth .t0 8) h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | _ + 17 => cases h
        | 16 =>
          match n with
          | 8 => exact isStraightRv32im_emitUnOp (isStraightRv32im_emitMaskWidth .t0 8) h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 9 => cases h
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
        | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
        | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
        | _ + 65 => cases h
      | _ => cases h

theorem isStraightRv32im_emitLoadHeap {t : Ty} {addrArg : Arg K i64} {dstSlot : Nat}
    {slotOf : Nat → Nat} {ds : List Directive}
    (h : emitLoadHeap t addrArg dstSlot slotOf = some ds) : IsStraightRv32im ds := by
  unfold emitLoadHeap at h
  split at h
  all_goals first
    | exact (by cases h)
    | (cases hc : emitLoadArg .t0 i64 addrArg slotOf with
       | none => simp [hc] at h
       | some cAddr =>
         simp only [hc, Option.map_some, Option.some.injEq] at h
         subst h
         refine isStraightRv32im_append
           (isStraightRv32im_append (isStraightRv32im_emitLoadArg hc) ?_)
           (isStraightRv32im_emitStoreSlot .t0 dstSlot)
         simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
           isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
           Instr.usedLabels, Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels])

theorem isStraightRv32im_emitStoreHeap {t : Ty} {v : Arg K t} {a : Arg K i64}
    {slotOf : Nat → Nat} {ds : List Directive}
    (h : emitStoreHeap t v a slotOf = some ds) : IsStraightRv32im ds := by
  cases t with
  | bits n =>
    match n with
    | 32 =>
      unfold emitStoreHeap at h
      cases h0 : emitLoadArg .t0 i64 a slotOf with
      | none => simp [h0] at h
      | some cAddr =>
        cases h1 : emitLoadArg .t1 (.bits 32) v slotOf with
        | none => simp [h0, h1] at h
        | some cVal =>
          simp only [h0, h1, Option.some.injEq] at h
          subst h
          refine isStraightRv32im_append
            (isStraightRv32im_append (isStraightRv32im_emitLoadArg h0)
              (isStraightRv32im_emitLoadArg h1)) ?_
          simp [IsStraightRv32im, isRv32imDirective, isRv32imOp, isWordOnlyStoreDirective,
            isWordOnlyStoreOp, Kraken.Program.labels, Program.usedLabels, Directive.usedLabels,
            Instr.usedLabels, Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | _ + 33 => cases h
  | bool | float _ | pair _ _ => cases h

theorem isStraightRv32im_emitStoreRegsToSlots :
    ∀ {regs : List Reg} {slot n : Nat} {ds : List Directive},
      emitStoreRegsToSlots regs slot n = some ds → IsStraightRv32im ds
  | _, _, 0, _, h => by
    simp only [emitStoreRegsToSlots, Option.some.injEq] at h
    subst h; exact isStraightRv32im_nil
  | [], _, _ + 1, _, h => by cases h
  | r :: rs, slot, n + 1, ds, h => by
    simp only [emitStoreRegsToSlots] at h
    cases hr : emitStoreRegsToSlots rs (slot + 1) n with
    | none => simp [hr] at h
    | some rest =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      exact isStraightRv32im_append (isStraightRv32im_emitStoreSlot r slot)
        (isStraightRv32im_emitStoreRegsToSlots hr)

theorem isStraightRv32im_emitLoadArgsToRegs {slotOf : Nat → Nat} :
    ∀ {regs : List Reg} {ts : List Ty} {args : Tup (Arg K) ts} {ds : List Directive},
      emitLoadArgsToRegs slotOf regs args = some ds → IsStraightRv32im ds
  | _, [], (), _, h => by
    simp only [emitLoadArgsToRegs, Option.some.injEq] at h
    subst h; exact isStraightRv32im_nil
  | [], _ :: _, _, _, h => by cases h
  | r :: rs, t :: _, (a, as), ds, h => by
    simp only [emitLoadArgsToRegs] at h
    cases ha : emitLoadArg r t a slotOf with
    | none => simp [ha] at h
    | some cA =>
      cases hrest : emitLoadArgsToRegs slotOf rs as with
      | none => simp [ha, hrest] at h
      | some cRest =>
        simp only [ha, hrest, Option.some.injEq] at h
        subst h
        exact isStraightRv32im_append (isStraightRv32im_emitLoadArg ha)
          (isStraightRv32im_emitLoadArgsToRegs hrest)

private theorem isStraightRv32im_emitArgsToTmp {slotOf : Nat → Nat} :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {tmpSlot : Nat} {ds : List Directive},
      emitArgsToTmp slotOf args tmpSlot = some ds → IsStraightRv32im ds
  | [], (), _, _, h => by
    simp only [emitArgsToTmp, Option.some.injEq] at h
    subst h; exact isStraightRv32im_nil
  | t :: _, (a, as), tmpSlot, ds, h => by
    simp only [emitArgsToTmp] at h
    cases ha : emitLoadArg .t0 t a slotOf with
    | none => simp [ha] at h
    | some cA =>
      cases hrest : emitArgsToTmp slotOf as (tmpSlot + 1) with
      | none => simp [ha, hrest] at h
      | some cRest =>
        simp only [ha, hrest, Option.some.injEq] at h
        subst h
        exact isStraightRv32im_append
          (isStraightRv32im_append (isStraightRv32im_emitLoadArg ha)
            (isStraightRv32im_emitStoreSlot .t0 tmpSlot))
          (isStraightRv32im_emitArgsToTmp hrest)

private theorem isStraightRv32im_emitCopyFromTmp :
    ∀ (pairs : List (Nat × Nat)) (tmpSlot : Nat),
      IsStraightRv32im (emitCopyFromTmp pairs tmpSlot)
  | [], _ => isStraightRv32im_nil
  | (_, dst) :: rest, tmpSlot =>
    isStraightRv32im_append
      (isStraightRv32im_append (isStraightRv32im_emitLoadSlot .t0 tmpSlot)
        (isStraightRv32im_emitStoreSlot .t0 dst))
      (isStraightRv32im_emitCopyFromTmp rest (tmpSlot + 1))

theorem isStraightRv32im_emitParallelArgMoves {ts : List Ty} {args : Tup (Arg K) ts}
    {slotOf : Nat → Nat} {dstBase tmpBase : Nat} {ds : List Directive}
    (h : emitParallelArgMoves args slotOf dstBase tmpBase = some ds) : IsStraightRv32im ds := by
  unfold emitParallelArgMoves at h
  cases hp : emitArgsToTmp slotOf args tmpBase with
  | none => simp [hp] at h
  | some p1 =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    exact isStraightRv32im_append (isStraightRv32im_emitArgsToTmp hp)
      (isStraightRv32im_emitCopyFromTmp _ _)

mutual
private theorem compileTFlat_instrs_ok {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ (tf : TFlat rs) (nv : Nat) (lblStack : List (Label × Nat)) (nextLbl : Nat)
      {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf nv lblStack nextLbl = some (prog, nextLbl') →
      ∀ d ∈ prog, isRv32imDirective d = true ∧ isWordOnlyStoreDirective d = true
  | .let_ (ts := ts) op k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hop : emitOp op.code op.args (rangeFrom nv ts.length) (slotOfDepth nv) with
    | none => simp [hop] at h
    | some cOp =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + ts.length) lblStack nextLbl with
      | none => simp [hop, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hop, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (isStraightRv32im_emitOp hop).1 d h1
        · exact compileTFlat_instrs_ok k (nv + ts.length) lblStack nextLbl hk d h2
  | .load t a k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hl : emitLoadHeap t a nv (slotOfDepth nv) with
    | none => simp [hl] at h
    | some cL =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + 1) lblStack nextLbl with
      | none => simp [hl, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hl, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (isStraightRv32im_emitLoadHeap hl).1 d h1
        · exact compileTFlat_instrs_ok k (nv + 1) lblStack nextLbl hk d h2
  | .store v a k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hs : emitStoreHeap _ v a (slotOfDepth nv) with
    | none => simp [hs] at h
    | some cS =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k nv lblStack nextLbl with
      | none => simp [hs, hk] at h
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hs, hk, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (isStraightRv32im_emitStoreHeap hs).1 d h1
        · exact compileTFlat_instrs_ok k nv lblStack nextLbl hk d h2
  | .call g bs args k _, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases ha : emitLoadArgsToRegs (slotOfDepth nv) argRegs args with
    | none => simp [ha] at h
    | some cA =>
      cases hr : emitStoreRegsToSlots retRegs nv bs.length with
      | none => simp [ha, hr] at h
      | some cR =>
        cases hk : compileTFlat fnName tmpBase numSlots fb k (nv + bs.length) lblStack nextLbl with
        | none => simp [ha, hr, hk] at h
        | some res =>
          rcases res with ⟨cK, nl'⟩
          simp only [ha, hr, hk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          intro d hd
          simp only [List.mem_append, List.mem_singleton] at hd
          rcases hd with ((h1 | rfl) | h2) | h3
          · exact (isStraightRv32im_emitLoadArgsToRegs ha).1 d h1
          · exact ⟨rfl, rfl⟩
          · exact (isStraightRv32im_emitStoreRegsToSlots hr).1 d h2
          · exact compileTFlat_instrs_ok k (nv + bs.length) lblStack nextLbl hk d h3
  | .callTable .., _, _, _, _, _, h => by cases h
  | .roAddr .., _, _, _, _, _, h => by cases h
  | .stackalloc .., _, _, _, _, _, h => by cases h
  | .jnz c t e, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hc : emitLoadArg .t0 .bool c (slotOfDepth nv) with
    | none => simp [hc] at h
    | some cC =>
      cases he : compileTFlat fnName tmpBase numSlots fb e nv lblStack (nextLbl + 1) with
      | none => simp [hc, he] at h
      | some resE =>
        rcases resE with ⟨cE, nl1⟩
        simp only [hc, he] at h
        cases ht : compileTFlat fnName tmpBase numSlots fb t nv lblStack nl1 with
        | none => simp [ht] at h
        | some resT =>
          rcases resT with ⟨cT, nl2⟩
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          intro d hd
          simp only [List.mem_append, List.mem_singleton] at hd
          rcases hd with (((h1 | rfl) | h2) | rfl) | h3
          · exact (isStraightRv32im_emitLoadArg hc).1 d h1
          · exact ⟨rfl, rfl⟩
          · exact compileTFlat_instrs_ok e nv lblStack (nextLbl + 1) he d h2
          · exact ⟨rfl, rfl⟩
          · exact compileTFlat_instrs_ok t nv lblStack nl1 ht d h3
  | .jump j args, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hl : listGet? lblStack j with
    | none => simp [hl] at h
    | some entry =>
      rcases entry with ⟨lbl, dstBase⟩
      simp only [hl] at h
      cases hm : emitParallelArgMoves args (slotOfDepth nv) dstBase tmpBase with
      | none => simp [hm] at h
      | some cM =>
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with h1 | rfl
        · exact (isStraightRv32im_emitParallelArgMoves hm).1 d h1
        · exact ⟨rfl, rfl⟩
  | .ret vs, nv, _, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hr : emitLoadArgsToRegs (slotOfDepth nv) retRegs vs with
    | none => simp [hr] at h
    | some cR =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with ((h1 | h2) | h3) | rfl
      · exact (isStraightRv32im_emitLoadArgsToRegs hr).1 d h1
      · exact (isStraightRv32im_emitLoadSlot .ra numSlots).1 d h2
      · exact (isStraightRv32im_emitAddSpImm .sp .sp (fb : Int)).1 d h3
      · exact ⟨rfl, rfl⟩
  | .exit _ _, _, _, _, _, _, h => by cases h
  | .hlt, _, _, _, prog, _, h => by
    simp only [compileTFlat, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd; exact ⟨rfl, rfl⟩
  | .group (sig := sig) bodies k, nv, lblStack, nextLbl, prog, nextLbl', h => by
    simp only [compileTFlat] at h
    cases hk : compileTFlat fnName tmpBase numSlots fb k nv
        (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
        (nextLbl + sig.length) with
    | none => simp [hk] at h
    | some resK =>
      rcases resK with ⟨cK, nl2⟩
      simp only [hk] at h
      cases hb : compileTBlocks fnName tmpBase numSlots fb bodies nv
          (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
          (allocBlockLabels fnName nv nextLbl sig.length) nl2 with
      | none => simp [hb] at h
      | some resB =>
        rcases resB with ⟨cB, nl3⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact compileTFlat_instrs_ok k nv _ _ hk d h1
        · exact compileTBlocks_instrs_ok bodies nv _ _ nl2 hb d h2

private theorem compileTBlocks_instrs_ok {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat)
      (lblStack entries : List (Label × Nat)) (nextLbl : Nat)
      {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs nv lblStack entries nextLbl =
        some (prog, nextLbl') →
      ∀ d ∈ prog, isRv32imDirective d = true ∧ isWordOnlyStoreDirective d = true
  | _, .nil, _, _, [], _, _, _, h => by
    simp only [compileTBlocks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro d hd; cases hd
  | _, .nil, _, _, _ :: _, _, _, _, h => by cases h
  | _, .cons _ _, _, _, [], _, _, _, h => by cases h
  | _, .cons (ts := ts) b bs, nv, lblStack, (lbl, _) :: rest, nextLbl, prog, nextLbl', h => by
    simp only [compileTBlocks] at h
    cases hb : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | none => simp [hb] at h
    | some resB =>
      rcases resB with ⟨cB, nl1⟩
      simp only [hb] at h
      cases hbs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack rest nl1 with
      | none => simp [hbs] at h
      | some resBs =>
        rcases resBs with ⟨cBs, nl2⟩
        simp only [hbs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro d hd
        simp only [List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | h1 | h2
        · exact ⟨rfl, rfl⟩
        · exact compileTFlat_instrs_ok b (nv + ts.length) lblStack nextLbl hb d h1
        · exact compileTBlocks_instrs_ok bs nv lblStack rest nl1 hbs d h2
end

/-- Every directive emitted by `compileTFlatFn` is a label or valid RV32IM instruction
(no RV64 ops, no `FENCE_I`, no `.byteArray`/`.word`, shift immediates `< 32`). -/
theorem compileTFlatFn_all_instrs_rv32im {f : TFlatFn} {prog : Program}
    (h : compileTFlatFn f = some prog) :
    ∀ d ∈ prog, isRv32imDirective d = true := by
  unfold compileTFlatFn at h
  cases hs : emitStoreRegsToSlots argRegs 0 f.as.length with
  | none => simp [hs] at h
  | some storeArgs =>
    cases hb : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
        f.body f.as.length [] 0 with
    | none => simp [hs, hb] at h
    | some res =>
      rcases res with ⟨codeBody, nl'⟩
      simp only [hs, hb, Option.some.injEq] at h
      subst h
      intro d hd
      simp only [List.mem_append] at hd
      rcases hd with ((h1 | h2) | h3) | h4
      · exact ((isStraightRv32im_emitAddSpImm .sp .sp _).1 d h1).1
      · exact ((isStraightRv32im_emitStoreSlot .ra _).1 d h2).1
      · exact ((isStraightRv32im_emitStoreRegsToSlots hs).1 d h3).1
      · exact (compileTFlat_instrs_ok f.body f.as.length [] 0 hb d h4).1

/-- Every directive emitted by `compileTFlatFn` is free of sub-word stores (`SB`, `SH`, `SD`). -/
theorem compileTFlatFn_word_only_stores {f : TFlatFn} {prog : Program}
    (h : compileTFlatFn f = some prog) :
    ∀ d ∈ prog, isWordOnlyStoreDirective d = true := by
  unfold compileTFlatFn at h
  cases hs : emitStoreRegsToSlots argRegs 0 f.as.length with
  | none => simp [hs] at h
  | some storeArgs =>
    cases hb : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
        f.body f.as.length [] 0 with
    | none => simp [hs, hb] at h
    | some res =>
      rcases res with ⟨codeBody, nl'⟩
      simp only [hs, hb, Option.some.injEq] at h
      subst h
      intro d hd
      simp only [List.mem_append] at hd
      rcases hd with ((h1 | h2) | h3) | h4
      · exact ((isStraightRv32im_emitAddSpImm .sp .sp _).1 d h1).2
      · exact ((isStraightRv32im_emitStoreSlot .ra _).1 d h2).2
      · exact ((isStraightRv32im_emitStoreRegsToSlots hs).1 d h3).2
      · exact (compileTFlat_instrs_ok f.body f.as.length [] 0 hb d h4).2

/-- Every directive emitted by `compileTFlatModule` is a label or valid RV32IM instruction. -/
theorem compileTFlatModule_all_instrs_rv32im :
    ∀ {fns : List TFlatFn} {prog : Program},
      compileTFlatModule fns = some prog →
      ∀ d ∈ prog, isRv32imDirective d = true
  | [], _, h => by
    simp only [compileTFlatModule, Option.some.injEq] at h
    subst h; intro d hd; cases hd
  | f :: rest, prog, h => by
    simp only [compileTFlatModule] at h
    cases hf : compileTFlatFn f with
    | none => simp [hf] at h
    | some cF =>
      cases hr : compileTFlatModule rest with
      | none => simp [hf, hr] at h
      | some cR =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        intro d hd
        simp only [List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | h1 | h2
        · rfl
        · exact compileTFlatFn_all_instrs_rv32im hf d h1
        · exact compileTFlatModule_all_instrs_rv32im hr d h2

/-- Every directive emitted by `compileTFlatModule` is free of sub-word stores (`SB`/`SH`/`SD`). -/
theorem compileTFlatModule_word_only_stores :
    ∀ {fns : List TFlatFn} {prog : Program},
      compileTFlatModule fns = some prog →
      ∀ d ∈ prog, isWordOnlyStoreDirective d = true
  | [], _, h => by
    simp only [compileTFlatModule, Option.some.injEq] at h
    subst h; intro d hd; cases hd
  | f :: rest, prog, h => by
    simp only [compileTFlatModule] at h
    cases hf : compileTFlatFn f with
    | none => simp [hf] at h
    | some cF =>
      cases hr : compileTFlatModule rest with
      | none => simp [hf, hr] at h
      | some cR =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        intro d hd
        simp only [List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | h1 | h2
        · rfl
        · exact compileTFlatFn_word_only_stores hf d h1
        · exact compileTFlatModule_word_only_stores hr d h2

end LeanQbe.T.Rv32
