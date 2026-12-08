/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist

/-!
# Quartz Hardware Flattener (`QExpr` / `QEExpr` / `QFns` / `QSeqModule` → `WordModule`)
  (`Quartz.Backend.Flatten`)

Lowers rich Quartz hardware types (`Struct`, `Pair`, `Either`, `Array`), structural paths
(`QPath.get` / `QPath.upd`), extended expressions (`letE`, `bind`, `ite`, `case`, `upd`),
function telescopes (`QFns` with `(fnId, argSlot)` DAG call memoization), per-field reset trees
(`QResetTree`), and sequential modules (`QSeqModule` with safety failure predicates `bads`) into
first-order flat `WordModule` netlists:
- `QResetBit.toLatchReset`, `QResetTree.toLatchResets`: LSB-first per-bit reset lowering aligned
  with `QType.pack` and `AigerSeq.latchReset`.
- `FlatBuilder`, `QSlot`, `QFlatFn`: `O(1)`-cons SSA builder with `(fnId, argSlot)` memoization
  preventing exponential blowup on diamond combinational call graphs.
- `canonicalizeSlot`: zero-gate pass-through whenever `t.hasNoPadding == true`, and exact unused
  payload masking for asymmetric `QType.either` inputs/states.
- `flattenUnop`, `flattenBinop`, `flattenGet`, `flattenUpd`, `flattenExpr`, `flattenEExpr`,
  `flattenFnsAt`, `flattenQFns`, `flattenQSeq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Bit-Level Reset Lowering (`QResetBit` / `QResetTree` → `LatchReset`) -/

/-- Map standalone `QResetBit` to `Cec.Seq.LatchReset`. -/
def QResetBit.toLatchReset : QResetBit → LatchReset
  | .zero => .zero
  | .one => .one
  | .undef => .undef

/-- Flatten a `QResetTree t` into an LSB-first `Array LatchReset` of size `t.size` aligned with
`QType.pack`. -/
def QResetTree.toLatchResets {t : QType} (r : QResetTree t) : Array LatchReset :=
  (r.toResetBits.map QResetBit.toLatchReset).toArray

/-! ## 2. Append-Only SSA `FlatBuilder` with `(fnId, argSlot)` Call Memoization -/

/-- Append-only SSA statement builder for `WordOp`s with `(fnId, argSlot)` call memoization.
Statements are accumulated in reverse (`stmtsRev`) for `O(1)` consing and reversed once when
constructing the final `WordModule`. -/
structure FlatBuilder where
  stmtsRev : List WordOp := []
  nextSlot : Nat := 0
  nextFnId : Nat := 0
  callMemo : List ((Nat × Nat) × Nat) := []
  deriving DecidableEq, Repr

/-- PHOAS `var` instantiation for flattening: a Quartz variable of type `t` holds the `Nat` slot
index of its packed `BitVec t.size`. -/
abbrev QSlot (_t : QType) : Type := Nat

/-- PHOAS `fn` instantiation for flattening: state-passing closure mapping an argument slot of
type `a` to an output slot of type `b`. -/
abbrev QFlatFn (_a _b : QType) : Type := FlatBuilder → Nat → FlatBuilder × Nat

namespace FlatBuilder

/-- Initialize a `FlatBuilder` starting after `numInitialSlots` primary-input / register slots. -/
def init (numInitialSlots : Nat) : FlatBuilder where
  stmtsRev := []
  nextSlot := numInitialSlots
  nextFnId := 0
  callMemo := []

/-- Emit one `WordOp`, returning the updated builder and newly allocated slot index. -/
def emit (b : FlatBuilder) (op : WordOp) : FlatBuilder × Nat :=
  ({ b with stmtsRev := op :: b.stmtsRev, nextSlot := b.nextSlot + 1 }, b.nextSlot)

/-- Allocate a fresh function ID for `(fnId, argSlot)` call memoization. -/
def allocFnId (b : FlatBuilder) : FlatBuilder × Nat :=
  ({ b with nextFnId := b.nextFnId + 1 }, b.nextFnId)

/-- Look up a previously flattened `(fnId, argSlot)` call result slot. -/
def lookupMemo (b : FlatBuilder) (fnId argSlot : Nat) : Option Nat :=
  match b.callMemo.find? (fun entry => entry.1.1 == fnId && entry.1.2 == argSlot) with
  | some (_, resSlot) => some resSlot
  | none => none

/-- Record `(fnId, argSlot) ↦ resSlot` in the append-only call memo table. -/
def insertMemo (b : FlatBuilder) (fnId argSlot resSlot : Nat) : FlatBuilder :=
  { b with callMemo := ((fnId, argSlot), resSlot) :: b.callMemo }

/-- Finalize accumulated statements in topological forward order. -/
def toStmts (b : FlatBuilder) : Array WordOp :=
  b.stmtsRev.reverse.toArray

end FlatBuilder

/-! ## 3. Padding Canonicalization for Asymmetric `QType.either` (`canonicalizeSlot`) -/

/-- Elementwise array canonicalizer parameterized by `canElem` (keeps `canonicalizeSlot`
structurally recursive on `QType`). -/
def canonicalizeArrayWith (elemSz : Nat)
    (canElem : FlatBuilder → Nat → FlatBuilder × Nat) :
    (n : Nat) → FlatBuilder → Nat → FlatBuilder × Nat
  | 0, b, _ => b.emit (.const 0 0#0)
  | n + 1, b, slot =>
      let totSz := elemSz * (n + 1)
      let (b1, hdRaw) := b.emit (.extract totSz 0 elemSz slot)
      let (b2, hdCan) := canElem b1 hdRaw
      let (b3, tlRaw) := b2.emit (.extract totSz elemSz (elemSz * n) slot)
      let (b4, tlCan) := canonicalizeArrayWith elemSz canElem n b3 tlRaw
      b4.emit (.concat (elemSz * n) elemSz tlCan hdCan)

mutual
  /-- Canonicalize unused payload padding bits of any asymmetric `QType.either` inside `slot` so
  its evaluated `BitVec t.size` equals `t.pack (t.unpack bv)`. Emits **zero `WordOp`s** whenever
  `t.hasNoPadding == true` (`bits`, `pair`, `struct`, `array`, and symmetric `either`). -/
  def canonicalizeSlot : (t : QType) → FlatBuilder → Nat → FlatBuilder × Nat
    | .bits _, b, slot => (b, slot)
    | .pair t1 t2, b, slot =>
        if t1.hasNoPadding && t2.hasNoPadding then
          (b, slot)
        else
          let totSz := t1.size + t2.size
          let (b1, s1) := b.emit (.extract totSz t2.size t1.size slot)
          let (b2, cs1) := canonicalizeSlot t1 b1 s1
          let (b3, s2) := b2.emit (.extract totSz 0 t2.size slot)
          let (b4, cs2) := canonicalizeSlot t2 b3 s2
          b4.emit (.concat t1.size t2.size cs1 cs2)
    | .either l r, b, slot =>
        if (l.size == r.size) && l.hasNoPadding && r.hasNoPadding then
          (b, slot)
        else
          let s := max l.size r.size
          let totSz := 1 + s
          let (b1, tagSlot) := b.emit (.extract totSz s 1 slot)
          let (b2, lRaw) := b1.emit (.extract totSz 0 l.size slot)
          let (b3, lCan) := canonicalizeSlot l b2 lRaw
          let (b4, lPad) := b3.emit (.zext l.size s lCan)
          let (b5, zTag) := b4.emit (.const 1 0#1)
          let (b6, lFull) := b5.emit (.concat 1 s zTag lPad)
          let (b7, rRaw) := b6.emit (.extract totSz 0 r.size slot)
          let (b8, rCan) := canonicalizeSlot r b7 rRaw
          let (b9, rPad) := b8.emit (.zext r.size s rCan)
          let (b10, oTag) := b9.emit (.const 1 1#1)
          let (b11, rFull) := b10.emit (.concat 1 s oTag rPad)
          b11.emit (.ite totSz tagSlot rFull lFull)
    | .struct _ fs, b, slot =>
        if QType.hasNoPaddingStruct fs then
          (b, slot)
        else
          canonicalizeStruct fs b slot
    | .array t n, b, slot =>
        if t.hasNoPadding then
          (b, slot)
        else
          canonicalizeArrayWith t.size (canonicalizeSlot t) n b slot

  /-- Fieldwise struct canonicalizer helper for `canonicalizeSlot`. -/
  def canonicalizeStruct : (fs : QStruct) → FlatBuilder → Nat → FlatBuilder × Nat
    | [], b, _ => b.emit (.const 0 0#0)
    | (_, t) :: rest, b, slot =>
        let restSz := QType.sizeStruct rest
        let totSz := t.size + restSz
        let (b1, hdRaw) := b.emit (.extract totSz restSz t.size slot)
        let (b2, hdCan) := canonicalizeSlot t b1 hdRaw
        let (b3, tlRaw) := b2.emit (.extract totSz 0 restSz slot)
        let (b4, tlCan) := canonicalizeStruct rest b3 tlRaw
        b4.emit (.concat t.size restSz hdCan tlCan)
end

/-! ## 4. Unary & Binary Operator Lowering (`flattenUnop`, `flattenBinop`) -/

/-- Lower a unary Quartz operator `op : QUnop t1 t` applied to `s1`. -/
def flattenUnop {t1 t : QType} (op : QUnop t1 t) (b : FlatBuilder) (s1 : Nat) :
    FlatBuilder × Nat :=
  match op with
  | .isZero (n := n) =>
      let (b1, zSlot) := b.emit (.const n 0#n)
      b1.emit (.eq n s1 zSlot)
  | .not (n := n) =>
      b.emit (.not n s1)
  | .opp (n := n) =>
      let (b1, zSlot) := b.emit (.const n 0#n)
      b1.emit (.sub n zSlot s1)
  | .resize false (n := n) (m := m) =>
      b.emit (.zext n m s1)
  | .resize true (n := n) (m := m) =>
      b.emit (.sext n m s1)
  | .left (l := l) (r := r) =>
      let s := max l.size r.size
      let (b1, padSlot) := b.emit (.zext l.size s s1)
      let (b2, tagSlot) := b1.emit (.const 1 0#1)
      b2.emit (.concat 1 s tagSlot padSlot)
  | .right (l := l) (r := r) =>
      let s := max l.size r.size
      let (b1, padSlot) := b.emit (.zext r.size s s1)
      let (b2, tagSlot) := b1.emit (.const 1 1#1)
      b2.emit (.concat 1 s tagSlot padSlot)
  | .slice (n := n) start len =>
      b.emit (.extract n start len s1)

/-- Lower a binary Quartz operator `op : QBinop t1 t2 t` applied to `(s1, s2)`. -/
def flattenBinop {t1 t2 t : QType} (op : QBinop t1 t2 t) (b : FlatBuilder) (s1 s2 : Nat) :
    FlatBuilder × Nat :=
  match op with
  | .add (n := n) => b.emit (.add n s1 s2)
  | .sub (n := n) => b.emit (.sub n s1 s2)
  | .and (n := n) => b.emit (.and n s1 s2)
  | .or  (n := n) => b.emit (.or n s1 s2)
  | .xor (n := n) => b.emit (.xor n s1 s2)
  | .slu (n := n) => b.emit (.shl n n s1 s2)
  | .sru (n := n) => b.emit (.lshr n n s1 s2)
  | .srs (n := n) => b.emit (.ashr n n s1 s2)
  | .mul (n := n) (m := m) (z := z) =>
      let (b1, aExt) := b.emit (.zext n z s1)
      let (b2, bExt) := b1.emit (.zext m z s2)
      b2.emit (.mul z aExt bExt)
  | .eqBits (n := n) => b.emit (.eq n s1 s2)
  | .compare false .lt (n := n) => b.emit (.ult n s1 s2)
  | .compare false .gt (n := n) => b.emit (.ult n s2 s1)
  | .compare false .le (n := n) =>
      let (b1, gtSlot) := b.emit (.ult n s2 s1)
      b1.emit (.not 1 gtSlot)
  | .compare false .ge (n := n) =>
      let (b1, ltSlot) := b.emit (.ult n s1 s2)
      b1.emit (.not 1 ltSlot)
  | .compare true .lt (n := n) => b.emit (.slt n s1 s2)
  | .compare true .gt (n := n) => b.emit (.slt n s2 s1)
  | .compare true .le (n := n) =>
      let (b1, gtSlot) := b.emit (.slt n s2 s1)
      b1.emit (.not 1 gtSlot)
  | .compare true .ge (n := n) =>
      let (b1, ltSlot) := b.emit (.slt n s1 s2)
      b1.emit (.not 1 ltSlot)
  | .mkPair (a := a) (b := tb) =>
      b.emit (.concat a.size tb.size s1 s2)
  | .app (n := n) (m := m) =>
      b.emit (.concat m n s2 s1)

/-! ## 5. Structural Path Projection & Update Lowering (`flattenGet`, `flattenUpd`) -/

/-- Mux-tree array element selector over `n` remaining elements starting at index `off`,
returning `defaultPacked` on out-of-bounds indices and skipping unreachable `off ≥ 2^iw`. -/
def flattenArrayGet (elemSz iw : Nat) (defaultPacked : BitVec elemSz) (iSlot : Nat) :
    (n : Nat) → Nat → FlatBuilder → Nat → FlatBuilder × Nat
  | 0, _, b, _ => b.emit (.const elemSz defaultPacked)
  | n + 1, off, b, arrSlot =>
      let totSz := elemSz * (n + 1)
      let (b1, hdSlot) := b.emit (.extract totSz 0 elemSz arrSlot)
      let (b2, tlSlot) := b1.emit (.extract totSz elemSz (elemSz * n) arrSlot)
      let (b3, restSlot) :=
        flattenArrayGet elemSz iw defaultPacked iSlot n (off + 1) b2 tlSlot
      if off < 2 ^ iw then
        let (b4, kSlot) := b3.emit (.const iw (BitVec.ofNat iw off))
        let (b5, eqSlot) := b4.emit (.eq iw iSlot kSlot)
        b5.emit (.ite elemSz eqSlot hdSlot restSlot)
      else
        (b3, restSlot)

/-- Lower `QPath.get p` on packed container `rSlot` and packed index tuple `idxSlot`. -/
def flattenGet : (p : QPath) → (t : QType) → FlatBuilder → Nat → Nat → FlatBuilder × Nat
  | .hole, _, b, rSlot, _ => (b, rSlot)
  | .pairL p' rhs, t, b, rSlot, idxSlot =>
      let lSz := (p'.plug t).size
      let (b1, aSlot) := b.emit (.extract (lSz + rhs.size) rhs.size lSz rSlot)
      flattenGet p' t b1 aSlot idxSlot
  | .pairR lhs p', t, b, rSlot, idxSlot =>
      let rSz := (p'.plug t).size
      let (b1, bSlot) := b.emit (.extract (lhs.size + rSz) 0 rSz rSlot)
      flattenGet p' t b1 bSlot idxSlot
  | .struct _ l fn p' r, t, b, rSlot, idxSlot =>
      let innerSz := (p'.plug t).size
      let totSz := QType.sizeStruct (l ++ (fn, p'.plug t) :: r)
      let (b1, fldSlot) := b.emit (.extract totSz (QType.sizeStruct r) innerSz rSlot)
      flattenGet p' t b1 fldSlot idxSlot
  | .array len p' iw, t, b, rSlot, idxSlot =>
      let elemTy := p'.plug t
      let subIdxSz := p'.indices.size
      let (b1, iSlot) := b.emit (.extract (iw + subIdxSz) subIdxSz iw idxSlot)
      let (b2, subIdxSlot) := b1.emit (.extract (iw + subIdxSz) 0 subIdxSz idxSlot)
      let (b3, elemSlot) :=
        flattenArrayGet elemTy.size iw (elemTy.pack elemTy.default) iSlot len 0 b2 rSlot
      flattenGet p' t b3 elemSlot subIdxSlot

/-- Structural field-splice helper updating the target struct field after prefix `l`. -/
def flattenStructUpd (fn : String) (innerTy : QType) (r : QStruct)
    (updInner : FlatBuilder → Nat → FlatBuilder × Nat) :
    (l : QStruct) → FlatBuilder → Nat → FlatBuilder × Nat
  | [], b, sSlot =>
      let rSz := QType.sizeStruct r
      let totSz := innerTy.size + rSz
      let (b1, fldSlot) := b.emit (.extract totSz rSz innerTy.size sSlot)
      let (b2, restSlot) := b1.emit (.extract totSz 0 rSz sSlot)
      let (b3, newFldSlot) := updInner b2 fldSlot
      b3.emit (.concat innerTy.size rSz newFldSlot restSlot)
  | (_, t0) :: l', b, sSlot =>
      let tailSz := QType.sizeStruct (l' ++ (fn, innerTy) :: r)
      let totSz := t0.size + tailSz
      let (b1, hdSlot) := b.emit (.extract totSz tailSz t0.size sSlot)
      let (b2, tlSlot) := b1.emit (.extract totSz 0 tailSz sSlot)
      let (b3, newTlSlot) := flattenStructUpd fn innerTy r updInner l' b2 tlSlot
      b3.emit (.concat t0.size tailSz hdSlot newTlSlot)

/-- Elementwise mux-update helper for `QPath.array`, parameterized by `updElem` to keep
`flattenUpd` structurally recursive on `QPath`. -/
def flattenArrayUpdWith (elemSz iw : Nat) (iSlot : Nat)
    (updElem : FlatBuilder → Nat → FlatBuilder × Nat) :
    (n : Nat) → Nat → FlatBuilder → Nat → FlatBuilder × Nat
  | 0, _, b, _ => b.emit (.const 0 0#0)
  | n + 1, off, b, arrSlot =>
      let totSz := elemSz * (n + 1)
      let (b1, hdSlot) := b.emit (.extract totSz 0 elemSz arrSlot)
      let (b2, tlSlot) := b1.emit (.extract totSz elemSz (elemSz * n) arrSlot)
      let (b3, newHdSlot) :=
        if off < 2 ^ iw then
          let (ba, candHd) := updElem b2 hdSlot
          let (bb, kSlot) := ba.emit (.const iw (BitVec.ofNat iw off))
          let (bc, eqSlot) := bb.emit (.eq iw iSlot kSlot)
          bc.emit (.ite elemSz eqSlot candHd hdSlot)
        else
          (b2, hdSlot)
      let (b4, newTlSlot) :=
        flattenArrayUpdWith elemSz iw iSlot updElem n (off + 1) b3 tlSlot
      b4.emit (.concat (elemSz * n) elemSz newTlSlot newHdSlot)

/-- Lower `QPath.upd p` replacing the leaf in `sSlot` selected by `idxSlot` with `vSlot`. -/
def flattenUpd :
    (p : QPath) → (t : QType) → FlatBuilder → Nat → Nat → Nat → FlatBuilder × Nat
  | .hole, _, b, _, _, vSlot => (b, vSlot)
  | .pairL p' rhs, t, b, sSlot, idxSlot, vSlot =>
      let lSz := (p'.plug t).size
      let totSz := lSz + rhs.size
      let (b1, aSlot) := b.emit (.extract totSz rhs.size lSz sSlot)
      let (b2, bSlot) := b1.emit (.extract totSz 0 rhs.size sSlot)
      let (b3, aNew) := flattenUpd p' t b2 aSlot idxSlot vSlot
      b3.emit (.concat lSz rhs.size aNew bSlot)
  | .pairR lhs p', t, b, sSlot, idxSlot, vSlot =>
      let rSz := (p'.plug t).size
      let totSz := lhs.size + rSz
      let (b1, aSlot) := b.emit (.extract totSz rSz lhs.size sSlot)
      let (b2, bSlot) := b1.emit (.extract totSz 0 rSz sSlot)
      let (b3, bNew) := flattenUpd p' t b2 bSlot idxSlot vSlot
      b3.emit (.concat lhs.size rSz aSlot bNew)
  | .struct _ l fn p' r, t, b, sSlot, idxSlot, vSlot =>
      flattenStructUpd fn (p'.plug t) r
        (fun bIn fldSlot => flattenUpd p' t bIn fldSlot idxSlot vSlot)
        l b sSlot
  | .array len p' iw, t, b, sSlot, idxSlot, vSlot =>
      let elemTy := p'.plug t
      let subIdxSz := p'.indices.size
      let (b1, iSlot) := b.emit (.extract (iw + subIdxSz) subIdxSz iw idxSlot)
      let (b2, subIdxSlot) := b1.emit (.extract (iw + subIdxSz) 0 subIdxSz idxSlot)
      flattenArrayUpdWith elemTy.size iw iSlot
        (fun bIn elemSlot => flattenUpd p' t bIn elemSlot subIdxSlot vSlot)
        len 0 b2 sSlot

/-! ## 6. Expression, Function Telescope & Sequential Module Flattening -/

/-- Lower a combinational `QExpr QSlot QFlatFn t` into `FlatBuilder`, returning its output slot. -/
def flattenExpr : {t : QType} → QExpr QSlot QFlatFn t → FlatBuilder → FlatBuilder × Nat
  | t, .const c, b => b.emit (.const t.size (t.pack c))
  | _, .var slot, b => (b, slot)
  | t, .get p r idx, b =>
      let (b1, rSlot) := flattenExpr r b
      let (b2, idxSlot) := flattenExpr idx b1
      flattenGet p t b2 rSlot idxSlot
  | _, .unop op e1, b =>
      let (b1, s1) := flattenExpr e1 b
      flattenUnop op b1 s1
  | _, .binop op e1 e2, b =>
      let (b1, s1) := flattenExpr e1 b
      let (b2, s2) := flattenExpr e2 b1
      flattenBinop op b2 s1 s2
  | t, .ite cond e1 e2, b =>
      let (b1, cSlot) := flattenExpr cond b
      let (b2, s1) := flattenExpr e1 b1
      let (b3, s2) := flattenExpr e2 b2
      b3.emit (.ite t.size cSlot s1 s2)
  | _, .call f arg, b =>
      let (b1, argSlot) := flattenExpr arg b
      f b1 argSlot

/-- Lower an extended `QEExpr QSlot QFlatFn t` into `FlatBuilder`, returning its output slot. -/
def flattenEExpr : {t : QType} → QEExpr QSlot QFlatFn t → FlatBuilder → FlatBuilder × Nat
  | _, .ret e, b => flattenExpr e b
  | _, .letE _ a body, b =>
      let (b1, aSlot) := flattenExpr a b
      flattenEExpr (body aSlot) b1
  | _, .bind _ a body, b =>
      let (b1, aSlot) := flattenEExpr a b
      flattenEExpr (body aSlot) b1
  | t, .ite cond a e2, b =>
      let (b1, cSlot) := flattenExpr cond b
      let (b2, s1) := flattenEExpr a b1
      let (b3, s2) := flattenEExpr e2 b2
      b3.emit (.ite t.size cSlot s1 s2)
  | t, .case (l := l) (r := r) scrut onL onR, b =>
      let s := max l.size r.size
      let totSz := 1 + s
      let (b1, scrutSlot) := flattenExpr scrut b
      let (b2, tagSlot) := b1.emit (.extract totSz s 1 scrutSlot)
      let (b3, lRawSlot) := b2.emit (.extract totSz 0 l.size scrutSlot)
      let (b4, lSlot) := canonicalizeSlot l b3 lRawSlot
      let (b5, rRawSlot) := b4.emit (.extract totSz 0 r.size scrutSlot)
      let (b6, rSlot) := canonicalizeSlot r b5 rRawSlot
      let (b7, lRes) := flattenEExpr (onL lSlot) b6
      let (b8, rRes) := flattenEExpr (onR rSlot) b7
      b8.emit (.ite t.size tagSlot rRes lRes)
  | _, .upd (t := t) p idx s v, b =>
      let (b1, idxSlot) := flattenExpr idx b
      let (b2, sSlot) := flattenExpr s b1
      let (b3, vSlot) := flattenExpr v b2
      flattenUpd p t b3 sSlot idxSlot vSlot

/-- Lower a `QFns QSlot QFlatFn a b` telescope with `(fnId, argSlot)` call memoization,
evaluating the root function on `rootArgSlot`. -/
def flattenFnsAt {a b : QType} :
    QFns QSlot QFlatFn a b → FlatBuilder → Nat → FlatBuilder × Nat
  | .letFn _ _ body cont, b0, rootArgSlot =>
      let (b1, fnId) := b0.allocFnId
      let flatFn : QFlatFn _ _ := fun bCall argSlot =>
        match bCall.lookupMemo fnId argSlot with
        | some resSlot => (bCall, resSlot)
        | none =>
            let (bAfter, resSlot) := flattenEExpr (body argSlot) bCall
            (bAfter.insertMemo fnId argSlot resSlot, resSlot)
      flattenFnsAt (cont flatFn) b1 rootArgSlot
  | .retFn _ _ body, b0, rootArgSlot =>
      flattenEExpr (body rootArgSlot) b0

/-- Flatten a list of 1-bit safety failure predicates sharing `(State, In)` slot `pairInSlot`. -/
def flattenBadsAt {In State : QType} (pairInSlot : Nat) :
    List (∀ var fn, QFns var fn (.pair State In) .bool) →
    FlatBuilder → List Nat → FlatBuilder × List Nat
  | [], b, accRev => (b, accRev.reverse)
  | badFn :: rest, b, accRev =>
      let (b1, badSlot) := flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot
      flattenBadsAt pairInSlot rest b1 (badSlot :: accRev)

/-- Flatten a combinational Quartz `QFns` package into `WordCombModule [a.size] [b.size]`.
Slot `0` is the packed primary input `BitVec a.size`. -/
def flattenQFns {a b : QType} (fs : ∀ var fn, QFns var fn a b) :
    WordCombModule [a.size] [b.size] :=
  let b0 := FlatBuilder.init 1
  let (b1, inSlot) := canonicalizeSlot a b0 0
  let (b2, outSlot) := flattenFnsAt (fs QSlot QFlatFn) b1 inSlot
  WordModule.ofComb b2.toStmts #[outSlot]

/-- Flatten a sequential Quartz module `QSeqModule In State Out` into a first-order
`WordModule [In.size] [State.size] [Out.size]`, lowering `initState : QResetTree State` to
per-bit `latchReset` and `bads` to 1-bit `badSlots`.
Slot `0` is primary input `BitVec In.size`; slot `1` is state register `BitVec State.size`. -/
def flattenQSeq {In State Out : QType} (m : QSeqModule In State Out) :
    WordModule [In.size] [State.size] [Out.size] :=
  let b0 := FlatBuilder.init 2
  let (b1, inSlot) := canonicalizeSlot In b0 0
  let (b2, stSlot) := canonicalizeSlot State b1 1
  let (b3, pairInSlot) := b2.emit (.concat State.size In.size stSlot inSlot)
  let (b4, pairOutSlot) := flattenFnsAt (m.step QSlot QFlatFn) b3 pairInSlot
  let totOutSz := State.size + Out.size
  let (b5, nextStSlot) := b4.emit (.extract totOutSz Out.size State.size pairOutSlot)
  let (b6, outSlot) := b5.emit (.extract totOutSz 0 Out.size pairOutSlot)
  let (b7, badSlotList) := flattenBadsAt pairInSlot m.bads b6 []
  { latchReset := QResetTree.toLatchResets m.initState
  , stmts := b7.toStmts
  , nextRegSlots := #[nextStSlot]
  , outSlots := #[outSlot]
  , badSlots := badSlotList.toArray }

end

end LeanQbe.T.Examples.Quartz.Backend
