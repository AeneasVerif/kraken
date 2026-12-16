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

Lowers Quartz types, paths, expressions, memoized function telescopes, reset trees, and
sequential modules into flat first-order `WordModule` netlists.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Bit-Level Reset Lowering (`QResetBit` / `QResetTree` → `LatchReset`) -/

/-- Map standalone `QResetBit` to `Cec.Seq.LatchReset`. -/
def QResetBit.toLatchReset (r : QResetBit) : LatchReset :=
  QResetBit.casesOn r .zero .one .undef

/-- Flatten a `QResetTree t` into an LSB-first `Array LatchReset` of size `t.size`. -/
def QResetTree.toLatchResets {t : QType} (r : QResetTree t) : Array LatchReset :=
  (r.toResetBits.map QResetBit.toLatchReset).toArray

/-! ## 2. Append-Only SSA `FlatBuilder` with `(fnId, argSlot)` Call Memoization -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- Append-only SSA statement builder for `WordOp`s with `(fnId, argSlot)` call memoization. -/
structure FlatBuilder where
  stmtsRev : List WordOp := []
  nextSlot : Nat := 0
  nextFnId : Nat := 0
  callMemo : List ((Nat × Nat) × Nat) := []

end

/-- PHOAS `var` instantiation for flattening: slot index of packed `BitVec t.size`. -/
abbrev QSlot (_t : QType) : Type := Nat

/-- PHOAS `fn` instantiation for flattening: state-passing closure `FlatBuilder → Nat → ...`. -/
abbrev QFlatFn (_a _b : QType) : Type := FlatBuilder → Nat → FlatBuilder × Nat

namespace FlatBuilder

/-- Initialize a `FlatBuilder` starting after `numInitialSlots` primary-input / register slots. -/
def init (numInitialSlots : Nat) : FlatBuilder :=
  { stmtsRev := [], nextSlot := numInitialSlots, nextFnId := 0, callMemo := [] }

/-- Emit one `WordOp`, returning the updated builder and newly allocated slot index. -/
def emit (b : FlatBuilder) (op : WordOp) : FlatBuilder × Nat :=
  ({ b with stmtsRev := op :: b.stmtsRev, nextSlot := b.nextSlot + 1 }, b.nextSlot)

/-- Allocate a fresh function ID for `(fnId, argSlot)` call memoization. -/
def allocFnId (b : FlatBuilder) : FlatBuilder × Nat :=
  ({ b with nextFnId := b.nextFnId + 1 }, b.nextFnId)

/-- Look up a previously flattened `(fnId, argSlot)` call result slot. -/
def lookupMemo (b : FlatBuilder) (fnId argSlot : Nat) : Option Nat :=
  Option.casesOn (b.callMemo.find? fun entry => entry.1.1 == fnId && entry.1.2 == argSlot)
    none fun e => some e.2

/-- Record `(fnId, argSlot) ↦ resSlot` in the append-only call memo table. -/
def insertMemo (b : FlatBuilder) (fnId argSlot resSlot : Nat) : FlatBuilder :=
  { b with callMemo := ((fnId, argSlot), resSlot) :: b.callMemo }

/-- Finalize accumulated statements in topological forward order. -/
def toStmts (b : FlatBuilder) : Array WordOp := b.stmtsRev.reverse.toArray

end FlatBuilder

/-! ## 3. Padding Canonicalization for Asymmetric `QType.either` (`canonicalizeSlot`) -/

/-- Elementwise array canonicalizer parameterized by `canElem` (keeps `canonicalizeSlot`
structurally recursive on `QType`). -/
def canonicalizeArrayWith (elemSz : Nat)
    (canElem : FlatBuilder → Nat → FlatBuilder × Nat)
    (n : Nat) (b : FlatBuilder) (slot : Nat) : FlatBuilder × Nat :=
  Nat.casesOn n
    (b.emit (.const 0 0#0))
    (fun m =>
      let totSz := elemSz * (m + 1)
      let p1 := b.emit (.extract totSz 0 elemSz slot)
      let p2 := canElem p1.1 p1.2
      let p3 := p2.1.emit (.extract totSz elemSz (elemSz * m) slot)
      let p4 := canonicalizeArrayWith elemSz canElem m p3.1 p3.2
      p4.1.emit (.concat (elemSz * m) elemSz p4.2 p2.2))
termination_by structural n

mutual
  /-- Canonicalize unused payload padding bits of any asymmetric `QType.either` inside `slot` so
  its evaluated `BitVec t.size` equals `t.pack (t.unpack bv)`. Emits **zero `WordOp`s** whenever
  `t.hasNoPadding == true` (`bits`, `pair`, `struct`, `array`, and symmetric `either`). -/
  def canonicalizeSlot (t : QType) (b : FlatBuilder) (slot : Nat) : FlatBuilder × Nat :=
    QType.casesOn t
      (fun _ => (b, slot))
      (fun t1 t2 =>
        if t1.hasNoPadding && t2.hasNoPadding then (b, slot)
        else
          let totSz := t1.size + t2.size
          let p1 := b.emit (.extract totSz t2.size t1.size slot)
          let p2 := canonicalizeSlot t1 p1.1 p1.2
          let p3 := p2.1.emit (.extract totSz 0 t2.size slot)
          let p4 := canonicalizeSlot t2 p3.1 p3.2
          p4.1.emit (.concat t1.size t2.size p2.2 p4.2))
      (fun l r =>
        if (l.size == r.size) && l.hasNoPadding && r.hasNoPadding then (b, slot)
        else
          let s := max l.size r.size
          let totSz := 1 + s
          let p1 := b.emit (.extract totSz s 1 slot)
          let p2 := p1.1.emit (.extract totSz 0 l.size slot)
          let p3 := canonicalizeSlot l p2.1 p2.2
          let p4 := p3.1.emit (.zext l.size s p3.2)
          let p5 := p4.1.emit (.const 1 0#1)
          let p6 := p5.1.emit (.concat 1 s p5.2 p4.2)
          let p7 := p6.1.emit (.extract totSz 0 r.size slot)
          let p8 := canonicalizeSlot r p7.1 p7.2
          let p9 := p8.1.emit (.zext r.size s p8.2)
          let p10 := p9.1.emit (.const 1 1#1)
          let p11 := p10.1.emit (.concat 1 s p10.2 p9.2)
          p11.1.emit (.ite totSz p1.2 p11.2 p6.2))
      (fun _ fs =>
        if QType.hasNoPaddingStruct fs then (b, slot) else canonicalizeStruct fs b slot)
      (fun t n =>
        if t.hasNoPadding then (b, slot)
        else canonicalizeArrayWith t.size (canonicalizeSlot t) n b slot)
  termination_by structural t

  /-- Fieldwise struct canonicalizer helper for `canonicalizeSlot`. -/
  def canonicalizeStruct (fs : QStruct) (b : FlatBuilder) (slot : Nat) : FlatBuilder × Nat :=
    List.casesOn fs
      (b.emit (.const 0 0#0))
      (fun f rest => Prod.casesOn f fun _ t =>
        let restSz := QType.sizeStruct rest
        let totSz := t.size + restSz
        let p1 := b.emit (.extract totSz restSz t.size slot)
        let p2 := canonicalizeSlot t p1.1 p1.2
        let p3 := p2.1.emit (.extract totSz 0 restSz slot)
        let p4 := canonicalizeStruct rest p3.1 p3.2
        p4.1.emit (.concat t.size restSz p2.2 p4.2))
  termination_by structural fs
end

/-! ## 4. Unary & Binary Operator Lowering (`flattenUnop`, `flattenBinop`) -/

/-- Lower a unary Quartz operator `op : QUnop t1 t` applied to `s1`. -/
def flattenUnop {t1 t : QType} (op : QUnop t1 t) (b : FlatBuilder) (s1 : Nat) :
    FlatBuilder × Nat :=
  QUnop.casesOn (motive := fun _ _ _ => FlatBuilder × Nat) op
    (fun {n} => let p1 := b.emit (.const n 0#n); p1.1.emit (.eq n s1 p1.2))
    (fun {n} => b.emit (.not n s1))
    (fun {n} => let p1 := b.emit (.const n 0#n); p1.1.emit (.sub n p1.2 s1))
    (fun signed {n m} => Bool.casesOn signed (b.emit (.zext n m s1)) (b.emit (.sext n m s1)))
    (fun {l r} =>
      let s := max l.size r.size
      let p1 := b.emit (.zext l.size s s1)
      let p2 := p1.1.emit (.const 1 0#1)
      p2.1.emit (.concat 1 s p2.2 p1.2))
    (fun {l r} =>
      let s := max l.size r.size
      let p1 := b.emit (.zext r.size s s1)
      let p2 := p1.1.emit (.const 1 1#1)
      p2.1.emit (.concat 1 s p2.2 p1.2))
    (fun {n} start len => b.emit (.extract n start len s1))

/-- Lower a binary Quartz operator `op : QBinop t1 t2 t` applied to `(s1, s2)`. -/
def flattenBinop {t1 t2 t : QType} (op : QBinop t1 t2 t) (b : FlatBuilder) (s1 s2 : Nat) :
    FlatBuilder × Nat :=
  QBinop.casesOn (motive := fun _ _ _ _ => FlatBuilder × Nat) op
    (fun {n} => b.emit (.add n s1 s2))
    (fun {n} => b.emit (.sub n s1 s2))
    (fun {n} => b.emit (.and n s1 s2))
    (fun {n} => b.emit (.or n s1 s2))
    (fun {n} => b.emit (.xor n s1 s2))
    (fun {n} => b.emit (.shl n n s1 s2))
    (fun {n} => b.emit (.lshr n n s1 s2))
    (fun {n} => b.emit (.ashr n n s1 s2))
    (fun {n m z} =>
      let p1 := b.emit (.zext n z s1)
      let p2 := p1.1.emit (.zext m z s2)
      p2.1.emit (.mul z p1.2 p2.2))
    (fun {n} => b.emit (.eq n s1 s2))
    (fun signed cmp {n} => Bool.casesOn signed
      (QCompare.casesOn cmp
        (b.emit (.ult n s1 s2))
        (b.emit (.ult n s2 s1))
        (let p1 := b.emit (.ult n s2 s1); p1.1.emit (.not 1 p1.2))
        (let p1 := b.emit (.ult n s1 s2); p1.1.emit (.not 1 p1.2)))
      (QCompare.casesOn cmp
        (b.emit (.slt n s1 s2))
        (b.emit (.slt n s2 s1))
        (let p1 := b.emit (.slt n s2 s1); p1.1.emit (.not 1 p1.2))
        (let p1 := b.emit (.slt n s1 s2); p1.1.emit (.not 1 p1.2))))
    (fun {a tb} => b.emit (.concat a.size tb.size s1 s2))
    (fun {n m} => b.emit (.concat m n s2 s1))

/-! ## 5. Structural Path Projection & Update Lowering (`flattenGet`, `flattenUpd`) -/

/-- Mux-tree array element selector over `n` remaining elements starting at index `off`,
returning `defaultPacked` on out-of-bounds indices and skipping unreachable `off ≥ 2^iw`. -/
def flattenArrayGet (elemSz iw : Nat) (defaultPacked : BitVec elemSz) (iSlot : Nat)
    (n : Nat) (off : Nat) (b : FlatBuilder) (arrSlot : Nat) : FlatBuilder × Nat :=
  Nat.casesOn n
    (b.emit (.const elemSz defaultPacked))
    (fun m =>
      let totSz := elemSz * (m + 1)
      let p1 := b.emit (.extract totSz 0 elemSz arrSlot)
      let p2 := p1.1.emit (.extract totSz elemSz (elemSz * m) arrSlot)
      let p3 := flattenArrayGet elemSz iw defaultPacked iSlot m (off + 1) p2.1 p2.2
      if off < 2 ^ iw then
        let p4 := p3.1.emit (.const iw (BitVec.ofNat iw off))
        let p5 := p4.1.emit (.eq iw iSlot p4.2)
        p5.1.emit (.ite elemSz p5.2 p1.2 p3.2)
      else p3)
termination_by structural n

/-- Lower `QPath.get p` on packed container `rSlot` and packed index tuple `idxSlot`. -/
def flattenGet (p : QPath) (t : QType) (b : FlatBuilder) (rSlot idxSlot : Nat) :
    FlatBuilder × Nat :=
  QPath.casesOn p
    (b, rSlot)
    (fun p' rhs =>
      let lSz := (p'.plug t).size
      let p1 := b.emit (.extract (lSz + rhs.size) rhs.size lSz rSlot)
      flattenGet p' t p1.1 p1.2 idxSlot)
    (fun lhs p' =>
      let rSz := (p'.plug t).size
      let p1 := b.emit (.extract (lhs.size + rSz) 0 rSz rSlot)
      flattenGet p' t p1.1 p1.2 idxSlot)
    (fun _ l fn p' r =>
      let innerSz := (p'.plug t).size
      let totSz := QType.sizeStruct (l ++ (fn, p'.plug t) :: r)
      let p1 := b.emit (.extract totSz (QType.sizeStruct r) innerSz rSlot)
      flattenGet p' t p1.1 p1.2 idxSlot)
    (fun len p' iw =>
      let elemTy := p'.plug t
      let subIdxSz := p'.indices.size
      let p1 := b.emit (.extract (iw + subIdxSz) subIdxSz iw idxSlot)
      let p2 := p1.1.emit (.extract (iw + subIdxSz) 0 subIdxSz idxSlot)
      let p3 := flattenArrayGet elemTy.size iw (elemTy.pack elemTy.default) p1.2 len 0 p2.1 rSlot
      flattenGet p' t p3.1 p3.2 p2.2)
termination_by structural p

/-- Structural field-splice helper updating the target struct field after prefix `l`. -/
def flattenStructUpd (fn : String) (innerTy : QType) (r : QStruct)
    (updInner : FlatBuilder → Nat → FlatBuilder × Nat)
    (l : QStruct) (b : FlatBuilder) (sSlot : Nat) : FlatBuilder × Nat :=
  List.casesOn l
    (let rSz := QType.sizeStruct r
     let totSz := innerTy.size + rSz
     let p1 := b.emit (.extract totSz rSz innerTy.size sSlot)
     let p2 := p1.1.emit (.extract totSz 0 rSz sSlot)
     let p3 := updInner p2.1 p1.2
     p3.1.emit (.concat innerTy.size rSz p3.2 p2.2))
    (fun f l' => Prod.casesOn f fun _ t0 =>
      let tailSz := QType.sizeStruct (l' ++ (fn, innerTy) :: r)
      let totSz := t0.size + tailSz
      let p1 := b.emit (.extract totSz tailSz t0.size sSlot)
      let p2 := p1.1.emit (.extract totSz 0 tailSz sSlot)
      let p3 := flattenStructUpd fn innerTy r updInner l' p2.1 p2.2
      p3.1.emit (.concat t0.size tailSz p1.2 p3.2))
termination_by structural l

/-- Elementwise mux-update helper for `QPath.array`, parameterized by `updElem` to keep
`flattenUpd` structurally recursive on `QPath`. -/
def flattenArrayUpdWith (elemSz iw : Nat) (iSlot : Nat)
    (updElem : FlatBuilder → Nat → FlatBuilder × Nat)
    (n : Nat) (off : Nat) (b : FlatBuilder) (arrSlot : Nat) : FlatBuilder × Nat :=
  Nat.casesOn n
    (b.emit (.const 0 0#0))
    (fun m =>
      let totSz := elemSz * (m + 1)
      let p1 := b.emit (.extract totSz 0 elemSz arrSlot)
      let p2 := p1.1.emit (.extract totSz elemSz (elemSz * m) arrSlot)
      let p3 :=
        if off < 2 ^ iw then
          let pa := updElem p2.1 p1.2
          let pb := pa.1.emit (.const iw (BitVec.ofNat iw off))
          let pc := pb.1.emit (.eq iw iSlot pb.2)
          pc.1.emit (.ite elemSz pc.2 pa.2 p1.2)
        else (p2.1, p1.2)
      let p4 := flattenArrayUpdWith elemSz iw iSlot updElem m (off + 1) p3.1 p2.2
      p4.1.emit (.concat (elemSz * m) elemSz p4.2 p3.2))
termination_by structural n

/-- Lower `QPath.upd p` replacing the leaf in `sSlot` selected by `idxSlot` with `vSlot`. -/
def flattenUpd (p : QPath) (t : QType) (b : FlatBuilder) (sSlot idxSlot vSlot : Nat) :
    FlatBuilder × Nat :=
  QPath.casesOn p
    (b, vSlot)
    (fun p' rhs =>
      let lSz := (p'.plug t).size
      let totSz := lSz + rhs.size
      let p1 := b.emit (.extract totSz rhs.size lSz sSlot)
      let p2 := p1.1.emit (.extract totSz 0 rhs.size sSlot)
      let p3 := flattenUpd p' t p2.1 p1.2 idxSlot vSlot
      p3.1.emit (.concat lSz rhs.size p3.2 p2.2))
    (fun lhs p' =>
      let rSz := (p'.plug t).size
      let totSz := lhs.size + rSz
      let p1 := b.emit (.extract totSz rSz lhs.size sSlot)
      let p2 := p1.1.emit (.extract totSz 0 rSz sSlot)
      let p3 := flattenUpd p' t p2.1 p2.2 idxSlot vSlot
      p3.1.emit (.concat lhs.size rSz p1.2 p3.2))
    (fun _ l fn p' r =>
      flattenStructUpd fn (p'.plug t) r
        (fun bIn fldSlot => flattenUpd p' t bIn fldSlot idxSlot vSlot) l b sSlot)
    (fun len p' iw =>
      let elemTy := p'.plug t
      let subIdxSz := p'.indices.size
      let p1 := b.emit (.extract (iw + subIdxSz) subIdxSz iw idxSlot)
      let p2 := p1.1.emit (.extract (iw + subIdxSz) 0 subIdxSz idxSlot)
      flattenArrayUpdWith elemTy.size iw p1.2
        (fun bIn elemSlot => flattenUpd p' t bIn elemSlot p2.2 vSlot) len 0 p2.1 sSlot)
termination_by structural p

/-! ## 6. Expression, Function Telescope & Sequential Module Flattening -/

/-- Lower a combinational `QExpr QSlot QFlatFn t` into `FlatBuilder`, returning its output slot. -/
def flattenExpr {t : QType} (e : QExpr QSlot QFlatFn t) (b : FlatBuilder) : FlatBuilder × Nat :=
  @QExpr.casesOn QSlot QFlatFn (fun _ _ => FlatBuilder × Nat) t e
    (fun {t} c => b.emit (.const t.size (t.pack c)))
    (fun {_} slot => (b, slot))
    (fun {t} p r idx =>
      let p1 := flattenExpr r b
      let p2 := flattenExpr idx p1.1
      flattenGet p t p2.1 p1.2 p2.2)
    (fun {_ _} op e1 =>
      let p1 := flattenExpr e1 b
      flattenUnop op p1.1 p1.2)
    (fun {_ _ _} op e1 e2 =>
      let p1 := flattenExpr e1 b
      let p2 := flattenExpr e2 p1.1
      flattenBinop op p2.1 p1.2 p2.2)
    (fun {t} cond e1 e2 =>
      let p1 := flattenExpr cond b
      let p2 := flattenExpr e1 p1.1
      let p3 := flattenExpr e2 p2.1
      p3.1.emit (.ite t.size p1.2 p2.2 p3.2))
    (fun {_ _} f arg =>
      let p1 := flattenExpr arg b
      f p1.1 p1.2)
termination_by structural e

/-- Lower an extended `QEExpr QSlot QFlatFn t` into `FlatBuilder`, returning its output slot. -/
def flattenEExpr {t : QType} (e : QEExpr QSlot QFlatFn t) (b : FlatBuilder) : FlatBuilder × Nat :=
  @QEExpr.casesOn QSlot QFlatFn (fun _ _ => FlatBuilder × Nat) t e
    (fun {_} e => flattenExpr e b)
    (fun _ {_ _} a body =>
      let p1 := flattenExpr a b
      flattenEExpr (body p1.2) p1.1)
    (fun _ {_ _} a body =>
      let p1 := flattenEExpr a b
      flattenEExpr (body p1.2) p1.1)
    (fun {t} cond a e2 =>
      let p1 := flattenExpr cond b
      let p2 := flattenEExpr a p1.1
      let p3 := flattenEExpr e2 p2.1
      p3.1.emit (.ite t.size p1.2 p2.2 p3.2))
    (fun {l r t} scrut onL onR =>
      let s := max l.size r.size
      let totSz := 1 + s
      let p1 := flattenExpr scrut b
      let p2 := p1.1.emit (.extract totSz s 1 p1.2)
      let p3 := p2.1.emit (.extract totSz 0 l.size p1.2)
      let p4 := canonicalizeSlot l p3.1 p3.2
      let p5 := p4.1.emit (.extract totSz 0 r.size p1.2)
      let p6 := canonicalizeSlot r p5.1 p5.2
      let p7 := flattenEExpr (onL p4.2) p6.1
      let p8 := flattenEExpr (onR p6.2) p7.1
      p8.1.emit (.ite t.size p2.2 p8.2 p7.2))
    (fun {t} p idx s v =>
      let p1 := flattenExpr idx b
      let p2 := flattenExpr s p1.1
      let p3 := flattenExpr v p2.1
      flattenUpd p t p3.1 p2.2 p1.2 p3.2)
termination_by structural e

/-- Lower a `QFns QSlot QFlatFn a b` telescope with `(fnId, argSlot)` call memoization,
evaluating the root function on `rootArgSlot`. -/
def flattenFnsAt {a b : QType} (fs : QFns QSlot QFlatFn a b)
    (b0 : FlatBuilder) (rootArgSlot : Nat) : FlatBuilder × Nat :=
  @QFns.casesOn QSlot QFlatFn a b (fun _ => FlatBuilder × Nat) fs
    (fun {_ _} _ _ body cont =>
      let p1 := b0.allocFnId
      let flatFn : QFlatFn _ _ := fun bCall argSlot =>
        match bCall.lookupMemo p1.2 argSlot with
        | some resSlot => (bCall, resSlot)
        | none =>
            let (bAfter, resSlot) := flattenEExpr (body argSlot) bCall
            (bAfter.insertMemo p1.2 argSlot resSlot, resSlot)
      flattenFnsAt (cont flatFn) p1.1 rootArgSlot)
    (fun _ _ body => flattenEExpr (body rootArgSlot) b0)
termination_by structural fs

/-- Flatten a list of 1-bit safety failure predicates sharing `(State, In)` slot `pairInSlot`. -/
def flattenBadsAt {In State : QType} (pairInSlot : Nat)
    (bads : List (∀ var fn, QFns var fn (.pair State In) .bool))
    (b : FlatBuilder) (accRev : List Nat) : FlatBuilder × List Nat :=
  List.casesOn bads
    (b, accRev.reverse)
    (fun badFn rest =>
      let p1 := flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot
      flattenBadsAt pairInSlot rest p1.1 (p1.2 :: accRev))
termination_by structural bads

/-- Flatten a combinational Quartz `QFns` package into `WordCombModule [a.size] [b.size]`.
Slot `0` is the packed primary input `BitVec a.size`. -/
def flattenQFns {a b : QType} (fs : ∀ var fn, QFns var fn a b) :
    WordCombModule [a.size] [b.size] :=
  let p1 := canonicalizeSlot a (FlatBuilder.init 1) 0
  let p2 := flattenFnsAt (fs QSlot QFlatFn) p1.1 p1.2
  WordModule.ofComb p2.1.toStmts #[p2.2]

/-- Flatten a sequential Quartz module `QSeqModule In State Out` into a first-order
`WordModule [In.size] [State.size] [Out.size]`, lowering `initState : QResetTree State` to
per-bit `latchReset` and `bads` to 1-bit `badSlots`.
Slot `0` is primary input `BitVec In.size`; slot `1` is state register `BitVec State.size`. -/
def flattenQSeq {In State Out : QType} (m : QSeqModule In State Out) :
    WordModule [In.size] [State.size] [Out.size] :=
  let p1 := canonicalizeSlot In (FlatBuilder.init 2) 0
  let p2 := canonicalizeSlot State p1.1 1
  let p3 := p2.1.emit (.concat State.size In.size p2.2 p1.2)
  let p4 := flattenFnsAt (m.step QSlot QFlatFn) p3.1 p3.2
  let totOutSz := State.size + Out.size
  let p5 := p4.1.emit (.extract totOutSz Out.size State.size p4.2)
  let p6 := p5.1.emit (.extract totOutSz 0 Out.size p4.2)
  let p7 := flattenBadsAt p3.2 m.bads p6.1 []
  { latchReset := QResetTree.toLatchResets m.initState
  , stmts := p7.1.toStmts
  , nextRegSlots := #[p5.2]
  , outSlots := #[p6.2]
  , badSlots := p7.2.toArray }

end

public section

private def FlatBuilder.toKey (b : FlatBuilder) :
    List WordOp × Nat × Nat × List ((Nat × Nat) × Nat) :=
  (b.stmtsRev, b.nextSlot, b.nextFnId, b.callMemo)

private theorem FlatBuilder.eq_of_toKey_eq {a b : FlatBuilder} (h : a.toKey = b.toKey) : a = b := by
  cases a; cases b; cases h; rfl

/-- Compact non-exposed decidable equality on `FlatBuilder`. -/
def FlatBuilder.decEq (a b : FlatBuilder) : Decidable (a = b) :=
  if h : a.toKey = b.toKey then isTrue (FlatBuilder.eq_of_toKey_eq h)
  else isFalse fun hab => h (congrArg FlatBuilder.toKey hab)

instance instDecidableEqFlatBuilder : DecidableEq FlatBuilder := FlatBuilder.decEq

instance instReprFlatBuilder : Repr FlatBuilder where
  reprPrec b p := Repr.addAppParen
    (.text s!"FlatBuilder.mk ({b.stmtsRev.length} stmts) {b.nextSlot} {b.nextFnId}") p

end

end LeanQbe.T.Examples.Quartz.Backend
