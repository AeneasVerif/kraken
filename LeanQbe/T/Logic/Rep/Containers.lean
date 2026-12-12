/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Tup
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
public import LeanQbe.T.Logic.Rep.Owned
public import LeanQbe.T.Logic.Rep.Functor
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Representation-Polymorphic C++0 Kernel Containers (`Logic.Rep.Containers`)

Zero-meta representation-polymorphic specifications, layouts, and structural theorems for all 5
C++0 kernel template containers:
1. `optional<T>` (`OptAtPtr`, `OptArgPred`, `optRepSroa`, `optRepMemOnly`, `optNoneSpec`,
   `optSomeSpec`, `optHasValueSpec`, `optValueSpec`, `optValueOrSpec`).
2. `expected<T, E>` (`ExpAtPtr`, `ExpArgPred`, `expRepSroa`, `expOkSpec`, `expErrSpec`,
   `expHasValueSpec`, `expValueSpec`, `expErrorSpec`, `expValueOrSpec`), composing directly with
   `optRepSroa` for nested `expected<optional<u64>, E>`.
3. `span<T>` (`SpanState`, `SpanAt`, `SpanArgPred`, `spanRep`, `spanSizeSpec`, `spanGetSpec`,
   `spanSubspanSpec`, `span_split_at`).
4. Arena-backed `buffer<T>` (`ArenaBufState`, `ArenaBufHdrCells`, `ArenaBufPayload`, `ArenaBufAt`,
   `arenaBufRep`, `arenaBufInitSpec`, `arenaBufPushSpec`, `arenaBufPopSpec`, `arenaBufGetSpec`,
   `arenaBufAsSpanSpec`, slot-carving & region-collapse lemmas).
5. Associative `rb_map<K, V, Cmp>` (`RBColor`, `RBTree`, `find`, `allKeys`, `BstInv`,
   `BlackHeight`, `NoRedRed`, `RbInv`, `entries`, `size`, `insert`, `find_eq_entries_lookup`,
   `entries_sorted`, `size_le_of_rbInv`, `RBNodeLayout`, `RBNodeAt`, `RBTreeMem`, `RBMapState`,
   `rbMapOwnedRep`, `rbMapFindSpec`, `rbMapInsertSpec`, `rbMapDtorSpec`, `RBTreeMem_to_regions`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Core Exposed Container Structures, Layouts & Pure Models -/

@[expose] public section

/-- Logical state of a non-owning contiguous `span<T>` (`(data, xs)`). -/
structure SpanState (α : Type) where
  data : BitVec 64
  xs   : List α

/-- Logical state of an arena-backed `buffer<T>` (`{ T * data; size_t len; size_t cap; }`). -/
structure ArenaBufState (α : Type) where
  data : BitVec 64
  cap  : Nat
  xs   : List α

/-- Node color of a red-black tree. -/
inductive RBColor where
  | red
  | black
  deriving DecidableEq, Repr, Inhabited

/-- Byte encoding of `RBColor` (`0 = black`, `1 = red`). -/
def RBColor.toByte : RBColor → BitVec 8
  | .black => 0#8
  | .red   => 1#8

/-- Pure functional red-black / binary search tree storing `(κ, ν)` entries. -/
inductive RBTree (κ ν : Type) where
  | leaf
  | node (c : RBColor) (l : RBTree κ ν) (k : κ) (v : ν) (r : RBTree κ ν)

/-- True iff the root of `t` is a red node. -/
def RBTree.isRed {κ ν : Type} : RBTree κ ν → Bool
  | .node .red _ _ _ _ => true
  | _ => false

/-- BST lookup under strict weak ordering `lt`. -/
def RBTree.find {κ ν : Type} (lt : κ → κ → Bool) : RBTree κ ν → κ → Option ν
  | .leaf, _ => none
  | .node _ l k' v r, k =>
    if lt k k' then l.find lt k
    else if lt k' k then r.find lt k
    else some v

/-- Predicate holding on every key in `t`. -/
def RBTree.allKeys {κ ν : Type} (P : κ → Prop) : RBTree κ ν → Prop
  | .leaf => True
  | .node _ l k _ r => P k ∧ l.allKeys P ∧ r.allKeys P

/-- Strict weak order BST invariant on `RBTree κ ν`. -/
def RBTree.BstInv {κ ν : Type} (lt : κ → κ → Bool) : RBTree κ ν → Prop
  | .leaf => True
  | .node _ l k _ r =>
    l.allKeys (fun x => lt x k = true) ∧
    r.allKeys (fun x => lt k x = true) ∧
    l.BstInv lt ∧
    r.BstInv lt

/-- Uniform black-height invariant of `RBTree κ ν`. -/
inductive RBTree.BlackHeight {κ ν : Type} : RBTree κ ν → Nat → Prop
  | leaf : BlackHeight .leaf 0
  | red {l r : RBTree κ ν} {k : κ} {v : ν} {bh : Nat} :
      BlackHeight l bh → BlackHeight r bh →
      BlackHeight (.node .red l k v r) bh
  | black {l r : RBTree κ ν} {k : κ} {v : ν} {bh : Nat} :
      BlackHeight l bh → BlackHeight r bh →
      BlackHeight (.node .black l k v r) (bh + 1)

/-- No red node has a red child. -/
def RBTree.NoRedRed {κ ν : Type} : RBTree κ ν → Prop
  | .leaf => True
  | .node .red l _ _ r =>
    l.isRed = false ∧ r.isRed = false ∧ l.NoRedRed ∧ r.NoRedRed
  | .node .black l _ _ r => l.NoRedRed ∧ r.NoRedRed

/-- Full red-black tree invariant (BST ordering, black root, no red-red, uniform black height). -/
def RBTree.RbInv {κ ν : Type} (lt : κ → κ → Bool) (t : RBTree κ ν) : Prop :=
  t.BstInv lt ∧ t.isRed = false ∧ t.NoRedRed ∧ ∃ bh, t.BlackHeight bh

/-- In-order traversal of `(key, val)` entries. -/
def RBTree.entries {κ ν : Type} : RBTree κ ν → List (κ × ν)
  | .leaf => []
  | .node _ l k v r => l.entries ++ [(k, v)] ++ r.entries

/-- Number of nodes in `t`. -/
def RBTree.size {κ ν : Type} : RBTree κ ν → Nat
  | .leaf => 0
  | .node _ l _ _ r => l.size + 1 + r.size

/-- Functional BST insertion preserving `BstInv` (updating value in place on equivalent keys). -/
def RBTree.insert {κ ν : Type} (lt : κ → κ → Bool) : RBTree κ ν → κ → ν → RBTree κ ν
  | .leaf, k, v => .node .black .leaf k v .leaf
  | .node c l k' v' r, k, v =>
    if lt k k' then .node c (l.insert lt k v) k' v' r
    else if lt k' k then .node c l k' v' (r.insert lt k v)
    else .node c l k' v r

/-- SysV LP64 field offsets and size/alignment for `struct Node { K; V; Node* l,r,p; u8 color; }`.
-/
structure RBNodeLayout where
  keyOff    : Nat
  valOff    : Nat
  leftOff   : Nat
  rightOff  : Nat
  parentOff : Nat
  colorOff  : Nat
  nodeSize  : Nat
  nodeAlign : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Compute exact SysV LP64 layout of `struct Node` from key and value `BytesRep`s. -/
def RBNodeLayout.ofReps {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) : RBNodeLayout :=
  let valOff := alignUp RK.size RV.align
  let leftOff := alignUp (valOff + RV.size) 8
  let rightOff := leftOff + 8
  let parentOff := leftOff + 16
  let colorOff := leftOff + 24
  let nodeAlign := Nat.lcm (Nat.lcm RK.align RV.align) 8
  let nodeSize := alignUp (colorOff + 1) nodeAlign
  { keyOff := 0, valOff, leftOff, rightOff, parentOff, colorOff, nodeSize, nodeAlign }

/-- Structural validity of `RBNodeLayout` for key size `kSz` and value size `vSz`. -/
def RBNodeLayout.Valid (lay : RBNodeLayout) (kSz vSz : Nat) : Prop :=
  lay.keyOff = 0 ∧
  kSz ≤ lay.valOff ∧
  lay.valOff + vSz ≤ lay.leftOff ∧
  lay.rightOff = lay.leftOff + 8 ∧
  lay.parentOff = lay.leftOff + 16 ∧
  lay.colorOff = lay.leftOff + 24 ∧
  lay.colorOff + 1 ≤ lay.nodeSize ∧
  lay.nodeSize ≤ 2 ^ 64

/-- Logical state of a heap-allocated `rb_map<K, V, Cmp>`. -/
structure RBMapState (κ ν : Type) where
  root  : BitVec 64
  tree  : RBTree κ ν
  addrs : List (BitVec 64)

/-- Sequentially erase a list of node addresses from `LiveAllocMap`. -/
def LiveAllocMap.eraseList (L : LiveAllocMap) : List (BitVec 64) → LiveAllocMap
  | [] => L
  | p :: ps => (L.erase p).eraseList ps

/-- Well-formedness linking `RBMapState κ ν` to `LiveAllocMap` and fixed node size `nodeSize`. -/
def RBMapWf {κ ν : Type} (nodeSize : Nat) (live : LiveAllocMap) (st : RBMapState κ ν) : Prop :=
  st.addrs.length = st.tree.size ∧
  st.tree.size < 2 ^ 64 ∧
  st.addrs.Nodup ∧
  (st.root = 0#64 → st.tree = .leaf ∧ st.addrs = []) ∧
  ∀ p ∈ st.addrs, live p = some nodeSize

/-- Separating conjunction of equal-sized uninitialized `region` blocks for a list of addresses. -/
def regionsList (sz : Nat) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps => region p sz ⋆ regionsList sz ps

end

/-! ## 2. Proof Helpers for Exposed Container Constructors -/

public section

theorem opt_size_pos {a s : Nat} (hs : 0 < s) : 0 < a + s :=
  Nat.add_pos_right a hs

theorem opt_align_dvd_size {a s : Nat} (hdvd : a ∣ s) : a ∣ a + s :=
  Nat.dvd_add (Nat.dvd_refl a) hdvd

theorem exp_size_pos {a₁ s₁ a₂ s₂ : Nat} (ha₁ : 0 < a₁) (hs₂ : 0 < s₂) (ha₂ : 0 < a₂) :
    0 < alignUp (alignUp (a₁ + s₁) a₂ + s₂) (Nat.lcm a₁ a₂) :=
  alignUp_pos (by omega) (lcm_pos ha₁ ha₂)

theorem wf_moved_rbMap {κ ν : Type} (nodeSize : Nat) (live : LiveAllocMap) (st : RBMapState κ ν)
    (hm : st.root = 0#64 ∧ st.tree = .leaf ∧ st.addrs = []) :
    RBMapWf nodeSize live st := by
  rcases st with ⟨root, tree, addrs⟩
  rcases hm with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, by change 0 < 2 ^ 64; decide, List.nodup_nil,
    fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩

theorem drop_moved_rbMap {κ ν : Type} (live : LiveAllocMap) (st : RBMapState κ ν)
    (hm : st.root = 0#64 ∧ st.tree = .leaf ∧ st.addrs = []) :
    live = live.eraseList st.addrs := by
  rw [hm.2.2]
  rfl

end

/-! ## 3. Exposed Container Representations & Polymorphic Contracts -/

@[expose] public section

/-! ### 3.1 `optional<T>` -/

/-- SROA argument predicate for `optional<T>` matching `StdTypes.lean` (`[.bool] ++ R.abi.valTys`).
-/
def OptArgPred {α : Type} (R : Rep α) :
    Tup Val (.bool :: R.abi.valTys) → Option α → Mem 64 → Prop
  | (hasVal, _), none => pureSep (hasVal = false)
  | (hasVal, vArgs), some a => pureSep (hasVal = true) ⋆ R.argPred vArgs a

/-- SysV LP64 in-memory layout `{ u8 has_val; pad; T val; }` for `optional<T>`. -/
def OptAtPtr {α : Type} (R : Rep α) (p : BitVec 64) : Option α → Mem 64 → Prop
  | none =>
    cell (t := .bool) p false ⋆
    region (p + 1#64) (R.align - 1) ⋆
    region (p + BitVec.ofNat 64 R.align) R.size
  | some a =>
    cell (t := .bool) p true ⋆
    region (p + 1#64) (R.align - 1) ⋆
    R.atPtr (p + BitVec.ofNat 64 R.align) a

/-- SROA `Rep (Option α)` (`abi = .sroa (.bool :: R.abi.valTys)`). -/
def optRepSroa {α : Type} (R : Rep α) (_hNotMem : R.abi ≠ .memOnly) : Rep (Option α) where
  size := R.align + R.size
  align := R.align
  abi := .sroa (.bool :: R.abi.valTys)
  atPtr := OptAtPtr R
  argPred := OptArgPred R
  size_pos := opt_size_pos R.size_pos
  align_pos := R.align_pos
  align_dvd_size := opt_align_dvd_size R.align_dvd_size
  memOnly_argPred := fun h _ _ => nomatch_sroa_memOnly h

/-- Memory-only `Rep (Option α)` (`{ u8 has_val; pad; T val; }` passed by pointer). -/
def optRepMemOnly {α : Type} (R : Rep α) : Rep (Option α) where
  size := R.align + R.size
  align := R.align
  abi := .memOnly
  atPtr := OptAtPtr R
  argPred := fun vs o => OptAtPtr R vs.1 o
  size_pos := opt_size_pos R.size_pos
  align_pos := R.align_pos
  align_dvd_size := opt_align_dvd_size R.align_dvd_size
  memOnly_argPred := memOnly_argPred_refl (OptAtPtr R)

/-- Polymorphic contract for `optional<T>::none()` (`std::nullopt`). -/
def optNoneSpec {α : Type} (R : Rep α) (_hNotMem : R.abi ≠ .memOnly) :
    Spec [] (.bool :: R.abi.valTys) :=
  fun () m Q _ =>
    ∃ (R_fr : Mem 64 → Prop),
      R_fr m ∧
      ∀ r m', (OptArgPred R r none ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for `optional<T>::some(T v)`. -/
def optSomeSpec {α : Type} (R : Rep α) (_hNotMem : R.abi ≠ .memOnly) :
    Spec R.abi.valTys (.bool :: R.abi.valTys) :=
  fun vArgs m Q _ =>
    ∃ (a : α) (R_fr : Mem 64 → Prop),
      (R.argPred vArgs a ⋆ R_fr) m ∧
      ∀ r m', (OptArgPred R r (some a) ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for `optional<T>::has_value() const`. -/
def optHasValueSpec {α : Type} (R : Rep α) (_hNotMem : R.abi ≠ .memOnly) :
    Spec (.bool :: R.abi.valTys) [.bool] :=
  fun oArgs m Q _ =>
    ∃ (o : Option α) (R_fr : Mem 64 → Prop),
      (OptArgPred R oArgs o ⋆ R_fr) m ∧
      ∀ b m', b = o.isSome → (OptArgPred R oArgs o ⋆ R_fr) m' → Q (b, ()) m'

/-- Polymorphic contract for checked `optional<T>::value()` (`o = some a`). -/
def optValueSpec {α : Type} (R : Rep α) (_hNotMem : R.abi ≠ .memOnly) :
    Spec (.bool :: R.abi.valTys) R.abi.valTys :=
  fun oArgs m Q _ =>
    ∃ (a : α) (R_fr : Mem 64 → Prop),
      (OptArgPred R oArgs (some a) ⋆ R_fr) m ∧
      ∀ r m', (R.argPred r a ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for `optional<T>::value_or(T d)` (linearly preserving unused `d`). -/
def optValueOrSpec {α : Type} (R : Rep α) (_hNotMem : R.abi ≠ .memOnly) :
    Spec ((.bool :: R.abi.valTys) ++ R.abi.valTys) R.abi.valTys :=
  fun args m Q _ =>
    let (oArgs, dArgs) := Tup.split (as := .bool :: R.abi.valTys) args
    ∃ (o : Option α) (d : α) (R_fr : Mem 64 → Prop),
      (OptArgPred R oArgs o ⋆ R.argPred dArgs d ⋆ R_fr) m ∧
      ∀ r m',
        (R.argPred r (o.getD d) ⋆ (if o.isSome then R.argPred dArgs d else emp) ⋆ R_fr) m' →
        Q r m'

/-! ### 3.2 `expected<T, E>` -/

/-- SROA argument predicate for `expected<T, E>` (`[.bool] ++ RV.abi.valTys ++ RE.abi.valTys`),
composing cleanly with `optRepSroa` for nested `expected<optional<T>, E>`. -/
def ExpArgPred {α ε : Type} (RV : Rep α) (RE : Rep ε) :
    Tup Val (.bool :: (RV.abi.valTys ++ RE.abi.valTys)) → Except ε α → Mem 64 → Prop
  | (isOk, rest), .ok a =>
    let (vArgs, _) := Tup.split (as := RV.abi.valTys) rest
    pureSep (isOk = true) ⋆ RV.argPred vArgs a
  | (isOk, rest), .error e =>
    let (_, eArgs) := Tup.split (as := RV.abi.valTys) rest
    pureSep (isOk = false) ⋆ RE.argPred eArgs e

/-- SysV LP64 in-memory layout `{ u8 ok; pad1; T val; pad2; E err; pad3; }` for `expected<T, E>`.
-/
def ExpAtPtr {α ε : Type} (RV : Rep α) (RE : Rep ε) (p : BitVec 64) :
    Except ε α → Mem 64 → Prop :=
  let al := Nat.lcm RV.align RE.align
  let valOff := RV.align
  let errOff := alignUp (valOff + RV.size) RE.align
  let sz := alignUp (errOff + RE.size) al
  fun ex =>
    match ex with
    | .ok a =>
      cell (t := .bool) p true ⋆
      region (p + 1#64) (valOff - 1) ⋆
      RV.atPtr (p + BitVec.ofNat 64 valOff) a ⋆
      region (p + BitVec.ofNat 64 (valOff + RV.size)) (errOff - (valOff + RV.size)) ⋆
      region (p + BitVec.ofNat 64 errOff) RE.size ⋆
      region (p + BitVec.ofNat 64 (errOff + RE.size)) (sz - (errOff + RE.size))
    | .error e =>
      cell (t := .bool) p false ⋆
      region (p + 1#64) (valOff - 1) ⋆
      region (p + BitVec.ofNat 64 valOff) RV.size ⋆
      region (p + BitVec.ofNat 64 (valOff + RV.size)) (errOff - (valOff + RV.size)) ⋆
      RE.atPtr (p + BitVec.ofNat 64 errOff) e ⋆
      region (p + BitVec.ofNat 64 (errOff + RE.size)) (sz - (errOff + RE.size))

/-- SROA `Rep (Except ε α)` (`abi = .sroa (.bool :: (RV.abi.valTys ++ RE.abi.valTys))`). -/
def expRepSroa {α ε : Type} (RV : Rep α) (RE : Rep ε) : Rep (Except ε α) :=
  let al := Nat.lcm RV.align RE.align
  let valOff := RV.align
  let errOff := alignUp (valOff + RV.size) RE.align
  let sz := alignUp (errOff + RE.size) al
  { size := sz
    align := al
    abi := .sroa (.bool :: (RV.abi.valTys ++ RE.abi.valTys))
    atPtr := ExpAtPtr RV RE
    argPred := ExpArgPred RV RE
    size_pos := exp_size_pos RV.align_pos RE.size_pos RE.align_pos
    align_pos := lcm_pos RV.align_pos RE.align_pos
    align_dvd_size := alignUp_dvd (errOff + RE.size) al
    memOnly_argPred := fun h _ _ => nomatch_sroa_memOnly h }

/-- Polymorphic contract for `expected<T, E>::ok(T v)`. -/
def expOkSpec {α ε : Type} (RV : Rep α) (RE : Rep ε) :
    Spec RV.abi.valTys (.bool :: (RV.abi.valTys ++ RE.abi.valTys)) :=
  fun vArgs m Q _ =>
    ∃ (a : α) (R_fr : Mem 64 → Prop),
      (RV.argPred vArgs a ⋆ R_fr) m ∧
      ∀ r m', (ExpArgPred RV RE r (.ok a) ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for `expected<T, E>::err(E e)`. -/
def expErrSpec {α ε : Type} (RV : Rep α) (RE : Rep ε) :
    Spec RE.abi.valTys (.bool :: (RV.abi.valTys ++ RE.abi.valTys)) :=
  fun eArgs m Q _ =>
    ∃ (e : ε) (R_fr : Mem 64 → Prop),
      (RE.argPred eArgs e ⋆ R_fr) m ∧
      ∀ r m', (ExpArgPred RV RE r (.error e) ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for `expected<T, E>::has_value()` / `is_ok() const`. -/
def expHasValueSpec {α ε : Type} (RV : Rep α) (RE : Rep ε) :
    Spec (.bool :: (RV.abi.valTys ++ RE.abi.valTys)) [.bool] :=
  fun exArgs m Q _ =>
    ∃ (ex : Except ε α) (R_fr : Mem 64 → Prop),
      (ExpArgPred RV RE exArgs ex ⋆ R_fr) m ∧
      ∀ b m', b = ex.isOk → (ExpArgPred RV RE exArgs ex ⋆ R_fr) m' → Q (b, ()) m'

/-- Polymorphic contract for checked `expected<T, E>::value()` (`ex = .ok a`). -/
def expValueSpec {α ε : Type} (RV : Rep α) (RE : Rep ε) :
    Spec (.bool :: (RV.abi.valTys ++ RE.abi.valTys)) RV.abi.valTys :=
  fun exArgs m Q _ =>
    ∃ (a : α) (R_fr : Mem 64 → Prop),
      (ExpArgPred RV RE exArgs (.ok a) ⋆ R_fr) m ∧
      ∀ r m', (RV.argPred r a ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for checked `expected<T, E>::error()` (`ex = .error e`). -/
def expErrorSpec {α ε : Type} (RV : Rep α) (RE : Rep ε) :
    Spec (.bool :: (RV.abi.valTys ++ RE.abi.valTys)) RE.abi.valTys :=
  fun exArgs m Q _ =>
    ∃ (e : ε) (R_fr : Mem 64 → Prop),
      (ExpArgPred RV RE exArgs (.error e) ⋆ R_fr) m ∧
      ∀ r m', (RE.argPred r e ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for `expected<T, E>::value_or(T d)` (linearly preserving unused branch).
-/
def expValueOrSpec {α ε : Type} (RV : Rep α) (RE : Rep ε) :
    Spec ((.bool :: (RV.abi.valTys ++ RE.abi.valTys)) ++ RV.abi.valTys) RV.abi.valTys :=
  fun args m Q _ =>
    let (exArgs, dArgs) := Tup.split (as := .bool :: (RV.abi.valTys ++ RE.abi.valTys)) args
    ∃ (ex : Except ε α) (d : α) (R_fr : Mem 64 → Prop),
      (ExpArgPred RV RE exArgs ex ⋆ RV.argPred dArgs d ⋆ R_fr) m ∧
      ∀ r m',
        let out := match ex with | .ok a => a | .error _ => d
        let rem := match ex with
          | .ok _ => RV.argPred dArgs d
          | .error e => RE.argPred (Tup.split (as := RV.abi.valTys) exArgs.2).2 e
        (RV.argPred r out ⋆ rem ⋆ R_fr) m' → Q r m'

/-! ### 3.3 `span<T>` -/

/-- 16-byte in-memory `span<T>` header + contiguous element array `arrayBy R s.data s.xs`,
requiring `s.xs.length < 2 ^ 64` so the 64-bit length cell never wraps. -/
def SpanAt {α : Type} (R : Rep α) (p : BitVec 64) (s : SpanState α) : Mem 64 → Prop :=
  pureSep (s.xs.length < 2 ^ 64) ⋆
    cell64 p s.data ⋆
    cell64 (p + 8#64) (BitVec.ofNat 64 s.xs.length) ⋆
    arrayBy R s.data s.xs

/-- SROA `[i64, i64]` (`(ptr, len)`) argument predicate for `span<T>`. -/
def SpanArgPred {α : Type} (R : Rep α) (vs : Tup Val [i64, i64]) (s : SpanState α) :
    Mem 64 → Prop :=
  pureSep (vs.1 = s.data ∧ vs.2.1.toNat = s.xs.length) ⋆ arrayBy R s.data s.xs

/-- 16-byte `.sroa [i64, i64]` `Rep (SpanState α)` matching `StdTypes.lean`. -/
def spanRep {α : Type} (R : Rep α) : Rep (SpanState α) where
  size := 16
  align := 8
  abi := .sroa [i64, i64]
  atPtr := SpanAt R
  argPred := SpanArgPred R
  size_pos := by decide
  align_pos := by decide
  align_dvd_size := ⟨2, rfl⟩
  memOnly_argPred := fun h _ _ => nomatch_sroa_memOnly h

/-- Polymorphic contract for `span<T>::size() const`. -/
def spanSizeSpec {α : Type} (R : Rep α) : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (s : SpanState α) (R_fr : Mem 64 → Prop),
      (SpanArgPred R args s ⋆ R_fr) m ∧
      ∀ lenW m',
        lenW.toNat = s.xs.length →
        (SpanArgPred R args s ⋆ R_fr) m' →
        Q (lenW, ()) m'

/-- Polymorphic contract for `span<T>::get(u64 idx)` across `.regHandle`, `.sroa`, `.memOnly`. -/
def spanGetSpec {α : Type} (R : Rep α) :
    Spec (i64 :: i64 :: i64 :: R.abi.outParamTys) R.abi.retTys :=
  fun args m Q _ =>
    let pData := args.1
    let len := args.2.1
    let idx := args.2.2.1
    let outs := args.2.2.2
    ∃ (s : SpanState α) (R_fr : Mem 64 → Prop),
      R.Fits s.data s.xs.length ∧
      idx.toNat < s.xs.length ∧
      (SpanArgPred R (pData, len, ()) s ⋆ R.outSlot outs ⋆ R_fr) m ∧
      ∀ r m',
        R.retPost (R.outPtrOf outs)
          (fun a => pureSep (s.xs[idx.toNat]? = some a) ⋆
            SpanArgPred R (pData, len, ()) s ⋆ R_fr) r m' →
        Q r m'

/-- Polymorphic contract for `span<T>::subspan(u64 off, u64 cnt)` framing prefix and suffix. -/
def spanSubspanSpec {α : Type} (R : Rep α) : Spec [i64, i64, i64, i64] [i64, i64] :=
  fun (pData, len, off, cnt, ()) m Q _ =>
    ∃ (s : SpanState α) (R_fr : Mem 64 → Prop),
      R.Fits s.data s.xs.length ∧
      off.toNat + cnt.toNat ≤ s.xs.length ∧
      (SpanArgPred R (pData, len, ()) s ⋆ R_fr) m ∧
      ∀ r m',
        let sub : SpanState α :=
          ⟨s.data + BitVec.ofNat 64 (R.size * off.toNat), (s.xs.drop off.toNat).take cnt.toNat⟩
        (SpanArgPred R r sub ⋆
          arrayBy R s.data (s.xs.take off.toNat) ⋆
          arrayBy R (s.data + BitVec.ofNat 64 (R.size * (off.toNat + cnt.toNat)))
            (s.xs.drop (off.toNat + cnt.toNat)) ⋆
          R_fr) m' →
        Q r m'

/-! ### 3.4 Arena-Backed `buffer<T>` -/

/-- 24-byte header cells `{ T * data; size_t len; size_t cap; }` of an arena-backed `buffer<T>`. -/
def ArenaBufHdrCells {α : Type} (p : BitVec 64) (st : ArenaBufState α) : Mem 64 → Prop :=
  cell64 p st.data ⋆
    cell64 (p + 8#64) (BitVec.ofNat 64 st.xs.length) ⋆
    cell64 (p + 16#64) (BitVec.ofNat 64 st.cap)

/-- Backing arena payload of `buffer<T>`: initialized prefix `xs` + slack capacity up to `cap`. -/
def ArenaBufPayload {α : Type} (R : BytesRep α) (st : ArenaBufState α) : Mem 64 → Prop :=
  arrayBySlack R.toRep st.cap st.data st.xs

/-- Full in-memory predicate of an arena-backed `buffer<T>` at `p`. -/
def ArenaBufAt {α : Type} (R : BytesRep α) (p : BitVec 64) (st : ArenaBufState α) :
    Mem 64 → Prop :=
  ArenaBufHdrCells p st ⋆ ArenaBufPayload R st

/-- 3-GPR `.sroa [i64, i64, i64]` argument predicate `(data, len, cap)` for `buffer<T>`. -/
def ArenaBufArgPred {α : Type} (R : BytesRep α) (vs : Tup Val [i64, i64, i64])
    (st : ArenaBufState α) : Mem 64 → Prop :=
  pureSep (vs.1 = st.data ∧ vs.2.1 = BitVec.ofNat 64 st.xs.length ∧
    vs.2.2.1 = BitVec.ofNat 64 st.cap) ⋆
  ArenaBufPayload R st

/-- Pure well-formedness invariant of `ArenaBufState α`. -/
def ArenaBufWf {α : Type} (R : BytesRep α) (st : ArenaBufState α) : Prop :=
  st.xs.length ≤ st.cap ∧ st.cap < 2 ^ 64 ∧ R.toRep.Fits st.data st.cap

/-- 24-byte `.sroa [i64, i64, i64]` `Rep (ArenaBufState α)` for arena-backed `buffer<T>`. -/
def arenaBufRep {α : Type} (R : BytesRep α) : Rep (ArenaBufState α) where
  size := 24
  align := 8
  abi := .sroa [i64, i64, i64]
  atPtr := ArenaBufAt R
  argPred := ArenaBufArgPred R
  size_pos := by decide
  align_pos := by decide
  align_dvd_size := ⟨3, rfl⟩
  memOnly_argPred := fun h _ _ => nomatch_sroa_memOnly h

/-- Polymorphic contract for initializing an arena-backed `buffer<T>(T * data, u64 cap)`. -/
def arenaBufInitSpec {α : Type} (R : BytesRep α) : Spec [i64, i64] [i64, i64, i64] :=
  fun (data, capW, ()) m Q _ =>
    ∃ (R_fr : Mem 64 → Prop),
      R.toRep.Fits data capW.toNat ∧
      (region data (R.size * capW.toNat) ⋆ R_fr) m ∧
      ∀ r m', (ArenaBufArgPred R r ⟨data, capW.toNat, []⟩ ⋆ R_fr) m' → Q r m'

/-- Polymorphic contract for SROA `buffer<T>::push(v)` returning `(ok, data, len', cap)`. -/
def arenaBufPushSpec {α : Type} (R : BytesRep α) :
    Spec ([i64, i64, i64] ++ R.abi.valTys) [.bool, i64, i64, i64] :=
  fun args m Q _ =>
    let (bArgs, vArgs) := Tup.split (as := [i64, i64, i64]) args
    ∃ (st : ArenaBufState α) (v : α) (R_fr : Mem 64 → Prop),
      ArenaBufWf R st ∧
      (ArenaBufArgPred R bArgs st ⋆ R.argPred vArgs v ⋆ R_fr) m ∧
      ∀ ok bArgs' m',
        let st' : ArenaBufState α :=
          { st with xs := if st.xs.length < st.cap then st.xs ++ [v] else st.xs }
        ok = decide (st.xs.length < st.cap) →
        (ArenaBufArgPred R bArgs' st' ⋆ R.argPred vArgs v ⋆ R_fr) m' →
        Q (ok, bArgs') m'

/-- Polymorphic contract for SROA `buffer<T>::pop()` returning `(ok, data, len', cap)`. -/
def arenaBufPopSpec {α : Type} (R : BytesRep α) :
    Spec [i64, i64, i64] [.bool, i64, i64, i64] :=
  fun bArgs m Q _ =>
    ∃ (st : ArenaBufState α) (R_fr : Mem 64 → Prop),
      ArenaBufWf R st ∧
      (ArenaBufArgPred R bArgs st ⋆ R_fr) m ∧
      ∀ ok bArgs' m',
        let st' : ArenaBufState α := { st with xs := st.xs.take (st.xs.length - 1) }
        ok = decide (0 < st.xs.length) →
        (ArenaBufArgPred R bArgs' st' ⋆ R_fr) m' →
        Q (ok, bArgs') m'

/-- Polymorphic contract for `buffer<T>::get(u64 idx)` across `.regHandle`, `.sroa`, `.memOnly`.
-/
def arenaBufGetSpec {α : Type} (R : BytesRep α) :
    Spec (i64 :: i64 :: i64 :: i64 :: R.abi.outParamTys) R.abi.retTys :=
  fun args m Q _ =>
    let bArgs : Tup Val [i64, i64, i64] := (args.1, args.2.1, args.2.2.1, ())
    let idx := args.2.2.2.1
    let outs := args.2.2.2.2
    ∃ (st : ArenaBufState α) (R_fr : Mem 64 → Prop),
      ArenaBufWf R st ∧
      idx.toNat < st.xs.length ∧
      (ArenaBufArgPred R bArgs st ⋆ R.toRep.outSlot outs ⋆ R_fr) m ∧
      ∀ r m',
        R.toRep.retPost (R.toRep.outPtrOf outs)
          (fun a => pureSep (st.xs[idx.toNat]? = some a) ⋆
            ArenaBufArgPred R bArgs st ⋆ R_fr) r m' →
        Q r m'

/-- Polymorphic contract for `buffer<T>::as_span()` exposing `SpanArgPred` framed by slack. -/
def arenaBufAsSpanSpec {α : Type} (R : BytesRep α) : Spec [i64, i64, i64] [i64, i64] :=
  fun bArgs m Q _ =>
    ∃ (st : ArenaBufState α) (R_fr : Mem 64 → Prop),
      ArenaBufWf R st ∧
      (ArenaBufArgPred R bArgs st ⋆ R_fr) m ∧
      ∀ r m',
        (SpanArgPred R.toRep r ⟨st.data, st.xs⟩ ⋆
          region (st.data + BitVec.ofNat 64 (R.size * st.xs.length))
            (R.size * (st.cap - st.xs.length)) ⋆
          R_fr) m' →
        Q r m'

/-! ### 3.5 Associative `rb_map<K, V, Cmp>` -/

/-- Exact spatial layout of one red-black tree node at `p` under `lay : RBNodeLayout`. -/
def RBNodeAt {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (p : BitVec 64) (c : RBColor) (k : κ) (v : ν)
    (pL pR pPar : BitVec 64) : Mem 64 → Prop :=
  RK.atPtr (p + BitVec.ofNat 64 lay.keyOff) k ⋆
  region (p + BitVec.ofNat 64 (lay.keyOff + RK.size)) (lay.valOff - (lay.keyOff + RK.size)) ⋆
  RV.atPtr (p + BitVec.ofNat 64 lay.valOff) v ⋆
  region (p + BitVec.ofNat 64 (lay.valOff + RV.size)) (lay.leftOff - (lay.valOff + RV.size)) ⋆
  cell64 (p + BitVec.ofNat 64 lay.leftOff) pL ⋆
  cell64 (p + BitVec.ofNat 64 lay.rightOff) pR ⋆
  cell64 (p + BitVec.ofNat 64 lay.parentOff) pPar ⋆
  cell (t := i8) (p + BitVec.ofNat 64 lay.colorOff) c.toByte ⋆
  region (p + BitVec.ofNat 64 (lay.colorOff + 1)) (lay.nodeSize - (lay.colorOff + 1))

/-- Inductive separating-conjunction spatial predicate for an allocated `RBTree κ ν`, tracking
every allocated node pointer in `addrs : List (BitVec 64)` for 0-leak teardown. -/
def RBTreeMem {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout) :
    BitVec 64 → BitVec 64 → RBTree κ ν → List (BitVec 64) → Mem 64 → Prop
  | _, p, .leaf, addrs => pureSep (p = 0#64 ∧ addrs = [])
  | parent, p, .node c l k v r, addrs =>
    fun m =>
      ∃ (pL pR : BitVec 64) (aL aR : List (BitVec 64)),
        p ≠ 0#64 ∧
        addrs = p :: (aL ++ aR) ∧
        (RBNodeAt RK RV lay p c k v pL pR parent ⋆
          RBTreeMem RK RV lay p pL l aL ⋆
          RBTreeMem RK RV lay p pR r aR) m

/-- 24-byte header `{ void * heap; Node * root; size_t size; }` of `rb_map<K, V, Cmp>`. -/
def rbMapHdrCells {κ ν : Type} (hHeap p : BitVec 64) (st : RBMapState κ ν) : Mem 64 → Prop :=
  cell64 p hHeap ⋆
    cell64 (p + 8#64) st.root ⋆
    cell64 (p + 16#64) (BitVec.ofNat 64 st.tree.size)

/-- Spatial in-memory predicate of `rb_map<K, V, Cmp>` at `p`. -/
def rbMapAtPtr {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (hHeap p : BitVec 64) (st : RBMapState κ ν) : Mem 64 → Prop :=
  rbMapHdrCells hHeap p st ⋆ RBTreeMem RK RV lay 0#64 st.root st.tree st.addrs

/-- 3-GPR `.sroa [i64, i64, i64]` argument predicate `(heap, root, size)` of `rb_map`. -/
def rbMapArgPred {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (hHeap : BitVec 64) (vs : Tup Val [i64, i64, i64]) (st : RBMapState κ ν) : Mem 64 → Prop :=
  pureSep (vs.1 = hHeap ∧ vs.2.1 = st.root ∧ vs.2.2.1 = BitVec.ofNat 64 st.tree.size) ⋆
  RBTreeMem RK RV lay 0#64 st.root st.tree st.addrs

/-- `.sroa [i64, i64, i64]` `OwnedRep` for `rb_map<K, V, Cmp>` with 0-leak `LiveAllocMap`
teardown over `st.addrs`. -/
def rbMapOwnedRep {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (res : LiveAllocMap → Mem 64 → Prop) (hHeap : BitVec 64) :
    OwnedRep (RBMapState κ ν) LiveAllocMap where
  rep := {
    size := 24
    align := 8
    abi := .sroa [i64, i64, i64]
    atPtr := rbMapAtPtr RK RV lay hHeap
    argPred := rbMapArgPred RK RV lay hHeap
    size_pos := by decide
    align_pos := by decide
    align_dvd_size := ⟨3, rfl⟩
    memOnly_argPred := fun h _ _ => nomatch_sroa_memOnly h
  }
  res := res
  wf := RBMapWf lay.nodeSize
  movedVal := fun st => st.root = 0#64 ∧ st.tree = .leaf ∧ st.addrs = []
  dropRel := fun live st live' => live' = live.eraseList st.addrs
  wf_moved := wf_moved_rbMap lay.nodeSize
  drop_moved_noop := drop_moved_rbMap
  copyRel? := none

/-- Polymorphic contract for `rb_map<K, V, Cmp>::find(K k)` returning `optional<V>` via
`OptArgPred RV.toRep`. -/
def rbMapFindSpec {γ κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (C : CmpSpec γ κ) (c : γ) (res : LiveAllocMap → Mem 64 → Prop) (hHeap : BitVec 64)
    (_hNotMem : RV.abi ≠ .memOnly) :
    Spec ([i64, i64, i64] ++ RK.abi.valTys) (.bool :: RV.abi.valTys) :=
  fun args m Q _ =>
    let (mapArgs, kArgs) := Tup.split (as := [i64, i64, i64]) args
    let O := rbMapOwnedRep RK RV lay res hHeap
    ∃ (live : LiveAllocMap) (st : RBMapState κ ν) (k : κ) (R_fr : Mem 64 → Prop),
      RBMapWf lay.nodeSize live st ∧
      st.tree.BstInv (C.lt c) ∧
      (res live ⋆ O.rep.argPred mapArgs st ⋆ RK.argPred kArgs k ⋆ R_fr) m ∧
      ∀ r m',
        (OptArgPred RV.toRep r (st.tree.find (C.lt c) k) ⋆
          res live ⋆ O.rep.argPred mapArgs st ⋆ RK.argPred kArgs k ⋆ R_fr) m' →
        Q r m'

/-- Polymorphic contract for `rb_map<K, V, Cmp>::insert(K k, V v)` (covers both plain BST insert
and self-balancing RB rotations via extensional `find` postconditions). -/
def rbMapInsertSpec {γ κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (C : CmpSpec γ κ) (c : γ) (res : LiveAllocMap → Mem 64 → Prop) (hHeap : BitVec 64) :
    Spec ([i64, i64, i64] ++ (RK.abi.valTys ++ RV.abi.valTys)) [i64, i64, i64] :=
  fun args m Q _ =>
    let (mapArgs, kvArgs) := Tup.split (as := [i64, i64, i64]) args
    let (kArgs, vArgs) := Tup.split (as := RK.abi.valTys) kvArgs
    let O := rbMapOwnedRep RK RV lay res hHeap
    ∃ (live : LiveAllocMap) (st : RBMapState κ ν) (k : κ) (v : ν) (R_fr : Mem 64 → Prop),
      RBMapWf lay.nodeSize live st ∧
      st.tree.BstInv (C.lt c) ∧
      (res live ⋆ O.rep.argPred mapArgs st ⋆ RK.argPred kArgs k ⋆ RV.argPred vArgs v ⋆ R_fr) m ∧
      ∀ mapArgs' m',
        (∃ (live' : LiveAllocMap) (st' : RBMapState κ ν),
          RBMapWf lay.nodeSize live' st' ∧
          st'.tree.BstInv (C.lt c) ∧
          st'.tree.find (C.lt c) k = some v ∧
          (∀ k', (C.lt c k k' = true ∨ C.lt c k' k = true) →
            st'.tree.find (C.lt c) k' = st.tree.find (C.lt c) k') ∧
          (((st.tree.find (C.lt c) k).isSome ∧
              live' = live ∧
              st'.addrs.Perm st.addrs) ∨
            (st.tree.find (C.lt c) k = none ∧
              ∃ pNew : BitVec 64, pNew ≠ 0#64 ∧ live pNew = none ∧
                live' = live.insert pNew lay.nodeSize ∧
                st'.addrs.Perm (pNew :: st.addrs))) ∧
          (res live' ⋆ O.rep.argPred mapArgs' st' ⋆ RK.argPred kArgs k ⋆
            RV.argPred vArgs v ⋆ R_fr) m') →
        Q mapArgs' m'

/-- Polymorphic RAII destructor contract for `~rb_map<K, V, Cmp>()` erasing all `st.addrs` from
`LiveAllocMap` for 0-leak teardown. -/
def rbMapDtorSpec {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (res : LiveAllocMap → Mem 64 → Prop) (hHeap : BitVec 64) :
    Spec [i64, i64, i64] [] :=
  (rbMapOwnedRep RK RV lay res hHeap).dtorValSpec

end

/-! ## 4. Container Algebraic, Framing, BST/RB & Spatial Collapse Theorems -/

public section

private theorem region_split_cont (a : BitVec 64) (n₁ n₂ : Nat) (h : n₁ + n₂ ≤ 2 ^ 64) :
    region a (n₁ + n₂) = (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂) := by
  funext m
  apply propext
  constructor
  · rintro ⟨bs, hl, rfl⟩
    have htake : (bs.take n₁).length = n₁ := List.length_take_of_le (by omega)
    have hdrop : (bs.drop n₁).length = n₂ := by rw [List.length_drop]; omega
    have happ := Mem.At_append_sep (bs.take n₁) (bs.drop n₁) a (by omega)
    rw [List.take_append_drop, htake] at happ
    obtain ⟨m₁, m₂, hu, hd, h₁, h₂⟩ := sep_iff.mp ((congrFun happ (bs.At a)).mp rfl)
    exact sep_iff.mpr ⟨m₁, m₂, hu, hd, ⟨bs.take n₁, htake, h₁.symm⟩,
      ⟨bs.drop n₁, hdrop, h₂.symm⟩⟩
  · intro hsep
    obtain ⟨m₁, m₂, hu, hd, ⟨bs₁, hl₁, rfl⟩, ⟨bs₂, hl₂, rfl⟩⟩ := sep_iff.mp hsep
    have happ := Mem.At_append_sep bs₁ bs₂ a (by omega)
    rw [hl₁] at happ
    exact ⟨bs₁ ++ bs₂, by rw [List.length_append]; omega,
      ((congrFun happ m).mpr (sep_iff.mpr ⟨_, _, hu, hd, rfl, rfl⟩)).symm⟩

/-! ### 4.1 `optional<T>` & `expected<T, E>` Pure Laws -/

@[simp] theorem OptArgPred_none {α : Type} (R : Rep α) (vArgs : Tup Val R.abi.valTys) :
    OptArgPred R (false, vArgs) none = emp := by
  dsimp only [OptArgPred]
  rw [show (false = false) = True from propext ⟨fun _ => trivial, fun _ => rfl⟩, pureSep_true]

@[simp] theorem OptArgPred_some {α : Type} (R : Rep α) (vArgs : Tup Val R.abi.valTys) (a : α) :
    OptArgPred R (true, vArgs) (some a) = R.argPred vArgs a := by
  dsimp only [OptArgPred]
  rw [show (true = true) = True from propext ⟨fun _ => trivial, fun _ => rfl⟩,
    pureSep_true, emp_sep]

theorem optValueOr_eq {α : Type} (o : Option α) (d : α) :
    o.getD d = match o with | none => d | some a => a := by
  cases o <;> rfl

theorem optRepSroa_isPureVal {α : Type} {R : Rep α} (hNotMem : R.abi ≠ .memOnly)
    (hp : R.IsPureVal) : (optRepSroa R hNotMem).IsPureVal := by
  intro ⟨hasVal, vArgs⟩ o m hm
  cases o with
  | none => exact hm.2
  | some a =>
    have ⟨_, ha⟩ := pureSep_sep_l.mp hm
    exact hp vArgs a m ha

@[simp] theorem ExpArgPred_ok {α ε : Type} (RV : Rep α) (RE : Rep ε)
    (vArgs : Tup Val RV.abi.valTys) (eArgs : Tup Val RE.abi.valTys) (a : α) :
    ExpArgPred RV RE (true, vArgs.append eArgs) (.ok a) = RV.argPred vArgs a := by
  dsimp only [ExpArgPred]
  rw [Tup.split_append,
    show (true = true) = True from propext ⟨fun _ => trivial, fun _ => rfl⟩,
    pureSep_true, emp_sep]

@[simp] theorem ExpArgPred_error {α ε : Type} (RV : Rep α) (RE : Rep ε)
    (vArgs : Tup Val RV.abi.valTys) (eArgs : Tup Val RE.abi.valTys) (e : ε) :
    ExpArgPred RV RE (false, vArgs.append eArgs) (.error e) = RE.argPred eArgs e := by
  dsimp only [ExpArgPred]
  rw [Tup.split_append,
    show (false = false) = True from propext ⟨fun _ => trivial, fun _ => rfl⟩,
    pureSep_true, emp_sep]

theorem expRepSroa_isPureVal {α ε : Type} {RV : Rep α} {RE : Rep ε}
    (hV : RV.IsPureVal) (hE : RE.IsPureVal) : (expRepSroa RV RE).IsPureVal := by
  intro ⟨isOk, rest⟩ ex m hm
  cases ex with
  | ok a =>
    have ⟨_, ha⟩ := pureSep_sep_l.mp hm
    exact hV _ a m ha
  | error e =>
    have ⟨_, he⟩ := pureSep_sep_l.mp hm
    exact hE _ e m he

/-- Witness that `expRepSroa` composes directly with `optRepSroa` matching `StdTypes.lean`
(`[.bool, .bool, i64, i32]` for `expected<optional<u64>, u32>`). -/
theorem expRepSroa_opt_u64_u32_valTys :
    (expRepSroa (optRepSroa Rep.u64 (by decide)) Rep.u32).abi.valTys =
      [.bool, .bool, i64, i32] :=
  rfl

/-! ### 4.2 `span<T>` & Arena-Backed `buffer<T>` Framing Laws -/

/-- Exact splitting / recombination identity for `SpanArgPred` at index `k ≤ s.xs.length`. -/
theorem span_split_at {α : Type} (R : Rep α) (s : SpanState α) (k : Nat)
    (hk : k ≤ s.xs.length) (hlen : s.xs.length < 2 ^ 64) :
    SpanArgPred R (s.data, BitVec.ofNat 64 s.xs.length, ()) s =
      (SpanArgPred R (s.data, BitVec.ofNat 64 k, ()) ⟨s.data, s.xs.take k⟩ ⋆
        SpanArgPred R (s.data + BitVec.ofNat 64 (R.size * k),
          BitVec.ofNat 64 (s.xs.length - k), ())
          ⟨s.data + BitVec.ofNat 64 (R.size * k), s.xs.drop k⟩) := by
  have hL : (BitVec.ofNat 64 s.xs.length).toNat = s.xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hK : (BitVec.ofNat 64 k).toNat = (s.xs.take k).length := by
    rw [List.length_take_of_le hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hD : (BitVec.ofNat 64 (s.xs.length - k)).toNat = (s.xs.drop k).length := by
    rw [List.length_drop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hTrue : ∀ P : Prop, P → pureSep P = emp := fun P hP => by
    rw [show P = True from propext ⟨fun _ => trivial, fun _ => hP⟩, pureSep_true]
  dsimp only [SpanArgPred]
  rw [hTrue _ ⟨rfl, hL⟩, hTrue _ ⟨rfl, hK⟩, hTrue _ ⟨rfl, hD⟩, emp_sep, emp_sep, emp_sep]
  conv => lhs; rw [← List.take_append_drop k s.xs]
  rw [arrayBy_append, List.length_take_of_le hk]

theorem arenaBuf_open_push_slot {α : Type} (R : BytesRep α) {st : ArenaBufState α}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hlt : st.xs.length < st.cap) (hfit : R.size * st.cap ≤ 2 ^ 64)
    (hm : (ArenaBufPayload R st ⋆ F) m)
    (hSurj : R.surjective = true := by decide) :
    ∃ slot : α,
      (R.atPtr (st.data + BitVec.ofNat 64 (R.size * st.xs.length)) slot ⋆
        (arrayBy R.toRep st.data st.xs ⋆
          region (st.data + BitVec.ofNat 64 (R.size * (st.xs.length + 1)))
            (R.size * (st.cap - (st.xs.length + 1))) ⋆ F)) m :=
  arrayBySlack_open_slot_frame R hlt hfit hm hSurj

theorem arenaBuf_close_push_slot {α : Type} (R : BytesRep α) {st : ArenaBufState α}
    {v : α} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (R.atPtr (st.data + BitVec.ofNat 64 (R.size * st.xs.length)) v ⋆
      (arrayBy R.toRep st.data st.xs ⋆
        region (st.data + BitVec.ofNat 64 (R.size * (st.xs.length + 1)))
          (R.size * (st.cap - (st.xs.length + 1))) ⋆ F)) m) :
    (ArenaBufPayload R { st with xs := st.xs ++ [v] } ⋆ F) m := by
  dsimp only [ArenaBufPayload]
  rw [← arrayBySlack_snoc R.toRep st.cap st.data st.xs v]
  exact sep_cast hm (by ac_rfl)

theorem arenaBuf_to_region {α : Type} (R : BytesRep α) {st : ArenaBufState α} {m : Mem 64}
    (hle : st.xs.length ≤ st.cap) (hfit : R.size * st.cap ≤ 2 ^ 64)
    (hm : ArenaBufPayload R st m) :
    region st.data (R.size * st.cap) m :=
  arrayBySlack_to_region R hle hfit hm

theorem arenaBuf_pop_slot {α : Type} (R : BytesRep α) {st : ArenaBufState α} {m : Mem 64}
    (hpos : 0 < st.xs.length) (hle : st.xs.length ≤ st.cap) (hfit : R.size * st.cap ≤ 2 ^ 64)
    (hm : ArenaBufPayload R st m) :
    ArenaBufPayload R { st with xs := st.xs.take (st.xs.length - 1) } m := by
  let k := st.xs.length - 1
  change ArenaBufPayload R { st with xs := st.xs.take k } m
  have hkLt : k < st.xs.length := by omega
  have hlenEq : st.xs.length = k + 1 := by omega
  have htkLen : (st.xs.take k).length = k := List.length_take_of_le (by omega)
  have hsplit : st.xs = st.xs.take k ++ [st.xs[k]] := by
    have hdrop : st.xs.drop k = [st.xs[k]] := by
      rw [List.drop_eq_getElem_cons hkLt]
      congr 1
      exact List.drop_of_length_le (by omega)
    rw [← hdrop, List.take_append_drop]
  have hArr : arrayBy R.toRep st.data st.xs =
      (arrayBy R.toRep st.data (st.xs.take k) ⋆
        R.atPtr (st.data + BitVec.ofNat 64 (R.size * k)) st.xs[k]) := by
    calc arrayBy R.toRep st.data st.xs
        = arrayBy R.toRep st.data (st.xs.take k ++ [st.xs[k]]) := congrArg _ hsplit
      _ = (arrayBy R.toRep st.data (st.xs.take k) ⋆
            R.atPtr (st.data + BitVec.ofNat 64 (R.size * k)) st.xs[k]) := by
          rw [arrayBy_append_singleton, htkLen]
  dsimp only [ArenaBufPayload, arrayBySlack] at hm ⊢
  rw [hArr, sep_assoc] at hm
  have hmReg : (arrayBy R.toRep st.data (st.xs.take k) ⋆
      (region (st.data + BitVec.ofNat 64 (R.size * k)) R.size ⋆
        region (st.data + BitVec.ofNat 64 (R.size * st.xs.length))
          (R.size * (st.cap - st.xs.length)))) m :=
    sep_mono_r (fun _ => sep_mono (fun _ => R.atPtr_to_region)) hm
  have hsum : R.size + R.size * (st.cap - st.xs.length) = R.size * (st.cap - k) := by
    have hsub : st.cap - k = 1 + (st.cap - st.xs.length) := by omega
    rw [hsub, Nat.mul_add, Nat.mul_one]
  have hremFit : R.size + R.size * (st.cap - st.xs.length) ≤ 2 ^ 64 := by
    rw [hsum]
    exact Nat.le_trans (Nat.mul_le_mul_left R.size (Nat.sub_le st.cap k)) hfit
  have hptr : st.data + BitVec.ofNat 64 (R.size * k) + BitVec.ofNat 64 R.size =
      st.data + BitVec.ofNat 64 (R.size * st.xs.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hlenEq, Nat.mul_add, Nat.mul_one]
  rw [htkLen]
  refine sep_mono_r (fun _ h => ?_) hmReg
  rw [← hptr, ← region_split_cont _ R.size _ hremFit, hsum] at h
  exact h

/-! ### 4.3 Pure `RBTree` BST, Ordering, Insertion & Red-Black Height Theorems -/

theorem RBTree.entries_length {κ ν : Type} (t : RBTree κ ν) :
    t.entries.length = t.size := by
  induction t with
  | leaf => rfl
  | node _ l _ _ r ihl ihr =>
    simp only [RBTree.entries, RBTree.size, List.length_append, List.length_singleton, ihl, ihr]

theorem RBTree.allKeys_iff_entries {κ ν : Type} {P : κ → Prop} (t : RBTree κ ν) :
    t.allKeys P ↔ ∀ kv ∈ t.entries, P kv.1 := by
  induction t with
  | leaf =>
    simp [RBTree.allKeys, RBTree.entries]
  | node _ l k v r ihl ihr =>
    simp only [RBTree.allKeys, RBTree.entries, List.mem_append, List.mem_singleton, ihl, ihr]
    constructor
    · rintro ⟨hk, hl, hr⟩ kv hmem
      rcases hmem with (hlm | rfl) | hrm
      · exact hl kv hlm
      · exact hk
      · exact hr kv hrm
    · intro hall
      refine ⟨hall (k, v) (Or.inl (Or.inr rfl)),
        fun kv hlm => hall kv (Or.inl (Or.inl hlm)),
        fun kv hrm => hall kv (Or.inr hrm)⟩

theorem RBTree.entries_sorted {γ κ ν : Type} (C : CmpSpec γ κ) (c : γ) :
    ∀ {t : RBTree κ ν}, t.BstInv (C.lt c) →
      t.entries.Pairwise (fun a b => C.lt c a.1 b.1 = true)
  | .leaf, _ => List.Pairwise.nil
  | .node _ l k v r, ⟨hl, hr, hbl, hbr⟩ => by
    rw [RBTree.entries, List.append_assoc, List.singleton_append, List.pairwise_append]
    have hle := (RBTree.allKeys_iff_entries l).mp hl
    have hre := (RBTree.allKeys_iff_entries r).mp hr
    refine ⟨RBTree.entries_sorted C c hbl, ?_, ?_⟩
    · exact List.pairwise_cons.mpr ⟨fun b hb => hre b hb, RBTree.entries_sorted C c hbr⟩
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hbr'
      · exact hle a ha
      · exact C.trans c a.1 k b.1 (hle a ha) (hre b hbr')

/-- General strict-weak-order lookup soundness: `find` succeeds iff an equivalent key resides in
`t.entries`. -/
theorem RBTree.find_eq_some_iff_equiv {γ κ ν : Type} (C : CmpSpec γ κ) (c : γ) :
    ∀ {t : RBTree κ ν}, t.BstInv (C.lt c) → ∀ (k : κ) (v : ν),
      t.find (C.lt c) k = some v ↔
        ∃ k', (k', v) ∈ t.entries ∧ C.lt c k k' = false ∧ C.lt c k' k = false
  | .leaf, _, _, _ => by
    simp [RBTree.find, RBTree.entries]
  | .node _ l k₀ v₀ r, ⟨hl, hr, hbl, hbr⟩, k, v => by
    have hle := (RBTree.allKeys_iff_entries l).mp hl
    have hre := (RBTree.allKeys_iff_entries r).mp hr
    dsimp only [RBTree.find]
    cases h1 : C.lt c k k₀ with
    | true =>
      simp only [↓reduceIte, RBTree.find_eq_some_iff_equiv C c hbl, RBTree.entries,
        List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨k', hmem, hlt1, hlt2⟩
        exact ⟨k', Or.inl (Or.inl hmem), hlt1, hlt2⟩
      · rintro ⟨k', (hlm | heq) | hrm, hlt1, hlt2⟩
        · exact ⟨k', hlm, hlt1, hlt2⟩
        · cases heq; rw [h1] at hlt1; exact Bool.noConfusion hlt1
        · have htr := C.trans c k k₀ k' h1 (hre (k', v) hrm)
          rw [htr] at hlt1; exact Bool.noConfusion hlt1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : C.lt c k₀ k with
      | true =>
        simp only [↓reduceIte, RBTree.find_eq_some_iff_equiv C c hbr, RBTree.entries,
          List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨k', hmem, hlt1, hlt2⟩
          exact ⟨k', Or.inr hmem, hlt1, hlt2⟩
        · rintro ⟨k', (hlm | heq) | hrm, hlt1, hlt2⟩
          · have htr := C.trans c k' k₀ k (hle (k', v) hlm) h2
            rw [htr] at hlt2; exact Bool.noConfusion hlt2
          · cases heq; rw [h2] at hlt2; exact Bool.noConfusion hlt2
          · exact ⟨k', hrm, hlt1, hlt2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, RBTree.entries,
          List.mem_append, List.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨k₀, Or.inl (Or.inr rfl), h1, h2⟩
        · rintro ⟨k', (hlm | heq) | hrm, hlt1, hlt2⟩
          · have hlt := hle (k', v) hlm
            have hte := C.trans_equiv c k' k k₀ hlt2 hlt1 h1 h2
            rw [hte.1] at hlt; exact Bool.noConfusion hlt
          · cases heq; rfl
          · have hlt := hre (k', v) hrm
            have hte := C.trans_equiv c k₀ k k' h2 h1 hlt1 hlt2
            rw [hte.1] at hlt; exact Bool.noConfusion hlt

/-- Exact lookup soundness under a strict total order (`C.lt c` antisymmetric on equivalence). -/
theorem RBTree.find_eq_entries_lookup {γ κ ν : Type} (C : CmpSpec γ κ) (c : γ)
    (hAntisym : ∀ a b, C.lt c a b = false → C.lt c b a = false → a = b)
    {t : RBTree κ ν} (hbst : t.BstInv (C.lt c)) (k : κ) (v : ν) :
    t.find (C.lt c) k = some v ↔ (k, v) ∈ t.entries := by
  rw [RBTree.find_eq_some_iff_equiv C c hbst]
  constructor
  · rintro ⟨k', hmem, h1, h2⟩
    rwa [hAntisym k k' h1 h2]
  · intro hmem
    exact ⟨k, hmem, C.irrefl c k, C.irrefl c k⟩

theorem RBTree.allKeys_insert {κ ν : Type} {lt : κ → κ → Bool} {P : κ → Prop} :
    ∀ {t : RBTree κ ν} {k : κ} {v : ν},
      t.allKeys P → P k → (t.insert lt k v).allKeys P
  | .leaf, _, _, _, hk => ⟨hk, trivial, trivial⟩
  | .node _ l k' _ r, k, v, ⟨hk', hl, hr⟩, hk => by
    dsimp only [RBTree.insert]
    split
    · exact ⟨hk', RBTree.allKeys_insert hl hk, hr⟩
    · split
      · exact ⟨hk', hl, RBTree.allKeys_insert hr hk⟩
      · exact ⟨hk', hl, hr⟩

theorem RBTree.BstInv_insert {κ ν : Type} {lt : κ → κ → Bool} :
    ∀ {t : RBTree κ ν} {k : κ} {v : ν},
      t.BstInv lt → (t.insert lt k v).BstInv lt
  | .leaf, _, _, _ => ⟨trivial, trivial, trivial, trivial⟩
  | .node _ l k' _ r, k, v, ⟨hl, hr, hbl, hbr⟩ => by
    dsimp only [RBTree.insert]
    split
    · next hlt => exact ⟨RBTree.allKeys_insert hl hlt, hr, RBTree.BstInv_insert hbl, hbr⟩
    · split
      · next hgt => exact ⟨hl, RBTree.allKeys_insert hr hgt, hbl, RBTree.BstInv_insert hbr⟩
      · exact ⟨hl, hr, hbl, hbr⟩

theorem RBTree.find_insert_self {γ κ ν : Type} (C : CmpSpec γ κ) (c : γ) :
    ∀ (t : RBTree κ ν) (k : κ) (v : ν),
      (t.insert (C.lt c) k v).find (C.lt c) k = some v
  | .leaf, k, v => by
    simp [RBTree.insert, RBTree.find, C.irrefl c k]
  | .node _ l k' _ r, k, v => by
    dsimp only [RBTree.insert]
    cases h1 : C.lt c k k' with
    | true =>
      simp only [↓reduceIte, RBTree.find, h1, RBTree.find_insert_self C c l k v]
    | false =>
      cases h2 : C.lt c k' k with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, RBTree.find, h1, h2,
          RBTree.find_insert_self C c r k v]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, RBTree.find, h1, h2]

theorem RBTree.find_insert_ne {γ κ ν : Type} (C : CmpSpec γ κ) (c : γ) :
    ∀ (t : RBTree κ ν) {k₁ k₂ : κ} (v : ν),
      (C.lt c k₁ k₂ = true ∨ C.lt c k₂ k₁ = true) →
      (t.insert (C.lt c) k₁ v).find (C.lt c) k₂ = t.find (C.lt c) k₂
  | .leaf, k₁, k₂, v, hne => by
    dsimp only [RBTree.insert, RBTree.find]
    rcases hne with h12 | h21
    · cases h21 : C.lt c k₂ k₁ <;> simp [h12]
    · simp [h21]
  | .node _ l k' _ r, k₁, k₂, v, hne => by
    dsimp only [RBTree.insert]
    cases h1 : C.lt c k₁ k' with
    | true =>
      simp only [↓reduceIte, RBTree.find]
      cases C.lt c k₂ k' with
      | true => simp [RBTree.find_insert_ne C c l v hne]
      | false => simp
    | false =>
      cases h2 : C.lt c k' k₁ with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, RBTree.find]
        cases C.lt c k₂ k' with
        | true => simp
        | false =>
          cases C.lt c k' k₂ with
          | true => simp [RBTree.find_insert_ne C c r v hne]
          | false => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, RBTree.find]
        cases h3 : C.lt c k₂ k' with
        | true => simp
        | false =>
          cases h4 : C.lt c k' k₂ with
          | true => simp
          | false =>
            have hte := C.trans_equiv c k₂ k' k₁ h3 h4 h2 h1
            rcases hne with h12 | h21
            · rw [hte.2] at h12; exact Bool.noConfusion h12
            · rw [hte.1] at h21; exact Bool.noConfusion h21

private theorem rbTree_pow_le_size_add_one {κ ν : Type} :
    ∀ {t : RBTree κ ν} {bh : Nat}, t.BlackHeight bh → 2 ^ bh ≤ t.size + 1
  | _, _, .leaf => Nat.le_refl 1
  | _, _, .red hl hr => by
    have h1 := rbTree_pow_le_size_add_one hl
    have h2 := rbTree_pow_le_size_add_one hr
    dsimp only [RBTree.size]
    omega
  | _, _, .black hl hr => by
    have h1 := rbTree_pow_le_size_add_one hl
    have h2 := rbTree_pow_le_size_add_one hr
    dsimp only [RBTree.size]
    rw [Nat.pow_succ]
    omega

private theorem rbTree_size_add_one_le {κ ν : Type} :
    ∀ {t : RBTree κ ν} {bh : Nat},
      t.BlackHeight bh → t.NoRedRed →
      t.size + 1 ≤ (if t.isRed then 2 else 1) * 4 ^ bh
  | _, _, .leaf, _ => Nat.le_refl 1
  | _, _, .red hl hr, ⟨hlB, hrB, hlN, hrN⟩ => by
    have h1 := rbTree_size_add_one_le hl hlN
    have h2 := rbTree_size_add_one_le hr hrN
    simp only [hlB, hrB, Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at h1 h2
    dsimp only [RBTree.size, RBTree.isRed]
    simp only [↓reduceIte]
    omega
  | _, _, @RBTree.BlackHeight.black _ _ l r _ _ bh hl hr, ⟨hlN, hrN⟩ => by
    have h1 := rbTree_size_add_one_le hl hlN
    have h2 := rbTree_size_add_one_le hr hrN
    have h1' : l.size + 1 ≤ 2 * 4 ^ bh := by
      cases hlRed : l.isRed <;> simp only [hlRed, Bool.false_eq_true, ↓reduceIte] at h1 <;> omega
    have h2' : r.size + 1 ≤ 2 * 4 ^ bh := by
      cases hrRed : r.isRed <;> simp only [hrRed, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
    dsimp only [RBTree.size, RBTree.isRed]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.pow_succ]
    omega

/-- Classic red-black tree size bounds from `RbInv`: `2 ^ bh ≤ size + 1 ≤ 4 ^ bh`. -/
theorem RBTree.size_le_of_rbInv {κ ν : Type} {lt : κ → κ → Bool} {t : RBTree κ ν}
    (hrb : t.RbInv lt) :
    ∃ bh, t.BlackHeight bh ∧ 2 ^ bh ≤ t.size + 1 ∧ t.size + 1 ≤ 4 ^ bh := by
  rcases hrb with ⟨_, hblack, hnrr, bh, hbh⟩
  refine ⟨bh, hbh, rbTree_pow_le_size_add_one hbh, ?_⟩
  have hup := rbTree_size_add_one_le hbh hnrr
  simpa [hblack] using hup

/-! ### 4.4 `RBNodeLayout`, `RBTreeMem` & `LiveAllocMap.eraseList` Spatial Theorems -/

theorem RBNodeLayout.ofReps_valid {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν)
    (hfit : (RBNodeLayout.ofReps RK RV).nodeSize ≤ 2 ^ 64) :
    (RBNodeLayout.ofReps RK RV).Valid RK.size RV.size := by
  dsimp only [RBNodeLayout.ofReps, RBNodeLayout.Valid]
  refine ⟨rfl, le_alignUp RK.size RV.align_pos, le_alignUp _ (by decide), rfl, rfl, rfl, ?_, hfit⟩
  exact le_alignUp _ (lcm_pos (lcm_pos RK.align_pos RV.align_pos) (by decide))

private theorem region_merge_cont {p : BitVec 64} {n₁ n₂ : Nat} {m : Mem 64}
    (hfit : n₁ + n₂ ≤ 2 ^ 64)
    (h : (region p n₁ ⋆ region (p + BitVec.ofNat 64 n₁) n₂) m) :
    region p (n₁ + n₂) m := by
  rwa [region_split_cont p n₁ n₂ hfit]

/-- Collapse a single `RBNodeAt` back to a contiguous `region p lay.nodeSize` for deallocation. -/
theorem RBNodeAt.to_region {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) {lay : RBNodeLayout}
    (hv : lay.Valid RK.size RV.size) {p : BitVec 64} {c : RBColor} {k : κ} {v : ν}
    {pL pR pPar : BitVec 64} {m : Mem 64}
    (hm : RBNodeAt RK RV lay p c k v pL pR pPar m) :
    region p lay.nodeSize m := by
  rcases hv with ⟨hk0, hkv, hvl, hrOff, hpOff, hcOff, hcSz, hfit⟩
  dsimp only [RBNodeAt] at hm
  rw [hk0, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm
  have hstep1 : (region p lay.valOff ⋆
      RV.atPtr (p + BitVec.ofNat 64 lay.valOff) v ⋆
      region (p + BitVec.ofNat 64 (lay.valOff + RV.size)) (lay.leftOff - (lay.valOff + RV.size)) ⋆
      cell64 (p + BitVec.ofNat 64 lay.leftOff) pL ⋆
      cell64 (p + BitVec.ofNat 64 lay.rightOff) pR ⋆
      cell64 (p + BitVec.ofNat 64 lay.parentOff) pPar ⋆
      cell (t := i8) (p + BitVec.ofNat 64 lay.colorOff) c.toByte ⋆
      region (p + BitVec.ofNat 64 (lay.colorOff + 1)) (lay.nodeSize - (lay.colorOff + 1))) m := by
    refine sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ =>
      sep_mono (fun _ => sep_mono (fun _ => sep_mono ?_)))))) hm
    intro f hf
    have hreg := sep_mono (fun _ => RK.atPtr_to_region) hf
    have hm1 := region_merge_cont (by omega) hreg
    rwa [Nat.add_sub_of_le hkv] at hm1
  have hstep2 : (region p lay.leftOff ⋆
      cell64 (p + BitVec.ofNat 64 lay.leftOff) pL ⋆
      cell64 (p + BitVec.ofNat 64 lay.rightOff) pR ⋆
      cell64 (p + BitVec.ofNat 64 lay.parentOff) pPar ⋆
      cell (t := i8) (p + BitVec.ofNat 64 lay.colorOff) c.toByte ⋆
      region (p + BitVec.ofNat 64 (lay.colorOff + 1)) (lay.nodeSize - (lay.colorOff + 1))) m := by
    refine sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ =>
      sep_mono ?_)))) hstep1
    intro f hf
    have hf1 : (region p (lay.valOff + RV.size) ⋆
        region (p + BitVec.ofNat 64 (lay.valOff + RV.size))
          (lay.leftOff - (lay.valOff + RV.size))) f :=
      sep_mono (fun _ h => region_merge_cont (by omega)
        (sep_mono_r (fun _ => RV.atPtr_to_region) h)) hf
    have hm2 := region_merge_cont (by omega) hf1
    rwa [Nat.add_sub_of_le hvl] at hm2
  have hu64 : BytesRep.u64.size = 8 := rfl
  have hu8 : BytesRep.u8.size = 1 := rfl
  have hstep3 : (region p (lay.colorOff + 1) ⋆
      region (p + BitVec.ofNat 64 (lay.colorOff + 1)) (lay.nodeSize - (lay.colorOff + 1))) m := by
    refine sep_mono ?_ hstep2
    intro f hf
    have hf1 : (region p (lay.leftOff + 8) ⋆
        cell64 (p + BitVec.ofNat 64 lay.rightOff) pR ⋆
        cell64 (p + BitVec.ofNat 64 lay.parentOff) pPar ⋆
        cell (t := i8) (p + BitVec.ofNat 64 lay.colorOff) c.toByte) f :=
      sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ h => by
        have h' := region_merge_cont (by rw [hu64]; omega)
          (sep_mono_r (fun _ => BytesRep.u64.atPtr_to_region) h)
        rwa [hu64] at h'))) hf
    rw [hrOff] at hf1
    have hf2 : (region p (lay.leftOff + 16) ⋆
        cell64 (p + BitVec.ofNat 64 lay.parentOff) pPar ⋆
        cell (t := i8) (p + BitVec.ofNat 64 lay.colorOff) c.toByte) f := by
      refine sep_mono (fun _ => sep_mono (fun _ h => ?_)) hf1
      have h' := region_merge_cont (by rw [hu64]; omega)
        (sep_mono_r (fun _ => BytesRep.u64.atPtr_to_region) h)
      rw [hu64] at h'
      rwa [show (lay.leftOff + 8) + 8 = lay.leftOff + 16 by omega] at h'
    rw [hpOff] at hf2
    have hf3 : (region p (lay.leftOff + 24) ⋆
        cell (t := i8) (p + BitVec.ofNat 64 lay.colorOff) c.toByte) f := by
      refine sep_mono (fun _ h => ?_) hf2
      have h' := region_merge_cont (by rw [hu64]; omega)
        (sep_mono_r (fun _ => BytesRep.u64.atPtr_to_region) h)
      rw [hu64] at h'
      rwa [show (lay.leftOff + 16) + 8 = lay.leftOff + 24 by omega] at h'
    rw [← hcOff] at hf3
    have h4 := region_merge_cont (by rw [hu8]; omega)
      (sep_mono_r (fun _ => BytesRep.u8.atPtr_to_region) hf3)
    rwa [hu8] at h4
  have hfinal := region_merge_cont (by omega) hstep3
  rwa [Nat.add_sub_of_le hcSz] at hfinal

@[simp] theorem regionsList_nil (sz : Nat) : regionsList sz [] = emp :=
  rfl

@[simp] theorem regionsList_cons (sz : Nat) (p : BitVec 64) (ps : List (BitVec 64)) :
    regionsList sz (p :: ps) = (region p sz ⋆ regionsList sz ps) :=
  rfl

theorem regionsList_append (sz : Nat) (xs ys : List (BitVec 64)) :
    regionsList sz (xs ++ ys) = (regionsList sz xs ⋆ regionsList sz ys) := by
  induction xs with
  | nil => simp [emp_sep]
  | cons p ps ih => rw [List.cons_append, regionsList_cons, regionsList_cons, ih, sep_assoc]

theorem RBTreeMem_leaf {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν) (lay : RBNodeLayout)
    (parent p : BitVec 64) (addrs : List (BitVec 64)) (m : Mem 64) :
    RBTreeMem RK RV lay parent p .leaf addrs m ↔ p = 0#64 ∧ addrs = [] ∧ emp m := by
  dsimp only [RBTreeMem, pureSep]
  exact ⟨fun ⟨⟨h1, h2⟩, he⟩ => ⟨h1, h2, he⟩, fun ⟨h1, h2, he⟩ => ⟨⟨h1, h2⟩, he⟩⟩

theorem RBTreeMem_node_ne_zero {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν)
    (lay : RBNodeLayout) {parent p : BitVec 64} {c : RBColor} {l r : RBTree κ ν} {k : κ} {v : ν}
    {addrs : List (BitVec 64)} {m : Mem 64}
    (hm : RBTreeMem RK RV lay parent p (.node c l k v r) addrs m) : p ≠ 0#64 :=
  let ⟨_, _, _, _, hne, _, _⟩ := hm
  hne

theorem RBTreeMem_addrs_length {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν)
    (lay : RBNodeLayout) :
    ∀ {parent p : BitVec 64} {t : RBTree κ ν} {addrs : List (BitVec 64)} {m : Mem 64},
      RBTreeMem RK RV lay parent p t addrs m → addrs.length = t.size
  | _, _, .leaf, _, _, hm => by
    have ⟨_, hnil, _⟩ := (RBTreeMem_leaf RK RV lay _ _ _ _).mp hm
    rw [hnil]; rfl
  | _, _, .node _ l _ _ r, _, _, hm => by
    obtain ⟨pL, pR, aL, aR, _, rfl, hsep⟩ := hm
    obtain ⟨m12, mR, _, _, h12, hR⟩ := sep_iff.mp hsep
    obtain ⟨_, mL, _, _, _, hL⟩ := sep_iff.mp h12
    have h1 := RBTreeMem_addrs_length RK RV lay hL
    have h2 := RBTreeMem_addrs_length RK RV lay hR
    simp only [List.length_cons, List.length_append, RBTree.size, h1, h2]
    omega

/-- Collapse an entire allocated `RBTreeMem` into disjoint node `region` blocks for teardown. -/
theorem RBTreeMem_to_regions {κ ν : Type} (RK : BytesRep κ) (RV : BytesRep ν)
    {lay : RBNodeLayout} (hv : lay.Valid RK.size RV.size) :
    ∀ {parent p : BitVec 64} {t : RBTree κ ν} {addrs : List (BitVec 64)} {m : Mem 64},
      RBTreeMem RK RV lay parent p t addrs m → regionsList lay.nodeSize addrs m
  | _, _, .leaf, _, _, hm => by
    have ⟨_, hnil, hemp⟩ := (RBTreeMem_leaf RK RV lay _ _ _ _).mp hm
    rw [hnil, regionsList_nil]
    exact hemp
  | _, p, .node _ l _ _ r, _, m, hm => by
    obtain ⟨pL, pR, aL, aR, _, rfl, hsep⟩ := hm
    have h1 : (region p lay.nodeSize ⋆ regionsList lay.nodeSize aL ⋆
        regionsList lay.nodeSize aR) m :=
      sep_mono2
        (sep_mono2 (fun _ => RBNodeAt.to_region RK RV hv)
          (fun _ => RBTreeMem_to_regions RK RV hv))
        (fun _ => RBTreeMem_to_regions RK RV hv) m hsep
    rw [regionsList_cons, regionsList_append]
    exact sep_cast h1 (by ac_rfl)

@[simp] theorem LiveAllocMap.eraseList_nil (L : LiveAllocMap) :
    L.eraseList [] = L :=
  rfl

@[simp] theorem LiveAllocMap.eraseList_cons (L : LiveAllocMap) (p : BitVec 64)
    (ps : List (BitVec 64)) :
    L.eraseList (p :: ps) = (L.erase p).eraseList ps :=
  rfl

theorem LiveAllocMap.eraseList_append (L : LiveAllocMap) (xs ys : List (BitVec 64)) :
    L.eraseList (xs ++ ys) = (L.eraseList xs).eraseList ys := by
  induction xs generalizing L with
  | nil => rfl
  | cons p ps ih => exact ih (L.erase p)

end

end LeanQbe.T.Rep
