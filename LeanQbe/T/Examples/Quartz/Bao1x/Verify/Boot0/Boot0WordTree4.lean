/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Canonical Polymorphic 4-Way Radix Tree (`Tree4` / `WordTree4`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide` unified 4-ary functional
radix-tree memory model shared across all `Boot0` verifiers:
- `Tree4 (Option α)` sparse `O(d)` register / SRAM byte maps (`Boot0CoreUserProof`),
- `Tree4 Word64` MSB-first pure-GMP ROM/KAT lookup tables (`Boot0RomGmp`, `Boot0CryptoKat`), and
- `WordTree4 := Tree4 (BitVec 32)` LSB-first strict-CPS word stores (`Boot0CryptoSymV2`,
  `Boot0Ed25519*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-- Depth-`d` polymorphic 4-ary functional radix tree covering `4^d` slots.
A `.leaf v` at depth `d > 0` represents a constant subtree filled with `v`. -/
public inductive Tree4 (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 : Tree4 α)
  deriving Repr, DecidableEq

/-- `O(d)` LSB-first (`i % 4`, `i / 4`) lookup in a `Tree4 α`. -/
@[expose] public def Tree4.get {α : Type} : Nat → Tree4 α → Nat → α
  | _,     .leaf v,           _ => v
  | 0,     .node c0 _ _ _,    _ => c0.get 0 0
  | d + 1, .node c0 c1 c2 c3, i =>
    let r := i % 4
    if r == 0 then c0.get d (i / 4)
    else if r == 1 then c1.get d (i / 4)
    else if r == 2 then c2.get d (i / 4)
    else c3.get d (i / 4)

@[expose] public def Tree4.withChild0 {α β : Type} :
    Tree4 α → Tree4 α → Tree4 α → Tree4 α → (Tree4 α → β) → β
  | .leaf v,           c1, c2, c3, k => k (.node (.leaf v) c1 c2 c3)
  | .node d0 d1 d2 d3, c1, c2, c3, k => k (.node (.node d0 d1 d2 d3) c1 c2 c3)

@[expose] public def Tree4.withChild1 {α β : Type} (c0 : Tree4 α) :
    Tree4 α → Tree4 α → Tree4 α → (Tree4 α → β) → β
  | .leaf v,           c2, c3, k => k (.node c0 (.leaf v) c2 c3)
  | .node d0 d1 d2 d3, c2, c3, k => k (.node c0 (.node d0 d1 d2 d3) c2 c3)

@[expose] public def Tree4.withChild2 {α β : Type} (c0 c1 : Tree4 α) :
    Tree4 α → Tree4 α → (Tree4 α → β) → β
  | .leaf v,           c3, k => k (.node c0 c1 (.leaf v) c3)
  | .node d0 d1 d2 d3, c3, k => k (.node c0 c1 (.node d0 d1 d2 d3) c3)

@[expose] public def Tree4.withChild3 {α β : Type} (c0 c1 c2 : Tree4 α) :
    Tree4 α → (Tree4 α → β) → β
  | .leaf v,           k => k (.node c0 c1 c2 (.leaf v))
  | .node d0 d1 d2 d3, k => k (.node c0 c1 c2 (.node d0 d1 d2 d3))

/-- Strict-CPS `O(d)` LSB-first functional update (forces modified spine nodes to WHNF, lazily
splitting `.leaf v0` on sparse trees so zero thunks accumulate across `> 1,000` steps). -/
@[expose] public def Tree4.withSet {α β : Type} :
    Nat → Tree4 α → Nat → α → (Tree4 α → β) → β
  | 0,     _,                 _, v, k => k (.leaf v)
  | d + 1, .node c0 c1 c2 c3, i, v, k =>
    let r := i % 4
    if r == 0 then c0.withSet d (i / 4) v fun c0' => Tree4.withChild0 c0' c1 c2 c3 k
    else if r == 1 then c1.withSet d (i / 4) v fun c1' => Tree4.withChild1 c0 c1' c2 c3 k
    else if r == 2 then c2.withSet d (i / 4) v fun c2' => Tree4.withChild2 c0 c1 c2' c3 k
    else c3.withSet d (i / 4) v fun c3' => Tree4.withChild3 c0 c1 c2 c3' k
  | d + 1, .leaf v0,          i, v, k =>
    let l := Tree4.leaf v0
    let r := i % 4
    if r == 0 then l.withSet d (i / 4) v fun c0' => Tree4.withChild0 c0' l l l k
    else if r == 1 then l.withSet d (i / 4) v fun c1' => Tree4.withChild1 l c1' l l k
    else if r == 2 then l.withSet d (i / 4) v fun c2' => Tree4.withChild2 l l c2' l k
    else l.withSet d (i / 4) v fun c3' => Tree4.withChild3 l l l c3' k

/-- `O(d)` LSB-first functional update in a `Tree4 α`. -/
@[expose] public def Tree4.set {α : Type} (d : Nat) (t : Tree4 α) (i : Nat) (v : α) : Tree4 α :=
  t.withSet d i v id

/-- Build a full depth-`d` `Tree4 α` covering `0 .. 4^d - 1` from `f`. -/
@[expose] public def Tree4.ofFn {α : Type} : Nat → (Nat → α) → Tree4 α
  | 0,     f => .leaf (f 0)
  | d + 1, f =>
    .node (ofFn d (fun k => f (4 * k)))
          (ofFn d (fun k => f (4 * k + 1)))
          (ofFn d (fun k => f (4 * k + 2)))
          (ofFn d (fun k => f (4 * k + 3)))

/-- Exact full-tree well-formedness at depth `d`. -/
@[expose] public def Tree4.Wf {α : Type} : Nat → Tree4 α → Prop
  | 0,     .leaf _           => True
  | d + 1, .node c0 c1 c2 c3 => c0.Wf d ∧ c1.Wf d ∧ c2.Wf d ∧ c3.Wf d
  | _,     _                 => False

/-- Pure-GMP MSB-first (`(idx / 4 ^ d) % 4`) lookup in a `Tree4 α` of depth `d`. -/
@[expose] public def Tree4.getMsb {α : Type} : Nat → Tree4 α → Nat → α
  | _,     .leaf v,           _   => v
  | 0,     .node c0 _ _ _,    _   => c0.getMsb 0 0
  | d + 1, .node c0 c1 c2 c3, idx =>
    let q := (idx / 4 ^ d) % 4
    if q == 0 then c0.getMsb d idx
    else if q == 1 then c1.getMsb d idx
    else if q == 2 then c2.getMsb d idx
    else c3.getMsb d idx

theorem Tree4.withChild0_eq {α β : Type} (c0 c1 c2 c3 : Tree4 α) (k : Tree4 α → β) :
    Tree4.withChild0 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by cases c0 <;> rfl
theorem Tree4.withChild1_eq {α β : Type} (c0 c1 c2 c3 : Tree4 α) (k : Tree4 α → β) :
    Tree4.withChild1 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by cases c1 <;> rfl
theorem Tree4.withChild2_eq {α β : Type} (c0 c1 c2 c3 : Tree4 α) (k : Tree4 α → β) :
    Tree4.withChild2 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by cases c2 <;> rfl
theorem Tree4.withChild3_eq {α β : Type} (c0 c1 c2 c3 : Tree4 α) (k : Tree4 α → β) :
    Tree4.withChild3 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by cases c3 <;> rfl

public theorem Tree4.withSet_eq {α β : Type} :
    ∀ (d : Nat) (t : Tree4 α) (i : Nat) (v : α) (k : Tree4 α → β),
      t.withSet d i v k = k (t.set d i v)
  | 0,     _,                 _, _, _ => rfl
  | d + 1, .node c0 c1 c2 c3, i, v, k => by
    dsimp only [Tree4.withSet, Tree4.set]
    split
    · rw [withSet_eq, withSet_eq, withChild0_eq, withChild0_eq]; rfl
    · split
      · rw [withSet_eq, withSet_eq, withChild1_eq, withChild1_eq]; rfl
      · split
        · rw [withSet_eq, withSet_eq, withChild2_eq, withChild2_eq]; rfl
        · rw [withSet_eq, withSet_eq, withChild3_eq, withChild3_eq]; rfl
  | d + 1, .leaf v0,          i, v, k => by
    dsimp only [Tree4.withSet, Tree4.set]
    split
    · rw [withSet_eq, withSet_eq, withChild0_eq, withChild0_eq]; rfl
    · split
      · rw [withSet_eq, withSet_eq, withChild1_eq, withChild1_eq]; rfl
      · split
        · rw [withSet_eq, withSet_eq, withChild2_eq, withChild2_eq]; rfl
        · rw [withSet_eq, withSet_eq, withChild3_eq, withChild3_eq]; rfl

theorem Tree4.set_node {α : Type} (d : Nat) (c0 c1 c2 c3 : Tree4 α) (i : Nat) (v : α) :
    Tree4.set (d + 1) (.node c0 c1 c2 c3) i v =
      let r := i % 4
      if r == 0 then .node (c0.set d (i / 4) v) c1 c2 c3
      else if r == 1 then .node c0 (c1.set d (i / 4) v) c2 c3
      else if r == 2 then .node c0 c1 (c2.set d (i / 4) v) c3
      else .node c0 c1 c2 (c3.set d (i / 4) v) := by
  dsimp only [Tree4.set, Tree4.withSet]
  split
  · rw [Tree4.withSet_eq, Tree4.withChild0_eq]; rfl
  · split
    · rw [Tree4.withSet_eq, Tree4.withChild1_eq]; rfl
    · split
      · rw [Tree4.withSet_eq, Tree4.withChild2_eq]; rfl
      · rw [Tree4.withSet_eq, Tree4.withChild3_eq]; rfl

private theorem Tree4.set_leaf {α : Type} (d : Nat) (v0 : α) (i : Nat) (v : α) :
    Tree4.set (d + 1) (.leaf v0) i v =
      Tree4.set (d + 1) (.node (.leaf v0) (.leaf v0) (.leaf v0) (.leaf v0)) i v := rfl

public theorem Tree4.wf_ofFn {α : Type} :
    ∀ (d : Nat) (f : Nat → α), (Tree4.ofFn d f).Wf d
  | 0,     _ => trivial
  | d + 1, _ => ⟨wf_ofFn d _, wf_ofFn d _, wf_ofFn d _, wf_ofFn d _⟩

public theorem Tree4.wf_set {α : Type} :
    ∀ (d : Nat) (t : Tree4 α) (i : Nat) (v : α), t.Wf d → (t.set d i v).Wf d
  | 0,     .leaf _,           _, _, _  => trivial
  | 0,     .node _ _ _ _,     _, _, hw => False.elim hw
  | d + 1, .leaf _,           _, _, hw => False.elim hw
  | d + 1, .node c0 c1 c2 c3, i, v, ⟨h0, h1, h2, h3⟩ => by
    rw [Tree4.set_node]
    have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp only [h, beq_self_eq_true, ↓reduceIte,
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
      show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true]
    · exact ⟨wf_set d c0 _ v h0, h1, h2, h3⟩
    · exact ⟨h0, wf_set d c1 _ v h1, h2, h3⟩
    · exact ⟨h0, h1, wf_set d c2 _ v h2, h3⟩
    · exact ⟨h0, h1, h2, wf_set d c3 _ v h3⟩

private theorem Tree4.get_node {α : Type} (d : Nat) (c0 c1 c2 c3 : Tree4 α) (i : Nat) :
    Tree4.get (d + 1) (.node c0 c1 c2 c3) i =
      let r := i % 4
      if r == 0 then c0.get d (i / 4)
      else if r == 1 then c1.get d (i / 4)
      else if r == 2 then c2.get d (i / 4)
      else c3.get d (i / 4) := rfl

private theorem Tree4.get_leaf {α : Type} (d : Nat) (v : α) (i : Nat) :
    Tree4.get d (.leaf v) i = v := by cases d <;> rfl

private theorem Tree4.ofFn_succ {α : Type} (d : Nat) (f : Nat → α) :
    Tree4.ofFn (d + 1) f = .node (Tree4.ofFn d (fun k => f (4 * k)))
      (Tree4.ofFn d (fun k => f (4 * k + 1))) (Tree4.ofFn d (fun k => f (4 * k + 2)))
      (Tree4.ofFn d (fun k => f (4 * k + 3))) := rfl

public theorem Tree4.get_ofFn {α : Type} :
    ∀ (d : Nat) (f : Nat → α) (i : Nat),
      i < 4 ^ d → (Tree4.ofFn d f).get d i = f i
  | 0, f, i, hi => by
    have : i = 0 := by have h1 : 4 ^ 0 = 1 := rfl; omega
    subst this; rfl
  | d + 1, f, i, hi => by
    have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : i / 4 < 4 ^ d := by omega
    rw [Tree4.ofFn_succ, Tree4.get_node]; dsimp only
    have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hm with h | h | h | h <;>
      (simp only [h, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
        show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true];
       rw [get_ofFn d _ _ hdiv]; congr 1; omega)

public theorem Tree4.get_set_same {α : Type} :
    ∀ (d : Nat) (t : Tree4 α) (i : Nat) (v : α),
      (t.set d i v).get d i = v
  | 0, _, _, _ => rfl
  | d + 1, t, i, v => by
    have hNode : ∀ (c0 c1 c2 c3 : Tree4 α),
        (Tree4.set (d + 1) (.node c0 c1 c2 c3) i v).get (d + 1) i = v := fun c0 c1 c2 c3 => by
      rw [Tree4.set_node]
      have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hm with h | h | h | h <;>
        (simp only [h, beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
          show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true];
         rw [Tree4.get_node]; dsimp only
         simp only [h, beq_self_eq_true, ↓reduceIte,
           show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
           show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
           show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true];
         exact get_set_same d _ (i / 4) v)
    cases t with
    | node c0 c1 c2 c3 => exact hNode c0 c1 c2 c3
    | leaf v0 => rw [Tree4.set_leaf]; exact hNode (.leaf v0) (.leaf v0) (.leaf v0) (.leaf v0)

public theorem Tree4.get_set {α : Type} :
    ∀ (d : Nat) (t : Tree4 α) (i j : Nat) (v : α),
      i < 4 ^ d → j < 4 ^ d →
      (t.set d i v).get d j = if j == i then v else t.get d j
  | 0, _, i, j, _, hi, hj => by
    have h1 : 4 ^ 0 = 1 := rfl
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; rfl
  | d + 1, t, i, j, v, hi, hj => by
    have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdi : i / 4 < 4 ^ d := by omega
    have hdj : j / 4 < 4 ^ d := by omega
    have hNode : ∀ (c0 c1 c2 c3 : Tree4 α),
        (Tree4.set (d + 1) (.node c0 c1 c2 c3) i v).get (d + 1) j =
          if j == i then v else (Tree4.node c0 c1 c2 c3).get (d + 1) j := fun c0 c1 c2 c3 => by
      rw [Tree4.set_node]
      have hmi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      have hmj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hmi with hi4 | hi4 | hi4 | hi4 <;> rcases hmj with hj4 | hj4 | hj4 | hj4 <;>
        (simp only [hi4, beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
          show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true];
         rw [Tree4.get_node, Tree4.get_node]; dsimp only
         simp only [hj4, beq_self_eq_true, ↓reduceIte,
           show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
           show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
           show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true])
      all_goals first
        | (have hneq : (j == i) = false := beq_false_of_ne (by omega)
           simp only [hneq, Bool.false_eq_true, ↓reduceIte])
        | ((first
             | rw [get_set d c0 (i / 4) (j / 4) v hdi hdj]
             | rw [get_set d c1 (i / 4) (j / 4) v hdi hdj]
             | rw [get_set d c2 (i / 4) (j / 4) v hdi hdj]
             | rw [get_set d c3 (i / 4) (j / 4) v hdi hdj])
           have hiff : (j / 4 == i / 4) = (j == i) := by
             by_cases h : j = i
             · subst h; simp
             · have hne1 : j / 4 ≠ i / 4 := by omega
               rw [beq_false_of_ne hne1, beq_false_of_ne h]
           rw [hiff])
    cases t with
    | node c0 c1 c2 c3 => exact hNode c0 c1 c2 c3
    | leaf v0 =>
      rw [Tree4.set_leaf, hNode]
      by_cases h : j = i
      · subst h; simp
      · rw [beq_false_of_ne h, Tree4.get_node, Tree4.get_leaf]
        simp only [Bool.false_eq_true, ↓reduceIte, Tree4.get_leaf, ite_self]

public theorem Tree4.get_set_ne {α : Type} (d : Nat) (t : Tree4 α) (i j : Nat) (v : α)
    (hi : i < 4 ^ d) (hj : j < 4 ^ d) (hne : i ≠ j) :
    (t.set d i v).get d j = t.get d j := by
  rw [Tree4.get_set d t i j v hi hj, beq_false_of_ne (Ne.symm hne)]
  rfl

/-- Canonical 32-bit word specialization (`WordTree4 := Tree4 (BitVec 32)`). -/
public abbrev WordTree4 : Type := Tree4 (BitVec 32)

namespace WordTree4

public abbrev get (d : Nat) (t : WordTree4) (i : Nat) : BitVec 32 := Tree4.get d t i
public abbrev set (d : Nat) (t : WordTree4) (i : Nat) (v : BitVec 32) : WordTree4 :=
  Tree4.set d t i v
public abbrev ofFn (d : Nat) (f : Nat → BitVec 32) : WordTree4 := Tree4.ofFn d f
public abbrev Wf (d : Nat) (t : WordTree4) : Prop := Tree4.Wf d t

public theorem wf_ofFn (d : Nat) (f : Nat → BitVec 32) : (ofFn d f).Wf d :=
  Tree4.wf_ofFn d f

public theorem wf_set (d : Nat) (t : WordTree4) (i : Nat) (v : BitVec 32) (hw : t.Wf d) :
    (t.set d i v).Wf d :=
  Tree4.wf_set d t i v hw

public theorem get_ofFn (d : Nat) (f : Nat → BitVec 32) (i : Nat) (hi : i < 4 ^ d) :
    (ofFn d f).get d i = f i :=
  Tree4.get_ofFn d f i hi

public theorem get_set (d : Nat) (t : WordTree4) (i j : Nat) (v : BitVec 32)
    (_hw : t.Wf d) (hi : i < 4 ^ d) (hj : j < 4 ^ d) :
    (t.set d i v).get d j = if j == i then v else t.get d j :=
  Tree4.get_set d t i j v hi hj

end WordTree4

/-! ## Symbolic Register Values (`RVal`) & 64-Bit Limb Projections (`u64Lo`, `u64Hi`) -/

public inductive RVal where
  | val (v : BitVec 32)
  | ptr (tag : Nat) (base off : BitVec 32)

@[expose] public def RVal.eval : RVal → BitVec 32
  | .val v => v
  | .ptr _ base off => base + off

@[expose] public def withVal1 {α : Type} (r : RVal) (f : BitVec 32 → α) : α :=
  match r with
  | .val v => f v
  | .ptr _ b o => f (b + o)

@[expose] public def withVal2 {α : Type} (r1 r2 : RVal) (f : BitVec 32 → BitVec 32 → α) : α :=
  match r1, r2 with
  | .val v1, .val v2 => f v1 v2
  | .val v1, .ptr _ b2 o2 => f v1 (b2 + o2)
  | .ptr _ b1 o1, .val v2 => f (b1 + o1) v2
  | .ptr _ b1 o1, .ptr _ b2 o2 => f (b1 + o1) (b2 + o2)

public theorem option_map_some_exists {α β : Type} {o : Option α} {f : α → β} {v : β}
    (h : o.map f = some v) : ∃ a : α, o = some a ∧ f a = v := by
  cases o with
  | none => cases h
  | some a => simp only [Option.map_some, Option.some.injEq] at h; exact ⟨a, rfl, h⟩

@[expose] public def u64Lo (x : BitVec 64) : BitVec 32 := x.extractLsb' 0 32
@[expose] public def u64Hi (x : BitVec 64) : BitVec 32 := x.extractLsb' 32 32

public theorem u64Lo_zext32_v2 (x : BitVec 32) : u64Lo (x.zeroExtend 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 0 32).getLsbD i = x.getLsbD i
  simp [hi, show i < 64 by omega]

public theorem u64Hi_zext32_v2 (x : BitVec 32) : u64Hi (x.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

@[expose] public def p16LimbV2 : Fin 10 → BitVec 32
  | ⟨0, _⟩ => 0x3ffffed0#32 | ⟨1, _⟩ => 0x1ffffff0#32 | ⟨2, _⟩ => 0x3ffffff0#32
  | ⟨3, _⟩ => 0x1ffffff0#32 | ⟨4, _⟩ => 0x3ffffff0#32 | ⟨5, _⟩ => 0x1ffffff0#32
  | ⟨6, _⟩ => 0x3ffffff0#32 | ⟨7, _⟩ => 0x1ffffff0#32 | ⟨8, _⟩ => 0x3ffffff0#32
  | ⟨9, _⟩ => 0x1ffffff0#32

public theorem bv32_sub_toNat_of_le_v2 (a b : BitVec 32) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; have ha := a.isLt; have hb := b.isLt
  have h1 : 2 ^ 32 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 32 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

public theorem zext64_toNat_v2 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (x.setWidth 64).toNat = x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

public theorem sum10_pair_v2
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) =
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) +
    (a5 + b5) + (a6 + b6) + (a7 + b7) + (a8 + b8) + (a9 + b9) := by ac_rfl

public theorem nat_mod_neg16_eq (p x y : Nat) (hp : 0 < p) (hEq : y + x = 16 * p) :
    y % p = (p - x % p) % p := by
  have h1 : (y % p + x % p) % p = 0 := by rw [← Nat.add_mod, hEq, Nat.mul_mod_left]
  have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
  generalize y % p = ym at h1 hy ⊢; generalize x % p = xm at h1 hx ⊢
  by_cases hlt : ym + xm < p
  · rw [Nat.mod_eq_of_lt hlt] at h1
    have : ym = 0 ∧ xm = 0 := by omega
    rw [this.1, this.2, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    rw [show p - xm = ym by omega, Nat.mod_eq_of_lt hy]

public theorem nat_mod_sub16_eq (p x y z : Nat) (hp : 0 < p) (hEq : z + y = x + 16 * p) :
    z % p = (x + p - y % p) % p := by
  have h1 : (z + y) % p = (x + 16 * p) % p := congrArg (· % p) hEq
  rw [Nat.add_mul_mod_self_right] at h1
  have h2 : (z % p + y % p) % p = x % p := by rw [← Nat.add_mod]; exact h1
  have hz := Nat.mod_lt z hp; have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
  have hRedX : (x + p - y % p) % p = (x % p + p - y % p) % p := by
    rw [Nat.add_sub_assoc (Nat.le_of_lt hy), Nat.add_sub_assoc (Nat.le_of_lt hy),
        Nat.add_mod x (p - y % p), Nat.add_mod (x % p) (p - y % p), Nat.mod_mod]
  rw [hRedX]
  generalize z % p = zm at h2 hz ⊢; generalize y % p = ym at h2 hy ⊢
  generalize x % p = xm at h2 hx ⊢
  by_cases hlt : zm + ym < p
  · rw [Nat.mod_eq_of_lt hlt] at h2
    rw [show xm + p - ym = zm + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    rw [show xm + p - ym = zm by omega, Nat.mod_eq_of_lt hz]

public theorem bv32_even_mask_lsb_v2 (ra : BitVec 32) (hAl : ra.toNat % 2 = 0) :
    (ra + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = ra := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  rw [h0, BitVec.add_zero]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have hlsb : ra.getLsbD 0 = false := by rw [BitVec.getLsbD, Nat.testBit_zero]; simp [hAl]
    rw [hlsb]; rfl
  · have h1 : (1#32).getLsbD i = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat]
      have : (1 % 2 ^ 32 : Nat) = 1 := rfl
      rw [this]; cases i with | zero => exact absurd rfl hi0 | succ _ => simp [Nat.testBit_succ]
    rw [h1]; simp [hi]

public theorem u32_mul_lo (a b : BitVec 32) :
    a * b = (a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_mul,
      zext64_toNat_v2, zext64_toNat_v2, Nat.shiftRight_zero]
  exact (Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)).symm

public theorem u64_add_lo_v2 (x y : BitVec 64) :
    x.extractLsb' 0 32 + y.extractLsb' 0 32 = (x + y).extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_mod, Nat.mod_mod,
      ← Nat.add_mod]

public theorem u64_add_hi_v2 (x y : BitVec 64) :
    (if (x.extractLsb' 0 32 + y.extractLsb' 0 32).ult (x.extractLsb' 0 32)
      then 1#32 else 0#32) + (x.extractLsb' 32 32 + y.extractLsb' 32 32) =
      (x + y).extractLsb' 32 32 := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hHi : ∀ z : BitVec 64, (z.extractLsb' 32 32).toNat = z.toNat / 2 ^ 32 := fun z => by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := z.isLt; omega)
  have hLo : ∀ z : BitVec 64, (z.extractLsb' 0 32).toNat = z.toNat % 2 ^ 32 := fun z => by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hult : (x.extractLsb' 0 32 + y.extractLsb' 0 32).ult (x.extractLsb' 0 32) =
      decide (2 ^ 32 ≤ x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) := by
    change decide ((x.extractLsb' 0 32 + y.extractLsb' 0 32).toNat < (x.extractLsb' 0 32).toNat) = _
    rw [BitVec.toNat_add, hLo, hLo]
    by_cases hc : 2 ^ 32 ≤ x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32
    · have h1 : (x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) % 2 ^ 32 < x.toNat % 2 ^ 32 := by
        have hm1 : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hm2 : y.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hsub : x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32 =
            (x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32 - 2 ^ 32) + 2 ^ 32 := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [decide_eq_true h1, decide_eq_true hc]
    · have h1 : ¬((x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) % 2 ^ 32 < x.toNat % 2 ^ 32) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [decide_eq_false h1, decide_eq_false hc]
  rw [hult, BitVec.toNat_add, BitVec.toNat_add, hHi, hHi, hHi, BitVec.toNat_add]
  by_cases hc : 2 ^ 32 ≤ x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32 <;>
    simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
               BitVec.toNat_ofNat] <;> omega

/-- Pure-GMP 1024-bit chunk byte shift using `<= 248`-bit right shifts (`<= 256` threshold). -/
@[expose] public def shrChunk1024 (x bOff : Nat) : Nat :=
  let c256 := 0x10000000000000000000000000000000000000000000000000000000000000000
  let q := match bOff >>> 5 with
    | 0 => x
    | 1 => x / c256
    | 2 => x / (c256 * c256)
    | _ => x / (c256 * c256 * c256)
  q >>> ((bOff &&& 31) <<< 3)

private theorem shrChunk1024_aux (x b k : Nat) (hk : k = 256) (hb : b < 128)
    (hc : (0x10000000000000000000000000000000000000000000000000000000000000000 : Nat) = 2 ^ k) :
    shrChunk1024 x b = x >>> (b <<< 3) := by
  unfold shrChunk1024
  have hbDiv : b >>> 5 = b / 32 := Nat.shiftRight_eq_div_pow b 5
  have hbMod : b &&& 31 = b % 32 := by
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [hc, hbDiv, hbMod, Nat.shiftRight_eq_div_pow _ ((b % 32) <<< 3),
      Nat.shiftRight_eq_div_pow x (b <<< 3), Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl]
  have hCases : b / 32 = 0 ∨ b / 32 = 1 ∨ b / 32 = 2 ∨ b / 32 = 3 := by omega
  rcases hCases with h | h | h | h
  · rw [h]; change x / 2 ^ (b % 32 * 8) = x / 2 ^ (b * 8)
    rw [show b % 32 = b by omega]
  · rw [h]; change x / 2 ^ k / 2 ^ (b % 32 * 8) = x / 2 ^ (b * 8)
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show k + b % 32 * 8 = b * 8 by omega]
  · rw [h]; change x / (2 ^ k * 2 ^ k) / 2 ^ (b % 32 * 8) = x / 2 ^ (b * 8)
    rw [← Nat.pow_add, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show k + k + b % 32 * 8 = b * 8 by omega]
  · rw [h]; change x / (2 ^ k * 2 ^ k * 2 ^ k) / 2 ^ (b % 32 * 8) = x / 2 ^ (b * 8)
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show k + k + k + b % 32 * 8 = b * 8 by omega]

public theorem shrChunk1024_eq (x off : Nat) :
    shrChunk1024 x (off &&& 127) = x >>> ((off &&& 127) <<< 3) := by
  have hb : (off &&& 127) < 128 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt off (by decide)
  exact shrChunk1024_aux x (off &&& 127) 256 rfl hb rfl

@[expose] public def byteAtGenB (sz : Nat) (getChunk : Nat → Nat) (off : Nat) : UInt8 :=
  match Nat.blt off sz with
  | true => UInt8.ofNat ((shrChunk1024 (getChunk (off >>> 7)) (off &&& 127)) &&& 0xFF)
  | false => 0

public theorem byteAtGenB_eq (sz : Nat) (getChunk : Nat → Nat) (off : Nat) :
    byteAtGenB sz getChunk off =
      (if off < sz then UInt8.ofNat (((getChunk (off >>> 7)) >>> ((off &&& 127) <<< 3)) &&& 0xFF)
       else 0) := by
  unfold byteAtGenB
  by_cases h : off < sz
  · rw [Nat.blt_eq.mpr h, ite_eq_left h, shrChunk1024_eq]
  · rw [Bool.eq_false_iff.mpr fun hb => h (Nat.blt_eq.mp hb), ite_eq_right h]

@[expose] public def u16AtOf (bAt : Nat → UInt8) (off : Nat) : BitVec 16 :=
  (bAt (off + 1)).toBitVec ++ (bAt off).toBitVec

@[expose] public def u32AtOf (bAt : Nat → UInt8) (off : Nat) : BitVec 32 :=
  (bAt (off + 3)).toBitVec ++
    ((bAt (off + 2)).toBitVec ++ ((bAt (off + 1)).toBitVec ++ (bAt off).toBitVec))

@[expose] public def withBv4 {α : Type} (x : BitVec 4) (k : BitVec 4 → α) : α :=
  match x.toNat with
  | 0 => k 0#4 | 1 => k 1#4 | 2 => k 2#4 | 3 => k 3#4
  | 4 => k 4#4 | 5 => k 5#4 | 6 => k 6#4 | 7 => k 7#4
  | 8 => k 8#4 | 9 => k 9#4 | 10 => k 10#4 | 11 => k 11#4
  | 12 => k 12#4 | 13 => k 13#4 | 14 => k 14#4 | _ => k 15#4

public theorem withBv4_eq {α : Type} (x : BitVec 4) (k : BitVec 4 → α) :
    withBv4 x k = k x := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 16 n))

@[expose] public def withStrictBv32 {α : Type} (x : BitVec 32) (k : BitVec 32 → α) : α :=
  withBv4 (x.extractLsb' 28 4) fun b7 =>
  withBv4 (x.extractLsb' 24 4) fun b6 =>
  withBv4 (x.extractLsb' 20 4) fun b5 =>
  withBv4 (x.extractLsb' 16 4) fun b4 =>
  withBv4 (x.extractLsb' 12 4) fun b3 =>
  withBv4 (x.extractLsb' 8 4) fun b2 =>
  withBv4 (x.extractLsb' 4 4) fun b1 =>
  withBv4 (x.extractLsb' 0 4) fun b0 =>
    k (b7 ++ (b6 ++ (b5 ++ (b4 ++ (b3 ++ (b2 ++ (b1 ++ b0)))))))

private theorem bv32_repack4 (x : BitVec 32) :
    x.extractLsb' 28 4 ++ (x.extractLsb' 24 4 ++ (x.extractLsb' 20 4 ++
      (x.extractLsb' 16 4 ++ (x.extractLsb' 12 4 ++ (x.extractLsb' 8 4 ++
        (x.extractLsb' 4 4 ++ x.extractLsb' 0 4)))))) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ =>
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; rfl
  | n + 32, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 32 n))

public theorem withStrictBv32_eq {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    withStrictBv32 x k = k x := by
  unfold withStrictBv32; simp only [withBv4_eq, bv32_repack4]

private theorem u8_ofNat_getLsbD (w k i : Nat) (hi : i < 8) :
    (UInt8.ofNat ((w >>> k) &&& 0xFF)).toBitVec.getLsbD i = w.testBit (k + i) := by
  change (BitVec.ofNat 8 ((w >>> k) &&& 0xFF)).getLsbD i = w.testBit (k + i)
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      Nat.testBit_and, Nat.testBit_shiftRight]
  have hff : (0xFF : Nat).testBit i = true := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | n + 8, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 8 n))
  rw [hff, Bool.and_true]

private theorem byteAtGenB_add_in_chunk (sz : Nat) (getChunk : Nat → Nat) (off k : Nat)
    (hSz : off + k < sz) (hIn : (off &&& 127) + k < 128) :
    byteAtGenB sz getChunk (off + k) =
      UInt8.ofNat (((shrChunk1024 (getChunk (off >>> 7)) (off &&& 127)) >>> (8 * k)) &&& 0xFF) := by
  have hAnd : ∀ n, n &&& 127 = n % 128 := fun n => by
    rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hShr7 : ∀ n, n >>> 7 = n / 128 := fun n => Nat.shiftRight_eq_div_pow n 7
  rw [hAnd] at hIn
  have hDiv : (off + k) >>> 7 = off >>> 7 := by rw [hShr7, hShr7]; omega
  have hMod : (off + k) &&& 127 = (off &&& 127) + k := by rw [hAnd, hAnd]; omega
  rw [byteAtGenB_eq, ite_eq_left hSz, shrChunk1024_eq, hDiv, hMod]
  have hShift : ∀ (c a b : Nat), (c >>> (a <<< 3)) >>> (8 * b) = c >>> ((a + b) <<< 3) := by
    intro c a b
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact congrArg (fun e => c / 2 ^ e) (by omega)
  rw [hShift]

public theorem u16AtOf_in_chunk (sz : Nat) (getChunk : Nat → Nat) (off : Nat)
    (hSz : off + 2 ≤ sz) (hIn : (off &&& 127) + 1 < 128) :
    u16AtOf (byteAtGenB sz getChunk) off =
      BitVec.ofNat 16 (shrChunk1024 (getChunk (off >>> 7)) (off &&& 127)) := by
  unfold u16AtOf
  have h0 := byteAtGenB_add_in_chunk sz getChunk off 0 (by omega) (by omega)
  have h1 := byteAtGenB_add_in_chunk sz getChunk off 1 (by omega) hIn
  rw [Nat.add_zero] at h0; rw [h0, h1]
  generalize shrChunk1024 (getChunk (off >>> 7)) (off &&& 127) = w
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp only [h8]
    exact (u8_ofNat_getLsbD w 0 i h8).trans (congrArg w.testBit (Nat.zero_add i))
  · simp only [h8]
    exact (u8_ofNat_getLsbD w 8 (i - 8) (by omega)).trans (congrArg w.testBit (by omega))

public theorem u32AtOf_in_chunk (sz : Nat) (getChunk : Nat → Nat) (off : Nat)
    (hSz : off + 4 ≤ sz) (hIn : (off &&& 127) ≤ 124) :
    u32AtOf (byteAtGenB sz getChunk) off =
      BitVec.ofNat 32 (shrChunk1024 (getChunk (off >>> 7)) (off &&& 127)) := by
  unfold u32AtOf
  have h0 := byteAtGenB_add_in_chunk sz getChunk off 0 (by omega) (by omega)
  have h1 := byteAtGenB_add_in_chunk sz getChunk off 1 (by omega) (by omega)
  have h2 := byteAtGenB_add_in_chunk sz getChunk off 2 (by omega) (by omega)
  have h3 := byteAtGenB_add_in_chunk sz getChunk off 3 (by omega) (by omega)
  rw [Nat.add_zero] at h0; rw [h0, h1, h2, h3]
  generalize shrChunk1024 (getChunk (off >>> 7)) (off &&& 127) = w
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp only [h8, show i < 8 + 8 by omega, show i < 8 + (8 + 8) by omega]
    exact (u8_ofNat_getLsbD w 0 i h8).trans (congrArg w.testBit (Nat.zero_add i))
  · by_cases h16 : i < 16
    · simp only [h8, show i < 8 + 8 by omega, show i < 8 + (8 + 8) by omega]
      exact (u8_ofNat_getLsbD w 8 (i - 8) (by omega)).trans (congrArg w.testBit (by omega))
    · by_cases h24 : i < 24
      · simp only [show ¬(i < 8 + 8) by omega, show i < 8 + (8 + 8) by omega]
        exact (u8_ofNat_getLsbD w 16 (i - (8 + 8)) (by omega)).trans
          (congrArg w.testBit (by omega))
      · simp only [show ¬(i < 8 + (8 + 8)) by omega]
        exact (u8_ofNat_getLsbD w 24 (i - (8 + (8 + 8))) (by omega)).trans
          (congrArg w.testBit (by omega))

/-! ## Shared BitVec & Nat Arithmetic Helpers (`Verify/Boot0` Deduplicated Core) -/

public theorem bv32_and_m29_toNat (x : BitVec 32) :
    (x &&& 0x1fffffff#32).toNat = x.toNat % 2 ^ 29 := by
  rw [BitVec.toNat_and, show (0x1fffffff#32 : BitVec 32).toNat = 2 ^ 29 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

public theorem bv32_ushiftRight_toNat (x : BitVec 32) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = _; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv64_ushiftRight_toNat (x : BitVec 64) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = _; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem u64Lo_toNat (x : BitVec 64) : (u64Lo x).toNat = x.toNat % 2 ^ 32 := by
  unfold u64Lo; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

public theorem bv64_and_m26_toNat (x : BitVec 64) :
    (x &&& 0x03ffffff#64).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and, show (0x03ffffff#64 : BitVec 64).toNat = 2 ^ 26 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_and_m25_toNat (x : BitVec 64) :
    (x &&& 0x01ffffff#64).toNat = x.toNat % 2 ^ 25 := by
  rw [BitVec.toNat_and, show (0x01ffffff#64 : BitVec 64).toNat = 2 ^ 25 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

public theorem carry_preserves (x y k : Nat) :
    x % 2 ^ k + (y + x / 2 ^ k) * 2 ^ k = x + y * 2 ^ k := by
  have h := Nat.mod_add_div x (2 ^ k)
  rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_comm (x % 2 ^ k) (y * 2 ^ k), Nat.add_assoc,
      Nat.mul_comm (x / 2 ^ k) (2 ^ k), h, Nat.add_comm]

public theorem bv32_and3_of_mod4 (x : BitVec 32) (h : x.toNat % 4 = 0) :
    x &&& 3#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact h

public theorem bv32_neg_and3_of_mod4 (x : BitVec 32) (h : x.toNat % 4 = 0) :
    (0#32 - x) &&& 3#32 = 0#32 := by
  apply bv32_and3_of_mod4
  rw [BitVec.toNat_sub, BitVec.toNat_zero]; have := x.isLt; omega

public theorem bv32_and_neg4_of_mod4 (x : BitVec 32) (h : x.toNat % 4 = 0) :
    x &&& (-4 : Int64).toBitVec.setWidth 32 = x := by
  have hm : ((-4 : Int64).toBitVec.setWidth 32 : BitVec 32) = ~~~3#32 := by decide
  rw [hm]
  have hAnd0 : x &&& 3#32 = 0#32 := bv32_and3_of_mod4 x h
  have hSplit : (x &&& ~~~3#32) ||| (x &&& 3#32) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
               decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases (3#32 : BitVec 32).getLsbD i <;> rfl
  rw [hAnd0, BitVec.or_zero] at hSplit; exact hSplit

public theorem bv32_xor_127 (k : Nat) (hk : k < 128) :
    BitVec.ofNat 32 k ^^^ 127#32 = BitVec.ofNat 32 (127 - k) := by
  have h1 : BitVec.ofNat 32 k = (BitVec.ofNat 7 k).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  rw [h1, show (127#32 : BitVec 32) = (BitVec.allOnes 7).setWidth 32 by decide,
      ← BitVec.setWidth_xor, BitVec.xor_allOnes]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (by omega : 127 - k < 2 ^ 32)]

public theorem bv32_in_span_iff {a k : BitVec 32} {n : Nat} (hNW : a.toNat + n ≤ 2 ^ 32) :
    (k - a).toNat < n ↔ a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + n := by
  have hk := k.isLt; have ha := a.isLt; rw [BitVec.toNat_sub]
  by_cases hle : a.toNat ≤ k.toNat
  · have hMod : (2 ^ 32 - a.toNat + k.toNat) % 2 ^ 32 = k.toNat - a.toNat := by
      rw [show 2 ^ 32 - a.toNat + k.toNat = 2 ^ 32 + (k.toNat - a.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hMod]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
