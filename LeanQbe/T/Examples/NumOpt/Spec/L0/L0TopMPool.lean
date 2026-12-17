/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0TopMPool`: Single-Pass Rashomon Top-`M` Diverse Solution Pool

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact theory for single-pass Branch-and-Bound
certification of the **Best-`M` Distinct-Support Solution Set** (Rashomon Top-`M` pool) under
either cardinality-capped (`‖β‖₀ ≤ q`) or exact-cardinality (`‖β‖₀ = q`) feasibility (`CardMode`):
1. **Support Equivalence & Sorted `TopMPool` Data Structure**:
   - `suppMask`, `suppEq`, `TopMEntry`, `TopMPool`, `poolThreshold`, `poolInsertDistinct`,
     `poolUpdateSameSupp`, and `TopMPoolValid` (size `≤ M`, pairwise-distinct supports,
     sorted ascending upper bounds `pHi`, valid upper bounds `primalL0Obj ≤ pHi`).
2. **3-Clause Single-Pass Invariant `L0TopMPoolInv` & All Transitions**:
   - `l0_topm_init`, `l0_topm_insert_distinct`, `l0_topm_update_same_supp`, `l0_topm_prune`,
     `l0_topm_branch`, `l0_topm_screen`, `l0_topm_screen_partial`, `l0_topm_collapse`,
     `l0_topm_exact_collapse_to1`, `l0_topm_infeasible_gt`, `l0_topm_exact_infeasible`, and
     `l0_topm_close_leaf`.
3. **Global Top-`M` Rashomon Optimality Theorem (`l0_topm_stack_empty_rashomon_opt`)**:
   When `stack = []`, every feasible `β` outside `pool`'s supports is provably no better than the
   `M`-th pool member within `tol`, every pool member is `tol`-optimal on its own support, and
   `pool.len = M` whenever at least `M` distinct feasible supports exist!
4. **Non-Degeneracy & Minimum-Effect Pool (`l0_topm_nondeg_exact_card`, `L0TopMMinEffectPoolInv`)**:
   `CardMode.exact q` enforces pairwise-incomparable supports (preventing strict-subset nesting
   only; `ε`-tiny dummy padding still requires `MinEffectFeas δ_min` with `0 < δ_min`).
   `L0TopMMinEffectPoolInv` integrates `MinEffectFeas δ_min` directly into the Top-`M` pool
   invariant, Rashomon theorem (`l0_topm_min_effect_rashomon_opt`), and closed sign-split leaves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_add_le_r {a b : Rat} (h : a ≤ b) (c : Rat) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h
private theorem r_add_le_l {a b : Rat} (h : a ≤ b) (c : Rat) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_add_le_r h1 c) (r_add_le_l h2 b)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_sub_np {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have := r_add_le_r h (-b); rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
private theorem r_add_sub_add_r (a b c : Rat) : a + c - (b + c) = a - b := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show a + c + (-b + -c) = (a + -b) + (c + -c) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)
private theorem r_ne_pos {a : Rat} (h : 0 < a) : a ≠ 0 := fun hz => r_not_le h (hz ▸ Rat.le_refl)
private theorem r_ne_neg {a : Rat} (h : a < 0) : a ≠ 0 := fun hz => r_not_le h (hz ▸ Rat.le_refl)
private theorem r_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at this
private theorem r_neg_neg_lt {a : Rat} (h : 0 < a) : -a < 0 := by
  have := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at this
private theorem r_le_neg {a b : Rat} (h : b ≤ -a) : a ≤ -b := by
  have := Rat.neg_le_neg h; rwa [Rat.neg_neg] at this
private theorem r_sub_le_trans {a b c d t : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : b - c ≤ t) :
    a - d ≤ t := Rat.le_trans (r_sub_le h1 h2) h3

/-! ## 1. Support Equivalence, `TopMPool`, & Sorted Pool Operations -/

/-- Boolean support mask of `β : RVec p`: `true` iff `β j ≠ 0`. -/
@[expose] public def suppMask {p : Nat} (β : RVec p) : Fin p → Bool :=
  fun j => if β j = 0 then false else true

/-- Support equivalence: `β₁` and `β₂` have identical nonzero coordinate sets. -/
@[expose] public def suppEq {p : Nat} (β₁ β₂ : RVec p) : Prop :=
  ∀ j : Fin p, (β₁ j = 0) ↔ (β₂ j = 0)

/-- Single incumbent entry in a Top-`M` diverse solution pool. -/
public structure TopMEntry (p : Nat) where
  beta : RVec p
  pHi : Rat

/-- Default sentinel entry for total `getD` indexing. -/
@[expose] public def defaultTopMEntry (p : Nat) : TopMEntry p :=
  ⟨fun _ => 0, 0⟩

/-- Top-`M` diverse solution pool stored in ascending order of `pHi`. -/
public structure TopMPool (p : Nat) where
  entries : List (TopMEntry p)

namespace TopMPool

/-- Empty Top-`M` pool. -/
@[expose] public def empty {p : Nat} : TopMPool p := ⟨[]⟩

/-- Current number of incumbents stored in the pool. -/
@[expose] public def len {p : Nat} (pool : TopMPool p) : Nat :=
  pool.entries.length

/-- `i`-th incumbent vector in the pool (or zero vector if `i ≥ pool.len`). -/
@[expose] public def beta {p : Nat} (pool : TopMPool p) (i : Nat) : RVec p :=
  (pool.entries.getD i (defaultTopMEntry p)).beta

/-- `i`-th certified primal upper bound in the pool (or `0` if `i ≥ pool.len`). -/
@[expose] public def pHi {p : Nat} (pool : TopMPool p) (i : Nat) : Rat :=
  (pool.entries.getD i (defaultTopMEntry p)).pHi

end TopMPool

/-- Dynamic Top-`M` pruning threshold: `none` while the pool has fewer than `M` entries (or
`M = 0`), otherwise `some (pool.pHi (M - 1))` (the `M`-th worst upper bound). -/
@[expose] public def poolThreshold {p : Nat} (M : Nat) (pool : TopMPool p) : Option Rat :=
  if M = 0 ∨ pool.len < M then none else some (pool.pHi (M - 1))

/-- Insert `e` into a `pHi`-sorted list while preserving ascending `pHi` order (`≤` breaks ties by
inserting earlier, so the worst element at index `M - 1` is always evicted on overflow). -/
@[expose] public def insertSorted {p : Nat} (e : TopMEntry p) :
    List (TopMEntry p) → List (TopMEntry p)
  | [] => [e]
  | x :: xs => if e.pHi ≤ x.pHi then e :: x :: xs else x :: insertSorted e xs

/-- Remove the element at index `idx` from a list. -/
@[expose] public def removeAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: removeAt k xs

/-- Insert a distinct-support candidate `e` into `pool`, keeping at most the best `M` entries. -/
@[expose] public def poolInsertDistinct {p : Nat} (M : Nat) (pool : TopMPool p)
    (e : TopMEntry p) : TopMPool p :=
  ⟨(insertSorted e pool.entries).take M⟩

/-- Replace entry `idx` (same support) with an improved candidate `e` and restore sorted order. -/
@[expose] public def poolUpdateSameSupp {p : Nat} (pool : TopMPool p) (idx : Nat)
    (e : TopMEntry p) : TopMPool p :=
  ⟨insertSorted e (removeAt idx pool.entries)⟩

/-- Validity invariant for a Top-`M` diverse solution pool under `(P, mode, M)`:
- `pool.len ≤ M`,
- every entry is box-feasible, `CardFeas mode`, and has `primalL0Obj P (pool.beta a) ≤ pool.pHi a`,
- pairwise-distinct supports (`a ≠ b → ¬ suppEq (pool.beta a) (pool.beta b)`),
- sorted ascending upper bounds (`a ≤ b → pool.pHi a ≤ pool.pHi b`). -/
@[expose] public def TopMPoolValid {m p : Nat} (P : L0BwenProb m p) (mode : CardMode)
    (M : Nat) (pool : TopMPool p) : Prop :=
  pool.len ≤ M ∧
  (∀ a : Nat, a < pool.len →
    P.BoxFeas (pool.beta a) ∧ CardFeas mode (pool.beta a) ∧
    P.primalL0Obj (pool.beta a) ≤ pool.pHi a) ∧
  (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b → ¬ suppEq (pool.beta a) (pool.beta b)) ∧
  (∀ a b : Nat, a ≤ b → b < pool.len → pool.pHi a ≤ pool.pHi b)

/-- Minimum-effect non-degeneracy predicate: every nonzero entry has magnitude `≥ δ_min`. -/
@[expose] public def MinEffectFeas {p : Nat} (δ_min : Rat) (β : RVec p) : Prop :=
  ∀ j : Fin p, β j = 0 ∨ δ_min ≤ (β j).abs

public section

theorem suppEq_refl {p : Nat} (β : RVec p) : suppEq β β :=
  fun _ => Iff.rfl

theorem suppEq_symm {p : Nat} {β₁ β₂ : RVec p} (h : suppEq β₁ β₂) : suppEq β₂ β₁ :=
  fun j => (h j).symm

theorem suppEq_trans {p : Nat} {β₁ β₂ β₃ : RVec p}
    (h1 : suppEq β₁ β₂) (h2 : suppEq β₂ β₃) : suppEq β₁ β₃ :=
  fun j => (h1 j).trans (h2 j)

theorem suppEq_iff_suppMask {p : Nat} (β₁ β₂ : RVec p) :
    suppEq β₁ β₂ ↔ suppMask β₁ = suppMask β₂ := by
  constructor
  · intro h
    funext j; unfold suppMask
    by_cases h1 : β₁ j = 0
    · have h2 := (h j).mp h1; simp [h1, h2]
    · have h2 : β₂ j ≠ 0 := fun hz => h1 ((h j).mpr hz)
      simp [h1, h2]
  · intro h j
    have hj := congrFun h j
    unfold suppMask at hj
    by_cases h1 : β₁ j = 0 <;> by_cases h2 : β₂ j = 0 <;> simp [h1, h2] at hj ⊢

theorem suppEq_supportCount {p : Nat} {β₁ β₂ : RVec p} (h : suppEq β₁ β₂) :
    supportCount β₁ = supportCount β₂ := by
  unfold supportCount
  refine finCount_congr fun j => ?_
  by_cases h1 : β₁ j = 0
  · have h2 := (h j).mp h1; simp [h1, h2]
  · have h2 : β₂ j ≠ 0 := fun hz => h1 ((h j).mpr hz)
    simp [h1, h2]

theorem poolThreshold_eq_some_iff {p : Nat} {M : Nat} {pool : TopMPool p} {U : Rat} :
    poolThreshold M pool = some U ↔ (0 < M ∧ M ≤ pool.len ∧ U = pool.pHi (M - 1)) := by
  unfold poolThreshold
  by_cases h : M = 0 ∨ pool.len < M
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hM, hle, _⟩; exact h.elim (Nat.ne_of_gt hM) (Nat.not_lt.mpr hle)
  · simp only [h, ↓reduceIte, Option.some.injEq]
    constructor
    · intro heq
      exact ⟨Nat.pos_of_ne_zero (fun h0 => h (Or.inl h0)),
        Nat.le_of_not_lt (fun hlt => h (Or.inr hlt)), heq.symm⟩
    · intro ⟨_, _, heq⟩; exact heq.symm

end

/-! ## 2. List Indexing, `Pairwise`, `insertSorted`, & `removeAt` Lemmas -/

private theorem getD_mem_of_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ k =>
      simp only [List.length_cons] at hi
      exact List.mem_cons_of_mem a (ih (Nat.lt_of_succ_lt_succ hi))

private theorem exists_getD_of_mem {α : Type} (l : List α) (d : α) {x : α} (hx : x ∈ l) :
    ∃ i : Nat, i < l.length ∧ l.getD i d = x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact ⟨0, by simp, rfl⟩
    · rcases ih ht with ⟨k, hk, heq⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩

private theorem getD_take_of_lt {α : Type} (l : List α) (d : α) {n i : Nat} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  induction l generalizing n i with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ n =>
      cases i with
      | zero => rfl
      | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem pairwise_iff_getD {α : Type} (R : α → α → Prop) (l : List α) (d : α) :
    l.Pairwise R ↔ ∀ a b : Nat, a < b → b < l.length → R (l.getD a d) (l.getD b d) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons, ih]
    constructor
    · intro ⟨hx, hxs⟩ a b hab hb
      cases a with
      | zero =>
        cases b with
        | zero => exact absurd hab (Nat.not_lt_zero _)
        | succ b' => exact hx (xs.getD b' d) (getD_mem_of_lt xs d (Nat.lt_of_succ_lt_succ hb))
      | succ a' =>
        cases b with
        | zero => exact absurd hab (Nat.not_lt_zero _)
        | succ b' => exact hxs a' b' (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)
    · intro h
      refine ⟨fun y hy => ?_, fun a b hab hb => h (a + 1) (b + 1) (Nat.succ_lt_succ hab)
        (Nat.succ_lt_succ hb)⟩
      rcases exists_getD_of_mem xs d hy with ⟨k, hk, rfl⟩
      exact h 0 (k + 1) (Nat.zero_lt_succ k) (Nat.succ_lt_succ hk)

private theorem pairwise_take {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (n : Nat) : (l.take n).Pairwise R := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hc := List.pairwise_cons.mp hp
      rw [List.take_succ_cons, List.pairwise_cons]
      exact ⟨fun y hy => hc.1 y (List.mem_of_mem_take hy), ih hc.2 n⟩

private theorem insertSorted_length {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p)) :
    (insertSorted e l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold insertSorted
    split
    · simp
    · simp [ih]

private theorem insertSorted_mem {p : Nat} (e x : TopMEntry p) (l : List (TopMEntry p)) :
    x ∈ insertSorted e l ↔ x = e ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih, or_left_comm]

private theorem insertSorted_sorted {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : l.Pairwise (fun x y => x.pHi ≤ y.pHi)) :
    (insertSorted e l).Pairwise (fun x y => x.pHi ≤ y.pHi) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hc := List.pairwise_cons.mp hs
    unfold insertSorted
    by_cases hle : e.pHi ≤ y.pHi
    · simp only [hle, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, hc.1, hc.2⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hys
      · exact hle
      · exact Rat.le_trans hle (hc.1 z hys)
    · simp only [hle, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hc.2⟩
      rw [insertSorted_mem] at hz
      rcases hz with rfl | hys
      · exact Rat.le_of_lt (Rat.not_le.mp hle)
      · exact hc.1 z hys

private theorem insertSorted_distinct {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hd : l.Pairwise (fun x y => ¬ suppEq x.beta y.beta))
    (hne : ∀ x ∈ l, ¬ suppEq e.beta x.beta) :
    (insertSorted e l).Pairwise (fun x y => ¬ suppEq x.beta y.beta) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hc := List.pairwise_cons.mp hd
    unfold insertSorted
    split
    · rw [List.pairwise_cons]
      exact ⟨hne, hd⟩
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hc.2 (fun x hx => hne x (List.mem_cons_of_mem y hx))⟩
      rw [insertSorted_mem] at hz
      rcases hz with rfl | hys
      · intro h; exact hne y List.mem_cons_self (suppEq_symm h)
      · exact hc.1 z hys

/-- Exact structural eviction identity: inserting `e` with `e.pHi ≤ last(l).pHi` and taking
`l.length` elements equals inserting `e` into `l.take (l.length - 1)` (evicting ONLY `last(l)`)! -/
private theorem insertSorted_take_exact {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hne : 0 < l.length)
    (hle_last : e.pHi ≤ (l.getD (l.length - 1) (defaultTopMEntry p)).pHi) :
    (insertSorted e l).take l.length = insertSorted e (l.take (l.length - 1)) := by
  induction l with
  | nil => simp at hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, List.take_zero]
        at hle_last ⊢
      have hle' : e.pHi ≤ x.pHi := hle_last
      unfold insertSorted
      simp [hle']
    | cons y ys =>
      have hne_tail : 0 < (y :: ys).length := by simp
      have hle_tail :
          e.pHi ≤ ((y :: ys).getD ((y :: ys).length - 1) (defaultTopMEntry p)).pHi := by
        simpa using hle_last
      have iht := ih hne_tail hle_tail
      have hlen : (x :: y :: ys).length = (y :: ys).length + 1 := rfl
      have htake_sub : (x :: y :: ys).take ((x :: y :: ys).length - 1) =
          x :: (y :: ys).take ((y :: ys).length - 1) := by
        simp [List.take_succ_cons]
      rw [htake_sub]
      unfold insertSorted
      by_cases hle : e.pHi ≤ x.pHi
      · simp only [hle, ↓reduceIte, hlen, List.take_succ_cons]
        rfl
      · simp only [hle, ↓reduceIte, hlen, List.take_succ_cons]
        rw [iht]

private theorem removeAt_length {α : Type} (idx : Nat) (l : List α) (h : idx < l.length) :
    (removeAt idx l).length + 1 = l.length := by
  induction l generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => simp [removeAt]
    | succ k => exact congrArg (· + 1) (ih k (Nat.lt_of_succ_lt_succ h))

private theorem removeAt_mem_subset {α : Type} {idx : Nat} {l : List α} {x : α}
    (hx : x ∈ removeAt idx l) : x ∈ l := by
  induction l generalizing idx with
  | nil => simp [removeAt] at hx
  | cons a t ih =>
    cases idx with
    | zero => exact List.mem_cons_of_mem a hx
    | succ k =>
      simp only [removeAt, List.mem_cons] at hx ⊢
      rcases hx with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (ih ht)

private theorem removeAt_pairwise {α : Type} {R : α → α → Prop} (idx : Nat) {l : List α}
    (hp : l.Pairwise R) : (removeAt idx l).Pairwise R := by
  induction l generalizing idx with
  | nil => simp [removeAt]
  | cons a t ih =>
    have hc := List.pairwise_cons.mp hp
    cases idx with
    | zero => exact hc.2
    | succ k =>
      simp only [removeAt, List.pairwise_cons]
      exact ⟨fun y hy => hc.1 y (removeAt_mem_subset hy), ih k hc.2⟩

private theorem removeAt_mem_of_ne {α : Type} (l : List α) (d : α) {idx a : Nat}
    (ha : a < l.length) (hne : a ≠ idx) : l.getD a d ∈ removeAt idx l := by
  induction l generalizing idx a with
  | nil => simp at ha
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases a with
      | zero => exact absurd rfl hne
      | succ a' => exact getD_mem_of_lt xs d (Nat.lt_of_succ_lt_succ ha)
    | succ k =>
      cases a with
      | zero => exact List.mem_cons_self
      | succ a' =>
        exact List.mem_cons_of_mem x (ih (Nat.lt_of_succ_lt_succ ha)
          (fun h => hne (congrArg (· + 1) h)))

private theorem removeAt_not_suppEq {p : Nat} (l : List (TopMEntry p))
    (hd : l.Pairwise (fun x y => ¬ suppEq x.beta y.beta))
    {idx : Nat} (hidx : idx < l.length) {β : RVec p}
    (hsame : suppEq β (l.getD idx (defaultTopMEntry p)).beta) :
    ∀ x ∈ removeAt idx l, ¬ suppEq β x.beta := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    have hc := List.pairwise_cons.mp hd
    cases idx with
    | zero =>
      intro x hx hEq
      exact hc.1 x hx (suppEq_trans (suppEq_symm hsame) hEq)
    | succ k =>
      intro x hx
      simp only [removeAt, List.mem_cons] at hx
      simp only [List.length_cons] at hidx
      rcases hx with rfl | ht
      · intro hEq
        have hmem := getD_mem_of_lt t (defaultTopMEntry p) (Nat.lt_of_succ_lt_succ hidx)
        exact hc.1 _ hmem (suppEq_trans (suppEq_symm hEq) hsame)
      · exact ih hc.2 (Nat.lt_of_succ_lt_succ hidx) hsame x ht

private theorem topMPoolValid_iff_pairwise {m p : Nat} (P : L0BwenProb m p) (mode : CardMode)
    (M : Nat) (pool : TopMPool p) :
    TopMPoolValid P mode M pool ↔
      pool.len ≤ M ∧
      (∀ e ∈ pool.entries, P.BoxFeas e.beta ∧ CardFeas mode e.beta ∧
        P.primalL0Obj e.beta ≤ e.pHi) ∧
      pool.entries.Pairwise (fun x y => ¬ suppEq x.beta y.beta) ∧
      pool.entries.Pairwise (fun x y => x.pHi ≤ y.pHi) := by
  unfold TopMPoolValid TopMPool.len TopMPool.beta TopMPool.pHi
  rw [pairwise_iff_getD (fun x y : TopMEntry p => ¬ suppEq x.beta y.beta)
        pool.entries (defaultTopMEntry p),
      pairwise_iff_getD (fun x y : TopMEntry p => x.pHi ≤ y.pHi)
        pool.entries (defaultTopMEntry p)]
  constructor
  · intro ⟨hlen, hfeas, hdist, hsort⟩
    refine ⟨hlen, fun e he => ?_,
      fun a b hab hb => hdist a b (Nat.lt_trans hab hb) hb (Nat.ne_of_lt hab),
      fun a b hab hb => hsort a b (Nat.le_of_lt hab) hb⟩
    rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) he with ⟨a, ha, rfl⟩
    exact hfeas a ha
  · intro ⟨hlen, hfeas, hdist, hsort⟩
    refine ⟨hlen, fun a ha => hfeas _ (getD_mem_of_lt pool.entries _ ha),
      fun a b ha hb hne => ?_, fun a b hab hb => ?_⟩
    · by_cases hlt : a < b
      · exact hdist a b hlt hb
      · intro heq
        exact hdist b a (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)) ha
          (suppEq_symm heq)
    · by_cases heq : a = b
      · subst heq; exact Rat.le_refl
      · exact hsort a b (Nat.lt_of_le_of_ne hab heq) hb

/-! ## 3. 3-Clause Single-Pass Invariant `L0TopMPoolInv` & All Transitions -/

/-- **3-Clause Single-Pass Top-`M` Rashomon Pool Invariant (`<= std3`):**
`pool` is a valid Top-`M` pool under `(P, mode, M)`, and for EVERY feasible `β`
(`P.BoxFeas β ∧ CardFeas mode β`), at least one of three clauses holds:
1. `∃ a < pool.len, suppEq β (pool.beta a) ∧ pool.pHi a - P(β) ≤ tol`
   (support already certified in `pool` within `tol`),
2. `∃ ν ∈ stack, Consistent ν β`
   (still covered by an open node on `stack`), or
3. `pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P(β) ≤ tol`
   (provably no better than the `M`-th pool member within `tol`). -/
@[expose] public def L0TopMPoolInv {m p : Nat} (P : L0BwenProb m p) (mode : CardMode)
    (M : Nat) (pool : TopMPool p) (tol : Rat)
    (stack : List (Fin p → NodeState)) : Prop :=
  TopMPoolValid P mode M pool ∧
    ∀ β : RVec p, P.BoxFeas β → CardFeas mode β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj β ≤ tol)

public section

/-- Extract the weak 3-clause disjunction from `L0TopMPoolInv`. -/
public theorem l0_topm_inv_three_clause {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat} {stack : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol stack) :
    ∀ β : RVec p, P.BoxFeas β → CardFeas mode β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a)) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj β ≤ tol) := by
  intro β hβ hmode
  rcases hinv.2 β hβ hmode with ⟨a, ha, hs, _⟩ | hopen | hcut
  · exact Or.inl ⟨a, ha, hs⟩
  · exact Or.inr (Or.inl hopen)
  · exact Or.inr (Or.inr hcut)

/-- Initial empty pool + root stack `[fun _ => .undec]` satisfies `L0TopMPoolInv`. -/
public theorem l0_topm_init {m p : Nat} (P : L0BwenProb m p) (mode : CardMode)
    (M : Nat) (tol : Rat) :
    L0TopMPoolInv P mode M TopMPool.empty tol [fun _ => .undec] := by
  refine ⟨?_, fun β _ _ => Or.inr (Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩)⟩
  rw [topMPoolValid_iff_pairwise]
  exact ⟨Nat.zero_le M, fun _ h => (by cases h), List.Pairwise.nil, List.Pairwise.nil⟩

private theorem poolInsertDistinct_valid {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} (hv : TopMPoolValid P mode M pool) (e : TopMEntry p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : P.primalL0Obj e.beta ≤ e.pHi)
    (hdist : ∀ a : Nat, a < pool.len → ¬ suppEq e.beta (pool.beta a)) :
    TopMPoolValid P mode M (poolInsertDistinct M pool e) := by
  have hv' := (topMPoolValid_iff_pairwise P mode M pool).mp hv
  rcases hv' with ⟨_, hfeas_all, hpw_dist, hpw_sort⟩
  have hne_all : ∀ x ∈ pool.entries, ¬ suppEq e.beta x.beta := by
    intro x hx
    rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) hx with ⟨a, ha, rfl⟩
    exact hdist a ha
  rw [topMPoolValid_iff_pairwise]
  refine ⟨?_, fun x hx => ?_, pairwise_take (insertSorted_distinct e _ hpw_dist hne_all) M,
    pairwise_take (insertSorted_sorted e _ hpw_sort) M⟩
  · unfold poolInsertDistinct TopMPool.len; exact List.length_take_le M _
  · have hmem := List.mem_of_mem_take hx
    rw [insertSorted_mem] at hmem
    rcases hmem with rfl | hold
    · exact ⟨he_feas, he_card, he_obj⟩
    · exact hfeas_all x hold

private theorem poolInsertDistinct_last_le {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} (hv : TopMPoolValid P mode M pool) (e : TopMEntry p)
    (hfull : pool.len = M) (hMpos : 0 < M) (hle_last : e.pHi ≤ pool.pHi (M - 1)) :
    (poolInsertDistinct M pool e).len = M ∧
    (poolInsertDistinct M pool e).pHi (M - 1) ≤ pool.pHi (M - 1) := by
  have hM_eq : pool.entries.length = M := hfull
  have hpos_len : 0 < pool.entries.length := hM_eq ▸ hMpos
  have hle_last' : e.pHi ≤ (pool.entries.getD (pool.entries.length - 1)
      (defaultTopMEntry p)).pHi := by rw [hM_eq]; exact hle_last
  have hexact : (insertSorted e pool.entries).take M =
      insertSorted e (pool.entries.take (M - 1)) := by
    rw [← hM_eq]; exact insertSorted_take_exact e pool.entries hpos_len hle_last'
  have hnew_len : (poolInsertDistinct M pool e).len = M := by
    unfold poolInsertDistinct TopMPool.len
    rw [hexact, insertSorted_length, List.length_take, hM_eq,
      Nat.min_eq_left (Nat.sub_le M 1), Nat.sub_add_cancel hMpos]
  refine ⟨hnew_len, ?_⟩
  let lastE := (poolInsertDistinct M pool e).entries.getD (M - 1) (defaultTopMEntry p)
  have hMsub : M - 1 < M := Nat.sub_lt hMpos Nat.zero_lt_one
  have hmem : lastE ∈ insertSorted e (pool.entries.take (M - 1)) := by
    have hm := getD_mem_of_lt (poolInsertDistinct M pool e).entries (defaultTopMEntry p)
      (i := M - 1) (by change M - 1 < (poolInsertDistinct M pool e).len; rw [hnew_len]; exact hMsub)
    change lastE ∈ (insertSorted e pool.entries).take M at hm
    rwa [hexact] at hm
  rw [insertSorted_mem] at hmem
  change lastE.pHi ≤ pool.pHi (M - 1)
  rcases hmem with heq | htake
  · rw [heq]; exact hle_last
  · rcases exists_getD_of_mem (pool.entries.take (M - 1)) (defaultTopMEntry p) htake
      with ⟨k, hk, hkeq⟩
    rw [List.length_take] at hk
    have hklt : k < M - 1 := (Nat.lt_min.mp hk).1
    rw [getD_take_of_lt pool.entries (defaultTopMEntry p) hklt] at hkeq
    rw [← hkeq]
    exact hv.2.2.2 k (M - 1) (Nat.le_of_lt hklt) (hfull ▸ hMsub)

private theorem poolInsertDistinct_covers_step {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat} {stack : List (Fin p → NodeState)}
    (hv : TopMPoolValid P mode M pool) (e : TopMEntry p)
    (hfit : pool.len < M ∨ (pool.len = M ∧ 0 < M ∧ e.pHi ≤ pool.pHi (M - 1)))
    {β : RVec p}
    (hcov : (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj β ≤ tol)) :
    (∃ a : Nat, a < (poolInsertDistinct M pool e).len ∧
        suppEq β ((poolInsertDistinct M pool e).beta a) ∧
        (poolInsertDistinct M pool e).pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      ((poolInsertDistinct M pool e).len = M ∧ 0 < M ∧
        (poolInsertDistinct M pool e).pHi (M - 1) - P.primalL0Obj β ≤ tol) := by
  rcases hfit with hlt | ⟨hfull, hMpos, hle_last⟩
  · have htake_eq : (insertSorted e pool.entries).take M = insertSorted e pool.entries := by
      apply List.take_of_length_le
      rw [insertSorted_length]; exact Nat.succ_le_of_lt hlt
    rcases hcov with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨hfull', _, _⟩
    · have hmem :
          pool.entries.getD a (defaultTopMEntry p) ∈ (poolInsertDistinct M pool e).entries := by
        unfold poolInsertDistinct; rw [htake_eq, insertSorted_mem]
        exact Or.inr (getD_mem_of_lt pool.entries _ ha)
      rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry p) hmem
        with ⟨a', ha', heq⟩
      refine Or.inl ⟨a', ha', ?_, ?_⟩
      · unfold TopMPool.beta; rw [heq]; exact hsupp
      · unfold TopMPool.pHi; rw [heq]; exact hgap
    · exact Or.inr (Or.inl hopen)
    · exact absurd hfull' (Nat.ne_of_lt hlt)
  · have hM_eq : pool.entries.length = M := hfull
    have hpos_len : 0 < pool.entries.length := hM_eq ▸ hMpos
    have hle_last' : e.pHi ≤ (pool.entries.getD (pool.entries.length - 1)
        (defaultTopMEntry p)).pHi := by rw [hM_eq]; exact hle_last
    have hexact : (insertSorted e pool.entries).take M =
        insertSorted e (pool.entries.take (M - 1)) := by
      rw [← hM_eq]; exact insertSorted_take_exact e pool.entries hpos_len hle_last'
    have ⟨hnew_len, hnew_last_le⟩ := poolInsertDistinct_last_le hv e hfull hMpos hle_last
    rcases hcov with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨_, _, hcut⟩
    · by_cases hlast : a = M - 1
      · subst hlast
        exact Or.inr (Or.inr ⟨hnew_len, hMpos, r_sub_le_trans hnew_last_le Rat.le_refl hgap⟩)
      · have halt : a < M - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (hfull ▸ ha)) hlast
        have hmem_take : pool.entries.getD a (defaultTopMEntry p) ∈ pool.entries.take (M - 1) := by
          rw [← getD_take_of_lt pool.entries (defaultTopMEntry p) halt]
          apply getD_mem_of_lt; rw [List.length_take]; exact Nat.lt_min.mpr ⟨halt, ha⟩
        have hmem : pool.entries.getD a (defaultTopMEntry p) ∈
            (poolInsertDistinct M pool e).entries := by
          unfold poolInsertDistinct; rw [hexact, insertSorted_mem]
          exact Or.inr hmem_take
        rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry p) hmem
          with ⟨a', ha', heq⟩
        refine Or.inl ⟨a', ha', ?_, ?_⟩
        · unfold TopMPool.beta; rw [heq]; exact hsupp
        · unfold TopMPool.pHi; rw [heq]; exact hgap
    · exact Or.inr (Or.inl hopen)
    · exact Or.inr (Or.inr ⟨hnew_len, hMpos, r_sub_le_trans hnew_last_le Rat.le_refl hcut⟩)

private theorem poolUpdateSameSupp_valid {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} (hv : TopMPoolValid P mode M pool)
    (idx : Nat) (hidx : idx < pool.len) (e : TopMEntry p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : P.primalL0Obj e.beta ≤ e.pHi) (hsame : suppEq e.beta (pool.beta idx)) :
    TopMPoolValid P mode M (poolUpdateSameSupp pool idx e) := by
  have hv' := (topMPoolValid_iff_pairwise P mode M pool).mp hv
  rcases hv' with ⟨hlen, hfeas_all, hpw_dist, hpw_sort⟩
  have hlen_upd : (poolUpdateSameSupp pool idx e).len = pool.len := by
    unfold poolUpdateSameSupp TopMPool.len
    rw [insertSorted_length]; exact removeAt_length idx pool.entries hidx
  rw [topMPoolValid_iff_pairwise]
  refine ⟨hlen_upd ▸ hlen, fun x hx => ?_,
    insertSorted_distinct e _ (removeAt_pairwise idx hpw_dist)
      (removeAt_not_suppEq pool.entries hpw_dist hidx hsame),
    insertSorted_sorted e _ (removeAt_pairwise idx hpw_sort)⟩
  unfold poolUpdateSameSupp at hx
  rw [insertSorted_mem] at hx
  rcases hx with rfl | hrem
  · exact ⟨he_feas, he_card, he_obj⟩
  · exact hfeas_all x (removeAt_mem_subset hrem)

private theorem poolUpdateSameSupp_last_le {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} (hv : TopMPoolValid P mode M pool)
    (idx : Nat) (hidx : idx < pool.len) (e : TopMEntry p) (hle : e.pHi ≤ pool.pHi idx)
    (hfull : pool.len = M) (hMpos : 0 < M) :
    (poolUpdateSameSupp pool idx e).len = M ∧
    (poolUpdateSameSupp pool idx e).pHi (M - 1) ≤ pool.pHi (M - 1) := by
  have hlen_upd : (poolUpdateSameSupp pool idx e).len = pool.len := by
    unfold poolUpdateSameSupp TopMPool.len
    rw [insertSorted_length]; exact removeAt_length idx pool.entries hidx
  have hnewM : (poolUpdateSameSupp pool idx e).len = M := hlen_upd.trans hfull
  have hMsub : M - 1 < M := Nat.sub_lt hMpos Nat.zero_lt_one
  refine ⟨hnewM, ?_⟩
  let lastE := (poolUpdateSameSupp pool idx e).entries.getD (M - 1) (defaultTopMEntry p)
  have hmem : lastE ∈ insertSorted e (removeAt idx pool.entries) :=
    getD_mem_of_lt (poolUpdateSameSupp pool idx e).entries (defaultTopMEntry p)
      (i := M - 1) (by change M - 1 < (poolUpdateSameSupp pool idx e).len; exact hnewM ▸ hMsub)
  rw [insertSorted_mem] at hmem
  change lastE.pHi ≤ pool.pHi (M - 1)
  rcases hmem with heq | hrem
  · rw [heq]
    exact Rat.le_trans hle
      (hv.2.2.2 idx (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ hidx)) (hfull ▸ hMsub))
  · rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) (removeAt_mem_subset hrem)
      with ⟨k, hk, hkeq⟩
    rw [← hkeq]
    exact hv.2.2.2 k (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ hk)) (hfull ▸ hMsub)

private theorem poolUpdateSameSupp_covers_step {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat} {stack : List (Fin p → NodeState)}
    (hv : TopMPoolValid P mode M pool) (idx : Nat) (hidx : idx < pool.len) (e : TopMEntry p)
    (hsame : suppEq e.beta (pool.beta idx)) (hle : e.pHi ≤ pool.pHi idx)
    {β : RVec p}
    (hcov : (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj β ≤ tol)) :
    (∃ a : Nat, a < (poolUpdateSameSupp pool idx e).len ∧
        suppEq β ((poolUpdateSameSupp pool idx e).beta a) ∧
        (poolUpdateSameSupp pool idx e).pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      ((poolUpdateSameSupp pool idx e).len = M ∧ 0 < M ∧
        (poolUpdateSameSupp pool idx e).pHi (M - 1) - P.primalL0Obj β ≤ tol) := by
  rcases hcov with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨hfull, hMpos, hcut⟩
  · by_cases haeq : a = idx
    · subst haeq
      have he_mem : e ∈ (poolUpdateSameSupp pool a e).entries := by
        unfold poolUpdateSameSupp; rw [insertSorted_mem]; exact Or.inl rfl
      rcases exists_getD_of_mem (poolUpdateSameSupp pool a e).entries (defaultTopMEntry p) he_mem
        with ⟨a', ha', hget⟩
      refine Or.inl ⟨a', ha', ?_, ?_⟩
      · unfold TopMPool.beta; rw [hget]; exact suppEq_trans hsupp (suppEq_symm hsame)
      · unfold TopMPool.pHi; rw [hget]; exact r_sub_le_trans hle Rat.le_refl hgap
    · have hmem : pool.entries.getD a (defaultTopMEntry p) ∈
          (poolUpdateSameSupp pool idx e).entries := by
        unfold poolUpdateSameSupp; rw [insertSorted_mem]
        exact Or.inr (removeAt_mem_of_ne pool.entries _ ha haeq)
      rcases exists_getD_of_mem (poolUpdateSameSupp pool idx e).entries (defaultTopMEntry p) hmem
        with ⟨a', ha', hget⟩
      refine Or.inl ⟨a', ha', ?_, ?_⟩
      · unfold TopMPool.beta; rw [hget]; exact hsupp
      · unfold TopMPool.pHi; rw [hget]; exact hgap
  · exact Or.inr (Or.inl hopen)
  · have ⟨hlen_upd, hlast_le⟩ := poolUpdateSameSupp_last_le hv idx hidx e hle hfull hMpos
    exact Or.inr (Or.inr ⟨hlen_upd, hMpos, r_sub_le_trans hlast_le Rat.le_refl hcut⟩)

/-- **Single-Pass Distinct-Support Insertion (`<= std3`):**
Inserting a feasible candidate `e` whose support is distinct from all entries currently in `pool`
(either when `pool.len < M`, or when `pool.len = M`, `0 < M`, and `e.pHi ≤ pool.pHi (M - 1)`)
preserves `L0TopMPoolInv`! -/
public theorem l0_topm_insert_distinct {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat} {stack : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol stack)
    (e : TopMEntry p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : P.primalL0Obj e.beta ≤ e.pHi)
    (hdist : ∀ a : Nat, a < pool.len → ¬ suppEq e.beta (pool.beta a))
    (hfit : pool.len < M ∨ (pool.len = M ∧ 0 < M ∧ e.pHi ≤ pool.pHi (M - 1))) :
    L0TopMPoolInv P mode M (poolInsertDistinct M pool e) tol stack :=
  ⟨poolInsertDistinct_valid hinv.1 e he_feas he_card he_obj hdist,
    fun β hβ hmode => poolInsertDistinct_covers_step hinv.1 e hfit (hinv.2 β hβ hmode)⟩

/-- **Single-Pass Same-Support Pool Update (`<= std3`):**
Replacing entry `idx < pool.len` with a feasible same-support incumbent `e` satisfying
`e.pHi ≤ pool.pHi idx` preserves `L0TopMPoolInv`! -/
public theorem l0_topm_update_same_supp {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat} {stack : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol stack)
    (idx : Nat) (hidx : idx < pool.len) (e : TopMEntry p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_obj : P.primalL0Obj e.beta ≤ e.pHi)
    (hsame : suppEq e.beta (pool.beta idx))
    (hle : e.pHi ≤ pool.pHi idx) :
    L0TopMPoolInv P mode M (poolUpdateSameSupp pool idx e) tol stack :=
  ⟨poolUpdateSameSupp_valid hinv.1 idx hidx e he_feas he_card he_obj hsame,
    fun β hβ hmode =>
      poolUpdateSameSupp_covers_step hinv.1 idx hidx e hsame hle (hinv.2 β hβ hmode)⟩

/-- **Top-`M` Dual Pruning (`<= std3`):**
Once the pool is full (`poolThreshold M pool = some U_M`), any top node `ν` with `0 ≤ μ` and
`U_M - cardNodeDualObj P ν mode.cap θ μ ≤ tol` can be safely pruned! -/
public theorem l0_topm_prune {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol μ U_M : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M)
    (θ : RVec m) (hμ : 0 ≤ μ)
    (hprune : U_M - P.cardNodeDualObj ν mode.cap θ μ ≤ tol) :
    L0TopMPoolInv P mode M pool tol rest := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hw := P.l0_card_mu_weak_duality hβ hcons (cardFeas_le_cap hmode) θ hμ
      exact Or.inr (Or.inr ⟨hfull, hMpos,
        hUeq ▸ r_sub_le_trans Rat.le_refl (Rat.le_trans hw.1 hw.2) hprune⟩)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Top-`M` Binary Branching (`<= std3`):**
Splitting top node `ν` on any coordinate `j : Fin p` preserves `L0TopMPoolInv`. -/
public theorem l0_topm_branch {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest)) (j : Fin p) :
    L0TopMPoolInv P mode M pool tol
      (setAssign ν j .fixed0 :: setAssign ν j .fixed1 :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases h0 : β j = 0
      · exact Or.inr (Or.inl ⟨setAssign b j .fixed0, by simp, consistent_setAssign_fixed0 hcons h0⟩)
      · exact Or.inr (Or.inl ⟨setAssign b j .fixed1, by simp, consistent_setAssign_fixed1 hcons h0⟩)
    · exact Or.inr (Or.inl ⟨b, by simp [hrest], hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Top-`M` Simultaneous `μ`-Shifted Screening (`<= std3`):**
Once `poolThreshold M pool = some U_M`, applying `cardScreenAssign` with gap bound
`G ≥ U_M - D_card(ν, mode.cap, θ, μ)` preserves `L0TopMPoolInv` whenever `0 ≤ tol` and `0 ≤ μ`! -/
public theorem l0_topm_screen {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol μ G U_M : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M)
    (htol : 0 ≤ tol) (θ : RVec m) (hμ : 0 ≤ μ)
    (hG : U_M - P.cardNodeDualObj ν mode.cap θ μ ≤ G) :
    L0TopMPoolInv P mode M pool tol (P.cardScreenAssign ν θ μ G :: rest) := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · exact Or.inr (Or.inl ⟨P.cardScreenAssign b θ μ G, by simp,
          P.l0_card_screen_simultaneous_sound hβ hcons (cardFeas_le_cap hmode) hμ hU hG⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos,
          Rat.le_trans (hUeq ▸ r_sub_np (Rat.le_of_lt (Rat.not_le.mp hU))) htol⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Partial `μ`-shifted screening (e.g., under outward-rounded `f64` arithmetic) for Top-`M`. -/
public theorem l0_topm_screen_partial {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol μ G U_M : Rat}
    {ν ν' : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M)
    (htol : 0 ≤ tol) (θ : RVec m) (hμ : 0 ≤ μ)
    (hG : U_M - P.cardNodeDualObj ν mode.cap θ μ ≤ G)
    (hstep : ∀ j, ν' j = ν j ∨
      (ν j = .undec ∧ ν' j = .fixed0 ∧ P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ) ∨
      (ν j = .undec ∧ ν' j = .fixed1 ∧ P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j))) :
    L0TopMPoolInv P mode M pool tol (ν' :: rest) := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · refine Or.inr (Or.inl ⟨ν', by simp, fun j => ?_⟩)
        rcases hstep j with heq | ⟨hu, hf0, hscr⟩ | ⟨hu, hf1, hscr⟩
        · rw [heq]; exact hcons j
        · rw [hf0]
          exact ⟨fun _ => P.l0_card_screen_fix0_sound hβ hcons (cardFeas_le_cap hmode)
            hμ hU hG j hu hscr, fun hf => (by cases hf)⟩
        · rw [hf1]
          exact ⟨fun hf => (by cases hf),
            fun _ => P.l0_card_screen_fix1_sound hβ hcons (cardFeas_le_cap hmode)
              hμ hU hG j hu hscr⟩
      · exact Or.inr (Or.inr ⟨hfull, hMpos,
          Rat.le_trans (hUeq ▸ r_sub_np (Rat.le_of_lt (Rat.not_le.mp hU))) htol⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Top-`M` Leaf Collapse (`|S₁| = mode.cap`, `<= std3`):**
Works uniformly for BOTH `CardMode.atMost q` and `CardMode.exact q`! -/
public theorem l0_topm_collapse {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (heq : nodeFixed1Count ν = mode.cap) :
    L0TopMPoolInv P mode M pool tol (collapseUndecTo0 ν :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inr (Or.inl ⟨collapseUndecTo0 b, by simp,
        (l0_card_collapse_eq heq hcons (cardFeas_le_cap hmode)).2⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Top-`M` Exact-Cardinality Force-1 Collapse (`|S₁| + |S_•| = q`, `<= std3`):**
Under `CardMode.exact q`, when `nodeFixed1Count ν + nodeUndecCount ν = q`, replacing `ν` with
`collapseUndecTo1 ν` preserves `L0TopMPoolInv`. -/
public theorem l0_topm_exact_collapse_to1 {m p : Nat} {P : L0BwenProb m p} {q : Nat}
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P (.exact q) M pool tol (ν :: rest))
    (heq : nodeFixed1Count ν + nodeUndecCount ν = q) :
    L0TopMPoolInv P (.exact q) M pool tol (collapseUndecTo1 ν :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inr (Or.inl ⟨collapseUndecTo1 b, by simp,
        (l0_card_exact_collapse_to1 heq hcons hmode).2⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Top-`M` Upper Cardinality Infeasibility (`|S₁| > mode.cap`, `<= std3`):**
Dropping top node `ν` when `mode.cap < nodeFixed1Count ν` preserves `L0TopMPoolInv`. -/
public theorem l0_topm_infeasible_gt {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hgt : mode.cap < nodeFixed1Count ν) :
    L0TopMPoolInv P mode M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact False.elim (l0_card_infeasible_gt hgt β hcons (cardFeas_le_cap hmode))
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Top-`M` Exact-Cardinality Infeasibility (`|S₁| > q ∨ |S₁| + |S_•| < q`, `<= std3`):**
Under `CardMode.exact q`, dropping an infeasible top node `ν` preserves `L0TopMPoolInv`. -/
public theorem l0_topm_exact_infeasible {m p : Nat} {P : L0BwenProb m p} {q : Nat}
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P (.exact q) M pool tol (ν :: rest))
    (hinfeas : q < nodeFixed1Count ν ∨ nodeFixed1Count ν + nodeUndecCount ν < q) :
    L0TopMPoolInv P (.exact q) M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · rcases hinfeas with hgt | hlt
      · exact False.elim (l0_card_infeasible_gt hgt β hcons (cardFeas_le_cap hmode))
      · exact False.elim (l0_card_exact_infeasible_lt hlt β hcons hmode)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- On a complete leaf `ν` (`∀ j, ν j ≠ .undec`), any two vectors consistent with `ν` have
identical support. -/
theorem consistent_leaf_suppEq {p : Nat} {ν : Fin p → NodeState}
    (hleaf : ∀ j : Fin p, ν j ≠ .undec) {β₁ β₂ : RVec p}
    (h1 : Consistent ν β₁) (h2 : Consistent ν β₂) : suppEq β₁ β₂ := by
  intro j
  cases hs : ν j with
  | undec => exact absurd hs (hleaf j)
  | fixed0 => exact ⟨fun _ => (h2 j).1 hs, fun _ => (h1 j).1 hs⟩
  | fixed1 => exact ⟨fun hz => absurd hz ((h1 j).2 hs), fun hz => absurd hz ((h2 j).2 hs)⟩

/-- **Top-`M` Complete Leaf Closure (`<= std3`):**
If top node `ν` is a complete leaf (`∀ j, ν j ≠ .undec`) and `pool` already contains an entry
`a < pool.len` consistent with `ν` whose upper bound satisfies `pool.pHi a - nodeDualObj ν θ ≤ tol`
(e.g., right after `l0_topm_insert_distinct` or `l0_topm_update_same_supp` on the leaf solution!),
popping `ν` from `stack` preserves `L0TopMPoolInv`!
Note: on open `fixed1` supports (`β j ≠ 0` vs closed `[lo j, hi j]`), guaranteed closure from a
`leafBwenProb P ν` solution requires `0 < tol` (see `l0_leaf_perturb_consistent` and
`l0_topm_close_leaf_bwen`), unless the leaf optimum is naturally nonzero or `MinEffectFeas`
sign-split domains (`minEffectLeafBwenProb`) are used. -/
public theorem l0_topm_close_leaf {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hleaf : ∀ j : Fin p, ν j ≠ .undec)
    (a : Nat) (ha : a < pool.len) (hcons_a : Consistent ν (pool.beta a))
    (θ : RVec m) (hgap : pool.pHi a - P.nodeDualObj ν θ ≤ tol) :
    L0TopMPoolInv P mode M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hsupp := consistent_leaf_suppEq hleaf hcons hcons_a
      have hw := P.l0_node_weak_duality hβ hcons θ
      exact Or.inl ⟨a, ha, hsupp, r_sub_le_trans Rat.le_refl hw hgap⟩
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Top-`M` Zero-Box Leaf Infeasibility (`<= std3`):**
If `ν j = .fixed1` while `[P.lo j, P.hi j] = [0, 0]`, NO box-feasible `β` can be consistent with
`ν`, so popping `ν` preserves `L0TopMPoolInv` (even at `tol = 0`)! -/
public theorem l0_topm_infeasible_zero_box {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (j : Fin p) (hf1 : ν j = .fixed1) (hlo : P.lo j = 0) (hhi : P.hi j = 0) :
    L0TopMPoolInv P mode M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact False.elim ((hcons j).2 hf1 (Rat.le_antisymm (hhi ▸ (hβ j).2) (hlo ▸ (hβ j).1)))
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

private theorem nodeDualObj_leaf_eq {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (hleaf : ∀ j : Fin p, ν j ≠ .undec) (θ : RVec m) :
    P.nodeDualObj ν θ = (leafBwenProb P ν).dualObj θ + leafL0Const P ν := by
  unfold L0BwenProb.nodeDualObj BwenProblem.dualObj leafL0Const
  have hy : (leafBwenProb P ν).y = P.y := rfl
  rw [hy]
  have h1 : finSum (fun j => P.nodeConjCoord j (ν j) (P.xtVec θ j)) =
      finSum (fun j => (leafBwenProb P ν).conjCoord j ((leafBwenProb P ν).xtVec θ j)) -
        finSum (fun j => if ν j = .fixed1 then P.lam0 j else 0) := by
    rw [← finSum_sub]
    refine finSum_congr fun j => ?_
    have hxt : (leafBwenProb P ν).xtVec θ j = P.xtVec θ j := rfl
    rw [hxt]
    cases hs : ν j with
    | undec => exact absurd hs (hleaf j)
    | fixed0 =>
      simp only [L0BwenProb.nodeConjCoord, reduceCtorEq, ↓reduceIte, r_sub_zero]
      symm; unfold BwenProblem.conjCoord BwenProblem.penCoord ratPosPart ratNegPart ratSq
      dsimp only [leafBwenProb]; simp only [hs, ↓reduceIte]
      split
      · have hcl : ∀ x : Rat, ratClamp 0 0 x = 0 := fun x => by
          unfold ratClamp; by_cases h1 : x < 0
          · simp only [h1, ↓reduceIte]
          · by_cases h2 : 0 < x
            · simp only [h1, h2, ↓reduceIte]
            · simp only [h1, h2, ↓reduceIte]
              exact Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)
        rw [hcl]
        simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero, r_sub_zero]
      · simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero,
          r_sub_zero, and_self]
    | fixed1 =>
      simp only [L0BwenProb.nodeConjCoord, ↓reduceIte]
      have hcj : (leafBwenProb P ν).conjCoord j (P.xtVec θ j) = P.conjCoord j (P.xtVec θ j) := by
        unfold BwenProblem.conjCoord; dsimp only [leafBwenProb]; simp only [hs]; rfl
      rw [hcj]
  rw [h1]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl

private theorem rat_posPart_le_abs (x : Rat) : ratPosPart x ≤ x.abs := by
  unfold ratPosPart; rw [rat_abs_eq]; by_cases h : 0 ≤ x
  · simp only [h, ↓reduceIte]; exact Rat.le_refl
  · simp only [h, ↓reduceIte]; exact Rat.le_of_lt (r_neg_pos (Rat.not_le.mp h))

private theorem rat_negPart_le_abs (x : Rat) : ratNegPart x ≤ x.abs := by
  unfold ratNegPart; rw [rat_abs_eq]; by_cases h : x ≤ 0
  · simp only [h, ↓reduceIte]; by_cases h0 : 0 ≤ x
    · rw [ite_eq_left h0, Rat.le_antisymm h h0, Rat.neg_zero]; exact Rat.le_refl
    · rw [ite_eq_right h0]; exact Rat.le_refl
  · simp only [h, ↓reduceIte, Rat.le_of_lt (Rat.not_le.mp h)]

private theorem obj_setCoord_zero_step_le {m p : Nat} (P : L0BwenProb m p) (acc : RVec p)
    (j : Fin p) (hz0 : acc j = 0) {z δ : Rat}
    (habs : z.abs ≤ 1)
    (hbd : z.abs * (P.colSq j / 2 + (P.corr acc j).abs + (P.lamPos j).abs +
      (P.lamNeg j).abs + P.rho j / 2 + 1) ≤ δ) :
    P.obj (setCoord acc j z) ≤ P.obj acc + δ := by
  have hsub := P.toBwenProblem.obj_setCoord_sub acc j z
  rw [hz0, P.penCoord_zero j, r_sub_zero, r_sub_zero] at hsub
  have hcsq_nn : 0 ≤ P.colSq j / 2 := rat_div_nonneg (normSq_nonneg _) (by decide : (0 : Rat) < 2)
  have hrho_nn : 0 ≤ P.rho j / 2 := rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)
  have hsq_le : ratSq z ≤ z.abs := by
    rw [← rat_abs_sq z]; unfold ratSq
    have h1 := Rat.mul_le_mul_of_nonneg_left habs (rat_abs_nonneg z)
    rwa [Rat.mul_one] at h1
  have h1 : (P.colSq j / 2) * ratSq z ≤ z.abs * (P.colSq j / 2) := by
    rw [Rat.mul_comm z.abs]; exact Rat.mul_le_mul_of_nonneg_left hsq_le hcsq_nn
  have h2 : -(P.corr acc j * z) ≤ z.abs * (P.corr acc j).abs := by
    have ha := rat_le_abs (-(P.corr acc j * z))
    rwa [rat_abs_neg, rat_abs_mul, Rat.mul_comm (P.corr acc j).abs z.abs] at ha
  have h3 : P.penCoord j z ≤
      z.abs * ((P.lamPos j).abs + (P.lamNeg j).abs + P.rho j / 2) := by
    unfold BwenProblem.penCoord
    have hp1 : P.lamPos j * ratPosPart z ≤ z.abs * (P.lamPos j).abs := by
      rw [Rat.mul_comm z.abs]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_le_abs _) (rat_posPart_nonneg z))
        (Rat.mul_le_mul_of_nonneg_left (rat_posPart_le_abs z) (rat_abs_nonneg _))
    have hp2 : P.lamNeg j * ratNegPart z ≤ z.abs * (P.lamNeg j).abs := by
      rw [Rat.mul_comm z.abs]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_le_abs _) (rat_negPart_nonneg z))
        (Rat.mul_le_mul_of_nonneg_left (rat_negPart_le_abs z) (rat_abs_nonneg _))
    have hp3 : (P.rho j / 2) * ratSq z ≤ z.abs * (P.rho j / 2) := by
      rw [Rat.mul_comm z.abs]; exact Rat.mul_le_mul_of_nonneg_left hsq_le hrho_nn
    rw [Rat.mul_add, Rat.mul_add]; exact r_add_le (r_add_le hp1 hp2) hp3
  have hsum : P.obj (setCoord acc j z) - P.obj acc ≤ δ := by
    rw [hsub, Rat.sub_eq_add_neg (P.colSq j / 2 * ratSq z)]
    have hs := r_add_le (r_add_le h1 h2) h3
    have hnn := rat_abs_nonneg z
    have hstep := r_add_le_r hs z.abs
    have hle_tot := Rat.le_trans
      (by have := r_add_le_l hnn (P.colSq j / 2 * ratSq z + -(P.corr acc j * z) + P.penCoord j z)
          rwa [Rat.add_zero] at this)
      (Rat.le_trans hstep (by
        rw [show z.abs * (P.colSq j / 2) + z.abs * (P.corr acc j).abs +
              z.abs * ((P.lamPos j).abs + (P.lamNeg j).abs + P.rho j / 2) + z.abs =
            z.abs * (P.colSq j / 2 + (P.corr acc j).abs + (P.lamPos j).abs +
              (P.lamNeg j).abs + P.rho j / 2 + 1) by
          simp only [Rat.mul_add, Rat.mul_one]; ac_rfl]
        exact hbd))
    exact hle_tot
  have hfin := r_add_le_r hsum (P.obj acc)
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at hfin

/-- **Constructive Open-`fixed1` Leaf Perturbation (`0 < tol_pert`, `<= std3`):**
For any complete leaf `ν` whose `fixed1` coordinates have non-degenerate boxes
(`P.lo j < 0 ∨ 0 < P.hi j`), any `β_leaf` box-feasible for `leafBwenProb P ν`, and any
`0 < tol_pert`, there exists `β_pert` satisfying `P.BoxFeas β_pert`, `Consistent ν β_pert`, and
`P.primalL0Obj β_pert ≤ (leafBwenProb P ν).obj β_leaf + leafL0Const P ν + tol_pert`! -/
public theorem l0_leaf_perturb_consistent {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (hleaf : ∀ j : Fin p, ν j ≠ .undec)
    (hne0 : ∀ j : Fin p, ν j = .fixed1 → P.lo j < 0 ∨ 0 < P.hi j)
    (β_leaf : RVec p) (hfeas : (leafBwenProb P ν).BoxFeas β_leaf)
    {tol_pert : Rat} (hpos : 0 < tol_pert) :
    ∃ β_pert : RVec p, P.BoxFeas β_pert ∧ Consistent ν β_pert ∧
      P.primalL0Obj β_pert ≤ (leafBwenProb P ν).obj β_leaf + leafL0Const P ν + tol_pert := by
  let δ : Rat := tol_pert / ((p + 1 : Nat) : Rat)
  have hp_pos : (0 : Rat) < ((p + 1 : Nat) : Rat) := by
    exact Rat.natCast_lt_natCast.mpr (Nat.zero_lt_succ p)
  have hδ : 0 < δ := rat_div_pos hpos hp_pos
  let stepFn : RVec p → Fin p → RVec p := fun acc j =>
    if ν j = .fixed1 ∧ acc j = 0 then
      let L := P.colSq j / 2 + (P.corr acc j).abs + (P.lamPos j).abs +
        (P.lamNeg j).abs + P.rho j / 2 + 1
      let r := if 1 ≤ δ / L then (1 : Rat) else δ / L
      let z := if 0 < P.hi j then (if P.hi j ≤ r then P.hi j else r)
               else (if -r ≤ P.lo j then P.lo j else -r)
      setCoord acc j z
    else acc
  have hstep_prop : ∀ (acc : RVec p) (j : Fin p),
      P.BoxFeas acc →
      (ν j = .fixed1 → P.lo j < 0 ∨ 0 < P.hi j) →
      P.BoxFeas (stepFn acc j) ∧
      (∀ i : Fin p, i ≠ j → stepFn acc j i = acc i) ∧
      (ν j = .fixed1 → stepFn acc j j ≠ 0) ∧
      P.obj (stepFn acc j) ≤ P.obj acc + δ := by
    intro acc j hbox hne
    dsimp only [stepFn]
    by_cases hcond : ν j = .fixed1 ∧ acc j = 0
    · simp only [hcond]
      let L := P.colSq j / 2 + (P.corr acc j).abs + (P.lamPos j).abs +
        (P.lamNeg j).abs + P.rho j / 2 + 1
      have hL_pos : 0 < L := by
        have hnn : 0 ≤ P.colSq j / 2 + (P.corr acc j).abs + (P.lamPos j).abs +
            (P.lamNeg j).abs + P.rho j / 2 :=
          Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
            (Rat.add_nonneg (rat_div_nonneg (normSq_nonneg _) (by decide : (0 : Rat) < 2))
              (rat_abs_nonneg _)) (rat_abs_nonneg _)) (rat_abs_nonneg _))
            (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
        have h1 := r_add_le_r hnn 1; rw [Rat.zero_add] at h1
        exact r_lt_le (by decide : (0 : Rat) < 1) h1
      let r := if 1 ≤ δ / L then (1 : Rat) else δ / L
      have hr_pos : 0 < r := by
        have hdL : 0 < δ / L := rat_div_pos hδ hL_pos
        dsimp only [r]; by_cases h : 1 ≤ δ / L
        · simp only [h, ↓reduceIte]; decide
        · simp only [h, ↓reduceIte]; exact hdL
      have hr_le1 : r ≤ 1 := by
        dsimp only [r]; by_cases h : 1 ≤ δ / L
        · simp only [h, ↓reduceIte]; exact Rat.le_refl
        · simp only [h, ↓reduceIte]; exact Rat.le_of_lt (Rat.not_le.mp h)
      have hr_le_dL : r ≤ δ / L := by
        dsimp only [r]; by_cases h : 1 ≤ δ / L
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; exact Rat.le_refl
      let z := if 0 < P.hi j then (if P.hi j ≤ r then P.hi j else r)
               else (if -r ≤ P.lo j then P.lo j else -r)
      have hz_props : (P.lo j ≤ z ∧ z ≤ P.hi j) ∧ z ≠ 0 ∧ z.abs ≤ r := by
        have hz0 := P.hzero j
        have hnr : -r < 0 := r_neg_neg_lt hr_pos
        dsimp only [z]
        by_cases hhi' : 0 < P.hi j
        · simp only [hhi', ↓reduceIte]; by_cases hle : P.hi j ≤ r
          · simp only [hle, ↓reduceIte]
            exact ⟨⟨Rat.le_trans hz0.1 (Rat.le_of_lt hhi'), Rat.le_refl⟩, r_ne_pos hhi',
              by rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hhi')]; exact hle⟩
          · simp only [hle, ↓reduceIte]
            exact ⟨⟨Rat.le_trans hz0.1 (Rat.le_of_lt hr_pos), Rat.le_of_lt (Rat.not_le.mp hle)⟩,
              r_ne_pos hr_pos,
              by rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hr_pos)]; exact Rat.le_refl⟩
        · have hlo : P.lo j < 0 := (hne hcond.1).resolve_right hhi'
          simp only [hhi', ↓reduceIte]; by_cases hle : -r ≤ P.lo j
          · simp only [hle, ↓reduceIte]
            exact ⟨⟨Rat.le_refl, Rat.le_trans (Rat.le_of_lt hlo) hz0.2⟩, r_ne_neg hlo,
              by rw [rat_abs_eq, ite_eq_right (r_not_le hlo)]
                 have h1 := Rat.neg_le_neg hle; rwa [Rat.neg_neg] at h1⟩
          · simp only [hle, ↓reduceIte]
            exact ⟨⟨Rat.le_of_lt (Rat.not_le.mp hle), Rat.le_trans (Rat.le_of_lt hnr) hz0.2⟩,
              r_ne_neg hnr,
              by rw [rat_abs_eq, ite_eq_right (r_not_le hnr), Rat.neg_neg]; exact Rat.le_refl⟩
      have hbd : z.abs * L ≤ δ := by
        have h1 := Rat.mul_le_mul_of_nonneg_right hz_props.2.2 (Rat.le_of_lt hL_pos)
        have h2 := Rat.mul_le_mul_of_nonneg_right hr_le_dL (Rat.le_of_lt hL_pos)
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (r_ne_pos hL_pos), Rat.mul_one] at h2
        exact Rat.le_trans h1 h2
      refine ⟨P.toBwenProblem.setCoord_boxFeas hbox j hz_props.1, ?_, ?_, ?_⟩
      · intro i hij; simp [setCoord, hij]
      · intro _; change setCoord acc j z j ≠ 0; simp [setCoord]; exact hz_props.2.1
      · exact obj_setCoord_zero_step_le P acc j hcond.2 (Rat.le_trans hz_props.2.2 hr_le1) hbd
    · simp only [hcond]
      refine ⟨hbox, fun _ _ => rfl, fun hf1 hz0 => hcond ⟨hf1, hz0⟩, ?_⟩
      have := r_add_le_l (Rat.le_of_lt hδ) (P.obj acc); rwa [Rat.add_zero] at this
  have hfold : ∀ (l : List (Fin p)) (init : RVec p),
      P.BoxFeas init →
      (∀ j : Fin p, ν j = .fixed0 → init j = 0) →
      let res := l.foldl stepFn init
      P.BoxFeas res ∧
      (∀ j : Fin p, ν j = .fixed0 → res j = 0) ∧
      (∀ j : Fin p, ν j = .fixed1 → (j ∈ l ∨ init j ≠ 0) → res j ≠ 0) ∧
      P.obj res ≤ P.obj init + (l.length : Rat) * δ := by
    intro l
    induction l with
    | nil =>
      intro init hbox hz0
      refine ⟨hbox, hz0, fun j _ h => h.elim (fun hm => by cases hm) id, ?_⟩
      rw [List.length_nil, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl
    | cons a t ih =>
      intro init hbox hz0
      simp only [List.foldl_cons, List.length_cons]
      have hs := hstep_prop init a hbox (hne0 a)
      have hz0_step : ∀ j : Fin p, ν j = .fixed0 → stepFn init a j = 0 := by
        intro j hj
        by_cases hja : j = a
        · subst hja; dsimp only [stepFn]
          have hne1 : ¬(ν j = .fixed1 ∧ init j = 0) := by rw [hj]; simp
          simp only [hne1, ↓reduceIte]; exact hz0 j hj
        · rw [hs.2.1 j hja]; exact hz0 j hj
      have iht := ih (stepFn init a) hs.1 hz0_step
      refine ⟨iht.1, iht.2.1, fun j hf1 hjmem => ?_, ?_⟩
      · simp only [List.mem_cons] at hjmem
        rcases hjmem with (rfl | ht) | hnz
        · exact iht.2.2.1 j hf1 (Or.inr (hs.2.2.1 hf1))
        · exact iht.2.2.1 j hf1 (Or.inl ht)
        · by_cases hja : j = a
          · subst hja; exact iht.2.2.1 j hf1 (Or.inr (hs.2.2.1 hf1))
          · exact iht.2.2.1 j hf1 (Or.inr (by rw [hs.2.1 j hja]; exact hnz))
      · rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul,
          show P.obj init + ((t.length : Rat) * δ + δ) = P.obj init + δ + (t.length : Rat) * δ by
            ac_rfl]
        exact Rat.le_trans iht.2.2.2 (r_add_le_r hs.2.2.2 _)
  have hbox_init : P.BoxFeas β_leaf := by
    intro j; have hj := hfeas j; dsimp only [leafBwenProb] at hj
    by_cases h0 : ν j = .fixed0
    · simp only [h0, ↓reduceIte] at hj; rw [Rat.le_antisymm hj.2 hj.1]; exact P.hzero j
    · simp only [h0, ↓reduceIte] at hj; exact hj
  have hz0_init : ∀ j : Fin p, ν j = .fixed0 → β_leaf j = 0 := by
    intro j hj; have hjb := hfeas j; dsimp only [leafBwenProb] at hjb
    simp only [hj, ↓reduceIte] at hjb; exact Rat.le_antisymm hjb.2 hjb.1
  have hall := hfold (List.finRange p) β_leaf hbox_init hz0_init
  refine ⟨(List.finRange p).foldl stepFn β_leaf, hall.1, fun j => ?_, ?_⟩
  · exact ⟨hall.2.1 j, fun hf1 => hall.2.2.1 j hf1 (Or.inl (List.mem_finRange j))⟩
  · have hobj_eq : P.obj β_leaf = (leafBwenProb P ν).obj β_leaf := rfl
    have hprimal_le : P.primalL0Obj ((List.finRange p).foldl stepFn β_leaf) ≤
        P.obj ((List.finRange p).foldl stepFn β_leaf) + leafL0Const P ν := by
      unfold L0BwenProb.primalL0Obj BwenProblem.obj L0BwenProb.primalL0Coord leafL0Const
      rw [finSum_add]
      have hlam_le :
          finSum (fun j => if (List.finRange p).foldl stepFn β_leaf j = 0 then 0 else P.lam0 j) ≤
          finSum (fun j => if ν j = .fixed1 then P.lam0 j else 0) := by
        refine finSum_le fun j => ?_
        cases hs : ν j with
        | undec => exact absurd hs (hleaf j)
        | fixed0 => simp [hall.2.1 j hs]
        | fixed1 =>
          simp only [↓reduceIte]
          by_cases hz : (List.finRange p).foldl stepFn β_leaf j = 0
          · simp [hz, P.hlam0 j]
          · simp [hz]
      rw [show (1 / 2) * normSq (P.res ((List.finRange p).foldl stepFn β_leaf)) +
            (finSum (fun j => if (List.finRange p).foldl stepFn β_leaf j = 0 then 0 else P.lam0 j) +
              finSum (fun j => P.penCoord j ((List.finRange p).foldl stepFn β_leaf j))) =
          ((1 / 2) * normSq (P.res ((List.finRange p).foldl stepFn β_leaf)) +
            finSum (fun j => P.penCoord j ((List.finRange p).foldl stepFn β_leaf j))) +
            finSum (fun j => if (List.finRange p).foldl stepFn β_leaf j = 0 then 0 else P.lam0 j)
          by ac_rfl]
      exact r_add_le_l hlam_le _
    have hobj_le := hall.2.2.2; rw [List.length_finRange] at hobj_le
    have hp_le : (p : Rat) * δ ≤ tol_pert := by
      dsimp only [δ]
      have h1 : (p : Rat) * (tol_pert / ((p + 1 : Nat) : Rat)) =
          ((p : Rat) / ((p + 1 : Nat) : Rat)) * tol_pert := by
        rw [Rat.div_def, Rat.div_def]; ac_rfl
      have h2 : (p : Rat) / ((p + 1 : Nat) : Rat) ≤ 1 := by
        rw [rat_div_le_iff hp_pos, Rat.one_mul]
        exact Rat.natCast_le_natCast.mpr (Nat.le_succ p)
      rw [h1]
      have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hpos)
      rwa [Rat.one_mul] at h3
    rw [← hobj_eq]
    exact Rat.le_trans hprimal_le (by
      rw [show P.obj β_leaf + leafL0Const P ν + tol_pert =
          (P.obj β_leaf + tol_pert) + leafL0Const P ν by ac_rfl]
      exact r_add_le_r (Rat.le_trans hobj_le (r_add_le_l hp_le _)) _)

/-- **Leaf Closure from `leafBwenProb` (`0 < tol_pert`, `<= std3`):**
Combines `l0_leaf_perturb_consistent`, `l0_topm_insert_distinct` / `l0_topm_update_same_supp`,
`l0_topm_prune`, and `l0_topm_close_leaf` into a single end-to-end leaf closure theorem for
`0 < M` and `tol_leaf + tol_pert ≤ tol`! -/
public theorem l0_topm_close_leaf_bwen {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} (hM : 0 < M) {pool : TopMPool p} {tol tol_leaf tol_pert : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hleaf : ∀ j : Fin p, ν j ≠ .undec)
    (hne0 : ∀ j : Fin p, ν j = .fixed1 → P.lo j < 0 ∨ 0 < P.hi j)
    (β_leaf : RVec p) (θ_leaf : RVec m)
    (hfeas : (leafBwenProb P ν).BoxFeas β_leaf)
    (hgap : (leafBwenProb P ν).obj β_leaf - (leafBwenProb P ν).dualObj θ_leaf ≤ tol_leaf)
    (hpert_pos : 0 < tol_pert) (htol : tol_leaf + tol_pert ≤ tol) :
    ∃ pool' : TopMPool p, L0TopMPoolInv P mode M pool' tol rest := by
  rcases l0_leaf_perturb_consistent P ν hleaf hne0 β_leaf hfeas hpert_pos with
    ⟨β_pert, hbox_p, hcons_p, hobj_p⟩
  have hdual_eq := nodeDualObj_leaf_eq P ν hleaf θ_leaf
  have hleaf_gap : P.primalL0Obj β_pert - P.nodeDualObj ν θ_leaf ≤ tol := by
    rw [hdual_eq]
    have h1 := r_sub_le hobj_p (Rat.le_refl (a := (leafBwenProb P ν).dualObj θ_leaf +
      leafL0Const P ν))
    rw [show (leafBwenProb P ν).obj β_leaf + leafL0Const P ν + tol_pert -
        ((leafBwenProb P ν).dualObj θ_leaf + leafL0Const P ν) =
        ((leafBwenProb P ν).obj β_leaf + tol_pert) + leafL0Const P ν -
        ((leafBwenProb P ν).dualObj θ_leaf + leafL0Const P ν) by ac_rfl,
      r_add_sub_add_r,
      show (leafBwenProb P ν).obj β_leaf + tol_pert - (leafBwenProb P ν).dualObj θ_leaf =
        ((leafBwenProb P ν).obj β_leaf - (leafBwenProb P ν).dualObj θ_leaf) + tol_pert by
        simp only [Rat.sub_eq_add_neg]; ac_rfl] at h1
    exact Rat.le_trans h1 (Rat.le_trans (r_add_le_r hgap tol_pert) htol)
  by_cases hmode_p : CardFeas mode β_pert
  · by_cases hex : ∃ a : Nat, a < pool.len ∧ suppEq β_pert (pool.beta a)
    · rcases hex with ⟨a, ha, hsupp_a⟩
      have hcons_a : Consistent ν (pool.beta a) := by
        intro j; have h1 := hcons_p j; have hs := hsupp_a j
        exact ⟨fun hf0 => hs.mp (h1.1 hf0), fun hf1 hz => h1.2 hf1 (hs.mpr hz)⟩
      by_cases hle : P.primalL0Obj β_pert ≤ pool.pHi a
      · let e : TopMEntry p := ⟨β_pert, P.primalL0Obj β_pert⟩
        have hupd := l0_topm_update_same_supp hinv a ha e hbox_p hmode_p Rat.le_refl hsupp_a hle
        have he_mem : e ∈ (poolUpdateSameSupp pool a e).entries := by
          unfold poolUpdateSameSupp; rw [insertSorted_mem]; exact Or.inl rfl
        rcases exists_getD_of_mem (poolUpdateSameSupp pool a e).entries (defaultTopMEntry p) he_mem
          with ⟨a', ha', hget⟩
        have hcons_a' : Consistent ν ((poolUpdateSameSupp pool a e).beta a') := by
          unfold TopMPool.beta; rw [hget]; exact hcons_p
        have hgap_a' : (poolUpdateSameSupp pool a e).pHi a' - P.nodeDualObj ν θ_leaf ≤ tol := by
          unfold TopMPool.pHi; rw [hget]; exact hleaf_gap
        exact ⟨poolUpdateSameSupp pool a e,
          l0_topm_close_leaf hupd hleaf a' ha' hcons_a' θ_leaf hgap_a'⟩
      · exact ⟨pool, l0_topm_close_leaf hinv hleaf a ha hcons_a θ_leaf
          (r_sub_le_trans (Rat.le_of_lt (Rat.not_le.mp hle)) Rat.le_refl hleaf_gap)⟩
    · have hdist : ∀ a : Nat, a < pool.len → ¬ suppEq β_pert (pool.beta a) :=
        fun a ha hs => hex ⟨a, ha, hs⟩
      by_cases hlt : pool.len < M
      · let e : TopMEntry p := ⟨β_pert, P.primalL0Obj β_pert⟩
        have hins := l0_topm_insert_distinct hinv e hbox_p hmode_p Rat.le_refl hdist (Or.inl hlt)
        have htake_eq : (insertSorted e pool.entries).take M = insertSorted e pool.entries := by
          apply List.take_of_length_le; rw [insertSorted_length]; exact Nat.succ_le_of_lt hlt
        have he_mem : e ∈ (poolInsertDistinct M pool e).entries := by
          unfold poolInsertDistinct; rw [htake_eq, insertSorted_mem]; exact Or.inl rfl
        rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry p) he_mem
          with ⟨a', ha', hget⟩
        have hcons_a' : Consistent ν ((poolInsertDistinct M pool e).beta a') := by
          unfold TopMPool.beta; rw [hget]; exact hcons_p
        have hgap_a' : (poolInsertDistinct M pool e).pHi a' - P.nodeDualObj ν θ_leaf ≤ tol := by
          unfold TopMPool.pHi; rw [hget]; exact hleaf_gap
        exact ⟨poolInsertDistinct M pool e,
          l0_topm_close_leaf hins hleaf a' ha' hcons_a' θ_leaf hgap_a'⟩
      · have hfull : pool.len = M := Nat.le_antisymm hinv.1.1 (Nat.le_of_not_lt hlt)
        by_cases hle : P.primalL0Obj β_pert ≤ pool.pHi (M - 1)
        · let e : TopMEntry p := ⟨β_pert, P.primalL0Obj β_pert⟩
          have hins := l0_topm_insert_distinct hinv e hbox_p hmode_p Rat.le_refl hdist
            (Or.inr ⟨hfull, hM, hle⟩)
          have he_mem : e ∈ (poolInsertDistinct M pool e).entries := by
            have hM_eq : pool.entries.length = M := hfull
            have hle_last' : e.pHi ≤ (pool.entries.getD (pool.entries.length - 1)
                (defaultTopMEntry p)).pHi := by rw [hM_eq]; exact hle
            have hexact : (insertSorted e pool.entries).take M =
                insertSorted e (pool.entries.take (M - 1)) := by
              rw [← hM_eq]; exact insertSorted_take_exact e pool.entries (hM_eq ▸ hM) hle_last'
            unfold poolInsertDistinct; rw [hexact, insertSorted_mem]; exact Or.inl rfl
          rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry p)
            he_mem with ⟨a', ha', hget⟩
          have hcons_a' : Consistent ν ((poolInsertDistinct M pool e).beta a') := by
            unfold TopMPool.beta; rw [hget]; exact hcons_p
          have hgap_a' : (poolInsertDistinct M pool e).pHi a' - P.nodeDualObj ν θ_leaf ≤ tol := by
            unfold TopMPool.pHi; rw [hget]; exact hleaf_gap
          exact ⟨poolInsertDistinct M pool e,
            l0_topm_close_leaf hins hleaf a' ha' hcons_a' θ_leaf hgap_a'⟩
        · have hthresh : poolThreshold M pool = some (pool.pHi (M - 1)) :=
            poolThreshold_eq_some_iff.mpr ⟨hM, hfull ▸ Nat.le_refl M, rfl⟩
          have hprune : pool.pHi (M - 1) - P.cardNodeDualObj ν mode.cap θ_leaf 0 ≤ tol := by
            rw [P.cardNodeDualObj_mu_zero ν mode.cap θ_leaf]
            exact r_sub_le_trans (Rat.le_of_lt (Rat.not_le.mp hle)) Rat.le_refl hleaf_gap
          exact ⟨pool, l0_topm_prune hinv hthresh θ_leaf Rat.le_refl hprune⟩
  · refine ⟨pool, hinv.1, fun β hβ hmode => ?_⟩
    rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
    · exact Or.inl hpool
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hrest
      · exfalso
        have hcnt := suppEq_supportCount (consistent_leaf_suppEq hleaf hcons hcons_p)
        apply hmode_p
        cases mode with
        | atMost q => unfold CardFeas at hmode ⊢; rwa [← hcnt]
        | exact q => unfold CardFeas at hmode ⊢; rwa [← hcnt]
      · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
    · exact Or.inr (Or.inr hcut)

end

/-! ## 4. Global Top-`M` Rashomon Optimality Theorem & Non-Degeneracy Guarantees -/

/-- Elementary zero-Mathlib pigeonhole principle: if `k < M`, no function `Fin M → Fin k` is
injective. -/
private theorem fin_pigeonhole_lt {M k : Nat} (hlt : k < M) (g : Fin M → Fin k) :
    ∃ i j : Fin M, i ≠ j ∧ g i = g j := by
  induction k generalizing M with
  | zero =>
    exact Fin.elim0 (g ⟨0, hlt⟩)
  | succ k ih =>
    by_cases hex : ∃ i : Fin M, (g i).val = k
    · rcases hex with ⟨i0, hi0⟩
      by_cases hex2 : ∃ j : Fin M, j ≠ i0 ∧ (g j).val = k
      · rcases hex2 with ⟨j0, hjne, hj0⟩
        exact ⟨i0, j0, fun h => hjne h.symm, Fin.ext (hi0.trans hj0.symm)⟩
      · have hMpos : 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
        have hM2 : k < M - 1 := by
          have h1 := Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel hMpos).symm ▸ hlt); exact h1
        let skip : Fin (M - 1) → Fin M := fun t =>
          if ht : t.val < i0.val then ⟨t.val, Nat.lt_trans ht i0.isLt⟩
          else ⟨t.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ t.isLt)
            (Nat.le_of_eq (Nat.sub_add_cancel hMpos))⟩
        have hskip_ne : ∀ t : Fin (M - 1), skip t ≠ i0 := by
          intro t heq; dsimp only [skip] at heq
          by_cases ht : t.val < i0.val
          · simp only [ht, ↓reduceDIte] at heq
            exact Nat.ne_of_lt ht (by simpa using congrArg Fin.val heq)
          · simp only [ht, ↓reduceDIte] at heq
            have hval : t.val + 1 = i0.val := by simpa using congrArg Fin.val heq
            exact Nat.not_lt.mpr (Nat.le_of_not_lt ht) (hval ▸ Nat.lt_succ_self t.val)
        have hskip_inj : ∀ t₁ t₂ : Fin (M - 1), skip t₁ = skip t₂ → t₁ = t₂ := by
          intro t₁ t₂ heq; dsimp only [skip] at heq
          by_cases h1 : t₁.val < i0.val <;> by_cases h2 : t₂.val < i0.val <;>
            simp only [h1, h2, ↓reduceDIte] at heq
          · exact Fin.ext (by simpa using congrArg Fin.val heq)
          · have hval : t₁.val = t₂.val + 1 := by simpa using congrArg Fin.val heq
            rw [hval] at h1; exact False.elim (h2 (Nat.lt_of_succ_lt h1))
          · have hval : t₁.val + 1 = t₂.val := by simpa using congrArg Fin.val heq
            rw [← hval] at h2; exact False.elim (h1 (Nat.lt_of_succ_lt h2))
          · exact Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val heq))
        let g' : Fin (M - 1) → Fin k := fun t =>
          ⟨(g (skip t)).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g (skip t)).isLt)
            (fun h => hex2 ⟨skip t, hskip_ne t, h⟩)⟩
        rcases ih hM2 g' with ⟨t₁, t₂, htne, hgeq⟩
        have hv := congrArg Fin.val hgeq
        exact ⟨skip t₁, skip t₂, fun h => htne (hskip_inj t₁ t₂ h), Fin.ext hv⟩
    · let g' : Fin M → Fin k := fun i =>
        ⟨(g i).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g i).isLt) (fun h => hex ⟨i, h⟩)⟩
      rcases ih (Nat.lt_of_succ_lt hlt) g' with ⟨i, j, hij, hgeq⟩
      have hv := congrArg Fin.val hgeq
      exact ⟨i, j, hij, Fin.ext hv⟩

public section

/-- **Global Top-`M` Rashomon Optimality Theorem (`<= std3`):**
When the single-pass BnB stack is empty (`stack = []`):
1. `pool` is a valid sorted pairwise-distinct Top-`M` pool (`TopMPoolValid P mode M pool`);
2. For **EVERY** feasible `β` whose support is NOT in `pool`:
   `pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P(β) ≤ tol ∧ P(pool.beta (M - 1)) - P(β) ≤ tol`;
3. For **EVERY** pool member `a < pool.len` and **EVERY** feasible `β` sharing its support
   (`suppEq β (pool.beta a)`):
   `pool.pHi a - P(β) ≤ tol ∧ P(pool.beta a) - P(β) ≤ tol`;
4. **Completeness**: if there exist `M` feasible vectors with pairwise-distinct supports, then
   `pool.len = M` (i.e., `pool.len < M` is impossible!). -/
public theorem l0_topm_stack_empty_rashomon_opt {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {M : Nat} {pool : TopMPool p} {tol : Rat}
    (hinv : L0TopMPoolInv P mode M pool tol []) :
    TopMPoolValid P mode M pool ∧
    (∀ β : RVec p, P.BoxFeas β → CardFeas mode β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - P.primalL0Obj β ≤ tol ∧
        P.primalL0Obj (pool.beta (M - 1)) - P.primalL0Obj β ≤ tol) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec p, P.BoxFeas β → CardFeas mode β →
      suppEq β (pool.beta a) →
      pool.pHi a - P.primalL0Obj β ≤ tol ∧
        P.primalL0Obj (pool.beta a) - P.primalL0Obj β ≤ tol) ∧
    (∀ f : Fin M → RVec p,
      (∀ i : Fin M, P.BoxFeas (f i) ∧ CardFeas mode (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) →
      pool.len = M) := by
  refine ⟨hinv.1, ?_, ?_, ?_⟩
  · intro β hβ hmode hnot
    rcases hinv.2 β hβ hmode with ⟨a, ha, hs, _⟩ | ⟨_, hmem, _⟩ | ⟨hfull, hMpos, hcut⟩
    · exact False.elim (hnot a ha hs)
    · simp at hmem
    · have hobj := (hinv.1.2.1 (M - 1) (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)).2.2
      exact ⟨hfull, hMpos, hcut, r_sub_le_trans hobj Rat.le_refl hcut⟩
  · intro a ha β hβ hmode hsupp
    have hobj_a := (hinv.1.2.1 a ha).2.2
    rcases hinv.2 β hβ hmode with ⟨b, hb, hsb, hgap⟩ | ⟨_, hmem, _⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := by
        by_cases heq : a = b
        · exact heq
        · exfalso
          exact hinv.1.2.2.1 a b ha hb heq (suppEq_trans (suppEq_symm hsupp) hsb)
      subst hab
      exact ⟨hgap, r_sub_le_trans hobj_a Rat.le_refl hgap⟩
    · simp at hmem
    · have hsort := hinv.1.2.2.2 a (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ ha))
        (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)
      have hgap := r_sub_le_trans hsort Rat.le_refl hcut
      exact ⟨hgap, r_sub_le_trans hobj_a Rat.le_refl hgap⟩
  · intro f hf hdistinct
    have hle := hinv.1.1
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hlt : pool.len < M := Nat.lt_of_le_of_ne hle heq
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := by
        intro i
        rcases hinv.2 (f i) (hf i).1 (hf i).2 with
          ⟨a, ha, hs, _⟩ | ⟨_, hmem, _⟩ | ⟨hfull, _, _⟩
        · exact ⟨⟨a, ha⟩, hs⟩
        · simp at hmem
        · exact absurd hfull heq
      let g : Fin M → Fin pool.len := fun i => Classical.choose (hmap i)
      have hg : ∀ i : Fin M, suppEq (f i) (pool.beta (g i).val) :=
        fun i => Classical.choose_spec (hmap i)
      rcases fin_pigeonhole_lt hlt g with ⟨i, j, hij, hgeq⟩
      have hfi := hg i
      have hfj := hg j
      rw [hgeq] at hfi
      exact hdistinct i j hij (suppEq_trans hfi (suppEq_symm hfj))

/-- **Non-Degeneracy Lemma 1 — Exact Cardinality (`‖β‖₀ = q`, `<= std3`):**
Under `CardMode.exact q`:
1. No strictly sparser vector (`supportCount γ < q`) can be feasible or enter a valid pool.
2. Any two distinct-support exact-`q` vectors have **incomparable supports** (neither is a strict
   subset of the other; note this prevents strict-subset nesting only, NOT `ε`-tiny dummy
   padding, which requires `MinEffectFeas δ_min` with `0 < δ_min`).
3. On any complete leaf `ν` with `nodeFixed1Count ν = q`, any vector supported inside `S₁(ν)` with
   `supportCount β = q` automatically satisfies `Consistent ν β`! -/
public theorem l0_topm_nondeg_exact_card {m p q M : Nat} {P : L0BwenProb m p} {pool : TopMPool p}
    (hv : TopMPoolValid P (.exact q) M pool) :
    (∀ a : Nat, a < pool.len → supportCount (pool.beta a) = q) ∧
    (∀ γ : RVec p, supportCount γ < q → ¬ CardFeas (.exact q) γ) ∧
    (∀ β₁ β₂ : RVec p, CardFeas (.exact q) β₁ → CardFeas (.exact q) β₂ → ¬ suppEq β₁ β₂ →
      (∃ j₁ : Fin p, β₁ j₁ ≠ 0 ∧ β₂ j₁ = 0) ∧ (∃ j₂ : Fin p, β₂ j₂ ≠ 0 ∧ β₁ j₂ = 0)) ∧
    (∀ ν : Fin p → NodeState, (∀ j, ν j ≠ .undec) → nodeFixed1Count ν = q →
      ∀ β : RVec p, (∀ j, ν j = .fixed0 → β j = 0) → supportCount β = q → Consistent ν β) := by
  have hsub_eq : ∀ {β₁ β₂ : RVec p}, supportCount β₁ = q → supportCount β₂ = q →
      (∀ j : Fin p, β₁ j ≠ 0 → β₂ j ≠ 0) → suppEq β₁ β₂ := by
    intro β₁ β₂ hc1 hc2 hsub
    have hdiff0 :
        finCount (fun j => (if β₁ j = 0 then true else false) &&
          (if β₂ j = 0 then false else true)) = 0 := by
      have hdisj : ∀ j : Fin p,
          (if β₁ j = 0 then false else true) = true →
          ((if β₁ j = 0 then true else false) && (if β₂ j = 0 then false else true)) = false := by
        intro j h
        by_cases h0 : β₁ j = 0 <;> simp [h0] at h ⊢
      have hsum := finCount_add_disjoint _ _ hdisj
      have htot : finCount (fun j => (if β₁ j = 0 then false else true) ||
          ((if β₁ j = 0 then true else false) && (if β₂ j = 0 then false else true))) =
          supportCount β₂ := by
        unfold supportCount
        refine finCount_congr fun j => ?_
        by_cases h1 : β₁ j = 0
        · by_cases h2 : β₂ j = 0 <;> simp [h1, h2]
        · have h2 := hsub j h1; simp [h1, h2]
      unfold supportCount at hc1 hc2 htot
      exact Nat.add_left_cancel (n := q) (by rw [← hc1, ← hsum, htot, hc2, Nat.add_zero, hc1])
    have hall := (finCount_eq_zero_iff _).mp hdiff0
    intro j
    constructor
    · intro h1
      by_cases h2 : β₂ j = 0
      · exact h2
      · exfalso
        have hj := hall j; simp [h1, h2] at hj
    · intro h2
      by_cases h1 : β₁ j = 0
      · exact h1
      · exact absurd h2 (hsub j h1)
  refine ⟨fun a ha => (hv.2.1 a ha).2.1, fun γ hlt hc => Nat.ne_of_lt hlt hc, ?_, ?_⟩
  · intro β₁ β₂ hc1 hc2 hne
    constructor
    · by_cases h : ∃ j₁ : Fin p, β₁ j₁ ≠ 0 ∧ β₂ j₁ = 0
      · exact h
      · exfalso
        apply hne
        refine hsub_eq hc1 hc2 fun j hj1 => ?_
        by_cases hj2 : β₂ j = 0
        · exact False.elim (h ⟨j, hj1, hj2⟩)
        · exact hj2
    · by_cases h : ∃ j₂ : Fin p, β₂ j₂ ≠ 0 ∧ β₁ j₂ = 0
      · exact h
      · exfalso
        apply hne
        refine suppEq_symm (hsub_eq hc2 hc1 fun j hj2 => ?_)
        by_cases hj1 : β₁ j = 0
        · exact False.elim (h ⟨j, hj2, hj1⟩)
        · exact hj1
  · intro ν hleaf hfix1 β h0s hcard
    have hdiff0 :
        finCount (fun j => (ν j == .fixed1) && (if β j = 0 then true else false)) = 0 := by
      have hdisj : ∀ j : Fin p,
          (if β j = 0 then false else true) = true →
          ((ν j == .fixed1) && (if β j = 0 then true else false)) = false := by
        intro j h
        by_cases h0 : β j = 0 <;> simp [h0] at h ⊢
      have hsum := finCount_add_disjoint _ _ hdisj
      have htot : finCount (fun j => (if β j = 0 then false else true) ||
          ((ν j == .fixed1) && (if β j = 0 then true else false))) = nodeFixed1Count ν := by
        unfold nodeFixed1Count
        refine finCount_congr fun j => ?_
        cases hs : ν j with
        | undec => exact absurd hs (hleaf j)
        | fixed0 =>
          have hbz := h0s j hs; simp [hbz]
        | fixed1 =>
          by_cases hbz : β j = 0 <;> simp [hbz]
      unfold supportCount at hcard
      exact Nat.add_left_cancel (n := q) (by rw [← hcard, ← hsum, htot, hfix1, Nat.add_zero, hcard])
    have hall := (finCount_eq_zero_iff _).mp hdiff0
    intro j
    refine ⟨fun hf0 => h0s j hf0, fun hf1 hbz => ?_⟩
    have hj := hall j
    simp [hf1, hbz] at hj

/-- **Non-Degeneracy Lemma 2 — Minimum Effect Size (`∀ j, β j = 0 ∨ δ_min ≤ |β j|`, `<= std3`):**
For `0 < δ_min`:
1. Any two distinct-support `MinEffectFeas δ_min` vectors are separated in `ℓ_∞` by at least
   `δ_min` (`∃ j, δ_min ≤ |β₁ j - β₂ j|`), preventing `ε`-tiny dummy padding in
   `L0TopMMinEffectPoolInv`.
2. Every `MinEffectFeas δ_min` vector satisfies `‖β‖₁ ≥ ‖β‖₀ · δ_min` and
   `‖β‖₂² ≥ ‖β‖₀ · δ_min²`. -/
public theorem l0_topm_nondeg_min_effect {p : Nat} {δ_min : Rat} (hδ : 0 < δ_min) :
    (∀ β₁ β₂ : RVec p, MinEffectFeas δ_min β₁ → MinEffectFeas δ_min β₂ → ¬ suppEq β₁ β₂ →
      ∃ j : Fin p, δ_min ≤ (β₁ j - β₂ j).abs) ∧
    (∀ β : RVec p, MinEffectFeas δ_min β →
      (supportCount β : Rat) * δ_min ≤ l1Norm β ∧
      (supportCount β : Rat) * ratSq δ_min ≤ normSq β) := by
  constructor
  · intro β₁ β₂ hm1 hm2 hne
    have hex : ∃ j : Fin p, ¬((β₁ j = 0) ↔ (β₂ j = 0)) := by
      by_cases h : ∃ j : Fin p, ¬((β₁ j = 0) ↔ (β₂ j = 0))
      · exact h
      · exfalso
        apply hne
        intro j
        by_cases hj : (β₁ j = 0) ↔ (β₂ j = 0)
        · exact hj
        · exact False.elim (h ⟨j, hj⟩)
    rcases hex with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    by_cases h1 : β₁ j = 0
    · have h2 : β₂ j ≠ 0 := fun hz => hj ⟨fun _ => hz, fun _ => h1⟩
      rcases hm2 j with h2z | h2ge
      · exact absurd h2z h2
      · rw [h1, r_zero_sub, rat_abs_neg]; exact h2ge
    · have h2 : β₂ j = 0 := by
        by_cases hz : β₂ j = 0
        · exact hz
        · exact False.elim (hj ⟨fun h => absurd h h1, fun h => absurd h hz⟩)
      rcases hm1 j with h1z | h1ge
      · exact absurd h1z h1
      · rw [h2, r_sub_zero]; exact h1ge
  · intro β hm
    constructor
    · unfold supportCount l1Norm
      rw [← finSum_ite_bool_const _ δ_min]
      refine finSum_le fun j => ?_
      by_cases h0 : β j = 0
      · simp only [h0, ↓reduceIte, Bool.false_eq_true]
        exact rat_abs_nonneg _
      · simp only [h0, ↓reduceIte]
        rcases hm j with hz | hge
        · exact absurd hz h0
        · exact hge
    · unfold supportCount normSq
      rw [← finSum_ite_bool_const _ (ratSq δ_min)]
      refine finSum_le fun j => ?_
      by_cases h0 : β j = 0
      · simp only [h0, ↓reduceIte, Bool.false_eq_true]
        exact ratSq_nonneg _
      · simp only [h0, ↓reduceIte]
        rcases hm j with hz | hge
        · exact absurd hz h0
        · have habs : δ_min.abs ≤ (β j).abs := by
            rw [rat_abs_eq]
            have hnn : 0 ≤ δ_min := Rat.le_of_lt hδ
            simp [hnn]; exact hge
          exact rat_sq_le_sq_of_abs_le habs

end

/-! ## 5. Minimum-Effect Top-`M` Pool (`L0TopMMinEffectPoolInv`) & Sign-Split Leaves -/

/-- Valid Top-`M` pool whose every entry additionally satisfies `MinEffectFeas δ_min`. -/
@[expose] public def TopMMinEffectPoolValid {m p : Nat} (P : L0BwenProb m p) (mode : CardMode)
    (δ_min : Rat) (M : Nat) (pool : TopMPool p) : Prop :=
  TopMPoolValid P mode M pool ∧ ∀ a : Nat, a < pool.len → MinEffectFeas δ_min (pool.beta a)

/-- **Connected 3-Clause Minimum-Effect Top-`M` Invariant (`<= std3`):**
Enforces `TopMMinEffectPoolValid P mode δ_min M pool` and certifies every `MinEffectFeas δ_min`
feasible `β` via the 3-clause disjunction (pool entry, open stack node, or `M`-th bound cut). -/
@[expose] public def L0TopMMinEffectPoolInv {m p : Nat} (P : L0BwenProb m p) (mode : CardMode)
    (δ_min : Rat) (M : Nat) (pool : TopMPool p) (tol : Rat)
    (stack : List (Fin p → NodeState)) : Prop :=
  TopMMinEffectPoolValid P mode δ_min M pool ∧
    ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → MinEffectFeas δ_min β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj β ≤ tol)

/-- Sign-split lower bound on leaf `ν` with sign choices `signs : Fin p → Bool` (`true` = `+`,
`false` = `-`) and minimum effect `δ_min`: `0` on `fixed0`, `max (lo j) δ_min` on `+`, `lo j`
on `-`. -/
@[expose] public def minEffectLeafLo {m p : Nat} (P : L0BwenProb m p) (ν : Fin p → NodeState)
    (signs : Fin p → Bool) (δ_min : Rat) (j : Fin p) : Rat :=
  if ν j = .fixed0 then 0
  else if signs j then (if P.lo j ≤ δ_min then δ_min else P.lo j)
  else P.lo j

/-- Sign-split upper bound on leaf `ν` with sign choices `signs` and minimum effect `δ_min`:
`0` on `fixed0`, `hi j` on `+`, `min (hi j) (-δ_min)` on `-`. -/
@[expose] public def minEffectLeafHi {m p : Nat} (P : L0BwenProb m p) (ν : Fin p → NodeState)
    (signs : Fin p → Bool) (δ_min : Rat) (j : Fin p) : Rat :=
  if ν j = .fixed0 then 0
  else if signs j then P.hi j
  else (if -δ_min ≤ P.hi j then -δ_min else P.hi j)

/-- Closed-box sign-split `BWEN` leaf subproblem for `MinEffectFeas δ_min` (requires
`∀ j, ν j ≠ .fixed0 → minEffectLeafLo ≤ minEffectLeafHi`, ensuring every sign-feasible box is
closed and bounded away from `0` so exact `tol = 0` minima exist!). -/
@[expose] public def minEffectLeafBwenProb {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (signs : Fin p → Bool) (δ_min : Rat)
    (hbox : ∀ j : Fin p, minEffectLeafLo P ν signs δ_min j ≤ minEffectLeafHi P ν signs δ_min j) :
    BwenProblem m p where
  X := P.X
  y := P.y
  lamPos := P.lamPos
  lamNeg := P.lamNeg
  rho := P.rho
  lo := minEffectLeafLo P ν signs δ_min
  hi := minEffectLeafHi P ν signs δ_min
  hlam := P.hlam
  hrho := P.hrho
  hbox := hbox
  hcurv := P.hcurv

public section

/-- Initial empty pool + root stack satisfies `L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_init {m p : Nat} (P : L0BwenProb m p) (mode : CardMode)
    (δ_min : Rat) (M : Nat) (tol : Rat) :
    L0TopMMinEffectPoolInv P mode δ_min M TopMPool.empty tol [fun _ => .undec] :=
  ⟨⟨(l0_topm_init P mode M tol).1, fun _ h => by cases h⟩,
    fun β _ _ _ => Or.inr (Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩)⟩

/-- Distinct-support insertion of a `MinEffectFeas δ_min` candidate preserves
`L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_insert_distinct {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {stack : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol stack)
    (e : TopMEntry p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_min : MinEffectFeas δ_min e.beta) (he_obj : P.primalL0Obj e.beta ≤ e.pHi)
    (hdist : ∀ a : Nat, a < pool.len → ¬ suppEq e.beta (pool.beta a))
    (hfit : pool.len < M ∨ (pool.len = M ∧ 0 < M ∧ e.pHi ≤ pool.pHi (M - 1))) :
    L0TopMMinEffectPoolInv P mode δ_min M (poolInsertDistinct M pool e) tol stack := by
  refine ⟨⟨poolInsertDistinct_valid hinv.1.1 e he_feas he_card he_obj hdist, fun a ha => ?_⟩,
    fun β hβ hmode hm => poolInsertDistinct_covers_step hinv.1.1 e hfit (hinv.2 β hβ hmode hm)⟩
  let x := (poolInsertDistinct M pool e).entries.getD a (defaultTopMEntry p)
  have hmem : x ∈ (poolInsertDistinct M pool e).entries :=
    getD_mem_of_lt (poolInsertDistinct M pool e).entries (defaultTopMEntry p) ha
  have hmem' : x ∈ (insertSorted e pool.entries).take M := hmem
  have hmem'' := List.mem_of_mem_take hmem'
  rw [insertSorted_mem] at hmem''
  change MinEffectFeas δ_min x.beta
  rcases hmem'' with heq | hold
  · rw [heq]; exact he_min
  · rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) hold with ⟨b, hb, hbeq⟩
    rw [← hbeq]; exact hinv.1.2 b hb

/-- Same-support pool update with a `MinEffectFeas δ_min` candidate preserves
`L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_update_same_supp {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {stack : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol stack)
    (idx : Nat) (hidx : idx < pool.len) (e : TopMEntry p)
    (he_feas : P.BoxFeas e.beta) (he_card : CardFeas mode e.beta)
    (he_min : MinEffectFeas δ_min e.beta) (he_obj : P.primalL0Obj e.beta ≤ e.pHi)
    (hsame : suppEq e.beta (pool.beta idx)) (hle : e.pHi ≤ pool.pHi idx) :
    L0TopMMinEffectPoolInv P mode δ_min M (poolUpdateSameSupp pool idx e) tol stack := by
  refine ⟨⟨poolUpdateSameSupp_valid hinv.1.1 idx hidx e he_feas he_card he_obj hsame,
      fun a ha => ?_⟩,
    fun β hβ hmode hm =>
      poolUpdateSameSupp_covers_step hinv.1.1 idx hidx e hsame hle (hinv.2 β hβ hmode hm)⟩
  let x := (poolUpdateSameSupp pool idx e).entries.getD a (defaultTopMEntry p)
  have hmem : x ∈ (poolUpdateSameSupp pool idx e).entries :=
    getD_mem_of_lt (poolUpdateSameSupp pool idx e).entries (defaultTopMEntry p) ha
  have hmem' : x ∈ insertSorted e (removeAt idx pool.entries) := hmem
  rw [insertSorted_mem] at hmem'
  change MinEffectFeas δ_min x.beta
  rcases hmem' with heq | hrem
  · rw [heq]; exact he_min
  · rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) (removeAt_mem_subset hrem)
      with ⟨b, hb, hbeq⟩
    rw [← hbeq]; exact hinv.1.2 b hb

/-- Top-`M` dual pruning preserves `L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_prune {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol μ U_M : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (θ : RVec m) (hμ : 0 ≤ μ)
    (hprune : U_M - P.cardNodeDualObj ν mode.cap θ μ ≤ tol) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol rest := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hw := P.l0_card_mu_weak_duality hβ hcons (cardFeas_le_cap hmode) θ hμ
      exact Or.inr (Or.inr ⟨hfull, hMpos,
        hUeq ▸ r_sub_le_trans Rat.le_refl (Rat.le_trans hw.1 hw.2) hprune⟩)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Binary branching preserves `L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_branch {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest)) (j : Fin p) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol
      (setAssign ν j .fixed0 :: setAssign ν j .fixed1 :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases h0 : β j = 0
      · exact Or.inr (Or.inl ⟨setAssign b j .fixed0, by simp, consistent_setAssign_fixed0 hcons h0⟩)
      · exact Or.inr (Or.inl ⟨setAssign b j .fixed1, by simp, consistent_setAssign_fixed1 hcons h0⟩)
    · exact Or.inr (Or.inl ⟨b, by simp [hrest], hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Simultaneous `μ`-shifted screening preserves `L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_screen {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol μ G U_M : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol) (θ : RVec m) (hμ : 0 ≤ μ)
    (hG : U_M - P.cardNodeDualObj ν mode.cap θ μ ≤ G) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol (P.cardScreenAssign ν θ μ G :: rest) := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · exact Or.inr (Or.inl ⟨P.cardScreenAssign b θ μ G, by simp,
          P.l0_card_screen_simultaneous_sound hβ hcons (cardFeas_le_cap hmode) hμ hU hG⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos,
          Rat.le_trans (hUeq ▸ r_sub_np (Rat.le_of_lt (Rat.not_le.mp hU))) htol⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Partial `μ`-shifted screening (under outward-rounded `f64` arithmetic) preserves
`L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_screen_partial {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol μ G U_M : Rat}
    {ν ν' : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol) (θ : RVec m) (hμ : 0 ≤ μ)
    (hG : U_M - P.cardNodeDualObj ν mode.cap θ μ ≤ G)
    (hstep : ∀ j, ν' j = ν j ∨
      (ν j = .undec ∧ ν' j = .fixed0 ∧ P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ) ∨
      (ν j = .undec ∧ ν' j = .fixed1 ∧ P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j))) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν' :: rest) := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · refine Or.inr (Or.inl ⟨ν', by simp, fun j => ?_⟩)
        rcases hstep j with heq | ⟨hu, hf0, hscr⟩ | ⟨hu, hf1, hscr⟩
        · rw [heq]; exact hcons j
        · rw [hf0]
          exact ⟨fun _ => P.l0_card_screen_fix0_sound hβ hcons (cardFeas_le_cap hmode)
            hμ hU hG j hu hscr, fun hf => (by cases hf)⟩
        · rw [hf1]
          exact ⟨fun hf => (by cases hf),
            fun _ => P.l0_card_screen_fix1_sound hβ hcons (cardFeas_le_cap hmode)
              hμ hU hG j hu hscr⟩
      · exact Or.inr (Or.inr ⟨hfull, hMpos,
          Rat.le_trans (hUeq ▸ r_sub_np (Rat.le_of_lt (Rat.not_le.mp hU))) htol⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Leaf collapse (`|S₁| = mode.cap`) preserves `L0TopMMinEffectPoolInv` for both
`CardMode.atMost q` and `CardMode.exact q`. -/
public theorem l0_topm_min_effect_collapse {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (heq : nodeFixed1Count ν = mode.cap) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol (collapseUndecTo0 ν :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inr (Or.inl ⟨collapseUndecTo0 b, by simp,
        (l0_card_collapse_eq heq hcons (cardFeas_le_cap hmode)).2⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Exact-cardinality force-1 collapse (`|S₁| + |S_•| = q`) preserves `L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_exact_collapse_to1 {m p : Nat} {P : L0BwenProb m p}
    {q : Nat} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P (.exact q) δ_min M pool tol (ν :: rest))
    (heq : nodeFixed1Count ν + nodeUndecCount ν = q) :
    L0TopMMinEffectPoolInv P (.exact q) δ_min M pool tol (collapseUndecTo1 ν :: rest) := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inr (Or.inl ⟨collapseUndecTo1 b, by simp,
        (l0_card_exact_collapse_to1 heq hcons hmode).2⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Upper cardinality infeasibility (`|S₁| > mode.cap`) pops `ν` while preserving
`L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_infeasible_gt {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hgt : mode.cap < nodeFixed1Count ν) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact False.elim (l0_card_infeasible_gt hgt β hcons (cardFeas_le_cap hmode))
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Exact-cardinality infeasibility (`|S₁| > q ∨ |S₁| + |S_•| < q`) pops `ν` while preserving
`L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_exact_infeasible {m p : Nat} {P : L0BwenProb m p}
    {q : Nat} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P (.exact q) δ_min M pool tol (ν :: rest))
    (hinfeas : q < nodeFixed1Count ν ∨ nodeFixed1Count ν + nodeUndecCount ν < q) :
    L0TopMMinEffectPoolInv P (.exact q) δ_min M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · rcases hinfeas with hgt | hlt
      · exact False.elim (l0_card_infeasible_gt hgt β hcons (cardFeas_le_cap hmode))
      · exact False.elim (l0_card_exact_infeasible_lt hlt β hcons hmode)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Minimum-Effect Box Infeasibility (`<= std3`):**
If `ν j = .fixed1` while `P.lo j > -δ_min` and `P.hi j < δ_min` (e.g., `[-1/2, 1/2]` with
`δ_min = 1`, or `[0, 0]` with `0 < δ_min`), NO `BoxFeas` + `MinEffectFeas δ_min` vector can be
consistent with `ν`, so popping `ν` preserves `L0TopMMinEffectPoolInv` (even at `tol = 0`)! -/
public theorem l0_topm_min_effect_infeasible_box {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (j : Fin p) (hf1 : ν j = .fixed1) (hlo : -δ_min < P.lo j) (hhi : P.hi j < δ_min) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exfalso
      have hnz := (hcons j).2 hf1
      have hbox := hβ j
      rcases hm j with hz | hge
      · exact hnz hz
      · rw [rat_abs_eq] at hge
        by_cases h0 : 0 ≤ β j
        · simp only [h0, ↓reduceIte] at hge; exact r_not_le hhi (Rat.le_trans hge hbox.2)
        · simp only [h0, ↓reduceIte] at hge
          exact r_not_le hlo (Rat.le_trans hbox.1 (r_le_neg hge))
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- Complete leaf closure preserves `L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_close_leaf {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hleaf : ∀ j : Fin p, ν j ≠ .undec)
    (a : Nat) (ha : a < pool.len) (hcons_a : Consistent ν (pool.beta a))
    (θ : RVec m) (hgap : pool.pHi a - P.nodeDualObj ν θ ≤ tol) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hsupp := consistent_leaf_suppEq hleaf hcons hcons_a
      have hw := P.l0_node_weak_duality hβ hcons θ
      exact Or.inl ⟨a, ha, hsupp, r_sub_le_trans Rat.le_refl hw hgap⟩
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Sign-Split Closed-Box Leaf Completeness for `MinEffectFeas δ_min` (`<= std3`):**
1. Every box-feasible `β` of `minEffectLeafBwenProb P ν signs δ_min` (with `0 < δ_min`, `hleaf`)
   automatically satisfies `P.BoxFeas β ∧ Consistent ν β ∧ MinEffectFeas δ_min β` AND exact
   objective identity `P.primalL0Obj β = leafProb.obj β + leafL0Const P ν` (even at `tol = 0`!).
2. Conversely, any `β` satisfying `P.BoxFeas β ∧ Consistent ν β ∧ MinEffectFeas δ_min β` is
   box-feasible in the sign-split subproblem for `signs := fun j => 0 ≤ β j`. -/
public theorem l0_min_effect_leaf_complete {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (hleaf : ∀ j : Fin p, ν j ≠ .undec) (δ_min : Rat) (hδ : 0 < δ_min) :
    (∀ (signs : Fin p → Bool)
        (hbox : ∀ j : Fin p, minEffectLeafLo P ν signs δ_min j ≤ minEffectLeafHi P ν signs δ_min j)
        (β : RVec p),
        (minEffectLeafBwenProb P ν signs δ_min hbox).BoxFeas β →
        P.BoxFeas β ∧ Consistent ν β ∧ MinEffectFeas δ_min β ∧
          P.primalL0Obj β = (minEffectLeafBwenProb P ν signs δ_min hbox).obj β + leafL0Const P ν) ∧
    (∀ (β : RVec p), P.BoxFeas β → Consistent ν β → MinEffectFeas δ_min β →
      ∀ j : Fin p,
        minEffectLeafLo P ν (fun i => decide (0 ≤ β i)) δ_min j ≤ β j ∧
        β j ≤ minEffectLeafHi P ν (fun i => decide (0 ≤ β i)) δ_min j) := by
  constructor
  · intro signs hbox β hfeas
    have hcoord : ∀ j : Fin p,
        (P.lo j ≤ β j ∧ β j ≤ P.hi j) ∧
        ((ν j = .fixed0 → β j = 0) ∧ (ν j = .fixed1 → β j ≠ 0)) ∧
        (β j = 0 ∨ δ_min ≤ (β j).abs) := fun j => by
      have hj := hfeas j
      dsimp only [minEffectLeafBwenProb] at hj; unfold minEffectLeafLo minEffectLeafHi at hj
      cases hs : ν j with
      | undec => exact absurd hs (hleaf j)
      | fixed0 =>
        simp only [hs, ↓reduceIte] at hj
        have hbz : β j = 0 := Rat.le_antisymm hj.2 hj.1
        exact ⟨hbz ▸ P.hzero j, ⟨fun _ => hbz, fun h => by cases h⟩, Or.inl hbz⟩
      | fixed1 =>
        simp only [hs, reduceCtorEq, ↓reduceIte] at hj
        by_cases hsg : signs j = true
        · simp only [hsg, ↓reduceIte] at hj
          have hge : δ_min ≤ β j ∧ P.lo j ≤ β j := by
            by_cases h : P.lo j ≤ δ_min
            · simp only [h, ↓reduceIte] at hj; exact ⟨hj.1, Rat.le_trans h hj.1⟩
            · simp only [h, ↓reduceIte] at hj
              exact ⟨Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp h)) hj.1, hj.1⟩
          have hpos : 0 < β j := r_lt_le hδ hge.1
          exact ⟨⟨hge.2, hj.2⟩, ⟨fun h => (by cases h), fun _ => r_ne_pos hpos⟩,
            Or.inr (by rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hpos)]; exact hge.1)⟩
        · simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hj
          have hle : β j ≤ -δ_min ∧ β j ≤ P.hi j := by
            by_cases h : -δ_min ≤ P.hi j
            · simp only [h, ↓reduceIte] at hj; exact ⟨hj.2, Rat.le_trans hj.2 h⟩
            · simp only [h, ↓reduceIte] at hj
              exact ⟨Rat.le_trans hj.2 (Rat.le_of_lt (Rat.not_le.mp h)), hj.2⟩
          have hneg : β j < 0 := r_le_lt hle.1 (r_neg_neg_lt hδ)
          exact ⟨⟨hj.1, hle.2⟩, ⟨fun h => (by cases h), fun _ => r_ne_neg hneg⟩,
            Or.inr (by
              rw [rat_abs_eq, ite_eq_right (r_not_le hneg)]
              have := Rat.neg_le_neg hle.1; rwa [Rat.neg_neg] at this)⟩
    have hcons : Consistent ν β := fun j => (hcoord j).2.1
    have hobj_eq :
        P.primalL0Obj β = (minEffectLeafBwenProb P ν signs δ_min hbox).obj β + leafL0Const P ν := by
      unfold L0BwenProb.primalL0Obj BwenProblem.obj L0BwenProb.primalL0Coord leafL0Const
      have hres : (minEffectLeafBwenProb P ν signs δ_min hbox).res β = P.res β := rfl
      have hpen : ∀ j, (minEffectLeafBwenProb P ν signs δ_min hbox).penCoord j (β j) =
          P.penCoord j (β j) := fun _ => rfl
      rw [hres, finSum_add]
      have hlam : finSum (fun j => if β j = 0 then 0 else P.lam0 j) =
          finSum (fun j => if ν j = .fixed1 then P.lam0 j else 0) := by
        refine finSum_congr fun j => ?_
        cases hs : ν j with
        | undec => exact absurd hs (hleaf j)
        | fixed0 => simp [(hcons j).1 hs]
        | fixed1 => simp [(hcons j).2 hs]
      rw [hlam, finSum_congr (fun j => hpen j)]; ac_rfl
    exact ⟨fun j => (hcoord j).1, hcons, fun j => (hcoord j).2.2, hobj_eq⟩
  · intro β hbox hcons hm j
    unfold minEffectLeafLo minEffectLeafHi
    cases hs : ν j with
    | undec => exact absurd hs (hleaf j)
    | fixed0 => simp only [↓reduceIte, (hcons j).1 hs]; exact ⟨Rat.le_refl, Rat.le_refl⟩
    | fixed1 =>
      simp only [reduceCtorEq, ↓reduceIte]
      rcases hm j with hz | hge
      · exact absurd hz ((hcons j).2 hs)
      · rw [rat_abs_eq] at hge
        by_cases h0 : 0 ≤ β j
        · simp only [h0, ↓reduceIte, decide_true] at hge ⊢
          by_cases h : P.lo j ≤ δ_min
          · simp only [h, ↓reduceIte]; exact ⟨hge, (hbox j).2⟩
          · simp only [h, ↓reduceIte]; exact hbox j
        · simp only [h0, ↓reduceIte, decide_false, Bool.false_eq_true] at hge ⊢
          by_cases h : -δ_min ≤ P.hi j
          · simp only [h, ↓reduceIte]; exact ⟨(hbox j).1, r_le_neg hge⟩
          · simp only [h, ↓reduceIte]; exact hbox j

end

private theorem min_effect_signsplit_weak_duality {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (hleaf : ∀ j : Fin p, ν j ≠ .undec) (δ_min : Rat) (hδ : 0 < δ_min)
    {β : RVec p} (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hm : MinEffectFeas δ_min β) :
    let signs : Fin p → Bool := fun i => decide (0 ≤ β i)
    ∃ hbox : ∀ j : Fin p, minEffectLeafLo P ν signs δ_min j ≤ minEffectLeafHi P ν signs δ_min j,
      P.primalL0Obj β = (minEffectLeafBwenProb P ν signs δ_min hbox).obj β + leafL0Const P ν ∧
      ∀ θ : RVec m,
        (minEffectLeafBwenProb P ν signs δ_min hbox).dualObj θ + leafL0Const P ν ≤
          P.primalL0Obj β := by
  let signs : Fin p → Bool := fun i => decide (0 ≤ β i)
  have hcomplete := l0_min_effect_leaf_complete P ν hleaf δ_min hδ
  have hbounds := hcomplete.2 β hβ hcons hm
  have hbox : ∀ j : Fin p,
      minEffectLeafLo P ν signs δ_min j ≤ minEffectLeafHi P ν signs δ_min j :=
    fun j => Rat.le_trans (hbounds j).1 (hbounds j).2
  have hfeas : (minEffectLeafBwenProb P ν signs δ_min hbox).BoxFeas β := hbounds
  have hprimal := (hcomplete.1 signs hbox β hfeas).2.2.2
  refine ⟨hbox, hprimal, fun θ => ?_⟩
  have hwd := (minEffectLeafBwenProb P ν signs δ_min hbox).bwen_weak_duality hfeas θ
  rw [hprimal]; exact r_add_le_r hwd _

public section

/-- **Sign-Split Top-`M` Dual Pruning (`<= std3`):**
Once `poolThreshold M pool = some U_M`, a complete leaf `ν` (`∀ j, ν j ≠ .undec`) with
`0 < δ_min` can be safely pruned from `L0TopMMinEffectPoolInv` whenever every sign choice
`signs : Fin p → Bool` is either box-infeasible or has a `minEffectLeafBwenProb` dual vector `θ`
with `U_M - (dualObj θ + leafL0Const P ν) ≤ tol`! -/
public theorem l0_topm_min_effect_prune_signsplit {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} (hδ : 0 < δ_min)
    {M : Nat} {pool : TopMPool p} {tol U_M : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hleaf : ∀ j : Fin p, ν j ≠ .undec)
    (hthresh : poolThreshold M pool = some U_M)
    (hsigns : ∀ signs : Fin p → Bool,
      (∃ j : Fin p, minEffectLeafHi P ν signs δ_min j < minEffectLeafLo P ν signs δ_min j) ∨
      (∀ hbox : ∀ j : Fin p, minEffectLeafLo P ν signs δ_min j ≤ minEffectLeafHi P ν signs δ_min j,
        ∃ θ : RVec m,
          U_M - ((minEffectLeafBwenProb P ν signs δ_min hbox).dualObj θ +
            leafL0Const P ν) ≤ tol)) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol rest := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · rcases min_effect_signsplit_weak_duality P b hleaf δ_min hδ hβ hcons hm with
        ⟨hbox, _, hwd⟩
      rcases hsigns (fun i => decide (0 ≤ β i)) with ⟨j, hinf⟩ | hdual
      · exact False.elim (r_not_le hinf (hbox j))
      · rcases hdual hbox with ⟨θ, hprune⟩
        exact Or.inr (Or.inr ⟨hfull, hMpos, hUeq ▸ r_sub_le_trans Rat.le_refl (hwd θ) hprune⟩)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Sign-Split Complete Leaf Closure at Existing Pool Entry (`<= std3`):**
If `pool` already contains an entry `a < pool.len` consistent with complete leaf `ν` such that
every feasible sign choice `signs : Fin p → Bool` satisfies
`pool.pHi a - (dualObj θ + leafL0Const P ν) ≤ tol`, popping `ν` preserves
`L0TopMMinEffectPoolInv`. -/
public theorem l0_topm_min_effect_close_leaf_pool_signsplit {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} (hδ : 0 < δ_min)
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hleaf : ∀ j : Fin p, ν j ≠ .undec)
    (a : Nat) (ha : a < pool.len) (hcons_a : Consistent ν (pool.beta a))
    (hsigns : ∀ signs : Fin p → Bool,
      (∃ j : Fin p, minEffectLeafHi P ν signs δ_min j < minEffectLeafLo P ν signs δ_min j) ∨
      (∀ hbox : ∀ j : Fin p, minEffectLeafLo P ν signs δ_min j ≤ minEffectLeafHi P ν signs δ_min j,
        ∃ θ : RVec m,
          pool.pHi a - ((minEffectLeafBwenProb P ν signs δ_min hbox).dualObj θ +
            leafL0Const P ν) ≤ tol)) :
    L0TopMMinEffectPoolInv P mode δ_min M pool tol rest := by
  refine ⟨hinv.1, fun β hβ hmode hm => ?_⟩
  rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hsupp := consistent_leaf_suppEq hleaf hcons hcons_a
      rcases min_effect_signsplit_weak_duality P b hleaf δ_min hδ hβ hcons hm with
        ⟨hbox, _, hwd⟩
      rcases hsigns (fun i => decide (0 ≤ β i)) with ⟨j, hinf⟩ | hdual
      · exact False.elim (r_not_le hinf (hbox j))
      · rcases hdual hbox with ⟨θ, hgap⟩
        exact Or.inl ⟨a, ha, hsupp, r_sub_le_trans Rat.le_refl (hwd θ) hgap⟩
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Sign-Split Complete Leaf Closure (`<= std3`):**
For `0 < δ_min`, `0 < M`, and a complete leaf `ν` with a sign-feasible witness
`(signs₀, β_leaf)` in `minEffectLeafBwenProb P ν signs₀ δ_min hbox₀`, if every sign choice
`signs : Fin p → Bool` is either box-infeasible or admits a dual certificate `θ` bounding
`(minEffectLeafBwenProb P ν signs₀ δ_min hbox₀).obj β_leaf - dualObj θ ≤ tol` (or pruning
against `poolThreshold M pool = some U_M`), then inserting/updating `β_leaf` in `pool` (or
pruning) pops `ν` and preserves `L0TopMMinEffectPoolInv` (even at `tol = 0`!). -/
public theorem l0_topm_min_effect_close_leaf_signsplit {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} (hδ : 0 < δ_min)
    {M : Nat} (hM : 0 < M) {pool : TopMPool p} {tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol (ν :: rest))
    (hleaf : ∀ j : Fin p, ν j ≠ .undec)
    (signs₀ : Fin p → Bool)
    (hbox₀ : ∀ j : Fin p, minEffectLeafLo P ν signs₀ δ_min j ≤ minEffectLeafHi P ν signs₀ δ_min j)
    (β_leaf : RVec p)
    (hfeas₀ : (minEffectLeafBwenProb P ν signs₀ δ_min hbox₀).BoxFeas β_leaf)
    (hsigns : ∀ signs : Fin p → Bool,
      (∃ j : Fin p, minEffectLeafHi P ν signs δ_min j < minEffectLeafLo P ν signs δ_min j) ∨
      (∀ hbox : ∀ j : Fin p, minEffectLeafLo P ν signs δ_min j ≤ minEffectLeafHi P ν signs δ_min j,
        ∃ θ : RVec m,
          (minEffectLeafBwenProb P ν signs₀ δ_min hbox₀).obj β_leaf -
            (minEffectLeafBwenProb P ν signs δ_min hbox).dualObj θ ≤ tol ∨
          (∃ U_M : Rat, poolThreshold M pool = some U_M ∧
            U_M - ((minEffectLeafBwenProb P ν signs δ_min hbox).dualObj θ +
              leafL0Const P ν) ≤ tol))) :
    ∃ pool' : TopMPool p, L0TopMMinEffectPoolInv P mode δ_min M pool' tol rest := by
  have hcomp := (l0_min_effect_leaf_complete P ν hleaf δ_min hδ).1 signs₀ hbox₀ β_leaf hfeas₀
  rcases hcomp with ⟨hbox_p, hcons_p, hmin_p, hobj_p⟩
  let closeAt : ∀ (pool' : TopMPool p)
      (hinv' : L0TopMMinEffectPoolInv P mode δ_min M pool' tol (ν :: rest))
      (hcut_mon : ∀ U_M : Rat, poolThreshold M pool = some U_M →
        pool'.len = M ∧ 0 < M ∧ pool'.pHi (M - 1) ≤ U_M)
      (hpool_cov : (∃ a : Nat, a < pool'.len ∧ Consistent ν (pool'.beta a) ∧
          pool'.pHi a ≤ P.primalL0Obj β_leaf) ∨
        (pool'.len = M ∧ 0 < M ∧ pool'.pHi (M - 1) ≤ P.primalL0Obj β_leaf)),
      L0TopMMinEffectPoolInv P mode δ_min M pool' tol rest := by
    intro pool' hinv' hcut_mon hpool_cov
    refine ⟨hinv'.1, fun β hβ hmode hm => ?_⟩
    rcases hinv'.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
    · exact Or.inl hpool
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hrest
      · rcases min_effect_signsplit_weak_duality P b hleaf δ_min hδ hβ hcons hm with
          ⟨hbox, _, hwd⟩
        rcases hsigns (fun i => decide (0 ≤ β i)) with ⟨j, hinf⟩ | hdual
        · exact False.elim (r_not_le hinf (hbox j))
        · rcases hdual hbox with ⟨θ, hgap | ⟨U_M, hthresh, hprune⟩⟩
          · have hgap' : P.primalL0Obj β_leaf - P.primalL0Obj β ≤ tol := by
              rw [hobj_p]
              exact r_sub_le_trans Rat.le_refl (hwd θ) (by rw [r_add_sub_add_r]; exact hgap)
            rcases hpool_cov with ⟨a, ha, hcons_a, hle_a⟩ | ⟨hfull', hMpos', hle_cut⟩
            · exact Or.inl ⟨a, ha, consistent_leaf_suppEq hleaf hcons hcons_a,
                r_sub_le_trans hle_a Rat.le_refl hgap'⟩
            · exact Or.inr (Or.inr ⟨hfull', hMpos', r_sub_le_trans hle_cut Rat.le_refl hgap'⟩)
          · have ⟨hfull', hMpos', hle_last⟩ := hcut_mon U_M hthresh
            exact Or.inr (Or.inr ⟨hfull', hMpos', r_sub_le_trans hle_last (hwd θ) hprune⟩)
      · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
    · exact Or.inr (Or.inr hcut)
  by_cases hmode_p : CardFeas mode β_leaf
  · by_cases hex : ∃ a : Nat, a < pool.len ∧ suppEq β_leaf (pool.beta a)
    · rcases hex with ⟨a, ha, hsupp_a⟩
      have hcons_a : Consistent ν (pool.beta a) := by
        intro j; have h1 := hcons_p j; have hs := hsupp_a j
        exact ⟨fun hf0 => hs.mp (h1.1 hf0), fun hf1 hz => h1.2 hf1 (hs.mpr hz)⟩
      by_cases hle : P.primalL0Obj β_leaf ≤ pool.pHi a
      · let e : TopMEntry p := ⟨β_leaf, P.primalL0Obj β_leaf⟩
        have hupd := l0_topm_min_effect_update_same_supp hinv a ha e hbox_p hmode_p hmin_p
          Rat.le_refl hsupp_a hle
        have he_mem : e ∈ (poolUpdateSameSupp pool a e).entries := by
          unfold poolUpdateSameSupp; rw [insertSorted_mem]; exact Or.inl rfl
        rcases exists_getD_of_mem (poolUpdateSameSupp pool a e).entries (defaultTopMEntry p) he_mem
          with ⟨a', ha', hget⟩
        have hcons_a' : Consistent ν ((poolUpdateSameSupp pool a e).beta a') := by
          unfold TopMPool.beta; rw [hget]; exact hcons_p
        have hle_a' : (poolUpdateSameSupp pool a e).pHi a' ≤ P.primalL0Obj β_leaf := by
          unfold TopMPool.pHi; rw [hget]; exact Rat.le_refl
        refine ⟨poolUpdateSameSupp pool a e, closeAt _ hupd (fun U_M hthresh => ?_)
          (Or.inl ⟨a', ha', hcons_a', hle_a'⟩)⟩
        have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
        have hfull : pool.len = M := Nat.le_antisymm hinv.1.1.1 hge
        have ⟨hlen_u, hlast_u⟩ := poolUpdateSameSupp_last_le hinv.1.1 a ha e hle hfull hMpos
        exact ⟨hlen_u, hMpos, hUeq ▸ hlast_u⟩
      · refine ⟨pool, closeAt pool hinv (fun U_M hthresh => ?_)
          (Or.inl ⟨a, ha, hcons_a, Rat.le_of_lt (Rat.not_le.mp hle)⟩)⟩
        have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
        exact ⟨Nat.le_antisymm hinv.1.1.1 hge, hMpos, hUeq ▸ Rat.le_refl⟩
    · have hdist : ∀ a : Nat, a < pool.len → ¬ suppEq β_leaf (pool.beta a) :=
        fun a ha hs => hex ⟨a, ha, hs⟩
      by_cases hlt : pool.len < M
      · let e : TopMEntry p := ⟨β_leaf, P.primalL0Obj β_leaf⟩
        have hins := l0_topm_min_effect_insert_distinct hinv e hbox_p hmode_p hmin_p
          Rat.le_refl hdist (Or.inl hlt)
        have htake_eq : (insertSorted e pool.entries).take M = insertSorted e pool.entries := by
          apply List.take_of_length_le; rw [insertSorted_length]; exact Nat.succ_le_of_lt hlt
        have he_mem : e ∈ (poolInsertDistinct M pool e).entries := by
          unfold poolInsertDistinct; rw [htake_eq, insertSorted_mem]; exact Or.inl rfl
        rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry p) he_mem
          with ⟨a', ha', hget⟩
        have hcons_a' : Consistent ν ((poolInsertDistinct M pool e).beta a') := by
          unfold TopMPool.beta; rw [hget]; exact hcons_p
        have hle_a' : (poolInsertDistinct M pool e).pHi a' ≤ P.primalL0Obj β_leaf := by
          unfold TopMPool.pHi; rw [hget]; exact Rat.le_refl
        refine ⟨poolInsertDistinct M pool e, closeAt _ hins (fun U_M hthresh => ?_)
          (Or.inl ⟨a', ha', hcons_a', hle_a'⟩)⟩
        exact absurd hlt (Nat.not_lt.mpr (poolThreshold_eq_some_iff.mp hthresh).2.1)
      · have hfull : pool.len = M := Nat.le_antisymm hinv.1.1.1 (Nat.le_of_not_lt hlt)
        by_cases hle : P.primalL0Obj β_leaf ≤ pool.pHi (M - 1)
        · let e : TopMEntry p := ⟨β_leaf, P.primalL0Obj β_leaf⟩
          have hins := l0_topm_min_effect_insert_distinct hinv e hbox_p hmode_p hmin_p
            Rat.le_refl hdist (Or.inr ⟨hfull, hM, hle⟩)
          have hM_eq : pool.entries.length = M := hfull
          have hle_last' : e.pHi ≤ (pool.entries.getD (pool.entries.length - 1)
              (defaultTopMEntry p)).pHi := by rw [hM_eq]; exact hle
          have hexact : (insertSorted e pool.entries).take M =
              insertSorted e (pool.entries.take (M - 1)) := by
            rw [← hM_eq]; exact insertSorted_take_exact e pool.entries (hM_eq ▸ hM) hle_last'
          have he_mem : e ∈ (poolInsertDistinct M pool e).entries := by
            unfold poolInsertDistinct; rw [hexact, insertSorted_mem]; exact Or.inl rfl
          rcases exists_getD_of_mem (poolInsertDistinct M pool e).entries (defaultTopMEntry p)
            he_mem with ⟨a', ha', hget⟩
          have hcons_a' : Consistent ν ((poolInsertDistinct M pool e).beta a') := by
            unfold TopMPool.beta; rw [hget]; exact hcons_p
          have hle_a' : (poolInsertDistinct M pool e).pHi a' ≤ P.primalL0Obj β_leaf := by
            unfold TopMPool.pHi; rw [hget]; exact Rat.le_refl
          refine ⟨poolInsertDistinct M pool e, closeAt _ hins (fun U_M hthresh => ?_)
            (Or.inl ⟨a', ha', hcons_a', hle_a'⟩)⟩
          have ⟨_, _, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
          have ⟨hlen_i, hlast_i⟩ := poolInsertDistinct_last_le hinv.1.1 e hfull hM hle
          exact ⟨hlen_i, hM, hUeq ▸ hlast_i⟩
        · refine ⟨pool, closeAt pool hinv (fun U_M hthresh => ?_)
            (Or.inr ⟨hfull, hM, Rat.le_of_lt (Rat.not_le.mp hle)⟩)⟩
          have ⟨_, _, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
          exact ⟨hfull, hM, hUeq ▸ Rat.le_refl⟩
  · refine ⟨pool, hinv.1, fun β hβ hmode hm => ?_⟩
    rcases hinv.2 β hβ hmode hm with hpool | ⟨b, hb, hcons⟩ | hcut
    · exact Or.inl hpool
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hrest
      · exfalso
        have hcnt := suppEq_supportCount (consistent_leaf_suppEq hleaf hcons hcons_p)
        apply hmode_p
        cases mode with
        | atMost q => unfold CardFeas at hmode ⊢; rwa [← hcnt]
        | exact q => unfold CardFeas at hmode ⊢; rwa [← hcnt]
      · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
    · exact Or.inr (Or.inr hcut)

/-- **Connected Minimum-Effect Top-`M` Rashomon Optimality Theorem (`<= std3`):**
When `0 < δ_min` and `stack = []` under `L0TopMMinEffectPoolInv`:
1. Every pool entry satisfies `MinEffectFeas δ_min`, box feasibility, `CardFeas mode`, and distinct
   supports, with pairwise `ℓ_∞` separation `≥ δ_min` (`∀ a ≠ b, ∃ j, δ_min ≤ |β_a j - β_b j|`)
   and `ℓ₁`/`ℓ₂²` lower bounds (`‖β_a‖₁ ≥ ‖β_a‖₀ · δ_min`, `‖β_a‖₂² ≥ ‖β_a‖₀ · δ_min²`),
   eliminating `ε`-tiny dummy padding in the certified pool!
2. Every `MinEffectFeas δ_min` feasible `β` outside `pool` has `pool.len = M ∧ 0 < M` and
   `pool.pHi (M - 1) - P(β) ≤ tol ∧ P(pool.beta (M - 1)) - P(β) ≤ tol`.
3. Every `MinEffectFeas δ_min` feasible `β` matching `pool.beta a`'s support is within `tol`.
4. Completeness: if `M` distinct-support `MinEffectFeas δ_min` feasible vectors exist,
   `pool.len = M`. -/
public theorem l0_topm_min_effect_rashomon_opt {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} (hδ : 0 < δ_min) {M : Nat} {pool : TopMPool p} {tol : Rat}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol []) :
    TopMMinEffectPoolValid P mode δ_min M pool ∧
    (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
      ∃ j : Fin p, δ_min ≤ (pool.beta a j - pool.beta b j).abs) ∧
    (∀ a : Nat, a < pool.len →
      (supportCount (pool.beta a) : Rat) * δ_min ≤ l1Norm (pool.beta a) ∧
      (supportCount (pool.beta a) : Rat) * ratSq δ_min ≤ normSq (pool.beta a)) ∧
    (∀ β : RVec p, P.BoxFeas β → CardFeas mode β → MinEffectFeas δ_min β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - P.primalL0Obj β ≤ tol ∧
        P.primalL0Obj (pool.beta (M - 1)) - P.primalL0Obj β ≤ tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → MinEffectFeas δ_min β →
      suppEq β (pool.beta a) →
      pool.pHi a - P.primalL0Obj β ≤ tol ∧
        P.primalL0Obj (pool.beta a) - P.primalL0Obj β ≤ tol) ∧
    (∀ f : Fin M → RVec p,
      (∀ i : Fin M, P.BoxFeas (f i) ∧ CardFeas mode (f i) ∧ MinEffectFeas δ_min (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) →
      pool.len = M) := by
  have hnd := l0_topm_nondeg_min_effect (p := p) hδ
  refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb hne
    exact hnd.1 _ _ (hinv.1.2 a ha) (hinv.1.2 b hb) (hinv.1.1.2.2.1 a b ha hb hne)
  · intro a ha
    exact hnd.2 _ (hinv.1.2 a ha)
  · intro β hβ hmode hm hnot
    rcases hinv.2 β hβ hmode hm with ⟨a, ha, hs, _⟩ | ⟨_, hmem, _⟩ | ⟨hfull, hMpos, hcut⟩
    · exact False.elim (hnot a ha hs)
    · simp at hmem
    · have hobj := (hinv.1.1.2.1 (M - 1)
        (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)).2.2
      exact ⟨hfull, hMpos, hcut, r_sub_le_trans hobj Rat.le_refl hcut⟩
  · intro a ha β hβ hmode hm hsupp
    have hobj_a := (hinv.1.1.2.1 a ha).2.2
    rcases hinv.2 β hβ hmode hm with ⟨b, hb, hsb, hgap⟩ | ⟨_, hmem, _⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := by
        by_cases heq : a = b
        · exact heq
        · exfalso
          exact hinv.1.1.2.2.1 a b ha hb heq (suppEq_trans (suppEq_symm hsupp) hsb)
      subst hab
      exact ⟨hgap, r_sub_le_trans hobj_a Rat.le_refl hgap⟩
    · simp at hmem
    · have hsort := hinv.1.1.2.2.2 a (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ ha))
        (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)
      have hgap := r_sub_le_trans hsort Rat.le_refl hcut
      exact ⟨hgap, r_sub_le_trans hobj_a Rat.le_refl hgap⟩
  · intro f hf hdistinct
    have hle := hinv.1.1.1
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hlt : pool.len < M := Nat.lt_of_le_of_ne hle heq
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := by
        intro i
        rcases hinv.2 (f i) (hf i).1 (hf i).2.1 (hf i).2.2 with
          ⟨a, ha, hs, _⟩ | ⟨_, hmem, _⟩ | ⟨hfull, _, _⟩
        · exact ⟨⟨a, ha⟩, hs⟩
        · simp at hmem
        · exact absurd hfull heq
      let g : Fin M → Fin pool.len := fun i => Classical.choose (hmap i)
      have hg : ∀ i : Fin M, suppEq (f i) (pool.beta (g i).val) :=
        fun i => Classical.choose_spec (hmap i)
      rcases fin_pigeonhole_lt hlt g with ⟨i, j, hij, hgeq⟩
      have hfi := hg i
      have hfj := hg j
      rw [hgeq] at hfi
      exact hdistinct i j hij (suppEq_trans hfi (suppEq_symm hfj))

end

#assert_std3 suppEq_iff_suppMask
#assert_std3 suppEq_supportCount
#assert_std3 l0_topm_inv_three_clause
#assert_std3 l0_topm_init
#assert_std3 l0_topm_insert_distinct
#assert_std3 l0_topm_update_same_supp
#assert_std3 l0_topm_prune
#assert_std3 l0_topm_branch
#assert_std3 l0_topm_screen
#assert_std3 l0_topm_screen_partial
#assert_std3 l0_topm_collapse
#assert_std3 l0_topm_exact_collapse_to1
#assert_std3 l0_topm_infeasible_gt
#assert_std3 l0_topm_exact_infeasible
#assert_std3 l0_topm_close_leaf
#assert_std3 l0_topm_infeasible_zero_box
#assert_std3 l0_leaf_perturb_consistent
#assert_std3 l0_topm_close_leaf_bwen
#assert_std3 l0_topm_stack_empty_rashomon_opt
#assert_std3 l0_topm_nondeg_exact_card
#assert_std3 l0_topm_nondeg_min_effect
#assert_std3 l0_topm_min_effect_init
#assert_std3 l0_topm_min_effect_insert_distinct
#assert_std3 l0_topm_min_effect_update_same_supp
#assert_std3 l0_topm_min_effect_prune
#assert_std3 l0_topm_min_effect_branch
#assert_std3 l0_topm_min_effect_screen
#assert_std3 l0_topm_min_effect_screen_partial
#assert_std3 l0_topm_min_effect_collapse
#assert_std3 l0_topm_min_effect_exact_collapse_to1
#assert_std3 l0_topm_min_effect_infeasible_gt
#assert_std3 l0_topm_min_effect_exact_infeasible
#assert_std3 l0_topm_min_effect_infeasible_box
#assert_std3 l0_topm_min_effect_close_leaf
#assert_std3 l0_min_effect_leaf_complete
#assert_std3 l0_topm_min_effect_prune_signsplit
#assert_std3 l0_topm_min_effect_close_leaf_pool_signsplit
#assert_std3 l0_topm_min_effect_close_leaf_signsplit
#assert_std3 l0_topm_min_effect_rashomon_opt

end LeanQbe.T.Examples.NumOpt.Spec
