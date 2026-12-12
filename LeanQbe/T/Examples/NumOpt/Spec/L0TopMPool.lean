/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0CardDuality
import Init.Grind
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
4. **Non-Degeneracy Guarantees (`l0_topm_nondeg_exact_card`, `l0_topm_nondeg_min_effect`)**:
   Prevents `(q - 1)`-sparse or `ε`-tiny dummy coordinates from padding the Top-`M` pool.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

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
    omega
  · simp only [h, ↓reduceIte, Option.some.injEq]
    constructor
    · intro heq; exact ⟨by omega, by omega, heq.symm⟩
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
      exact List.mem_cons_of_mem a (ih (by omega))

private theorem exists_getD_of_mem {α : Type} (l : List α) (d : α) {x : α} (hx : x ∈ l) :
    ∃ i : Nat, i < l.length ∧ l.getD i d = x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact ⟨0, by simp, rfl⟩
    · rcases ih ht with ⟨k, hk, heq⟩
      exact ⟨k + 1, by simp; omega, heq⟩

private theorem getD_take_of_lt {α : Type} (l : List α) (d : α) {n i : Nat} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  induction l generalizing n i with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ k => exact ih (by omega)

private theorem pairwise_iff_getD {α : Type} (R : α → α → Prop) (l : List α) (d : α) :
    l.Pairwise R ↔ ∀ a b : Nat, a < b → b < l.length → R (l.getD a d) (l.getD b d) := by
  induction l with
  | nil =>
    simp
  | cons x xs ih =>
    rw [List.pairwise_cons, ih]
    constructor
    · intro ⟨hx, hxs⟩ a b hab hb
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [List.length_cons] at hb
          exact hx (xs.getD b' d) (getD_mem_of_lt xs d (by omega))
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [List.length_cons] at hb
          exact hxs a' b' (by omega) (by omega)
    · intro h
      refine ⟨fun y hy => ?_, fun a b hab hb => h (a + 1) (b + 1) (by omega) (by simp; omega)⟩
      rcases exists_getD_of_mem xs d hy with ⟨k, hk, rfl⟩
      exact h 0 (k + 1) (Nat.zero_lt_succ k) (by simp; omega)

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
    · simp only [List.mem_cons, ih]
      grind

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
      · have := hc.1 z hys; grind
    · simp only [hle, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hc.2⟩
      rw [insertSorted_mem] at hz
      rcases hz with rfl | hys
      · grind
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
    | succ k =>
      simp only [List.length_cons] at h
      have hk := ih k (by omega)
      simp only [removeAt, List.length_cons]; omega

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
      | succ a' =>
        simp only [List.length_cons] at ha
        exact getD_mem_of_lt xs d (by omega)
    | succ k =>
      cases a with
      | zero => exact List.mem_cons_self
      | succ a' =>
        simp only [List.length_cons] at ha
        exact List.mem_cons_of_mem x (ih (by omega) (by omega))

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
        have hmem := getD_mem_of_lt t (defaultTopMEntry p) (by omega : k < t.length)
        exact hc.1 _ hmem (suppEq_trans (suppEq_symm hEq) hsame)
      · exact ih hc.2 (by omega) hsame x ht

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
    refine ⟨hlen, fun e he => ?_, fun a b hab hb => hdist a b (by omega) hb (by omega),
      fun a b hab hb => hsort a b (by omega) hb⟩
    rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) he with ⟨a, ha, rfl⟩
    exact hfeas a ha
  · intro ⟨hlen, hfeas, hdist, hsort⟩
    refine ⟨hlen, fun a ha => hfeas _ (getD_mem_of_lt pool.entries _ ha),
      fun a b ha hb hne => ?_, fun a b hab hb => ?_⟩
    · by_cases hlt : a < b
      · exact hdist a b hlt hb
      · intro heq
        exact hdist b a (by omega) ha (suppEq_symm heq)
    · by_cases heq : a = b
      · subst heq; exact Rat.le_refl
      · exact hsort a b (by omega) hb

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
    L0TopMPoolInv P mode M (poolInsertDistinct M pool e) tol stack := by
  have hv := (topMPoolValid_iff_pairwise P mode M pool).mp hinv.1
  rcases hv with ⟨hlen, hfeas_all, hpw_dist, hpw_sort⟩
  have hne_all : ∀ x ∈ pool.entries, ¬ suppEq e.beta x.beta := by
    intro x hx
    rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) hx with ⟨a, ha, rfl⟩
    exact hdist a ha
  have hins_sort := insertSorted_sorted e pool.entries hpw_sort
  have hins_dist := insertSorted_distinct e pool.entries hpw_dist hne_all
  have hv_new : TopMPoolValid P mode M (poolInsertDistinct M pool e) := by
    rw [topMPoolValid_iff_pairwise]
    refine ⟨?_, fun x hx => ?_, pairwise_take hins_dist M, pairwise_take hins_sort M⟩
    · unfold poolInsertDistinct TopMPool.len
      exact List.length_take_le M _
    · have hmem := List.mem_of_mem_take hx
      rw [insertSorted_mem] at hmem
      rcases hmem with rfl | hold
      · exact ⟨he_feas, he_card, he_obj⟩
      · exact hfeas_all x hold
  refine ⟨hv_new, fun β hβ hmode => ?_⟩
  rcases hfit with hlt | ⟨hfull, hMpos, hle_last⟩
  · -- Pool was not full: `.take M` keeps EVERY inserted & existing entry!
    have htake_eq : (insertSorted e pool.entries).take M = insertSorted e pool.entries := by
      apply List.take_of_length_le
      rw [insertSorted_length]; unfold TopMPool.len at hlt; omega
    rcases hinv.2 β hβ hmode with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨hfull', _, _⟩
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
    · omega
  · -- Pool was full (`pool.len = M`, `0 < M`, `e.pHi ≤ pool.pHi (M - 1)`):
    -- By `insertSorted_take_exact`, ONLY index `M - 1` is evicted and last `pHi` cannot rise.
    have hM_eq : pool.entries.length = M := hfull
    have hpos_len : 0 < pool.entries.length := by omega
    have hle_last' : e.pHi ≤ (pool.entries.getD (pool.entries.length - 1)
        (defaultTopMEntry p)).pHi := by
      rw [hM_eq]; exact hle_last
    have hexact : (insertSorted e pool.entries).take M =
        insertSorted e (pool.entries.take (M - 1)) := by
      rw [← hM_eq]; exact insertSorted_take_exact e pool.entries hpos_len hle_last'
    have hnew_len : (poolInsertDistinct M pool e).len = M := by
      unfold poolInsertDistinct TopMPool.len
      rw [hexact, insertSorted_length, List.length_take]
      omega
    have hnew_last_le : (poolInsertDistinct M pool e).pHi (M - 1) ≤ pool.pHi (M - 1) := by
      let lastE := (poolInsertDistinct M pool e).entries.getD (M - 1) (defaultTopMEntry p)
      have hmem : lastE ∈ insertSorted e (pool.entries.take (M - 1)) := by
        have hm := getD_mem_of_lt (poolInsertDistinct M pool e).entries (defaultTopMEntry p)
          (i := M - 1)
          (by rw [show (poolInsertDistinct M pool e).entries.length = M from hnew_len]; omega)
        change lastE ∈ (insertSorted e pool.entries).take M at hm
        rwa [hexact] at hm
      rw [insertSorted_mem] at hmem
      change lastE.pHi ≤ pool.pHi (M - 1)
      rcases hmem with heq | htake
      · rw [heq]; exact hle_last
      · rcases exists_getD_of_mem (pool.entries.take (M - 1)) (defaultTopMEntry p) htake
          with ⟨k, hk, hkeq⟩
        rw [List.length_take] at hk
        have hklt : k < M - 1 := by omega
        rw [getD_take_of_lt pool.entries (defaultTopMEntry p) hklt] at hkeq
        rw [← hkeq]
        exact hinv.1.2.2.2 k (M - 1) (by omega) (by omega)
    rcases hinv.2 β hβ hmode with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨_, _, hcut⟩
    · by_cases hlast : a = M - 1
      · -- Evicted entry `a = M - 1` moves directly into Clause 3!
        subst hlast
        exact Or.inr (Or.inr ⟨hnew_len, hMpos, by grind⟩)
      · -- Non-evicted entry `a < M - 1` remains in `poolInsertDistinct`!
        have halt : a < M - 1 := by omega
        have hmem_take : pool.entries.getD a (defaultTopMEntry p) ∈ pool.entries.take (M - 1) := by
          rw [← getD_take_of_lt pool.entries (defaultTopMEntry p) halt]
          apply getD_mem_of_lt
          rw [List.length_take]; omega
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
    · exact Or.inr (Or.inr ⟨hnew_len, hMpos, by grind⟩)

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
    L0TopMPoolInv P mode M (poolUpdateSameSupp pool idx e) tol stack := by
  have hv := (topMPoolValid_iff_pairwise P mode M pool).mp hinv.1
  rcases hv with ⟨hlen, hfeas_all, hpw_dist, hpw_sort⟩
  have hlen_upd : (poolUpdateSameSupp pool idx e).len = pool.len := by
    unfold poolUpdateSameSupp TopMPool.len
    rw [insertSorted_length]
    have hr := removeAt_length idx pool.entries hidx
    omega
  have hrem_sort := removeAt_pairwise idx hpw_sort
  have hrem_dist := removeAt_pairwise idx hpw_dist
  have hrem_not := removeAt_not_suppEq pool.entries hpw_dist hidx hsame
  have hv_new : TopMPoolValid P mode M (poolUpdateSameSupp pool idx e) := by
    rw [topMPoolValid_iff_pairwise]
    refine ⟨by omega, fun x hx => ?_,
      insertSorted_distinct e _ hrem_dist hrem_not,
      insertSorted_sorted e _ hrem_sort⟩
    unfold poolUpdateSameSupp at hx
    rw [insertSorted_mem] at hx
    rcases hx with rfl | hrem
    · exact ⟨he_feas, he_card, he_obj⟩
    · exact hfeas_all x (removeAt_mem_subset hrem)
  refine ⟨hv_new, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with ⟨a, ha, hsupp, hgap⟩ | hopen | ⟨hfull, hMpos, hcut⟩
  · by_cases haeq : a = idx
    · subst haeq
      have he_mem : e ∈ (poolUpdateSameSupp pool a e).entries := by
        unfold poolUpdateSameSupp; rw [insertSorted_mem]; exact Or.inl rfl
      rcases exists_getD_of_mem (poolUpdateSameSupp pool a e).entries (defaultTopMEntry p) he_mem
        with ⟨a', ha', hget⟩
      refine Or.inl ⟨a', ha', ?_, ?_⟩
      · unfold TopMPool.beta; rw [hget]; exact suppEq_trans hsupp (suppEq_symm hsame)
      · unfold TopMPool.pHi; rw [hget]; grind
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
  · -- Clause 3: every element in `poolUpdateSameSupp` has `pHi ≤ pool.pHi (M - 1)`.
    have hlast_le : (poolUpdateSameSupp pool idx e).pHi (M - 1) ≤ pool.pHi (M - 1) := by
      let lastE := (poolUpdateSameSupp pool idx e).entries.getD (M - 1) (defaultTopMEntry p)
      have hmem : lastE ∈ insertSorted e (removeAt idx pool.entries) :=
        getD_mem_of_lt (poolUpdateSameSupp pool idx e).entries (defaultTopMEntry p)
          (i := M - 1)
          (by change M - 1 < (poolUpdateSameSupp pool idx e).len; omega)
      rw [insertSorted_mem] at hmem
      change lastE.pHi ≤ pool.pHi (M - 1)
      have hlenM : pool.entries.length = M := hfull
      rcases hmem with heq | hrem
      · rw [heq]
        have hidx_le := hinv.1.2.2.2 idx (M - 1) (by omega) (by omega)
        grind
      · rcases exists_getD_of_mem pool.entries (defaultTopMEntry p) (removeAt_mem_subset hrem)
          with ⟨k, hk, hkeq⟩
        rw [← hkeq]
        exact hinv.1.2.2.2 k (M - 1) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, hMpos, by grind⟩)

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
  have hfull : pool.len = M := by have := hinv.1.1; omega
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hw := P.l0_card_mu_weak_duality hβ hcons (cardFeas_le_cap hmode) θ hμ
      exact Or.inr (Or.inr ⟨hfull, hMpos, by grind⟩)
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
  have hfull : pool.len = M := by have := hinv.1.1; omega
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · exact Or.inr (Or.inl ⟨P.cardScreenAssign b θ μ G, by simp,
          P.l0_card_screen_simultaneous_sound hβ hcons (cardFeas_le_cap hmode) hμ hU hG⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos, by grind⟩)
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
  have hfull : pool.len = M := by have := hinv.1.1; omega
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
      · exact Or.inr (Or.inr ⟨hfull, hMpos, by grind⟩)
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
popping `ν` from `stack` preserves `L0TopMPoolInv`! -/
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
      exact Or.inl ⟨a, ha, hsupp, by grind⟩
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
      · have hM2 : k < M - 1 := by omega
        let skip : Fin (M - 1) → Fin M := fun t =>
          if ht : t.val < i0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
        have hskip_ne : ∀ t : Fin (M - 1), skip t ≠ i0 := by
          intro t heq
          dsimp only [skip] at heq
          split at heq
          · have hval := congrArg Fin.val heq; dsimp only at hval; omega
          · have hval := congrArg Fin.val heq; dsimp only at hval; omega
        have hskip_inj : ∀ t₁ t₂ : Fin (M - 1), skip t₁ = skip t₂ → t₁ = t₂ := by
          intro t₁ t₂ heq
          dsimp only [skip] at heq
          by_cases h1 : t₁.val < i0.val <;> by_cases h2 : t₂.val < i0.val <;>
            simp only [h1, h2, ↓reduceDIte] at heq
          · have hval := congrArg Fin.val heq; dsimp only at hval; exact Fin.ext hval
          · have hval := congrArg Fin.val heq; dsimp only at hval; omega
          · have hval := congrArg Fin.val heq; dsimp only at hval; omega
          · have hval := congrArg Fin.val heq; dsimp only at hval; exact Fin.ext (by omega)
        let g' : Fin (M - 1) → Fin k := fun t =>
          ⟨(g (skip t)).val, by
            have hlt' := (g (skip t)).isLt
            have hne' : (g (skip t)).val ≠ k := fun h => hex2 ⟨skip t, hskip_ne t, h⟩
            omega⟩
        rcases ih hM2 g' with ⟨t₁, t₂, htne, hgeq⟩
        refine ⟨skip t₁, skip t₂, fun h => htne (hskip_inj t₁ t₂ h), ?_⟩
        have hval := congrArg Fin.val hgeq
        exact Fin.ext hval
    · let g' : Fin M → Fin k := fun i =>
        ⟨(g i).val, by
          have hlt' := (g i).isLt
          have hne' : (g i).val ≠ k := fun h => hex ⟨i, h⟩
          omega⟩
      rcases ih (by omega : k < M) g' with ⟨i, j, hij, hgeq⟩
      have hval := congrArg Fin.val hgeq
      exact ⟨i, j, hij, Fin.ext hval⟩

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
    · have hobj := (hinv.1.2.1 (M - 1) (by omega)).2.2
      exact ⟨hfull, hMpos, hcut, by grind⟩
  · intro a ha β hβ hmode hsupp
    have hobj_a := (hinv.1.2.1 a ha).2.2
    rcases hinv.2 β hβ hmode with ⟨b, hb, hsb, hgap⟩ | ⟨_, hmem, _⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := by
        by_cases heq : a = b
        · exact heq
        · exfalso
          exact hinv.1.2.2.1 a b ha hb heq (suppEq_trans (suppEq_symm hsupp) hsb)
      subst hab
      exact ⟨hgap, by grind⟩
    · simp at hmem
    · have hsort := hinv.1.2.2.2 a (M - 1) (by omega) (by omega)
      exact ⟨by grind, by grind⟩
  · intro f hf hdistinct
    have hle := hinv.1.1
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hlt : pool.len < M := by omega
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := by
        intro i
        rcases hinv.2 (f i) (hf i).1 (hf i).2 with
          ⟨a, ha, hs, _⟩ | ⟨_, hmem, _⟩ | ⟨hfull, _, _⟩
        · exact ⟨⟨a, ha⟩, hs⟩
        · simp at hmem
        · omega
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
   subset of the other — a `(q - 1)`-sparse solution can never dummy-pad by adding coordinates!).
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
      omega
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
  refine ⟨fun a ha => (hv.2.1 a ha).2.1, fun γ hlt hc => by unfold CardFeas at hc; omega, ?_, ?_⟩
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
      omega
    have hall := (finCount_eq_zero_iff _).mp hdiff0
    intro j
    refine ⟨fun hf0 => h0s j hf0, fun hf1 hbz => ?_⟩
    have hj := hall j
    simp [hf1, hbz] at hj

/-- **Non-Degeneracy Lemma 2 — Minimum Effect Size (`∀ j, β j = 0 ∨ δ_min ≤ |β j|`, `<= std3`):**
For `0 < δ_min`:
1. Any two distinct-support `MinEffectFeas δ_min` vectors are separated in `ℓ_∞` by at least
   `δ_min` (`∃ j, δ_min ≤ |β₁ j - β₂ j|`), so no `(q - 1)`-sparse solution can be `ε`-perturbed
   to dummy-pad the pool!
2. Every `MinEffectFeas δ_min` vector satisfies `‖β‖₁ ≥ ‖β‖₀ · δ_min` and
   `‖β‖₂² ≥ ‖β‖₀ · δ_min²`. -/
public theorem l0_topm_nondeg_min_effect {p : Nat} {δ_min : Rat} (hδ : 0 ≤ δ_min) :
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
      · rw [h1]
        have heq : ((0 : Rat) - β₂ j).abs = (β₂ j).abs := by
          have : (0 : Rat) - β₂ j = -(β₂ j) := by grind
          rw [this, rat_abs_neg]
        rw [heq]; exact h2ge
    · have h2 : β₂ j = 0 := by
        by_cases hz : β₂ j = 0
        · exact hz
        · exact False.elim (hj ⟨fun h => absurd h h1, fun h => absurd h hz⟩)
      rcases hm1 j with h1z | h1ge
      · exact absurd h1z h1
      · rw [h2]
        have heq : β₁ j - (0 : Rat) = β₁ j := by grind
        rw [heq]; exact h1ge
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
            rw [rat_abs_eq]; simp [hδ]; exact hge
          exact rat_sq_le_sq_of_abs_le habs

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
#assert_std3 l0_topm_stack_empty_rashomon_opt
#assert_std3 l0_topm_nondeg_exact_card
#assert_std3 l0_topm_nondeg_min_effect

end LeanQbe.T.Examples.NumOpt.Spec
