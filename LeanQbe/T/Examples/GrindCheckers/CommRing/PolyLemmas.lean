/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Spec

/-!
# `GrindCheckers.CommRing.PolyLemmas`: Shared Algebraic Lemmas for Profile A & Profile B Proofs

Pure ring-level lemmas (`<= std3`) used directly by `Bv64Proofs` and `IntProofs`:
* `polySlice` indexing, slicing, append, prefix, and permutation-by-index (`mapIdx`) lemmas.
* `polyDenA` / `polyDenB` combine-group step, zero-drop step, negation, addition, Cartesian
  multiplication, and binary exponentiation (`sq-and-mul`) step lemmas.
* `wordStream` / `denoteExprK` / `denoteHypsStreamK` / `skipExprsK` slicing lemmas connecting
  word arrays (`ps : List (BitVec 64)`) to kernel `denoteLhsK`/`denoteRhsK`/`denoteHypsK`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. `polySlice` & Index-Permutation Lemmas -/

theorem polySlice_zero (tmon tcoef : List (BitVec 64)) (base : Nat) :
    polySlice tmon tcoef base 0 = [] := by
  simp [polySlice]

theorem polySlice_length (tmon tcoef : List (BitVec 64)) (base len : Nat)
    (hm : base + len ≤ tmon.length) (hc : base + len ≤ tcoef.length) :
    (polySlice tmon tcoef base len).length = len := by
  simp [polySlice, List.length_zip, List.length_take, List.length_drop]; omega

theorem polySlice_getElem (tmon tcoef : List (BitVec 64)) (base len i : Nat)
    (hi : i < len) (hm : base + len ≤ tmon.length) (hc : base + len ≤ tcoef.length) :
    (polySlice tmon tcoef base len)[i]'(by rw [polySlice_length _ _ _ _ hm hc]; exact hi) =
      (tmon[base + i]'(by omega), tcoef[base + i]'(by omega)) := by
  simp [polySlice]

theorem polySlice_succ (tmon tcoef : List (BitVec 64)) (base len : Nat)
    (hm : base + len + 1 ≤ tmon.length) (hc : base + len + 1 ≤ tcoef.length) :
    polySlice tmon tcoef base (len + 1) =
      polySlice tmon tcoef base len ++
        [(tmon[base + len]'(by omega), tcoef[base + len]'(by omega))] := by
  have hm' : base + (len + 1) ≤ tmon.length := by omega
  have hc' : base + (len + 1) ≤ tcoef.length := by omega
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ hm' hc', List.length_append,
      polySlice_length _ _ _ _ (by omega) (by omega), List.length_singleton]
  · intro i hi1 hi2
    rw [polySlice_length _ _ _ _ hm' hc'] at hi1
    rw [polySlice_getElem _ _ _ _ i hi1 hm' hc']
    by_cases hlt : i < len
    · rw [List.getElem_append_left (by
          rw [polySlice_length _ _ _ _ (by omega) (by omega)];
          exact hlt),
        polySlice_getElem _ _ _ _ i hlt (by omega) (by omega)]
    · have hie : i = len := by omega
      subst hie
      rw [List.getElem_append_right (by rw [polySlice_length _ _ _ _ (by omega) (by omega)]; omega)]
      simp

theorem polySlice_split (tmon tcoef : List (BitVec 64)) (base len1 len2 : Nat)
    (hm : base + len1 + len2 ≤ tmon.length) (hc : base + len1 + len2 ≤ tcoef.length) :
    polySlice tmon tcoef base (len1 + len2) =
      polySlice tmon tcoef base len1 ++ polySlice tmon tcoef (base + len1) len2 := by
  induction len2 with
  | zero => simp [polySlice_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, polySlice_succ _ _ _ _ (by omega) (by omega),
      polySlice_succ _ _ _ _ (by omega) (by omega), ih (by omega) (by omega), List.append_assoc]
    simp [Nat.add_assoc]

theorem polySlice_prefix {tmon tmon' tcoef tcoef' : List (BitVec 64)} {top base len : Nat}
    (hmPref : tmon'.take top = tmon.take top) (hcPref : tcoef'.take top = tcoef.take top)
    (hb : base + len ≤ top)
    (hm1 : top ≤ tmon.length) (hm2 : top ≤ tmon'.length)
    (hc1 : top ≤ tcoef.length) (hc2 : top ≤ tcoef'.length) :
    polySlice tmon' tcoef' base len = polySlice tmon tcoef base len := by
  unfold polySlice
  rw [list_take_drop_prefix hmPref hb hm1 hm2, list_take_drop_prefix hcPref hb hc1 hc2]

/-- Map a list of index words `ixs` to term pairs `(tmon[base + idx], tcoef[base + idx])`. -/
def gatherTerms (tmon tcoef : List (BitVec 64)) (base : Nat) (ixs : List (BitVec 64)) :
    List (BitVec 64 × BitVec 64) :=
  ixs.map fun idx => (tmon.getD (base + idx.toNat) 0#64, tcoef.getD (base + idx.toNat) 0#64)

theorem gatherTerms_range (tmon tcoef : List (BitVec 64)) (base n : Nat)
    (hm : base + n ≤ tmon.length) (hc : base + n ≤ tcoef.length) (hn : n < 2 ^ 64) :
    gatherTerms tmon tcoef base ((List.range n).map (BitVec.ofNat 64)) =
      polySlice tmon tcoef base n := by
  apply List.ext_getElem
  · simp [gatherTerms, polySlice_length _ _ _ _ hm hc]
  · intro i hi1 hi2
    simp only [gatherTerms, List.length_map, List.length_range] at hi1
    simp only [gatherTerms, List.getElem_map, List.getElem_range]
    rw [polySlice_getElem _ _ _ _ i hi1 hm hc,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : base + i < tmon.length),
      List.getElem?_eq_getElem (by omega : base + i < tcoef.length)]

theorem gatherTerms_perm (tmon tcoef : List (BitVec 64)) (base : Nat)
    {a b : List (BitVec 64)} (hp : a.Perm b) :
    (gatherTerms tmon tcoef base a).Perm (gatherTerms tmon tcoef base b) :=
  hp.map _

/-! ## 2. Binary Exponentiation Step Lemmas -/

theorem pow_sq_mul_step {α : Type} [CommSemiring α] (res cur : α) (e : Nat) :
    (if e % 2 = 1 then res * cur else res) * (cur * cur) ^ (e / 2) = res * cur ^ e := by
  have he : e = 2 * (e / 2) + e % 2 := by omega
  have hsq : (cur * cur) ^ (e / 2) = cur ^ (2 * (e / 2)) := by
    induction (e / 2) with
    | zero => simp [Semiring.pow_zero]
    | succ k ih =>
      rw [Semiring.pow_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Semiring.pow_succ, Semiring.pow_succ, Semiring.mul_assoc]
  rw [hsq]
  by_cases hodd : e % 2 = 1
  · simp only [hodd, ↓reduceIte]
    rw [Semiring.mul_assoc, CommSemiring.mul_comm cur, ← Semiring.pow_succ]
    congr 1; congr 1; omega
  · simp only [hodd, ↓reduceIte]
    congr 1; congr 1; omega

/-! ## 3. Profile A (`BitVec 64`) Algebraic Step Lemmas -/

theorem polyDenA_mul_term (ctx : Context (BitVec 64)) (pool : List (BitVec 64))
    (ma ca : BitVec 64) (bs prod : List (BitVec 64 × BitVec 64))
    (hlen : prod.length = bs.length)
    (hmatch : ∀ j (hj : j < bs.length),
      (prod[j]'(by omega)).2 = ca * (bs[j]'hj).2 ∧
      monWordsDen ctx (monSlice pool (prod[j]'(by omega)).1.toNat) =
        monWordsDen ctx (monSlice pool ma.toNat) *
          monWordsDen ctx (monSlice pool (bs[j]'hj).1.toNat)) :
    polyDenA ctx pool prod =
      (ca * monWordsDen ctx (monSlice pool ma.toNat)) * polyDenA ctx pool bs := by
  induction bs generalizing prod with
  | nil =>
    cases prod with
    | nil => simp [polyDenA]
    | cons _ _ => simp at hlen
  | cons b bt ih =>
    cases prod with
    | nil => simp at hlen
    | cons p pt =>
      have h0 := hmatch 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      have htail := ih pt (by simp at hlen; omega) fun j hj => by
        exact hmatch (j + 1) (by simp; omega)
      simp only [polyDenA]
      rw [htail, h0.1, h0.2]
      rw [Semiring.left_distrib]
      congr 1
      rw [Semiring.mul_assoc, Semiring.mul_assoc]
      congr 1
      rw [← Semiring.mul_assoc b.2, CommSemiring.mul_comm b.2, Semiring.mul_assoc]

/-! ## 4. Profile B (`[CommRing α]`) Algebraic Step Lemmas -/

theorem polyDenB_neg_map {α : Type} [CommRing α] (ctx : Context α)
    (pool bnPool : List (BitVec 64))
    (a b : List (BitVec 64 × BitVec 64))
    (hlen : b.length = a.length)
    (hmatch : ∀ j (hj : j < a.length),
      (b[j]'(by omega)).1 = (a[j]'hj).1 ∧
      coefVal bnPool (b[j]'(by omega)).2 = - coefVal bnPool (a[j]'hj).2) :
    polyDenB ctx pool bnPool b = - polyDenB ctx pool bnPool a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [polyDenB, AddCommGroup.neg_zero]
    | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases b with
    | nil => simp at hlen
    | cons y yt =>
      have h0 := hmatch 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      have htail := ih yt (by simp at hlen; omega) fun j hj => by
        exact hmatch (j + 1) (by simp; omega)
      simp only [polyDenB, h0.1, h0.2, htail, IntModule.neg_zsmul, AddCommGroup.neg_add]

/-! ## 5. Multi-Expression Stream Slicing Lemmas (`probBA` ↔ `wordStream`) -/

theorem probBody_wordStream (ps : List (BitVec 64)) :
    probBody (wordStream ps) = wordStream (ps.drop 2) := by
  have h := skip64_wordStream ps 2
  simpa [probBody, skip64] using h

theorem skipOneExprK_wordStream (ps : List (BitVec 64)) (pos : Nat) (hpos : pos < ps.length) :
    skipOneExprK (wordStream (ps.drop pos)) =
      wordStream (ps.drop (pos + 1 + (ps[pos]'hpos).toNat)) := by
  have hcons : ps.drop pos = ps[pos]'hpos :: ps.drop (pos + 1) := List.drop_eq_getElem_cons hpos
  unfold skipOneExprK
  rw [hcons, low64_wordStream_cons, skip64_wordStream]
  rw [← hcons, List.drop_drop]
  congr 2
  change pos + ((ps[pos]'hpos).toNat + 1) = pos + 1 + (ps[pos]'hpos).toNat
  omega

theorem denoteHeadExprK_wordStream {α : Type} [Ring α] (ctx : Context α)
    (ps : List (BitVec 64)) (pos : Nat) (hpos : pos < ps.length) :
    denoteHeadExprK ctx (wordStream (ps.drop pos)) =
      denoteExprK ctx (ps[pos]'hpos).toNat (wordStream (ps.drop (pos + 1))) := by
  have hcons : ps.drop pos = ps[pos]'hpos :: ps.drop (pos + 1) := List.drop_eq_getElem_cons hpos
  unfold denoteHeadExprK
  rw [hcons, low64_wordStream_cons, next64_wordStream_cons]

theorem rpnLoopK_take {α : Type} [Ring α] (ctx : Context α) (len : Nat)
    (cs : List (BitVec 64)) (hlen : len ≤ cs.length) (stk : List α) :
    rpnLoopK ctx len (wordStream (cs.take len)) stk = rpnLoopK ctx len (wordStream cs) stk := by
  induction len generalizing cs stk with
  | zero => rfl
  | succ k ih =>
    cases cs with
    | nil => simp at hlen
    | cons w t =>
      simp only [List.take_succ_cons]
      change rpnLoopK ctx k (next64 (wordStream (w :: t.take k)))
          (rpnStepK ctx (low64 (wordStream (w :: t.take k))) stk) =
        rpnLoopK ctx k (next64 (wordStream (w :: t)))
          (rpnStepK ctx (low64 (wordStream (w :: t))) stk)
      rw [low64_wordStream_cons, low64_wordStream_cons,
        next64_wordStream_cons, next64_wordStream_cons]
      exact ih t (by simp at hlen; omega) _

end LeanQbe.T.Examples.GrindCheckers.CommRing
