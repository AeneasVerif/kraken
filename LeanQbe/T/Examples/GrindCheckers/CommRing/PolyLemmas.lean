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

/-! ## 6. Compact `BitVec 64` Pointer & Arithmetic Lemmas (Zero `bv_omega`) -/

theorem bv64_ptr_add_k_unit (w u : BitVec 64) (c k : Nat) :
    w + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 k * u * 8#64 =
      w + BitVec.ofNat 64 (8 * (c + k * u.toNat)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show 8 % 2 ^ 64 = 8 from rfl, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mod_mul_mod,
    ← Nat.mul_assoc, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_add, Nat.mul_comm (k * u.toNat) 8]

theorem bv64_ptr_add_unit (w u : BitVec 64) (c : Nat) :
    w + BitVec.ofNat 64 (8 * c) + u * 8#64 = w + BitVec.ofNat 64 (8 * (c + u.toNat)) := by
  have h := bv64_ptr_add_k_unit w u c 1
  rwa [show (BitVec.ofNat 64 1 : BitVec 64) * u = u from BitVec.one_mul u, Nat.one_mul] at h

theorem bv64_ptr_add_mul8 (p b : BitVec 64) :
    p + BitVec.ofNat 64 (8 * b.toNat) = p + b * 8#64 := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mul_comm]

theorem bv64_add3_toNat (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hab, Nat.mod_eq_of_lt h]

theorem bv64_add_ofNat_toNat (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hk, Nat.mod_eq_of_lt h]

theorem bv64_sub_ofNat_toNat (a : BitVec 64) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk a.isLt
  have hkEq : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hkEq]; exact hk)), hkEq]

theorem bv64_slot_idx_fast (c k : Nat) (sp : BitVec 64) (hc : c < 2000)
    (hk : k ≤ sp.toNat) (hsp : sp.toNat ≤ 64) :
    ((BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8#64).toNat / 8 = c + (sp.toNat - k) := by
  have hcs : c + sp.toNat < 2064 := Nat.add_lt_add_of_lt_of_le hc hsp
  have h1 : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcs (by decide))]
  have h2 : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat = c + (sp.toNat - k) := by
    rw [bv64_sub_ofNat_toNat _ k (by rw [h1]; exact Nat.le_trans hk (Nat.le_add_left _ c)),
      h1, Nat.add_sub_assoc hk]
  have hlt : (c + (sp.toNat - k)) * 8 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) c) hcs) (by decide)) (by decide)
  rw [BitVec.toNat_mul, h2, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (by decide)]

theorem bv64_add_self_toNat (a : BitVec 64) (h : a.toNat < 2 ^ 63) :
    (a + a).toNat = a.toNat + a.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem bv64_eq_toNat_of_not_lt {a b : BitVec 64} (hle : a.toNat ≤ b.toNat) (hnlt : ¬ a < b) :
    a.toNat = b.toNat :=
  Nat.le_antisymm hle (Nat.not_lt.mp fun h => hnlt (BitVec.lt_def.mpr h))

theorem bv64_eq_of_not_lt_not_gt {a b : BitVec 64} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b :=
  BitVec.eq_of_toNat_eq (Nat.le_antisymm
    (Nat.not_lt.mp fun h => h2 (BitVec.lt_def.mpr h))
    (Nat.not_lt.mp fun h => h1 (BitVec.lt_def.mpr h)))

theorem bv64_lt_of_lt {a b : BitVec 64} (h : a < b) : a.toNat < b.toNat :=
  BitVec.lt_def.mp h

theorem bv64_toNat_eq_zero_of_eq {a : BitVec 64} (h : a = 0#64) : a.toNat = 0 := by
  rw [h]; rfl

theorem bv64_dec_measure {a b : BitVec 64} (hlt : a.toNat < b.toNat) :
    b.toNat - (a + 1#64).toNat < b.toNat - a.toNat := by
  have hb := b.isLt
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_dec_measure_left {a la b lb : BitVec 64} (hlt : a.toNat < la.toNat) :
    (la.toNat - (a + 1#64).toNat) + (lb.toNat - b.toNat) <
      (la.toNat - a.toNat) + (lb.toNat - b.toNat) :=
  Nat.add_lt_add_right (bv64_dec_measure hlt) _

theorem bv64_dec_measure_right {a la b lb : BitVec 64} (hlt : b.toNat < lb.toNat) :
    (la.toNat - a.toNat) + (lb.toNat - (b + 1#64).toNat) <
      (la.toNat - a.toNat) + (lb.toNat - b.toNat) :=
  Nat.add_lt_add_left (bv64_dec_measure hlt) _

theorem bv64_dec_measure_both {a la b lb : BitVec 64}
    (hla : a.toNat < la.toNat) (hlb : b.toNat < lb.toNat) :
    (la.toNat - (a + 1#64).toNat) + (lb.toNat - (b + 1#64).toNat) <
      (la.toNat - a.toNat) + (lb.toNat - b.toNat) :=
  Nat.add_lt_add (bv64_dec_measure hla) (bv64_dec_measure hlb)

theorem bv64_band_ideal_eq1 {a b : BitVec 64}
    (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) :
    (a &&& b = 0#64 ∨ a &&& b = 1#64) ∧ (a &&& b = 1#64 ↔ a = 1#64 ∧ b = 1#64) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem bv64_bor_ideal_eq1 {a b : BitVec 64}
    (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) :
    (a ||| b = 0#64 ∨ a ||| b = 1#64) ∧ (a ||| b = 1#64 ↔ a = 1#64 ∨ b = 1#64) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-! ## 7. Shared List Prefix, Permutation, Copy, & `polySlice` Helpers -/

theorem take_prefix_trans {α : Type} {l1 l2 l3 : List α} {a b : Nat}
    (hab : a ≤ b) (h1 : l2.take a = l1.take a) (h2 : l3.take b = l2.take b) :
    l3.take a = l1.take a := by
  have h := congrArg (List.take a) h2
  rw [List.take_take, List.take_take, Nat.min_eq_left hab] at h
  exact h.trans h1

theorem getElem_of_take_eq {l1 l2 : List (BitVec 64)} {n i j : Nat}
    (hpref : l1.take n = l2.take n) (hij : i = j) (hj : j < n)
    (hl1 : i < l1.length) (hl2 : j < l2.length) :
    l1[i]'hl1 = l2.getD j 0#64 := by
  subst hij
  have h1 : (l1.take n)[i]'(by simp [List.length_take]; omega) =
      (l2.take n)[i]'(by simp [List.length_take]; omega) := by congr 1
  simp only [List.getElem_take] at h1
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl2, Option.getD_some]

theorem getElem_of_take_eq_getElem {l1 l2 : List (BitVec 64)} {n i j : Nat}
    (hpref : l1.take n = l2.take n) (hij : i = j) (hj : j < n)
    (hl1 : i < l1.length) (hl2 : j < l2.length) :
    l1[i]'hl1 = l2[j]'hl2 := by
  subst hij
  have h1 : (l1.take n)[i]'(by simp [List.length_take]; omega) =
      (l2.take n)[i]'(by simp [List.length_take]; omega) := by congr 1
  simpa only [List.getElem_take] using h1

theorem getD_of_drop_take_eq {l1 l2 : List (BitVec 64)} {base k u : Nat}
    (heq : (l1.drop base).take k = l2.take k) (hu : u < k)
    (h1 : base + u < l1.length) (h2 : u < l2.length) :
    l1.getD (base + u) 0#64 = l2.getD u 0#64 := by
  have he : ((l1.drop base).take k)[u]'(by simp [List.length_take, List.length_drop]; omega) =
      (l2.take k)[u]'(by simp [List.length_take]; omega) := by congr 1
  simp only [List.getElem_take, List.getElem_drop] at he
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some, he]

theorem gatherTerms_drop_cons (tmon tcoef ixs : List (BitVec 64))
    (base n j : Nat) (hj : j < n) (hn : n ≤ ixs.length) :
    gatherTerms tmon tcoef base ((ixs.take n).drop j) =
      (tmon.getD (base + (ixs[j]'(by omega)).toNat) 0#64,
       tcoef.getD (base + (ixs[j]'(by omega)).toNat) 0#64) ::
      gatherTerms tmon tcoef base ((ixs.take n).drop (j + 1)) := by
  have hcons : (ixs.take n).drop j = ixs[j]'(by omega) :: (ixs.take n).drop (j + 1) := by
    apply List.ext_getElem
    · simp [List.length_drop, List.length_take]; omega
    · intro k hk1 _
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getElem_drop, List.getElem_take, List.getElem_cons_succ]; congr 1; omega
  unfold gatherTerms; rw [hcons, List.map_cons]

theorem perm_range_getD_lt {ixs : List (BitVec 64)} {n : Nat}
    (hn : n ≤ ixs.length) (hfit : n < 2 ^ 64)
    (hp : (ixs.take n).Perm ((List.range n).map (BitVec.ofNat 64)))
    (k : Nat) (hk : k < n) : (ixs.getD k 0#64).toNat < n := by
  have hmem : ixs[k]'(by omega) ∈ ixs.take n := by
    have h1 : (ixs.take n)[k]'(by simp [List.length_take]; omega) = ixs[k]'(by omega) := by simp
    rw [← h1]; exact List.getElem_mem _
  have hmemR := hp.subset hmem
  rw [List.mem_map] at hmemR
  rcases hmemR with ⟨r, hr, hrEq⟩
  rw [List.mem_range] at hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hrEq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hr

theorem copy_step_slice (dst src : List (BitVec 64)) (base t : Nat)
    (hbt : base + t < dst.length) (ht : t < src.length)
    (hprev : (dst.drop base).take t = src.take t) :
    ((dst.set (base + t) (src[t]'ht)).drop base).take (t + 1) = src.take (t + 1) := by
  rw [List.take_succ_eq_append_getElem ht, ← hprev]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro u hu1 _
    have huk : u < t + 1 := by
      have : u < min (t + 1) (dst.length - base) := by
        simpa [List.length_take, List.length_drop, List.length_set] using hu1
      omega
    have hlen : ((dst.drop base).take t).length = t := by
      simp [List.length_take, List.length_drop]; omega
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hlt : u < t
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by rw [hlen]; exact hlt)]
      simp
    · have hue : u = t := by omega
      subst hue
      rw [List.getElem_set_self (by simp; omega), List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

theorem polySlice_eq_of_getD {tm1 tc1 tm2 tc2 : List (BitVec 64)} {b1 b2 len : Nat}
    (hb1m : b1 + len ≤ tm1.length) (hb1c : b1 + len ≤ tc1.length)
    (hb2m : b2 + len ≤ tm2.length) (hb2c : b2 + len ≤ tc2.length)
    (hm : ∀ u < len, tm1.getD (b1 + u) 0#64 = tm2.getD (b2 + u) 0#64)
    (hc : ∀ u < len, tc1.getD (b1 + u) 0#64 = tc2.getD (b2 + u) 0#64) :
    polySlice tm1 tc1 b1 len = polySlice tm2 tc2 b2 len := by
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ hb1m hb1c, polySlice_length _ _ _ _ hb2m hb2c]
  · intro i hi1 _
    have hlt : i < len := by rw [polySlice_length _ _ _ _ hb1m hb1c] at hi1; exact hi1
    rw [polySlice_getElem _ _ _ _ i hlt hb1m hb1c, polySlice_getElem _ _ _ _ i hlt hb2m hb2c]
    have hm' := hm i hlt; have hc' := hc i hlt
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : b1 + i < tm1.length),
      List.getElem?_eq_getElem (by omega : b1 + i < tc1.length),
      List.getElem?_eq_getElem (by omega : b2 + i < tm2.length),
      List.getElem?_eq_getElem (by omega : b2 + i < tc2.length), Option.getD_some] at hm' hc'
    rw [hm', hc']

theorem polySlice_neg_of_getD {tm1 tc1 tm2 tc2 : List (BitVec 64)} {b1 b2 len : Nat}
    (hb1m : b1 + len ≤ tm1.length) (hb1c : b1 + len ≤ tc1.length)
    (hb2m : b2 + len ≤ tm2.length) (hb2c : b2 + len ≤ tc2.length)
    (hm : ∀ u < len, tm1.getD (b1 + u) 0#64 = tm2.getD (b2 + u) 0#64)
    (hc : ∀ u < len, tc1.getD (b1 + u) 0#64 = 0#64 - tc2.getD (b2 + u) 0#64) :
    polySlice tm1 tc1 b1 len =
      (polySlice tm2 tc2 b2 len).map (fun t => (t.1, -t.2)) := by
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ hb1m hb1c, List.length_map, polySlice_length _ _ _ _ hb2m hb2c]
  · intro i hi1 _
    have hlt : i < len := by rw [polySlice_length _ _ _ _ hb1m hb1c] at hi1; exact hi1
    rw [polySlice_getElem _ _ _ _ i hlt hb1m hb1c, List.getElem_map,
      polySlice_getElem _ _ _ _ i hlt hb2m hb2c]
    have hm' := hm i hlt; have hc' := hc i hlt
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : b1 + i < tm1.length),
      List.getElem?_eq_getElem (by omega : b1 + i < tc1.length),
      List.getElem?_eq_getElem (by omega : b2 + i < tm2.length),
      List.getElem?_eq_getElem (by omega : b2 + i < tc2.length), Option.getD_some] at hm' hc'
    rw [hm', hc']; simp

theorem hdr_set_noop (l : List (BitVec 64)) (k : Nat) (hk : k < l.length) :
    l.set k (l.getD k 0#64) = l := by
  apply List.ext_getElem (by simp); intro j _ _
  by_cases he : j = k
  · subst he
    rw [List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
  · rw [List.getElem_set_ne (Ne.symm he)]

/-! ## 8. Pure-`Nat` Header-Update Region Lemmas (Eliminates Per-Slot `omega` Bloat) -/

/-- `hdr'` agrees with `hdr` at `0` (`mtop`), `3` (`n_hyps`), `4` (`n_steps`), and all
hypothesis/step slots (`256 + h`, `512 + h`, `768 + t`, `1280 + t`). -/
def HdrPresCore (hdr hdr' : List (BitVec 64)) : Prop :=
  hdr'.getD 0 0#64 = hdr.getD 0 0#64 ∧
  hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
  hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
  (∀ h, hdr'.getD (256 + h) 0#64 = hdr.getD (256 + h) 0#64 ∧
        hdr'.getD (512 + h) 0#64 = hdr.getD (512 + h) 0#64) ∧
  (∀ t, hdr'.getD (768 + t) 0#64 = hdr.getD (768 + t) 0#64 ∧
        hdr'.getD (1280 + t) 0#64 = hdr.getD (1280 + t) 0#64)

private theorem getD0_set_self (l : List (BitVec 64)) (i : Nat) (v : BitVec 64)
    (hi : i < l.length) : (l.set i v).getD i 0#64 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD0_set_ne (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64)
    (hne : i ≠ j) : (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem ne_of_lt_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a ≠ c :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 h2)

private theorem ne_of_le_gt {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 h2)

private theorem add_lt_of_lt {a b c d : Nat} (h1 : a + b ≤ c) (h2 : d < b) : a + d < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 a) h1

private theorem ne_add_lt {c s k : Nat} (h : s < k) : c + s ≠ c + k :=
  Nat.ne_of_lt (Nat.add_lt_add_left h c)

private theorem le_add_of_le {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

private theorem hdrPresCore_of {hdr h : List (BitVec 64)}
    (h0 : h.getD 0 0#64 = hdr.getD 0 0#64) (h3 : h.getD 3 0#64 = hdr.getD 3 0#64)
    (h4 : h.getD 4 0#64 = hdr.getD 4 0#64)
    (hge : ∀ u, 256 ≤ u → h.getD u 0#64 = hdr.getD u 0#64) : HdrPresCore hdr h :=
  ⟨h0, h3, h4,
    fun i => ⟨hge _ (Nat.le_add_right 256 i), hge _ (le_add_of_le (by decide))⟩,
    fun i => ⟨hge _ (le_add_of_le (by decide)), hge _ (le_add_of_le (by decide))⟩⟩

private theorem hdr_set_stack3 {l : List (BitVec 64)} {sp : Nat} {v1 v2 v3 : BitVec 64}
    (hhL : l.length = 2048) (hsp : sp < 64) :
    let h := ((l.set (64 + sp) v1).set (128 + sp) v2).set (192 + sp) v3
    h.getD (64 + sp) 0#64 = v1 ∧ h.getD (128 + sp) 0#64 = v2 ∧ h.getD (192 + sp) 0#64 = v3 ∧
    (∀ u < 64, h.getD u 0#64 = l.getD u 0#64) ∧
    (∀ u, 256 ≤ u → h.getD u 0#64 = l.getD u 0#64) ∧
    (∀ s < sp,
      h.getD (64 + s) 0#64 = l.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = l.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = l.getD (192 + s) 0#64) := by
  intro h
  have hsp64 : 64 + sp < 128 := add_lt_of_lt (by decide) hsp
  have hsp128 : 128 + sp < 192 := add_lt_of_lt (by decide) hsp
  have hsp192 : 192 + sp < 256 := add_lt_of_lt (by decide) hsp
  have hoth : ∀ u, u ≠ 64 + sp → u ≠ 128 + sp → u ≠ 192 + sp → h.getD u 0#64 = l.getD u 0#64 :=
    fun u h1 h2 h3 => by
      dsimp only [h]
      rw [getD0_set_ne _ _ _ _ (Ne.symm h3), getD0_set_ne _ _ _ _ (Ne.symm h2),
        getD0_set_ne _ _ _ _ (Ne.symm h1)]
  refine ⟨by
      dsimp only [h]
      rw [getD0_set_ne _ _ _ _
            (ne_of_le_gt (Nat.lt_trans hsp64 (by decide)) (Nat.le_add_right _ _)),
        getD0_set_ne _ _ _ _ (ne_of_le_gt hsp64 (Nat.le_add_right _ _)),
        getD0_set_self _ _ _ (by rw [hhL]; exact Nat.lt_trans hsp64 (by decide))],
    by dsimp only [h]
       rw [getD0_set_ne _ _ _ _ (ne_of_le_gt hsp128 (Nat.le_add_right _ _)),
         getD0_set_self _ _ _
           (by rw [List.length_set, hhL]; exact Nat.lt_trans hsp128 (by decide))],
    by dsimp only [h]
       exact getD0_set_self _ _ _
         (by rw [List.length_set, List.length_set, hhL]; exact Nat.lt_trans hsp192 (by decide)),
    fun u hu => hoth u (ne_of_lt_le hu (Nat.le_add_right _ _))
      (ne_of_lt_le hu (le_add_of_le (by decide))) (ne_of_lt_le hu (le_add_of_le (by decide))),
    fun u hu => hoth u (ne_of_le_gt (Nat.lt_trans hsp64 (by decide)) hu)
      (ne_of_le_gt (Nat.lt_trans hsp128 (by decide)) hu) (ne_of_le_gt hsp192 hu),
    fun s hs =>
      have hs' := Nat.lt_trans hs hsp
      have hs64 : 64 + s < 128 := add_lt_of_lt (by decide) hs'
      have hs128 : 128 + s < 192 := add_lt_of_lt (by decide) hs'
      ⟨hoth _ (ne_add_lt hs) (ne_of_lt_le hs64 (Nat.le_add_right _ _))
          (ne_of_lt_le (Nat.lt_trans hs64 (by decide)) (Nat.le_add_right _ _)),
       hoth _ (ne_of_le_gt hsp64 (Nat.le_add_right _ _)) (ne_add_lt hs)
          (ne_of_lt_le hs128 (Nat.le_add_right _ _)),
       hoth _ (ne_of_le_gt (Nat.lt_trans hsp64 (by decide)) (Nat.le_add_right _ _))
          (ne_of_le_gt hsp128 (Nat.le_add_right _ _)) (ne_add_lt hs)⟩⟩

theorem hdr_set5_addsub_slots {hdr hdr' : List (BitVec 64)} {sp2 : Nat} {v1 v2 v3 v4 v5 : BitVec 64}
    (hhL : hdr'.length = 2048) (hsp2 : sp2 < 64)
    (heq : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) :
    let h := ((((hdr'.set 1 v1).set 2 v2).set (64 + sp2) v3).set (128 + sp2) v4).set (192 + sp2) v5
    HdrPresCore hdr h ∧
    h.getD 7 0#64 = hdr'.getD 7 0#64 ∧
    h.getD 1 0#64 = v1 ∧ h.getD 2 0#64 = v2 ∧
    h.getD (64 + sp2) 0#64 = v3 ∧ h.getD (128 + sp2) 0#64 = v4 ∧ h.getD (192 + sp2) 0#64 = v5 ∧
    (∀ s < sp2,
      h.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) := by
  intro h
  let l := (hdr'.set 1 v1).set 2 v2
  obtain ⟨h64, h128, h192, hlt64, hge256, hstk⟩ :=
    hdr_set_stack3 (l := l) (v1 := v3) (v2 := v4) (v3 := v5) (by simp [l, hhL]) hsp2
  have hl_ne : ∀ u, 3 ≤ u → l.getD u 0#64 = hdr'.getD u 0#64 := fun u hu => by
    dsimp only [l]
    rw [getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) hu),
      getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) hu)]
  have hheq_ge : ∀ u, 16 ≤ u → l.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    (hl_ne u (Nat.le_trans (by decide) hu)).trans
      (heq u (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu)
        (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu))
  refine ⟨hdrPresCore_of
      (by rw [hlt64 0 (by decide)]; dsimp only [l]
          rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide)]
          exact heq 0 (by decide) (by decide) (by decide) (by decide) (by decide))
      ((hlt64 3 (by decide)).trans ((hl_ne 3 (Nat.le_refl 3)).trans
        (heq 3 (by decide) (by decide) (by decide) (by decide) (by decide))))
      ((hlt64 4 (by decide)).trans ((hl_ne 4 (by decide)).trans
        (heq 4 (by decide) (by decide) (by decide) (by decide) (by decide))))
      (fun u hu => (hge256 u hu).trans (hheq_ge u (Nat.le_trans (by decide) hu))),
    (hlt64 7 (by decide)).trans (hl_ne 7 (by decide)),
    by rw [hlt64 1 (by decide)]; dsimp only [l]
       rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ (by rw [hhL]; decide)],
    by rw [hlt64 2 (by decide)]; dsimp only [l]
       exact getD0_set_self _ _ _ (by rw [List.length_set, hhL]; decide),
    h64, h128, h192,
    fun s hs =>
      let ⟨a, b, c⟩ := hstk s hs
      ⟨a.trans (hheq_ge _ (le_add_of_le (by decide))),
       b.trans (hheq_ge _ (le_add_of_le (by decide))),
       c.trans (hheq_ge _ (le_add_of_le (by decide)))⟩⟩

theorem hdr_set3_neg_slots {hdr hdrL : List (BitVec 64)} {sp1 : Nat} {v1 v2 v3 : BitVec 64}
    (hhL : hdrL.length = 2048) (hsp1 : sp1 < 64)
    (heq : ∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr.getD u 0#64) :
    let h := ((hdrL.set 1 v1).set (64 + sp1) v2).set (128 + sp1) v3
    HdrPresCore hdr h ∧
    h.getD 7 0#64 = hdrL.getD 7 0#64 ∧
    h.getD 1 0#64 = v1 ∧ h.getD 2 0#64 = hdr.getD 2 0#64 ∧
    h.getD (64 + sp1) 0#64 = v2 ∧ h.getD (128 + sp1) 0#64 = v3 ∧
    (∀ s < 64, h.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ s < sp1,
      h.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) := by
  intro h
  have hsp64 : 64 + sp1 < 128 := add_lt_of_lt (by decide) hsp1
  have hsp128 : 128 + sp1 < 192 := add_lt_of_lt (by decide) hsp1
  have hoth : ∀ u, u ≠ 1 → u ≠ 64 + sp1 → u ≠ 128 + sp1 → h.getD u 0#64 = hdrL.getD u 0#64 :=
    fun u h1 h2 h3 => by
      dsimp only [h]
      rw [getD0_set_ne _ _ _ _ (Ne.symm h3), getD0_set_ne _ _ _ _ (Ne.symm h2),
        getD0_set_ne _ _ _ _ (Ne.symm h1)]
  have hge192 : ∀ u, 192 ≤ u → h.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    (hoth u (ne_of_le_gt (by decide) hu) (ne_of_le_gt (Nat.lt_trans hsp64 (by decide)) hu)
      (ne_of_le_gt hsp128 hu)).trans (heq u (ne_of_le_gt (by decide) hu))
  have hlt64 : ∀ u < 64, u ≠ 1 → h.getD u 0#64 = hdrL.getD u 0#64 := fun u hu h1 =>
    hoth u h1 (ne_of_lt_le hu (Nat.le_add_right _ _)) (ne_of_lt_le hu (le_add_of_le (by decide)))
  refine ⟨hdrPresCore_of
      ((hlt64 0 (by decide) (by decide)).trans (heq 0 (by decide)))
      ((hlt64 3 (by decide) (by decide)).trans (heq 3 (by decide)))
      ((hlt64 4 (by decide) (by decide)).trans (heq 4 (by decide)))
      (fun u hu => hge192 u (Nat.le_trans (by decide) hu)),
    hlt64 7 (by decide) (by decide),
    by dsimp only [h]
       rw [getD0_set_ne _ _ _ _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _)),
         getD0_set_ne _ _ _ _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _)),
         getD0_set_self _ _ _ (by rw [hhL]; decide)],
    (hlt64 2 (by decide) (by decide)).trans (heq 2 (by decide)),
    by dsimp only [h]
       rw [getD0_set_ne _ _ _ _ (ne_of_le_gt hsp64 (Nat.le_add_right _ _)),
         getD0_set_self _ _ _ (by rw [List.length_set, hhL]; exact Nat.lt_trans hsp64 (by decide))],
    by dsimp only [h]
       exact getD0_set_self _ _ _
         (by rw [List.length_set, List.length_set, hhL]; exact Nat.lt_trans hsp128 (by decide)),
    fun s _ => hge192 _ (Nat.le_add_right 192 s),
    fun s hs =>
      have hs64 : 64 + s < 128 := add_lt_of_lt (by decide) (Nat.lt_trans hs hsp1)
      ⟨(hoth _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _)) (ne_add_lt hs)
          (ne_of_lt_le hs64 (Nat.le_add_right _ _))).trans
          (heq _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _))),
       (hoth _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _))
          (ne_of_le_gt hsp64 (Nat.le_add_right _ _)) (ne_add_lt hs)).trans
          (heq _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _))),
       hge192 _ (Nat.le_add_right 192 s)⟩⟩

theorem hdr_set6_push_slots {hdr : List (BitVec 64)} {sp : Nat} {v0 v1 v2 v3 v4 v5 : BitVec 64}
    (hhL : hdr.length = 2048) (hsp : sp < 64) :
    let h := (((((hdr.set 0 v0).set 1 v1).set (64 + sp) v2).set (128 + sp) v3).set
      (192 + sp) v4).set 2 v5
    h.getD 0 0#64 = v0 ∧ h.getD 1 0#64 = v1 ∧ h.getD 2 0#64 = v5 ∧
    h.getD 3 0#64 = hdr.getD 3 0#64 ∧ h.getD 4 0#64 = hdr.getD 4 0#64 ∧
    h.getD (64 + sp) 0#64 = v2 ∧ h.getD (128 + sp) 0#64 = v3 ∧ h.getD (192 + sp) 0#64 = v4 ∧
    (∀ s < sp,
      h.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ i, h.getD (256 + i) 0#64 = hdr.getD (256 + i) 0#64 ∧
          h.getD (512 + i) 0#64 = hdr.getD (512 + i) 0#64) ∧
    (∀ i, h.getD (768 + i) 0#64 = hdr.getD (768 + i) 0#64 ∧
          h.getD (1280 + i) 0#64 = hdr.getD (1280 + i) 0#64) := by
  intro h
  let l := (hdr.set 0 v0).set 1 v1
  obtain ⟨h64, h128, h192, hlt64, hge256, hstk⟩ :=
    hdr_set_stack3 (l := l) (v1 := v2) (v2 := v3) (v3 := v4) (by simp [l, hhL]) hsp
  have hne2 : ∀ u, 3 ≤ u → h.getD u 0#64 =
      (((l.set (64 + sp) v2).set (128 + sp) v3).set (192 + sp) v4).getD u 0#64 := fun u hu =>
    getD0_set_ne _ 2 u v5 (ne_of_lt_le (by decide) hu)
  have hl_ne : ∀ u, 2 ≤ u → l.getD u 0#64 = hdr.getD u 0#64 := fun u hu => by
    dsimp only [l]
    rw [getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) hu),
      getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) hu)]
  have hge : ∀ u, 256 ≤ u → h.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    (hne2 u (Nat.le_trans (by decide) hu)).trans
      ((hge256 u hu).trans (hl_ne u (Nat.le_trans (by decide) hu)))
  refine ⟨by rw [getD0_set_ne _ 2 0 v5 (by decide), hlt64 0 (by decide)]; dsimp only [l]
             rw [getD0_set_ne _ 1 0 v1 (by decide), getD0_set_self _ 0 v0 (by rw [hhL]; decide)],
    by rw [getD0_set_ne _ 2 1 v5 (by decide), hlt64 1 (by decide)]; dsimp only [l]
       exact getD0_set_self _ 1 v1 (by rw [List.length_set, hhL]; decide),
    getD0_set_self _ 2 v5 (by simp [hhL]),
    (hne2 3 (Nat.le_refl 3)).trans ((hlt64 3 (by decide)).trans (hl_ne 3 (by decide))),
    (hne2 4 (by decide)).trans ((hlt64 4 (by decide)).trans (hl_ne 4 (by decide))),
    (hne2 _ (le_add_of_le (by decide))).trans h64,
    (hne2 _ (le_add_of_le (by decide))).trans h128,
    (hne2 _ (le_add_of_le (by decide))).trans h192,
    fun s hs =>
      let ⟨a, b, c⟩ := hstk s hs
      ⟨(hne2 _ (le_add_of_le (by decide))).trans (a.trans (hl_ne _ (le_add_of_le (by decide)))),
       (hne2 _ (le_add_of_le (by decide))).trans (b.trans (hl_ne _ (le_add_of_le (by decide)))),
       (hne2 _ (le_add_of_le (by decide))).trans (c.trans (hl_ne _ (le_add_of_le (by decide))))⟩,
    fun i => ⟨hge _ (Nat.le_add_right 256 i), hge _ (le_add_of_le (by decide))⟩,
    fun i => ⟨hge _ (le_add_of_le (by decide)), hge _ (le_add_of_le (by decide))⟩⟩

theorem hdr_set4_op5_slots {hdr1 : List (BitVec 64)} {sp2 : Nat} {v2 v3 v4 v5 : BitVec 64}
    (hhL : hdr1.length = 2048) (hsp2 : sp2 < 64) :
    let h := (((hdr1.set 2 v2).set (64 + sp2) v3).set (128 + sp2) v4).set (192 + sp2) v5
    HdrPresCore hdr1 h ∧
    h.getD 1 0#64 = hdr1.getD 1 0#64 ∧ h.getD 7 0#64 = hdr1.getD 7 0#64 ∧
    h.getD 2 0#64 = v2 ∧
    h.getD (64 + sp2) 0#64 = v3 ∧ h.getD (128 + sp2) 0#64 = v4 ∧ h.getD (192 + sp2) 0#64 = v5 ∧
    (∀ s < sp2,
      h.getD (64 + s) 0#64 = hdr1.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = hdr1.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = hdr1.getD (192 + s) 0#64) := by
  intro h
  let l := hdr1.set 2 v2
  obtain ⟨h64, h128, h192, hlt64, hge256, hstk⟩ :=
    hdr_set_stack3 (l := l) (v1 := v3) (v2 := v4) (v3 := v5) (by simp [l, hhL]) hsp2
  have hl_ge : ∀ u, 3 ≤ u → l.getD u 0#64 = hdr1.getD u 0#64 := fun u hu =>
    getD0_set_ne hdr1 2 u v2 (ne_of_lt_le (by decide) hu)
  refine ⟨hdrPresCore_of
      ((hlt64 0 (by decide)).trans (getD0_set_ne hdr1 2 0 v2 (by decide)))
      ((hlt64 3 (by decide)).trans (hl_ge 3 (Nat.le_refl 3)))
      ((hlt64 4 (by decide)).trans (hl_ge 4 (by decide)))
      (fun u hu => (hge256 u hu).trans (hl_ge u (Nat.le_trans (by decide) hu))),
    (hlt64 1 (by decide)).trans (getD0_set_ne hdr1 2 1 v2 (by decide)),
    (hlt64 7 (by decide)).trans (hl_ge 7 (by decide)),
    (hlt64 2 (by decide)).trans (getD0_set_self hdr1 2 v2 (by rw [hhL]; decide)),
    h64, h128, h192,
    fun s hs =>
      let ⟨a, b, c⟩ := hstk s hs
      ⟨a.trans (hl_ge _ (le_add_of_le (by decide))),
       b.trans (hl_ge _ (le_add_of_le (by decide))),
       c.trans (hl_ge _ (le_add_of_le (by decide)))⟩⟩

theorem hdr_set4_op9_slots {hdr : List (BitVec 64)} {ns : Nat} {v1 v2 v3 v4 : BitVec 64}
    (hhL : hdr.length = 2048) (hns : ns < 512) :
    let h := (((hdr.set (768 + ns) v1).set (1280 + ns) v2).set 4 v3).set 2 v4
    h.getD 0 0#64 = hdr.getD 0 0#64 ∧ h.getD 1 0#64 = hdr.getD 1 0#64 ∧
    h.getD 2 0#64 = v4 ∧ h.getD 3 0#64 = hdr.getD 3 0#64 ∧
    h.getD 4 0#64 = v3 ∧ h.getD 7 0#64 = hdr.getD 7 0#64 ∧
    h.getD (768 + ns) 0#64 = v1 ∧ h.getD (1280 + ns) 0#64 = v2 ∧
    (∀ s < 64,
      h.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ i < 256, h.getD (256 + i) 0#64 = hdr.getD (256 + i) 0#64 ∧
                h.getD (512 + i) 0#64 = hdr.getD (512 + i) 0#64) ∧
    (∀ t < ns, h.getD (768 + t) 0#64 = hdr.getD (768 + t) 0#64 ∧
               h.getD (1280 + t) 0#64 = hdr.getD (1280 + t) 0#64) := by
  intro h
  have hns7 : 768 + ns < 1280 := add_lt_of_lt (by decide) hns
  have hns12 : 1280 + ns < 1792 := add_lt_of_lt (by decide) hns
  have hoth : ∀ u, u ≠ 2 → u ≠ 4 → u ≠ 768 + ns → u ≠ 1280 + ns →
      h.getD u 0#64 = hdr.getD u 0#64 := fun u h2 h4 h7 h12 => by
    dsimp only [h]
    rw [getD0_set_ne _ _ _ _ (Ne.symm h2), getD0_set_ne _ _ _ _ (Ne.symm h4),
      getD0_set_ne _ _ _ _ (Ne.symm h12), getD0_set_ne _ _ _ _ (Ne.symm h7)]
  have hlt : ∀ u < 768, u ≠ 2 → u ≠ 4 → h.getD u 0#64 = hdr.getD u 0#64 := fun u hu h2 h4 =>
    hoth u h2 h4 (ne_of_lt_le hu (Nat.le_add_right _ _)) (ne_of_lt_le hu (le_add_of_le (by decide)))
  have hmid : ∀ u, 5 ≤ u → u < 768 → h.getD u 0#64 = hdr.getD u 0#64 := fun u h5 h768 =>
    hlt u h768 (ne_of_le_gt (by decide) h5) (ne_of_le_gt (by decide) h5)
  refine ⟨hlt 0 (by decide) (by decide) (by decide), hlt 1 (by decide) (by decide) (by decide),
    by dsimp only [h]; exact getD0_set_self _ _ _ (by simp [hhL]),
    hlt 3 (by decide) (by decide) (by decide),
    by dsimp only [h]; rw [getD0_set_ne _ 2 4 v4 (by decide), getD0_set_self _ _ _ (by simp [hhL])],
    hmid 7 (by decide) (by decide),
    by dsimp only [h]
       rw [getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_ne _ _ _ _ (ne_of_le_gt hns7 (Nat.le_add_right _ _)),
         getD0_set_self _ _ _ (by rw [hhL]; exact Nat.lt_trans hns7 (by decide))],
    by dsimp only [h]
       rw [getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_self _ _ _
           (by rw [List.length_set, hhL]; exact Nat.lt_trans hns12 (by decide))],
    fun s hs => ⟨hmid _ (le_add_of_le (by decide)) (add_lt_of_lt (by decide) hs),
      hmid _ (le_add_of_le (by decide)) (add_lt_of_lt (by decide) hs),
      hmid _ (le_add_of_le (by decide)) (add_lt_of_lt (by decide) hs)⟩,
    fun i hi => ⟨hmid _ (le_add_of_le (by decide)) (add_lt_of_lt (by decide) hi),
      hmid _ (le_add_of_le (by decide)) (add_lt_of_lt (by decide) hi)⟩,
    fun t ht =>
      ⟨hoth _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _))
          (ne_of_le_gt (by decide) (Nat.le_add_right _ _)) (ne_add_lt ht)
          (ne_of_lt_le (add_lt_of_lt (by decide) (Nat.lt_trans ht hns)) (Nat.le_add_right _ _)),
       hoth _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _))
          (ne_of_le_gt (by decide) (Nat.le_add_right _ _))
          (ne_of_le_gt hns7 (Nat.le_add_right _ _)) (ne_add_lt ht)⟩⟩

theorem hdr_set4_loadHyp_slots {hdr1 : List (BitVec 64)} {hi : Nat} {v1 v2 v3 : BitVec 64}
    (hhL : hdr1.length = 2048) (hhi : hi < 256) :
    let h := (((hdr1.set (256 + hi) v1).set (512 + hi) v2).set 2 0#64).set 3 v3
    h.getD 0 0#64 = hdr1.getD 0 0#64 ∧ h.getD 1 0#64 = hdr1.getD 1 0#64 ∧
    h.getD 2 0#64 = 0#64 ∧ h.getD 3 0#64 = v3 ∧
    h.getD 4 0#64 = hdr1.getD 4 0#64 ∧ h.getD 7 0#64 = hdr1.getD 7 0#64 ∧
    h.getD (256 + hi) 0#64 = v1 ∧ h.getD (512 + hi) 0#64 = v2 ∧
    (∀ k < hi, h.getD (256 + k) 0#64 = hdr1.getD (256 + k) 0#64 ∧
               h.getD (512 + k) 0#64 = hdr1.getD (512 + k) 0#64) ∧
    (∀ t, h.getD (768 + t) 0#64 = hdr1.getD (768 + t) 0#64 ∧
          h.getD (1280 + t) 0#64 = hdr1.getD (1280 + t) 0#64) := by
  intro h
  have hhi2 : 256 + hi < 512 := add_lt_of_lt (by decide) hhi
  have hhi5 : 512 + hi < 768 := add_lt_of_lt (by decide) hhi
  have hoth : ∀ u, u ≠ 2 → u ≠ 3 → u ≠ 256 + hi → u ≠ 512 + hi →
      h.getD u 0#64 = hdr1.getD u 0#64 := fun u h2 h3 h25 h51 => by
    dsimp only [h]
    rw [getD0_set_ne _ _ _ _ (Ne.symm h3), getD0_set_ne _ _ _ _ (Ne.symm h2),
      getD0_set_ne _ _ _ _ (Ne.symm h51), getD0_set_ne _ _ _ _ (Ne.symm h25)]
  have hlt : ∀ u < 256, u ≠ 2 → u ≠ 3 → h.getD u 0#64 = hdr1.getD u 0#64 := fun u hu h2 h3 =>
    hoth u h2 h3 (ne_of_lt_le hu (Nat.le_add_right _ _)) (ne_of_lt_le hu (le_add_of_le (by decide)))
  have hge768 : ∀ u, 768 ≤ u → h.getD u 0#64 = hdr1.getD u 0#64 := fun u hu =>
    hoth u (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu)
      (ne_of_le_gt (Nat.lt_trans hhi2 (by decide)) hu) (ne_of_le_gt hhi5 hu)
  refine ⟨hlt 0 (by decide) (by decide) (by decide), hlt 1 (by decide) (by decide) (by decide),
    by dsimp only [h]; rw [getD0_set_ne _ 3 2 v3 (by decide), getD0_set_self _ _ _ (by simp [hhL])],
    by dsimp only [h]; exact getD0_set_self _ _ _ (by simp [hhL]),
    hlt 4 (by decide) (by decide) (by decide), hlt 7 (by decide) (by decide) (by decide),
    by dsimp only [h]
       rw [getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_ne _ _ _ _ (ne_of_le_gt hhi2 (Nat.le_add_right _ _)),
         getD0_set_self _ _ _ (by rw [hhL]; exact Nat.lt_trans hhi2 (by decide))],
    by dsimp only [h]
       rw [getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_ne _ _ _ _ (ne_of_lt_le (by decide) (Nat.le_add_right _ _)),
         getD0_set_self _ _ _ (by rw [List.length_set, hhL]; exact Nat.lt_trans hhi5 (by decide))],
    fun k hk =>
      ⟨hoth _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _))
          (ne_of_le_gt (by decide) (Nat.le_add_right _ _)) (ne_add_lt hk)
          (ne_of_lt_le (add_lt_of_lt (by decide) (Nat.lt_trans hk hhi)) (Nat.le_add_right _ _)),
       hoth _ (ne_of_le_gt (by decide) (Nat.le_add_right _ _))
          (ne_of_le_gt (by decide) (Nat.le_add_right _ _))
          (ne_of_le_gt hhi2 (Nat.le_add_right _ _)) (ne_add_lt hk)⟩,
    fun t => ⟨hge768 _ (Nat.le_add_right 768 t), hge768 _ (le_add_of_le (by decide))⟩⟩

theorem hdr_set3_mulSlices_slots {hdr hdr' : List (BitVec 64)} {v1 v2 v3 : BitVec 64}
    (hhL : hdr'.length = 2048)
    (heq : ∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
      hdr'.getD u 0#64 = hdr.getD u 0#64) :
    let h := ((hdr'.set 1 v1).set 5 v2).set 6 v3
    h.getD 0 0#64 = hdr'.getD 0 0#64 ∧ h.getD 7 0#64 = hdr'.getD 7 0#64 ∧
    h.getD 1 0#64 = v1 ∧ h.getD 5 0#64 = v2 ∧ h.getD 6 0#64 = v3 ∧
    h.getD 2 0#64 = hdr.getD 2 0#64 ∧ h.getD 3 0#64 = hdr.getD 3 0#64 ∧
    h.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ u, 10 ≤ u → u ≤ 13 → h.getD u 0#64 = hdr.getD u 0#64) ∧
    (∀ s < 64,
      h.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ i, h.getD (256 + i) 0#64 = hdr.getD (256 + i) 0#64 ∧
          h.getD (512 + i) 0#64 = hdr.getD (512 + i) 0#64) ∧
    (∀ t, h.getD (768 + t) 0#64 = hdr.getD (768 + t) 0#64 ∧
          h.getD (1280 + t) 0#64 = hdr.getD (1280 + t) 0#64) := by
  intro h
  have hoth : ∀ u, u ≠ 1 → u ≠ 5 → u ≠ 6 → h.getD u 0#64 = hdr'.getD u 0#64 :=
    fun u h1 h5 h6 => by
      dsimp only [h]
      rw [getD0_set_ne _ _ _ _ (Ne.symm h6), getD0_set_ne _ _ _ _ (Ne.symm h5),
        getD0_set_ne _ _ _ _ (Ne.symm h1)]
  have hge10 : ∀ u, 10 ≤ u → u ≠ 14 → u ≠ 15 → h.getD u 0#64 = hdr.getD u 0#64 :=
    fun u hu h14 h15 =>
      (hoth u (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu)
        (ne_of_le_gt (by decide) hu)).trans
        (heq u (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu)
          (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu) h14 h15)
  have hge16 : ∀ u, 16 ≤ u → h.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    hge10 u (Nat.le_trans (by decide) hu) (ne_of_le_gt (by decide) hu) (ne_of_le_gt (by decide) hu)
  refine ⟨hoth 0 (by decide) (by decide) (by decide), hoth 7 (by decide) (by decide) (by decide),
    by dsimp only [h]; rw [getD0_set_ne _ 6 1 v3 (by decide), getD0_set_ne _ 5 1 v2 (by decide),
        getD0_set_self _ 1 v1 (by rw [hhL]; decide)],
    by dsimp only [h]
       rw [getD0_set_ne _ 6 5 v3 (by decide), getD0_set_self _ 5 v2 (by simp [hhL])],
    by dsimp only [h]; exact getD0_set_self _ 6 v3 (by simp [hhL]),
    (hoth 2 (by decide) (by decide) (by decide)).trans
      (heq 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    (hoth 3 (by decide) (by decide) (by decide)).trans
      (heq 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    (hoth 4 (by decide) (by decide) (by decide)).trans
      (heq 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun u h10 h13 => hge10 u h10 (Nat.ne_of_lt (Nat.lt_of_le_of_lt h13 (by decide)))
      (Nat.ne_of_lt (Nat.lt_of_le_of_lt h13 (by decide))),
    fun s _ => ⟨hge16 _ (le_add_of_le (by decide)), hge16 _ (le_add_of_le (by decide)),
      hge16 _ (le_add_of_le (by decide))⟩,
    fun i => ⟨hge16 _ (le_add_of_le (by decide)), hge16 _ (le_add_of_le (by decide))⟩,
    fun t => ⟨hge16 _ (le_add_of_le (by decide)), hge16 _ (le_add_of_le (by decide))⟩⟩

theorem hdr_set3_powFinish_slots {hdr1 : List (BitVec 64)} {sp1 : Nat} {v1 v2 v3 : BitVec 64}
    (hhL : hdr1.length = 2048) (hsp1 : sp1 < 64) :
    let h := ((hdr1.set (64 + sp1) v1).set (128 + sp1) v2).set (192 + sp1) v3
    HdrPresCore hdr1 h ∧
    h.getD 1 0#64 = hdr1.getD 1 0#64 ∧ h.getD 2 0#64 = hdr1.getD 2 0#64 ∧
    h.getD 7 0#64 = hdr1.getD 7 0#64 ∧
    h.getD (64 + sp1) 0#64 = v1 ∧ h.getD (128 + sp1) 0#64 = v2 ∧ h.getD (192 + sp1) 0#64 = v3 ∧
    (∀ s < sp1,
      h.getD (64 + s) 0#64 = hdr1.getD (64 + s) 0#64 ∧
      h.getD (128 + s) 0#64 = hdr1.getD (128 + s) 0#64 ∧
      h.getD (192 + s) 0#64 = hdr1.getD (192 + s) 0#64) := by
  intro h
  obtain ⟨h64, h128, h192, hlt64, hge256, hstk⟩ :=
    hdr_set_stack3 (v1 := v1) (v2 := v2) (v3 := v3) hhL hsp1
  exact ⟨hdrPresCore_of (hlt64 0 (by decide)) (hlt64 3 (by decide)) (hlt64 4 (by decide)) hge256,
    hlt64 1 (by decide), hlt64 2 (by decide), hlt64 7 (by decide), h64, h128, h192, hstk⟩

theorem hdr_set7_sub2_slots {hdr1 : List (BitVec 64)} {v1 v2 v3 v4 v5 v6 : BitVec 64}
    (hhL : hdr1.length = 2048) :
    let h := ((((((hdr1.set 65 v1).set 129 v2).set 193 v3).set 64 v4).set 128 v5).set
      192 v6).set 2 2#64
    HdrPresCore hdr1 h ∧
    h.getD 1 0#64 = hdr1.getD 1 0#64 ∧ h.getD 2 0#64 = 2#64 ∧ h.getD 7 0#64 = hdr1.getD 7 0#64 ∧
    h.getD 64 0#64 = v4 ∧ h.getD 128 0#64 = v5 ∧ h.getD 192 0#64 = v6 ∧
    h.getD 65 0#64 = v1 ∧ h.getD 129 0#64 = v2 ∧ h.getD 193 0#64 = v3 := by
  intro h
  let l1 := ((hdr1.set 65 v1).set 129 v2).set 193 v3
  have hl1L : l1.length = 2048 := by simp [l1, hhL]
  obtain ⟨h65, h129, h193, hlt1, hge1, _⟩ :=
    hdr_set_stack3 (l := hdr1) (sp := 1) (v1 := v1) (v2 := v2) (v3 := v3) hhL (by decide)
  obtain ⟨h64, h128, h192, hlt2, hge2, _⟩ :=
    hdr_set_stack3 (l := l1) (sp := 0) (v1 := v4) (v2 := v5) (v3 := v6) hl1L (by decide)
  let l2 := ((l1.set 64 v4).set 128 v5).set 192 v6
  have hne2 : ∀ u, u ≠ 2 → h.getD u 0#64 = l2.getD u 0#64 := fun u hu =>
    getD0_set_ne l2 2 u 2#64 (Ne.symm hu)
  have hl2_ne : ∀ u, u ≠ 64 → u ≠ 128 → u ≠ 192 → l2.getD u 0#64 = l1.getD u 0#64 :=
    fun u a b c => by
      dsimp only [l2]
      rw [getD0_set_ne _ _ _ _ (Ne.symm c), getD0_set_ne _ _ _ _ (Ne.symm b),
        getD0_set_ne _ _ _ _ (Ne.symm a)]
  refine ⟨hdrPresCore_of
      ((hne2 0 (by decide)).trans ((hlt2 0 (by decide)).trans (hlt1 0 (by decide))))
      ((hne2 3 (by decide)).trans ((hlt2 3 (by decide)).trans (hlt1 3 (by decide))))
      ((hne2 4 (by decide)).trans ((hlt2 4 (by decide)).trans (hlt1 4 (by decide))))
      (fun u hu => (hne2 u (ne_of_le_gt (by decide) hu)).trans ((hge2 u hu).trans (hge1 u hu))),
    (hne2 1 (by decide)).trans ((hlt2 1 (by decide)).trans (hlt1 1 (by decide))),
    getD0_set_self l2 2 2#64 (by simp [l2, hl1L]),
    (hne2 7 (by decide)).trans ((hlt2 7 (by decide)).trans (hlt1 7 (by decide))),
    (hne2 64 (by decide)).trans h64, (hne2 128 (by decide)).trans h128,
    (hne2 192 (by decide)).trans h192,
    (hne2 65 (by decide)).trans ((hl2_ne 65 (by decide) (by decide) (by decide)).trans h65),
    (hne2 129 (by decide)).trans ((hl2_ne 129 (by decide) (by decide) (by decide)).trans h129),
    (hne2 193 (by decide)).trans ((hl2_ne 193 (by decide) (by decide) (by decide)).trans h193)⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
