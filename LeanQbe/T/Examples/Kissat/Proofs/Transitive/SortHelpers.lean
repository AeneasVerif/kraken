/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_less
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_sort_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic

/-!
# Pure Order & Quicksort Stack Helpers for `kissat_transitive_sort_candidates`
(`Proofs.Transitive.SortHelpers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Transitive

/-! ## 1. Strict Weak Order Properties of `transLessBool` -/

public theorem transLessBool_irrefl (h : FullHdr) (fl : List (BitVec 32))
    (sc : List (BitVec 64)) (qs : List (BitVec 32)) (x : BitVec 32) :
    transLessBool h fl sc qs x x = false := by
  unfold transLessBool
  by_cases hp : ((fl[x.toNat / 2]?.getD 0#32 &&& 0x200#32) != 0#32) = true
  · simp [hp]
  · simp only [hp, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [Nat.lt_irrefl]
    · simp [Nat.lt_irrefl]

public theorem transLessBool_asymm {h : FullHdr} {fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {x y : BitVec 32}
    (hxy : transLessBool h fl sc qs x y = true) :
    transLessBool h fl sc qs y x = false := by
  unfold transLessBool at hxy ⊢
  by_cases hx : ((fl[x.toNat / 2]?.getD 0#32 &&& 0x200#32) != 0#32) = true <;>
  by_cases hy : ((fl[y.toNat / 2]?.getD 0#32 &&& 0x200#32) != 0#32) = true <;>
  by_cases hst : (h.stable != 0#64) = true <;>
  simp only [hx, hy, hst, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] at hxy ⊢ <;>
  grind

public theorem transLessBool_trans_le {h : FullHdr} {fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {x y z : BitVec 32}
    (hyx : transLessBool h fl sc qs y x = false)
    (hzy : transLessBool h fl sc qs z y = false) :
    transLessBool h fl sc qs z x = false := by
  unfold transLessBool at hyx hzy ⊢
  by_cases hx : ((fl[x.toNat / 2]?.getD 0#32 &&& 0x200#32) != 0#32) = true <;>
  by_cases hy : ((fl[y.toNat / 2]?.getD 0#32 &&& 0x200#32) != 0#32) = true <;>
  by_cases hz : ((fl[z.toNat / 2]?.getD 0#32 &&& 0x200#32) != 0#32) = true <;>
  by_cases hst : (h.stable != 0#64) = true <;>
  simp only [hx, hy, hz, hst, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] at hyx hzy ⊢ <;>
  grind

public theorem transLessBool_le_of_lt {h : FullHdr} {fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {x y : BitVec 32}
    (hxy : transLessBool h fl sc qs x y = true) :
    transLessBool h fl sc qs y x = false :=
  transLessBool_asymm hxy

public theorem transLessBool_not_lt_left {h : FullHdr} {fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {x y z : BitVec 32}
    (hxy : transLessBool h fl sc qs x y = true)
    (hyz : transLessBool h fl sc qs z y = false) :
    transLessBool h fl sc qs x z = true := by
  cases hxz : transLessBool h fl sc qs x z with
  | true => rfl
  | false =>
    have h1 := transLessBool_trans_le hyz hxz
    rw [hxy] at h1
    cases h1

/-! ## 2. Candidate Subset & Element Helpers -/

public theorem transCandsSubset_set {ws0 ws : List (BitVec 32)} {n k : Nat} {v : BitVec 32}
    (hsub : TransCandsSubset ws0 ws n) (hk_len : k < ws.length)
    (hv : ∃ j < n, ws0[j]? = some v) :
    TransCandsSubset ws0 (ws.set k v) n := by
  intro i hi
  by_cases hik : i = k
  · subst hik
    obtain ⟨j, hj, hvj⟩ := hv
    exact ⟨j, hj, by rw [List.getElem?_set_self hk_len, hvj]⟩
  · rw [List.getElem?_set_ne (Ne.symm hik)]
    exact hsub i hi

public theorem transCandsSubset_swap {ws0 ws : List (BitVec 32)} {n a b : Nat}
    (hsub : TransCandsSubset ws0 ws n) (ha : a < n) (hb : b < n)
    (ha_len : a < ws.length) (hb_len : b < ws.length) :
    TransCandsSubset ws0 ((ws.set a (ws[b]'hb_len)).set b (ws[a]'ha_len)) n := by
  have h1 : TransCandsSubset ws0 (ws.set a (ws[b]'hb_len)) n := by
    refine transCandsSubset_set hsub ha_len ?_
    obtain ⟨j, hj, heq⟩ := hsub b hb
    rw [List.getElem?_eq_getElem hb_len] at heq
    exact ⟨j, hj, heq.symm⟩
  refine transCandsSubset_set h1 (by simp [hb_len]) ?_
  obtain ⟨j, hj, heq⟩ := hsub a ha
  rw [List.getElem?_eq_getElem ha_len] at heq
  exact ⟨j, hj, heq.symm⟩

public theorem transCandsSubset_elem {ws0 ws : List (BitVec 32)} {n i : Nat}
    (hsub : TransCandsSubset ws0 ws n) (hi : i < n) (hi_len : i < ws.length) :
    ∃ j < n, ws0[j]? = some (ws[i]'hi_len) := by
  obtain ⟨j, hj, heq⟩ := hsub i hi
  rw [List.getElem?_eq_getElem hi_len] at heq
  exact ⟨j, hj, heq.symm⟩

public theorem cand_lt_len {ws0 ws : List (BitVec 32)} {n bound i : Nat}
    (hsub : TransCandsSubset ws0 ws n)
    (hb : ∀ j < n, (ws0[j]?.getD 0#32).toNat < bound)
    (hi : i < n) (hi_len : i < ws.length) :
    (ws[i]'hi_len).toNat < bound := by
  have hlt := TransCandsSubset.lt_bound hsub hb i hi
  rw [List.getElem?_eq_getElem hi_len, Option.getD_some] at hlt
  exact hlt

public theorem transSortOk_transLessOk {ws0 ws2 ws fl : List (BitVec 32)} {sc : List (BitVec 64)}
    {qs : List (BitVec 32)} {n : BitVec 64}
    (hok : TransSortOk ws0 ws2 fl sc qs n) (hsub : TransCandsSubset ws0 ws n.toNat)
    {i j : Nat} (hi : i < n.toNat) (hj : j < n.toNat)
    (hi_len : i < ws.length) (hj_len : j < ws.length) :
    TransLessOk fl sc qs (ws[i]'hi_len) (ws[j]'hj_len) :=
  { a_lt_fl := cand_lt_len hsub hok.cands_lt_fl hi hi_len
    b_lt_fl := cand_lt_len hsub hok.cands_lt_fl hj hj_len
    a_lt_sc := cand_lt_len hsub hok.cands_lt_sc hi hi_len
    b_lt_sc := cand_lt_len hsub hok.cands_lt_sc hj hj_len
    a_lt_qs := cand_lt_len hsub hok.cands_lt_qs hi hi_len
    b_lt_qs := cand_lt_len hsub hok.cands_lt_qs hj hj_len
    fl_lt := hok.fl_lt
    sc_lt := hok.sc_lt
    qs_lt := hok.qs_lt }

/-! ## 3. Quicksort Explicit Stack Invariant & Measure -/

/-- Sum of `(r - l + 1)` over the `k` interval pairs stored in `stk[0 ..< 2 * k)`. -/
@[expose] public def qsStackSpan (stk : List (BitVec 32)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    qsStackSpan stk k +
      ((stk[2 * k + 1]?.getD 0#32).toNat - (stk[2 * k]?.getD 0#32).toNat + 1)

public theorem qsStackSpan_set2 {stk : List (BitVec 32)} {k sp : Nat} (hk : 2 * k ≤ sp)
    {v0 v1 : BitVec 32} :
    qsStackSpan ((stk.set sp v0).set (sp + 1) v1) k = qsStackSpan stk k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold qsStackSpan
    have h20 : 2 * k ≠ sp := by omega
    have h21 : 2 * k + 1 ≠ sp := by omega
    have h20' : 2 * k ≠ sp + 1 := by omega
    have h21' : 2 * k + 1 ≠ sp + 1 := by omega
    rw [ih (by omega), List.getElem?_set_ne h20'.symm, List.getElem?_set_ne h20.symm,
      List.getElem?_set_ne h21'.symm, List.getElem?_set_ne h21.symm]

/-- Explicit quicksort stack invariant: `sp` is even, every stacked interval `[lk, rk]` has width
`> 10` (`rk - lk ≥ 11`, so at least `12` elements) and `< n`, and `qsStackSpan stk (sp / 2) +
(r - l + 1) ≤ n`. -/
@[expose] public def QsStackInv (n sp l r : Nat) (stk : List (BitVec 32)) : Prop :=
  sp % 2 = 0 ∧
  l + 10 < r ∧ r < n ∧
  (∀ k, k < sp / 2 →
    let lk := (stk[2 * k]?.getD 0#32).toNat
    let rk := (stk[2 * k + 1]?.getD 0#32).toNat
    lk + 10 < rk ∧ rk < n) ∧
  qsStackSpan stk (sp / 2) + (r - l + 1) ≤ n

public theorem qsStackSpan_ge_12_mul {stk : List (BitVec 32)} :
    ∀ k, (∀ j, j < k →
      (stk[2 * j]?.getD 0#32).toNat + 10 < (stk[2 * j + 1]?.getD 0#32).toNat) →
    12 * k ≤ qsStackSpan stk k
  | 0, _ => by simp [qsStackSpan]
  | k + 1, h => by
    unfold qsStackSpan
    have hk := h k (Nat.lt_succ_self k)
    have ih := qsStackSpan_ge_12_mul k (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    omega

public theorem qsStackInv_sp_le {n sp l r : Nat} {stk : List (BitVec 32)}
    (hinv : QsStackInv n sp l r stk) : sp + 2 ≤ n := by
  obtain ⟨heven, hlr, _, hstk, hsum⟩ := hinv
  have h12 := qsStackSpan_ge_12_mul (sp / 2) (fun j hj => (hstk j hj).1)
  omega

public theorem qsStackInv_push {n sp l r ll rr l' r' : Nat} {stk : List (BitVec 32)}
    (hinv : QsStackInv n sp l r stk)
    (hll_rr : ll + 10 < rr) (hrr_n : rr < n)
    (hl'_r' : l' + 10 < r') (hr'_n : r' < n)
    (hsplit : (rr - ll + 1) + (r' - l' + 1) ≤ r - l)
    (hll_lt : ll < 2 ^ 32) (hrr_lt : rr < 2 ^ 32)
    (hsp0 : sp < stk.length) (hsp1 : sp + 1 < stk.length) :
    let stk' := (stk.set sp (BitVec.ofNat 32 ll)).set (sp + 1) (BitVec.ofNat 32 rr)
    QsStackInv n (sp + 2) l' r' stk' ∧
    qsStackSpan stk' ((sp + 2) / 2) + (r' - l' + 1) <
      qsStackSpan stk (sp / 2) + (r - l + 1) := by
  intro stk'
  obtain ⟨heven, _, _, hstk, hsum⟩ := hinv
  have hdiv : (sp + 2) / 2 = sp / 2 + 1 := by omega
  have hspan_eq : qsStackSpan stk' (sp / 2) = qsStackSpan stk (sp / 2) :=
    qsStackSpan_set2 (Nat.le_of_eq (by omega))
  have hk0 : (stk'[sp]?.getD 0#32).toNat = ll := by
    dsimp only [stk']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hsp0, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hll_lt]
  have hk1 : (stk'[sp + 1]?.getD 0#32).toNat = rr := by
    dsimp only [stk']
    rw [List.getElem?_set_self (by simp [hsp1]), Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrr_lt]
  have h2sp : 2 * (sp / 2) = sp := by omega
  have hspan_new : qsStackSpan stk' ((sp + 2) / 2) =
      qsStackSpan stk (sp / 2) + (rr - ll + 1) := by
    rw [hdiv]; simp only [qsStackSpan, hspan_eq, h2sp, hk0, hk1]
  refine ⟨⟨by omega, hl'_r', hr'_n, fun k hk => ?_, ?_⟩, ?_⟩
  · rw [hdiv] at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hstk k hlt
    · subst heq; rw [h2sp, hk0, hk1]; exact ⟨hll_rr, hrr_n⟩
  · rw [hspan_new]; omega
  · rw [hspan_new]; omega

public theorem qsStackInv_pop {n sp l r : Nat} {stk : List (BitVec 32)}
    (hinv : QsStackInv n sp l r stk) (hsp_pos : 0 < sp) :
    let sp' := sp - 2
    let l' := (stk[sp']?.getD 0#32).toNat
    let r' := (stk[sp' + 1]?.getD 0#32).toNat
    QsStackInv n sp' l' r' stk ∧
    qsStackSpan stk (sp' / 2) + (r' - l' + 1) <
      qsStackSpan stk (sp / 2) + (r - l + 1) := by
  intro sp' l' r'
  obtain ⟨heven, hlr, _, hstk, hsum⟩ := hinv
  have hdiv : sp / 2 = sp' / 2 + 1 := by omega
  have h2sp : 2 * (sp' / 2) = sp' := by omega
  have hpop := hstk (sp' / 2) (by omega)
  rw [h2sp] at hpop
  have hspan : qsStackSpan stk (sp / 2) =
      qsStackSpan stk (sp' / 2) + (r' - l' + 1) := by
    rw [hdiv]; simp only [qsStackSpan, h2sp]; rfl
  refine ⟨⟨by omega, hpop.1, hpop.2, fun k hk => hstk k (by omega), ?_⟩, ?_⟩
  · rw [← hspan]; exact Nat.le_trans (Nat.le_add_right _ _) hsum
  · rw [hspan]; omega

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
