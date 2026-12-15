/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Pure Arena Scanner, Permutation & Mutation Lemmas (`Proofs.Dense.Arena`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 2. Pure Arena Scanner, Permutation & Mutation Lemmas -/

public theorem arenaSkipShrk_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat}, p ≤ alen →
      p ≤ arenaSkipShrk ar alen p fuel ∧ arenaSkipShrk ar alen p fuel ≤ alen
  | p, 0, hp => by simp [arenaSkipShrk, Nat.min_eq_left hp]; exact hp
  | p, fuel + 1, hp => by
    unfold arenaSkipShrk; split
    · rename_i hlt; split
      · have ih := arenaSkipShrk_bounds (ar := ar) (alen := alen) (p := p + 1) (fuel := fuel)
          (by omega)
        omega
      · omega
    · omega

public theorem arenaSkipShrk_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat},
      (∀ i, p ≤ i → i < arenaSkipShrk ar1 alen p fuel → ar2[i]? = ar1[i]?) →
      arenaSkipShrk ar2 alen p fuel = arenaSkipShrk ar1 alen p fuel
  | _, 0, _ => rfl
  | p, fuel + 1, h => by
    unfold arenaSkipShrk; split
    · rename_i hlt
      have hp_lt : p < arenaSkipShrk ar1 alen p (fuel + 1) := by
        unfold arenaSkipShrk; simp only [hlt, ↓reduceIte]; split
        · have hb := arenaSkipShrk_bounds (ar := ar1) (alen := alen) (p := p + 1) (fuel := fuel)
            (by omega)
          omega
        · omega
      have hpeq := h p (Nat.le_refl _) hp_lt
      rw [hpeq]; split
      · rename_i hne
        exact arenaSkipShrk_congr fun i hi1 hi2 => h i (by omega) (by
          unfold arenaSkipShrk
          simp only [hlt, ↓reduceIte, hne, ne_eq, not_false_eq_true]; exact hi2)
      · rfl
    · rfl

public theorem arenaSkipShrk_hits_sentinel {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel t : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 → t - p < fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧
        ar[t0]? = some 0xFFFFFFFF#32
  | _, 0, _, _, _, _, hfl => by omega
  | p, fuel + 1, t, hpt, ht, hsent, hfl => by
    have hplt : p < alen := by omega
    unfold arenaSkipShrk; simp only [hplt, ↓reduceIte]; split
    · rename_i hne
      have hpne : p ≠ t := by intro heq; subst heq; simp [hsent] at hne
      obtain ⟨t0, h1, h2, h3, h4⟩ := arenaSkipShrk_hits_sentinel (ar := ar) (alen := alen)
        (p := p + 1) (fuel := fuel) (t := t) (by omega) ht hsent (by omega)
      exact ⟨t0, by omega, h2, h3, h4⟩
    · rename_i heq
      have hsent_p : ar[p]? = some 0xFFFFFFFF#32 := by
        cases hget : ar[p]? with
        | none =>
          exfalso
          have hge_p : ar.length ≤ p := by
            by_cases hlt_len : p < ar.length
            · rw [List.getElem?_eq_getElem hlt_len] at hget; cases hget
            · omega
          have hlt_t : t < ar.length := by
            by_cases hlt_len : t < ar.length
            · exact hlt_len
            · exfalso; rw [List.getElem?_eq_none (by omega)] at hsent; cases hsent
          omega
        | some v =>
          rw [hget, Option.getD_some] at heq
          have hv : v = 0xFFFFFFFF#32 := Classical.byContradiction heq
          rw [hv]
      exact ⟨p, Nat.le_refl _, hpt, rfl, hsent_p⟩

public theorem arenaNextOff_bounds {ar : List (BitVec 32)} {alen cref : Nat}
    (h3 : cref + 3 ≤ alen) :
    cref + 3 ≤ arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ alen := by
  have hnot : ¬ (cref + 3 > alen) := by omega
  unfold arenaNextOff; simp only [hnot, ↓reduceIte]; split
  · exact ⟨by omega, by omega⟩
  · split
    · rename_i hle_p _
      have hb := arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (p := cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)
        (fuel := alen - (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)) (by omega)
      omega
    · exact ⟨by omega, by omega⟩

public theorem arenaNextOff_congr_block {ar1 ar2 : List (BitVec 32)} {alen r : Nat}
    (h0 : ar2[r]? = ar1[r]?) (h2 : ar2[r + 2]? = ar1[r + 2]?)
    (hpad : ∀ k, r + 3 + (ar1[r + 2]?.getD 0#32).toNat ≤ k →
      k < arenaNextOff ar1 alen r → ar2[k]? = ar1[k]?) :
    arenaNextOff ar2 alen r = arenaNextOff ar1 alen r := by
  unfold arenaNextOff; split
  · rfl
  · rename_i hnot; simp only [h0, h2]; split
    · rfl
    · split
      · rename_i hle_p hshrk
        refine arenaSkipShrk_congr fun k hk1 hk2 => hpad k hk1 ?_
        unfold arenaNextOff
        simp only [hnot, ↓reduceIte, hle_p, hshrk, ne_eq, not_false_eq_true]; exact hk2
      · rfl

public theorem arenaNextOff_hits_sentinel {ar : List (BitVec 32)} {alen r t : Nat}
    (hr3 : r + 3 ≤ alen) (hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32)
    (ht1 : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t) (ht2 : t < alen)
    (hsent : ar[t]? = some 0xFFFFFFFF#32) :
    let nxt := arenaNextOff ar alen r
    ∃ t0, r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t0 ∧ t0 ≤ t ∧ nxt = t0 + 1 ∧
      ar[t0]? = some 0xFFFFFFFF#32 := by
  have hnot1 : ¬ (r + 3 > alen) := by omega
  have hnot2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) := by omega
  unfold arenaNextOff
  simp only [hnot1, hnot2, hshrk, ↓reduceIte, ne_eq, not_false_eq_true]
  exact arenaSkipShrk_hits_sentinel ht1 ht2 hsent (by omega)

public theorem arenaScanRefs_mem_bounds {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, r ∈ arenaScanRefs ar alen pos fuel → pos ≤ r ∧ r + 3 ≤ alen
  | 0, _, _, h => by simp [arenaScanRefs] at h
  | fuel + 1, pos, r, h => by
    unfold arenaScanRefs at h; split at h
    · rename_i hle; simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨Nat.le_refl _, hle⟩
      · have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
        have ih := arenaScanRefs_mem_bounds hrest; omega
    · simp at h

public theorem arenaScanRefs_disjoint {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r1 r2 : Nat},
      r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      r1 < r2 → arenaNextOff ar alen r1 ≤ r2
  | 0, _, _, _, h1, _, _ => by simp [arenaScanRefs] at h1
  | fuel + 1, pos, r1, r2, h1, h2, hlt => by
    unfold arenaScanRefs at h1 h2; split at h1
    · rename_i hle; simp only [hle, ↓reduceIte, List.mem_cons] at h1 h2
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
      · omega
      · exact (arenaScanRefs_mem_bounds h2').1
      · have := (arenaScanRefs_mem_bounds h1').1; omega
      · exact arenaScanRefs_disjoint h1' h2' hlt
    · simp at h1

public theorem arenaScanRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat},
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel
  | 0, _, _ => rfl
  | fuel + 1, pos, h => by
    unfold arenaScanRefs at h ⊢; split
    · rename_i hle
      have hpos : arenaNextOff ar2 alen pos = arenaNextOff ar1 alen pos :=
        h pos (by simp [hle])
      rw [hpos]
      exact congrArg (pos :: ·) (arenaScanRefs_congr fun r hr => h r (by simp [hle, hr]))
    · rfl

public theorem arenaClauseRefs_congr {ar1 ar2 : List (BitVec 32)} {alen : Nat}
    (hnxt : ∀ r ∈ arenaClauseRefs ar1 alen, arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) :
    arenaClauseRefs ar2 alen = arenaClauseRefs ar1 alen :=
  arenaScanRefs_congr hnxt

public theorem arenaScanRefs_next_mem {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, alen - pos ≤ fuel →
      r ∈ arenaScanRefs ar alen pos fuel →
      (∀ x ∈ arenaScanRefs ar alen pos fuel,
        arenaNextOff ar alen x = alen ∨ arenaNextOff ar alen x + 3 ≤ alen) →
      arenaNextOff ar alen r = alen ∨
        arenaNextOff ar alen r ∈ arenaScanRefs ar alen pos fuel
  | 0, _, _, _, hr, _ => by simp [arenaScanRefs] at hr
  | fuel + 1, pos, r, hfl, hr, hchain => by
    unfold arenaScanRefs at hr hchain ⊢; split at hr
    · rename_i hle
      simp only [hle, ↓reduceIte, List.mem_cons] at hr hchain ⊢
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases hr with rfl | hrest
      · rcases hchain r (Or.inl rfl) with hend | hmore
        · exact Or.inl hend
        · right; right
          cases fuel with
          | zero => omega
          | succ f' => unfold arenaScanRefs; simp [hmore]
      · rcases arenaScanRefs_next_mem (fuel := fuel) (pos := arenaNextOff ar alen pos)
            (r := r) (by omega) hrest (fun x hx => hchain x (Or.inr hx)) with hend | hmem
        · exact Or.inl hend
        · exact Or.inr (Or.inr hmem)
    · simp at hr

public theorem arenaClauseRefs_zero_mem {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cur_vars alen ar) (hpos : 0 < alen) :
    0 ∈ arenaClauseRefs ar alen := by
  have h3 : 3 ≤ alen := ha.len_ok.resolve_left (by omega)
  unfold arenaClauseRefs
  cases h : alen with
  | zero => omega
  | succ f => unfold arenaScanRefs; simp [← h, h3]

public theorem arenaClauseRefs_next_mem {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cur_vars alen ar)
    {r : Nat} (hr : r ∈ arenaClauseRefs ar alen) :
    arenaNextOff ar alen r = alen ∨ arenaNextOff ar alen r ∈ arenaClauseRefs ar alen :=
  arenaScanRefs_next_mem (by omega) hr fun x hx => (ha.refs_wf x hx).2.2.2.2

@[scoped grind hom]
public theorem arenaClauseLits_length_eq (ar : List (BitVec 32)) (r : Nat) :
    (arenaClauseLits ar r).length = min (arenaClauseSize ar r) (ar.length - (r + 3)) := by
  unfold arenaClauseLits; simp

@[scoped grind =]
public theorem arenaClauseLits_length {ar : List (BitVec 32)} {r : Nat}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) :
    (arenaClauseLits ar r).length = arenaClauseSize ar r := by
  unfold arenaClauseLits; simp; omega

@[scoped grind =]
public theorem arenaClauseLits_getElem {ar : List (BitVec 32)} {r k : Nat}
    (hk : k < arenaClauseSize ar r) (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) :
    (arenaClauseLits ar r)[k]'(by rw [arenaClauseLits_length hbd]; exact hk) =
      (ar[r + 3 + k]'(by omega)).toNat := by
  simp [arenaClauseLits]

public theorem arenaClauseLits_mem_iff {ar : List (BitVec 32)} {r l : Nat}
    (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length) :
    l ∈ arenaClauseLits ar r ↔
      ∃ k < arenaClauseSize ar r, (ar[r + 3 + k]?.getD 0#32).toNat = l := by
  constructor
  · intro hl
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hl
    rw [arenaClauseLits_length hbd] at hk
    refine ⟨k, hk, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa [arenaClauseLits_getElem hk hbd] using heq
  · rintro ⟨k, hk, heq⟩
    have hmem : (arenaClauseLits ar r)[k]'(by rw [arenaClauseLits_length hbd]; exact hk) ∈
        arenaClauseLits ar r := List.getElem_mem _
    rw [arenaClauseLits_getElem hk hbd] at hmem
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at heq
    rwa [heq] at hmem

public theorem arenaClauseLits_eq_of_hold {ar1 ar2 : List (BitVec 32)} {r : Nat}
    (hbd1 : r + 3 + arenaClauseSize ar1 r ≤ ar1.length)
    (hbd2 : r + 3 + arenaClauseSize ar2 r ≤ ar2.length)
    (hsz : arenaClauseSize ar2 r = arenaClauseSize ar1 r)
    (hlits : ∀ j < arenaClauseSize ar1 r, ar2[r + 3 + j]? = ar1[r + 3 + j]?) :
    arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
  refine List.ext_getElem (by rw [arenaClauseLits_length hbd2, arenaClauseLits_length hbd1, hsz])
    fun k hk2 hk1 => ?_
  have hk : k < arenaClauseSize ar1 r := by rwa [arenaClauseLits_length hbd1] at hk1
  have hk' : k < arenaClauseSize ar2 r := by omega
  rw [arenaClauseLits_getElem hk' hbd2, arenaClauseLits_getElem hk hbd1]
  have heq := hlits k hk
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
  rw [Option.some.inj heq]

public theorem arenaPermEq_refl (alen : Nat) (ar : List (BitVec 32)) :
    ArenaPermEq alen ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩

public theorem arenaPermEq_trans {alen : Nat} {ar1 ar2 ar3 : List (BitVec 32)}
    (h12 : ArenaPermEq alen ar1 ar2) (h23 : ArenaPermEq alen ar2 ar3) :
    ArenaPermEq alen ar1 ar3 :=
  ⟨h23.1.trans h12.1, fun r hr =>
    let ⟨s1, g1, p1⟩ := h12.2 r hr
    let ⟨s2, g2, p2⟩ := h23.2 r (h12.1.symm ▸ hr)
    ⟨s2.trans s1, g2.trans g1, p2.trans p1⟩⟩

private theorem list_set_swap_perm_lt {α : Type} (xs : List α) {a b : Nat}
    (hab : a < b) (hb : b < xs.length) :
    List.Perm ((xs.set a (xs[b]'hb)).set b (xs[a]'(by omega))) xs := by
  let pre := xs.take a
  let mid := (xs.drop (a + 1)).take (b - a - 1)
  let suf := xs.drop (b + 1)
  have hpre : pre.length = a := by simp [pre]; omega
  have hmid : mid.length = b - a - 1 := by simp [mid]; omega
  have hsuf : suf.length = xs.length - b - 1 := by simp [suf]; omega
  have hsplit : ∀ (ys : List α) (x y : α) (hl : ys.length = xs.length),
      ys[a]'(by omega) = x → ys[b]'(by omega) = y →
      (∀ j (hj : j < ys.length), j ≠ a → j ≠ b → ys[j]'hj = xs[j]'(by omega)) →
      ys = pre ++ (x :: (mid ++ [y])) ++ suf := by
    intro ys x y hl hya hyb hoth
    refine List.ext_getElem (by simp [hpre, hmid, hsuf]; omega) fun j hj1 _ => ?_
    by_cases h1 : j < a
    · rw [List.getElem_append_left (by simp [hpre, hmid]; omega),
        List.getElem_append_left (by omega)]
      simp only [pre, List.getElem_take]; exact hoth j hj1 (by omega) (by omega)
    · by_cases h2 : j = a
      · subst j; rw [List.getElem_append_left (by simp [hpre, hmid]),
          List.getElem_append_right (by omega)]; simp [hpre, hya]
      · by_cases h3 : j < b
        · rw [List.getElem_append_left (by simp [hpre, hmid]; omega),
            List.getElem_append_right (by omega)]
          simp only [show j - pre.length = (j - a - 1) + 1 by omega, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          simp only [mid, List.getElem_take, List.getElem_drop,
            show a + 1 + (j - a - 1) = j by omega]
          exact hoth j hj1 (by omega) (by omega)
        · by_cases h4 : j = b
          · subst j; rw [List.getElem_append_left (by simp [hpre, hmid]; omega),
              List.getElem_append_right (by omega)]
            simp only [show b - pre.length = (b - a - 1) + 1 by omega, List.getElem_cons_succ]
            rw [List.getElem_append_right (by omega)]; simp [hmid, hyb]
          · rw [List.getElem_append_right (by simp [hpre, hmid]; omega)]
            simp only [suf, List.getElem_drop,
              show b + 1 + (j - (pre ++ x :: (mid ++ [y])).length) = j by
                simp [hpre, hmid]; omega]
            exact hoth j hj1 h2 h4
  have hxs := hsplit xs (xs[a]'(by omega)) (xs[b]'hb) rfl rfl rfl (fun _ _ _ _ => rfl)
  have hsw := hsplit ((xs.set a (xs[b]'hb)).set b (xs[a]'(by omega))) (xs[b]'hb)
    (xs[a]'(by omega)) (by simp)
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)])
    (by rw [List.getElem_set_self (by simp; omega)])
    (fun j _ hja hjb => by
      rw [List.getElem_set_ne (Ne.symm hjb), List.getElem_set_ne (Ne.symm hja)])
  have h1 : List.Perm (mid ++ [xs[a]'(by omega)]) (xs[a]'(by omega) :: mid) := by simp
  have h2 : List.Perm (xs[b]'hb :: mid) (mid ++ [xs[b]'hb]) := by
    simpa using (List.perm_middle (l₁ := mid) (l₂ := []) (a := xs[b]'hb)).symm
  have hp : List.Perm (pre ++ (xs[b]'hb :: (mid ++ [xs[a]'(by omega)])) ++ suf)
      (pre ++ (xs[a]'(by omega) :: (mid ++ [xs[b]'hb])) ++ suf) :=
    (((h1.cons _).trans ((List.Perm.swap _ _ mid).trans (h2.cons _))).append_left pre).append_right
      suf
  exact (List.Perm.of_eq hsw).trans (hp.trans (List.Perm.of_eq hxs.symm))

public theorem swapClauseLits_perm {ar : List (BitVec 32)} {p sz a b : Nat}
    (ha : a < sz) (hb : b < sz) (hbd : p + 3 + sz ≤ ar.length) :
    let pa := p + 3 + a; let pb := p + 3 + b
    let ar' := (ar.set pa (ar[pb]'(by omega))).set pb (ar[pa]'(by omega))
    List.Perm (((ar'.drop (p + 3)).take sz).map BitVec.toNat)
      (((ar.drop (p + 3)).take sz).map BitVec.toNat) := by
  intro pa pb ar'
  have hlen1 : ((ar.drop (p + 3)).take sz).length = sz := by simp; omega
  have h1 : (ar'.drop (p + 3)).take sz =
      (((ar.drop (p + 3)).take sz).set a (((ar.drop (p + 3)).take sz)[b]'(by omega))).set b
        (((ar.drop (p + 3)).take sz)[a]'(by omega)) := by
    refine List.ext_getElem (by simp [ar']) fun j hj1 _ => ?_
    have hjsz : j < sz := by simp [ar'] at hj1; omega
    simp only [List.getElem_take, List.getElem_drop, ar', pa, pb]
    by_cases hjb : j = b
    · subst hjb; rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp; omega)]
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hjb)]
      by_cases hja : j = a
      · subst hja
        rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp; omega)]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hja)]
        simp only [List.getElem_take, List.getElem_drop]
  rw [h1]
  by_cases hlt : a < b
  · exact (list_set_swap_perm_lt ((ar.drop (p + 3)).take sz) hlt (by omega)).map BitVec.toNat
  · by_cases heq_ab : a = b
    · subst heq_ab
      have heq :
          (((ar.drop (p + 3)).take sz).set a (((ar.drop (p + 3)).take sz)[a]'(by omega))).set a
            (((ar.drop (p + 3)).take sz)[a]'(by omega)) =
          (ar.drop (p + 3)).take sz := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        by_cases hja : j = a
        · subst hja; simp
        · rw [List.getElem_set_ne (Ne.symm hja), List.getElem_set_ne (Ne.symm hja)]
      rw [heq]
    · have hgt : b < a := by omega
      have hswap :
          (((ar.drop (p + 3)).take sz).set a (((ar.drop (p + 3)).take sz)[b]'(by omega))).set b
            (((ar.drop (p + 3)).take sz)[a]'(by omega)) =
          (((ar.drop (p + 3)).take sz).set b (((ar.drop (p + 3)).take sz)[a]'(by omega))).set a
            (((ar.drop (p + 3)).take sz)[b]'(by omega)) := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        by_cases hjb : j = b
        · subst hjb; rw [List.getElem_set_self (by simp; omega), List.getElem_set_ne (by omega),
            List.getElem_set_self (by simp; omega)]
        · by_cases hja : j = a
          · subst hja; rw [List.getElem_set_ne (Ne.symm hjb),
              List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp; omega)]
          · rw [List.getElem_set_ne (Ne.symm hjb), List.getElem_set_ne (Ne.symm hja),
              List.getElem_set_ne (Ne.symm hja), List.getElem_set_ne (Ne.symm hjb)]
      rw [hswap]
      exact (list_set_swap_perm_lt ((ar.drop (p + 3)).take sz) hgt (by omega)).map BitVec.toNat

public theorem modifyClauseBody_preserves_arena {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar ar' : List (BitVec 32)} (halen : alen ≤ ar.length) (hlen_ar : ar'.length = ar.length)
    (ha : ArenaClausesInv F_cur cur_vars alen ar) {p : Nat} (hp : p ∈ arenaClauseRefs ar alen)
    (hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]?)
    (h2 : ar'[p + 2]? = ar[p + 2]?)
    (hperm : (arenaClauseLits ar' p).Perm (arenaClauseLits ar p)) :
    ArenaClausesInv F_cur cur_vars alen ar' ∧ ArenaPermEq alen ar ar' := by
  have hpwf := ha.refs_wf p hp
  have hne_out : ∀ r ∈ arenaClauseRefs ar alen, r ≠ p →
      (r + 3 + arenaClauseSize ar r ≤ p ∧ arenaNextOff ar alen r ≤ p) ∨
      (p + 3 + arenaClauseSize ar p ≤ arenaNextOff ar alen p ∧
        arenaNextOff ar alen p ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by have := arenaScanRefs_disjoint hr hp hlt
                       have := (ha.refs_wf r hr).2.2.1; omega,
        arenaScanRefs_disjoint hr hp hlt⟩
    · exact Or.inr ⟨hpwf.2.2.1, arenaScanRefs_disjoint hp hr hgt⟩
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr; by_cases hrc : r = p
    · subst r
      exact arenaNextOff_congr_block (hout p (Or.inl (by omega))) h2
        (fun i hi _ => hout i (Or.inr hi))
    · refine arenaNextOff_congr_block ?_ ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact hout r (Or.inl (by omega))
        · exact hout r (Or.inr (by omega))
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact hout (r + 2) (Or.inl (by omega))
        · exact hout (r + 2) (Or.inr (by omega))
      · intro idx _ hi2; rcases hne_out r hr hrc with ⟨_, hle⟩ | ⟨_, hgt⟩
        · exact hout idx (Or.inl (by omega))
        · exact hout idx (Or.inr (by have := (ha.refs_wf r hr).2.2.1; omega))
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen :=
    arenaClauseRefs_congr hnxt
  have hmeta : ∀ r ∈ arenaClauseRefs ar alen,
      arenaHdr ar' r = arenaHdr ar r ∧ arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r := fun r hr => by
    by_cases hrp : r = p
    · subst r; have h0 := hout p (Or.inl (by omega))
      exact ⟨by unfold arenaHdr; rw [h0],
        by unfold arenaClauseSize; rw [h2],
        by unfold arenaClauseGarb arenaHdr; rw [h0]⟩
    · rcases hne_out r hr hrp with ⟨_, _⟩ | ⟨_, _⟩
      · have h0 := hout r (Or.inl (by omega))
        have hs := hout (r + 2) (Or.inl (by omega))
        exact ⟨by unfold arenaHdr; rw [h0], by unfold arenaClauseSize; rw [hs],
          by unfold arenaClauseGarb arenaHdr; rw [h0]⟩
      · have h0 := hout r (Or.inr (by omega))
        have hs := hout (r + 2) (Or.inr (by omega))
        exact ⟨by unfold arenaHdr; rw [h0], by unfold arenaClauseSize; rw [hs],
          by unfold arenaClauseGarb arenaHdr; rw [h0]⟩
  have hperm_all : ∀ r ∈ arenaClauseRefs ar alen,
      (arenaClauseLits ar' r).Perm (arenaClauseLits ar r) := fun r hr => by
    by_cases hrp : r = p
    · subst r; exact hperm
    · have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by
        have := (ha.refs_wf r hr).2.2.1; have := (ha.refs_wf r hr).2.2.2.1; omega
      have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
        rw [(hmeta r hr).2.1, hlen_ar]; exact hbd1
      have heq := arenaClauseLits_eq_of_hold hbd1 hbd2 (hmeta r hr).2.1 fun j _ => by
        rcases hne_out r hr hrp with ⟨_, _⟩ | ⟨_, _⟩
        · exact hout (r + 3 + j) (Or.inl (by omega))
        · exact hout (r + 3 + j) (Or.inr (by omega))
      rw [heq]
  refine ⟨⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, hrefs, fun r hr =>
    ⟨(hmeta r hr).2.1, (hmeta r hr).2.2, hperm_all r hr⟩⟩
  · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
    rw [hnxt r hr, (hmeta r hr).2.1]; exact hwf
  · intro r hr hsh; rw [hrefs] at hr; rw [(hmeta r hr).1] at hsh
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh
    have hr3 := (ha.refs_wf r hr).1
    have hget_r : ar[r]? = some (arenaHdr ar r) := by
      unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := arenaNextOff_hits_sentinel hr3
      (by rw [hget_r, Option.getD_some]; exact hsh) ht1 ht2 hsent
    have hnxt_le := (ha.refs_wf r hr).2.2.2.1
    refine ⟨t0, by rw [(hmeta r hr).2.1]; exact ht0_lo, by omega, ?_⟩
    by_cases hrp : r = p
    · subst r; rw [hout t0 (Or.inr ht0_lo)]; exact ht0_sent
    · rcases hne_out r hr hrp with ⟨_, _⟩ | ⟨_, _⟩
      · rw [hout t0 (Or.inl (by omega))]; exact ht0_sent
      · rw [hout t0 (Or.inr (by have := (ha.refs_wf r hr).2.2.1; omega))]; exact ht0_sent
  · intro r hr hng l hl; rw [hrefs] at hr; rw [(hmeta r hr).2.2] at hng
    exact ha.lits_lt r hr hng l ((hperm_all r hr).mem_iff.mp hl)
  · intro r hr hng; rw [hrefs] at hr; rw [(hmeta r hr).2.2] at hng
    exact entails_of_mem_or_false (ha.entails r hr hng) fun l hl =>
      Or.inl ((hperm_all r hr).mem_iff.mpr hl)

public theorem arenaClausesInv_markGarb {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (halen : alen ≤ ar.length)
    (ha : ArenaClausesInv F_cur cur_vars alen ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar alen) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 0x00080000#32)
    arenaClauseRefs ar' alen = arenaClauseRefs ar alen ∧
    ArenaClausesInv F_cur cur_vars alen ar' ∧
    (ArenaVarsNodup alen ar → ArenaVarsNodup alen ar') ∧
    (∀ ll, LastLearnedWf alen ar ll → LastLearnedWf alen ar' ll) ∧
    (∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      arenaClauseLits ar' r = arenaClauseLits ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r) := by
  intro ar'
  have hcref_wf := ha.refs_wf cref href
  have har_len : cref < ar.length := by omega
  have hget_cref : ar[cref]? = some (arenaHdr ar cref) := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem har_len, Option.getD_some]
  have ha_cref : ar'[cref]? = some (arenaHdr ar cref ||| 0x00080000#32) :=
    List.getElem?_set_self har_len
  have hbits := bv32_or_garb_bits (arenaHdr ar cref)
  have hne_out : ∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      (r + 3 + arenaClauseSize ar r ≤ cref ∧ arenaNextOff ar alen r ≤ cref) ∨
      (cref + 3 ≤ arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by have := arenaScanRefs_disjoint hr href hlt
                       have := (ha.refs_wf r hr).2.2.1; omega,
        arenaScanRefs_disjoint hr href hlt⟩
    · exact Or.inr ⟨by omega, arenaScanRefs_disjoint href hr hgt⟩
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr; by_cases hrc : r = cref
    · subst r
      have h2eq : ar'[cref + 2]? = ar[cref + 2]? := List.getElem?_set_ne (by omega)
      have h1 : ¬ (cref + 3 > alen) := by omega
      have h2 : ¬ (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat > alen) := by
        unfold arenaClauseSize at hcref_wf; omega
      unfold arenaNextOff
      simp only [h1, ↓reduceIte, h2eq, h2, ha_cref, Option.getD_some, hbits.2.2]
      rw [show arenaHdr ar cref = ar[cref]?.getD 0#32 from rfl]
      split
      · exact arenaSkipShrk_congr fun i hi _ => List.getElem?_set_ne (by omega)
      · rfl
    · refine arenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc)) ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (ha.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
      · intro i _ _; rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact List.getElem?_set_ne (by omega)
        · have := (ha.refs_wf r hr).2.2.1; exact List.getElem?_set_ne (by omega)
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen := arenaClauseRefs_congr hnxt
  have hsz_eq : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseSize ar' r = arenaClauseSize ar r := by
    intro r hr; unfold arenaClauseSize; dsimp only [ar']
    by_cases hrc : r = cref
    · subst r; rw [List.getElem?_set_ne (by omega)]
    · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
      · have := (ha.refs_wf r hr).2.1; rw [List.getElem?_set_ne (by omega)]
      · rw [List.getElem?_set_ne (by omega)]
  have hgarb_cref : arenaClauseGarb ar' cref = true := by
    unfold arenaClauseGarb arenaHdr
    rw [ha_cref, Option.getD_some, bne_iff_ne]
    exact hbits.1
  have hoth : ∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      arenaClauseLits ar' r = arenaClauseLits ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r := fun r hr hne => by
    have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by
      have := (ha.refs_wf r hr).2.2.1; have := (ha.refs_wf r hr).2.2.2.1; omega
    have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq r hr, List.length_set]; exact hbd1
    refine ⟨arenaClauseLits_eq_of_hold hbd1 hbd2 (hsz_eq r hr) fun j _ => ?_, ?_⟩
    · rcases hne_out r hr hne with ⟨_, _⟩ | ⟨_, _⟩
      · exact List.getElem?_set_ne (by omega)
      · exact List.getElem?_set_ne (by omega)
    · unfold arenaClauseGarb arenaHdr; dsimp only [ar']
      rw [List.getElem?_set_ne (Ne.symm hne)]
  have ha' : ArenaClausesInv F_cur cur_vars alen ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
      rw [hnxt r hr, hsz_eq r hr]; exact hwf
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrc : r = cref
        · subst r; unfold arenaHdr at hsh ⊢
          simpa [ha_cref, hget_cref, hbits.2.2] using hsh
        · unfold arenaHdr at hsh ⊢; simpa [ar', List.getElem?_set_ne (Ne.symm hrc)] using hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
      have hget_r : ar[r]? = some (arenaHdr ar r) := by
        have hr3 := (ha.refs_wf r hr).1
        unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := arenaNextOff_hits_sentinel (ha.refs_wf r hr).1
        (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      have ht0_ne : t0 ≠ cref := by
        by_cases hrc : r = cref
        · subst r; have := (ha.refs_wf cref hr).2.1; omega
        · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · have := (ha.refs_wf r hr).2.1; omega
      refine ⟨t0, by rw [hsz_eq r hr]; exact ht0_lo,
        by have := (ha.refs_wf r hr).2.2.2.1; omega, ?_⟩
      dsimp only [ar']; rw [List.getElem?_set_ne ht0_ne.symm]; exact ht0_sent
    · intro r hr hng l hl; rw [hrefs] at hr
      have hne : r ≠ cref := fun h => by subst h; rw [hgarb_cref] at hng; cases hng
      rw [(hoth r hr hne).2] at hng; rw [(hoth r hr hne).1] at hl
      exact ha.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      have hne : r ≠ cref := fun h => by subst h; rw [hgarb_cref] at hng; cases hng
      rw [(hoth r hr hne).2] at hng; rw [(hoth r hr hne).1]
      exact ha.entails r hr hng
  refine ⟨hrefs, ha', fun hnd r hr hng => ?_, fun ll hll i hi => ?_, hoth⟩
  · rw [hrefs] at hr
    have hne : r ≠ cref := fun h => by subst h; rw [hgarb_cref] at hng; cases hng
    rw [(hoth r hr hne).2] at hng; rw [(hoth r hr hne).1]
    exact hnd r hr hng
  · rw [hrefs]; exact hll i hi

public theorem firstReducibleOk_of_refs {alen alen' : Nat} {fred : BitVec 64}
    {ar ar' : List (BitVec 32)}
    (hrefs : arenaClauseRefs ar' alen' = arenaClauseRefs ar alen)
    (hfrok : FirstReducibleOk alen fred ar) :
    FirstReducibleOk alen' fred ar' := by
  unfold FirstReducibleOk at hfrok ⊢
  rwa [hrefs]

public theorem arenaLargeSrchOk_markGarb {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} (halen : alen ≤ ar.length) (ha : ArenaClausesInv F_cur cur_vars alen ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar alen)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar alen) ar) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 0x00080000#32)
    arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := by
  intro ar'
  obtain ⟨hrefs, _, _, _, _⟩ := arenaClausesInv_markGarb halen ha href
  have hcref_wf := ha.refs_wf cref href
  have hlt : cref < ar.length := by omega
  have hdisj : ∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      (r + 3 + arenaClauseSize ar r ≤ cref) ∨
      (cref + 3 + arenaClauseSize ar cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · have := arenaScanRefs_disjoint hr href h1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint href hr h2; have := hcref_wf.2.2.1; omega
  have hgarb_c : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = true := by
    dsimp only [ar']; rw [List.getElem?_set_self hlt, Option.getD_some, bne_iff_ne]
    exact (bv32_or_garb_bits (arenaHdr ar cref)).1
  intro r hr hng; rw [hrefs] at hr
  by_cases hrc : r = cref
  · subst hrc; rw [hgarb_c] at hng; cases hng
  · have hne0 : cref ≠ r := Ne.symm hrc
    have hne1 : cref ≠ r + 1 := by
      rcases hdisj r hr hrc with h1 | h2
      · have := (ha.refs_wf r hr).2.1; omega
      · omega
    have hne2 : cref ≠ r + 2 := by
      rcases hdisj r hr hrc with h1 | h2
      · have := (ha.refs_wf r hr).2.1; omega
      · omega
    have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      dsimp only [ar'] at hng; rwa [List.getElem?_set_ne hne0] at hng
    have h0 := hsrch r hr hng0
    dsimp only [ar']
    rwa [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]

public theorem arenaLargeSrchOk_set_hdr_pres {F_cur : List (List Nat)} {cv alen cref : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen ar)
    (hcref : cref ∈ arenaClauseRefs ar alen)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen)
    (hout : ∀ idx, idx ≠ cref → ar'[idx]? = ar[idx]?)
    (hgb : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) =
      ((ar[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32)) :
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := by
  have hcref_wf := ha.refs_wf cref hcref
  intro r hr hng
  rw [hrefs] at hr
  have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    by_cases hrc : r = cref
    · subst hrc; rwa [hgb] at hng
    · rwa [hout r hrc] at hng
  have h0 := hsrch r hr hng0
  have hne1 : r + 1 ≠ cref := fun heq => by
    have hrc : r ≠ cref := by omega
    rcases Nat.lt_or_gt_of_ne hrc with h1 | h2
    · have := arenaScanRefs_disjoint hr hcref h1
      have := (ha.refs_wf r hr).2.1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint hcref hr h2
      have := hcref_wf.2.1; have := hcref_wf.2.2.1; omega
  have hne2 : r + 2 ≠ cref := fun heq => by
    have hrc : r ≠ cref := by omega
    rcases Nat.lt_or_gt_of_ne hrc with h1 | h2
    · have := arenaScanRefs_disjoint hr hcref h1
      have := (ha.refs_wf r hr).2.1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint hcref hr h2
      have := hcref_wf.2.1; have := hcref_wf.2.2.1; omega
  rwa [hout (r + 1) hne1, hout (r + 2) hne2]

public theorem arenaLargeSrchOk_disj_upd {F_cur : List (List Nat)} {cv alen cref : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen ar)
    (hcref : cref ∈ arenaClauseRefs ar alen)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen)
    (hout : ∀ idx, idx < cref ∨ cref + 3 + arenaClauseSize ar cref ≤ idx → ar'[idx]? = ar[idx]?)
    (hself : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      2 ≤ (ar'[cref + 1]?.getD 0#32).toNat ∧
      (ar'[cref + 1]?.getD 0#32).toNat < (ar'[cref + 2]?.getD 0#32).toNat) :
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := by
  have hcref_wf := ha.refs_wf cref hcref
  intro r hr hng
  rw [hrefs] at hr
  by_cases hrc : r = cref
  · subst hrc; exact hself hng
  · have hdisj : r + 3 + arenaClauseSize ar r ≤ cref ∨
        cref + 3 + arenaClauseSize ar cref ≤ r := by
      rcases Nat.lt_or_gt_of_ne hrc with h1 | h2
      · left; have := arenaScanRefs_disjoint hr hcref h1; have := (ha.refs_wf r hr).2.2.1; omega
      · right; have := arenaScanRefs_disjoint hcref hr h2; have := hcref_wf.2.2.1; omega
    have hr0 : ar'[r]? = ar[r]? := hout r (by
      rcases hdisj with h1 | h2
      · left; omega
      · right; exact h2)
    have hr1 : ar'[r + 1]? = ar[r + 1]? := hout (r + 1) (by
      rcases hdisj with h1 | h2
      · left; have := (ha.refs_wf r hr).2.1; omega
      · right; omega)
    have hr2 : ar'[r + 2]? = ar[r + 2]? := hout (r + 2) (by
      rcases hdisj with h1 | h2
      · left; have := (ha.refs_wf r hr).2.1; omega
      · right; omega)
    rw [hr0] at hng
    rw [hr1, hr2]
    exact hsrch r hr hng

public theorem arenaLargeSrchOk_append {alen alen' : Nat} {ar ar' : List (BitVec 32)}
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hrefs_bd : ∀ r ∈ arenaClauseRefs ar alen, r + 3 ≤ alen)
    (hrefs' : arenaClauseRefs ar' alen' = arenaClauseRefs ar alen ++ [alen])
    (hhold : ∀ i < alen, ar'[i]? = ar[i]?)
    (hsrch_new : (ar'[alen + 1]?.getD 0#32).toNat = 2)
    (hsz_new : 3 ≤ (ar'[alen + 2]?.getD 0#32).toNat) :
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen') ar' := by
  intro r hr hng
  rw [hrefs', List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · have hbd := hrefs_bd r hr
    rw [hhold r (by omega)] at hng
    rw [hhold (r + 1) (by omega), hhold (r + 2) (by omega)]
    exact hsrch r hr hng
  · rw [hsrch_new]; omega

end LeanQbe.T.Examples.Kissat.Proofs.Dense
