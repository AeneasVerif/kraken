/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail

/-!
# Shared Watch-Chain (`K1WChainCursor`), Relocation & Literal-Flip Lemmas (`Proofs.Kitten.K1Watch`)

Pure `FullMem`-free 2WL preservation, `K1WChainCursor`, `k1WatchSkip_cursor`,
`k1WatchKeep_preserves`, `k1WatchReloc_preserves`, `k1FlipFinish_preserves`, and shared watch
relocation helpers (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 0. Pure Arithmetic & `BitVec` Micro-Kit -/

private theorem k1_lt2_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 m))
private theorem k1_ofNat32_toNat {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem k1_ofNat32_ne_ff {n : Nat} (h : n < 2 ^ 32 - 1) :
    BitVec.ofNat 32 n ≠ 0xFFFFFFFF#32 := fun heq => by
  have ht := congrArg BitVec.toNat heq
  rw [k1_ofNat32_toNat (Nat.lt_trans h (by decide))] at ht
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_eq h (by decide)) ht
private theorem k1_lt_ff {n m : Nat} (hn : n < m) (hm : m < 2 ^ 32) : n < 2 ^ 32 - 1 :=
  Nat.lt_of_lt_of_le hn (Nat.le_sub_one_of_lt hm)
private theorem k1_mul2_div2 (n : Nat) : (2 * n) / 2 = n := Nat.mul_div_right n (by decide)
private theorem k1_mul2_succ_div2 (n : Nat) : (2 * n + 1) / 2 = n := by
  rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl
private theorem k1_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 b ▸ h)
private theorem k1_lt_2mul {a b : Nat} (h : a / 2 < b) : a < 2 * b :=
  Nat.mul_comm b 2 ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp h
private theorem k1_div2_even {n : Nat} (hm : n % 2 = 0) : 2 * (n / 2) = n := by
  have hd := Nat.div_add_mod n 2; rw [hm, Nat.add_zero] at hd; exact hd
private theorem k1_div2_odd {n : Nat} (hm : n % 2 = 1) : 2 * (n / 2) + 1 = n := by
  have hd := Nat.div_add_mod n 2; rw [hm] at hd; exact hd
private theorem k1_add_lt_of_le {a b c d e : Nat} (h1 : a < b) (h2 : b ≤ c) (h3 : d + c ≤ e) :
    d + a < e :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 h2) d) h3
private theorem k1_xor1_div2 (n : Nat) : (n ^^^ 1) / 2 = n / 2 := by
  rcases k1_nat_xor1_cases n with ⟨hm, hx⟩ | ⟨hm, hx⟩
  · rw [hx, ← k1_div2_even hm, k1_mul2_succ_div2, k1_mul2_div2]
  · rw [hx, ← k1_div2_odd hm, Nat.add_sub_cancel, k1_mul2_div2, k1_mul2_succ_div2]
private theorem k1_xor1_ne (n : Nat) : n ≠ n ^^^ 1 := by
  rcases k1_nat_xor1_cases n with ⟨_, hx⟩ | ⟨hm, hx⟩
  · rw [hx]; exact Nat.ne_of_lt (Nat.lt_succ_self n)
  · rw [hx]
    exact Nat.ne_of_gt
      (Nat.sub_lt (Nat.pos_of_ne_zero fun h => by rw [h] at hm; cases hm) (by decide))
private theorem k1_xor1_lt_2mul {a b : Nat} (h : a < 2 * b) : a ^^^ 1 < 2 * b :=
  k1_lt_2mul (k1_xor1_div2 a ▸ k1_div2_lt h)
private theorem k1_effV_lt31 {E : KittenSub} (hE : E.Valid) {n : Nat} (hn : n < 2 * E.effV) :
    n < 2 ^ 31 :=
  Nat.lt_of_lt_of_le hn
    (Nat.le_trans (Nat.mul_le_mul_left 2 (kittenSub_effV_bounds hE).2.1) (by decide))
private theorem k1_maxCl_lt31 {E : KittenSub} (hE : E.Valid) {n : Nat} (hn : n < 2 * E.maxCl) :
    n < 2 ^ 31 :=
  Nat.lt_of_lt_of_le hn
    (Nat.le_trans (Nat.mul_le_mul_left 2 (kittenSub_maxCl_bounds hE).2) (by decide))
private theorem k1_acap_lt32 {E : KittenSub} (hE : E.Valid) {n : Nat} (hn : n < E.acap) :
    n < 2 ^ 32 :=
  Nat.lt_trans hn (Nat.lt_trans (kittenSub_acap_bounds hE).2 (by decide))
private theorem k1_ite_len {α : Type} (c : Prop) [Decidable c] (xs ys : List α) {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n) : (if c then xs else ys).length = n := by
  by_cases hc : c <;> simp [hc, hx, hy]

/-! ## 1. Pure BitVec Mask, List Permutation & `vals` Helpers -/

public theorem k1_bv32_lt31_and_mask {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    x &&& 0x7FFFFFFF#32 = x ∧ x &&& 0x80000000#32 = 0#32 := by
  have h31 : x.getLsbD 31 = false := by simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hx
  have hne : ∀ i < 31, (0x7FFFFFFF#32).getLsbD i = true ∧ (0x80000000#32).getLsbD i = false := by
    decide
  refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  · rw [BitVec.getLsbD_and]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [(hne i h).1, Bool.and_true]
    · rw [h31, Bool.false_and]
  · rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [(hne i h).2, Bool.and_false]
    · rw [h31, Bool.false_and]

public theorem k1_bv32_or_bin_mask {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x ||| 0x80000000#32) &&& 0x7FFFFFFF#32 = x ∧
      (x ||| 0x80000000#32) &&& 0x80000000#32 = 0x80000000#32 := by
  have h := k1_bv32_lt31_and_mask hx
  exact ⟨by
    rw [BitVec.and_or_distrib_right, h.1,
      show (0x80000000#32 &&& 0x7FFFFFFF#32) = 0#32 from rfl, BitVec.or_zero],
    by
    rw [BitVec.and_or_distrib_right, h.2, BitVec.zero_or,
      show (0x80000000#32 &&& 0x80000000#32) = 0x80000000#32 from rfl]⟩

private theorem k1_count_set_eq {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (v a : α) :
    (xs.set i v).count a + (if xs[i] == a then 1 else 0) =
      xs.count a + (if v == a then 1 else 0) := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.count_cons, List.getElem_cons_zero]
      rw [Nat.add_right_comm]
    | succ i' =>
      simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
      rw [Nat.add_right_comm, ih (Nat.lt_of_succ_lt_succ hi), Nat.add_right_comm]

private theorem k1_list_swap_perm {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  rw [List.perm_iff_count]; intro a
  have h1 := k1_count_set_eq xs hi xs[j] a
  have h2 := k1_count_set_eq (xs.set i xs[j]) (i := j) (by rw [List.length_set]; exact hj) xs[i] a
  by_cases hij : i = j
  · subst hij; simp only [List.getElem_set_self] at h2
    exact (Nat.add_right_cancel h2).trans (Nat.add_right_cancel h1)
  · simp only [List.getElem_set_ne hij] at h2
    exact Nat.add_right_cancel (by
      rw [← Nat.add_assoc, h2, Nat.add_right_comm, h1, Nat.add_assoc,
        Nat.add_comm (if xs[j] == a then 1 else 0)] :
      ((xs.set i xs[j]).set j xs[i]).count a +
        ((if xs[j] == a then 1 else 0) + (if xs[i] == a then 1 else 0)) =
      xs.count a + ((if xs[j] == a then 1 else 0) + (if xs[i] == a then 1 else 0)))

private theorem k1_drop_take_set_swap {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    {off sz p q : Nat} (hp : p < sz) (hq : q < sz) (hbd : off + sz ≤ xs.length) :
    (((xs.set (off + p) (xs[off + q]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq off) hbd))).set
        (off + q) (xs[off + p]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hp off) hbd))).drop off
      |>.take sz).Perm ((xs.drop off).take sz) := by
  have hsub : sz ≤ xs.length - off := Nat.le_sub_of_add_le' hbd
  have hlen : ((xs.drop off).take sz).length = sz := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left hsub]
  have hp_len : p < ((xs.drop off).take sz).length := hlen.symm ▸ hp
  have hq_len : q < ((xs.drop off).take sz).length := hlen.symm ▸ hq
  have hp_ar : off + p < xs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hp off) hbd
  have hq_ar : off + q < xs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq off) hbd
  have h1 : (((xs.set (off + p) (xs[off + q]'hq_ar)).set (off + q)
      (xs[off + p]'hp_ar)).drop off).take sz =
      (((xs.drop off).take sz).set p (((xs.drop off).take sz)[q]'hq_len)).set q
        (((xs.drop off).take sz)[p]'hp_len) := by
    apply List.ext_getElem (by
      rw [List.length_take, List.length_drop, List.length_set, List.length_set, List.length_set,
        List.length_set, hlen, Nat.min_eq_left hsub])
    intro k hk1 _
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hkq : k = q
    · subst hkq; rw [List.getElem_set_self, List.getElem_set_self]
    · rw [List.getElem_set_ne (fun h => hkq (Nat.add_left_cancel h.symm)),
        List.getElem_set_ne (Ne.symm hkq)]
      by_cases hkp : k = p
      · subst hkp; rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (fun h => hkp (Nat.add_left_cancel h.symm)),
          List.getElem_set_ne (Ne.symm hkp), List.getElem_take, List.getElem_drop]
  rw [h1]; exact k1_list_swap_perm ((xs.drop off).take sz) hp_len hq_len

private theorem k1_drop_take_set_out {α : Type} (xs : List α) {off sz idx : Nat} (v : α)
    (hout : idx < off ∨ off + sz ≤ idx) :
    ((xs.set idx v).drop off).take sz = (xs.drop off).take sz := by
  apply List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_set])
  intro k hk1 _
  have hk_sz : k < sz := by
    simp only [List.length_take, List.length_drop, List.length_set] at hk1
    exact Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
  simp only [List.getElem_take, List.getElem_drop]
  rw [List.getElem_set_ne (hout.elim
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_sz off) h)))]

public theorem k1_vals_some {E : KittenSub} {ks : KittenState} (hsh : ks.ShapesOk E)
    {l : Nat} {v : BitVec 8} (hl : l < 2 * E.effV) (hv : ks.vals[l]?.getD 0#8 = v) :
    ks.vals[l]? = some v := by
  have hvl : l < ks.vals.length := hsh.vals_len.symm ▸ hl
  rw [List.getElem?_eq_getElem hvl, Option.getD_some] at hv
  rw [List.getElem?_eq_getElem hvl, hv]

/-! ## 2. Watch-Chain Lemmas & `kittenWatchStep` Preservation -/

public theorem k1_wchain_congr {wn1 wn2 : List (BitVec 32)} {hd : BitVec 32} {ws : List Nat}
    (hc : KittenWChain wn1 hd ws) (hcongr : ∀ w ∈ ws, wn1[w]? = wn2[w]?) :
    KittenWChain wn2 hd ws := by
  induction hc with
  | nil => exact KittenWChain.nil
  | @cons w ws hw _ ih =>
    have heq := hcongr w List.mem_cons_self
    rw [List.getElem?_eq_getElem hw] at heq
    have hw2 : w < wn2.length := (List.getElem?_eq_some_iff.mp heq.symm).1
    rw [List.getElem?_eq_getElem hw2] at heq
    have ih' := ih fun x hx => hcongr x (List.mem_cons_of_mem _ hx)
    rw [Option.some.inj heq] at ih'; exact KittenWChain.cons hw2 ih'

public theorem k1_wchain_lt_length {wn : List (BitVec 32)} {hd : BitVec 32} {ws : List Nat}
    (hc : KittenWChain wn hd ws) : ∀ w ∈ ws, w < wn.length := by
  induction hc with
  | nil => intro _ hm; nomatch hm
  | @cons w _ hw _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hmem; exact hw; exact ih x hmem

private theorem k1_wchain_cases {wn : List (BitVec 32)} {hd : BitVec 32} {ws : List Nat}
    (hc : KittenWChain wn hd ws) :
    (hd = 0xFFFFFFFF#32 ∧ ws = []) ∨
    (∃ w ws', ∃ (hw : w < wn.length),
      hd = BitVec.ofNat 32 w ∧ ws = w :: ws' ∧ KittenWChain wn (wn[w]'hw) ws') := by
  cases hc with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons w ws' hw ht => exact Or.inr ⟨w, ws', hw, rfl, rfl, ht⟩

public theorem k1_wchain_unique {wn : List (BitVec 32)} {hd : BitVec 32} {ws1 ws2 : List Nat}
    (hwn : wn.length < 2 ^ 32) (h1 : KittenWChain wn hd ws1) (h2 : KittenWChain wn hd ws2) :
    ws1 = ws2 := by
  induction h1 generalizing ws2 with
  | nil =>
    rcases k1_wchain_cases h2 with ⟨_, rfl⟩ | ⟨_, _, hw2, h2eq, _, _⟩
    · rfl
    · exact absurd h2eq.symm (k1_ofNat32_ne_ff (k1_lt_ff hw2 hwn))
  | @cons w1 ws1' hw1 _ ih =>
    rcases k1_wchain_cases h2 with ⟨h2eq, _⟩ | ⟨w2, ws2', hw2, h2eq, rfl, ht2⟩
    · exact absurd h2eq (k1_ofNat32_ne_ff (k1_lt_ff hw1 hwn))
    · have ht := congrArg BitVec.toNat h2eq
      rw [k1_ofNat32_toNat (Nat.lt_trans hw1 hwn), k1_ofNat32_toNat (Nat.lt_trans hw2 hwn)] at ht
      subst ht; exact congrArg (w1 :: ·) (ih ht2)

public theorem k1_wchain_getElem_of_eq {wn : List (BitVec 32)} {hd : BitVec 32} {ws : List Nat}
    (hc : KittenWChain wn hd ws) (hne : hd ≠ 0xFFFFFFFF#32) :
    ∃ w ws', ∃ (hw : w < wn.length), ws = w :: ws' ∧ hd = BitVec.ofNat 32 w ∧
      KittenWChain wn (wn[w]'hw) ws' := by
  rcases k1_wchain_cases hc with ⟨heq, _⟩ | ⟨w, ws', hw, rfl, rfl, htail⟩
  · exact absurd heq hne
  · exact ⟨w, ws', hw, rfl, rfl, htail⟩

public theorem k1_wchain_nil_iff {wn : List (BitVec 32)} {hd : BitVec 32} {ws : List Nat}
    (hwn : wn.length < 2 ^ 32) (hc : KittenWChain wn hd ws) :
    hd = 0xFFFFFFFF#32 → ws = [] := fun heq => by
  rcases k1_wchain_cases hc with ⟨_, rfl⟩ | ⟨_, _, hw, h2eq, _, _⟩
  · rfl
  · exact absurd (h2eq.symm.trans heq) (k1_ofNat32_ne_ff (k1_lt_ff hw hwn))

private theorem k1_list_flatten_set_append_perm {α : Type} (xs : List (List α)) {i : Nat}
    (hi : i < xs.length) (a : α) :
    (xs.set i (xs[i] ++ [a])).flatten.Perm (a :: xs.flatten) := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.flatten_cons, List.getElem_cons_zero, List.append_assoc]
      exact List.perm_middle
    | succ i' =>
      simp only [List.set_cons_succ, List.flatten_cons, List.getElem_cons_succ]
      exact (List.Perm.append_left x (ih (Nat.lt_of_succ_lt_succ hi))).trans List.perm_middle

private theorem k1_wchain_append {wn : List (BitVec 32)} {hd : BitVec 32} {ys : List Nat}
    (hwn : wn.length < 2 ^ 32) (hnd : ys.Nodup) (hc : KittenWChain wn hd ys)
    {w : Nat} (hw : w < wn.length) (hw_not : w ∉ ys) :
    let tl := match ys.getLast? with | none => 0xFFFFFFFF#32 | some u => BitVec.ofNat 32 u
    let hd' := if tl = 0xFFFFFFFF#32 then BitVec.ofNat 32 w else hd
    let wn' := (if tl = 0xFFFFFFFF#32 then wn else wn.set tl.toNat (BitVec.ofNat 32 w)).set w
      0xFFFFFFFF#32
    KittenWChain wn' hd' (ys ++ [w]) := by
  induction hc with
  | nil =>
    dsimp only [List.getLast?_nil, ite_true, List.nil_append]
    exact KittenWChain.cons (by rw [List.length_set]; exact hw)
      (by rw [List.getElem_set_self]; exact KittenWChain.nil)
  | @cons x xs hx htail ih =>
    cases xs with
    | nil =>
      have hne_ff := k1_ofNat32_ne_ff (k1_lt_ff hx hwn)
      have htn := k1_ofNat32_toNat (Nat.lt_trans hx hwn)
      have hwx : w ≠ x := fun h => hw_not (by simp [h])
      dsimp only [List.getLast?_singleton]
      simp only [hne_ff, ite_false, htn, List.cons_append, List.nil_append]
      refine KittenWChain.cons (by rw [List.length_set, List.length_set]; exact hx) ?_
      rw [List.getElem_set_ne hwx, List.getElem_set_self]
      exact KittenWChain.cons (by rw [List.length_set, List.length_set]; exact hw)
        (by rw [List.getElem_set_self]; exact KittenWChain.nil)
    | cons x' xs' =>
      have ih' := ih (List.nodup_cons.mp hnd).2 fun h => hw_not (List.mem_cons_of_mem _ h)
      obtain ⟨u, hu⟩ : ∃ u, (x' :: xs').getLast? = some u :=
        ⟨(x' :: xs').getLast (by simp), List.getLast?_eq_some_getLast _⟩
      have hu_mem := List.mem_of_getLast? hu
      have hu_lt := k1_wchain_lt_length htail u hu_mem
      have hne_ff := k1_ofNat32_ne_ff (k1_lt_ff hu_lt hwn)
      have htn := k1_ofNat32_toNat (Nat.lt_trans hu_lt hwn)
      have hxu : x ≠ u := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hu_mem)
      have hxw : x ≠ w := fun h => hw_not (by simp [h])
      dsimp only at ih' ⊢
      rw [show (x :: x' :: xs').getLast? = (x' :: xs').getLast? from rfl, hu]; rw [hu] at ih'
      simp only [hne_ff, ite_false, htn] at ih' ⊢
      refine KittenWChain.cons (by rw [List.length_set, List.length_set]; exact hx) ?_
      rw [List.getElem_set_ne hxw.symm, List.getElem_set_ne hxu.symm]; exact ih'

public theorem kittenWatchStep0_preserves_shapes {E : KittenSub} {ks : KittenState}
    (h : ks.ShapesOk E) (w l vo : BitVec 32) : (kittenWatchStep0 ks w l vo).ShapesOk E :=
  { h with
    whead_len := k1_ite_len _ _ _ (by rw [List.length_set, h.whead_len]) h.whead_len
    wnext_len := by
      dsimp only [kittenWatchStep0]; rw [List.length_set]
      exact k1_ite_len _ _ _ h.wnext_len (by rw [List.length_set, h.wnext_len])
    wblit_len := by simp [kittenWatchStep0, h.wblit_len]
    wtail_len := by simp [kittenWatchStep0, h.wtail_len] }

public theorem kittenWatchStep_preserves_shapes {E : KittenSub} {ks : KittenState}
    (h : ks.ShapesOk E) (cid l0 l1 : BitVec 32) :
    (kittenWatchStep ks cid l0 l1).ShapesOk E :=
  kittenWatchStep0_preserves_shapes (kittenWatchStep0_preserves_shapes h _ _ _) _ _ _

public theorem kittenWatchStep_clausesOk {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hc : KittenClausesOk E P ks) (cid l0 l1 : BitVec 32) :
    KittenClausesOk E P (kittenWatchStep ks cid l0 l1) := by
  dsimp only [kittenWatchStep, kittenWatchStep0]; exact kittenClausesOk_cast hc

public theorem kittenWatchStep_assignOk {P : (Nat → Bool) → Prop} {ks : KittenState}
    (ha : KittenBaseAssignOk P ks) (cid l0 l1 : BitVec 32) :
    KittenBaseAssignOk P (kittenWatchStep ks cid l0 l1) := kittenBaseAssignOk_cast ha

public theorem kittenWatchStep_trailSynced {ks : KittenState} (hs : KittenTrailSynced ks)
    (cid l0 l1 : BitVec 32) : KittenTrailSynced (kittenWatchStep ks cid l0 l1) :=
  kittenTrailSynced_cast hs

public theorem kittenWatchStep_reasonOk {ks : KittenState} (hr : KittenReasonOk ks)
    (cid l0 l1 : BitVec 32) : KittenReasonOk (kittenWatchStep ks cid l0 l1) := fun i hi => by
  dsimp only [kittenWatchStep, kittenWatchStep0, kittenClauseLits, kittenClauseOff,
    kittenClauseSize] at hi ⊢
  exact hr i hi

private theorem k1_list_flatten_nodup_getElem {α : Type} :
    ∀ {xs : List (List α)}, xs.flatten.Nodup → ∀ {i : Nat} (hi : i < xs.length),
      (xs[i]'hi).Nodup ∧ ∀ j, j ≠ i → (hj : j < xs.length) → ∀ a ∈ xs[i]'hi, a ∉ xs[j]'hj
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: tl, hnd, 0, _hi => by
    have ha := List.nodup_append.mp (by simpa using hnd)
    refine ⟨ha.1, fun j hne hj a hai haj => ?_⟩
    cases j with
    | zero => exact hne rfl
    | succ j' =>
      have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
      exact ha.2.2 a hai a (List.mem_flatten.mpr ⟨tl[j'], List.getElem_mem hj', haj⟩) rfl
  | x :: tl, hnd, i + 1, hi => by
    have ha := List.nodup_append.mp (by simpa using hnd)
    have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
    have ihr := k1_list_flatten_nodup_getElem ha.2.1 hi'
    refine ⟨ihr.1, fun j hne hj a hai haj => ?_⟩
    cases j with
    | zero => exact ha.2.2 a haj a (List.mem_flatten.mpr ⟨tl[i], List.getElem_mem hi', hai⟩) rfl
    | succ j' =>
      exact ihr.2 j' (fun h => hne (congrArg Nat.succ h)) (Nat.lt_of_succ_lt_succ hj) a hai haj

private def K1ChainsWc (ks : KittenState) (chains : List (List Nat)) : Prop :=
  ∀ x < 2 * ks.nv.toNat,
    KittenWChain ks.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]?.getD []) ∧
    ks.wtail[x]?.getD 0xFFFFFFFF#32 = match (chains[x]?.getD []).getLast? with
      | none => 0xFFFFFFFF#32 | some u => BitVec.ofNat 32 u

private def K1ChainsBnd (ks : KittenState) (chains : List (List Nat)) (wslot : Nat → Nat) : Prop :=
  ∀ x < 2 * ks.nv.toNat, ∀ u ∈ chains[x]?.getD [],
    u < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (u / 2) ∧
    (ks.arena[kittenClauseOff ks (u / 2) + wslot u]?.getD 0#32).toNat = x ∧
    let wb := ks.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
    bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (u / 2) ∧
    ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (u / 2) = 2) ∧
    (kittenClauseSize ks (u / 2) = 2 →
      bv = (ks.arena[kittenClauseOff ks (u / 2) + (wslot u ^^^ 1)]?.getD 0#32).toNat)

private theorem kittenWatchStep0_preserves_watches_with {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    {chains : List (List Nat)} {wslot : Nat → Nat}
    (hlen : chains.length = 2 * ks.nv.toNat) (hnd : chains.flatten.Nodup)
    (hwsum : ∀ cid < ks.nc.toNat, wslot (2 * cid) + wslot (2 * cid + 1) = 1)
    (hwc : K1ChainsWc ks chains) (hbnd : K1ChainsBnd ks chains wslot)
    {w l ot : BitVec 32} (hw_nc : w.toNat < 2 * ks.nc.toNat) (hw_max : ks.nc.toNat ≤ E.maxCl)
    (hnv : ks.nv.toNat ≤ E.effV) (hl : l.toNat < 2 * ks.nv.toNat) (hot : ot.toNat < 2 * ks.nv.toNat)
    (hot_mem : ot.toNat ∈ kittenClauseLits ks (w.toNat / 2))
    (hot_bin : kittenClauseSize ks (w.toNat / 2) = 2 →
      ot.toNat =
        (ks.arena[kittenClauseOff ks (w.toNat / 2) + (wslot w.toNat ^^^ 1)]?.getD 0#32).toNat)
    (hsz : 2 ≤ kittenClauseSize ks (w.toNat / 2))
    (hlit : (ks.arena[kittenClauseOff ks (w.toNat / 2) + wslot w.toNat]?.getD 0#32).toNat = l.toNat)
    (hfresh : w.toNat ∉ chains.flatten) :
    let bf := if kittenClauseSize ks (w.toNat / 2) = 2 then 0x80000000#32 else 0#32
    let ks' := kittenWatchStep0 ks w l (ot ||| bf)
    let chains' := chains.set l.toNat (chains[l.toNat]'(by rw [hlen]; exact hl) ++ [w.toNat])
    chains'.length = 2 * ks'.nv.toNat ∧ chains'.flatten.Nodup ∧
    (∀ cid < ks'.nc.toNat, wslot (2 * cid) + wslot (2 * cid + 1) = 1) ∧
    K1ChainsWc ks' chains' ∧ K1ChainsBnd ks' chains' wslot ∧
    (∀ u, u ∈ chains'.flatten ↔ u = w.toNat ∨ u ∈ chains.flatten) := by
  intro bf ks' chains'
  have hl_ch : l.toNat < chains.length := hlen.symm ▸ hl
  have hwi_len : w.toNat < ks.wnext.length :=
    hsh.wnext_len.symm ▸ Nat.lt_of_lt_of_le hw_nc (Nat.mul_le_mul_left 2 hw_max)
  have hwbi_len : w.toNat < ks.wblit.length :=
    hsh.wblit_len.symm ▸ Nat.lt_of_lt_of_le hw_nc (Nat.mul_le_mul_left 2 hw_max)
  have hwh_len : l.toNat < ks.whead.length :=
    hsh.whead_len.symm ▸ Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv)
  have hwt_len : l.toNat < ks.wtail.length :=
    hsh.wtail_len.symm ▸ Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv)
  have hwn_32 : ks.wnext.length < 2 ^ 32 :=
    hsh.wnext_len.symm ▸ Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (kittenSub_maxCl_bounds hE).2) (by decide)
  have hnd_get := k1_list_flatten_nodup_getElem hnd hl_ch
  have hot31 := k1_effV_lt31 hE (Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left 2 hnv))
  have hm1 := k1_bv32_lt31_and_mask hot31; have hm2 := k1_bv32_or_bin_mask hot31
  refine ⟨by simp [chains', ks', kittenWatchStep0, hlen],
    (k1_list_flatten_set_append_perm chains hl_ch w.toNat).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨hfresh, hnd⟩),
    hwsum, ?_, ?_,
    fun u => by rw [(k1_list_flatten_set_append_perm chains hl_ch w.toNat).mem_iff, List.mem_cons]⟩
  · intro x hx; change x < 2 * ks.nv.toNat at hx
    have hx_ch : x < chains.length := hlen.symm ▸ hx
    have hcl_x : x < chains'.length := by simp [chains', hx_ch]
    have hch_old := (hwc x hx).1; have htl_old := (hwc x hx).2
    rw [List.getElem?_eq_getElem hx_ch, Option.getD_some] at hch_old htl_old
    rw [List.getElem?_eq_getElem hcl_x, Option.getD_some]
    have htl_l := (hwc l.toNat hl).2
    rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at htl_l
    have hw_bn : BitVec.ofNat 32 w.toNat = w := by simp
    by_cases hxl : x = l.toNat
    · subst hxl; simp only [chains', List.getElem_set_self]
      have hwc_l := k1_wchain_append hwn_32 hnd_get.1 hch_old hwi_len
        fun hm => hfresh (List.mem_flatten.mpr ⟨chains[l.toNat], List.getElem_mem hl_ch, hm⟩)
      have hhd_eq : ks'.whead[l.toNat]?.getD 0xFFFFFFFF#32 =
          if ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then BitVec.ofNat 32 w.toNat
          else ks.whead[l.toNat]?.getD 0xFFFFFFFF#32 := by
        dsimp only [ks', kittenWatchStep0]
        by_cases hc : ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
        · rw [ite_eq_left hc, ite_eq_left hc, List.getElem?_set_self hwh_len, Option.getD_some,
            hw_bn]
        · rw [ite_eq_right hc, ite_eq_right hc]
      exact ⟨by
        rw [hhd_eq, show ks'.wnext = (if ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then
          ks.wnext else ks.wnext.set (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat
            (BitVec.ofNat 32 w.toNat)).set w.toNat 0xFFFFFFFF#32 by
          dsimp only [ks', kittenWatchStep0]; rw [hw_bn], htl_l]; exact hwc_l,
        by rw [List.getLast?_concat]
           simp [ks', kittenWatchStep0, List.getElem?_set_self hwt_len, hw_bn]⟩
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)]
      have hwh_x : ks'.whead[x]?.getD 0xFFFFFFFF#32 = ks.whead[x]?.getD 0xFFFFFFFF#32 := by
        dsimp only [ks', kittenWatchStep0]
        by_cases hc : ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
        · rw [ite_eq_left hc, List.getElem?_set_ne (Ne.symm hxl)]
        · rw [ite_eq_right hc]
      refine ⟨?_, by
        dsimp only [ks', kittenWatchStep0]; rw [List.getElem?_set_ne (Ne.symm hxl), htl_old]⟩
      rw [hwh_x]
      refine k1_wchain_congr hch_old fun u hu => ?_
      have hune : u ≠ w.toNat := fun heq => hfresh
        (heq ▸ List.mem_flatten.mpr ⟨chains[x], List.getElem_mem hx_ch, hu⟩)
      dsimp only [ks', kittenWatchStep0]; rw [List.getElem?_set_ne hune.symm]
      by_cases hc : ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc]
        have htl_u_ne : (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat ≠ u := by
          cases hlast : (chains[l.toNat]'hl_ch).getLast? with
          | none => rw [hlast] at htl_l; exact absurd htl_l hc
          | some tl_u =>
            have htl_mem := List.mem_of_getLast? hlast
            have htl_lt := k1_wchain_lt_length (hwc l.toNat hl).1 tl_u
              (by simpa [List.getElem?_eq_getElem hl_ch] using htl_mem)
            rw [hlast] at htl_l; rw [htl_l, k1_ofNat32_toNat (Nat.lt_trans htl_lt hwn_32)]
            intro h; subst h; exact hnd_get.2 x hxl hx_ch tl_u htl_mem hu
        exact (List.getElem?_set_ne htl_u_ne).symm
  · intro x hx u hu; change x < 2 * ks.nv.toNat at hx
    have hx_ch : x < chains.length := hlen.symm ▸ hx
    have hcl_x : x < chains'.length := by simp [chains', hx_ch]
    rw [List.getElem?_eq_getElem hcl_x, Option.getD_some] at hu
    have hold_case : u ∈ chains[x]'hx_ch → u < 2 * ks'.nc.toNat ∧ 2 ≤ kittenClauseSize ks' (u / 2) ∧
        (ks'.arena[kittenClauseOff ks' (u / 2) + wslot u]?.getD 0#32).toNat = x ∧
        let wb := ks'.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
        bv < 2 * ks'.nv.toNat ∧ bv ∈ kittenClauseLits ks' (u / 2) ∧
        ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks' (u / 2) = 2) ∧
        (kittenClauseSize ks' (u / 2) = 2 →
          bv = (ks'.arena[kittenClauseOff ks' (u / 2) + (wslot u ^^^ 1)]?.getD 0#32).toNat) :=
        fun hu_old => by
      obtain ⟨h1, h2, h3, h4⟩ :=
        hbnd x hx u (by simpa [List.getElem?_eq_getElem hx_ch] using hu_old)
      have hune : u ≠ w.toNat := fun heq => hfresh
        (heq ▸ List.mem_flatten.mpr ⟨chains[x], List.getElem_mem hx_ch, hu_old⟩)
      exact ⟨h1, h2, h3,
        by rwa [show ks'.wblit[u]? = ks.wblit[u]? from List.getElem?_set_ne hune.symm]⟩
    by_cases hxl : x = l.toNat
    · subst hxl; simp only [chains', List.getElem_set_self] at hu
      rcases List.mem_append.mp hu with hu_old | hu_new
      · exact hold_case hu_old
      · simp only [List.mem_singleton] at hu_new; subst hu_new
        refine ⟨hw_nc, hsz, hlit, ?_⟩
        dsimp only; rw [show ks'.wblit[w.toNat]?.getD 0#32 = ot ||| bf by
          simp [ks', kittenWatchStep0, List.getElem?_set_self hwbi_len]]
        by_cases hb2 : kittenClauseSize ks (w.toNat / 2) = 2
        · rw [show bf = 0x80000000#32 by simp [bf, hb2], hm2.1, hm2.2]
          exact ⟨hot, hot_mem, ⟨fun _ => hb2, fun _ => by decide⟩, fun _ => hot_bin hb2⟩
        · rw [show bf = 0#32 by simp [bf, hb2], BitVec.or_zero, hm1.1, hm1.2]
          exact ⟨hot, hot_mem, ⟨fun h => absurd rfl h, fun h => absurd h hb2⟩,
            fun h => absurd h hb2⟩
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)] at hu; exact hold_case hu

public theorem kittenWatchStep_preserves_watches {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    (hw : KittenWatchesOk ks) {cid l0 l1 : BitVec 32} (hc_lt : cid.toNat < ks.nc.toNat)
    (hc_max : ks.nc.toNat ≤ E.maxCl) (hnv : ks.nv.toNat ≤ E.effV)
    (hl0 : l0.toNat < 2 * ks.nv.toNat) (hl1 : l1.toNat < 2 * ks.nv.toNat)
    (hsz : 2 ≤ kittenClauseSize ks cid.toNat)
    (hl0_mem : l0.toNat ∈ kittenClauseLits ks cid.toNat)
    (hl1_mem : l1.toNat ∈ kittenClauseLits ks cid.toNat)
    (hlit0 : (ks.arena[kittenClauseOff ks cid.toNat]?.getD 0#32).toNat = l0.toNat)
    (hlit1 : (ks.arena[kittenClauseOff ks cid.toNat + 1]?.getD 0#32).toNat = l1.toNat)
    (hfwd : ∀ chains : List (List Nat), chains.length = 2 * ks.nv.toNat → chains.flatten.Nodup →
      (∀ x < 2 * ks.nv.toNat,
        KittenWChain ks.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]?.getD []) ∧
        ks.wtail[x]?.getD 0xFFFFFFFF#32 =
          match (chains[x]?.getD []).getLast? with
          | none => 0xFFFFFFFF#32 | some w => BitVec.ofNat 32 w) →
      2 * cid.toNat ∉ chains.flatten ∧ 2 * cid.toNat + 1 ∉ chains.flatten) :
    KittenWatchesOk (kittenWatchStep ks cid l0 l1) := by
  have hnc_le := Nat.le_trans hc_max (kittenSub_maxCl_bounds hE).2
  obtain ⟨chains, wslot, hlen, hnd, hwsum, hwc, hbnd⟩ := hw
  obtain ⟨hf0, hf1⟩ := hfwd chains hlen hnd hwc
  have hw0 := k1_bv32_cid_w0 hc_lt hnc_le; have hw1 := k1_bv32_cid_w1 hc_lt hnc_le
  let w0 := cid <<< 1; let w1 := w0 ||| 1#32
  have hdiv0 : w0.toNat / 2 = cid.toNat := hw0.1 ▸ k1_mul2_div2 cid.toNat
  have hdiv1 : w1.toNat / 2 = cid.toNat := hw1.1 ▸ k1_mul2_succ_div2 cid.toNat
  let wslot' : Nat → Nat := fun u => if u / 2 = cid.toNat then u % 2 else wslot u
  have hwsum' : ∀ c < ks.nc.toNat, wslot' (2 * c) + wslot' (2 * c + 1) = 1 := fun c hc => by
    dsimp only [wslot']; rw [k1_mul2_div2, k1_mul2_succ_div2]
    by_cases hcc : c = cid.toNat
    · subst hcc; simp [Nat.mul_mod_right]
    · simp only [hcc, ↓reduceIte]; exact hwsum c hc
  have hws0 : wslot' w0.toNat = 0 := by
    dsimp only [wslot']; rw [ite_eq_left hdiv0, hw0.1, Nat.mul_mod_right]
  have hws1 : wslot' w1.toNat = 1 := by
    dsimp only [wslot']; rw [ite_eq_left hdiv1, hw1.1, Nat.mul_add_mod]
  have hbnd_ws : K1ChainsBnd ks chains wslot' := by
    intro x hx u hu
    have hch_x : x < chains.length := hlen.symm ▸ hx
    have hu_flat : u ∈ chains.flatten := List.mem_flatten.mpr
      ⟨chains[x], List.getElem_mem hch_x, by simpa [List.getElem?_eq_getElem hch_x] using hu⟩
    have hune : u / 2 ≠ cid.toNat := fun h => by
      have hd := Nat.div_add_mod u 2; rw [h] at hd
      rcases Nat.mod_two_eq_zero_or_one u with hm | hm
      · rw [hm, Nat.add_zero] at hd; exact hf0 (hd ▸ hu_flat)
      · rw [hm] at hd; exact hf1 (hd ▸ hu_flat)
    simpa only [show wslot' u = wslot u by simp only [wslot', hune, ↓reduceIte]] using
      hbnd x hx u hu
  have hstep0 := kittenWatchStep0_preserves_watches_with hE hsh hlen hnd hwsum' hwc hbnd_ws
    (w := w0) (l := l0) (ot := l1) hw0.2 hc_max hnv hl0 hl1 (hdiv0.symm ▸ hl1_mem)
    (fun _ => by rw [hdiv0, hws0]; exact hlit1.symm)
    (hdiv0.symm ▸ hsz) (by rw [hdiv0, hws0]; exact hlit0) (hw0.1.symm ▸ hf0)
  have hsh0 := kittenWatchStep0_preserves_shapes hsh w0 l0
    (l1 ||| (if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32))
  have h1 := kittenWatchStep0_preserves_watches_with hE hsh0 hstep0.1 hstep0.2.1 hstep0.2.2.1
    hstep0.2.2.2.1 hstep0.2.2.2.2.1 (w := w1) (l := l1) (ot := l0) hw1.2
    hc_max (by dsimp only [kittenWatchStep0]; exact hnv) hl1 hl0
    (by
      dsimp only [kittenWatchStep0, kittenClauseLits, kittenClauseOff, kittenClauseSize]
      rwa [hdiv1])
    (fun _ => by dsimp only [kittenWatchStep0, kittenClauseOff]; rw [hdiv1, hws1]; exact hlit0.symm)
    (by dsimp only [kittenWatchStep0, kittenClauseSize]; rwa [hdiv1])
    (by dsimp only [kittenWatchStep0, kittenClauseOff]; rw [hdiv1, hws1]; exact hlit1)
    (fun hm => by
      rcases (hstep0.2.2.2.2.2 w1.toNat).mp hm with h | h
      · rw [hw0.1, hw1.1] at h; exact Nat.ne_of_gt (Nat.lt_succ_self _) h
      · exact hf1 (hw1.1 ▸ h))
  have hbf : (if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32) =
      if ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2
      then 0x80000000#32 else 0#32 := by rw [hdiv0]; rfl
  have hcl1 : kittenClauseSize (kittenWatchStep0 ks w0 l0
      (l1 ||| if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32))
      (w1.toNat / 2) = kittenClauseSize ks (w0.toNat / 2) := by
    dsimp only [kittenClauseSize, kittenWatchStep0]; rw [hdiv0, hdiv1]
  rw [hcl1] at h1
  let chains1 := chains.set l0.toNat (chains[l0.toNat]'(hlen.symm ▸ hl0) ++ [w0.toNat])
  refine ⟨chains1.set l1.toNat (chains1[l1.toNat]'(by simp [chains1, hlen, hl1]) ++ [w1.toNat]),
    wslot', ?_⟩
  simpa only [kittenWatchStep, ← hbf] using ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩

/-! ## 3. `K1WChainCursor`, Relocation, & Literal-Flip Preservation -/

private theorem k1_list_flatten_set_sub_perm {α : Type} (xs : List (List α)) {l : Nat}
    (hi : l < xs.length) (done todo' : List α) (w0 : α)
    (heq : xs[l]'hi = done ++ w0 :: todo') :
    xs.flatten.Perm (w0 :: (xs.set l (done ++ todo')).flatten) := by
  induction xs generalizing l with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x tl ih => cases l with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      simp only [List.set_cons_zero, List.flatten_cons, heq, List.append_assoc]
      exact List.perm_middle
    | succ l' =>
      simp only [List.getElem_cons_succ] at heq
      simp only [List.set_cons_succ, List.flatten_cons]
      exact ((ih (Nat.lt_of_succ_lt_succ hi) heq).append_left x).trans List.perm_middle

private theorem k1_wchain_bypass {wn : List (BitVec 32)} {hd nxt : BitVec 32}
    {pfx : List Nat} {u w0 : Nat} {todo' : List Nat}
    (hc : KittenWChain wn hd (pfx ++ u :: w0 :: todo')) (hnd : (pfx ++ u :: w0 :: todo').Nodup)
    (hu : u < wn.length) (hw0 : w0 < wn.length) (hnxt : wn[w0]'hw0 = nxt) :
    KittenWChain (wn.set u nxt) hd (pfx ++ [u] ++ todo') := by
  induction pfx generalizing hd with
  | nil =>
    simp only [List.nil_append, List.singleton_append] at hc hnd ⊢
    rcases k1_wchain_cases hc with ⟨_, hc_nil⟩ | ⟨u', ws1, hu', hhd, hcons, htail⟩
    · cases hc_nil
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons; subst hhd
      rcases k1_wchain_cases htail with ⟨_, hnil⟩ | ⟨w', ws2, hw', _, hcons2, htail2⟩
      · cases hnil
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons2
        have hu_nt : u ∉ todo' := fun h => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ h)
        have htail_c : KittenWChain (wn.set u nxt) nxt todo' := by
          rw [← hnxt]
          exact k1_wchain_congr htail2 fun y hy =>
            (List.getElem?_set_ne (fun h : u = y => hu_nt (h ▸ hy))).symm
        exact KittenWChain.cons (by rw [List.length_set]; exact hu)
          (by rw [List.getElem_set_self]; exact htail_c)
  | cons x xs ih =>
    simp only [List.cons_append] at hc hnd ⊢
    rcases k1_wchain_cases hc with ⟨_, hc_nil⟩ | ⟨x', ws1, hx', hhd, hcons, htail⟩
    · cases hc_nil
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons; subst hhd
      have hnd_x := List.nodup_cons.mp hnd
      have hxu : x ≠ u := fun h => hnd_x.1 (h ▸ List.mem_append_right xs List.mem_cons_self)
      have hxs_s : x < (wn.set u nxt).length := by rw [List.length_set]; exact hx'
      have ih' := ih htail hnd_x.2
      rw [← List.getElem_set_ne hxu.symm hxs_s] at ih'; exact KittenWChain.cons hxs_s ih'

public structure K1WChainCursor (ks : KittenState) (l : Nat) (chains : List (List Nat))
    (wslot : Nat → Nat) (done todo : List Nat) (prev w : BitVec 32) : Prop where
  len_eq : chains.length = 2 * ks.nv.toNat
  nodup : chains.flatten.Nodup
  wslot_sum : ∀ cid < ks.nc.toNat, wslot (2 * cid) + wslot (2 * cid + 1) = 1
  chain_l : chains[l]?.getD [] = done ++ todo
  chains_wc : ∀ x < 2 * ks.nv.toNat,
    KittenWChain ks.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]?.getD []) ∧
    ks.wtail[x]?.getD 0xFFFFFFFF#32 =
      match (chains[x]?.getD []).getLast? with
      | none => 0xFFFFFFFF#32
      | some u => BitVec.ofNat 32 u
  chains_bnd : ∀ x < 2 * ks.nv.toNat, ∀ u ∈ chains[x]?.getD [],
    u < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (u / 2) ∧
    (ks.arena[kittenClauseOff ks (u / 2) + wslot u]?.getD 0#32).toNat = x ∧
    let wb := ks.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
    bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (u / 2) ∧
    ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (u / 2) = 2) ∧
    (kittenClauseSize ks (u / 2) = 2 →
      bv = (ks.arena[kittenClauseOff ks (u / 2) + (wslot u ^^^ 1)]?.getD 0#32).toNat)
  tail_wc : KittenWChain ks.wnext w todo
  prev_rel : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧ ks.whead[l]?.getD 0xFFFFFFFF#32 = w) ∨
    (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
      u < ks.wnext.length ∧ ks.wnext[u]?.getD 0xFFFFFFFF#32 = w)

public theorem K1WChainCursor.watchesOk {ks : KittenState} {l : Nat} {chains : List (List Nat)}
    {wslot : Nat → Nat} {done todo : List Nat} {prev w : BitVec 32}
    (wc : K1WChainCursor ks l chains wslot done todo prev w) : KittenWatchesOk ks :=
  ⟨chains, wslot, wc.len_eq, wc.nodup, wc.wslot_sum, wc.chains_wc, wc.chains_bnd⟩

public theorem K1WChainCursor.init {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    (hnv : ks.nv.toNat ≤ E.effV) (hw : KittenWatchesOk ks) {l : Nat} (hl : l < 2 * ks.nv.toNat) :
    ∃ chains wslot, K1WChainCursor ks l chains wslot [] (chains[l]?.getD []) 0xFFFFFFFF#32
      (ks.whead[l]?.getD 0#32) := by
  have _ := hE; obtain ⟨chains, wslot, hlen, hnd, hwsum, hwc, hbnd⟩ := hw
  have hwh_eq : ks.whead[l]?.getD 0#32 = ks.whead[l]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem (hsh.whead_len.symm ▸ Nat.lt_of_lt_of_le hl
      (Nat.mul_le_mul_left 2 hnv))]; rfl
  rw [hwh_eq]
  exact ⟨chains, wslot, hlen, hnd, hwsum, rfl, hwc, hbnd, (hwc l hl).1, Or.inl ⟨rfl, rfl, rfl⟩⟩

private theorem k1_getLast?_append_cons {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys).getLast? = (y :: ys).getLast? := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    cases htl : tl ++ y :: ys with
    | nil => cases tl <;> simp at htl
    | cons a as =>
      change (x :: (tl ++ y :: ys)).getLast? = (y :: ys).getLast?
      rw [htl, List.getLast?_cons_cons, ← htl, ih]

private theorem k1_wslot_partner {wslot : Nat → Nat} {w0 : Nat}
    (hsum : wslot (2 * (w0 / 2)) + wslot (2 * (w0 / 2) + 1) = 1) :
    wslot w0 < 2 ∧ wslot (w0 ^^^ 1) = wslot w0 ^^^ 1 := by
  have hfin : ∀ a b : Nat, a + b = 1 → a < 2 ∧ b = a ^^^ 1 := fun a b hab => by
    cases a with
    | zero => rw [Nat.zero_add] at hab; exact ⟨by decide, hab⟩
    | succ a' =>
      cases a' with
      | zero =>
        rw [Nat.add_comm] at hab
        exact ⟨by decide, Nat.add_right_cancel (hab.trans (Nat.zero_add 1).symm)⟩
      | succ k =>
        exact absurd (Nat.le_trans (Nat.le_add_right (k + 2) b) (Nat.le_of_eq hab))
          (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 k)))
  rcases k1_nat_xor1_cases w0 with ⟨hm, hx⟩ | ⟨hm, hx⟩
  · have h0 := k1_div2_even hm; have h1 : 2 * (w0 / 2) + 1 = w0 ^^^ 1 := by rw [h0, hx]
    rw [h1, h0] at hsum; exact hfin _ _ hsum
  · have h1 := k1_div2_odd hm
    have h0 : 2 * (w0 / 2) = w0 ^^^ 1 := (Nat.add_sub_cancel _ 1).symm.trans (by rw [h1, hx])
    rw [h1, h0, Nat.add_comm] at hsum; exact hfin _ _ hsum

public theorem K1WChainCursor.step_unfold {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hnc : ks.nc.toNat ≤ E.maxCl)
    {l : Nat} (hl : l < 2 * ks.nv.toNat) {chains : List (List Nat)} {wslot : Nat → Nat}
    {done todo : List Nat} {prev w : BitVec 32}
    (wc : K1WChainCursor ks l chains wslot done todo prev w) (hne : w ≠ 0xFFFFFFFF#32) :
    ∃ w0 todo', w0 < ks.wnext.length ∧
      todo = w0 :: todo' ∧ w = BitVec.ofNat 32 w0 ∧ w0 < 2 * ks.nc.toNat ∧ w0 < 2 * E.maxCl ∧
      w.toNat = w0 ∧ (w >>> (1 : Nat)).toNat = w0 / 2 ∧
      wslot w0 < 2 ∧ wslot (w0 ^^^ 1) = wslot w0 ^^^ 1 ∧
      2 ≤ kittenClauseSize ks (w0 / 2) ∧
      (ks.arena[kittenClauseOff ks (w0 / 2) + wslot w0]?.getD 0#32).toNat = l ∧
      let wb := ks.wblit[w0]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (w0 / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (w0 / 2) = 2) ∧
      (kittenClauseSize ks (w0 / 2) = 2 →
        bv = (ks.arena[kittenClauseOff ks (w0 / 2) + (wslot w0 ^^^ 1)]?.getD 0#32).toNat) ∧
      KittenWChain ks.wnext (ks.wnext[w0]?.getD 0#32) todo' := by
  obtain ⟨w0, todo', hw0, htd, hw_eq, htail⟩ := k1_wchain_getElem_of_eq wc.tail_wc hne
  have hb := wc.chains_bnd l hl w0
    (by rw [wc.chain_l, htd]; exact List.mem_append_right _ List.mem_cons_self)
  have hw0_2mc : w0 < 2 * E.maxCl := Nat.lt_of_lt_of_le hb.1 (Nat.mul_le_mul_left 2 hnc)
  have hw_tn : w.toNat = w0 :=
    hw_eq.symm ▸ k1_ofNat32_toNat (Nat.lt_trans (k1_maxCl_lt31 hE hw0_2mc) (by decide))
  have hw_shr : (w >>> (1 : Nat)).toNat = w0 / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw_tn]
  obtain ⟨hws_lt, hws_xor⟩ := k1_wslot_partner (wc.wslot_sum (w0 / 2) (k1_div2_lt hb.1))
  refine ⟨w0, todo', hw0, htd, hw_eq, hb.1, hw0_2mc, hw_tn, hw_shr, hws_lt, hws_xor,
    hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2, ?_⟩
  rwa [List.getElem?_eq_getElem hw0, Option.getD_some]

public theorem k1WatchSkip_cursor {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    {l : Nat} {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {prev : BitVec 32} {w0 : Nat}
    (wc : K1WChainCursor ks l chains wslot done (w0 :: todo') prev (BitVec.ofNat 32 w0))
    (hw0_len : w0 < ks.wnext.length) :
    K1WChainCursor ks l chains wslot (done ++ [w0]) todo' (BitVec.ofNat 32 w0)
      (ks.wnext[w0]?.getD 0#32) := by
  have hnxt_eq : ks.wnext[w0]?.getD 0#32 = ks.wnext[w0]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hw0_len]; rfl
  rcases k1_wchain_cases wc.tail_wc with ⟨_, hnil⟩ | ⟨w0', _, hw0', hw_eq, hcons, htail'⟩
  · cases hnil
  · obtain ⟨_, rfl⟩ := List.cons.inj hcons
    have hw0_eq : w0 = w0' := by
      have ht := congrArg BitVec.toNat hw_eq
      rw [k1_ofNat32_toNat (Nat.lt_trans (k1_maxCl_lt31 hE (hsh.wnext_len ▸ hw0_len)) (by decide)),
        k1_ofNat32_toNat (Nat.lt_trans (k1_maxCl_lt31 hE (hsh.wnext_len ▸ hw0')) (by decide))] at ht
      exact ht
    subst hw0_eq
    refine ⟨wc.len_eq, wc.nodup, wc.wslot_sum, by rw [wc.chain_l]; simp, wc.chains_wc,
      wc.chains_bnd, by rwa [List.getElem?_eq_getElem hw0', Option.getD_some],
      Or.inr ⟨done, w0, rfl, rfl, hw0_len, hnxt_eq.symm⟩⟩

public theorem k1WatchKeep_preserves {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) {l : Nat} (hl : l < 2 * ks.nv.toNat)
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {prev : BitVec 32} {w0 : Nat}
    (wc : K1WChainCursor ks l chains wslot done (w0 :: todo') prev (BitVec.ofNat 32 w0))
    {other : BitVec 32} (hL : L.Valid) (hoth : other.toNat < 2 * ks.nv.toNat)
    (hot_mem : other.toNat ∈ kittenClauseLits ks (w0 / 2))
    (hsz3 : kittenClauseSize ks (w0 / 2) ≠ 2) :
    let ks' : KittenState := { ks with wblit := ks.wblit.set w0 other }
    KittenInv L P ks' ∧
    K1WChainCursor ks' l chains wslot (done ++ [w0]) todo' (BitVec.ofNat 32 w0)
      (ks.wnext[w0]?.getD 0#32) := by
  intro ks'
  have hE := kittenSubOf_valid hL ks.max_v.toNat
  have hsh := hinv.shapes; have hnv := hinv.clauses.nv_le; have hnc := hinv.clauses.nc_le
  have hmk := k1_bv32_lt31_and_mask
    (k1_effV_lt31 hE (Nat.lt_of_lt_of_le hoth (Nat.mul_le_mul_left 2 hnv)))
  have hb0 := wc.chains_bnd l hl w0 (by rw [wc.chain_l]; simp)
  have hwc1 := k1WatchSkip_cursor hE hsh wc
    (hsh.wnext_len.symm ▸ Nat.lt_of_lt_of_le hb0.1 (Nat.mul_le_mul_left 2 hnc))
  have wc' : K1WChainCursor ks' l chains wslot (done ++ [w0]) todo' (BitVec.ofNat 32 w0)
    (ks.wnext[w0]?.getD 0#32) := by
    refine ⟨hwc1.len_eq, hwc1.nodup, hwc1.wslot_sum, hwc1.chain_l, hwc1.chains_wc, ?_,
      hwc1.tail_wc, hwc1.prev_rel⟩
    intro x hx u hu; have hbu := wc.chains_bnd x hx u hu; refine ⟨hbu.1, hbu.2.1, hbu.2.2.1, ?_⟩
    by_cases hu0 : u = w0
    · dsimp only [ks'] at *; rw [hu0]
      rw [List.getElem?_set_self (hsh.wblit_len.symm ▸ Nat.lt_of_lt_of_le hb0.1
        (Nat.mul_le_mul_left 2 hnc)), Option.getD_some, hmk.1, hmk.2]
      exact ⟨hoth, hot_mem, ⟨fun h => absurd rfl h, fun h => absurd h hsz3⟩, fun h => absurd h hsz3⟩
    · dsimp only [ks']; rw [List.getElem?_set_ne (Ne.symm hu0)]; exact hbu.2.2.2
  exact ⟨⟨hinv.heff, { hsh with wblit_len := by simp [ks', hsh.wblit_len] },
    kittenClausesOk_cast hinv.clauses, wc'.watchesOk,
    kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩, wc'⟩

private theorem k1WatchReloc_step0_cursor {ks1 ks' : KittenState} {l w0 : Nat}
    {w repl other prev nxt : BitVec 32} {chains1 chains' : List (List Nat)} {wslot' : Nat → Nat}
    {done todo' : List Nat} (hks' : ks' = kittenWatchStep0 ks1 w repl other)
    (hl : l < 2 * ks1.nv.toNat) (hrepl_nv : repl.toNat < 2 * ks1.nv.toNat)
    (hrepl_ne : repl.toNat ≠ l) (hw_tn : w.toNat = w0)
    (hch1_len : chains1.length = 2 * ks1.nv.toNat)
    (hch1_nd : chains1.flatten.Nodup) (hch1_l_eq : chains1[l]?.getD [] = done ++ todo')
    (hnd_l : (done ++ w0 :: todo').Nodup) (hwc1 : K1ChainsWc ks1 chains1)
    (hwn1_32 : ks1.wnext.length < 2 ^ 32) (htail1 : KittenWChain ks1.wnext nxt todo')
    (hprev1 : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧ ks1.whead[l]?.getD 0xFFFFFFFF#32 = nxt) ∨
      (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
        u < ks1.wnext.length ∧ ks1.wnext[u]?.getD 0xFFFFFFFF#32 = nxt))
    (hch'_def : chains' = chains1.set repl.toNat
      (chains1[repl.toNat]'(by rw [hch1_len]; exact hrepl_nv) ++ [w.toNat]))
    (hw_len : chains'.length = 2 * ks'.nv.toNat) (hw_nd : chains'.flatten.Nodup)
    (hw_sum : ∀ c < ks'.nc.toNat, wslot' (2 * c) + wslot' (2 * c + 1) = 1)
    (hw_ok : K1ChainsWc ks' chains') (hw_bnd : K1ChainsBnd ks' chains' wslot') :
    K1WChainCursor ks' l chains' wslot' done todo' prev nxt := by
  subst hks'
  have hch1_l : l < chains1.length := hch1_len.symm ▸ hl
  have hch1_r : repl.toNat < chains1.length := hch1_len.symm ▸ hrepl_nv
  have hcl'_eq : chains'[l]?.getD [] = done ++ todo' := by
    rw [hch'_def, List.getElem?_set_ne hrepl_ne, hch1_l_eq]
  have hw0_nt : w0 ∉ todo' := (List.nodup_cons.mp (List.nodup_append.mp hnd_l).2.1).1
  have htl_ne_in_l : ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ∀ y ∈ done ++ todo', (ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32).toNat ≠ y :=
      fun htl_ne y hy => by
    have hlast := (hwc1 repl.toNat hrepl_nv).2
    rw [List.getElem?_eq_getElem hch1_r, Option.getD_some] at hlast
    cases hlst : (chains1[repl.toNat]'hch1_r).getLast? with
    | none => rw [hlst] at hlast; exact absurd hlast htl_ne
    | some tl_u =>
      have htl_mem := List.mem_of_getLast? hlst
      have htl_lt := k1_wchain_lt_length (hwc1 repl.toNat hrepl_nv).1 tl_u
        (by simpa [List.getElem?_eq_getElem hch1_r] using htl_mem)
      rw [hlst] at hlast; rw [hlast, k1_ofNat32_toNat (Nat.lt_trans htl_lt hwn1_32)]
      intro h; rw [List.getElem?_eq_getElem hch1_l, Option.getD_some] at hch1_l_eq
      exact (k1_list_flatten_nodup_getElem hch1_nd hch1_r).2 l hrepl_ne.symm hch1_l tl_u
        htl_mem (hch1_l_eq ▸ h ▸ hy)
  have htail' : KittenWChain (kittenWatchStep0 ks1 w repl other).wnext nxt todo' := by
    change KittenWChain ((if ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then
      ks1.wnext else ks1.wnext.set (ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32).toNat w).set
      w.toNat 0xFFFFFFFF#32) nxt todo'
    rw [hw_tn]
    refine k1_wchain_congr htail1 fun y hy => ?_
    rw [List.getElem?_set_ne (fun h : w0 = y => hw0_nt (h ▸ hy))]
    by_cases hc : ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      exact (List.getElem?_set_ne (htl_ne_in_l hc y (List.mem_append_right _ hy))).symm
  have hprev' : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧
      (kittenWatchStep0 ks1 w repl other).whead[l]?.getD 0xFFFFFFFF#32 = nxt) ∨
      (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
        u < (kittenWatchStep0 ks1 w repl other).wnext.length ∧
        (kittenWatchStep0 ks1 w repl other).wnext[u]?.getD 0xFFFFFFFF#32 = nxt) := by
    rcases hprev1 with ⟨hd, hp, hwh_l⟩ | ⟨pfx, u, hde, hp_eq, hu_len, hwn_u⟩
    · left; refine ⟨hd, hp, ?_⟩
      change (if ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then
        ks1.whead.set repl.toNat w else ks1.whead)[l]?.getD 0xFFFFFFFF#32 = nxt
      by_cases hc : ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · rw [ite_eq_left hc, List.getElem?_set_ne hrepl_ne]; exact hwh_l
      · rw [ite_eq_right hc]; exact hwh_l
    · right
      have hune : w0 ≠ u := fun heq => by
        rw [hde] at hnd_l
        exact (List.nodup_append.mp hnd_l).2.2 u (by simp) w0 List.mem_cons_self heq.symm
      have hu_len' : u < (kittenWatchStep0 ks1 w repl other).wnext.length := by
        dsimp only [kittenWatchStep0]
        rw [List.length_set, k1_ite_len _ _ _ rfl (List.length_set ..)]; exact hu_len
      refine ⟨pfx, u, hde, hp_eq, hu_len', ?_⟩
      change ((if ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then ks1.wnext
        else ks1.wnext.set (ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32).toNat w).set
        w.toNat 0xFFFFFFFF#32)[u]?.getD 0xFFFFFFFF#32 = nxt
      rw [hw_tn, List.getElem?_set_ne hune]
      by_cases hc : ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · rw [ite_eq_left hc]; exact hwn_u
      · rw [ite_eq_right hc, List.getElem?_set_ne (htl_ne_in_l hc u (by rw [hde]; simp))]
        exact hwn_u
  exact ⟨hw_len, hw_nd, hw_sum, hcl'_eq, hw_ok, hw_bnd, htail', hprev'⟩

private theorem k1WatchReloc_arena_perm (arena : List (BitVec 32)) {off sz slot ri : Nat}
    {lv other repl : BitVec 32} (hslot : slot < 2) (hri_ge : 2 ≤ ri) (hri_lt : ri < sz)
    (hoff_le : off + sz ≤ arena.length) (hother_lt : off + (slot ^^^ 1) < arena.length)
    (har_slot : arena[off + slot]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_trans (Nat.lt_of_lt_of_le hslot hri_ge) hri_lt) off) hoff_le) = lv)
    (hother_get : arena[off + (slot ^^^ 1)]'hother_lt = other)
    (hrepl_get : arena[off + ri]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hri_lt off) hoff_le) =
      repl) :
    let ar' := ((arena.set off other).set (off + 1) repl).set (off + ri) lv
    ((ar'.drop off).take sz).Perm ((arena.drop off).take sz) := by
  intro ar'
  have h0_sz : 0 < sz := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 2) hri_ge) hri_lt
  have h1_sz : 1 < sz := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 1 < 2) hri_ge) hri_lt
  have hslot_0 : off + 0 < arena.length := k1_add_lt_of_le h0_sz (Nat.le_refl _) hoff_le
  have hslot_1 : off + 1 < arena.length := k1_add_lt_of_le h1_sz (Nat.le_refl _) hoff_le
  have hrepl_lt : off + ri < arena.length := k1_add_lt_of_le hri_lt (Nat.le_refl _) hoff_le
  have h1_ne_ri : off + 1 ≠ off + ri :=
    Nat.ne_of_lt (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hri_ge) off)
  have h0_ne_ri : off + 0 ≠ off + ri :=
    Nat.ne_of_lt (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 0 < 2) hri_ge) off)
  rcases k1_lt2_cases hslot with hs0 | hs1
  · have har0 : arena[off + 0]'hslot_0 = lv := by simpa [hs0] using har_slot
    have har1 : arena[off + 1]'hslot_1 = other := by
      have := hother_get; simp only [hs0] at this; exact this
    let ar_s1 :=
      (arena.set (off + 0) (arena[off + 1]'hslot_1)).set (off + 1) (arena[off + 0]'hslot_0)
    have har_s1_len : ar_s1.length = arena.length := by simp [ar_s1]
    have har_s1_1 : off + 1 < ar_s1.length := har_s1_len.symm ▸ hslot_1
    have har_s1_ri : off + ri < ar_s1.length := har_s1_len.symm ▸ hrepl_lt
    have hs1_1 : ar_s1[off + 1]'har_s1_1 = lv := by
      dsimp only [ar_s1]; rw [List.getElem_set_self]; exact har0
    have hs1_ri : ar_s1[off + ri]'har_s1_ri = repl := by
      simp only [ar_s1, List.getElem_set_ne h1_ne_ri, List.getElem_set_ne h0_ne_ri]; exact hrepl_get
    have har'_s2 : ar' = (ar_s1.set (off + 1) (ar_s1[off + ri]'har_s1_ri)).set (off + ri)
        (ar_s1[off + 1]'har_s1_1) := by
      rw [hs1_1, hs1_ri]; apply List.ext_getElem (by simp [ar', ar_s1]); intro idx _ _
      by_cases hi_ri : idx = off + ri
      · subst hi_ri; rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hi_ri), List.getElem_set_ne (Ne.symm hi_ri)]
        by_cases hi_1 : idx = off + 1
        · subst hi_1; rw [List.getElem_set_self, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hi_1), List.getElem_set_ne (Ne.symm hi_1)]
          by_cases hi_0 : idx = off
          · subst idx; rw [List.getElem_set_self]; dsimp only [ar_s1]
            rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self off))]
            simp only [Nat.add_zero]; rw [List.getElem_set_self]; exact har1.symm
          · rw [List.getElem_set_ne (Ne.symm hi_0)]; dsimp only [ar_s1]
            rw [List.getElem_set_ne (Ne.symm hi_1),
              List.getElem_set_ne (Nat.add_zero off ▸ Ne.symm hi_0)]
    exact (har'_s2 ▸ k1_drop_take_set_swap ar_s1 h1_sz hri_lt (har_s1_len.symm ▸ hoff_le)).trans
      (k1_drop_take_set_swap arena h0_sz h1_sz hoff_le)
  · have har0 : arena[off + 0]'hslot_0 = other := by
      have := hother_get; simp only [hs1] at this; exact this
    have har1 : arena[off + 1]'hslot_1 = lv := by simpa [hs1] using har_slot
    have har'_s1 : ar' = (arena.set (off + 1) (arena[off + ri]'hrepl_lt)).set
        (off + ri) (arena[off + 1]'hslot_1) := by
      rw [hrepl_get, har1]; apply List.ext_getElem (by simp [ar']); intro idx _ _
      by_cases hi_ri : idx = off + ri
      · subst hi_ri; rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hi_ri), List.getElem_set_ne (Ne.symm hi_ri)]
        by_cases hi_1 : idx = off + 1
        · subst hi_1; rw [List.getElem_set_self, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hi_1), List.getElem_set_ne (Ne.symm hi_1)]
          by_cases hi_0 : idx = off
          · subst idx; rw [List.getElem_set_self]; exact har0.symm
          · rw [List.getElem_set_ne (Ne.symm hi_0)]
    rw [har'_s1]; exact k1_drop_take_set_swap arena h1_sz hri_lt hoff_le

public theorem k1WatchReloc_preserves {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) {l : Nat} (hl : l < 2 * ks.nv.toNat)
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {prev : BitVec 32} {w0 : Nat}
    (wc : K1WChainCursor ks l chains wslot done (w0 :: todo') prev (BitVec.ofNat 32 w0))
    {ri : Nat} (hri_ge : 2 ≤ ri) (hri_lt : ri < kittenClauseSize ks (w0 / 2))
    {repl other : BitVec 32} (hL : L.Valid) (hrepl_ne : repl.toNat ≠ l)
    (hother_eq : other = ks.arena[kittenClauseOff ks (w0 / 2) + (wslot w0 ^^^ 1)]?.getD 0#32)
    (hrepl_eq : repl = ks.arena[kittenClauseOff ks (w0 / 2) + ri]?.getD 0#32) :
    let w := BitVec.ofNat 32 w0; let nxt := ks.wnext[w0]?.getD 0#32
    let cid := w0 / 2; let off := kittenClauseOff ks cid
    let ar' := ((ks.arena.set off other).set (off + 1) repl).set (off + ri) (BitVec.ofNat 32 l)
    let wh1 := if prev = 0xFFFFFFFF#32 then ks.whead.set l nxt else ks.whead
    let wn1 := if prev = 0xFFFFFFFF#32 then ks.wnext else ks.wnext.set prev.toNat nxt
    let wt1 := if nxt = 0xFFFFFFFF#32 then ks.wtail.set l prev else ks.wtail
    let ks1 : KittenState :=
      { ks with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 }
    let ks' := kittenWatchStep0 ks1 w repl other
    KittenInv L P ks' ∧
      (∃ chains' wslot', K1WChainCursor ks' l chains' wslot' done todo' prev nxt) := by
  intro w nxt cid off ar' wh1 wn1 wt1 ks1 ks'
  let E := kittenSubOf L ks.max_v.toNat; have hE := kittenSubOf_valid hL ks.max_v.toNat
  have hsh := hinv.shapes; have hnv := hinv.clauses.nv_le; have hnc := hinv.clauses.nc_le
  have hch_l : l < chains.length := wc.len_eq.symm ▸ hl
  have hb0 := wc.chains_bnd l hl w0
    (by rw [wc.chain_l]; exact List.mem_append_right _ List.mem_cons_self)
  have hcid_lt : cid < ks.nc.toNat := k1_div2_lt hb0.1
  have hwf_c := hinv.clauses.cl_wf cid hcid_lt
  have hsz_ge := hb0.2.1; have hsz_ne2 := Nat.ne_of_gt (Nat.lt_of_le_of_lt hri_ge hri_lt)
  have hwsum_c := wc.wslot_sum cid hcid_lt; let slot := wslot w0
  have hslot_lt : slot < 2 := (k1_wslot_partner (by simpa [cid] using hwsum_c)).1
  have hother_slot_lt : slot ^^^ 1 < 2 := by rcases k1_lt2_cases hslot_lt with h | h <;> simp [h]
  have hoff_ar : off + kittenClauseSize ks cid ≤ ks.arena.length :=
    hsh.arena_len.symm ▸ Nat.le_trans hwf_c.1 hinv.clauses.alen_le
  have hwn_len : w0 < ks.wnext.length :=
    hsh.wnext_len.symm ▸ Nat.lt_of_lt_of_le hb0.1 (Nat.mul_le_mul_left 2 hnc)
  have hwh_len : l < ks.whead.length :=
    hsh.whead_len.symm ▸ Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv)
  have hwt_len : l < ks.wtail.length :=
    hsh.wtail_len.symm ▸ Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv)
  have hwn_32 : ks.wnext.length < 2 ^ 32 :=
    hsh.wnext_len.symm ▸ Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (kittenSub_maxCl_bounds hE).2) (by decide)
  have hnxt_eq : nxt = ks.wnext[w0]'hwn_len := by
    dsimp only [nxt]; rw [List.getElem?_eq_getElem hwn_len, Option.getD_some]
  have hl_32 : l < 2 ^ 32 :=
    Nat.lt_trans (k1_effV_lt31 hE (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv))) (by decide)
  have hslot_ar : off + slot < ks.arena.length := k1_add_lt_of_le hslot_lt hsz_ge hoff_ar
  have har_slot : ks.arena[off + slot]'hslot_ar = BitVec.ofNat 32 l := by
    have ha := hb0.2.2.1; rw [List.getElem?_eq_getElem hslot_ar, Option.getD_some] at ha
    exact BitVec.eq_of_toNat_eq (ha.trans (k1_ofNat32_toNat hl_32).symm)
  have hrepl_lt_ar : off + ri < ks.arena.length := k1_add_lt_of_le hri_lt (Nat.le_refl _) hoff_ar
  have hother_lt_ar : off + (slot ^^^ 1) < ks.arena.length :=
    k1_add_lt_of_le hother_slot_lt hsz_ge hoff_ar
  have hother_get : ks.arena[off + (slot ^^^ 1)]'hother_lt_ar = other := by
    rw [hother_eq]
    change ks.arena[off + (slot ^^^ 1)]'hother_lt_ar = ks.arena[off + (slot ^^^ 1)]?.getD 0#32
    rw [List.getElem?_eq_getElem hother_lt_ar, Option.getD_some]
  have hrepl_get : ks.arena[off + ri]'hrepl_lt_ar = repl := by
    rw [hrepl_eq]; change ks.arena[off + ri]'hrepl_lt_ar = ks.arena[off + ri]?.getD 0#32
    rw [List.getElem?_eq_getElem hrepl_lt_ar, Option.getD_some]
  have hrepl_mem : repl.toNat ∈ kittenClauseLits ks cid := by
    rw [hrepl_eq, kitten_mem_clauseLits_iff hoff_ar]; exact ⟨ri, hri_lt, rfl⟩
  have hrepl_nv := hwf_c.2.1 _ hrepl_mem
  have hother_mem : other.toNat ∈ kittenClauseLits ks cid := by
    rw [hother_eq, kitten_mem_clauseLits_iff hoff_ar]
    exact ⟨slot ^^^ 1, Nat.lt_of_lt_of_le hother_slot_lt hsz_ge, rfl⟩
  have hother_nv := hwf_c.2.1 _ hother_mem
  have hsh1 : ks1.ShapesOk E :=
    { hsh with
      whead_len := k1_ite_len _ _ _ (by rw [List.length_set, hsh.whead_len]) hsh.whead_len
      wnext_len := k1_ite_len _ _ _ hsh.wnext_len (by rw [List.length_set, hsh.wnext_len])
      wtail_len := k1_ite_len _ _ _ (by rw [List.length_set, hsh.wtail_len]) hsh.wtail_len
      arena_len := by
        dsimp only [ks1, ar']
        rw [List.length_set, List.length_set, List.length_set, hsh.arena_len] }
  have hidx_lt_end : ∀ idx, idx = off ∨ idx = off + 1 ∨ idx = off + ri →
      off ≤ idx ∧ idx < off + kittenClauseSize ks cid := fun idx hidx => by
    rcases hidx with rfl | rfl | rfl
    · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) hsz_ge)⟩
    · exact ⟨Nat.le_add_right _ 1, k1_add_lt_of_le (by decide : 1 < 2) hsz_ge (Nat.le_refl _)⟩
    · exact ⟨Nat.le_add_right _ ri, Nat.add_lt_add_left hri_lt off⟩
  have hlits_perm_all : ∀ c < ks.nc.toNat,
      (kittenClauseLits ks' c).Perm (kittenClauseLits ks c) := fun c hc => by
    by_cases hcc : c = cid
    · subst hcc
      change (((ar'.drop off).take (kittenClauseSize ks cid)).map BitVec.toNat).Perm _
      exact (k1WatchReloc_arena_perm ks.arena hslot_lt hri_ge hri_lt hoff_ar hother_lt_ar
        har_slot hother_get hrepl_get).map _
    · have hout : ∀ idx, idx = off ∨ idx = off + 1 ∨ idx = off + ri →
          idx < kittenClauseOff ks c ∨ kittenClauseOff ks c + kittenClauseSize ks c ≤ idx :=
          fun idx hidx => by
        obtain ⟨hge, hlt_e⟩ := hidx_lt_end idx hidx
        rcases Nat.lt_or_gt_of_ne hcc with hlt | hgt
        · exact Or.inr (Nat.le_trans (hinv.clauses.cl_mono c cid hlt hcid_lt) hge)
        · exact Or.inl (Nat.lt_of_lt_of_le hlt_e (hinv.clauses.cl_mono cid c hgt hc))
      change (((ar'.drop (kittenClauseOff ks c)).take (kittenClauseSize ks c)).map
        BitVec.toNat).Perm _
      dsimp only [ar']
      rw [k1_drop_take_set_out _ _ (hout _ (Or.inr (Or.inr rfl))),
        k1_drop_take_set_out _ _ (hout _ (Or.inr (Or.inl rfl))),
        k1_drop_take_set_out _ _ (hout _ (Or.inl rfl))]
      exact List.Perm.refl _
  have hcl' : KittenClausesOk E P ks' := { hinv.clauses with cl_wf := (fun c hc => by
    have hw := hinv.clauses.cl_wf c hc; have hp := hlits_perm_all c hc
    refine ⟨hw.1, fun x hx => hw.2.1 x (hp.mem_iff.mp hx),
      kittenSemEntails_perm hp.symm hw.2.2.1, hw.2.2.2.1, fun hln => ?_⟩
    have hln' := hw.2.2.2.2 hln; refine ⟨hln'.1, hln'.2.1, fun j hj => ?_⟩
    change j < (ks.clSz[c]?.getD 0#32 >>> 16).toNat at hj
    have hne_idx : ∀ idx, idx = off ∨ idx = off + 1 ∨ idx = off + ri →
        kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j ≠ idx := fun idx hidx => by
      obtain ⟨hge, hlt_e⟩ := hidx_lt_end idx hidx
      have hpos_lt : kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j <
          kittenClauseOff ks c := Nat.add_comm _ _ ▸ Nat.lt_of_lt_of_le
        (Nat.add_lt_add_right hj _) (Nat.le_of_eq (Nat.add_sub_cancel' hln'.1))
      by_cases hle : c ≤ cid
      · have hle_off : kittenClauseOff ks c ≤ off := by
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_add_right _ _) (hinv.clauses.cl_mono c cid hlt hcid_lt)
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hpos_lt (Nat.le_trans hle_off hge))
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt_e
          (Nat.le_trans (hln'.2.1 cid (Nat.lt_of_not_ge hle)) (Nat.le_add_right _ j)))
    change ((ar'[kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j]?.getD
      0#32).toNat < c)
    dsimp only [ar']
    rw [List.getElem?_set_ne (hne_idx _ (Or.inr (Or.inr rfl))).symm,
      List.getElem?_set_ne (hne_idx _ (Or.inr (Or.inl rfl))).symm,
      List.getElem?_set_ne (hne_idx _ (Or.inl rfl)).symm]
    exact hln'.2.2 j hj) }
  have hrsn' : KittenReasonOk ks' := fun i hi => by
    rcases hinv.reasons i hi with hdec | ⟨hr_lt, hmem, hall⟩
    · exact Or.inl hdec
    · have hp := hlits_perm_all _ hr_lt
      exact Or.inr ⟨hr_lt, hp.mem_iff.mpr hmem, fun x hx => hall x (hp.mem_iff.mp hx)⟩
  let chains1 := chains.set l (done ++ todo')
  have hch1_len : chains1.length = 2 * ks1.nv.toNat := by rw [List.length_set]; exact wc.len_eq
  have hch_l_eq : chains[l]'hch_l = done ++ w0 :: todo' := by
    have := wc.chain_l; rwa [List.getElem?_eq_getElem hch_l, Option.getD_some] at this
  have hnd_cons :=
    (k1_list_flatten_set_sub_perm chains hch_l done todo' w0 hch_l_eq).nodup_iff.mp wc.nodup
  have hw0_not_in : w0 ∉ chains1.flatten := (List.nodup_cons.mp hnd_cons).1
  have hch1_nd : chains1.flatten.Nodup := (List.nodup_cons.mp hnd_cons).2
  have hdone_elim : prev = 0xFFFFFFFF#32 → done = [] := fun hprev => by
    rcases wc.prev_rel with ⟨hd, _, _⟩ | ⟨_, u, _, hp_eq, hu_len, _⟩
    · exact hd
    · exact absurd (hp_eq.symm.trans hprev) (k1_ofNat32_ne_ff (k1_lt_ff hu_len hwn_32))
  have hprev_nz : prev ≠ 0xFFFFFFFF#32 → ∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
      u < ks.wnext.length ∧ ks.wnext[u]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 w0 ∧
      prev.toNat = u := fun hprev => by
    rcases wc.prev_rel with ⟨_, hpf, _⟩ | ⟨pfx, u, hde, hp_eq, hu_len, hnw⟩
    · exact absurd hpf hprev
    · exact ⟨pfx, u, hde, hp_eq, hu_len, hnw,
        hp_eq.symm ▸ k1_ofNat32_toNat (Nat.lt_trans hu_len hwn_32)⟩
  have htail_ks : KittenWChain ks.wnext nxt todo' := by
    rcases k1_wchain_cases wc.tail_wc with ⟨_, hn⟩ | ⟨w0', _, hw0', hw_eq', hcons, htail'⟩
    · cases hn
    · obtain ⟨_, rfl⟩ := List.cons.inj hcons
      have hw0_eq : w0 = w0' := by
        have ht := congrArg BitVec.toNat hw_eq'
        rw [k1_ofNat32_toNat (Nat.lt_trans hwn_len hwn_32),
          k1_ofNat32_toNat (Nat.lt_trans hw0' hwn_32)] at ht; exact ht
      subst hw0_eq
      rwa [show nxt = ks.wnext[w0]'hw0' by
        dsimp only [nxt]; rw [List.getElem?_eq_getElem hw0', Option.getD_some]]
  have hwc1 : K1ChainsWc ks1 chains1 := by
    intro x hx; have hx1 : x < chains1.length := hch1_len.symm ▸ hx
    have hx0 : x < chains.length := wc.len_eq.symm ▸ hx
    rw [List.getElem?_eq_getElem hx1, Option.getD_some]
    have hchain_part :
        KittenWChain ks1.wnext (ks1.whead[x]?.getD 0xFFFFFFFF#32) (chains1[x]'hx1) := by
      by_cases hprev : prev = 0xFFFFFFFF#32
      · have hwh1 : wh1 = ks.whead.set l nxt := by simp [wh1, hprev]
        have hwn1 : wn1 = ks.wnext := by simp [wn1, hprev]
        by_cases hxl : l = x
        · subst hxl
          simp only [chains1, List.getElem_set_self, hdone_elim hprev, List.nil_append, ks1, hwh1,
            hwn1, List.getElem?_set_self hwh_len, Option.getD_some]; exact htail_ks
        · have hwc0 := (wc.chains_wc x hx).1
          rw [List.getElem?_eq_getElem hx0, Option.getD_some] at hwc0
          simp only [chains1, List.getElem_set_ne hxl, ks1, hwh1, hwn1, List.getElem?_set_ne hxl]
          exact hwc0
      · obtain ⟨pfx, u, hdone_eq, _, hu_len, _, hu_tn⟩ := hprev_nz hprev
        have hwh1 : wh1 = ks.whead := by simp [wh1, hprev]
        have hwn1 : wn1 = ks.wnext.set u nxt := by simp [wn1, hprev, hu_tn]
        have hnd_get := k1_list_flatten_nodup_getElem wc.nodup hch_l
        by_cases hxl : l = x
        · subst hxl
          simp only [chains1, List.getElem_set_self, hdone_eq, List.append_assoc, ks1, hwh1, hwn1]
          have hwc0 := (wc.chains_wc l hx).1
          rw [List.getElem?_eq_getElem hch_l, Option.getD_some, hch_l_eq, hdone_eq,
            List.append_assoc] at hwc0
          have hnd_l := hnd_get.1; rw [hch_l_eq, hdone_eq, List.append_assoc] at hnd_l
          simpa [List.append_assoc] using k1_wchain_bypass hwc0 hnd_l hu_len hwn_len hnxt_eq.symm
        · have hu_not_x := hnd_get.2 x (Ne.symm hxl) hx0 u (by rw [hch_l_eq, hdone_eq]; simp)
          have hwc0 := (wc.chains_wc x hx).1
          rw [List.getElem?_eq_getElem hx0, Option.getD_some] at hwc0
          simp only [chains1, List.getElem_set_ne hxl, ks1, hwh1, hwn1]
          exact k1_wchain_congr hwc0 fun y hy =>
            (List.getElem?_set_ne (fun h : u = y => hu_not_x (h ▸ hy))).symm
    refine ⟨hchain_part, ?_⟩
    by_cases hxl : l = x
    · subst hxl; simp only [chains1, List.getElem_set_self]
      by_cases hnxt : nxt = 0xFFFFFFFF#32
      · have htd_nil := k1_wchain_nil_iff hwn_32 htail_ks hnxt
        have hwt_l : ks1.wtail[l]?.getD 0xFFFFFFFF#32 = prev := by
          dsimp only [ks1, wt1]
          simp only [hnxt, ↓reduceIte, List.getElem?_set_self hwt_len, Option.getD_some]
        rw [hwt_l, htd_nil, List.append_nil]
        by_cases hprev : prev = 0xFFFFFFFF#32
        · rw [hprev, hdone_elim hprev]; rfl
        · obtain ⟨_, _, hdone_eq, hp_eq, _, _, _⟩ := hprev_nz hprev
          rw [hdone_eq, List.getLast?_concat]; exact hp_eq
      · obtain ⟨_, _, _, htd_eq, _, _⟩ := k1_wchain_getElem_of_eq htail_ks hnxt
        have hwt_l : ks1.wtail[l]?.getD 0xFFFFFFFF#32 = ks.wtail[l]?.getD 0xFFFFFFFF#32 := by
          dsimp only [ks1, wt1]; simp only [hnxt, ↓reduceIte]
        have htl_old := (wc.chains_wc l hx).2
        rw [List.getElem?_eq_getElem hch_l, Option.getD_some, hch_l_eq] at htl_old
        have hlast_eq : (done ++ todo').getLast? = (done ++ w0 :: todo').getLast? := by
          rw [htd_eq, k1_getLast?_append_cons, k1_getLast?_append_cons, List.getLast?_cons_cons]
        exact hwt_l.trans (htl_old.trans (congrArg (fun z => match z with
          | none => 0xFFFFFFFF#32 | some u => BitVec.ofNat 32 u) hlast_eq.symm))
    · have htl_old := (wc.chains_wc x hx).2
      rw [List.getElem?_eq_getElem hx0, Option.getD_some] at htl_old
      have hwt_x : ks1.wtail[x]?.getD 0xFFFFFFFF#32 = ks.wtail[x]?.getD 0xFFFFFFFF#32 := by
        dsimp only [ks1, wt1]
        by_cases hc : nxt = 0xFFFFFFFF#32
        · rw [ite_eq_left hc, List.getElem?_set_ne hxl]
        · rw [ite_eq_right hc]
      exact hwt_x.trans (htl_old.trans (congrArg (fun (z : List Nat) => match z.getLast? with
        | none => 0xFFFFFFFF#32 | some u => BitVec.ofNat 32 u) (List.getElem_set_ne hxl hx1).symm))
  let wslot' : Nat → Nat := fun u => if u = w0 then 1 else if u = w0 ^^^ 1 then 0 else wslot u
  have hw0_nx : w0 ≠ w0 ^^^ 1 := k1_xor1_ne w0
  have hwsum' : ∀ c < ks1.nc.toNat, wslot' (2 * c) + wslot' (2 * c + 1) = 1 := fun c hc => by
    dsimp only [wslot']
    by_cases hcc : c = w0 / 2
    · subst hcc
      rcases k1_nat_xor1_cases w0 with ⟨hm, hx⟩ | ⟨hm, hx⟩
      · have h0 := k1_div2_even hm; have h1 : 2 * (w0 / 2) + 1 = w0 ^^^ 1 := by rw [h0, hx]
        rw [h1, h0]; simp [hw0_nx.symm]
      · have h1 := k1_div2_odd hm
        have h0 : 2 * (w0 / 2) = w0 ^^^ 1 := (Nat.add_sub_cancel _ 1).symm.trans (by rw [h1, hx])
        rw [h1, h0]; simp [hw0_nx.symm]
    · have hn0 : 2 * c ≠ w0 := fun h => hcc (h ▸ k1_mul2_div2 c).symm
      have hx0 : 2 * c ≠ w0 ^^^ 1 := fun h => hcc (by rw [← k1_mul2_div2 c, h, k1_xor1_div2])
      have hn1 : 2 * c + 1 ≠ w0 := fun h => hcc (h ▸ k1_mul2_succ_div2 c).symm
      have hx1 : 2 * c + 1 ≠ w0 ^^^ 1 := fun h =>
        hcc (by rw [← k1_mul2_succ_div2 c, h, k1_xor1_div2])
      simp only [hn0, hx0, hn1, hx1, ↓reduceIte]; exact wc.wslot_sum c hc
  have hbnd1 : K1ChainsBnd ks1 chains1 wslot' := by
    intro x hx u hu
    have hu_in0 : u ∈ chains[x]?.getD [] := by
      have hx1 : x < chains1.length := hch1_len.symm ▸ hx
      have hx0 : x < chains.length := wc.len_eq.symm ▸ hx
      rw [List.getElem?_eq_getElem hx1, Option.getD_some] at hu
      rw [List.getElem?_eq_getElem hx0, Option.getD_some]
      by_cases hxl : x = l
      · subst hxl; simp only [chains1, List.getElem_set_self] at hu; rw [hch_l_eq]
        exact (List.mem_append.mp hu).elim (List.mem_append_left _)
          (fun ht => List.mem_append_right _ (List.mem_cons_of_mem _ ht))
      · simpa only [chains1, List.getElem_set_ne (Ne.symm hxl)] using hu
    have hbu := wc.chains_bnd x hx u hu_in0
    have hu_ne : u ≠ w0 := fun h => hw0_not_in (by
      rw [← h, List.mem_flatten]; have hx1 : x < chains1.length := hch1_len.symm ▸ hx
      exact ⟨chains1[x], List.getElem_mem hx1, by simpa [List.getElem?_eq_getElem hx1] using hu⟩)
    have hdisj : ∀ (huc : u / 2 ≠ cid) (koff : Nat), koff < 2 →
        ks1.arena[kittenClauseOff ks (u / 2) + koff]? =
          ks.arena[kittenClauseOff ks (u / 2) + koff]? := fun huc koff hkoff => by
      dsimp only [ks1, ar']; have hu_lt := k1_div2_lt hbu.1
      have hne_i : ∀ idx, idx = off ∨ idx = off + 1 ∨ idx = off + ri →
          idx ≠ kittenClauseOff ks (u / 2) + koff := fun idx hidx => by
        obtain ⟨hge, hlt_e⟩ := hidx_lt_end idx hidx
        rcases Nat.lt_or_gt_of_ne huc with hlu | hgt
        · exact Nat.ne_of_gt (k1_add_lt_of_le hkoff hbu.2.1
            (Nat.le_trans (hinv.clauses.cl_mono (u / 2) cid hlu hcid_lt) hge))
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt_e
            (Nat.le_trans (hinv.clauses.cl_mono cid (u / 2) hgt hu_lt) (Nat.le_add_right _ _)))
      rw [List.getElem?_set_ne (hne_i _ (Or.inr (Or.inr rfl))),
        List.getElem?_set_ne (hne_i _ (Or.inr (Or.inl rfl))),
        List.getElem?_set_ne (hne_i _ (Or.inl rfl))]
    have har_u : (ks1.arena[kittenClauseOff ks (u / 2) + wslot' u]?.getD 0#32).toNat = x := by
      by_cases huc : u / 2 = cid
      · have hux : u = w0 ^^^ 1 := by
          rcases k1_nat_xor1_cases w0 with ⟨hm, hx⟩ | ⟨hm, hx⟩
          · have hd0 := k1_div2_even hm; have hdu := Nat.div_add_mod u 2; rw [huc] at hdu
            rcases Nat.mod_two_eq_zero_or_one u with hmu | hmu
            · rw [hmu, Nat.add_zero] at hdu; exact absurd (hdu.symm.trans hd0) hu_ne
            · rw [hmu, hd0] at hdu; exact hdu.symm.trans hx.symm
          · have hd0 := k1_div2_odd hm; have hdu := Nat.div_add_mod u 2; rw [huc] at hdu
            rcases Nat.mod_two_eq_zero_or_one u with hmu | hmu
            · rw [hmu, Nat.add_zero] at hdu
              exact hdu.symm.trans ((Nat.add_sub_cancel _ 1).symm.trans (by rw [hd0, hx]))
            · rw [hmu] at hdu; exact absurd (hdu.symm.trans hd0) hu_ne
        have hws_u : wslot' u = 0 := by dsimp only [wslot']; rw [hux]; simp [hw0_nx.symm]
        have hws_old : wslot u = slot ^^^ 1 := by
          rw [hux]; exact (k1_wslot_partner (by simpa [cid] using hwsum_c)).2
        have har'_0 : ar'[off]? = some other := by
          dsimp only [ar']
          have hri_pos : 0 < ri := Nat.lt_of_lt_of_le (by decide : 0 < 2) hri_ge
          rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right hri_pos)),
            List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 1))),
            List.getElem?_set_self (Nat.lt_of_lt_of_le
              (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) hsz_ge)) hoff_ar)]
        change (ar'[kittenClauseOff ks (u / 2) + wslot' u]?.getD 0#32).toNat = x
        rw [huc, hws_u]; change (ar'[off + 0]?.getD 0#32).toNat = x
        rw [show off + 0 = off from Nat.add_zero off, har'_0, Option.getD_some, hother_eq]
        have hx0 := hbu.2.2.1; rw [huc, hws_old] at hx0; exact hx0
      · have hws_u : wslot' u = wslot u := by
          have hnex : u ≠ w0 ^^^ 1 := fun h => huc (h ▸ k1_xor1_div2 w0)
          simp only [wslot', hu_ne, hnex, ↓reduceIte]
        have hws_lt := (k1_wslot_partner (wc.wslot_sum (u / 2) (k1_div2_lt hbu.1))).1
        rw [hws_u, hdisj huc (wslot u) hws_lt]; exact hbu.2.2.1
    have hp_u := hlits_perm_all (u / 2) (k1_div2_lt hbu.1)
    refine ⟨hbu.1, hbu.2.1, har_u, hbu.2.2.2.1, hp_u.mem_iff.mpr hbu.2.2.2.2.1,
      hbu.2.2.2.2.2.1, fun h2 => by
      have hne_c : u / 2 ≠ cid := fun heq => by rw [heq] at h2; exact hsz_ne2 h2
      have hws_u : wslot' u = wslot u := by
        have hnex : u ≠ w0 ^^^ 1 := fun h => hne_c (h ▸ k1_xor1_div2 w0)
        simp only [wslot', hu_ne, hnex, ↓reduceIte]
      have hws_lt := (k1_wslot_partner (wc.wslot_sum (u / 2) (k1_div2_lt hbu.1))).1
      have hwx : wslot u ^^^ 1 < 2 := by rcases k1_lt2_cases hws_lt with h | h <;> simp [h]
      change ((ks1.wblit[u]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat =
        (ks1.arena[kittenClauseOff ks (u / 2) + (wslot' u ^^^ 1)]?.getD 0#32).toNat
      rw [hws_u, hdisj hne_c (wslot u ^^^ 1) hwx]; exact hbu.2.2.2.2.2.2 h2⟩
  have hw_tn : w.toNat = w0 := k1_ofNat32_toNat (Nat.lt_trans hwn_len hwn_32)
  have hws'_w : wslot' w.toNat = 1 := by rw [hw_tn]; simp [wslot']
  have har_slot_repl :
      (ar'[kittenClauseOff ks (w.toNat / 2) + wslot' w.toNat]?.getD 0#32).toNat = repl.toNat := by
    rw [hws'_w, hw_tn]; change (ar'[off + 1]?.getD 0#32).toNat = repl.toNat; dsimp only [ar']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (k1_add_lt_of_le (by decide : 1 < 2) hri_ge
          (Nat.le_refl _))),
      List.getElem?_set_self (by
        rw [List.length_set]; exact k1_add_lt_of_le (by decide : 1 < 2) hsz_ge hoff_ar),
      Option.getD_some]
  have hw_step0 := kittenWatchStep0_preserves_watches_with hE hsh1 hch1_len hch1_nd hwsum'
    hwc1 hbnd1 (w := w) (l := repl) (ot := other)
      (by change w.toNat < 2 * ks.nc.toNat; rw [hw_tn]; exact hb0.1)
    hnc hnv hrepl_nv hother_nv
      (by rw [hw_tn]; exact (hlits_perm_all cid hcid_lt).mem_iff.mpr hother_mem)
    (fun h2 => absurd h2 (by
      change kittenClauseSize ks (w.toNat / 2) ≠ 2; rw [hw_tn]; exact hsz_ne2))
    (by change 2 ≤ kittenClauseSize ks (w.toNat / 2); rw [hw_tn]; exact hsz_ge)
    har_slot_repl (hw_tn.symm ▸ hw0_not_in)
  have hbf0 : (if kittenClauseSize ks1 (w.toNat / 2) = 2 then 0x80000000#32 else 0#32) = 0#32 := by
    have hne : kittenClauseSize ks1 (w.toNat / 2) ≠ 2 := by
      change kittenClauseSize ks (w.toNat / 2) ≠ 2; rw [hw_tn]; exact hsz_ne2
    simp only [hne, ite_false]
  dsimp only at hw_step0; rw [hbf0, BitVec.or_zero] at hw_step0
  let chains' :=
    chains1.set repl.toNat (chains1[repl.toNat]'(hch1_len.symm ▸ hrepl_nv) ++ [w.toNat])
  have hnd_l := (k1_list_flatten_nodup_getElem wc.nodup hch_l).1; rw [hch_l_eq] at hnd_l
  have htail1 : KittenWChain ks1.wnext nxt todo' := by
    by_cases hprev : prev = 0xFFFFFFFF#32
    · simp [ks1, wn1, hprev, htail_ks]
    · obtain ⟨_, u, hde, _, _, _, hu_tn⟩ := hprev_nz hprev
      have hu_nt : u ∉ todo' := by
        rw [hde] at hnd_l
        exact fun h => (List.nodup_append.mp hnd_l).2.2 u (by simp) u (List.mem_cons_of_mem _ h) rfl
      simp only [ks1, wn1, hprev, ↓reduceIte, hu_tn]
      exact k1_wchain_congr htail_ks fun y hy =>
        (List.getElem?_set_ne (fun h : u = y => hu_nt (h ▸ hy))).symm
  have hprev1 : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧ ks1.whead[l]?.getD 0xFFFFFFFF#32 = nxt) ∨
      (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
        u < ks1.wnext.length ∧ ks1.wnext[u]?.getD 0xFFFFFFFF#32 = nxt) := by
    by_cases hprev : prev = 0xFFFFFFFF#32
    · left; refine ⟨hdone_elim hprev, hprev, ?_⟩
      change wh1[l]?.getD 0xFFFFFFFF#32 = nxt
      simp only [wh1, hprev, ↓reduceIte, List.getElem?_set_self hwh_len, Option.getD_some]
    · right; obtain ⟨pfx, u, hde, hp_eq, hu_len, _, hu_tn⟩ := hprev_nz hprev
      refine ⟨pfx, u, hde, hp_eq, by simp [ks1, wn1, hprev, hu_len], ?_⟩
      change wn1[u]?.getD 0xFFFFFFFF#32 = nxt
      simp only [wn1, hprev, ↓reduceIte, hu_tn, List.getElem?_set_self hu_len, Option.getD_some]
  have hch1_l_eq : chains1[l]?.getD [] = done ++ todo' := by
    rw [List.getElem?_eq_getElem (hch1_len.symm ▸ hl), Option.getD_some]
    simp only [chains1, List.getElem_set_self]
  have hwc_cur' : K1WChainCursor ks' l chains' wslot' done todo' prev nxt :=
    k1WatchReloc_step0_cursor rfl hl hrepl_nv hrepl_ne hw_tn hch1_len hch1_nd hch1_l_eq
      hnd_l hwc1 (by rw [hsh1.wnext_len, ← hsh.wnext_len]; exact hwn_32) htail1 hprev1 rfl
      hw_step0.1 hw_step0.2.1 hw_step0.2.2.1 hw_step0.2.2.2.1 hw_step0.2.2.2.2.1
  exact ⟨⟨hinv.heff, kittenWatchStep0_preserves_shapes hsh1 w repl other, hcl', hwc_cur'.watchesOk,
    kittenBaseAssignOk_cast hinv.assign, hrsn'⟩, chains', wslot', hwc_cur'⟩

public theorem k1FlipFinish_preserves {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hL : L.Valid)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hval1 : ks.vals[lit.toNat]? = some 1#8)
    (hlvl_nz : ks.lvlArr[(lit >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32) :
    KittenInv L P { ks with vals := (ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8 } := by
  have _ := hL
  let ks' : KittenState :=
    { ks with vals := (ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8 }
  have hsh := hinv.shapes; have hnv := hinv.clauses.nv_le
  obtain ⟨hv_eq, _⟩ := k1_bv32_div2_lt hlit; obtain ⟨hn_eq, _⟩ := k1_bv32_xor1_lt hlit
  have hn_xor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := hn_eq
  have hl_ne : lit.toNat ≠ (lit ^^^ 1#32).toNat := hn_xor.symm ▸ k1_xor1_ne lit.toNat
  have hlit_v : lit.toNat < ks.vals.length :=
    hsh.vals_len.symm ▸ Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hnv)
  have hval_lit : ks'.vals[lit.toNat]? = some 2#8 := by
    change ((ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8)[lit.toNat]? = some 2#8
    rw [List.getElem?_set_ne hl_ne.symm, List.getElem?_set_self hlit_v]
  have hval_nl : ks'.vals[(lit ^^^ 1#32).toNat]? = some 1#8 := by
    change ((ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8)[(lit ^^^ 1#32).toNat]? =
      some 1#8
    rw [List.getElem?_set_self (by
      rw [List.length_set, hsh.vals_len, hn_xor]
      exact k1_xor1_lt_2mul (Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hnv)))]
  have hval_nl' : ks'.vals[lit.toNat ^^^ 1]? = some 1#8 := hn_xor ▸ hval_nl
  have hval_other : ∀ x, x / 2 ≠ lit.toNat / 2 → ks'.vals[x]? = ks.vals[x]? := fun x hx => by
    have h2 : x ≠ (lit ^^^ 1#32).toNat := fun h => hx (by rw [h, hn_xor, k1_xor1_div2])
    change ((ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8)[x]? = ks.vals[x]?
    rw [List.getElem?_set_ne h2.symm,
      List.getElem?_set_ne (Ne.symm fun h : x = lit.toNat => hx (h ▸ rfl))]
  have h0 := hinv.assign
  have hba' : KittenBaseAssignOk P ks' := by
    refine ⟨h0.trl_end_le, h0.prop_le, h0.unass_eq, ?_, ?_, ?_, h0.trl_nodup, h0.trl_lt,
      h0.trl_lvl_le, ?_, h0.trl_lvl_mono, h0.dec_earliest, ?_⟩
    · intro l hl; by_cases hv : l / 2 = lit.toNat / 2
      · rcases k1_lit_var_cases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [hval_lit]; exact Or.inr (Or.inr rfl)
        · rw [hval_nl']; exact Or.inr (Or.inl rfl)
      · rw [hval_other l hv]; exact h0.vals_dom l hl
    · intro l hl; by_cases hv : l / 2 = lit.toNat / 2
      · rcases k1_lit_var_cases hv with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> simp [hx, hval_lit, hval_nl']
      · rw [hval_other l hv, hval_other (l ^^^ 1) (by rw [k1_xor1_div2]; exact hv)]
        exact h0.vals_neg_iff l hl
    · intro l hl; by_cases hv : l / 2 = lit.toNat / 2
      · have hex := (h0.vals_nz_iff_trl lit.toNat hlit).mp (by simp [hval1])
        have hnz_new : ks'.vals[l]?.getD 0#8 ≠ 0#8 := by
          rcases k1_lit_var_cases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rw [hval_lit]; decide
          · rw [hval_nl']; decide
        exact ⟨fun _ => by dsimp only [ks']; simpa [hv] using hex, fun _ => hnz_new⟩
      · rw [hval_other l hv]; exact h0.vals_nz_iff_trl l hl
    · intro v hv hv0; by_cases hvq : v = lit.toNat / 2
      · exfalso; subst hvq
        rcases k1_nat_xor1_cases lit.toNat with ⟨hm, _⟩ | ⟨hm, hx⟩
        · rw [k1_div2_even hm, hval_lit] at hv0; cases hv0
        · have h2 : 2 * (lit.toNat / 2) = lit.toNat ^^^ 1 :=
            (Nat.add_sub_cancel _ 1).symm.trans (by rw [k1_div2_odd hm, hx])
          rw [h2, hval_nl'] at hv0; cases hv0
      · rw [hval_other (2 * v) (by rw [k1_mul2_div2]; exact hvq)] at hv0
        exact h0.unass_lvl_zero v hv hv0
    · intro i hi; dsimp only [ks']; intro hlv
      have hne_v : (ks.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := fun heq => by
        rw [heq, ← hv_eq] at hlv; exact hlvl_nz hlv
      change ks'.vals[(ks.trl[i]?.getD 0#32).toNat]? = some 1#8 ∧
        ks'.vals[(ks.trl[i]?.getD 0#32).toNat ^^^ 1]? = some 2#8 ∧ _
      rw [hval_other _ hne_v, hval_other _ (by rw [k1_xor1_div2]; exact hne_v)]
      exact h0.lvl0_ok i hi hlv
  exact ⟨hinv.heff, { hsh with vals_len := by simp [hsh.vals_len] },
    kittenClausesOk_cast hinv.clauses, hinv.watches, hba', hinv.reasons⟩

/-! ## 4. Shared Non-Binary Watch Relocation Setup Helpers -/

public theorem k1_nonbin_setup {E : KittenSub} {P : (Nat → Bool) → Prop} {ksW : KittenState}
    {w0 l s : Nat} (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hw0_nc : w0 / 2 < ksW.nc.toNat) (hsz2 : 2 ≤ kittenClauseSize ksW (w0 / 2))
    (hs_lt : s < 2) (_hl_lt : l < 2 * ksW.nv.toNat)
    (hlit : (ksW.arena[kittenClauseOff ksW (w0 / 2) + s]?.getD 0#32).toNat = l) :
    let off := kittenClauseOff ksW (w0 / 2)
    let other := ksW.arena[off + (s ^^^ 1)]?.getD 0#32
    (∀ idx < kittenClauseSize ksW (w0 / 2),
      off + idx < E.acap ∧ (ksW.arena[off + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat) ∧
    other.toNat < 2 * ksW.nv.toNat ∧ other.toNat ∈ kittenClauseLits ksW (w0 / 2) ∧
    other.toNat < 2 * E.effV ∧ off < E.acap ∧ off + 1 < E.acap ∧
    (ksW.arena[off]?.getD 0#32 ^^^ ksW.arena[off + 1]?.getD 0#32 ^^^ BitVec.ofNat 32 l) =
      other := by
  have hshW := kittenInv_shapes_at hE hinvW hmvW; have hclW := kittenInv_clauses_at hE hinvW hmvW
  have hnvW := hclW.nv_le; have hwf_c := hclW.cl_wf (w0 / 2) hw0_nc
  have hbd_ac : kittenClauseOff ksW (w0 / 2) + kittenClauseSize ksW (w0 / 2) ≤ E.acap :=
    Nat.le_trans hwf_c.1 hclW.alen_le
  have har_ok : ∀ idx < kittenClauseSize ksW (w0 / 2),
      kittenClauseOff ksW (w0 / 2) + idx < E.acap ∧
      (ksW.arena[kittenClauseOff ksW (w0 / 2) + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat :=
      fun idx hidx =>
    ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx _) hbd_ac,
     hwf_c.2.1 _ ((kitten_mem_clauseLits_iff (hshW.arena_len.symm ▸ hbd_ac)).mpr ⟨idx, hidx, rfl⟩)⟩
  have hother_slot_lt : s ^^^ 1 < 2 := by rcases k1_lt2_cases hs_lt with h | h <;> simp [h]
  let other := ksW.arena[kittenClauseOff ksW (w0 / 2) + (s ^^^ 1)]?.getD 0#32
  have hother_nv := (har_ok (s ^^^ 1) (Nat.lt_of_lt_of_le hother_slot_lt hsz2)).2
  have hl_32 : l < 2 ^ 32 :=
    Nat.lt_trans (k1_effV_lt31 hE (Nat.lt_of_lt_of_le _hl_lt (Nat.mul_le_mul_left 2 hnvW)))
      (by decide)
  have har_l : ksW.arena[kittenClauseOff ksW (w0 / 2) + s]?.getD 0#32 = BitVec.ofNat 32 l :=
    BitVec.eq_of_toNat_eq (hlit.trans (k1_ofNat32_toNat hl_32).symm)
  have hxor : (ksW.arena[kittenClauseOff ksW (w0 / 2)]?.getD 0#32 ^^^
      ksW.arena[kittenClauseOff ksW (w0 / 2) + 1]?.getD 0#32 ^^^ BitVec.ofNat 32 l) = other := by
    let off := kittenClauseOff ksW (w0 / 2)
    rcases k1_lt2_cases hs_lt with hs0 | hs1
    · have ha0 : ksW.arena[off]?.getD 0#32 = BitVec.ofNat 32 l := by simpa [hs0] using har_l
      have ha1 : ksW.arena[off + 1]?.getD 0#32 = other := by dsimp only [other, off]; simp [hs0]
      rw [ha0, ha1, BitVec.xor_comm (BitVec.ofNat 32 l) other, BitVec.xor_assoc, BitVec.xor_self,
        BitVec.xor_zero]
    · have ha1 : ksW.arena[off + 1]?.getD 0#32 = BitVec.ofNat 32 l := by simpa [hs1] using har_l
      have ha0 : ksW.arena[off]?.getD 0#32 = other := by dsimp only [other, off]; simp [hs1]
      rw [ha0, ha1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine ⟨har_ok, hother_nv,
    (kitten_mem_clauseLits_iff (hshW.arena_len.symm ▸ hbd_ac)).mpr
      ⟨s ^^^ 1, Nat.lt_of_lt_of_le hother_slot_lt hsz2, rfl⟩,
    Nat.lt_of_lt_of_le hother_nv (Nat.mul_le_mul_left 2 hnvW),
    (har_ok 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hsz2)).1,
    (har_ok 1 (Nat.lt_of_lt_of_le (by decide : 1 < 2) hsz2)).1, hxor⟩

public theorem k1_reloc_addrs {E : KittenSub} {ksW : KittenState} {w0 : Nat} {ri : BitVec 32}
    (hE : E.Valid) (hw_div2 : (BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat = w0 / 2)
    (hoff1_cap : kittenClauseOff ksW (w0 / 2) + 1 < E.acap)
    (hri_cap : kittenClauseOff ksW (w0 / 2) + ri.toNat < E.acap) :
    (ksW.clOff[w0 / 2]?.getD 0#32 + 1#32).toNat = (ksW.clOff[w0 / 2]?.getD 0#32).toNat + 1 ∧
    (ksW.clOff[(BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat]?.getD 0#32 + 1#32).toNat < E.acap ∧
    (ksW.clOff[w0 / 2]?.getD 0#32 + ri).toNat = (ksW.clOff[w0 / 2]?.getD 0#32).toNat + ri.toNat ∧
    (ksW.clOff[(BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat]?.getD 0#32 + ri).toNat < E.acap := by
  unfold kittenClauseOff at hoff1_cap hri_cap
  let base := ksW.clOff[w0 / 2]?.getD 0#32
  have h1 : (base + 1#32).toNat = base.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (k1_acap_lt32 hE hoff1_cap)]
  have h2 : (base + ri).toNat = base.toNat + ri.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (k1_acap_lt32 hE hri_cap)]
  exact ⟨h1, by rw [hw_div2, h1]; exact hoff1_cap, h2, by rw [hw_div2, h2]; exact hri_cap⟩

public theorem k1_reloc_tailEq {L : KittenLayout} {ks0 ksW : KittenState}
    {w repl other nxt prev : BitVec 32} {l arOff ri : Nat}
    (ht : kittenTailEq L ks0 ksW) (hl : l < 2 * ksW.nv.toNat)
    (hrepl : repl.toNat < 2 * ksW.nv.toNat) :
    let ar' := ((ksW.arena.set arOff other).set (arOff + 1) repl).set (arOff + ri)
      (BitVec.ofNat 32 l)
    let wh1 := if prev = 0xFFFFFFFF#32 then ksW.whead.set l nxt else ksW.whead
    let wn1 := if prev = 0xFFFFFFFF#32 then ksW.wnext else ksW.wnext.set prev.toNat nxt
    let wt1 := if nxt = 0xFFFFFFFF#32 then ksW.wtail.set l prev else ksW.wtail
    kittenTailEq L ks0
      (kittenWatchStep0 { ksW with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 }
        w repl other) := by
  intro ar' wh1 wn1 wt1; refine kittenTailEq_trans ht ⟨rfl, rfl, fun v hv _ => ?_⟩
  have h2v : 2 * ksW.nv.toNat ≤ 2 * v := Nat.mul_le_mul_left 2 hv
  have hne : l ≠ 2 * v ∧ l ≠ 2 * v + 1 ∧ repl.toNat ≠ 2 * v ∧ repl.toNat ≠ 2 * v + 1 :=
    ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le hl h2v),
     Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (Nat.le_trans h2v (Nat.le_succ _))),
     Nat.ne_of_lt (Nat.lt_of_lt_of_le hrepl h2v),
     Nat.ne_of_lt (Nat.lt_of_lt_of_le hrepl (Nat.le_trans h2v (Nat.le_succ _)))⟩
  let ks1 : KittenState := { ksW with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 }
  have hwh : (kittenWatchStep0 ks1 w repl other).whead[2 * v]? = ksW.whead[2 * v]? ∧
      (kittenWatchStep0 ks1 w repl other).whead[2 * v + 1]? = ksW.whead[2 * v + 1]? := by
    dsimp only [kittenWatchStep0, ks1, wh1]
    by_cases h1 : wt1[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 <;>
    by_cases h2 : prev = 0xFFFFFFFF#32
    · rw [ite_eq_left h1, ite_eq_left h2]
      exact ⟨(List.getElem?_set_ne hne.2.2.1).trans (List.getElem?_set_ne hne.1),
        (List.getElem?_set_ne hne.2.2.2).trans (List.getElem?_set_ne hne.2.1)⟩
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact ⟨List.getElem?_set_ne hne.2.2.1, List.getElem?_set_ne hne.2.2.2⟩
    · rw [ite_eq_right h1, ite_eq_left h2]
      exact ⟨List.getElem?_set_ne hne.1, List.getElem?_set_ne hne.2.1⟩
    · rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨rfl, rfl⟩
  have hwt : (kittenWatchStep0 ks1 w repl other).wtail[2 * v]? = ksW.wtail[2 * v]? ∧
      (kittenWatchStep0 ks1 w repl other).wtail[2 * v + 1]? = ksW.wtail[2 * v + 1]? := by
    dsimp only [kittenWatchStep0, ks1, wt1]
    by_cases h1 : nxt = 0xFFFFFFFF#32
    · rw [ite_eq_left h1]
      exact ⟨(List.getElem?_set_ne hne.2.2.1).trans (List.getElem?_set_ne hne.1),
        (List.getElem?_set_ne hne.2.2.2).trans (List.getElem?_set_ne hne.2.1)⟩
    · rw [ite_eq_right h1]
      exact ⟨List.getElem?_set_ne hne.2.2.1, List.getElem?_set_ne hne.2.2.2⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, hwh.1, hwh.2, hwt.1, hwt.2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
