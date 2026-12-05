/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Logic.Arith

/-!
# Shared Watch-Chain (`K1WChainCursor`), Relocation & Literal-Flip Lemmas (`Proofs.Kitten.K1Watch`)

Pure `FullMem`-free 2WL preservation, `K1WChainCursor`, `k1WatchSkip_cursor`,
`k1WatchKeep_preserves`, `k1WatchReloc_preserves`, `k1FlipFinish_preserves`, and shared watch
relocation helpers (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure BitVec Mask, List Permutation & `vals` Helpers -/

public theorem k1_bv32_lt31_and_mask {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    x &&& 0x7FFFFFFF#32 = x ∧ x &&& 0x80000000#32 = 0#32 := by
  grind

public theorem k1_bv32_or_bin_mask {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x ||| 0x80000000#32) &&& 0x7FFFFFFF#32 = x ∧
      (x ||| 0x80000000#32) &&& 0x80000000#32 = 0x80000000#32 := by
  have := k1_bv32_lt31_and_mask hx
  simp only [BitVec.and_or_distrib_right]; grind

private theorem k1_count_set_eq {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (v a : α) :
    (xs.set i v).count a + (if xs[i] == a then 1 else 0) =
      xs.count a + (if v == a then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp [List.count_cons]; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
      have := ih (i := i') (by simp at hi; omega); omega

public theorem k1_list_swap_perm {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  rw [List.perm_iff_count]; intro a
  have h1 := k1_count_set_eq xs hi xs[j] a
  have h2 := k1_count_set_eq (xs.set i xs[j]) (i := j) (by simp [hj]) xs[i] a
  by_cases hij : i = j
  · subst hij; simp only [List.getElem_set_self] at h2; omega
  · simp only [List.getElem_set_ne hij] at h2; omega

public theorem k1_drop_take_set_swap {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    {off sz p q : Nat} (hp : p < sz) (hq : q < sz) (hbd : off + sz ≤ xs.length) :
    (((xs.set (off + p) (xs[off + q]'(by omega))).set (off + q)
        (xs[off + p]'(by omega))).drop off |>.take sz).Perm ((xs.drop off).take sz) := by
  have hlen : ((xs.drop off).take sz).length = sz := by simp; omega
  have h1 : (((xs.set (off + p) (xs[off + q]'(by omega))).set (off + q)
      (xs[off + p]'(by omega))).drop off).take sz =
      (((xs.drop off).take sz).set p (((xs.drop off).take sz)[q]'(by omega))).set q
        (((xs.drop off).take sz)[p]'(by omega)) := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < sz
    · have hk1 : k < (((xs.set (off + p) xs[off + q]).set (off + q) xs[off + p]).drop off
          |>.take sz).length := by simp; omega
      have hk2 : k < ((((xs.drop off).take sz).set p ((xs.drop off).take sz)[q]).set q
          ((xs.drop off).take sz)[p]).length := by simp [hlen]; exact hk
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
      simp only [List.getElem_take, List.getElem_drop, Option.some.injEq]
      by_cases hkq : k = q
      · subst hkq
        rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp [hlen, hq])]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hkq)]
        by_cases hkp : k = p
        · subst hkp
          rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp [hlen, hp])]
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hkp)]
          simp [List.getElem_take, List.getElem_drop]
    · have hk1 : (((xs.set (off + p) xs[off + q]).set (off + q) xs[off + p]).drop off
          |>.take sz).length ≤ k := by simp; omega
      have hk2 : ((((xs.drop off).take sz).set p ((xs.drop off).take sz)[q]).set q
          ((xs.drop off).take sz)[p]).length ≤ k := by simp [hlen]; omega
      rw [List.getElem?_eq_none hk1, List.getElem?_eq_none hk2]
  rw [h1]; exact k1_list_swap_perm ((xs.drop off).take sz) (by omega) (by omega)

public theorem k1_drop_take_set_out {α : Type} (xs : List α) {off sz idx : Nat} (v : α)
    (hout : idx < off ∨ off + sz ≤ idx) :
    ((xs.set idx v).drop off).take sz = (xs.drop off).take sz := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, List.length_set]
  · intro k hk1 _
    have : k < sz ∧ off + k < xs.length := by simp at hk1; omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

public theorem k1_vals_some {E : KittenSub} {ks : KittenState} (hsh : ks.ShapesOk E)
    {l : Nat} {v : BitVec 8} (hl : l < 2 * E.effV) (hv : ks.vals[l]?.getD 0#8 = v) :
    ks.vals[l]? = some v := by
  have hvl : l < ks.vals.length := by rw [hsh.vals_len]; exact hl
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

public theorem k1_wchain_cases {wn : List (BitVec 32)} {hd : BitVec 32} {ws : List Nat}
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
    rcases k1_wchain_cases h2 with ⟨_, rfl⟩ | ⟨_, _, _, h2eq, _, _⟩
    · rfl
    · exfalso; have := congrArg BitVec.toNat h2eq; simp at this; omega
  | @cons w1 ws1' hw1 _ ih =>
    rcases k1_wchain_cases h2 with ⟨h2eq, _⟩ | ⟨w2, ws2', hw2, h2eq, rfl, ht2⟩
    · exfalso; have := congrArg BitVec.toNat h2eq; simp at this; omega
    · have ht := congrArg BitVec.toNat h2eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hw1 hwn),
        Nat.mod_eq_of_lt (Nat.lt_trans hw2 hwn)] at ht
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
  rcases k1_wchain_cases hc with ⟨_, rfl⟩ | ⟨w, _, hw, h2eq, _, _⟩
  · rfl
  · exfalso; have h2 := congrArg BitVec.toNat (h2eq.symm.trans heq)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hw hwn),
      show (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide] at h2; omega

private theorem k1_list_flatten_set_append_perm {α : Type} (xs : List (List α)) {i : Nat}
    (hi : i < xs.length) (a : α) :
    (xs.set i (xs[i] ++ [a])).flatten.Perm (a :: xs.flatten) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.flatten_cons, List.getElem_cons_zero, List.append_assoc]
      exact List.perm_middle
    | succ i' =>
      simp only [List.set_cons_succ, List.flatten_cons, List.getElem_cons_succ]
      exact (List.Perm.append_left x (ih (by simp at hi; omega))).trans List.perm_middle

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
    exact KittenWChain.cons (by simp [hw]) (by rw [List.getElem_set_self]; exact KittenWChain.nil)
  | @cons x xs hx htail ih =>
    cases xs with
    | nil =>
      have hx_32 : x < 2 ^ 32 := Nat.lt_trans hx hwn
      have hne_ff : BitVec.ofNat 32 x ≠ 0xFFFFFFFF#32 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_32] at this
        have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        omega
      have htn : (BitVec.ofNat 32 x).toNat = x := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_32]
      have hwx : w ≠ x := fun h => hw_not (by simp [h])
      dsimp only [List.getLast?_singleton]
      simp only [hne_ff, ite_false, htn, List.cons_append, List.nil_append]
      have hx' : x < ((wn.set x (BitVec.ofNat 32 w)).set w 0xFFFFFFFF#32).length := by simp [hx]
      have hw' : w < ((wn.set x (BitVec.ofNat 32 w)).set w 0xFFFFFFFF#32).length := by simp [hw]
      refine KittenWChain.cons hx' ?_
      rw [List.getElem_set_ne hwx, List.getElem_set_self]
      refine KittenWChain.cons hw' ?_
      rw [List.getElem_set_self]; exact KittenWChain.nil
    | cons x' xs' =>
      have hnd_xs : (x' :: xs').Nodup := (List.nodup_cons.mp hnd).2
      have hnx : x ∉ x' :: xs' := (List.nodup_cons.mp hnd).1
      have hnw : w ∉ x' :: xs' := fun h => hw_not (List.mem_cons_of_mem _ h)
      have ih' := ih hnd_xs hnw
      have hlast_eq : (x :: x' :: xs').getLast? = (x' :: xs').getLast? := rfl
      have hex : ∃ u, (x' :: xs').getLast? = some u :=
        ⟨(x' :: xs').getLast (by simp), List.getLast?_eq_some_getLast _⟩
      obtain ⟨u, hu⟩ := hex
      have hu_mem : u ∈ x' :: xs' := List.mem_of_getLast? hu
      have hu_lt : u < wn.length := k1_wchain_lt_length htail u hu_mem
      have hu_32 : u < 2 ^ 32 := Nat.lt_trans hu_lt hwn
      have hne_ff : BitVec.ofNat 32 u ≠ 0xFFFFFFFF#32 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu_32] at this
        have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        omega
      have htn : (BitVec.ofNat 32 u).toNat = u := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu_32]
      have hxu : x ≠ u := fun h => hnx (h ▸ hu_mem)
      have hxw : x ≠ w := fun h => hw_not (by simp [h])
      dsimp only at ih' ⊢
      rw [hlast_eq, hu]
      rw [hu] at ih'
      simp only [hne_ff, ite_false, htn] at ih' ⊢
      have hx' : x < ((wn.set u (BitVec.ofNat 32 w)).set w 0xFFFFFFFF#32).length := by simp [hx]
      refine KittenWChain.cons hx' ?_
      rw [List.getElem_set_ne hxw.symm, List.getElem_set_ne hxu.symm]
      exact ih'

public theorem kittenWatchStep0_preserves_shapes {E : KittenSub} {ks : KittenState}
    (h : ks.ShapesOk E) (w l vo : BitVec 32) : (kittenWatchStep0 ks w l vo).ShapesOk E :=
  { h with whead_len := by dsimp only [kittenWatchStep0]; split <;> simp [h.whead_len]
           wnext_len := by dsimp only [kittenWatchStep0]; split <;> simp [h.wnext_len]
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
  | [], _, _, hi => absurd hi (by simp)
  | x :: tl, hnd, 0, _hi => by
    have ha := List.nodup_append.mp (by simpa using hnd)
    refine ⟨ha.1, fun j hne hj a hai haj => ?_⟩
    cases j with
    | zero => exact hne rfl
    | succ j' =>
      have hj' : j' < tl.length := by simp at hj; exact hj
      exact ha.2.2 a hai a (List.mem_flatten.mpr ⟨tl[j'], List.getElem_mem hj', haj⟩) rfl
  | x :: tl, hnd, i + 1, hi => by
    have ha := List.nodup_append.mp (by simpa using hnd)
    have hi' : i < tl.length := by simp at hi; exact hi
    have ihr := k1_list_flatten_nodup_getElem ha.2.1 hi'
    refine ⟨ihr.1, fun j hne hj a hai haj => ?_⟩
    cases j with
    | zero => exact ha.2.2 a haj a (List.mem_flatten.mpr ⟨tl[i], List.getElem_mem hi', hai⟩) rfl
    | succ j' =>
      exact ihr.2 j' (fun h => hne (congrArg Nat.succ h)) (by simp at hj; exact hj) a hai haj

public theorem kittenWatchStep0_preserves_watches_with {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    {chains : List (List Nat)} {wslot : Nat → Nat}
    (hlen : chains.length = 2 * ks.nv.toNat) (hnd : chains.flatten.Nodup)
    (hwsum : ∀ cid < ks.nc.toNat, wslot (2 * cid) + wslot (2 * cid + 1) = 1)
    (hwc : ∀ x < 2 * ks.nv.toNat,
      KittenWChain ks.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]?.getD []) ∧
      ks.wtail[x]?.getD 0xFFFFFFFF#32 =
        match (chains[x]?.getD []).getLast? with
        | none => 0xFFFFFFFF#32
        | some u => BitVec.ofNat 32 u)
    (hbnd : ∀ x < 2 * ks.nv.toNat, ∀ u ∈ chains[x]?.getD [],
      u < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (u / 2) ∧
      (ks.arena[kittenClauseOff ks (u / 2) + wslot u]?.getD 0#32).toNat = x ∧
      let wb := ks.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (u / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (u / 2) = 2) ∧
      (kittenClauseSize ks (u / 2) = 2 →
        bv = (ks.arena[kittenClauseOff ks (u / 2) + (wslot u ^^^ 1)]?.getD 0#32).toNat))
    {w l ot : BitVec 32} (hw_nc : w.toNat < 2 * ks.nc.toNat) (hw_max : ks.nc.toNat ≤ E.maxCl)
    (hnv : ks.nv.toNat ≤ E.effV) (hl : l.toNat < 2 * ks.nv.toNat)
    (hot : ot.toNat < 2 * ks.nv.toNat)
    (hot_mem : ot.toNat ∈ kittenClauseLits ks (w.toNat / 2))
    (hot_bin : kittenClauseSize ks (w.toNat / 2) = 2 →
      ot.toNat =
        (ks.arena[kittenClauseOff ks (w.toNat / 2) + (wslot w.toNat ^^^ 1)]?.getD 0#32).toNat)
    (hsz : 2 ≤ kittenClauseSize ks (w.toNat / 2))
    (hlit : (ks.arena[kittenClauseOff ks (w.toNat / 2) + wslot w.toNat]?.getD 0#32).toNat =
      l.toNat)
    (hfresh : w.toNat ∉ chains.flatten) :
    let bf := if kittenClauseSize ks (w.toNat / 2) = 2 then 0x80000000#32 else 0#32
    let ks' := kittenWatchStep0 ks w l (ot ||| bf)
    let chains' := chains.set l.toNat (chains[l.toNat]'(by rw [hlen]; exact hl) ++ [w.toNat])
    chains'.length = 2 * ks'.nv.toNat ∧ chains'.flatten.Nodup ∧
    (∀ cid < ks'.nc.toNat, wslot (2 * cid) + wslot (2 * cid + 1) = 1) ∧
    (∀ x < 2 * ks'.nv.toNat,
      KittenWChain ks'.wnext (ks'.whead[x]?.getD 0xFFFFFFFF#32) (chains'[x]?.getD []) ∧
      ks'.wtail[x]?.getD 0xFFFFFFFF#32 =
        match (chains'[x]?.getD []).getLast? with
        | none => 0xFFFFFFFF#32
        | some u => BitVec.ofNat 32 u) ∧
    (∀ x < 2 * ks'.nv.toNat, ∀ u ∈ chains'[x]?.getD [],
      u < 2 * ks'.nc.toNat ∧ 2 ≤ kittenClauseSize ks' (u / 2) ∧
      (ks'.arena[kittenClauseOff ks' (u / 2) + wslot u]?.getD 0#32).toNat = x ∧
      let wb := ks'.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks'.nv.toNat ∧ bv ∈ kittenClauseLits ks' (u / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks' (u / 2) = 2) ∧
      (kittenClauseSize ks' (u / 2) = 2 →
        bv = (ks'.arena[kittenClauseOff ks' (u / 2) + (wslot u ^^^ 1)]?.getD 0#32).toNat)) ∧
    (∀ u, u ∈ chains'.flatten ↔ u = w.toNat ∨ u ∈ chains.flatten) := by
  intro bf ks' chains'
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have hl_ch : l.toNat < chains.length := by omega
  have hwi_len : w.toNat < ks.wnext.length := by rw [hsh.wnext_len]; omega
  have hwbi_len : w.toNat < ks.wblit.length := by rw [hsh.wblit_len]; omega
  have hwh_len : l.toNat < ks.whead.length := by rw [hsh.whead_len]; omega
  have hwt_len : l.toNat < ks.wtail.length := by rw [hsh.wtail_len]; omega
  have hwn_32 : ks.wnext.length < 2 ^ 32 := by rw [hsh.wnext_len]; omega
  have hnd_get := k1_list_flatten_nodup_getElem hnd hl_ch
  have hm1 := k1_bv32_lt31_and_mask (by omega : ot.toNat < 2 ^ 31)
  have hm2 := k1_bv32_or_bin_mask (by omega : ot.toNat < 2 ^ 31)
  refine ⟨by simp [chains', ks', kittenWatchStep0, hlen],
    (k1_list_flatten_set_append_perm chains hl_ch w.toNat).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨hfresh, hnd⟩),
    hwsum, ?_, ?_,
    fun u => by rw [(k1_list_flatten_set_append_perm chains hl_ch w.toNat).mem_iff, List.mem_cons]⟩
  · intro x hx; change x < 2 * ks.nv.toNat at hx; have hx_ch : x < chains.length := by omega
    have hch_old := (hwc x hx).1; have htl_old := (hwc x hx).2
    rw [List.getElem?_eq_getElem hx_ch, Option.getD_some] at hch_old htl_old
    have hcl_x : x < chains'.length := by simp [chains', hx_ch]
    rw [List.getElem?_eq_getElem hcl_x, Option.getD_some]
    have htl_l := (hwc l.toNat hl).2
    rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at htl_l
    have hw_bn : BitVec.ofNat 32 w.toNat = w := by simp
    by_cases hxl : x = l.toNat
    · subst hxl; simp only [chains', List.getElem_set_self]
      have hw_nl : w.toNat ∉ chains[l.toNat]'hl_ch := fun hm =>
        hfresh (List.mem_flatten.mpr ⟨chains[l.toNat], List.getElem_mem hl_ch, hm⟩)
      have hwc_l := k1_wchain_append hwn_32 hnd_get.1 hch_old hwi_len hw_nl
      have hhd_eq : ks'.whead[l.toNat]?.getD 0xFFFFFFFF#32 =
          if ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then BitVec.ofNat 32 w.toNat
          else ks.whead[l.toNat]?.getD 0xFFFFFFFF#32 := by
        dsimp only [ks', kittenWatchStep0]; split
        · rw [List.getElem?_set_self hwh_len, Option.getD_some, hw_bn]
        · rfl
      have hwn_eq : ks'.wnext =
          (if ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then ks.wnext
            else ks.wnext.set (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat
              (BitVec.ofNat 32 w.toNat)).set w.toNat 0xFFFFFFFF#32 := by
        dsimp only [ks', kittenWatchStep0]; rw [hw_bn]
      constructor
      · rw [hhd_eq, hwn_eq, htl_l]; exact hwc_l
      · rw [List.getLast?_concat]
        simp [ks', kittenWatchStep0, List.getElem?_set_self hwt_len, hw_bn]
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)]
      have hwt_x : ks'.wtail[x]?.getD 0xFFFFFFFF#32 = ks.wtail[x]?.getD 0xFFFFFFFF#32 := by
        dsimp only [ks', kittenWatchStep0]; rw [List.getElem?_set_ne (Ne.symm hxl)]
      have hwh_x : ks'.whead[x]?.getD 0xFFFFFFFF#32 = ks.whead[x]?.getD 0xFFFFFFFF#32 := by
        dsimp only [ks', kittenWatchStep0]; split
        · exact congrArg (·.getD 0xFFFFFFFF#32) (List.getElem?_set_ne (Ne.symm hxl))
        · rfl
      refine ⟨?_, by rw [hwt_x, htl_old]⟩
      rw [hwh_x]
      refine k1_wchain_congr hch_old fun u hu => ?_
      have hune : u ≠ w.toNat := fun heq => hfresh
        (heq ▸ List.mem_flatten.mpr ⟨chains[x], List.getElem_mem hx_ch, hu⟩)
      dsimp only [ks', kittenWatchStep0]
      rw [List.getElem?_set_ne hune.symm]
      split
      · rfl
      · next htl_ne =>
        have htl_u_ne : (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat ≠ u := by
          cases hlast : (chains[l.toNat]'hl_ch).getLast? with
          | none => rw [hlast] at htl_l; exact absurd htl_l htl_ne
          | some tl_u =>
            have htl_mem : tl_u ∈ chains[l.toNat]'hl_ch := List.mem_of_getLast? hlast
            have htl_lt : tl_u < ks.wnext.length :=
              k1_wchain_lt_length (hwc l.toNat hl).1 tl_u
                (by simpa [List.getElem?_eq_getElem hl_ch] using htl_mem)
            have htl_to : (BitVec.ofNat 32 tl_u).toNat = tl_u := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htl_lt hwn_32)]
            rw [hlast] at htl_l; rw [htl_l, htl_to]
            intro h; subst h; exact hnd_get.2 x hxl hx_ch tl_u htl_mem hu
        exact (List.getElem?_set_ne htl_u_ne).symm
  · intro x hx u hu; change x < 2 * ks.nv.toNat at hx; have hx_ch : x < chains.length := by omega
    rw [List.getElem?_eq_getElem (by simp [chains', hx_ch]), Option.getD_some] at hu
    have hold_case : u ∈ chains[x]'hx_ch → u < 2 * ks'.nc.toNat ∧
        2 ≤ kittenClauseSize ks' (u / 2) ∧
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
      refine ⟨h1, h2, h3, ?_⟩
      rwa [show ks'.wblit[u]? = ks.wblit[u]? from List.getElem?_set_ne hune.symm]
    by_cases hxl : x = l.toNat
    · subst hxl; simp only [chains', List.getElem_set_self] at hu
      rcases List.mem_append.mp hu with hu_old | hu_new
      · exact hold_case hu_old
      · simp only [List.mem_singleton] at hu_new; subst hu_new
        refine ⟨hw_nc, hsz, hlit, ?_⟩
        dsimp only; rw [show ks'.wblit[w.toNat]?.getD 0#32 = ot ||| bf by
          simp [ks', kittenWatchStep0, List.getElem?_set_self hwbi_len]]
        by_cases hb2 : kittenClauseSize ks (w.toNat / 2) = 2
        · have hbf : bf = 0x80000000#32 := by simp [bf, hb2]
          rw [hbf, hm2.1, hm2.2]
          exact ⟨hot, hot_mem, ⟨fun _ => hb2, fun _ => by decide⟩, fun _ => hot_bin hb2⟩
        · have hbf : bf = 0#32 := by simp [bf, hb2]
          rw [hbf, BitVec.or_zero, hm1.1, hm1.2]
          exact ⟨hot, hot_mem, ⟨fun h => absurd rfl h, fun h => absurd h hb2⟩, fun h =>
            absurd h hb2⟩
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
          | none => 0xFFFFFFFF#32
          | some w => BitVec.ofNat 32 w) →
      2 * cid.toNat ∉ chains.flatten ∧ 2 * cid.toNat + 1 ∉ chains.flatten) :
    KittenWatchesOk (kittenWatchStep ks cid l0 l1) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  obtain ⟨chains, wslot, hlen, hnd, hwsum, hwc, hbnd⟩ := hw
  obtain ⟨hf0, hf1⟩ := hfwd chains hlen hnd hwc
  have hw0 := k1_bv32_cid_w0 hc_lt (by omega)
  have hw1 := k1_bv32_cid_w1 hc_lt (by omega)
  let w0 := cid <<< 1; let w1 := w0 ||| 1#32
  have hdiv0 : w0.toNat / 2 = cid.toNat := by rw [hw0.1]; omega
  have hdiv1 : w1.toNat / 2 = cid.toNat := by rw [hw1.1]; omega
  let wslot' : Nat → Nat := fun u => if u / 2 = cid.toNat then u % 2 else wslot u
  have hwsum' : ∀ c < ks.nc.toNat, wslot' (2 * c) + wslot' (2 * c + 1) = 1 := fun c hc => by
    dsimp only [wslot']
    by_cases hcc : c = cid.toNat
    · subst hcc
      have hc0 : (2 * cid.toNat) / 2 = cid.toNat := by omega
      have hc1 : (2 * cid.toNat + 1) / 2 = cid.toNat := by omega
      simp [hc0, hc1]
    · have hc0 : (2 * c) / 2 ≠ cid.toNat := by omega
      have hc1 : (2 * c + 1) / 2 ≠ cid.toNat := by omega
      simp only [hc0, hc1, ↓reduceIte]; exact hwsum c hc
  have hws0 : wslot' w0.toNat = 0 := by
    dsimp only [wslot']; simp only [hdiv0, ↓reduceIte]; rw [hw0.1]; omega
  have hws1 : wslot' w1.toNat = 1 := by
    dsimp only [wslot']; simp only [hdiv1, ↓reduceIte]; rw [hw1.1]; omega
  have hbnd_ws : ∀ x < 2 * ks.nv.toNat, ∀ u ∈ chains[x]?.getD [],
      u < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (u / 2) ∧
      (ks.arena[kittenClauseOff ks (u / 2) + wslot' u]?.getD 0#32).toNat = x ∧
      let wb := ks.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (u / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (u / 2) = 2) ∧
      (kittenClauseSize ks (u / 2) = 2 →
        bv = (ks.arena[kittenClauseOff ks (u / 2) + (wslot' u ^^^ 1)]?.getD 0#32).toNat) := by
    intro x hx u hu
    have hch_x : x < chains.length := by omega
    have hu_flat : u ∈ chains.flatten :=
      List.mem_flatten.mpr ⟨chains[x], List.getElem_mem hch_x, by
        simpa [List.getElem?_eq_getElem hch_x] using hu⟩
    have hune : u / 2 ≠ cid.toNat := fun h => by
      rcases Nat.mod_two_eq_zero_or_one u with hm | hm
      · exact hf0 (by rw [show 2 * cid.toNat = u by omega]; exact hu_flat)
      · exact hf1 (by rw [show 2 * cid.toNat + 1 = u by omega]; exact hu_flat)
    have hws_u : wslot' u = wslot u := by simp only [wslot', hune, ↓reduceIte]
    simpa only [hws_u] using hbnd x hx u hu
  have hstep0 := kittenWatchStep0_preserves_watches_with hE hsh hlen hnd hwsum' hwc hbnd_ws
    (w := w0) (l := l0) (ot := l1) (by omega) hc_max hnv hl0 hl1 (by rwa [hdiv0])
    (fun _ => by rw [hdiv0, hws0]; exact hlit1.symm)
    (by rwa [hdiv0]) (by rw [hdiv0, hws0]; exact hlit0)
    (by rw [hw0.1]; exact hf0)
  have hsh0 := kittenWatchStep0_preserves_shapes hsh w0 l0
    (l1 ||| (if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32))
  have h1 := kittenWatchStep0_preserves_watches_with hE hsh0 hstep0.1 hstep0.2.1 hstep0.2.2.1
    hstep0.2.2.2.1 hstep0.2.2.2.2.1 (w := w1) (l := l1) (ot := l0)
    (by change w1.toNat < 2 * ks.nc.toNat; omega)
    hc_max (by dsimp only [kittenWatchStep0]; exact hnv) hl1 hl0
    (by dsimp only [kittenWatchStep0, kittenClauseLits, kittenClauseOff, kittenClauseSize];
        rwa [hdiv1])
    (fun _ => by
      dsimp only [kittenWatchStep0, kittenClauseOff]
      rw [hdiv1, hws1]; exact hlit0.symm)
    (by dsimp only [kittenWatchStep0, kittenClauseSize]; rwa [hdiv1])
    (by
      dsimp only [kittenWatchStep0, kittenClauseOff]
      rw [hdiv1, hws1]; exact hlit1)
    (fun hm => by
      rcases (hstep0.2.2.2.2.2 w1.toNat).mp hm with h | h
      · rw [hw0.1, hw1.1] at h; omega
      · exact hf1 (by rwa [← hw1.1]))
  have hbf : (if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32) =
      if ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2
      then 0x80000000#32 else 0#32 := by
    rw [hdiv0]; rfl
  have hcl1 : kittenClauseSize (kittenWatchStep0 ks w0 l0
      (l1 ||| if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32))
      (w1.toNat / 2) = kittenClauseSize ks (w0.toNat / 2) := by
    dsimp only [kittenClauseSize, kittenWatchStep0]; rw [hdiv0, hdiv1]
  rw [hcl1] at h1
  let chains1 := chains.set l0.toNat (chains[l0.toNat]'(by omega) ++ [w0.toNat])
  refine ⟨chains1.set l1.toNat (chains1[l1.toNat]'(by simp [chains1]; omega) ++ [w1.toNat]),
    wslot', ?_⟩
  simpa only [kittenWatchStep, ← hbf] using ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩

/-! ## 3. `K1WChainCursor`, Relocation, & Literal-Flip Preservation -/

private theorem k1_list_flatten_set_sub_perm {α : Type} (xs : List (List α)) {l : Nat}
    (hi : l < xs.length) (done todo' : List α) (w0 : α)
    (heq : xs[l]'hi = done ++ w0 :: todo') :
    xs.flatten.Perm (w0 :: (xs.set l (done ++ todo')).flatten) := by
  induction xs generalizing l with
  | nil => simp at hi
  | cons x tl ih => cases l with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      simp only [List.set_cons_zero, List.flatten_cons, heq, List.append_assoc]
      exact List.perm_middle
    | succ l' =>
      simp only [List.getElem_cons_succ] at heq
      simp only [List.set_cons_succ, List.flatten_cons]
      exact ((ih (by simp at hi; omega) heq).append_left x).trans List.perm_middle

public theorem k1_wchain_bypass {wn : List (BitVec 32)} {hd nxt : BitVec 32}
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
          exact k1_wchain_congr htail2 fun y hy => (List.getElem?_set_ne (fun h : u = y =>
            hu_nt (h ▸ hy))).symm
        exact KittenWChain.cons (by simp [hu]) (by rw [List.getElem_set_self]; exact htail_c)
  | cons x xs ih =>
    simp only [List.cons_append] at hc hnd ⊢
    rcases k1_wchain_cases hc with ⟨_, hc_nil⟩ | ⟨x', ws1, hx', hhd, hcons, htail⟩
    · cases hc_nil
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons; subst hhd
      have hnd_x := List.nodup_cons.mp hnd
      have hxu : x ≠ u := fun h => hnd_x.1 (h ▸ List.mem_append_right xs List.mem_cons_self)
      have hxs_s : x < (wn.set u nxt).length := by simp [hx']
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
  have := kittenSub_effV_bounds hE; obtain ⟨chains, wslot, hlen, hnd, hwsum, hwc, hbnd⟩ := hw
  have hwh_eq : ks.whead[l]?.getD 0#32 = ks.whead[l]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem (by rw [hsh.whead_len]; omega)]; rfl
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
  rcases k1_nat_xor1_cases w0 with ⟨hm, hx⟩ | ⟨hm, hx⟩
  · have h0 : 2 * (w0 / 2) = w0 := by omega
    have h1 : 2 * (w0 / 2) + 1 = w0 ^^^ 1 := by omega
    rw [h1, h0] at hsum
    have hlt : wslot w0 < 2 := by omega
    have hwx : wslot (w0 ^^^ 1) = 1 - wslot w0 := by omega
    rw [hwx]; rcases (show wslot w0 = 0 ∨ wslot w0 = 1 by omega) with h | h <;> simp [h]
  · have h1 : 2 * (w0 / 2) + 1 = w0 := by omega
    have h0 : 2 * (w0 / 2) = w0 ^^^ 1 := by omega
    rw [h1, h0] at hsum
    have hlt : wslot w0 < 2 := by omega
    have hwx : wslot (w0 ^^^ 1) = 1 - wslot w0 := by omega
    rw [hwx]; rcases (show wslot w0 = 0 ∨ wslot w0 = 1 by omega) with h | h <;> simp [h]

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
  have := kittenSub_maxCl_bounds hE
  obtain ⟨w0, todo', hw0, htd, hw_eq, htail⟩ := k1_wchain_getElem_of_eq wc.tail_wc hne
  have hb := wc.chains_bnd l hl w0
    (by rw [wc.chain_l, htd]; exact List.mem_append_right _ List.mem_cons_self)
  have hsum := wc.wslot_sum (w0 / 2) (by omega)
  obtain ⟨hws_lt, hws_xor⟩ := k1_wslot_partner hsum
  refine ⟨w0, todo', hw0, htd, hw_eq, hb.1, by omega, by grind, by grind, hws_lt, hws_xor,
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
  have := kittenSub_maxCl_bounds hE
  have hnxt_eq : ks.wnext[w0]?.getD 0#32 = ks.wnext[w0]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hw0_len]; rfl
  rcases k1_wchain_cases wc.tail_wc with ⟨_, hnil⟩ | ⟨w0', _, hw0', hw_eq, hcons, htail'⟩
  · cases hnil
  · obtain ⟨_, rfl⟩ := List.cons.inj hcons
    have hw0_eq : w0 = w0' := by
      have ht := congrArg BitVec.toNat hw_eq; rw [hsh.wnext_len] at hw0_len hw0'
      simpa [Nat.mod_eq_of_lt (by omega : w0 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : w0' < 2 ^ 32)] using ht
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
  have := kittenSub_effV_bounds hE
  have hsh := hinv.shapes; have hnv := hinv.clauses.nv_le
  have hnc := hinv.clauses.nc_le
  have hmk := k1_bv32_lt31_and_mask (by omega : other.toNat < 2 ^ 31)
  have hb0 := wc.chains_bnd l hl w0 (by rw [wc.chain_l]; simp)
  have hwn_len : w0 < ks.wnext.length := by rw [hsh.wnext_len]; omega
  have hwc1 := k1WatchSkip_cursor hE hsh wc hwn_len
  have wc' : K1WChainCursor ks' l chains wslot (done ++ [w0]) todo' (BitVec.ofNat 32 w0)
    (ks.wnext[w0]?.getD 0#32) := by
    refine ⟨hwc1.len_eq, hwc1.nodup, hwc1.wslot_sum, hwc1.chain_l, hwc1.chains_wc, ?_,
      hwc1.tail_wc, hwc1.prev_rel⟩
    intro x hx u hu; have hbu := wc.chains_bnd x hx u hu; refine ⟨hbu.1, hbu.2.1, hbu.2.2.1, ?_⟩
    by_cases hu0 : u = w0
    · dsimp only [ks'] at *; rw [hu0]
      rw [List.getElem?_set_self (by rw [hsh.wblit_len]; omega), Option.getD_some, hmk.1, hmk.2]
      exact ⟨hoth, hot_mem, ⟨fun h => absurd rfl h, fun h => absurd h hsz3⟩, fun h => absurd h hsz3⟩
    · dsimp only [ks']; rw [List.getElem?_set_ne (Ne.symm hu0)]; exact hbu.2.2.2
  exact ⟨⟨hinv.heff, { hsh with wblit_len := by simp [ks', hsh.wblit_len] },
    kittenClausesOk_cast hinv.clauses, wc'.watchesOk,
    kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩, wc'⟩

private theorem k1WatchReloc_step0_cursor {ks1 : KittenState} {l w0 : Nat}
    {w repl other prev nxt : BitVec 32} {chains1 : List (List Nat)} {wslot' : Nat → Nat}
    {done todo' : List Nat} (hl : l < 2 * ks1.nv.toNat) (hrepl_nv : repl.toNat < 2 * ks1.nv.toNat)
    (hrepl_ne : repl.toNat ≠ l) (hw_tn : w.toNat = w0)
    (hch1_len : chains1.length = 2 * ks1.nv.toNat)
    (hch1_nd : chains1.flatten.Nodup) (hch1_l_eq : chains1[l]?.getD [] = done ++ todo')
    (hnd_l : (done ++ w0 :: todo').Nodup)
    (hwc1 : ∀ x < 2 * ks1.nv.toNat,
      KittenWChain ks1.wnext (ks1.whead[x]?.getD 0xFFFFFFFF#32) (chains1[x]?.getD []) ∧
      ks1.wtail[x]?.getD 0xFFFFFFFF#32 = match (chains1[x]?.getD []).getLast? with
        | none => 0xFFFFFFFF#32 | some u => BitVec.ofNat 32 u)
    (hwn1_32 : ks1.wnext.length < 2 ^ 32)
    (htail1 : KittenWChain ks1.wnext nxt todo')
    (hprev1 : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧ ks1.whead[l]?.getD 0xFFFFFFFF#32 = nxt) ∨
      (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
        u < ks1.wnext.length ∧ ks1.wnext[u]?.getD 0xFFFFFFFF#32 = nxt))
    {chains' : List (List Nat)}
    (hch'_def : chains' = chains1.set repl.toNat
      (chains1[repl.toNat]'(by rw [hch1_len]; exact hrepl_nv) ++ [w.toNat]))
    (hw_len : chains'.length = 2 * (kittenWatchStep0 ks1 w repl other).nv.toNat)
    (hw_nd : chains'.flatten.Nodup)
    (hw_sum : ∀ c < (kittenWatchStep0 ks1 w repl other).nc.toNat,
      wslot' (2 * c) + wslot' (2 * c + 1) = 1)
    (hw_ok : ∀ x < 2 * (kittenWatchStep0 ks1 w repl other).nv.toNat,
      KittenWChain (kittenWatchStep0 ks1 w repl other).wnext
        ((kittenWatchStep0 ks1 w repl other).whead[x]?.getD 0xFFFFFFFF#32)
        (chains'[x]?.getD []) ∧
      (kittenWatchStep0 ks1 w repl other).wtail[x]?.getD 0xFFFFFFFF#32 =
        match (chains'[x]?.getD []).getLast? with
        | none => 0xFFFFFFFF#32 | some u => BitVec.ofNat 32 u)
    (hw_bnd : ∀ x < 2 * (kittenWatchStep0 ks1 w repl other).nv.toNat,
      ∀ u ∈ chains'[x]?.getD [],
      u < 2 * (kittenWatchStep0 ks1 w repl other).nc.toNat ∧
      2 ≤ kittenClauseSize (kittenWatchStep0 ks1 w repl other) (u / 2) ∧
      ((kittenWatchStep0 ks1 w repl other).arena[
        kittenClauseOff (kittenWatchStep0 ks1 w repl other) (u / 2) + wslot' u]?.getD 0#32).toNat =
        x ∧
      (((kittenWatchStep0 ks1 w repl other).wblit[u]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat <
        2 * (kittenWatchStep0 ks1 w repl other).nv.toNat ∧
      (((kittenWatchStep0 ks1 w repl other).wblit[u]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat ∈
        kittenClauseLits (kittenWatchStep0 ks1 w repl other) (u / 2) ∧
      (((kittenWatchStep0 ks1 w repl other).wblit[u]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ↔
        kittenClauseSize (kittenWatchStep0 ks1 w repl other) (u / 2) = 2) ∧
      (kittenClauseSize (kittenWatchStep0 ks1 w repl other) (u / 2) = 2 →
        (((kittenWatchStep0 ks1 w repl other).wblit[u]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat =
          ((kittenWatchStep0 ks1 w repl other).arena[
            kittenClauseOff (kittenWatchStep0 ks1 w repl other) (u / 2) +
              (wslot' u ^^^ 1)]?.getD 0#32).toNat)) :
    K1WChainCursor (kittenWatchStep0 ks1 w repl other) l chains' wslot' done todo' prev nxt := by
  let ks' := kittenWatchStep0 ks1 w repl other
  have hch1_l : l < chains1.length := by rw [hch1_len]; exact hl
  have hch1_r : repl.toNat < chains1.length := by rw [hch1_len]; exact hrepl_nv
  have hch'_l : l < chains'.length := by rw [hch'_def, List.length_set]; exact hch1_l
  have hcl'_eq : chains'[l]?.getD [] = done ++ todo' := by
    rw [hch'_def, List.getElem?_set_ne hrepl_ne, hch1_l_eq]
  have hw0_nt : w0 ∉ todo' := (List.nodup_cons.mp (List.nodup_append.mp hnd_l).2.1).1
  have htl_not_in_l : ∀ (tl_u : Nat), tl_u ∈ chains1[repl.toNat]'hch1_r →
      tl_u ∉ done ++ todo' := fun tl_u hmem hmem_l => by
    have hnd_get1 := k1_list_flatten_nodup_getElem hch1_nd hch1_r
    have hmem_l' : tl_u ∈ chains1[l]'hch1_l := by
      rw [List.getElem?_eq_getElem hch1_l, Option.getD_some] at hch1_l_eq
      exact hch1_l_eq ▸ hmem_l
    exact hnd_get1.2 l hrepl_ne.symm hch1_l tl_u hmem hmem_l'
  have htail' : KittenWChain ks'.wnext nxt todo' := by
    change KittenWChain ((if ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then
      ks1.wnext else ks1.wnext.set (ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32).toNat w).set
      w.toNat 0xFFFFFFFF#32) nxt todo'
    rw [hw_tn]
    refine k1_wchain_congr htail1 fun y hy => ?_
    rw [List.getElem?_set_ne (fun h : w0 = y => hw0_nt (h ▸ hy))]
    split
    · rfl
    · next htl_ne =>
      have hlast := (hwc1 repl.toNat hrepl_nv).2
      rw [List.getElem?_eq_getElem hch1_r, Option.getD_some] at hlast
      cases hlst : (chains1[repl.toNat]'hch1_r).getLast? with
      | none => rw [hlst] at hlast; exact absurd hlast htl_ne
      | some tl_u =>
        have htl_mem : tl_u ∈ chains1[repl.toNat]'hch1_r := List.mem_of_getLast? hlst
        have htl_lt : tl_u < ks1.wnext.length :=
          k1_wchain_lt_length (hwc1 repl.toNat hrepl_nv).1 tl_u
            (by simpa [List.getElem?_eq_getElem hch1_r] using htl_mem)
        have htl_to : (BitVec.ofNat 32 tl_u).toNat = tl_u := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htl_lt hwn1_32)]
        rw [hlst] at hlast; rw [hlast, htl_to]
        exact (List.getElem?_set_ne (fun h : tl_u = y =>
          htl_not_in_l tl_u htl_mem (h ▸ List.mem_append_right _ hy))).symm
  have hprev' : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧ ks'.whead[l]?.getD 0xFFFFFFFF#32 = nxt) ∨
      (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
        u < ks'.wnext.length ∧ ks'.wnext[u]?.getD 0xFFFFFFFF#32 = nxt) := by
    rcases hprev1 with ⟨hd, hp, hwh_l⟩ | ⟨pfx, u, hde, hp_eq, hu_len, hwn_u⟩
    · left; refine ⟨hd, hp, ?_⟩
      change (if ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then
        ks1.whead.set repl.toNat w else ks1.whead)[l]?.getD 0xFFFFFFFF#32 = nxt
      split
      · rw [List.getElem?_set_ne hrepl_ne]; exact hwh_l
      · exact hwh_l
    · right
      have hune : w0 ≠ u := fun heq => by
        rw [hde] at hnd_l
        exact (List.nodup_append.mp hnd_l).2.2 u (by simp) w0 List.mem_cons_self heq.symm
      have hu_len' : u < ks'.wnext.length := by
        dsimp only [ks', kittenWatchStep0]; split <;> simp [hu_len]
      refine ⟨pfx, u, hde, hp_eq, hu_len', ?_⟩
      change ((if ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then ks1.wnext
        else ks1.wnext.set (ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32).toNat w).set
        w.toNat 0xFFFFFFFF#32)[u]?.getD 0xFFFFFFFF#32 = nxt
      rw [hw_tn, List.getElem?_set_ne hune]
      split
      · exact hwn_u
      · next htl_ne =>
        have hlast := (hwc1 repl.toNat hrepl_nv).2
        rw [List.getElem?_eq_getElem hch1_r, Option.getD_some] at hlast
        cases hlst : (chains1[repl.toNat]'hch1_r).getLast? with
        | none => rw [hlst] at hlast; exact absurd hlast htl_ne
        | some tl_u =>
          have htl_mem : tl_u ∈ chains1[repl.toNat]'hch1_r := List.mem_of_getLast? hlst
          have htl_lt : tl_u < ks1.wnext.length :=
            k1_wchain_lt_length (hwc1 repl.toNat hrepl_nv).1 tl_u
              (by simpa [List.getElem?_eq_getElem hch1_r] using htl_mem)
          have htl_to : (BitVec.ofNat 32 tl_u).toNat = tl_u := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htl_lt hwn1_32)]
          rw [hlst] at hlast; rw [hlast, htl_to]
          rw [List.getElem?_set_ne (fun h : tl_u = u =>
            htl_not_in_l tl_u htl_mem (h ▸ by rw [hde]; simp))]
          exact hwn_u
  exact ⟨hw_len, hw_nd, hw_sum, hcl'_eq, hw_ok, hw_bnd, htail', hprev'⟩

private theorem k1WatchReloc_arena_perm (arena : List (BitVec 32)) {off sz slot ri : Nat}
    {lv other repl : BitVec 32} (hslot : slot < 2) (hri_ge : 2 ≤ ri) (hri_lt : ri < sz)
    (hoff_le : off + sz ≤ arena.length)
    (hother_lt : off + (slot ^^^ 1) < arena.length)
    (har_slot : arena[off + slot]'(by omega) = lv)
    (hother_get : arena[off + (slot ^^^ 1)]'hother_lt = other)
    (hrepl_get : arena[off + ri]'(by omega) = repl) :
    let ar' := ((arena.set off other).set (off + 1) repl).set (off + ri) lv
    ((ar'.drop off).take sz).Perm ((arena.drop off).take sz) := by
  intro ar'
  have hslot_0 : off + 0 < arena.length := by omega
  have hslot_1 : off + 1 < arena.length := by omega
  have hrepl_lt : off + ri < arena.length := by omega
  rcases (show slot = 0 ∨ slot = 1 by omega) with hs0 | hs1
  · have har0 : arena[off + 0]'hslot_0 = lv := by simpa [hs0] using har_slot
    have har1 : arena[off + 1]'hslot_1 = other := by
      have := hother_get; simp only [hs0] at this; exact this
    let ar_s1 := (arena.set (off + 0) (arena[off + 1]'hslot_1)).set (off + 1)
      (arena[off + 0]'hslot_0)
    have hp1 : ((ar_s1.drop off).take sz).Perm ((arena.drop off).take sz) :=
      k1_drop_take_set_swap arena (off := off) (sz := sz) (p := 0) (q := 1)
        (by omega) (by omega) hoff_le
    have har_s1_len : ar_s1.length = arena.length := by simp [ar_s1]
    have har_s1_1 : off + 1 < ar_s1.length := by rw [har_s1_len]; exact hslot_1
    have har_s1_ri : off + ri < ar_s1.length := by rw [har_s1_len]; exact hrepl_lt
    have hs1_1 : ar_s1[off + 1]'har_s1_1 = lv := by
      dsimp only [ar_s1]; rw [List.getElem_set_self]; exact har0
    have hs1_ri : ar_s1[off + ri]'har_s1_ri = repl := by
      simp only [ar_s1, List.getElem_set_ne (by omega : off + 1 ≠ off + ri),
        List.getElem_set_ne (by omega : off + 0 ≠ off + ri)]
      exact hrepl_get
    have har'_s2 : ar' = (ar_s1.set (off + 1) (ar_s1[off + ri]'har_s1_ri)).set (off + ri)
        (ar_s1[off + 1]'har_s1_1) := by
      rw [hs1_1, hs1_ri]
      apply List.ext_getElem (by simp [ar', ar_s1])
      intro idx hidx1 _
      by_cases hi_ri : idx = off + ri
      · subst hi_ri; rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hi_ri), List.getElem_set_ne (Ne.symm hi_ri)]
        by_cases hi_1 : idx = off + 1
        · subst hi_1; rw [List.getElem_set_self, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hi_1), List.getElem_set_ne (Ne.symm hi_1)]
          by_cases hi_0 : idx = off
          · subst idx; rw [List.getElem_set_self]; dsimp only [ar_s1]
            rw [List.getElem_set_ne (by omega : off + 1 ≠ off)]
            simp only [Nat.add_zero]; rw [List.getElem_set_self]; exact har1.symm
          · rw [List.getElem_set_ne (Ne.symm hi_0)]; dsimp only [ar_s1]
            rw [List.getElem_set_ne (Ne.symm hi_1),
              List.getElem_set_ne (by omega : off + 0 ≠ idx)]
    have hp2 : ((ar'.drop off).take sz).Perm ((ar_s1.drop off).take sz) := by
      rw [har'_s2]
      exact k1_drop_take_set_swap ar_s1 (off := off) (sz := sz) (p := 1) (q := ri)
        (by omega) hri_lt (by rw [har_s1_len]; exact hoff_le)
    exact hp2.trans hp1
  · have har0 : arena[off + 0]'hslot_0 = other := by
      have := hother_get; simp only [hs1] at this; exact this
    have har1 : arena[off + 1]'hslot_1 = lv := by simpa [hs1] using har_slot
    have har'_s1 : ar' = (arena.set (off + 1) (arena[off + ri]'hrepl_lt)).set
        (off + ri) (arena[off + 1]'hslot_1) := by
      rw [hrepl_get, har1]
      apply List.ext_getElem (by simp [ar'])
      intro idx hidx1 _
      by_cases hi_ri : idx = off + ri
      · subst hi_ri; rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hi_ri), List.getElem_set_ne (Ne.symm hi_ri)]
        by_cases hi_1 : idx = off + 1
        · subst hi_1; rw [List.getElem_set_self, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hi_1), List.getElem_set_ne (Ne.symm hi_1)]
          by_cases hi_0 : idx = off
          · subst idx; rw [List.getElem_set_self]; exact har0.symm
          · rw [List.getElem_set_ne (Ne.symm hi_0)]
    rw [har'_s1]
    exact k1_drop_take_set_swap arena (off := off) (sz := sz) (p := 1) (q := ri)
      (by omega) hri_lt hoff_le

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
  let E := kittenSubOf L ks.max_v.toNat
  have hE := kittenSubOf_valid hL ks.max_v.toNat
  have hev_b : 256 ≤ E.effV ∧ E.effV ≤ 8192 ∧ E.effV % 2 = 0 := kittenSub_effV_bounds hE
  have hmc_b : 2048 ≤ E.maxCl ∧ E.maxCl ≤ 32768 := kittenSub_maxCl_bounds hE
  have hsh : ks.ShapesOk E := hinv.shapes; have hcl : KittenClausesOk E P ks := hinv.clauses
  have hnv : ks.nv.toNat ≤ E.effV := hcl.nv_le; have hnc : ks.nc.toNat ≤ E.maxCl := hcl.nc_le
  have hch_l : l < chains.length := by rw [wc.len_eq]; exact hl
  have hb0 := wc.chains_bnd l hl w0
    (by rw [wc.chain_l]; exact List.mem_append_right _ List.mem_cons_self)
  have hcid_lt : cid < ks.nc.toNat := by dsimp only [cid]; omega
  have hwf_c := hinv.clauses.cl_wf cid hcid_lt
  have hsz_ge : 2 ≤ kittenClauseSize ks cid := hb0.2.1
  have hsz_ne2 : kittenClauseSize ks cid ≠ 2 := by dsimp only [cid]; omega
  have hwsum_c := wc.wslot_sum cid hcid_lt
  let slot := wslot w0
  have hslot_lt : slot < 2 := (k1_wslot_partner (by simpa [cid] using hwsum_c)).1
  have hother_slot_lt : slot ^^^ 1 < 2 := by
    rcases (show slot = 0 ∨ slot = 1 by omega) with h | h <;> simp [h]
  have hoff_le : off + kittenClauseSize ks cid ≤ ks.alen.toNat := hwf_c.1
  have har_len : ks.arena.length = E.acap := hsh.arena_len
  have hal_le : ks.alen.toNat ≤ E.acap := hinv.clauses.alen_le
  have hwn_len : w0 < ks.wnext.length := by rw [hsh.wnext_len]; have := hb0.1; omega
  have hwh_len : l < ks.whead.length := by rw [hsh.whead_len]; omega
  have hwt_len : l < ks.wtail.length := by rw [hsh.wtail_len]; omega
  have hwn_32 : ks.wnext.length < 2 ^ 32 := by rw [hsh.wnext_len]; omega
  have hnxt_eq : nxt = ks.wnext[w0]'hwn_len := by
    dsimp only [nxt]; rw [List.getElem?_eq_getElem hwn_len, Option.getD_some]
  have har_slot : ks.arena[off + slot]'(by
      dsimp only [off, cid] at *; omega) = BitVec.ofNat 32 l := by
    have ha := hb0.2.2.1
    rw [List.getElem?_eq_getElem (by dsimp only [off, cid] at *; omega),
      Option.getD_some] at ha
    exact BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_ofNat]; exact ha.trans (Nat.mod_eq_of_lt (by omega)).symm)
  have hrepl_lt_ar : off + ri < ks.arena.length := by dsimp only [off, cid] at *; omega
  have hother_lt_ar : off + (slot ^^^ 1) < ks.arena.length := by dsimp only [off, cid] at *; omega
  have hother_get : ks.arena[off + (slot ^^^ 1)]'hother_lt_ar = other := by
    rw [hother_eq]; change ks.arena[off + (slot ^^^ 1)]'hother_lt_ar =
      ks.arena[off + (slot ^^^ 1)]?.getD 0#32
    rw [List.getElem?_eq_getElem hother_lt_ar, Option.getD_some]
  have hrepl_get : ks.arena[off + ri]'hrepl_lt_ar = repl := by
    rw [hrepl_eq]; change ks.arena[off + ri]'hrepl_lt_ar = ks.arena[off + ri]?.getD 0#32
    rw [List.getElem?_eq_getElem hrepl_lt_ar, Option.getD_some]
  have hrepl_mem : repl.toNat ∈ kittenClauseLits ks cid := by
    rw [hrepl_eq, kitten_mem_clauseLits_iff (by dsimp only [off, cid] at *; omega)]
    exact ⟨ri, hri_lt, rfl⟩
  have hrepl_nv := hwf_c.2.1 _ hrepl_mem
  have hother_mem : other.toNat ∈ kittenClauseLits ks cid := by
    rw [hother_eq, kitten_mem_clauseLits_iff (by dsimp only [off, cid] at *; omega)]
    exact ⟨slot ^^^ 1, by omega, rfl⟩
  have hother_nv := hwf_c.2.1 _ hother_mem
  have hsh1 : ks1.ShapesOk E :=
    { hsh with whead_len := by dsimp only [ks1, wh1]; split <;> simp [hsh.whead_len]
               wnext_len := by dsimp only [ks1, wn1]; split <;> simp [hsh.wnext_len]
               wtail_len := by dsimp only [ks1, wt1]; split <;> simp [hsh.wtail_len]
               arena_len := by simp [ks1, ar', hsh.arena_len] }
  have hlits_perm_all : ∀ c < ks.nc.toNat,
      (kittenClauseLits ks' c).Perm (kittenClauseLits ks c) := fun c hc => by
    by_cases hcc : c = cid
    · subst hcc
      change (((ar'.drop off).take (kittenClauseSize ks cid)).map BitVec.toNat).Perm _
      have har'_perm : ((ar'.drop off).take (kittenClauseSize ks cid)).Perm
          ((ks.arena.drop off).take (kittenClauseSize ks cid)) :=
        k1WatchReloc_arena_perm ks.arena hslot_lt hri_ge hri_lt
          (by dsimp only [off]; omega) hother_lt_ar har_slot hother_get hrepl_get
      exact har'_perm.map _
    · have hout : ∀ idx, idx = off ∨ idx = off + 1 ∨ idx = off + ri →
          idx < kittenClauseOff ks c ∨ kittenClauseOff ks c + kittenClauseSize ks c ≤ idx :=
          fun idx hidx => by
        by_cases hlt : c < cid
        · right; have hm := hinv.clauses.cl_mono c cid hlt hcid_lt
          change kittenClauseOff ks c + kittenClauseSize ks c ≤ off at hm
          rcases hidx with rfl | rfl | rfl <;> omega
        · left; have hm := hinv.clauses.cl_mono cid c (by omega) hc
          change off + kittenClauseSize ks cid ≤ kittenClauseOff ks c at hm
          dsimp only [cid] at hm; rcases hidx with rfl | rfl | rfl <;> omega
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
    have hln' := hw.2.2.2.2 hln
    refine ⟨hln'.1, hln'.2.1, fun j hj => ?_⟩
    change j < (ks.clSz[c]?.getD 0#32 >>> 16).toNat at hj
    have hne_idx : ∀ idx, idx = off ∨ idx = off + 1 ∨ idx = off + ri →
        kittenClauseOff ks c - (ks.clSz[c]?.getD 0#32 >>> 16).toNat + j ≠ idx :=
        fun idx hidx => by
      have hnant := hln'.1
      have hsz2 := hsz_ge
      have hri := hri_lt
      dsimp only [off, cid] at *
      unfold kittenClauseOff at *
      by_cases hle : c ≤ w0 / 2
      · have hle_off : (ks.clOff[c]?.getD 0#32).toNat ≤ (ks.clOff[w0 / 2]?.getD 0#32).toNat := by
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact Nat.le_refl _
          · have hm := hinv.clauses.cl_mono c (w0 / 2) hlt hcid_lt
            unfold kittenClauseOff at hm; omega
        rcases hidx with rfl | rfl | rfl <;> omega
      · have hdisj := hln'.2.1 (w0 / 2) (by omega)
        unfold kittenClauseOff at hdisj
        rcases hidx with rfl | rfl | rfl <;> omega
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
    · right; have hp := hlits_perm_all _ hr_lt
      exact ⟨hr_lt, hp.mem_iff.mpr hmem, fun x hx => hall x (hp.mem_iff.mp hx)⟩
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
    · exfalso; have h2 : u < 2 * E.maxCl := by rw [hsh.wnext_len] at hu_len; exact hu_len
      grind
  have hprev_nz : prev ≠ 0xFFFFFFFF#32 → ∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
      u < ks.wnext.length ∧ ks.wnext[u]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 w0 ∧
      prev.toNat = u := fun hprev => by
    rcases wc.prev_rel with ⟨_, hpf, _⟩ | ⟨pfx, u, hde, hp_eq, hu_len, hnw⟩
    · exact absurd hpf hprev
    · have hu_2c : u < 2 * E.maxCl := by rw [hsh.wnext_len] at hu_len; exact hu_len
      exact ⟨pfx, u, hde, hp_eq, hu_len, hnw,
        by rw [hp_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
  have htail_ks : KittenWChain ks.wnext nxt todo' := by
    rcases k1_wchain_cases wc.tail_wc with ⟨_, hn⟩ | ⟨w0', _, hw0', hw_eq', hcons, htail'⟩
    · cases hn
    · obtain ⟨_, rfl⟩ := List.cons.inj hcons
      have hw0_eq : w0 = w0' := by rw [hsh.wnext_len] at hw0'; grind
      subst hw0_eq
      rwa [show nxt = ks.wnext[w0]'hw0' by
        dsimp only [nxt]; rw [List.getElem?_eq_getElem hw0', Option.getD_some]]
  have hwc1 : ∀ x < 2 * ks1.nv.toNat,
      KittenWChain ks1.wnext (ks1.whead[x]?.getD 0xFFFFFFFF#32) (chains1[x]?.getD []) ∧
      ks1.wtail[x]?.getD 0xFFFFFFFF#32 =
        match (chains1[x]?.getD []).getLast? with
        | none => 0xFFFFFFFF#32
        | some u => BitVec.ofNat 32 u := by
    intro x hx; have hx1 : x < chains1.length := by rw [hch1_len]; exact hx
    have hx0 : x < chains.length := by rw [wc.len_eq]; exact hx
    rw [List.getElem?_eq_getElem hx1, Option.getD_some]
    have hchain_part : KittenWChain ks1.wnext (ks1.whead[x]?.getD 0xFFFFFFFF#32)
        (chains1[x]'hx1) := by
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
        · have hu_not_x : u ∉ chains[x]'hx0 :=
            hnd_get.2 x (Ne.symm hxl) hx0 u (by rw [hch_l_eq, hdone_eq]; simp)
          have hwc0 := (wc.chains_wc x hx).1
          rw [List.getElem?_eq_getElem hx0, Option.getD_some] at hwc0
          simp only [chains1, List.getElem_set_ne hxl, ks1, hwh1, hwn1]
          exact k1_wchain_congr hwc0 fun y hy => (List.getElem?_set_ne (fun h : u = y =>
            hu_not_x (h ▸ hy))).symm
    refine ⟨hchain_part, ?_⟩
    by_cases hxl : l = x
    · subst hxl
      simp only [chains1, List.getElem_set_self]
      by_cases hnxt : nxt = 0xFFFFFFFF#32
      · have htd_nil : todo' = [] := k1_wchain_nil_iff hwn_32 htail_ks hnxt
        have hwt_l : ks1.wtail[l]?.getD 0xFFFFFFFF#32 = prev := by
          dsimp only [ks1, wt1]
          simp only [hnxt, ↓reduceIte, List.getElem?_set_self hwt_len, Option.getD_some]
        rw [hwt_l, htd_nil, List.append_nil]
        by_cases hprev : prev = 0xFFFFFFFF#32
        · rw [hprev, hdone_elim hprev]; rfl
        · obtain ⟨pfx, u, hdone_eq, hp_eq, _, _, _⟩ := hprev_nz hprev
          rw [hdone_eq, List.getLast?_concat]; dsimp only; exact hp_eq
      · obtain ⟨t0, ts', _, htd_eq, _, _⟩ := k1_wchain_getElem_of_eq htail_ks hnxt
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
        dsimp only [ks1, wt1]; split
        · exact congrArg (·.getD 0xFFFFFFFF#32) (List.getElem?_set_ne hxl)
        · rfl
      exact hwt_x.trans (htl_old.trans (congrArg (fun (z : List Nat) => match z.getLast? with
        | none => 0xFFFFFFFF#32 | some u => BitVec.ofNat 32 u)
        (List.getElem_set_ne hxl hx1).symm))
  let wslot' : Nat → Nat := fun u => if u = w0 then 1 else if u = w0 ^^^ 1 then 0 else wslot u
  have hw0_nx : w0 ≠ w0 ^^^ 1 := by
    rcases k1_nat_xor1_cases w0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hwsum' : ∀ c < ks1.nc.toNat, wslot' (2 * c) + wslot' (2 * c + 1) = 1 := fun c hc => by
    dsimp only [wslot']
    rcases k1_nat_xor1_cases w0 with ⟨_, _⟩ | ⟨_, _⟩
    · have h2c : 2 * c = w0 ∨ (2 * c ≠ w0 ∧ 2 * c + 1 ≠ w0) := by omega
      rcases h2c with h0 | ⟨hn0, hn1⟩
      · have h0x : 2 * c + 1 = w0 ^^^ 1 := by omega
        rw [h0x, h0]; simp [hw0_nx.symm]
      · have hx0 : 2 * c ≠ w0 ^^^ 1 := by omega
        have hx1 : 2 * c + 1 ≠ w0 ^^^ 1 := by omega
        simp only [hn0, hx0, hn1, hx1, ↓reduceIte]; exact wc.wslot_sum c hc
    · have h2c : 2 * c + 1 = w0 ∨ (2 * c ≠ w0 ∧ 2 * c + 1 ≠ w0) := by omega
      rcases h2c with h1 | ⟨hn0, hn1⟩
      · have h1x : 2 * c = w0 ^^^ 1 := by omega
        rw [h1, h1x]; simp [hw0_nx.symm]
      · have hx0 : 2 * c ≠ w0 ^^^ 1 := by omega
        have hx1 : 2 * c + 1 ≠ w0 ^^^ 1 := by omega
        simp only [hn0, hx0, hn1, hx1, ↓reduceIte]; exact wc.wslot_sum c hc
  have hbnd1 : ∀ x < 2 * ks1.nv.toNat, ∀ u ∈ chains1[x]?.getD [],
      u < 2 * ks1.nc.toNat ∧ 2 ≤ kittenClauseSize ks1 (u / 2) ∧
      (ks1.arena[kittenClauseOff ks1 (u / 2) + wslot' u]?.getD 0#32).toNat = x ∧
      let wb := ks1.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks1.nv.toNat ∧ bv ∈ kittenClauseLits ks1 (u / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks1 (u / 2) = 2) ∧
      (kittenClauseSize ks1 (u / 2) = 2 →
        bv = (ks1.arena[kittenClauseOff ks1 (u / 2) + (wslot' u ^^^ 1)]?.getD 0#32).toNat) := by
    intro x hx u hu
    have hu_in0 : u ∈ chains[x]?.getD [] := by
      have hx1 : x < chains1.length := by rw [hch1_len]; exact hx
      have hx0 : x < chains.length := by rw [wc.len_eq]; exact hx
      rw [List.getElem?_eq_getElem hx1, Option.getD_some] at hu
      rw [List.getElem?_eq_getElem hx0, Option.getD_some]
      by_cases hxl : x = l
      · subst hxl; simp only [chains1, List.getElem_set_self] at hu; rw [hch_l_eq]
        exact (List.mem_append.mp hu).elim (List.mem_append_left _) (fun ht =>
          List.mem_append_right _ (List.mem_cons_of_mem _ ht))
      · simpa only [chains1, List.getElem_set_ne (Ne.symm hxl)] using hu
    have hbu := wc.chains_bnd x hx u hu_in0
    have hu_ne : u ≠ w0 := fun h => hw0_not_in (by
      rw [← h, List.mem_flatten]; have hx1 : x < chains1.length := by rw [hch1_len]; exact hx
      exact ⟨chains1[x], List.getElem_mem hx1, by simpa [List.getElem?_eq_getElem hx1] using hu⟩)
    have hdisj : ∀ (_ : u / 2 ≠ cid) (koff : Nat), koff < 2 →
        ks1.arena[kittenClauseOff ks (u / 2) + koff]? =
          ks.arena[kittenClauseOff ks (u / 2) + koff]? := fun huc koff hkoff => by
      dsimp only [ks1, ar']; have hu_lt := Nat.div_lt_of_lt_mul hbu.1
      have hne_i : ∀ idx, idx = off ∨ idx = off + 1 ∨ idx = off + ri →
          idx ≠ kittenClauseOff ks (u / 2) + koff := fun idx hidx => by
        by_cases hlu : u / 2 < cid
        · have hmn := hinv.clauses.cl_mono (u / 2) cid hlu hcid_lt; have := hbu.2.1
          change kittenClauseOff ks (u / 2) + kittenClauseSize ks (u / 2) ≤ off at hmn
          rcases hidx with rfl | rfl | rfl <;> omega
        · have hmn := hinv.clauses.cl_mono cid (u / 2) (by omega) hu_lt
          change off + kittenClauseSize ks cid ≤ kittenClauseOff ks (u / 2) at hmn
          dsimp only [cid] at hmn
          rcases hidx with rfl | rfl | rfl <;> omega
      rw [List.getElem?_set_ne (hne_i _ (Or.inr (Or.inr rfl))),
        List.getElem?_set_ne (hne_i _ (Or.inr (Or.inl rfl))),
        List.getElem?_set_ne (hne_i _ (Or.inl rfl))]
    have har_u : (ks1.arena[kittenClauseOff ks (u / 2) + wslot' u]?.getD 0#32).toNat = x := by
      by_cases huc : u / 2 = cid
      · have hux : u = w0 ^^^ 1 := by
          rcases k1_nat_xor1_cases w0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hws_u : wslot' u = 0 := by dsimp only [wslot']; rw [hux]; simp [hw0_nx.symm]
        have hws_old : wslot u = slot ^^^ 1 := by
          rw [hux]; exact (k1_wslot_partner (by simpa [cid] using hwsum_c)).2
        have har'_0 : ar'[off + 0]? = some other := by
          dsimp only [ar']
          rw [List.getElem?_set_ne (by omega : off + ri ≠ off + 0),
            List.getElem?_set_ne (by omega : off + 1 ≠ off + 0), Nat.add_zero,
            List.getElem?_set_self (by dsimp only [off]; omega)]
        change (ar'[kittenClauseOff ks (u / 2) + wslot' u]?.getD 0#32).toNat = x
        rw [huc, hws_u]; change (ar'[off + 0]?.getD 0#32).toNat = x
        rw [har'_0, Option.getD_some, hother_eq]
        have hx0 := hbu.2.2.1; rw [huc, hws_old] at hx0; exact hx0
      · have hu_nex : u ≠ w0 ^^^ 1 := fun h => by
          rcases k1_nat_xor1_cases w0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hws_u : wslot' u = wslot u := by simp only [wslot', hu_ne, hu_nex, ↓reduceIte]
        have hws_lt : wslot u < 2 :=
          (k1_wslot_partner (wc.wslot_sum (u / 2) (by omega))).1
        rw [hws_u, hdisj huc (wslot u) hws_lt]; exact hbu.2.2.1
    have hp_u := hlits_perm_all (u / 2) (Nat.div_lt_of_lt_mul hbu.1)
    refine ⟨hbu.1, hbu.2.1, har_u, hbu.2.2.2.1, hp_u.mem_iff.mpr hbu.2.2.2.2.1,
      hbu.2.2.2.2.2.1, fun h2 => by
      have hne_c : u / 2 ≠ cid := fun heq => by rw [heq] at h2; exact hsz_ne2 h2
      have hu_nex : u ≠ w0 ^^^ 1 := fun h => by
        rcases k1_nat_xor1_cases w0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hws_u : wslot' u = wslot u := by simp only [wslot', hu_ne, hu_nex, ↓reduceIte]
      have hws_lt : wslot u < 2 :=
        (k1_wslot_partner (wc.wslot_sum (u / 2) (by omega))).1
      have hk1 := hdisj hne_c (wslot u ^^^ 1)
        (by rcases (show wslot u = 0 ∨ wslot u = 1 by omega) with h | h <;> simp [h])
      change ((ks1.wblit[u]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat =
        (ks1.arena[kittenClauseOff ks (u / 2) + (wslot' u ^^^ 1)]?.getD 0#32).toNat
      rw [hws_u, hk1]; exact hbu.2.2.2.2.2.2 h2⟩
  have hw_tn : w.toNat = w0 := by grind
  have hws'_w : wslot' w.toNat = 1 := by rw [hw_tn]; simp [wslot']
  have har_slot_repl : (ar'[kittenClauseOff ks (w.toNat / 2) + wslot' w.toNat]?.getD 0#32).toNat =
      repl.toNat := by
    rw [hws'_w, hw_tn]; change (ar'[off + 1]?.getD 0#32).toNat = repl.toNat
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega : off + ri ≠ off + 1),
      List.getElem?_set_self (by rw [List.length_set]; dsimp only [off]; omega), Option.getD_some]
  have hw_step0 := kittenWatchStep0_preserves_watches_with hE hsh1 hch1_len hch1_nd hwsum'
    hwc1 hbnd1 (w := w) (l := repl) (ot := other)
      (by change w.toNat < 2 * ks.nc.toNat; rw [hw_tn]; exact hb0.1)
    hnc hnv hrepl_nv hother_nv
      (by rw [hw_tn]; exact (hlits_perm_all cid hcid_lt).mem_iff.mpr hother_mem)
    (fun h2 => absurd h2 (by
      change kittenClauseSize ks (w.toNat / 2) ≠ 2; rw [hw_tn]; exact hsz_ne2))
    (by
      change 2 ≤ kittenClauseSize ks (w.toNat / 2); rw [hw_tn]
      exact hsz_ge) har_slot_repl (by rw [hw_tn]; exact hw0_not_in)
  have hbf0 : (if kittenClauseSize ks1 (w.toNat / 2) = 2 then 0x80000000#32 else 0#32) = 0#32 := by
    have hne : kittenClauseSize ks1 (w.toNat / 2) ≠ 2 := by
      change kittenClauseSize ks (w.toNat / 2) ≠ 2; rw [hw_tn]; exact hsz_ne2
    simp only [hne, ite_false]
  dsimp only at hw_step0; rw [hbf0, BitVec.or_zero] at hw_step0
  let chains' := chains1.set repl.toNat
    (chains1[repl.toNat]'(by rw [hch1_len]; exact hrepl_nv) ++ [w.toNat])
  have hnd_l := (k1_list_flatten_nodup_getElem wc.nodup hch_l).1
  rw [hch_l_eq] at hnd_l
  have htail1 : KittenWChain ks1.wnext nxt todo' := by
    by_cases hprev : prev = 0xFFFFFFFF#32
    · simp [ks1, wn1, hprev, htail_ks]
    · obtain ⟨pfx, u, hde, _, _, _, hu_tn⟩ := hprev_nz hprev
      have hu_nt : u ∉ todo' := by
        rw [hde] at hnd_l
        exact fun h =>
          (List.nodup_append.mp hnd_l).2.2 u (by simp) u (List.mem_cons_of_mem _ h) rfl
      simp only [ks1, wn1, hprev, ↓reduceIte, hu_tn]
      exact k1_wchain_congr htail_ks fun y hy => (List.getElem?_set_ne (fun h : u = y =>
        hu_nt (h ▸ hy))).symm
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
    rw [List.getElem?_eq_getElem (by rw [hch1_len]; exact hl), Option.getD_some]
    simp only [chains1, List.getElem_set_self]
  have hwc_cur' : K1WChainCursor ks' l chains' wslot' done todo' prev nxt :=
    k1WatchReloc_step0_cursor (ks1 := ks1) hl hrepl_nv hrepl_ne hw_tn hch1_len hch1_nd hch1_l_eq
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
  let ks' : KittenState :=
    { ks with vals := (ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8 }
  have hE := kittenSubOf_valid hL ks.max_v.toNat
  have := kittenSub_effV_bounds hE
  have hsh := hinv.shapes; have hnv := hinv.clauses.nv_le
  obtain ⟨hv_eq, _⟩ := k1_bv32_div2_lt hlit; obtain ⟨hn_eq, _⟩ := k1_bv32_xor1_lt hlit
  have hl_ne : lit.toNat ≠ (lit ^^^ 1#32).toNat := by
    rw [hn_eq, show litNeg lit.toNat = lit.toNat ^^^ 1 from rfl]
    rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hval_lit : ks'.vals[lit.toNat]? = some 2#8 := by
    change ((ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8)[lit.toNat]? = some 2#8
    rw [List.getElem?_set_ne hl_ne.symm, List.getElem?_set_self (by rw [hsh.vals_len]; omega)]
  have hval_nl : ks'.vals[(lit ^^^ 1#32).toNat]? = some 1#8 := by
    change ((ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8)[(lit ^^^ 1#32).toNat]? =
      some 1#8
    rw [List.getElem?_set_self (by
      rw [List.length_set, hsh.vals_len, hn_eq]
      rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]
  have hval_nl' : ks'.vals[lit.toNat ^^^ 1]? = some 1#8 := by
    rw [← show (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 from hn_eq]; exact hval_nl
  have hval_other : ∀ x, x / 2 ≠ lit.toNat / 2 → ks'.vals[x]? = ks.vals[x]? := fun x hx => by
    have h2 : x ≠ (lit ^^^ 1#32).toNat := fun h => by
      have : x / 2 = (lit.toNat ^^^ 1) / 2 := by rw [h, hn_eq]; rfl
      rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    change ((ks.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8)[x]? = ks.vals[x]?
    rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne (Ne.symm fun h => hx (by rw [← h]))]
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
      · have hnv' : (l ^^^ 1) / 2 ≠ lit.toNat / 2 := by
          rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [hval_other l hv, hval_other (l ^^^ 1) hnv']; exact h0.vals_neg_iff l hl
    · intro l hl; by_cases hv : l / 2 = lit.toNat / 2
      · have hex := (h0.vals_nz_iff_trl lit.toNat hlit).mp (by simp [hval1])
        have hnz_new : ks'.vals[l]?.getD 0#8 ≠ 0#8 := by
          rcases k1_lit_var_cases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rw [hval_lit]; decide
          · rw [hval_nl']; decide
        exact ⟨fun _ => by dsimp only [ks']; simpa [hv] using hex, fun _ => hnz_new⟩
      · rw [hval_other l hv]; exact h0.vals_nz_iff_trl l hl
    · intro v hv hv0; by_cases hvq : v = lit.toNat / 2
      · exfalso; subst hvq; rcases k1_nat_xor1_cases lit.toNat with ⟨ha, _⟩ | ⟨_, hb⟩
        · rw [show 2 * (lit.toNat / 2) = lit.toNat by omega, hval_lit] at hv0; cases hv0
        · rw [show 2 * (lit.toNat / 2) = (lit ^^^ 1#32).toNat by
            rw [hn_eq, show litNeg lit.toNat = lit.toNat ^^^ 1 from rfl]; omega, hval_nl] at hv0
          cases hv0
      · rw [hval_other (2 * v) (by omega)] at hv0; exact h0.unass_lvl_zero v hv hv0
    · intro i hi; dsimp only [ks']; intro hlv
      have hne_v : (ks.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := fun heq => by
        rw [heq, ← hv_eq] at hlv; exact hlvl_nz hlv
      have hne_x : ((ks.trl[i]?.getD 0#32).toNat ^^^ 1) / 2 ≠ lit.toNat / 2 := by
        rcases k1_nat_xor1_cases (ks.trl[i]?.getD 0#32).toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      change ks'.vals[(ks.trl[i]?.getD 0#32).toNat]? = some 1#8 ∧
        ks'.vals[(ks.trl[i]?.getD 0#32).toNat ^^^ 1]? = some 2#8 ∧ _
      rw [hval_other _ hne_v, hval_other _ hne_x]; exact h0.lvl0_ok i hi hlv
  have hsh' : ks'.ShapesOk (kittenSubOf L ks.max_v.toNat) :=
    { hsh with vals_len := by simp [ks', hsh.vals_len] }
  exact ⟨hinv.heff, hsh', kittenClausesOk_cast hinv.clauses, hinv.watches, hba', hinv.reasons⟩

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
  have hac_b := kittenSub_acap_bounds hE; have hm_b := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW hmvW; have hclW := kittenInv_clauses_at hE hinvW hmvW
  have hnvW := hclW.nv_le; have hncW := hclW.nc_le
  have hwf_c := hclW.cl_wf (w0 / 2) hw0_nc
  have har_ok : ∀ idx < kittenClauseSize ksW (w0 / 2),
      kittenClauseOff ksW (w0 / 2) + idx < E.acap ∧
      (ksW.arena[kittenClauseOff ksW (w0 / 2) + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat :=
      fun idx hidx =>
    ⟨by have := hwf_c.1; have := hclW.alen_le; omega, hwf_c.2.1 _ ((kitten_mem_clauseLits_iff
      (by rw [hshW.arena_len]; have := hwf_c.1; have := hclW.alen_le; omega)).mpr ⟨idx, hidx, rfl⟩)⟩
  have hother_slot_lt : s ^^^ 1 < 2 := by
    rcases (show s = 0 ∨ s = 1 by omega) with h | h <;> simp [h]
  let other := ksW.arena[kittenClauseOff ksW (w0 / 2) + (s ^^^ 1)]?.getD 0#32
  have hother_nv := (har_ok (s ^^^ 1) (by omega)).2
  have hl_32 : l < 2 ^ 32 := by omega
  have har_l : ksW.arena[kittenClauseOff ksW (w0 / 2) + s]?.getD 0#32 = BitVec.ofNat 32 l := by
    apply BitVec.eq_of_toNat_eq; rw [hlit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl_32]
  have hxor : (ksW.arena[kittenClauseOff ksW (w0 / 2)]?.getD 0#32 ^^^
      ksW.arena[kittenClauseOff ksW (w0 / 2) + 1]?.getD 0#32 ^^^ BitVec.ofNat 32 l) = other := by
    rcases (show s = 0 ∨ s = 1 by omega) with hs0 | hs1
    · have ha0 : ksW.arena[kittenClauseOff ksW (w0 / 2)]?.getD 0#32 = BitVec.ofNat 32 l := by
        simpa [hs0] using har_l
      have ha1 : ksW.arena[kittenClauseOff ksW (w0 / 2) + 1]?.getD 0#32 = other := by
        dsimp only [other]; simp [hs0]
      rw [ha0, ha1, BitVec.xor_comm (BitVec.ofNat 32 l) other, BitVec.xor_assoc,
        BitVec.xor_self, BitVec.xor_zero]
    · have ha1 : ksW.arena[kittenClauseOff ksW (w0 / 2) + 1]?.getD 0#32 = BitVec.ofNat 32 l := by
        simpa [hs1] using har_l
      have ha0 : ksW.arena[kittenClauseOff ksW (w0 / 2)]?.getD 0#32 = other := by
        dsimp only [other]; simp [hs1]
      rw [ha0, ha1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine ⟨har_ok, hother_nv,
    (kitten_mem_clauseLits_iff
      (by rw [hshW.arena_len]; have := hwf_c.1; have := hclW.alen_le; omega)).mpr
      ⟨s ^^^ 1, by omega, rfl⟩,
    Nat.lt_of_lt_of_le hother_nv (by omega), (har_ok 0 (by omega)).1, (har_ok 1 (by omega)).1, hxor⟩

public theorem k1_reloc_addrs {E : KittenSub} {ksW : KittenState} {w0 : Nat} {ri : BitVec 32}
    (hE : E.Valid) (hw_div2 : (BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat = w0 / 2)
    (hoff1_cap : kittenClauseOff ksW (w0 / 2) + 1 < E.acap)
    (hri_cap : kittenClauseOff ksW (w0 / 2) + ri.toNat < E.acap) :
    (ksW.clOff[w0 / 2]?.getD 0#32 + 1#32).toNat = (ksW.clOff[w0 / 2]?.getD 0#32).toNat + 1 ∧
    (ksW.clOff[(BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat]?.getD 0#32 + 1#32).toNat < E.acap ∧
    (ksW.clOff[w0 / 2]?.getD 0#32 + ri).toNat = (ksW.clOff[w0 / 2]?.getD 0#32).toNat + ri.toNat ∧
    (ksW.clOff[(BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat]?.getD 0#32 + ri).toNat < E.acap := by
  have := kittenSub_acap_bounds hE; unfold dimacsBound kittenClauseOff at *; grind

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
  have hne : l ≠ 2 * v ∧ l ≠ 2 * v + 1 ∧ repl.toNat ≠ 2 * v ∧ repl.toNat ≠ 2 * v + 1 := by omega
  have hwh : ({ ksW with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 } |>
      fun ks1 => kittenWatchStep0 ks1 w repl other).whead[2 * v]? = ksW.whead[2 * v]? ∧
      ({ ksW with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 } |>
      fun ks1 => kittenWatchStep0 ks1 w repl other).whead[2 * v + 1]? = ksW.whead[2 * v + 1]? := by
    dsimp only [kittenWatchStep0, wh1]; split <;> split <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact ⟨List.getElem?_set_ne hne.1, List.getElem?_set_ne hne.2.1⟩
      | exact ⟨List.getElem?_set_ne hne.2.2.1, List.getElem?_set_ne hne.2.2.2⟩
      | exact ⟨(List.getElem?_set_ne hne.2.2.1).trans (List.getElem?_set_ne hne.1),
          (List.getElem?_set_ne hne.2.2.2).trans (List.getElem?_set_ne hne.2.1)⟩
  have hwt : ({ ksW with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 } |>
      fun ks1 => kittenWatchStep0 ks1 w repl other).wtail[2 * v]? = ksW.wtail[2 * v]? ∧
      ({ ksW with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 } |>
      fun ks1 => kittenWatchStep0 ks1 w repl other).wtail[2 * v + 1]? = ksW.wtail[2 * v + 1]? := by
    dsimp only [kittenWatchStep0, wt1]; split <;>
      first
      | exact ⟨(List.getElem?_set_ne hne.2.2.1).trans (List.getElem?_set_ne hne.1),
          (List.getElem?_set_ne hne.2.2.2).trans (List.getElem?_set_ne hne.2.1)⟩
      | exact ⟨List.getElem?_set_ne hne.2.2.1, List.getElem?_set_ne hne.2.2.2⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, hwh.1, hwh.2, hwt.1, hwt.2⟩

public theorem k1_reloc_arena_slot {E : KittenSub} {ksW : KittenState} {w0 idx0 idx1 idx2 : Nat}
    {ri other repl l1 l2 : BitVec 32} (hE : E.Valid)
    (h0 : idx0 = w0 / 2) (h1 : idx1 = w0 / 2) (h2 : idx2 = w0 / 2) (hl : l1 = l2)
    (_hcap_0 : kittenClauseOff ksW (w0 / 2) < E.acap)
    (hcap_1 : kittenClauseOff ksW (w0 / 2) + 1 < E.acap)
    (hcap_r : kittenClauseOff ksW (w0 / 2) + ri.toNat < E.acap) :
    ((ksW.arena.set (ksW.clOff[idx0]?.getD 0#32).toNat other).set
      (ksW.clOff[idx1]?.getD 0#32 + 1#32).toNat repl).set
      (ksW.clOff[idx2]?.getD 0#32 + ri).toNat l1 =
      ((ksW.arena.set (ksW.clOff[w0 / 2]?.getD 0#32).toNat other).set
        ((ksW.clOff[w0 / 2]?.getD 0#32).toNat + 1) repl).set
        ((ksW.clOff[w0 / 2]?.getD 0#32).toNat + ri.toNat) l2 := by
  subst h0 h1 h2 hl
  have := kittenSub_acap_bounds hE; unfold dimacsBound kittenClauseOff at *; grind

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
