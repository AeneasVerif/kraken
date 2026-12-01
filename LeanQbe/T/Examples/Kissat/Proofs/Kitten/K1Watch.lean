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
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  · apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_zero, Nat.zero_testBit]
    by_cases h31 : i = 31
    · subst h31; rw [Nat.testBit_lt_two_pow hx]; rfl
    · rw [show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from by decide, Nat.testBit_two_pow]
      simp [Ne.symm h31]

public theorem k1_bv32_or_bin_mask {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x ||| 0x80000000#32) &&& 0x7FFFFFFF#32 = x ∧
      (x ||| 0x80000000#32) &&& 0x80000000#32 = 0x80000000#32 := by
  have hm := k1_bv32_lt31_and_mask hx
  have h1 : (0x80000000#32 : BitVec 32) &&& 0x7FFFFFFF#32 = 0#32 := by decide
  have h2 : (0x80000000#32 : BitVec 32) &&& 0x80000000#32 = 0x80000000#32 := by decide
  constructor
  · apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    have ha := congrArg (fun b : BitVec 32 => b.toNat.testBit i) hm.1
    have hb := congrArg (fun b : BitVec 32 => b.toNat.testBit i) h1
    simp only [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_zero, Nat.zero_testBit,
      show (0x7FFFFFFF#32 : BitVec 32).toNat = 2147483647 from rfl,
      show (0x80000000#32 : BitVec 32).toNat = 2147483648 from rfl] at ha hb
    rw [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or,
      show (0x7FFFFFFF#32 : BitVec 32).toNat = 2147483647 from rfl,
      show (0x80000000#32 : BitVec 32).toNat = 2147483648 from rfl]
    cases hx_b : x.toNat.testBit i <;> cases hk_b : Nat.testBit 2147483647 i <;>
      cases hm_b : Nat.testBit 2147483648 i <;> simp_all
  · apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    have ha := congrArg (fun b : BitVec 32 => b.toNat.testBit i) hm.2
    have hb := congrArg (fun b : BitVec 32 => b.toNat.testBit i) h2
    simp only [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_zero, Nat.zero_testBit] at ha hb
    rw [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or]
    cases (x.toNat.testBit i) <;> cases ((0x80000000#32 : BitVec 32).toNat.testBit i) <;> simp_all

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

public theorem kittenWatchStep0_preserves_shapes {E : KittenSub} {ks : KittenState}
    (h : ks.ShapesOk E) (w l vo : BitVec 32) : (kittenWatchStep0 ks w l vo).ShapesOk E :=
  { h with whead_len := by simp [kittenWatchStep0, h.whead_len]
           wnext_len := by simp [kittenWatchStep0, h.wnext_len]
           wblit_len := by simp [kittenWatchStep0, h.wblit_len] }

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

public theorem kittenWatchStep0_preserves_watches_with {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    {chains : List (List Nat)} (hlen : chains.length = 2 * ks.nv.toNat) (hnd : chains.flatten.Nodup)
    (hwc : ∀ x < 2 * ks.nv.toNat,
      KittenWChain ks.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]?.getD []))
    (hbnd : ∀ x < 2 * ks.nv.toNat, ∀ u ∈ chains[x]?.getD [],
      u < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (u / 2) ∧
      (ks.arena[kittenClauseOff ks (u / 2) + (u % 2)]?.getD 0#32).toNat = x ∧
      let wb := ks.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (u / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (u / 2) = 2) ∧
      (kittenClauseSize ks (u / 2) = 2 →
        bv = (ks.arena[kittenClauseOff ks (u / 2) + (u % 2 ^^^ 1)]?.getD 0#32).toNat))
    {w l ot : BitVec 32} (hw_nc : w.toNat < 2 * ks.nc.toNat) (hw_max : ks.nc.toNat ≤ E.maxCl)
    (hnv : ks.nv.toNat ≤ E.effV) (hl : l.toNat < 2 * ks.nv.toNat)
    (hot : ot.toNat < 2 * ks.nv.toNat)
    (hot_mem : ot.toNat ∈ kittenClauseLits ks (w.toNat / 2))
    (hot_bin : kittenClauseSize ks (w.toNat / 2) = 2 →
      ot.toNat =
        (ks.arena[kittenClauseOff ks (w.toNat / 2) + (w.toNat % 2 ^^^ 1)]?.getD 0#32).toNat)
    (hsz : 2 ≤ kittenClauseSize ks (w.toNat / 2))
    (hlit : (ks.arena[kittenClauseOff ks (w.toNat / 2) + (w.toNat % 2)]?.getD 0#32).toNat =
      l.toNat)
    (hfresh : w.toNat ∉ chains.flatten) :
    let bf := if kittenClauseSize ks (w.toNat / 2) = 2 then 0x80000000#32 else 0#32
    let ks' := kittenWatchStep0 ks w l (ot ||| bf)
    let chains' := chains.set l.toNat (w.toNat :: chains[l.toNat]'(by omega))
    chains'.length = 2 * ks'.nv.toNat ∧ chains'.flatten.Nodup ∧
    (∀ x < 2 * ks'.nv.toNat,
      KittenWChain ks'.wnext (ks'.whead[x]?.getD 0xFFFFFFFF#32) (chains'[x]?.getD [])) ∧
    (∀ x < 2 * ks'.nv.toNat, ∀ u ∈ chains'[x]?.getD [],
      u < 2 * ks'.nc.toNat ∧ 2 ≤ kittenClauseSize ks' (u / 2) ∧
      (ks'.arena[kittenClauseOff ks' (u / 2) + (u % 2)]?.getD 0#32).toNat = x ∧
      let wb := ks'.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks'.nv.toNat ∧ bv ∈ kittenClauseLits ks' (u / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks' (u / 2) = 2) ∧
      (kittenClauseSize ks' (u / 2) = 2 →
        bv = (ks'.arena[kittenClauseOff ks' (u / 2) + (u % 2 ^^^ 1)]?.getD 0#32).toNat)) ∧
    (∀ u, u ∈ chains'.flatten ↔ u = w.toNat ∨ u ∈ chains.flatten) := by
  intro bf ks' chains'
  have := kittenSub_effV_bounds hE; have hl_ch : l.toNat < chains.length := by omega
  have hwi_len : w.toNat < ks.wnext.length := by rw [hsh.wnext_len]; omega
  have hwbi_len : w.toNat < ks.wblit.length := by rw [hsh.wblit_len]; omega
  have hwh_len : l.toNat < ks.whead.length := by rw [hsh.whead_len]; omega
  have hm1 := k1_bv32_lt31_and_mask (by omega : ot.toNat < 2 ^ 31)
  have hm2 := k1_bv32_or_bin_mask (by omega : ot.toNat < 2 ^ 31)
  refine ⟨by simp [chains', ks', kittenWatchStep0, hlen],
    (k1_list_flatten_set_perm chains hl_ch w.toNat).nodup_iff.mpr (List.nodup_cons.mpr ⟨hfresh,
      hnd⟩),
    ?_, ?_, fun u => by rw [(k1_list_flatten_set_perm chains hl_ch w.toNat).mem_iff, List.mem_cons]⟩
  · intro x hx; change x < 2 * ks.nv.toNat at hx; have hx_ch : x < chains.length := by omega
    have hch_old := hwc x hx; rw [List.getElem?_eq_getElem hx_ch, Option.getD_some] at hch_old
    have hcl_x : x < chains'.length := by simp [chains', hx_ch]
    rw [List.getElem?_eq_getElem hcl_x, Option.getD_some]
    have hcong : KittenWChain ks'.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]'hx_ch) := by
      refine k1_wchain_congr hch_old fun u hu => ?_
      have hune : u ≠ w.toNat := fun heq => hfresh
        (heq ▸ List.mem_flatten.mpr ⟨chains[x], List.getElem_mem hx_ch, hu⟩)
      exact (List.getElem?_set_ne hune.symm).symm
    by_cases hxl : x = l.toNat
    · subst hxl; simp only [chains', List.getElem_set_self]
      rw [show ks'.whead[l.toNat]?.getD 0xFFFFFFFF#32 = w by simp [ks', kittenWatchStep0,
        List.getElem?_set_self hwh_len]]
      have hw_lt' : w.toNat < ks'.wnext.length := by simp [ks', kittenWatchStep0, hwi_len]
      have htail := hcong
      rw [← show ks'.wnext[w.toNat]'hw_lt' = ks.whead[l.toNat]?.getD 0xFFFFFFFF#32 from by
        simp [ks', kittenWatchStep0, List.getElem?_eq_getElem hwh_len]] at htail
      simpa [BitVec.ofNat_toNat] using KittenWChain.cons hw_lt' htail
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)]
      rw [show ks'.whead[x]?.getD 0xFFFFFFFF#32 = ks.whead[x]?.getD 0xFFFFFFFF#32 from by
        simp [ks', kittenWatchStep0, List.getElem?_set_ne (Ne.symm hxl)]]
      exact hcong
  · intro x hx u hu; change x < 2 * ks.nv.toNat at hx; have hx_ch : x < chains.length := by omega
    rw [List.getElem?_eq_getElem (by simp [chains', hx_ch]), Option.getD_some] at hu
    have hold_case : u ∈ chains[x]'hx_ch → u < 2 * ks'.nc.toNat ∧
        2 ≤ kittenClauseSize ks' (u / 2) ∧
        (ks'.arena[kittenClauseOff ks' (u / 2) + u % 2]?.getD 0#32).toNat = x ∧
        let wb := ks'.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
        bv < 2 * ks'.nv.toNat ∧ bv ∈ kittenClauseLits ks' (u / 2) ∧
        ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks' (u / 2) = 2) ∧
        (kittenClauseSize ks' (u / 2) = 2 →
          bv = (ks'.arena[kittenClauseOff ks' (u / 2) + (u % 2 ^^^ 1)]?.getD 0#32).toNat) :=
            fun hu_old => by
      obtain ⟨h1, h2, h3, h4⟩ :=
        hbnd x hx u (by simpa [List.getElem?_eq_getElem hx_ch] using hu_old)
      have hune : u ≠ w.toNat := fun heq => hfresh
        (heq ▸ List.mem_flatten.mpr ⟨chains[x], List.getElem_mem hx_ch, hu_old⟩)
      refine ⟨h1, h2, h3, ?_⟩
      rwa [show ks'.wblit[u]? = ks.wblit[u]? from List.getElem?_set_ne hune.symm]
    by_cases hxl : x = l.toNat
    · subst hxl; simp only [chains', List.getElem_set_self] at hu
      rcases List.mem_cons.mp hu with rfl | hu_old
      · refine ⟨hw_nc, hsz, hlit, ?_⟩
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
      · exact hold_case hu_old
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
      KittenWChain ks.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]?.getD [])) →
      2 * cid.toNat ∉ chains.flatten ∧ 2 * cid.toNat + 1 ∉ chains.flatten) :
    KittenWatchesOk (kittenWatchStep ks cid l0 l1) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  obtain ⟨chains, hlen, hnd, hwc, hbnd⟩ := hw
  obtain ⟨hf0, hf1⟩ := hfwd chains hlen hnd hwc
  have hw0 := k1_bv32_cid_w0 hc_lt (by omega)
  have hw1 := k1_bv32_cid_w1 hc_lt (by omega)
  let w0 := cid <<< 1; let w1 := w0 ||| 1#32
  have hdiv0 : w0.toNat / 2 = cid.toNat := by rw [hw0.1]; omega
  have hdiv1 : w1.toNat / 2 = cid.toNat := by rw [hw1.1]; omega
  have hstep0 := kittenWatchStep0_preserves_watches_with hE hsh hlen hnd hwc hbnd
    (w := w0) (l := l0) (ot := l1) (by omega) hc_max hnv hl0 hl1 (by rwa [hdiv0])
    (fun _ => by rw [hdiv0, hw0.1, show 2 * cid.toNat % 2 = 0 by omega]; exact hlit1.symm)
    (by rwa [hdiv0]) (by rw [hdiv0, hw0.1, show 2 * cid.toNat % 2 = 0 by omega]; exact hlit0)
    (by rw [hw0.1]; exact hf0)
  have hsh0 := kittenWatchStep0_preserves_shapes hsh w0 l0
    (l1 ||| (if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32))
  have h1 := kittenWatchStep0_preserves_watches_with hE hsh0 hstep0.1 hstep0.2.1 hstep0.2.2.1
    hstep0.2.2.2.1 (w := w1) (l := l1) (ot := l0) (by change w1.toNat < 2 * ks.nc.toNat; omega)
    hc_max (by dsimp only [kittenWatchStep0]; exact hnv) hl1 hl0
    (by dsimp only [kittenWatchStep0, kittenClauseLits, kittenClauseOff, kittenClauseSize];
        rwa [hdiv1])
    (fun _ => by
      dsimp only [kittenWatchStep0, kittenClauseOff]
      rw [hdiv1, hw1.1, show (2 * cid.toNat + 1) % 2 = 1 by omega]; exact hlit0.symm)
    (by dsimp only [kittenWatchStep0, kittenClauseSize]; rwa [hdiv1])
    (by
      dsimp only [kittenWatchStep0, kittenClauseOff]
      rw [hdiv1, hw1.1, show (2 * cid.toNat + 1) % 2 = 1 by omega]; exact hlit1)
    (fun hm => by
      rcases (hstep0.2.2.2.2 w1.toNat).mp hm with h | h
      · rw [hw0.1, hw1.1] at h; omega
      · exact hf1 (by rwa [← hw1.1]))
  have hbf : (if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32) =
      if (ks.clSz[cid.toNat]?.getD 0#32).toNat = 2 then 0x80000000#32 else 0#32 := by
    rw [hdiv0]; rfl
  have hcl1 : kittenClauseSize (kittenWatchStep0 ks w0 l0
      (l1 ||| if kittenClauseSize ks (w0.toNat / 2) = 2 then 0x80000000#32 else 0#32))
      (w1.toNat / 2) = kittenClauseSize ks (w0.toNat / 2) := by
    dsimp only [kittenClauseSize, kittenWatchStep0]; rw [hdiv0, hdiv1]
  rw [hcl1] at h1
  let chains1 := chains.set l0.toNat (w0.toNat :: chains[l0.toNat]'(by omega))
  refine ⟨chains1.set l1.toNat (w1.toNat :: chains1[l1.toNat]'(by simp [chains1]; omega)), ?_⟩
  simpa only [kittenWatchStep, ← hbf] using ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩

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
    (done todo : List Nat) (prev w : BitVec 32) : Prop where
  len_eq : chains.length = 2 * ks.nv.toNat
  nodup : chains.flatten.Nodup
  chain_l : chains[l]?.getD [] = done ++ todo
  chains_wc : ∀ x < 2 * ks.nv.toNat,
    KittenWChain ks.wnext (ks.whead[x]?.getD 0xFFFFFFFF#32) (chains[x]?.getD [])
  chains_bnd : ∀ x < 2 * ks.nv.toNat, ∀ u ∈ chains[x]?.getD [],
    u < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (u / 2) ∧
    (ks.arena[kittenClauseOff ks (u / 2) + (u % 2)]?.getD 0#32).toNat = x ∧
    let wb := ks.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
    bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (u / 2) ∧
    ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (u / 2) = 2) ∧
    (kittenClauseSize ks (u / 2) = 2 →
      bv = (ks.arena[kittenClauseOff ks (u / 2) + (u % 2 ^^^ 1)]?.getD 0#32).toNat)
  tail_wc : KittenWChain ks.wnext w todo
  prev_rel : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧ ks.whead[l]?.getD 0xFFFFFFFF#32 = w) ∨
    (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
      u < ks.wnext.length ∧ ks.wnext[u]?.getD 0xFFFFFFFF#32 = w)

public theorem K1WChainCursor.watchesOk {ks : KittenState} {l : Nat} {chains : List (List Nat)}
    {done todo : List Nat} {prev w : BitVec 32}
    (wc : K1WChainCursor ks l chains done todo prev w) : KittenWatchesOk ks :=
  ⟨chains, wc.len_eq, wc.nodup, wc.chains_wc, wc.chains_bnd⟩

public theorem K1WChainCursor.init {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    (hnv : ks.nv.toNat ≤ E.effV) (hw : KittenWatchesOk ks) {l : Nat} (hl : l < 2 * ks.nv.toNat) :
    ∃ chains, K1WChainCursor ks l chains [] (chains[l]?.getD []) 0xFFFFFFFF#32
      (ks.whead[l]?.getD 0#32) := by
  have := kittenSub_effV_bounds hE; obtain ⟨chains, hlen, hnd, hwc, hbnd⟩ := hw
  have hwh_eq : ks.whead[l]?.getD 0#32 = ks.whead[l]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem (by rw [hsh.whead_len]; omega)]; rfl
  rw [hwh_eq]; exact ⟨chains, hlen, hnd, rfl, hwc, hbnd, hwc l hl, Or.inl ⟨rfl, rfl, rfl⟩⟩

public theorem K1WChainCursor.step_unfold {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hnc : ks.nc.toNat ≤ E.maxCl)
    {l : Nat} (hl : l < 2 * ks.nv.toNat) {chains : List (List Nat)}
    {done todo : List Nat} {prev w : BitVec 32}
    (wc : K1WChainCursor ks l chains done todo prev w) (hne : w ≠ 0xFFFFFFFF#32) :
    ∃ w0 todo', w0 < ks.wnext.length ∧
      todo = w0 :: todo' ∧ w = BitVec.ofNat 32 w0 ∧ w0 < 2 * ks.nc.toNat ∧ w0 < 2 * E.maxCl ∧
      w.toNat = w0 ∧ (w >>> (1 : Nat)).toNat = w0 / 2 ∧ (w &&& 1#32).toNat = w0 % 2 ∧
      2 ≤ kittenClauseSize ks (w0 / 2) ∧
      (ks.arena[kittenClauseOff ks (w0 / 2) + (w0 % 2)]?.getD 0#32).toNat = l ∧
      let wb := ks.wblit[w0]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (w0 / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (w0 / 2) = 2) ∧
      (kittenClauseSize ks (w0 / 2) = 2 →
        bv = (ks.arena[kittenClauseOff ks (w0 / 2) + (w0 % 2 ^^^ 1)]?.getD 0#32).toNat) ∧
      KittenWChain ks.wnext (ks.wnext[w0]?.getD 0#32) todo' := by
  have := kittenSub_maxCl_bounds hE
  obtain ⟨w0, todo', hw0, htd, hw_eq, htail⟩ := k1_wchain_getElem_of_eq wc.tail_wc hne
  have hb := wc.chains_bnd l hl w0
    (by rw [wc.chain_l, htd]; exact List.mem_append_right _ List.mem_cons_self)
  have hlt_mc : w0 < 2 * E.maxCl := by omega
  have hlt32 : w0 < 2 ^ 32 := by omega
  have hw_tn : w.toNat = w0 := by rw [hw_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
  have hw_div2 : (w >>> (1 : Nat)).toNat = w0 / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hw_tn]
  have hw_mod2 : (w &&& 1#32).toNat = w0 % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod w.toNat 1, hw_tn]
  refine ⟨w0, todo', hw0, htd, hw_eq, hb.1, hlt_mc, hw_tn, hw_div2, hw_mod2,
    hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2, ?_⟩
  rwa [List.getElem?_eq_getElem hw0, Option.getD_some]

public theorem k1WatchSkip_cursor {E : KittenSub} {ks : KittenState}
    (hE : E.Valid) (hsh : ks.ShapesOk E)
    {l : Nat} {chains : List (List Nat)} {done todo' : List Nat} {prev : BitVec 32} {w0 : Nat}
    (wc : K1WChainCursor ks l chains done (w0 :: todo') prev (BitVec.ofNat 32 w0))
    (hw0_len : w0 < ks.wnext.length) :
    K1WChainCursor ks l chains (done ++ [w0]) todo' (BitVec.ofNat 32 w0)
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
    refine ⟨wc.len_eq, wc.nodup, by rw [wc.chain_l]; simp, wc.chains_wc, wc.chains_bnd,
      by rwa [List.getElem?_eq_getElem hw0', Option.getD_some],
      Or.inr ⟨done, w0, rfl, rfl, hw0_len, hnxt_eq.symm⟩⟩

public theorem k1WatchKeep_preserves {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) {l : Nat} (hl : l < 2 * ks.nv.toNat) {chains : List (List Nat)}
    {done todo' : List Nat} {prev : BitVec 32} {w0 : Nat}
    (wc : K1WChainCursor ks l chains done (w0 :: todo') prev (BitVec.ofNat 32 w0))
    {other : BitVec 32} (hL : L.Valid) (hoth : other.toNat < 2 * ks.nv.toNat)
    (hot_mem : other.toNat ∈ kittenClauseLits ks (w0 / 2))
    (hsz3 : kittenClauseSize ks (w0 / 2) ≠ 2) :
    let ks' : KittenState := { ks with wblit := ks.wblit.set w0 other }
    KittenInv L P ks' ∧
    K1WChainCursor ks' l chains (done ++ [w0]) todo' (BitVec.ofNat 32 w0)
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
  have wc' : K1WChainCursor ks' l chains (done ++ [w0]) todo' (BitVec.ofNat 32 w0)
    (ks.wnext[w0]?.getD 0#32) := by
    refine ⟨hwc1.len_eq, hwc1.nodup, hwc1.chain_l, hwc1.chains_wc, ?_, hwc1.tail_wc, hwc1.prev_rel⟩
    intro x hx u hu; have hbu := wc.chains_bnd x hx u hu; refine ⟨hbu.1, hbu.2.1, hbu.2.2.1, ?_⟩
    by_cases hu0 : u = w0
    · dsimp only [ks'] at *; rw [hu0]
      rw [List.getElem?_set_self (by rw [hsh.wblit_len]; omega), Option.getD_some, hmk.1, hmk.2]
      exact ⟨hoth, hot_mem, ⟨fun h => absurd rfl h, fun h => absurd h hsz3⟩, fun h => absurd h hsz3⟩
    · dsimp only [ks']; rw [List.getElem?_set_ne (Ne.symm hu0)]; exact hbu.2.2.2
  exact ⟨⟨hinv.heff, { hsh with wblit_len := by simp [ks', hsh.wblit_len] },
    kittenClausesOk_cast hinv.clauses, wc'.watchesOk,
    kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩, wc'⟩

public theorem k1WatchReloc_preserves {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) {l : Nat} (hl : l < 2 * ks.nv.toNat)
    {chains : List (List Nat)} {done todo' : List Nat} {prev : BitVec 32} {w0 : Nat}
    (wc : K1WChainCursor ks l chains done (w0 :: todo') prev (BitVec.ofNat 32 w0))
    {ri : Nat} (hri_ge : 2 ≤ ri) (hri_lt : ri < kittenClauseSize ks (w0 / 2))
    {repl other : BitVec 32} (hL : L.Valid) (hrepl_ne : repl.toNat ≠ l)
    (hother_eq : other = ks.arena[kittenClauseOff ks (w0 / 2) + ((w0 % 2) ^^^ 1)]?.getD 0#32)
    (hrepl_eq : repl = ks.arena[kittenClauseOff ks (w0 / 2) + ri]?.getD 0#32) :
    let w := BitVec.ofNat 32 w0; let nxt := ks.wnext[w0]?.getD 0#32
    let cid := w0 / 2; let slot := w0 % 2; let off := kittenClauseOff ks cid
    let ar' := (ks.arena.set (off + slot) repl).set (off + ri) (BitVec.ofNat 32 l)
    let wh1 := if prev = 0xFFFFFFFF#32 then ks.whead.set l nxt else ks.whead
    let wn1 := if prev = 0xFFFFFFFF#32 then ks.wnext else ks.wnext.set prev.toNat nxt
    let ks1 : KittenState := { ks with arena := ar', whead := wh1, wnext := wn1 }
    let ks' := kittenWatchStep0 ks1 w repl other
    KittenInv L P ks' ∧ (∃ chains', K1WChainCursor ks' l chains' done todo' prev nxt) := by
  intro w nxt cid slot off ar' wh1 wn1 ks1 ks'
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
  have hslot_lt : slot < 2 := Nat.mod_lt w0 (by decide)
  have hother_slot_lt : slot ^^^ 1 < 2 := by
    rcases Nat.mod_two_eq_zero_or_one w0 with h | h <;> simp [slot, h]
  have hoff_le : off + kittenClauseSize ks cid ≤ ks.alen.toNat := hwf_c.2.1
  have har_len : ks.arena.length = E.acap := hsh.arena_len
  have hal_le : ks.alen.toNat ≤ E.acap := hinv.clauses.alen_le
  have hwn_len : w0 < ks.wnext.length := by rw [hsh.wnext_len]; have := hb0.1; omega
  have hwh_len : l < ks.whead.length := by rw [hsh.whead_len]; omega
  have hnxt_eq : nxt = ks.wnext[w0]'hwn_len := by
    dsimp only [nxt]; rw [List.getElem?_eq_getElem hwn_len, Option.getD_some]
  have har_slot : ks.arena[off + slot]'(by
      dsimp only [off, cid, slot] at *; omega) = BitVec.ofNat 32 l := by
    have ha := hb0.2.2.1
    rw [List.getElem?_eq_getElem (by dsimp only [off, cid, slot] at *; omega),
      Option.getD_some] at ha
    exact BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_ofNat]; exact ha.trans (Nat.mod_eq_of_lt (by omega)).symm)
  have hrepl_lt_ar : off + ri < ks.arena.length := by dsimp only [off, cid] at *; omega
  have hrepl_mem : repl.toNat ∈ kittenClauseLits ks cid := by
    rw [hrepl_eq, kitten_mem_clauseLits_iff (by dsimp only [off, cid] at *; omega)]
    exact ⟨ri, hri_lt, rfl⟩
  have hrepl_nv := hwf_c.2.2.1 _ hrepl_mem
  have hother_mem : other.toNat ∈ kittenClauseLits ks cid := by
    rw [hother_eq, kitten_mem_clauseLits_iff (by dsimp only [off, cid] at *; omega)]
    exact ⟨slot ^^^ 1, by omega, rfl⟩
  have hother_nv := hwf_c.2.2.1 _ hother_mem
  have har'_eq : ar' = (ks.arena.set (off + slot) (ks.arena[off + ri]'hrepl_lt_ar)).set
      (off + ri) (ks.arena[off + slot]'(by dsimp only [off]; omega)) := by
    dsimp only [ar']; rw [har_slot, hrepl_eq]
    change (ks.arena.set (off + slot) (ks.arena[off + ri]?.getD 0#32)).set (off + ri) _ = _
    rw [List.getElem?_eq_getElem hrepl_lt_ar, Option.getD_some]
  have hsh1 : ks1.ShapesOk E :=
    { hsh with whead_len := by dsimp only [ks1, wh1]; split <;> simp [hsh.whead_len]
               wnext_len := by dsimp only [ks1, wn1]; split <;> simp [hsh.wnext_len]
               arena_len := by simp [ks1, ar', hsh.arena_len] }
  have hlits_perm_all : ∀ c < ks.nc.toNat,
      (kittenClauseLits ks' c).Perm (kittenClauseLits ks c) := fun c hc => by
    by_cases hcc : c = cid
    · subst hcc
      change (((ar'.drop off).take (kittenClauseSize ks cid)).map BitVec.toNat).Perm _
      rw [har'_eq]
      exact (k1_drop_take_set_swap ks.arena (off := off) (sz := kittenClauseSize ks cid)
        (p := slot) (q := ri) (by omega) hri_lt (by dsimp only [off]; omega)).map _
    · have hout : ∀ idx, idx = off + slot ∨ idx = off + ri →
          idx < kittenClauseOff ks c ∨ kittenClauseOff ks c + kittenClauseSize ks c ≤ idx :=
          fun idx hidx => by
        by_cases hlt : c < cid
        · right; have hm := hinv.clauses.cl_mono c cid hlt hcid_lt
          change kittenClauseOff ks c + kittenClauseSize ks c ≤ off at hm
          rcases hidx with rfl | rfl <;> omega
        · left; have hm := hinv.clauses.cl_mono cid c (by omega) hc
          change off + kittenClauseSize ks cid ≤ kittenClauseOff ks c at hm
          dsimp only [cid] at hm; rcases hidx with rfl | rfl <;> omega
      change (((ar'.drop (kittenClauseOff ks c)).take (kittenClauseSize ks c)).map
        BitVec.toNat).Perm _
      dsimp only [ar']
      rw [k1_drop_take_set_out _ _ (hout _ (Or.inr rfl)),
        k1_drop_take_set_out _ _ (hout _ (Or.inl rfl))]
      exact List.Perm.refl _
  have hcl' : KittenClausesOk E P ks' := { hinv.clauses with cl_wf := fun c hc =>
    let hw := hinv.clauses.cl_wf c hc; let hp := hlits_perm_all c hc
    ⟨hw.1, hw.2.1, fun x hx => hw.2.2.1 x (hp.mem_iff.mp hx),
      kittenSemEntails_perm hp.symm hw.2.2.2⟩ }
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
      have h3 := congrArg BitVec.toNat (hp_eq.symm.trans hprev)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide] at h3; omega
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
      have hw0_eq : w0 = w0' := by
        have ht := congrArg BitVec.toNat hw_eq'; rw [hsh.wnext_len] at hw0'
        simpa [Nat.mod_eq_of_lt (by omega : w0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : w0' < 2 ^ 32)] using ht
      subst hw0_eq
      rwa [show nxt = ks.wnext[w0]'hw0' by
        dsimp only [nxt]; rw [List.getElem?_eq_getElem hw0', Option.getD_some]]
  have hwc1 : ∀ x < 2 * ks1.nv.toNat,
      KittenWChain ks1.wnext (ks1.whead[x]?.getD 0xFFFFFFFF#32) (chains1[x]?.getD []) := by
    intro x hx; have hx1 : x < chains1.length := by rw [hch1_len]; exact hx
    have hx0 : x < chains.length := by rw [wc.len_eq]; exact hx
    rw [List.getElem?_eq_getElem hx1, Option.getD_some]
    by_cases hprev : prev = 0xFFFFFFFF#32
    · have hwh1 : wh1 = ks.whead.set l nxt := by simp [wh1, hprev]
      have hwn1 : wn1 = ks.wnext := by simp [wn1, hprev]
      by_cases hxl : l = x
      · subst hxl
        simp only [chains1, List.getElem_set_self, hdone_elim hprev, List.nil_append, ks1, hwh1,
          hwn1, List.getElem?_set_self hwh_len, Option.getD_some]; exact htail_ks
      · have hwc0 := wc.chains_wc x hx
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
        have hwc0 := wc.chains_wc l hx
        rw [List.getElem?_eq_getElem hch_l, Option.getD_some, hch_l_eq, hdone_eq,
          List.append_assoc] at hwc0
        have hnd_l := hnd_get.1; rw [hch_l_eq, hdone_eq, List.append_assoc] at hnd_l
        simpa [List.append_assoc] using k1_wchain_bypass hwc0 hnd_l hu_len hwn_len hnxt_eq.symm
      · have hu_not_x : u ∉ chains[x]'hx0 :=
          hnd_get.2 x (Ne.symm hxl) hx0 u (by rw [hch_l_eq, hdone_eq]; simp)
        have hwc0 := wc.chains_wc x hx
        rw [List.getElem?_eq_getElem hx0, Option.getD_some] at hwc0
        simp only [chains1, List.getElem_set_ne hxl, ks1, hwh1, hwn1]
        exact k1_wchain_congr hwc0 fun y hy => (List.getElem?_set_ne (fun h : u = y =>
          hu_not_x (h ▸ hy))).symm
  have hbnd1 : ∀ x < 2 * ks1.nv.toNat, ∀ u ∈ chains1[x]?.getD [],
      u < 2 * ks1.nc.toNat ∧ 2 ≤ kittenClauseSize ks1 (u / 2) ∧
      (ks1.arena[kittenClauseOff ks1 (u / 2) + (u % 2)]?.getD 0#32).toNat = x ∧
      let wb := ks1.wblit[u]?.getD 0#32; let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks1.nv.toNat ∧ bv ∈ kittenClauseLits ks1 (u / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks1 (u / 2) = 2) ∧
      (kittenClauseSize ks1 (u / 2) = 2 →
        bv = (ks1.arena[kittenClauseOff ks1 (u / 2) + (u % 2 ^^^ 1)]?.getD 0#32).toNat) := by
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
      have hne_i : ∀ idx, idx = off + slot ∨ idx = off + ri →
          idx ≠ kittenClauseOff ks (u / 2) + koff := fun idx hidx => by
        by_cases hlu : u / 2 < cid
        · have hmn := hinv.clauses.cl_mono (u / 2) cid hlu hcid_lt; have := hbu.2.1
          change kittenClauseOff ks (u / 2) + kittenClauseSize ks (u / 2) ≤ off at hmn
          rcases hidx with rfl | rfl <;> omega
        · have hmn := hinv.clauses.cl_mono cid (u / 2) (by omega) hu_lt
          change off + kittenClauseSize ks cid ≤ kittenClauseOff ks (u / 2) at hmn
          dsimp only [cid] at hmn
          rcases hidx with rfl | rfl <;> omega
      rw [List.getElem?_set_ne (hne_i _ (Or.inr rfl)), List.getElem?_set_ne (hne_i _ (Or.inl rfl))]
    have har_u : ks1.arena[kittenClauseOff ks (u / 2) + u % 2]? =
        ks.arena[kittenClauseOff ks (u / 2) + u % 2]? := by
      by_cases huc : u / 2 = cid
      · dsimp only [ks1, ar']
        have hm1 : u % 2 ≠ slot := fun hm => hu_ne (by omega)
        have hm2 : u % 2 ≠ ri := by have := Nat.mod_lt u (by decide : 0 < 2); omega
        rw [huc, List.getElem?_set_ne (by dsimp only [off]; omega),
          List.getElem?_set_ne (by dsimp only [off]; omega)]
      · exact hdisj huc (u % 2) (Nat.mod_lt u (by decide))
    have hp_u := hlits_perm_all (u / 2) (Nat.div_lt_of_lt_mul hbu.1)
    refine ⟨hbu.1, hbu.2.1,
      by change (ks1.arena[kittenClauseOff ks (u / 2) + u % 2]?.getD 0#32).toNat = x
         rw [har_u]; exact hbu.2.2.1,
      hbu.2.2.2.1, hp_u.mem_iff.mpr hbu.2.2.2.2.1, hbu.2.2.2.2.2.1, fun h2 => by
      have hk1 := hdisj (fun heq => by rw [heq] at h2; exact hsz_ne2 h2) (u % 2 ^^^ 1)
        (by rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h])
      change ((ks1.wblit[u]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat =
        (ks1.arena[kittenClauseOff ks (u / 2) + (u % 2 ^^^ 1)]?.getD 0#32).toNat
      rw [hk1]; exact hbu.2.2.2.2.2.2 h2⟩
  have hw_tn : w.toNat = w0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have har_slot_repl : (ar'[kittenClauseOff ks (w.toNat / 2) + w.toNat % 2]?.getD 0#32).toNat =
      repl.toNat := by
    rw [hw_tn]; change (ar'[off + slot]?.getD 0#32).toNat = repl.toNat
    simp [ar', List.getElem?_set_ne (by omega : off + ri ≠ off + slot),
      List.getElem?_set_self (by dsimp only [off]; omega : off + slot < ks.arena.length)]
  have hw_step0 := kittenWatchStep0_preserves_watches_with hE hsh1 hch1_len hch1_nd hwc1 hbnd1
    (w := w) (l := repl) (ot := other)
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
    (w.toNat :: chains1[repl.toNat]'(by rw [hch1_len]; exact hrepl_nv))
  have hwc_cur' : K1WChainCursor ks' l chains' done todo' prev nxt := by
    have hch'_l : l < chains'.length := by
      simp only [chains', List.length_set]; rw [hch1_len]; exact hl
    have hcl'_eq : chains'[l]?.getD [] = done ++ todo' := by
      rw [List.getElem?_eq_getElem hch'_l, Option.getD_some]
      simp only [chains', List.getElem_set_ne hrepl_ne, chains1, List.getElem_set_self]
    have hnd_l := (k1_list_flatten_nodup_getElem wc.nodup hch_l).1
    have hw0_nt : w0 ∉ todo' := by
      rw [hch_l_eq] at hnd_l; exact (List.nodup_cons.mp (List.nodup_append.mp hnd_l).2.1).1
    have htail1 : KittenWChain ks1.wnext nxt todo' := by
      by_cases hprev : prev = 0xFFFFFFFF#32
      · simp [ks1, wn1, hprev, htail_ks]
      · obtain ⟨pfx, u, hde, _, _, _, hu_tn⟩ := hprev_nz hprev
        have hu_nt : u ∉ todo' := by
          rw [hch_l_eq, hde] at hnd_l
          exact fun h =>
            (List.nodup_append.mp hnd_l).2.2 u (by simp) u (List.mem_cons_of_mem _ h) rfl
        simp only [ks1, wn1, hprev, ↓reduceIte, hu_tn]
        exact k1_wchain_congr htail_ks fun y hy => (List.getElem?_set_ne (fun h : u = y =>
          hu_nt (h ▸ hy))).symm
    have htail' : KittenWChain ks'.wnext nxt todo' := by
      change KittenWChain (ks1.wnext.set w.toNat _) nxt todo'; rw [hw_tn]
      exact k1_wchain_congr htail1 fun y hy => (List.getElem?_set_ne (fun h : w0 = y =>
        hw0_nt (h ▸ hy))).symm
    have hprev' : (done = [] ∧ prev = 0xFFFFFFFF#32 ∧ ks'.whead[l]?.getD 0xFFFFFFFF#32 = nxt) ∨
        (∃ pfx u, done = pfx ++ [u] ∧ prev = BitVec.ofNat 32 u ∧
          u < ks'.wnext.length ∧ ks'.wnext[u]?.getD 0xFFFFFFFF#32 = nxt) := by
      by_cases hprev : prev = 0xFFFFFFFF#32
      · left; refine ⟨hdone_elim hprev, hprev, ?_⟩
        change (ks1.whead.set repl.toNat w)[l]?.getD 0xFFFFFFFF#32 = nxt
        rw [List.getElem?_set_ne hrepl_ne]; change wh1[l]?.getD 0xFFFFFFFF#32 = nxt
        simp only [wh1, hprev, ↓reduceIte, List.getElem?_set_self hwh_len, Option.getD_some]
      · right; obtain ⟨pfx, u, hde, hp_eq, hu_len, _, hu_tn⟩ := hprev_nz hprev
        have hune : w0 ≠ u := fun heq => by
          rw [hch_l_eq, hde] at hnd_l
          exact (List.nodup_append.mp hnd_l).2.2 u (by simp) w0 List.mem_cons_self heq.symm
        refine ⟨pfx, u, hde, hp_eq, by simpa [ks', kittenWatchStep0, ks1, wn1, hprev] using hu_len,
          ?_⟩
        change (ks1.wnext.set w.toNat _)[u]?.getD 0xFFFFFFFF#32 = nxt
        rw [hw_tn, List.getElem?_set_ne hune]; change wn1[u]?.getD 0xFFFFFFFF#32 = nxt
        simp only [wn1, hprev, ↓reduceIte, hu_tn, List.getElem?_set_self hu_len, Option.getD_some]
    exact ⟨hw_step0.1, hw_step0.2.1, hcl'_eq, hw_step0.2.2.1, hw_step0.2.2.2.1, htail', hprev'⟩
  exact ⟨⟨hinv.heff, kittenWatchStep0_preserves_shapes hsh1 w repl other, hcl', hwc_cur'.watchesOk,
    kittenBaseAssignOk_cast hinv.assign, hrsn'⟩, chains', hwc_cur'⟩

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
    {w0 : Nat} (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hw0_nc : w0 / 2 < ksW.nc.toNat)
    (hw_div2 : (BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat = w0 / 2)
    (hw_mod2 : (BitVec.ofNat 32 w0 &&& 1#32).toNat = w0 % 2) :
    let other := ksW.arena[kittenClauseOff ksW (w0 / 2) + (w0 % 2 ^^^ 1)]?.getD 0#32
    (∀ idx < kittenClauseSize ksW (w0 / 2),
      kittenClauseOff ksW (w0 / 2) + idx < E.acap ∧
      (ksW.arena[kittenClauseOff ksW (w0 / 2) + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat) ∧
    other.toNat < 2 * ksW.nv.toNat ∧ other.toNat ∈ kittenClauseLits ksW (w0 / 2) ∧
    (BitVec.ofNat 32 w0 &&& (1 : BitVec 32)) = BitVec.ofNat 32 (w0 % 2) ∧
    (BitVec.ofNat 32 w0 &&& (1 : BitVec 32) ^^^ (1 : BitVec 32)) =
      BitVec.ofNat 32 (w0 % 2 ^^^ 1) ∧
    (ksW.clOff[w0 / 2]?.getD 0#32 +
      (BitVec.ofNat 32 w0 &&& (1 : BitVec 32) ^^^ (1 : BitVec 32))).toNat =
      kittenClauseOff ksW (w0 / 2) + (w0 % 2 ^^^ 1) ∧
    ((ksW.clOff[(BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat]?.getD 0#32) +
      (BitVec.ofNat 32 w0 &&& (1 : BitVec 32) ^^^ (1 : BitVec 32))).toNat < E.acap ∧
    other.toNat < 2 * E.effV ∧
    ksW.arena[((ksW.clOff[w0 % 2 ^ 32 / 2]?.getD 0#32).toNat +
      (BitVec.ofNat 32 w0 &&& 1#32 ^^^ 1#32).toNat) % 2 ^ 32]?.getD 0#32 = other := by
  have hac_b := kittenSub_acap_bounds hE; have hm_b := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW hmvW; have hclW := kittenInv_clauses_at hE hinvW hmvW
  have hnvW := hclW.nv_le; have hncW := hclW.nc_le
  have hwf_c := hclW.cl_wf (w0 / 2) hw0_nc
  have hw_mod32 : w0 % 2 ^ 32 = w0 := Nat.mod_eq_of_lt (by omega)
  have har_ok : ∀ idx < kittenClauseSize ksW (w0 / 2),
      kittenClauseOff ksW (w0 / 2) + idx < E.acap ∧
      (ksW.arena[kittenClauseOff ksW (w0 / 2) + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat :=
      fun idx hidx =>
    ⟨by have := hclW.alen_le; omega, hwf_c.2.2.1 _ ((kitten_mem_clauseLits_iff
      (by rw [hshW.arena_len]; have := hclW.alen_le; omega)).mpr ⟨idx, hidx, rfl⟩)⟩
  have hother_slot_lt : w0 % 2 ^^^ 1 < 2 := by
    rcases Nat.mod_two_eq_zero_or_one w0 with h | h <;> simp [h]
  let other := ksW.arena[kittenClauseOff ksW (w0 / 2) + (w0 % 2 ^^^ 1)]?.getD 0#32
  have hother_nv := (har_ok (w0 % 2 ^^^ 1) (by omega)).2
  have hm2_xor_lt : w0 % 2 ^^^ 1 < 2 ^ 32 := by
    rcases Nat.mod_two_eq_zero_or_one w0 with h | h <;> simp [h]
  have hslot_bv : (BitVec.ofNat 32 w0 &&& (1 : BitVec 32)) = BitVec.ofNat 32 (w0 % 2) :=
    BitVec.eq_of_toNat_eq (by
      change (BitVec.ofNat 32 w0 &&& 1#32).toNat = (BitVec.ofNat 32 (w0 % 2)).toNat
      rw [hw_mod2, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt w0 (by decide)) (by decide))])
  have hslot_other_bv :
      (BitVec.ofNat 32 w0 &&& (1 : BitVec 32) ^^^ (1 : BitVec 32)) =
        BitVec.ofNat 32 (w0 % 2 ^^^ 1) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_xor, show (BitVec.ofNat 32 w0 &&& (1 : BitVec 32)).toNat =
        (BitVec.ofNat 32 w0 &&& 1#32).toNat from rfl, hw_mod2,
        show (1 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2_xor_lt])
  have hcl_off_add : (ksW.clOff[w0 / 2]?.getD 0#32 +
      (BitVec.ofNat 32 w0 &&& (1 : BitVec 32) ^^^ (1 : BitVec 32))).toNat =
      kittenClauseOff ksW (w0 / 2) + (w0 % 2 ^^^ 1) := by
    have hcap' := (har_ok (w0 % 2 ^^^ 1) (by omega)).1; unfold kittenClauseOff at hcap' ⊢
    unfold dimacsBound at hac_b
    rw [hslot_other_bv, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2_xor_lt,
      Nat.mod_eq_of_lt (by omega)]
  have hslot_other_nat : (BitVec.ofNat 32 w0 &&& 1#32 ^^^ 1#32).toNat = w0 % 2 ^^^ 1 := by
    have := congrArg BitVec.toNat hslot_other_bv
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2_xor_lt] at this
  refine ⟨har_ok, hother_nv,
    (kitten_mem_clauseLits_iff (by rw [hshW.arena_len]; have := hclW.alen_le; omega)).mpr
      ⟨w0 % 2 ^^^ 1, by omega, rfl⟩, hslot_bv, hslot_other_bv, hcl_off_add,
    by rw [hw_div2, hcl_off_add]; exact (har_ok (w0 % 2 ^^^ 1) (by omega)).1,
    Nat.lt_of_lt_of_le hother_nv (by omega), ?_⟩
  have hcap' := (har_ok (w0 % 2 ^^^ 1) (by omega)).1
  have hac_lt : E.acap < 2 ^ 32 := by unfold dimacsBound at hac_b; omega
  dsimp only [other, kittenClauseOff] at hcap' ⊢
  rw [hw_mod32, hslot_other_nat, Nat.mod_eq_of_lt (by omega)]

public theorem k1_reloc_addrs {E : KittenSub} {ksW : KittenState} {w0 : Nat} {ri : BitVec 32}
    (hE : E.Valid) (hw_div2 : (BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat = w0 / 2)
    (hslot_bv : (BitVec.ofNat 32 w0 &&& (1 : BitVec 32)) = BitVec.ofNat 32 (w0 % 2))
    (hslot_cap : kittenClauseOff ksW (w0 / 2) + w0 % 2 < E.acap)
    (hri_cap : kittenClauseOff ksW (w0 / 2) + ri.toNat < E.acap) :
    (ksW.clOff[w0 / 2]?.getD 0#32 + (BitVec.ofNat 32 w0 &&& (1 : BitVec 32))).toNat =
      (ksW.clOff[w0 / 2]?.getD 0#32).toNat + w0 % 2 ∧
    (ksW.clOff[(BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat]?.getD 0#32 +
      (BitVec.ofNat 32 w0 &&& (1 : BitVec 32))).toNat < E.acap ∧
    (ksW.clOff[w0 / 2]?.getD 0#32 + ri).toNat = (ksW.clOff[w0 / 2]?.getD 0#32).toNat + ri.toNat ∧
    (ksW.clOff[(BitVec.ofNat 32 w0 >>> (1 : Nat)).toNat]?.getD 0#32 + ri).toNat < E.acap := by
  have hac_b := kittenSub_acap_bounds hE
  have hm2 : w0 % 2 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt w0 (by decide)) (by decide)
  unfold dimacsBound at hac_b; unfold kittenClauseOff at hslot_cap hri_cap
  have hslot_off_eq : (ksW.clOff[w0 / 2]?.getD 0#32 +
      (BitVec.ofNat 32 w0 &&& (1 : BitVec 32))).toNat =
      (ksW.clOff[w0 / 2]?.getD 0#32).toNat + w0 % 2 := by
    rw [hslot_bv, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2,
      Nat.mod_eq_of_lt (by omega)]
  have hri_off_eq : (ksW.clOff[w0 / 2]?.getD 0#32 + ri).toNat =
      (ksW.clOff[w0 / 2]?.getD 0#32).toNat + ri.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hslot_off_eq, by rw [hw_div2, hslot_off_eq]; exact hslot_cap,
    hri_off_eq, by rw [hw_div2, hri_off_eq]; exact hri_cap⟩

public theorem k1_reloc_tailEq {L : KittenLayout} {ks0 ksW : KittenState}
    {w repl other nxt prev : BitVec 32} {l arOff slot ri : Nat}
    (ht : kittenTailEq L ks0 ksW) (hl : l < 2 * ksW.nv.toNat)
    (hrepl : repl.toNat < 2 * ksW.nv.toNat) :
    let ar' := (ksW.arena.set (arOff + slot) repl).set (arOff + ri) (BitVec.ofNat 32 l)
    let wh1 := if prev = 0xFFFFFFFF#32 then ksW.whead.set l nxt else ksW.whead
    let wn1 := if prev = 0xFFFFFFFF#32 then ksW.wnext else ksW.wnext.set prev.toNat nxt
    kittenTailEq L ks0
      (kittenWatchStep0 { ksW with arena := ar', whead := wh1, wnext := wn1 } w repl other) := by
  intro ar' wh1 wn1; refine kittenTailEq_trans ht ⟨rfl, rfl, fun v hv _ => ?_⟩
  have hne : l ≠ 2 * v ∧ l ≠ 2 * v + 1 ∧ repl.toNat ≠ 2 * v ∧ repl.toNat ≠ 2 * v + 1 := by omega
  dsimp only [kittenWatchStep0, wh1]; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl,
      (List.getElem?_set_ne hne.2.2.1).trans (List.getElem?_set_ne hne.1),
      (List.getElem?_set_ne hne.2.2.2).trans (List.getElem?_set_ne hne.2.1)⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, List.getElem?_set_ne hne.2.2.1, List.getElem?_set_ne hne.2.2.2⟩

public theorem k1_reloc_arena_slot {E : KittenSub} {ksW : KittenState} {w0 idx1 idx2 : Nat}
    {s1 ri repl l1 l2 : BitVec 32} (hE : E.Valid)
    (h1 : idx1 = w0 / 2) (h2 : idx2 = w0 / 2)
    (hl : l1 = l2) (hs1 : s1 = BitVec.ofNat 32 (w0 % 2))
    (hcap_s : kittenClauseOff ksW (w0 / 2) + w0 % 2 < E.acap)
    (hcap_r : kittenClauseOff ksW (w0 / 2) + ri.toNat < E.acap) :
    (ksW.arena.set (ksW.clOff[idx1]?.getD 0#32 + s1).toNat repl).set (ksW.clOff[idx2]?.getD 0#32 +
      ri).toNat l1 =
      (ksW.arena.set ((ksW.clOff[w0 / 2]?.getD 0#32).toNat + w0 % 2) repl).set
        ((ksW.clOff[w0 / 2]?.getD 0#32).toNat + ri.toNat) l2 := by
  subst h1; subst h2; subst hl; subst hs1
  have hac_b := kittenSub_acap_bounds hE
  have hm2 : w0 % 2 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt w0 (by decide)) (by decide)
  unfold dimacsBound at hac_b; unfold kittenClauseOff at hcap_s hcap_r
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2,
    Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), BitVec.toNat_add,
    Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)]

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
