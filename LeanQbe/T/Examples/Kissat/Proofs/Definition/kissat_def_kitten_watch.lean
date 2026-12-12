/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_watch`
(`Proofs.Definition.kissat_def_kitten_watch`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def WatchKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    (idx < 4224 + 11 * mv ∨
      (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
      4224 + 47 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem watchKeep_set {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32} (k : Nat)
    {x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat val)
    (hmv : mv.toNat ≤ 8192) (hk_bd : k = 11 ∨ k = 13 ∨ k = 21 ∨ k = 45)
    (hx : x.toNat < 8 * mv.toNat) (hx45 : k = 45 → x.toNat < 2 * mv.toNat)
    (hk : WatchKeep scr0 mv.toNat scra) :
    WatchKeep scr0 mv.toNat scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun idx hi hor => ?_⟩
  have hne : (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ idx := by
    rw [fa1_k6_off_add mv x hmv (by rcases hk_bd with rfl | rfl | rfl | rfl <;> decide) (by omega)]
    rcases hk_bd with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have := hx45 rfl; omega
  rw [List.getElem?_set_ne hne]
  exact hk.2 idx hi hor

private theorem watch_or_mask_toNat {other : BitVec 32} (h : other.toNat < 2 ^ 31) :
    ((other ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = other.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or]
  have hlt31 : ∀ j ≥ 31, other.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj))
  by_cases hi : i < 31
  · have h1 : (0x80000000#32 : BitVec 32).toNat.testBit i = false := by
      have : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]; simp [Nat.ne_of_gt hi]
    have h2 : (0x7FFFFFFF#32 : BitVec 32).toNat.testBit i = true := by
      have : (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    rw [h1, h2]; simp
  · have h2 : (0x7FFFFFFF#32 : BitVec 32).toNat.testBit i = false := by
      have : (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]
    rw [h2, hlt31 i (by omega)]; simp

private theorem dk6_watch_one_side {scr scra : List (BitVec 32)} {chains : List (List Nat)}
    {mv l w : BitVec 32} {other bf : BitVec 32}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hok : FidK6BufOk scr) (hw : DefK6WatchesOkWith scr chains)
    (hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ mv.toNat)
    (hl : l.toNat < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * (scr[fkhNc]?.getD 0#32).toNat)
    (hw_fresh : w.toNat ∉ chains.flatten)
    (hsz2 : 2 ≤ dk6Sz scr (w.toNat / 2))
    (hl_in : l.toNat = dk6Lit scr (w.toNat / 2) 0 ∨ l.toNat = dk6Lit scr (w.toNat / 2) 1)
    (hother_lt : other.toNat < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hbf : bf = if dk6Sz scr (w.toNat / 2) = 2 then 0x80000000#32 else 0#32)
    (hother : (l.toNat = dk6Lit scr (w.toNat / 2) 0 ∧ other.toNat = dk6Lit scr (w.toNat / 2) 1) ∨
      (l.toNat = dk6Lit scr (w.toNat / 2) 1 ∧ other.toNat = dk6Lit scr (w.toNat / 2) 0))
    (hpair : ∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat, ∀ u ∈ chains[l']?.getD [],
      u / 2 = w.toNat / 2 →
      (l.toNat = dk6Lit scr (w.toNat / 2) 0 ∧ l' = dk6Lit scr (w.toNat / 2) 1) ∨
      (l.toNat = dk6Lit scr (w.toNat / 2) 1 ∧ l' = dk6Lit scr (w.toNat / 2) 0))
    (hk : WatchKeep scr mv.toNat scra)
    (hstep :
      (let t := scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32
       t.toNat ≥ 8 * mv.toNat ∧
       scra = ((scr.set (4224 + 21 * mv.toNat + w.toNat) (other ||| bf)).set
         (4224 + 13 * mv.toNat + w.toNat) 0xFFFFFFFF#32).set
         (4224 + 11 * mv.toNat + l.toNat) w) ∨
      (let t := scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32
       t.toNat < 8 * mv.toNat ∧
       scra = ((scr.set (4224 + 21 * mv.toNat + w.toNat) (other ||| bf)).set
         (4224 + 13 * mv.toNat + w.toNat) 0xFFFFFFFF#32).set
         (4224 + 13 * mv.toNat + t.toNat) w)) :
    DefK6WatchesOkWith (scra.set (4224 + 45 * mv.toNat + l.toNat) w)
      (chains.set l.toNat (chains[l.toNat]?.getD [] ++ [w.toNat])) := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le
  have hlen_a : scra.length = scr.length := hk.1
  have hval_spec : ((other ||| bf) &&& 0x80000000#32) ≠ 0#32 →
      dk6Sz scr (w.toNat / 2) = 2 ∧
      ((l.toNat = dk6Lit scr (w.toNat / 2) 0 ∧
        ((other ||| bf) &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w.toNat / 2) 1) ∨
       (l.toNat = dk6Lit scr (w.toNat / 2) 1 ∧
        ((other ||| bf) &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w.toNat / 2) 0)) := by
    intro hne
    have hother_231 : other.toNat < 2 ^ 31 := by omega
    by_cases h2 : dk6Sz scr (w.toNat / 2) = 2
    · have hbf2 : bf = 0x80000000#32 := by rw [hbf]; simp [h2]
      rw [hbf2, watch_or_mask_toNat hother_231]; exact ⟨h2, hother⟩
    · have hbf0 : bf = 0#32 := by rw [hbf]; simp [h2]
      rw [hbf0] at hne
      have h0 : ((other ||| 0#32) &&& 0x80000000#32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        apply Nat.eq_of_testBit_eq; intro i
        rw [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or]
        have hlt31 : ∀ j ≥ 31, other.toNat.testBit j = false := fun j hj =>
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hother_231 (Nat.pow_le_pow_right (by decide) hj))
        by_cases hi : i < 31
        · have h1 : (0x80000000#32 : BitVec 32).toNat.testBit i = false := by
            have : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
            rw [this, Nat.testBit_two_pow]; simp [Nat.ne_of_gt hi]
          rw [h1]; simp
        · rw [hlt31 i (by omega)]; simp
      exact absurd h0 hne
  have hwt_lt : 4224 + 45 * mv.toNat + l.toNat < scr.length := by omega
  have hwt_getD : scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32 =
      scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hwt_lt]; rfl
  have htl_spec := (hw.2.2.1 l.toNat hl).2
  rw [hmv_eq] at htl_spec
  have hwb_lt : 4224 + 21 * mv.toNat + w.toNat < scr.length := by omega
  have hwn_lt : 4224 + 13 * mv.toNat + w.toNat < scr.length := by omega
  have hwh_lt : 4224 + 11 * mv.toNat + l.toNat < scr.length := by omega
  have hw_bv : BitVec.ofNat 32 w.toNat = w :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])
  refine dk6_watch_step_ok hok hw (by rw [hmv_eq]; exact hnv_le) hl hw_lt hw_fresh hsz2 hl_in
    hval_spec hpair (by simp [hlen_a])
    (fun idx hi hor => by
      rw [hmv_eq] at hor
      rw [List.getElem?_set_ne (by omega)]
      exact hk.2 idx hi hor) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hmv_eq, List.getElem?_set_ne (by omega)]
    rcases hstep with ⟨_, hEq⟩ | ⟨htlt, hEq⟩
    · rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self hwb_lt, Option.getD_some]
    · rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self hwb_lt, Option.getD_some]
  · intro u hu hne
    rw [hmv_eq] at hu ⊢
    rw [List.getElem?_set_ne (by omega)]
    rcases hstep with ⟨_, hEq⟩ | ⟨htlt, hEq⟩
    · rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    · rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
  · rw [hmv_eq, List.getElem?_set_ne (by omega)]
    rcases hstep with ⟨_, hEq⟩ | ⟨htlt, hEq⟩
    · rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega),
        Option.getD_some]
    · have ht_ne_w : (scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32).toNat ≠ w.toNat := by
        intro heq
        rw [hwt_getD, htl_spec] at heq
        cases hgl : (chains[l.toNat]?.getD []).getLast? with
        | none =>
          rw [hgl] at heq; dsimp only at heq
          have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
        | some t =>
          rw [hgl] at heq; dsimp only at heq
          have hl_ch : l.toNat < chains.length := by rw [hw.1]; exact hl
          have ht_mem : t ∈ chains[l.toNat]?.getD [] := List.mem_of_getLast? hgl
          have ht_lt : t < 2 * (scr[fkhNc]?.getD 0#32).toNat := (hw.2.2.2.1 l.toNat hl t ht_mem).1
          have ht_eq : t = w.toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at heq; exact heq
          rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at ht_mem
          exact hw_fresh (List.mem_flatten.mpr ⟨chains[l.toNat]'hl_ch, List.getElem_mem hl_ch,
            ht_eq ▸ ht_mem⟩)
      rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega),
        Option.getD_some]
  · rw [hmv_eq, List.getElem?_set_self (by omega), Option.getD_some, hw_bv]
  · intro l' hl' hne
    rw [hmv_eq, List.getElem?_set_ne (by omega)]
    rcases hstep with ⟨_, hEq⟩ | ⟨htlt, hEq⟩
    · rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    · rw [hEq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
  · rcases hstep with ⟨htge, hEq⟩ | ⟨htlt, hEq⟩
    · left
      have hgl_none : (chains[l.toNat]?.getD []).getLast? = none := by
        cases hgl : (chains[l.toNat]?.getD []).getLast? with
        | none => rfl
        | some t =>
          have ht_mem := List.mem_of_getLast? hgl
          have ht_lt := (hw.2.2.2.1 l.toNat hl t ht_mem).1
          rw [hwt_getD, htl_spec, hgl] at htge
          dsimp only at htge
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htge; omega
      have hemp : chains[l.toNat]?.getD [] = [] := by
        cases hcs : chains[l.toNat]?.getD [] with
        | nil => rfl
        | cons _ _ => rw [hcs] at hgl_none; simp at hgl_none
      refine ⟨hemp, ?_, fun l' hl' hne => ?_, fun u hu hne => ?_⟩
      · rw [hmv_eq, List.getElem?_set_ne (by omega), hEq,
          List.getElem?_set_self (by simp; omega), Option.getD_some, hw_bv]
      · rw [hmv_eq, List.getElem?_set_ne (by omega), hEq, List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      · rw [hmv_eq] at hu ⊢
        rw [List.getElem?_set_ne (by omega), hEq, List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · right
      have hgl_some : ∃ t, (chains[l.toNat]?.getD []).getLast? = some t ∧
          t = (scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32).toNat := by
        cases hgl : (chains[l.toNat]?.getD []).getLast? with
        | none =>
          rw [hwt_getD, htl_spec, hgl] at htlt; dsimp only at htlt
          have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
        | some t =>
          have ht_mem := List.mem_of_getLast? hgl
          have ht_lt := (hw.2.2.2.1 l.toNat hl t ht_mem).1
          refine ⟨t, rfl, ?_⟩
          rw [hwt_getD, htl_spec, hgl]; dsimp only
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rcases hgl_some with ⟨t, hgl, ht_eq⟩
      refine ⟨t, hgl, by rw [hmv_eq, ht_eq]; exact htlt,
        fun l' hl' => ?_, ?_, fun u hu hnw hnt => ?_⟩
      · rw [hmv_eq, List.getElem?_set_ne (by omega), hEq, List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      · rw [hmv_eq, List.getElem?_set_ne (by omega), hEq, ht_eq,
          List.getElem?_set_self (by simp; omega), Option.getD_some, hw_bv]
      · rw [hmv_eq] at hu ⊢
        rw [List.getElem?_set_ne (by omega), hEq, List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem dk6_watch_fresh1 {chains : List (List Nat)} {l0 cid : Nat}
    (hf1 : 2 * cid + 1 ∉ chains.flatten) :
    2 * cid + 1 ∉ (chains.set l0 (chains[l0]?.getD [] ++ [2 * cid])).flatten := by
  intro hm'
  rcases List.mem_flatten.mp hm' with ⟨c, hc, hmc⟩
  rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
  rw [List.length_set] at hj
  by_cases hjl : j = l0
  · subst hjl
    rw [List.getElem_set_self] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · rw [List.getElem?_eq_getElem (l := chains) (by simpa [List.length_set] using hj),
        Option.getD_some] at h1
      exact hf1 (List.mem_flatten.mpr
        ⟨chains[j]'(by simpa [List.length_set] using hj),
         List.getElem_mem (by simpa [List.length_set] using hj), h1⟩)
    · simp only [List.mem_singleton] at h2; omega
  · rw [List.getElem_set_ne (Ne.symm hjl)] at hmc
    exact hf1 (List.mem_flatten.mpr ⟨chains[j]'hj, List.getElem_mem hj, hmc⟩)

private theorem dk6_watch_bf_eq {sz bf : BitVec 32} {n : Nat}
    (hsz_eq : sz.toNat = n) (hbf : bf = if sz = 2#32 then 0x80000000#32 else 0#32) :
    bf = if n = 2 then 0x80000000#32 else 0#32 := by
  rw [hbf]
  by_cases h2 : sz = 2#32
  · have hn2 : n = 2 := by rw [← hsz_eq, h2]; rfl
    simp [h2, hn2]
  · have hn2 : n ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq (hsz_eq.trans h))
    simp [h2, hn2]

private theorem dk6_watch_bufOk_keep {scr scr1 : List (BitVec 32)} {mv : BitVec 32}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr)
    (hk : WatchKeep scr mv.toNat scr1) :
    FidK6BufOk scr1 ∧ scr1[fkhMaxV]?.getD 0#32 = mv ∧
    scr1[fkhNv]? = scr[fkhNv]? ∧ scr1[fkhNc]? = scr[fkhNc]? ∧
    (∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr1 c = dk6Sz scr c) ∧
    (∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr c, dk6Lit scr1 c k = dk6Lit scr c k) := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1
  rw [hmv_eq] at hmv_lo hfit hnc_le
  have hmv1 : scr1[fkhMaxV]? = scr[fkhMaxV]? :=
    hk.2 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega))
  have hnv1 : scr1[fkhNv]? = scr[fkhNv]? :=
    hk.2 fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega))
  have hnc1 : scr1[fkhNc]? = scr[fkhNc]? :=
    hk.2 fkhNc (by unfold fkhNc; omega) (Or.inl (by unfold fkhNc; omega))
  have hok1 : FidK6BufOk scr1 := by
    refine fidK6BufOk_of_pres hok hk.1 hmv1 hnc1
      (hk.2 fkhAlen (by unfold fkhAlen; omega) (Or.inl (by unfold fkhAlen; omega)))
      (hk.2 fkhAcap (by unfold fkhAcap; omega) (Or.inl (by unfold fkhAcap; omega)))
      (fun c hc => ?_)
    rw [hmv_eq]
    refine ⟨hk.2 _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      by rw [hk.2 _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))],
      by rw [hk.2 _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))],
      hk.2 _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  have hmv1_eq : scr1[fkhMaxV]?.getD 0#32 = mv := by rw [hmv1, hmv_eq]
  refine ⟨hok1, hmv1_eq, hnv1, hnc1, fun c hc => ?_, fun c hc k hk' => ?_⟩
  · dsimp only [dk6Sz, dk6Meta]; rw [hmv1_eq, hmv_eq]
    rw [hk.2 _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  · have hcb := (hok.2.2.2.2.2.2 c hc).1
    rw [hmv_eq] at hcb
    have hsz_d : (scr[4224 + 33 * mv.toNat + c]?.getD 0#32 &&& 0xFFFF#32).toNat =
        dk6Sz scr c := by rw [← hmv_eq]; rfl
    dsimp only [dk6Lit, dk6Off]; rw [hmv1_eq, hmv_eq]
    have hoff_eq : scr1[4224 + 29 * mv.toNat + c]? = scr[4224 + 29 * mv.toNat + c]? :=
      hk.2 _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rw [hoff_eq]
    have hk_cb : k < (scr[4224 + 33 * mv.toNat + c]?.getD 0#32 &&& 0xFFFF#32).toNat := by
      rw [hsz_d]; exact hk'
    have hlt_ar : 4224 + 47 * mv.toNat +
        (scr[4224 + 29 * mv.toNat + c]?.getD 0#32).toNat + k < scr.length := by omega
    exact congrArg (fun o => (o.getD 0#32).toNat) (hk.2 _ hlt_ar (Or.inr (Or.inr (by omega))))

private def WatchJoinInv0 (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr : List (BitVec 32)) (mv cid l0 l1 sz w0 : BitVec 32) : Mem 64 → Prop :=
  fun mj => ∃ scrj : List (BitVec 32),
    WatchKeep scr mv.toNat scrj ∧
    (∀ chains, DefK6WatchesOkWith scr chains →
      (scr[fkhNv]?.getD 0#32).toNat ≤ mv.toNat →
      cid.toNat < (scr[fkhNc]?.getD 0#32).toNat →
      l0.toNat < 2 * (scr[fkhNv]?.getD 0#32).toNat →
      l1.toNat < 2 * (scr[fkhNv]?.getD 0#32).toNat →
      2 ≤ dk6Sz scr cid.toNat → sz.toNat = dk6Sz scr cid.toNat →
      l0.toNat = dk6Lit scr cid.toNat 0 → l1.toNat = dk6Lit scr cid.toNat 1 →
      2 * cid.toNat ∉ chains.flatten → 2 * cid.toNat + 1 ∉ chains.flatten →
      DefK6WatchesOkWith (scrj.set (4224 + 45 * mv.toNat + l0.toNat) w0)
        (chains.set l0.toNat (chains[l0.toNat]?.getD [] ++ [2 * cid.toNat]))) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj

private def WatchJoinInv1 (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr : List (BitVec 32)) (mv cid l0 l1 sz w1 : BitVec 32) : Mem 64 → Prop :=
  fun mj => ∃ scrj : List (BitVec 32),
    WatchKeep scr mv.toNat scrj ∧
    DefK6WatchPost scr cid l0 l1 sz (scrj.set (4224 + 45 * mv.toNat + l1.toNat) w1) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj

private c0_subexpr_slice! watchPrologueSub from kissat_def_kitten_watch_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem watch_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {cid l0 l1 : BitVec 32} {h : FullHdr}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont []}
    (hok : FidK6BufOk scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hnoop : (cid.toNat ≥ 4 * (scr[fkhMaxV]?.getD 0#32).toNat ∨
      l0.toNat ≥ 2 * (scr[fkhMaxV]?.getD 0#32).toNat ∨
      l1.toNat ≥ 2 * (scr[fkhMaxV]?.getD 0#32).toNat) → Q () m)
    (hCont : ∀ (mv : BitVec 32),
      scr[fkhMaxV]?.getD 0#32 = mv →
      256 ≤ mv.toNat → mv.toNat ≤ 8192 →
      cid.toNat < 4 * mv.toNat → l0.toNat < 2 * mv.toNat → l1.toNat < 2 * mv.toNat →
      4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length →
      wp Γ Q X (cont h.scratch_buf (mv <<< 2)
        (4224 + 11 * mv) (4224 + 13 * mv)
        (4224 + 21 * mv) (4224 + 45 * mv)) m) :
    wp Γ Q X (watchPrologueSub hp cid l0 l1 cont) m := by
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  generalize hmv_def : scr[4214]'h4214 = mv
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some, hmv_def]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop :
      (cid.toNat ≥ 4 * mv.toNat ∨ l0.toNat ≥ 2 * mv.toNat ∨ l1.toNat ≥ 2 * mv.toNat) →
      Q () m := by
    rw [← hmv_eq]; exact hnoop
  unfold watchPrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hmc : (mv <<< 2#32).toNat = 4 * mv.toNat := fa1_bv32_shl2 (by omega)
        have hge : ((scr[16856 / 4]) <<< 2#32).toNat ≤ cid.toNat := by assumption
        change ((scr[4214]'h4214) <<< 2#32).toNat ≤ cid.toNat at hge
        rw [hmv_def] at hge
        exact hret_noop (Or.inl (by omega))
    · ftactic =>
        have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
        have hge : ((scr[16856 / 4]) <<< 1#32).toNat ≤ l0.toNat := by assumption
        change ((scr[4214]'h4214) <<< 1#32).toNat ≤ l0.toNat at hge
        rw [hmv_def] at hge
        exact hret_noop (Or.inr (Or.inl (by omega)))
    · ftactic =>
        have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
        have hge : ((scr[16856 / 4]) <<< 1#32).toNat ≤ l1.toNat := by assumption
        change ((scr[4214]'h4214) <<< 1#32).toNat ≤ l1.toNat at hge
        rw [hmv_def] at hge
        exact hret_noop (Or.inr (Or.inr (by omega)))
    · ftactic =>
        have hcid_lt : cid.toNat < 4 * mv.toNat := by
          have hmc : (mv <<< 2#32).toNat = 4 * mv.toNat := fa1_bv32_shl2 (by omega)
          have hnot : ¬ ((scr[16856 / 4]) <<< 2#32).toNat ≤ cid.toNat := by assumption
          change ¬ ((scr[4214]'h4214) <<< 2#32).toNat ≤ cid.toNat at hnot
          rw [hmv_def] at hnot; omega
        have hl0_lt : l0.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ ((scr[16856 / 4]) <<< 1#32).toNat ≤ l0.toNat := by assumption
          change ¬ ((scr[4214]'h4214) <<< 1#32).toNat ≤ l0.toNat at hnot
          rw [hmv_def] at hnot; omega
        have hl1_lt : l1.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ ((scr[16856 / 4]) <<< 1#32).toNat ≤ l1.toNat := by assumption
          change ¬ ((scr[4214]'h4214) <<< 1#32).toNat ≤ l1.toNat at hnot
          rw [hmv_def] at hnot; omega
        dsimp only
        have hc := hCont mv hmv_eq hmv_lo hmv_hi hcid_lt hl0_lt hl1_lt hfit
        rw [← hmv_def] at hc; exact hc

/-- FrameCalc WP soundness proof of `kissat_def_kitten_watch` against `defKittenWatchSpec`. -/
public theorem kissat_def_kitten_watch_wp (Γ : Env) :
    ∀ a m Q X, defKittenWatchSpec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_body a m Q X := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hnc_le : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * (scr[fkhMaxV]?.getD 0#32).toNat :=
    hok.2.2.2.2.1
  have hnoop : (cid.toNat ≥ 4 * (scr[fkhMaxV]?.getD 0#32).toNat ∨
      l0.toNat ≥ 2 * (scr[fkhMaxV]?.getD 0#32).toNat ∨
      l1.toNat ≥ 2 * (scr[fkhMaxV]?.getD 0#32).toNat) → Q () m := fun hbad =>
    hQ scr m rfl (fun _ _ _ => rfl)
      (fun _ _ hnv_le _ _ _ _ _ _ _ _ _ => by
        rcases hbad with h1 | h2 | h3 <;> omega) hm
  unfold Func.wp
  rw [watchPrologueSub_eq]
  refine watch_prologue_wp hok hm hnoop ?_
  intro mv hmv_eq hmv_lo hmv_hi hcid_lt hl0_lt hl1_lt hfit
  have hmc8 : ((mv <<< 2#32) <<< 1#32).toNat = 8 * mv.toNat := by
    rw [fa1_bv32_shl1 (by rw [fa1_bv32_shl2 (by omega)]; omega), fa1_bv32_shl2 (by omega)]
    omega
  let w0 : BitVec 32 := cid <<< (1 : Nat)
  let w1 : BitVec 32 := w0 ||| 1#32
  have hw0_n : w0.toNat = 2 * cid.toNat := by
    dsimp only [w0]; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hw1_n : w1.toNat = 2 * cid.toNat + 1 := by
    have : w1 = (cid <<< 1#32) ||| 1#32 := by rfl
    rw [this]; exact fa1_bv32_shl1_or1 (by omega)
  have hw0_lt : w0.toNat < 8 * mv.toNat := by rw [hw0_n]; omega
  have hw1_lt : w1.toNat < 8 * mv.toNat := by rw [hw1_n]; omega
  have hidx_eq : ∀ (k : Nat) (x : BitVec 32), k ≤ 47 → x.toNat < 8 * mv.toNat →
      (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat :=
    fun k x hk hx => fa1_k6_off_add mv x hmv_hi hk (by omega)
  have hwb0 : (4224#32 + 21#32 * mv + w0).toNat < scr.length := by
    rw [hidx_eq 21 _ (by decide) hw0_lt, hw0_n]; omega
  have hwn0 : (4224#32 + 13#32 * mv + w0).toNat < scr.length := by
    rw [hidx_eq 13 _ (by decide) hw0_lt, hw0_n]; omega
  have hwt0 : (4224#32 + 45#32 * mv + l0).toNat < scr.length := by
    rw [hidx_eq 45 _ (by decide) (by omega)]; omega
  have hwh0 : (4224#32 + 11#32 * mv + l0).toNat < scr.length := by
    rw [hidx_eq 11 _ (by decide) (by omega)]; omega
  exact (by
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
          (fun bf => (bf, ())) (fun bf => bf = if sz = 2#32 then 0x80000000#32 else 0#32)
          (fun _ bf hbf => by
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ pk01 hpk01 _ _ _ pk02 hpk02 _ _
                refine wp_join0 (WatchJoinInv0 h hp R scr mv cid l0 l1 sz w0) ?_ ?_
                · rintro _ m1 ⟨scr1, hk1, hwp1, hm1⟩
                  have hl1_len : scr1.length = scr.length := hk1.1
                  have hwb1 : (4224#32 + 21#32 * mv + w1).toNat < scr1.length := by
                    rw [hl1_len, hidx_eq 21 _ (by decide) hw1_lt, hw1_n]; omega
                  have hwn1 : (4224#32 + 13#32 * mv + w1).toNat < scr1.length := by
                    rw [hl1_len, hidx_eq 13 _ (by decide) hw1_lt, hw1_n]; omega
                  have hwt1 : (4224#32 + 45#32 * mv + l1).toNat < scr1.length := by
                    rw [hl1_len, hidx_eq 45 _ (by decide) (by omega)]; omega
                  have hwh1 : (4224#32 + 11#32 * mv + l1).toNat < scr1.length := by
                    rw [hl1_len, hidx_eq 11 _ (by decide) (by omega)]; omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _
                      refine wp_join0 (WatchJoinInv1 h hp R scr mv cid l0 l1 sz w1) ?_ ?_
                      · rintro _ m2 ⟨scr2, hk2, hwp2, hm2⟩
                        have hl2_len : scr2.length = scr.length := hk2.1
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i pk_f hpk_f _ _
                            change pk_f = scr2.set (4224#32 + 45#32 * mv + l1).toNat w1 at hpk_f
                            have hkf := watchKeep_set 45 hpk_f hmv_hi
                              (Or.inr (Or.inr (Or.inr rfl))) (by omega) (fun _ => hl1_lt) hk2
                            have heq_f : pk_f = scr2.set (4224 + 45 * mv.toNat + l1.toNat) w1 := by
                              rw [hpk_f, hidx_eq 45 l1 (by decide) (by omega)]
                            refine hQ _ _ hkf.1 (fun idx hi hor => ?_) (heq_f ▸ hwp2) (by framecalc)
                            rw [hmv_eq] at hor; exact hkf.2 idx hi hor
                      · intro J1 hJ1
                        change pk1 = scr1.set (4224#32 + 45#32 * mv + l0).toNat w0 at hpk1
                        change pk2 = pk1.set (4224#32 + 21#32 * mv + w1).toNat (l0 ||| bf) at hpk2
                        change pk3 = pk2.set (4224#32 + 13#32 * mv + w1).toNat 0xFFFFFFFF#32 at hpk3
                        generalize hscr1'_def :
                          scr1.set (4224 + 45 * mv.toNat + l0.toNat) w0 = scr1'
                        have hk1' : WatchKeep scr mv.toNat scr1' :=
                          hscr1'_def ▸ watchKeep_set 45
                            (by rw [hidx_eq 45 l0 (by decide) (by omega)]) hmv_hi
                            (Or.inr (Or.inr (Or.inr rfl))) (by omega) (fun _ => hl0_lt) hk1
                        obtain ⟨hok1', hmv1'_eq, hnv1'_eq, hnc1'_eq, hcl1'_sz, hcl1'_lit⟩ :=
                          dk6_watch_bufOk_keep hmv_eq hok hk1'
                        have hpk1_eq : pk1 = scr1' := by
                          rw [hpk1, hidx_eq 45 l0 (by decide) (by omega), hscr1'_def]
                        have hpk3_len : pk3.length = scr.length := by
                          rw [hpk3, hpk2, hpk1_eq, List.length_set, List.length_set, hk1'.1]
                        have hpk3_wt_opt : pk3[4224 + 45 * mv.toNat + l1.toNat]? =
                            scr1'[4224 + 45 * mv.toNat + l1.toNat]? := by
                          rw [hpk3, hpk2, hpk1_eq,
                            hidx_eq 13 w1 (by decide) hw1_lt, hidx_eq 21 w1 (by decide) hw1_lt,
                            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                        have hpk3_wt1 : pk3[(4224 + 45 % 2 ^ 32 * mv.toNat + l1.toNat) % 2 ^ 32]'(by
                            rw [hpk3_len]; omega) =
                            scr1'[4224 + 45 * mv.toNat + l1.toNat]?.getD 0#32 := by
                          have hi_eq : (4224 + 45 % 2 ^ 32 * mv.toNat + l1.toNat) % 2 ^ 32 =
                              4224 + 45 * mv.toNat + l1.toNat := by omega
                          rw [← Option.some_inj, ← List.getElem?_eq_getElem, hi_eq, hpk3_wt_opt,
                            List.getElem?_eq_getElem (by rw [hk1'.1]; omega), Option.getD_some]
                        have hpk3_wt2 : pk3[(4224#32 + 45#32 * mv + l1).toNat]'(by
                            rw [hpk3_len, hidx_eq 45 l1 (by decide) (by omega)]; omega) =
                            scr1'[4224 + 45 * mv.toNat + l1.toNat]?.getD 0#32 := by
                          rw [← Option.some_inj, ← List.getElem?_eq_getElem,
                            hidx_eq 45 l1 (by decide) (by omega), hpk3_wt_opt,
                            List.getElem?_eq_getElem (by rw [hk1'.1]; omega), Option.getD_some]
                        have hmk_post1 : ∀ (pk4 : List (BitVec 32)),
                            WatchKeep scr1' mv.toNat pk4 →
                            ((let t := scr1'[4224 + 45 * mv.toNat + l1.toNat]?.getD 0#32
                              t.toNat ≥ 8 * mv.toNat ∧
                              pk4 = ((scr1'.set (4224 + 21 * mv.toNat + w1.toNat)
                                (l0 ||| bf)).set (4224 + 13 * mv.toNat + w1.toNat)
                                0xFFFFFFFF#32).set (4224 + 11 * mv.toNat + l1.toNat) w1) ∨
                             (let t := scr1'[4224 + 45 * mv.toNat + l1.toNat]?.getD 0#32
                              t.toNat < 8 * mv.toNat ∧
                              pk4 = ((scr1'.set (4224 + 21 * mv.toNat + w1.toNat)
                                (l0 ||| bf)).set (4224 + 13 * mv.toNat + w1.toNat)
                                0xFFFFFFFF#32).set
                                (4224 + 13 * mv.toNat + t.toNat) w1)) →
                            DefK6WatchPost scr cid l0 l1 sz
                              (pk4.set (4224 + 45 * mv.toNat + l1.toNat) w1) := by
                          intro pk4 hkp2 hstep
                          intro chains hw0 hnv_le hcid hl0 hl1 hsz2 hsz_eq hl0_e hl1_e hf0 hf1
                          rw [hmv_eq] at hnv_le
                          have hres := dk6_watch_one_side hmv1'_eq hok1'
                            (hscr1'_def ▸
                              hwp1 chains hw0 hnv_le hcid hl0 hl1 hsz2 hsz_eq hl0_e hl1_e hf0 hf1)
                            (by rw [hnv1'_eq]; exact hnv_le) (by rw [hnv1'_eq]; exact hl1)
                            (by rw [hnc1'_eq, hw1_n]; omega)
                            (by rw [hw1_n]; exact dk6_watch_fresh1 hf1)
                            (by rw [hw1_n, show (2 * cid.toNat + 1) / 2 = cid.toNat by omega,
                              hcl1'_sz _ hcid]; exact hsz2)
                            (by rw [hw1_n, show (2 * cid.toNat + 1) / 2 = cid.toNat by omega,
                              hcl1'_lit _ hcid 1 (by omega)]; exact Or.inr hl1_e)
                            (by rw [hnv1'_eq]; exact hl0)
                            (dk6_watch_bf_eq
                              (by rw [hw1_n, show (2 * cid.toNat + 1) / 2 = cid.toNat by omega,
                                    hcl1'_sz _ hcid]; exact hsz_eq) hbf)
                            (by rw [hw1_n, show (2 * cid.toNat + 1) / 2 = cid.toNat by omega,
                              hcl1'_lit _ hcid 0 (by omega), hcl1'_lit _ hcid 1 (by omega)]
                                exact Or.inr ⟨hl1_e, hl0_e⟩)
                            (fun l' hl' u hu hdiv => by
                              rw [hw1_n, show (2 * cid.toNat + 1) / 2 = cid.toNat by omega]
                                at hdiv ⊢
                              rw [hcl1'_lit _ hcid 0 (by omega), hcl1'_lit _ hcid 1 (by omega)]
                              have hl'_ch : l' < chains.length := by
                                rw [hw0.1, ← hnv1'_eq]; exact hl'
                              have hnot_old : ∀ x, x / 2 = cid.toNat → x ∉ chains.flatten :=
                                fun x hx hm => by
                                  have hcases : x = 2 * cid.toNat ∨ x = 2 * cid.toNat + 1 := by
                                    omega
                                  rcases hcases with rfl | rfl
                                  · exact hf0 hm
                                  · exact hf1 hm
                              by_cases hle : l' = l0.toNat
                              · subst hle; exact Or.inr ⟨hl1_e, hl0_e⟩
                              · rw [List.getElem?_set_ne (Ne.symm hle),
                                  List.getElem?_eq_getElem hl'_ch, Option.getD_some] at hu
                                exact absurd
                                  (List.mem_flatten.mpr
                                    ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, hu⟩)
                                  (hnot_old u hdiv))
                            hkp2 hstep
                          simpa only [dk6WatchChains, hw1_n, ← hscr1'_def] using hres
                        sym =>
                          fsteps
                          · ftactic =>
                              rename_i pk4 hpk4 _ _
                              change pk4 = pk3.set (4224#32 + 11#32 * mv + l1).toNat w1 at hpk4
                              have hk2 : WatchKeep scr mv.toNat pk4 :=
                                watchKeep_set 11 hpk4 hmv_hi (Or.inl rfl) (by omega)
                                  (fun h => absurd h (by decide))
                                  (watchKeep_set 13 hpk3 hmv_hi (Or.inr (Or.inl rfl))
                                    hw1_lt (fun h => absurd h (by decide))
                                    (watchKeep_set 21 hpk2 hmv_hi
                                      (Or.inr (Or.inr (Or.inl rfl))) hw1_lt
                                      (fun h => absurd h (by decide))
                                      (watchKeep_set 45 hpk1 hmv_hi
                                        (Or.inr (Or.inr (Or.inr rfl))) (by omega)
                                        (fun _ => hl0_lt) hk1)))
                              have hkp2 : WatchKeep scr1' mv.toNat pk4 :=
                                ⟨hk2.1.trans hk1'.1.symm, fun idx hi hor =>
                                  (hk2.2 idx (hk1'.1 ▸ hi) hor).trans
                                    (hk1'.2 idx (hk1'.1 ▸ hi) hor).symm⟩
                              have hpk4_eq : pk4 = ((scr1'.set (4224 + 21 * mv.toNat + w1.toNat)
                                  (l0 ||| bf)).set (4224 + 13 * mv.toNat + w1.toNat)
                                  0xFFFFFFFF#32).set (4224 + 11 * mv.toNat + l1.toNat) w1 := by
                                rw [hpk4, hpk3, hpk2, hpk1_eq,
                                  hidx_eq 21 w1 (by decide) hw1_lt,
                                  hidx_eq 13 w1 (by decide) hw1_lt,
                                  hidx_eq 11 l1 (by decide) (by omega)]
                              have hge1 : 8 * mv.toNat ≤
                                  (scr1'[4224 + 45 * mv.toNat + l1.toNat]?.getD 0#32).toNat := by
                                have hge_raw : ((mv <<< 2#32) <<< 1#32).toNat ≤
                                    (pk3[(4224 + 45 % 2 ^ 32 * mv.toNat + l1.toNat) % 2 ^ 32]'(by
                                      rw [hpk3_len]; omega)).toNat := by assumption
                                rw [hmc8, hpk3_wt1] at hge_raw; exact hge_raw
                              exact ⟨pk4, hk2, hmk_post1 pk4 hkp2 (Or.inl ⟨hge1, hpk4_eq⟩),
                                by framecalc⟩
                          · ftactic =>
                              rename_i pk4 hpk4 _ _
                              change pk4 = pk3.set
                                (4224#32 + 13#32 * mv +
                                  pk3[(4224#32 + 45#32 * mv + l1).toNat]).toNat w1 at hpk4
                              have hlt1 :
                                  (scr1'[4224 + 45 * mv.toNat + l1.toNat]?.getD 0#32).toNat <
                                  8 * mv.toNat := by
                                have hlt_raw : ¬ ((mv <<< 2#32) <<< 1#32).toNat ≤
                                    (pk3[(4224 + 45 % 2 ^ 32 * mv.toNat + l1.toNat) % 2 ^ 32]'(by
                                      rw [hpk3_len]; omega)).toNat := by assumption
                                rw [hmc8, hpk3_wt1] at hlt_raw; omega
                              rw [hpk3_wt2] at hpk4
                              have hk2 : WatchKeep scr mv.toNat pk4 :=
                                watchKeep_set 13 hpk4 hmv_hi (Or.inr (Or.inl rfl)) hlt1
                                  (fun h => absurd h (by decide))
                                  (watchKeep_set 13 hpk3 hmv_hi (Or.inr (Or.inl rfl))
                                    hw1_lt (fun h => absurd h (by decide))
                                    (watchKeep_set 21 hpk2 hmv_hi
                                      (Or.inr (Or.inr (Or.inl rfl))) hw1_lt
                                      (fun h => absurd h (by decide))
                                      (watchKeep_set 45 hpk1 hmv_hi
                                        (Or.inr (Or.inr (Or.inr rfl))) (by omega)
                                        (fun _ => hl0_lt) hk1)))
                              have hkp2 : WatchKeep scr1' mv.toNat pk4 :=
                                ⟨hk2.1.trans hk1'.1.symm, fun idx hi hor =>
                                  (hk2.2 idx (hk1'.1 ▸ hi) hor).trans
                                    (hk1'.2 idx (hk1'.1 ▸ hi) hor).symm⟩
                              have hpk4_eq : pk4 = ((scr1'.set (4224 + 21 * mv.toNat + w1.toNat)
                                  (l0 ||| bf)).set (4224 + 13 * mv.toNat + w1.toNat)
                                  0xFFFFFFFF#32).set
                                  (4224 + 13 * mv.toNat +
                                    (scr1'[4224 + 45 * mv.toNat + l1.toNat]?.getD 0#32).toNat)
                                  w1 := by
                                rw [hpk4, hpk3, hpk2, hpk1_eq,
                                  hidx_eq 21 w1 (by decide) hw1_lt,
                                  hidx_eq 13 w1 (by decide) hw1_lt,
                                  hidx_eq 13 _ (by decide) hlt1]
                              exact ⟨pk4, hk2, hmk_post1 pk4 hkp2 (Or.inr ⟨hlt1, hpk4_eq⟩),
                                by framecalc⟩
                · intro J0 hJ0
                  change pk01 = scr.set (4224#32 + 21#32 * mv + w0).toNat (l1 ||| bf) at hpk01
                  change pk02 = pk01.set (4224#32 + 13#32 * mv + w0).toNat 0xFFFFFFFF#32 at hpk02
                  have hpk02_len : pk02.length = scr.length := by
                    rw [hpk02, hpk01, List.length_set, List.length_set]
                  have hpk02_wt_opt : pk02[4224 + 45 * mv.toNat + l0.toNat]? =
                      scr[4224 + 45 * mv.toNat + l0.toNat]? := by
                    rw [hpk02, hpk01, hidx_eq 13 w0 (by decide) hw0_lt,
                      hidx_eq 21 w0 (by decide) hw0_lt,
                      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  have hpk02_wt1 : pk02[(4224 + 45 % 2 ^ 32 * mv.toNat + l0.toNat) % 2 ^ 32]'(by
                      rw [hpk02_len]; omega) =
                      scr[4224 + 45 * mv.toNat + l0.toNat]?.getD 0#32 := by
                    have hi_eq : (4224 + 45 % 2 ^ 32 * mv.toNat + l0.toNat) % 2 ^ 32 =
                        4224 + 45 * mv.toNat + l0.toNat := by omega
                    rw [← Option.some_inj, ← List.getElem?_eq_getElem, hi_eq, hpk02_wt_opt,
                      List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hpk02_wt2 : pk02[(4224#32 + 45#32 * mv + l0).toNat]'(by
                      rw [hpk02_len, hidx_eq 45 l0 (by decide) (by omega)]; omega) =
                      scr[4224 + 45 * mv.toNat + l0.toNat]?.getD 0#32 := by
                    rw [← Option.some_inj, ← List.getElem?_eq_getElem,
                      hidx_eq 45 l0 (by decide) (by omega), hpk02_wt_opt,
                      List.getElem?_eq_getElem (by omega), Option.getD_some]
                  sym =>
                    fsteps
                    · ftactic =>
                        rename_i pk03 hpk03 _ _
                        change pk03 = pk02.set (4224#32 + 11#32 * mv + l0).toNat w0 at hpk03
                        have hk1 : WatchKeep scr mv.toNat pk03 :=
                          watchKeep_set 11 hpk03 hmv_hi (Or.inl rfl) (by omega)
                            (fun h => absurd h (by decide))
                            (watchKeep_set 13 hpk02 hmv_hi (Or.inr (Or.inl rfl)) hw0_lt
                              (fun h => absurd h (by decide))
                              (watchKeep_set 21 hpk01 hmv_hi
                                (Or.inr (Or.inr (Or.inl rfl))) hw0_lt
                                (fun h => absurd h (by decide)) ⟨rfl, fun _ _ _ => rfl⟩))
                        have hge0 : 8 * mv.toNat ≤
                            (scr[4224 + 45 * mv.toNat + l0.toNat]?.getD 0#32).toNat := by
                          have hge_raw : ((mv <<< 2#32) <<< 1#32).toNat ≤
                              (pk02[(4224 + 45 % 2 ^ 32 * mv.toNat + l0.toNat) % 2 ^ 32]'(by
                                rw [hpk02_len]; omega)).toNat := by assumption
                          rw [hmc8, hpk02_wt1] at hge_raw; exact hge_raw
                        have hpk03_eq : pk03 = ((scr.set (4224 + 21 * mv.toNat + w0.toNat)
                            (l1 ||| bf)).set (4224 + 13 * mv.toNat + w0.toNat) 0xFFFFFFFF#32).set
                            (4224 + 11 * mv.toNat + l0.toNat) w0 := by
                          rw [hpk03, hpk02, hpk01,
                            hidx_eq 21 w0 (by decide) hw0_lt,
                            hidx_eq 13 w0 (by decide) hw0_lt,
                            hidx_eq 11 l0 (by decide) (by omega)]
                        refine ⟨pk03, hk1, ?_, by framecalc⟩
                        intro chains hw0 hnv_le hcid hl0 hl1 hsz2 hsz_eq hl0_e hl1_e hf0 hf1
                        have hres := dk6_watch_one_side hmv_eq hok hw0 hnv_le hl0
                          (by rw [hw0_n]; omega) (by rw [hw0_n]; exact hf0)
                          (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]; exact hsz2)
                          (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]
                              exact Or.inl hl0_e)
                          hl1
                          (dk6_watch_bf_eq
                            (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]
                                exact hsz_eq) hbf)
                          (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]
                              exact Or.inl ⟨hl0_e, hl1_e⟩)
                          (fun l' hl' u hu hdiv => by
                            rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega] at hdiv
                            have hl'_ch : l' < chains.length := by rw [hw0.1]; exact hl'
                            rw [List.getElem?_eq_getElem hl'_ch, Option.getD_some] at hu
                            have hm := List.mem_flatten.mpr
                              ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, hu⟩
                            have hcases : u = 2 * cid.toNat ∨ u = 2 * cid.toNat + 1 := by omega
                            rcases hcases with rfl | rfl
                            · exact absurd hm hf0
                            · exact absurd hm hf1)
                          hk1 (Or.inl ⟨hge0, hpk03_eq⟩)
                        simpa only [hw0_n] using hres
                    · ftactic =>
                        rename_i pk03 hpk03 _ _
                        change pk03 = pk02.set
                          (4224#32 + 13#32 * mv +
                            pk02[(4224#32 + 45#32 * mv + l0).toNat]).toNat w0 at hpk03
                        have hlt0 :
                            (scr[4224 + 45 * mv.toNat + l0.toNat]?.getD 0#32).toNat <
                            8 * mv.toNat := by
                          have hlt_raw : ¬ ((mv <<< 2#32) <<< 1#32).toNat ≤
                              (pk02[(4224 + 45 % 2 ^ 32 * mv.toNat + l0.toNat) % 2 ^ 32]'(by
                                rw [hpk02_len]; omega)).toNat := by assumption
                          rw [hmc8, hpk02_wt1] at hlt_raw; omega
                        rw [hpk02_wt2] at hpk03
                        have hk1 : WatchKeep scr mv.toNat pk03 :=
                          watchKeep_set 13 hpk03 hmv_hi (Or.inr (Or.inl rfl)) hlt0
                            (fun h => absurd h (by decide))
                            (watchKeep_set 13 hpk02 hmv_hi (Or.inr (Or.inl rfl)) hw0_lt
                              (fun h => absurd h (by decide))
                              (watchKeep_set 21 hpk01 hmv_hi
                                (Or.inr (Or.inr (Or.inl rfl))) hw0_lt
                                (fun h => absurd h (by decide)) ⟨rfl, fun _ _ _ => rfl⟩))
                        have hpk03_eq : pk03 = ((scr.set (4224 + 21 * mv.toNat + w0.toNat)
                            (l1 ||| bf)).set (4224 + 13 * mv.toNat + w0.toNat) 0xFFFFFFFF#32).set
                            (4224 + 13 * mv.toNat +
                              (scr[4224 + 45 * mv.toNat + l0.toNat]?.getD 0#32).toNat)
                            w0 := by
                          rw [hpk03, hpk02, hpk01,
                            hidx_eq 21 w0 (by decide) hw0_lt,
                            hidx_eq 13 w0 (by decide) hw0_lt,
                            hidx_eq 13 _ (by decide) hlt0]
                        refine ⟨pk03, hk1, ?_, by framecalc⟩
                        intro chains hw0 hnv_le hcid hl0 hl1 hsz2 hsz_eq hl0_e hl1_e hf0 hf1
                        have hres := dk6_watch_one_side hmv_eq hok hw0 hnv_le hl0
                          (by rw [hw0_n]; omega) (by rw [hw0_n]; exact hf0)
                          (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]; exact hsz2)
                          (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]
                              exact Or.inl hl0_e)
                          hl1
                          (dk6_watch_bf_eq
                            (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]
                                exact hsz_eq) hbf)
                          (by rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega]
                              exact Or.inl ⟨hl0_e, hl1_e⟩)
                          (fun l' hl' u hu hdiv => by
                            rw [hw0_n, show (2 * cid.toNat) / 2 = cid.toNat by omega] at hdiv
                            have hl'_ch : l' < chains.length := by rw [hw0.1]; exact hl'
                            rw [List.getElem?_eq_getElem hl'_ch, Option.getD_some] at hu
                            have hm := List.mem_flatten.mpr
                              ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, hu⟩
                            have hcases : u = 2 * cid.toNat ∨ u = 2 * cid.toNat + 1 := by omega
                            rcases hcases with rfl | rfl
                            · exact absurd hm hf0
                            · exact absurd hm hf1)
                          hk1 (Or.inr ⟨hlt0, hpk03_eq⟩)
                        simpa only [hw0_n] using hres)
          (fun Jb hJb => by
            sym =>
              fsteps
              · ftactic =>
                  have heq : sz = 2#32 := by assumption
                  simp [heq]
              · ftactic =>
                  have hne : sz ≠ 2#32 := by assumption
                  simp [hne]))

end LeanQbe.T.Examples.Kissat.Proofs.Definition