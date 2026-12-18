/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.RegBounds
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas

/-!
# FrameCalc WP Proof of `kissat_def_kitten_watch`
(`Proofs.Definition.kissat_def_kitten_watch`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC.Ext
open FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-! ## 0. Pure `Nat` & `BitVec 32` Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem n_mul2_lt {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (d_true rfl)

private theorem n_mul2_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * (a + 1) ≤ 2 * b := n_mul2_le h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) _) h1

private theorem n_mul2_div2 (n : Nat) : (2 * n) / 2 = n :=
  Nat.mul_div_right n (d_true rfl)

private theorem n_mul2_add1_div2 (n : Nat) : (2 * n + 1) / 2 = n := by
  have h := Nat.add_mul_div_left 1 n (d_true rfl : 0 < 2)
  rwa [Nat.add_comm, show 1 / 2 = 0 from rfl, Nat.zero_add] at h

private theorem n_eq_2c_or_2c1 {x c : Nat} (h : x / 2 = c) : x = 2 * c ∨ x = 2 * c + 1 := by
  have hd := (Nat.div_add_mod x 2).symm; rw [h] at hd
  rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;> rw [hm] at hd
  · exact Or.inl (hd.trans (Nat.add_zero _))
  · exact Or.inr hd

private theorem n_lt_2mv_of_nv {x nv mv : Nat} (hx : x < 2 * nv) (hnv : nv ≤ mv) : x < 2 * mv :=
  Nat.lt_of_lt_of_le hx (n_mul2_le hnv)

private theorem n_lt_8mv_lt_u32 {x mv : Nat} (hx : x < 8 * mv) (hmv : mv ≤ 8192) : x < 2 ^ 32 :=
  Nat.lt_trans hx (n_mul_u32 8 hmv rfl)

private theorem n_lt_2mv_lt_2p31 {x mv : Nat} (hx : x < 2 * mv) (hmv : mv ≤ 8192) : x < 2 ^ 31 :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.mul_le_mul_left 2 hmv) (d_true rfl))

private theorem n_not_u32max_lt_8mv {mv : Nat} (hmv : mv ≤ 8192) :
    ¬ (0xFFFFFFFF#32 : BitVec 32).toNat < 8 * mv :=
  Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_left 8 hmv) (d_true rfl))

private theorem scr_len_set_lt {α : Type _} {xs : List α} {i j : Nat} {v : α}
    (h : i < xs.length) : i < (xs.set j v).length := by
  rw [List.length_set]; exact h

private theorem scr_base_add_lt {off x : BitVec 32} {base len : Nat}
    (hoff : off.toNat = base) (hlt : base + x.toNat < len) (hlen : len < 2 ^ 30) :
    (off + x).toNat = base + x.toNat := by
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (n_lt_u32 hlt hlen)]

private theorem scr_addr_eq (pScr : BitVec 64) (idx : BitVec 32) :
    pScr + idx.setWidth 64 * 4#64 = pScr + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hlt : 4 * idx.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left idx.isLt (d_true rfl)) (d_true rfl)
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (d_true rfl)),
    show 4 % 2 ^ 64 = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem watch_off_base (k : Nat) {mv : BitVec 32} (hmv : mv.toNat ≤ 8192)
    (hk : decide (k ≤ 47) = true) :
    (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have hkm : k * mv.toNat ≤ 47 * 8192 := Nat.mul_le_mul (d_true hk) hmv
  have hmul : (BitVec.ofNat 32 k * mv).toNat = k * mv.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (d_true hk) (d_true rfl)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkm (d_true rfl))]
  rw [BitVec.toNat_add, hmul, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hkm 4224) (d_true rfl))]

private theorem watch_or_mask_toNat {other : BitVec 32} (h : other.toNat < 2 ^ 31) :
    ((other ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = other.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or]
  have hlt31 : ∀ j ≥ 31, other.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (d_true rfl) hj))
  by_cases hi : i < 31
  · rw [show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl, Nat.testBit_two_pow,
      decide_eq_false (Nat.ne_of_gt hi),
      show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.or_false, Bool.and_true]
  · rw [show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.testBit_two_pow_sub_one, decide_eq_false hi, Bool.and_false,
      hlt31 i (Nat.le_of_not_lt hi)]

private theorem watch_or0_and_msb {other : BitVec 32} (h : other.toNat < 2 ^ 31) :
    ((other ||| 0#32) &&& 0x80000000#32) = 0#32 := by
  rw [BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, Nat.testBit_and, show (0#32 : BitVec 32).toNat = 0 from rfl,
    Nat.zero_testBit]
  by_cases hi : i < 31
  · rw [show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl, Nat.testBit_two_pow,
      decide_eq_false (Nat.ne_of_gt hi), Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (d_true rfl) (Nat.le_of_not_lt hi))), Bool.false_and]

/-! ## 1. Pure Frame & Watch-Chain Step Lemmas -/

private def WatchKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    (idx < 4224 + 11 * mv ∨
      (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
      4224 + 47 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem watchKeep_trans {s0 s1 s2 : List (BitVec 32)} {mv : Nat}
    (h1 : WatchKeep s0 mv s1) (h2 : WatchKeep s1 mv s2) : WatchKeep s0 mv s2 :=
  ⟨h2.1.trans h1.1, fun idx hi hor => (h2.2 idx (h1.1.symm ▸ hi) hor).trans (h1.2 idx hi hor)⟩

private theorem watchKeep_set_nat {scr0 scra : List (BitVec 32)} {mv : Nat} (k c : Nat)
    {x : Nat} {val : BitVec 32} (hx : x < c * mv)
    (hd : decide ((11 ≤ k ∧ k + c ≤ 29) ∨ (45 ≤ k ∧ k + c ≤ 47)) = true)
    (hk : WatchKeep scr0 mv scra) :
    WatchKeep scr0 mv (scra.set (4224 + k * mv + x) val) := by
  refine ⟨List.length_set.trans hk.1, fun idx hi hor => ?_⟩
  have hne : 4224 + k * mv + x ≠ idx := by
    rcases d_true hd with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rcases hor with h1 | ⟨h2, h3⟩ | h4
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (k_reg_ge_base 11 k (decide_eq_true hlo)))
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base k c 29 hx (decide_eq_true hhi)) h2)
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (k_reg_lt_base k c 47 hx (decide_eq_true (Nat.le_trans hhi (d_true rfl)))) h4)
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h1
        (k_reg_ge_base 11 k (decide_eq_true (Nat.le_trans (d_true rfl) hlo))))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h3 (k_reg_ge_base 45 k (decide_eq_true hlo)))
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base k c 47 hx (decide_eq_true hhi)) h4)
  rw [List.getElem?_set_ne hne]; exact hk.2 idx hi hor

private def WatchSideStep (scr : List (BitVec 32)) (mv : Nat)
    (w l other bf : BitVec 32) (scra : List (BitVec 32)) : Prop :=
  let t := scr[4224 + 45 * mv + l.toNat]?.getD 0#32
  (8 * mv ≤ t.toNat ∧
    scra = ((scr.set (4224 + 21 * mv + w.toNat) (other ||| bf)).set
      (4224 + 13 * mv + w.toNat) 0xFFFFFFFF#32).set
      (4224 + 11 * mv + l.toNat) w) ∨
  (t.toNat < 8 * mv ∧
    scra = ((scr.set (4224 + 21 * mv + w.toNat) (other ||| bf)).set
      (4224 + 13 * mv + w.toNat) 0xFFFFFFFF#32).set
      (4224 + 13 * mv + t.toNat) w)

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
    (hstep : WatchSideStep scr mv.toNat w l other bf scra) :
    DefK6WatchesOkWith (scra.set (4224 + 45 * mv.toNat + l.toNat) w)
      (chains.set l.toNat (chains[l.toNat]?.getD [] ++ [w.toNat])) := by
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1
  rw [hmv_eq] at hmv_hi hfit hnc_le
  have hl_2 : l.toNat < 2 * mv.toNat := n_lt_2mv_of_nv hl hnv_le
  have hw_8 : w.toNat < 8 * mv.toNat := n_2lt8 hw_lt hnc_le
  have hval_spec : ((other ||| bf) &&& 0x80000000#32) ≠ 0#32 →
      dk6Sz scr (w.toNat / 2) = 2 ∧
      ((l.toNat = dk6Lit scr (w.toNat / 2) 0 ∧
        ((other ||| bf) &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w.toNat / 2) 1) ∨
       (l.toNat = dk6Lit scr (w.toNat / 2) 1 ∧
        ((other ||| bf) &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w.toNat / 2) 0)) := by
    intro hne
    have hother_231 : other.toNat < 2 ^ 31 :=
      n_lt_2mv_lt_2p31 (n_lt_2mv_of_nv hother_lt hnv_le) hmv_hi
    by_cases h2 : dk6Sz scr (w.toNat / 2) = 2
    · have hbf2 : bf = 0x80000000#32 := by rw [hbf]; simp [h2]
      rw [hbf2, watch_or_mask_toNat hother_231]; exact ⟨h2, hother⟩
    · have hbf0 : bf = 0#32 := by rw [hbf]; simp [h2]
      rw [hbf0] at hne
      exact absurd (watch_or0_and_msb hother_231) hne
  have hwt_lt : 4224 + 45 * mv.toNat + l.toNat < scr.length := k_reg_lt_len 45 2 hl_2 hfit rfl
  have hwt_getD : scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32 =
      scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hwt_lt]; rfl
  have htl_spec := (hw.2.2.1 l.toNat hl).2
  rw [hmv_eq] at htl_spec
  have hwb_lt : 4224 + 21 * mv.toNat + w.toNat < scr.length := k_reg_lt_len 21 8 hw_8 hfit rfl
  have hwn_lt : 4224 + 13 * mv.toNat + w.toNat < scr.length := k_reg_lt_len 13 8 hw_8 hfit rfl
  have hwh_lt : 4224 + 11 * mv.toNat + l.toNat < scr.length := k_reg_lt_len 11 2 hl_2 hfit rfl
  have hw_bv : BitVec.ofNat 32 w.toNat = w :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])
  have hkf := watchKeep_set_nat (val := w) 45 2 hl_2 rfl hk
  refine dk6_watch_step_ok hok hw (by rw [hmv_eq]; exact hnv_le) hl hw_lt hw_fresh hsz2 hl_in
    hval_spec hpair hkf.1 (fun idx hi hor => hkf.2 idx hi (hmv_eq ▸ hor)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hmv_eq, List.getElem?_set_ne (k_reg_ne_hi 21 8 45 hw_8 rfl)]
    rcases hstep with ⟨_, hEq⟩ | ⟨htlt, hEq⟩
    · rw [hEq, List.getElem?_set_ne (k_reg_ne_lo 11 2 21 hl_2 rfl),
        List.getElem?_set_ne (k_reg_ne_lo 13 8 21 hw_8 rfl),
        List.getElem?_set_self hwb_lt, Option.getD_some]
    · rw [hEq, List.getElem?_set_ne (k_reg_ne_lo 13 8 21 htlt rfl),
        List.getElem?_set_ne (k_reg_ne_lo 13 8 21 hw_8 rfl),
        List.getElem?_set_self hwb_lt, Option.getD_some]
  · intro u hu hne
    rw [hmv_eq] at hu ⊢
    rw [List.getElem?_set_ne (k_reg_ne_hi 21 8 45 hu rfl)]
    rcases hstep with ⟨_, hEq⟩ | ⟨htlt, hEq⟩
    · rw [hEq, List.getElem?_set_ne (k_reg_ne_lo 11 2 21 hl_2 rfl),
        List.getElem?_set_ne (k_reg_ne_lo 13 8 21 hw_8 rfl),
        List.getElem?_set_ne (k_reg_same_ne hne.symm)]
    · rw [hEq, List.getElem?_set_ne (k_reg_ne_lo 13 8 21 htlt rfl),
        List.getElem?_set_ne (k_reg_ne_lo 13 8 21 hw_8 rfl),
        List.getElem?_set_ne (k_reg_same_ne hne.symm)]
  · rw [hmv_eq, List.getElem?_set_ne (k_reg_ne_hi 13 8 45 hw_8 rfl)]
    rcases hstep with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq, List.getElem?_set_ne (k_reg_ne_lo 11 2 13 hl_2 rfl),
        List.getElem?_set_self (scr_len_set_lt hwn_lt), Option.getD_some]
    · have ht_ne_w : (scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32).toNat ≠ w.toNat := by
        intro heq
        rw [hwt_getD, htl_spec] at heq
        cases hgl : (chains[l.toNat]?.getD []).getLast? with
        | none =>
          rw [hgl] at heq; dsimp only at heq
          exact n_not_u32max_lt_8mv hmv_hi (heq ▸ hw_8)
        | some t =>
          rw [hgl] at heq; dsimp only at heq
          have hl_ch : l.toNat < chains.length := by rw [hw.1]; exact hl
          have ht_mem : t ∈ chains[l.toNat]?.getD [] := List.mem_of_getLast? hgl
          have ht_lt : t < 2 * (scr[fkhNc]?.getD 0#32).toNat := (hw.2.2.2.1 l.toNat hl t ht_mem).1
          have ht_eq : t = w.toNat := by
            rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (n_lt_8mv_lt_u32 (n_2lt8 ht_lt hnc_le) hmv_hi)] at heq
            exact heq
          rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at ht_mem
          exact hw_fresh (List.mem_flatten.mpr ⟨chains[l.toNat]'hl_ch, List.getElem_mem hl_ch,
            ht_eq ▸ ht_mem⟩)
      rw [hEq, List.getElem?_set_ne (k_reg_same_ne ht_ne_w),
        List.getElem?_set_self (scr_len_set_lt hwn_lt), Option.getD_some]
  · rw [hmv_eq, List.getElem?_set_self (hk.1.symm ▸ hwt_lt), Option.getD_some, hw_bv]
  · intro l' hl' hne
    rw [hmv_eq, List.getElem?_set_ne (k_reg_same_ne hne.symm)]
    rcases hstep with ⟨_, hEq⟩ | ⟨htlt, hEq⟩
    · rw [hEq, List.getElem?_set_ne (k_reg_ne_lo 11 2 45 hl_2 rfl),
        List.getElem?_set_ne (k_reg_ne_lo 13 8 45 hw_8 rfl),
        List.getElem?_set_ne (k_reg_ne_lo 21 8 45 hw_8 rfl)]
    · rw [hEq, List.getElem?_set_ne (k_reg_ne_lo 13 8 45 htlt rfl),
        List.getElem?_set_ne (k_reg_ne_lo 13 8 45 hw_8 rfl),
        List.getElem?_set_ne (k_reg_ne_lo 21 8 45 hw_8 rfl)]
  · rcases hstep with ⟨htge, hEq⟩ | ⟨htlt, hEq⟩
    · left
      have hgl_none : (chains[l.toNat]?.getD []).getLast? = none := by
        cases hgl : (chains[l.toNat]?.getD []).getLast? with
        | none => rfl
        | some t =>
          have ht_mem := List.mem_of_getLast? hgl
          have ht_lt := (hw.2.2.2.1 l.toNat hl t ht_mem).1
          have ht_8 : t < 8 * mv.toNat := n_2lt8 ht_lt hnc_le
          rw [hwt_getD, htl_spec, hgl] at htge; dsimp only at htge
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_lt_8mv_lt_u32 ht_8 hmv_hi)] at htge
          exact absurd htge (Nat.not_le_of_lt ht_8)
      have hemp : chains[l.toNat]?.getD [] = [] := by
        cases hcs : chains[l.toNat]?.getD [] with
        | nil => rfl
        | cons _ _ => rw [hcs] at hgl_none; simp at hgl_none
      refine ⟨hemp, ?_, fun l' hl' hne => ?_, fun u hu hne => ?_⟩
      · rw [hmv_eq, List.getElem?_set_ne (k_reg_ne_hi 11 2 45 hl_2 rfl), hEq,
          List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt hwh_lt)), Option.getD_some, hw_bv]
      · have hl'_2 := n_lt_2mv_of_nv hl' hnv_le
        rw [hmv_eq, List.getElem?_set_ne (k_reg_ne_hi 11 2 45 hl'_2 rfl), hEq,
          List.getElem?_set_ne (k_reg_same_ne hne.symm),
          List.getElem?_set_ne (k_reg_ne_hi 11 2 13 hl'_2 rfl),
          List.getElem?_set_ne (k_reg_ne_hi 11 2 21 hl'_2 rfl)]
      · rw [hmv_eq] at hu ⊢
        rw [List.getElem?_set_ne (k_reg_ne_hi 13 8 45 hu rfl), hEq,
          List.getElem?_set_ne (k_reg_ne_lo 11 2 13 hl_2 rfl),
          List.getElem?_set_ne (k_reg_same_ne hne.symm),
          List.getElem?_set_ne (k_reg_ne_hi 13 8 21 hu rfl)]
    · right
      have hgl_some : ∃ t, (chains[l.toNat]?.getD []).getLast? = some t ∧
          t = (scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32).toNat := by
        cases hgl : (chains[l.toNat]?.getD []).getLast? with
        | none =>
          rw [hwt_getD, htl_spec, hgl] at htlt; dsimp only at htlt
          exact absurd htlt (n_not_u32max_lt_8mv hmv_hi)
        | some t =>
          have ht_mem := List.mem_of_getLast? hgl
          have ht_lt := (hw.2.2.2.1 l.toNat hl t ht_mem).1
          refine ⟨t, rfl, ?_⟩
          rw [hwt_getD, htl_spec, hgl]; dsimp only
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (n_lt_8mv_lt_u32 (n_2lt8 ht_lt hnc_le) hmv_hi)]
      rcases hgl_some with ⟨t, hgl, ht_eq⟩
      refine ⟨t, hgl, by rw [hmv_eq, ht_eq]; exact htlt,
        fun l' hl' => ?_, ?_, fun u hu hnw hnt => ?_⟩
      · have hl'_2 := n_lt_2mv_of_nv hl' hnv_le
        rw [hmv_eq, List.getElem?_set_ne (k_reg_ne_hi 11 2 45 hl'_2 rfl), hEq,
          List.getElem?_set_ne (k_reg_ne_hi 11 2 13 hl'_2 rfl),
          List.getElem?_set_ne (k_reg_ne_hi 11 2 13 hl'_2 rfl),
          List.getElem?_set_ne (k_reg_ne_hi 11 2 21 hl'_2 rfl)]
      · rw [hmv_eq, List.getElem?_set_ne (k_reg_ne_hi 13 8 45 (ht_eq ▸ htlt) rfl), hEq, ht_eq,
          List.getElem?_set_self
            (scr_len_set_lt (scr_len_set_lt (k_reg_lt_len 13 8 htlt hfit rfl))),
          Option.getD_some, hw_bv]
      · rw [hmv_eq] at hu ⊢
        rw [List.getElem?_set_ne (k_reg_ne_hi 13 8 45 hu rfl), hEq,
          List.getElem?_set_ne (k_reg_same_ne (ht_eq ▸ hnt.symm)),
          List.getElem?_set_ne (k_reg_same_ne hnw.symm),
          List.getElem?_set_ne (k_reg_ne_hi 13 8 21 hu rfl)]

private theorem dk6_watch_fresh1 {chains : List (List Nat)} {l0 cid : Nat}
    (hf1 : 2 * cid + 1 ∉ chains.flatten) :
    2 * cid + 1 ∉ (chains.set l0 (chains[l0]?.getD [] ++ [2 * cid])).flatten := by
  intro hm'
  rcases List.mem_flatten.mp hm' with ⟨c, hc, hmc⟩
  rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
  have hjc : j < chains.length := List.length_set ▸ hj
  by_cases hjl : j = l0
  · subst hjl
    rw [List.getElem_set_self] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · rw [List.getElem?_eq_getElem (l := chains) hjc, Option.getD_some] at h1
      exact hf1 (List.mem_flatten.mpr ⟨chains[j]'hjc, List.getElem_mem hjc, h1⟩)
    · exact Nat.succ_ne_self (2 * cid) (List.mem_singleton.mp h2)
  · rw [List.getElem_set_ne (Ne.symm hjl)] at hmc
    exact hf1 (List.mem_flatten.mpr ⟨chains[j]'hjc, List.getElem_mem hjc, hmc⟩)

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
  have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1
  rw [hmv_eq] at hfit hnc_le
  have hhdr : ∀ i, decide (i < 4224) = true → scr1[i]? = scr[i]? := fun i hi =>
    hk.2 i (k_hdr_lt hfit hi) (Or.inl (k_hdr_lt_kbase (d_true hi)))
  have hcl : ∀ (k c : Nat), c < (scr[fkhNc]?.getD 0#32).toNat →
      decide (29 ≤ k) = true → decide (k + 4 ≤ 45) = true →
      scr1[4224 + k * mv.toNat + c]? = scr[4224 + k * mv.toNat + c]? := fun k c hc h1 h2 =>
    have hc4 : c < 4 * mv.toNat := Nat.lt_of_lt_of_le hc hnc_le
    hk.2 _ (k_reg_lt_len k 4 hc4 hfit (decide_eq_true (Nat.le_trans (d_true h2) (d_true rfl))))
      (Or.inr (Or.inl ⟨k_reg_ge_base 29 k h1, k_reg_lt_base k 4 45 hc4 h2⟩))
  have hmv1 : scr1[fkhMaxV]? = scr[fkhMaxV]? := hhdr fkhMaxV rfl
  have hnv1 : scr1[fkhNv]? = scr[fkhNv]? := hhdr fkhNv rfl
  have hnc1 : scr1[fkhNc]? = scr[fkhNc]? := hhdr fkhNc rfl
  have hok1 : FidK6BufOk scr1 := by
    refine fidK6BufOk_of_pres hok hk.1 hmv1 hnc1 (hhdr fkhAlen rfl) (hhdr fkhAcap rfl)
      fun c hc => ?_
    rw [hmv_eq]
    exact ⟨hcl 29 c hc rfl rfl,
      by rw [hcl 33 c hc rfl rfl], by rw [hcl 33 c hc rfl rfl], hcl 37 c hc rfl rfl⟩
  have hmv1_eq : scr1[fkhMaxV]?.getD 0#32 = mv := by rw [hmv1, hmv_eq]
  refine ⟨hok1, hmv1_eq, hnv1, hnc1, fun c hc => ?_, fun c hc k hk' => ?_⟩
  · dsimp only [dk6Sz, dk6Meta]; rw [hmv1_eq, hmv_eq, hcl 33 c hc rfl rfl]
  · have hcb := (hok.2.2.2.2.2.2 c hc).1
    rw [hmv_eq] at hcb
    have hsz_d : (scr[4224 + 33 * mv.toNat + c]?.getD 0#32 &&& 0xFFFF#32).toNat =
        dk6Sz scr c := by rw [← hmv_eq]; rfl
    dsimp only [dk6Lit, dk6Off]; rw [hmv1_eq, hmv_eq, hcl 29 c hc rfl rfl]
    have hlt_ar := k_ar2_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hsz_d ▸ hk') _) hcb) hfit
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (hk.2 _ hlt_ar (Or.inr (Or.inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))

/-! ## 2. Direct `FC.Head` Scratch-Array WP Helpers -/

private theorem sep_arr_front {P A R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ A ⋆ R) m) :
    (A ⋆ (P ⋆ R)) m := by rw [sep_comm (p := P) (q := A), sep_assoc] at h; exact h

private theorem sep_arr_back {P A R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (P ⋆ R)) m) :
    (P ⋆ A ⋆ R) m := by rw [← sep_assoc, sep_comm (p := A) (q := P)] at h; exact h

private theorem scr_jnz_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.toNat ≤ a.toNat → wp Γ Q X e₁ m) (hf : a.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (Arg.var a, Arg.var b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem scr_off_ptr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {a b : BitVec 32} {n : Nat} {k : Tup Val [i64] → Expr Val Cont rs}
    (hn : (a + b).toNat = n) (hk : wp Γ Q X (k (pScr + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var a, Arg.var b, ())) fun p0 =>
      .let_ (Op.mk (.zext 32 64) (Arg.var p0.fst, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var p2.fst, ())) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl <|
    head_wp_zext (va := a + b) rfl (d_true rfl) <|
    head_wp_mul (va := (a + b).setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := pScr) (vb := (a + b).setWidth 64 * 4#64) rfl rfl <| by
      rw [scr_addr_eq, hn]; exact hk

private theorem scr_off_store_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {pScr : BitVec 64} {scr : List (BitVec 32)} {a b v : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var a, Arg.var b, ())) fun p0 =>
      .let_ (Op.mk (.zext 32 64) (Arg.var p0.fst, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var p2.fst, ())) fun p =>
      .store (t := i32) (Arg.var v) (Arg.var p.fst) k) m :=
  scr_off_ptr_wp hn <|
    wp_store_array (t := i32) (d_true rfl) rfl hlt (sep_arr_front hm) fun m' hm' =>
      hk m' (sep_arr_back hm')

private theorem wp_ld_hdr_scr {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {A R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ A ⋆ R) m) (hk : wp Γ Q X (k h.scratch_buf) m) :
    wp Γ Q X (.load i64 (.var (hp + 920#64)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsplit : h.toBytes =
      h.toBytes.take 920 ++ ((h.toBytes.drop 920).take 8 ++ h.toBytes.drop 928) := by
    rw [show h.toBytes.drop 928 = (h.toBytes.drop 920).drop 8 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have hl1 : (h.toBytes.take 920).length = 920 := List.length_take_of_le (hblen.symm ▸ d_true rfl)
  have hl2 : ((h.toBytes.drop 920).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop, hblen]; decide)
  have hl3 : (h.toBytes.drop 928).length = 224 := by rw [List.length_drop, hblen]
  have hsp : Eq (h.At hp) =
      (Eq ((Int.toBytes 8 h.scratch_buf.toInt).At (hp + 920#64)) ⋆
        (Eq ((h.toBytes.take 920).At hp) ⋆ Eq ((h.toBytes.drop 928).At (hp + 928#64)))) := by
    change Eq (h.toBytes.At hp) = _
    conv => lhs; rw [hsplit]
    rw [Mem.At_append_sep _ _ hp (by rw [List.length_append, hl1, hl2, hl3]; decide)]
    rw [Mem.At_append_sep _ _ _ (by rw [hl2, hl3]; decide)]
    rw [hl1, hl2, FullHdr.slice_scratch_buf h, BitVec.add_assoc,
      show (920#64 : BitVec 64) + 8#64 = 928#64 from rfl,
      ← sep_assoc, sep_comm (p := Eq ((h.toBytes.take 920).At hp)), sep_assoc]
  rw [sep_assoc, hsp, sep_assoc] at hm
  exact head_wp_load rfl (loadVal_cell64 hm) hk

private theorem watch_side_wp {Γ : Env} {Q : Post []} {X : XPost} {P R : Mem 64 → Prop}
    {pScr : BitVec 64} {scr : List (BitVec 32)}
    {mv mc o_whead o_wnext o_wblit o_wtail bf w l other : BitVec 32}
    {k : Expr Val Cont []} {m : Mem 64}
    (hmv_hi : mv.toNat ≤ 8192) (hfit : 4224 + 47 * mv.toNat ≤ scr.length)
    (hlen_lt : scr.length < 2 ^ 30) (hmc : mc.toNat = 4 * mv.toNat)
    (ho11 : o_whead.toNat = 4224 + 11 * mv.toNat)
    (ho13 : o_wnext.toNat = 4224 + 13 * mv.toNat)
    (ho21 : o_wblit.toNat = 4224 + 21 * mv.toNat)
    (ho45 : o_wtail.toNat = 4224 + 45 * mv.toNat)
    (hw : w.toNat < 8 * mv.toNat) (hl : l.toNat < 2 * mv.toNat)
    (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ (scra : List (BitVec 32)) (m' : Mem 64),
      WatchKeep scr mv.toNat scra →
      WatchSideStep scr mv.toNat w l other bf scra →
      (P ⋆ array (t := i32) pScr (scra.set (4224 + 45 * mv.toNat + l.toNat) w) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i32) (Arg.var o_wblit, Arg.var w, ())) fun p0 =>
       .let_ (Op.mk (.zext 32 64) (Arg.var p0.fst, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var p2.fst, ())) fun p_wb =>
       .let_ (Op.mk (.or i32) (Arg.var other, Arg.var bf, ())) fun p_v =>
       .store (t := i32) (Arg.var p_v.fst) (Arg.var p_wb.fst)
         (.let_ (Op.mk (.add i32) (Arg.var o_wnext, Arg.var w, ())) fun q0 =>
          .let_ (Op.mk (.zext 32 64) (Arg.var q0.fst, ())) fun q1 =>
          .let_ (Op.mk (.mul i64) (Arg.var q1.fst, Arg.imm 4, ())) fun q2 =>
          .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var q2.fst, ())) fun p_wn =>
          .store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var p_wn.fst)
            (.let_ (Op.mk (.add i32) (Arg.var o_wtail, Arg.var l, ())) fun r0 =>
             .let_ (Op.mk (.zext 32 64) (Arg.var r0.fst, ())) fun r1 =>
             .let_ (Op.mk (.mul i64) (Arg.var r1.fst, Arg.imm 4, ())) fun r2 =>
             .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var r2.fst, ())) fun p_wt =>
             .load i32 (Arg.var p_wt.fst) fun t =>
             .group (fun _ : Tup Cont [[]] =>
               Blocks.cons (fun _ =>
                 .let_ (Op.mk (.add i32) (Arg.var o_wtail, Arg.var l, ())) fun s0 =>
                 .let_ (Op.mk (.zext 32 64) (Arg.var s0.fst, ())) fun s1 =>
                 .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 4, ())) fun s2 =>
                 .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var s2.fst, ())) fun p_wt2 =>
                 .store (t := i32) (Arg.var w) (Arg.var p_wt2.fst) k) Blocks.nil)
               fun Js =>
               .let_ (Op.mk (.shl i32) (Arg.var mc, Arg.imm 1, ())) fun p_mc2 =>
               .let_ (Op.mk (.cmp .uge i32 .bool rfl) (Arg.var t, Arg.var p_mc2.fst, ()))
                 fun p_c =>
               .jnz (Arg.var p_c.fst)
                 (.let_ (Op.mk (.add i32) (Arg.var o_whead, Arg.var l, ())) fun u0 =>
                  .let_ (Op.mk (.zext 32 64) (Arg.var u0.fst, ())) fun u1 =>
                  .let_ (Op.mk (.mul i64) (Arg.var u1.fst, Arg.imm 4, ())) fun u2 =>
                  .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var u2.fst, ())) fun p_wh =>
                  .store (t := i32) (Arg.var w) (Arg.var p_wh.fst) (.jump Js.fst ()))
                 (.let_ (Op.mk (.add i32) (Arg.var o_wnext, Arg.var t, ())) fun v0 =>
                  .let_ (Op.mk (.zext 32 64) (Arg.var v0.fst, ())) fun v1 =>
                  .let_ (Op.mk (.mul i64) (Arg.var v1.fst, Arg.imm 4, ())) fun v2 =>
                  .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var v2.fst, ())) fun p_wnt =>
                  .store (t := i32) (Arg.var w) (Arg.var p_wnt.fst) (.jump Js.fst ()))))) m := by
  have hwb_lt : 4224 + 21 * mv.toNat + w.toNat < scr.length := k_reg_lt_len0 21 8 hw hfit rfl
  have hwn_lt : 4224 + 13 * mv.toNat + w.toNat < scr.length := k_reg_lt_len0 13 8 hw hfit rfl
  have hwt_lt : 4224 + 45 * mv.toNat + l.toNat < scr.length := k_reg_lt_len0 45 2 hl hfit rfl
  have hwh_lt : 4224 + 11 * mv.toNat + l.toNat < scr.length := k_reg_lt_len0 11 2 hl hfit rfl
  have hwb_n := scr_base_add_lt ho21 hwb_lt hlen_lt
  have hwn_n := scr_base_add_lt ho13 hwn_lt hlen_lt
  have hwt_n := scr_base_add_lt ho45 hwt_lt hlen_lt
  have hwh_n := scr_base_add_lt ho11 hwh_lt hlen_lt
  refine scr_off_ptr_wp hwb_n <| head_wp_or (va := other) (vb := bf) rfl rfl <|
    wp_store_array (t := i32) (d_true rfl) rfl hwb_lt (sep_arr_front hm) fun _ hm1 =>
    scr_off_ptr_wp hwn_n <|
    wp_store_array (t := i32) (d_true rfl) rfl (scr_len_set_lt hwn_lt) hm1 fun _ hm2 => ?_
  let s2 := (scr.set (4224 + 21 * mv.toNat + w.toNat) (other ||| bf)).set
    (4224 + 13 * mv.toNat + w.toNat) 0xFFFFFFFF#32
  have hm2 : (array (t := i32) pScr s2 ⋆ (P ⋆ R)) _ := hm2
  have hm2' := sep_arr_back hm2
  have hs2_len : s2.length = scr.length := List.length_set.trans List.length_set
  have hk2 : WatchKeep scr mv.toNat s2 :=
    watchKeep_set_nat 13 8 hw rfl (watchKeep_set_nat 21 8 hw rfl ⟨rfl, fun _ _ _ => rfl⟩)
  have ht_eq : s2[4224 + 45 * mv.toNat + l.toNat]'(hs2_len.symm ▸ hwt_lt) =
      scr[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32 := by
    have hgd : s2[4224 + 45 * mv.toNat + l.toNat]'(hs2_len.symm ▸ hwt_lt) =
        s2[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (hs2_len.symm ▸ hwt_lt), Option.getD_some]
    rw [hgd]
    change (((scr.set (4224 + 21 * mv.toNat + w.toNat) (other ||| bf)).set
      (4224 + 13 * mv.toNat + w.toNat) 0xFFFFFFFF#32)[4224 + 45 * mv.toNat + l.toNat]?.getD 0#32)
      = _
    rw [List.getElem?_set_ne (k_reg_ne_lo 13 8 45 hw rfl),
      List.getElem?_set_ne (k_reg_ne_lo 21 8 45 hw rfl)]
  refine scr_off_ptr_wp hwt_n <|
    wp_load_array (t := i32) (d_true rfl) rfl (hs2_len.symm ▸ hwt_lt) hm2 ?_
  refine wp_join_group (fun _ mj => ∃ scra,
      WatchKeep scr mv.toNat scra ∧ WatchSideStep scr mv.toNat w l other bf scra ∧
      (P ⋆ array (t := i32) pScr scra ⋆ R) mj)
    (fun _ _ mj ⟨scra, hka, hst, hmj⟩ => by
      rw [Blocks.get_here]
      exact scr_off_store_wp hwt_n (hka.1.symm ▸ hwt_lt) hmj fun m' hm' => hk scra m' hka hst hm')
    fun J hJ => ?_
  refine head_wp_shl_imm (va := mc) (c := 1) rfl rfl ?_
  have hmc2 : (mc <<< (1 : Nat)).toNat = 8 * mv.toNat := by
    change (mc <<< 1#32).toNat = 8 * mv.toNat
    rw [fa1_bv32_shl1 (by rw [hmc, ← Nat.mul_assoc]; exact n_mul_u32 8 hmv_hi rfl),
      hmc, ← Nat.mul_assoc]
  refine scr_jnz_uge (fun hge => ?_) (fun hlt => ?_)
  · rw [hmc2, ht_eq] at hge
    exact scr_off_store_wp hwh_n (hs2_len.symm ▸ hwh_lt) hm2' fun m3 hm3 =>
      head_wp_jump rfl rfl (hJ () m3 ⟨_, watchKeep_set_nat 11 2 hl rfl hk2, Or.inl ⟨hge, rfl⟩, hm3⟩)
  · rw [hmc2] at hlt
    have hwnt_lt : 4224 + 13 * mv.toNat +
        (s2[4224 + 45 * mv.toNat + l.toNat]'(hs2_len.symm ▸ hwt_lt)).toNat < scr.length :=
      k_reg_lt_len0 13 8 hlt hfit rfl
    exact scr_off_store_wp (scr_base_add_lt ho13 hwnt_lt hlen_lt)
      (scr_len_set_lt (scr_len_set_lt hwnt_lt)) hm2' fun m3 hm3 =>
      head_wp_jump rfl rfl (hJ () m3 ⟨_, watchKeep_set_nat 13 8 hlt rfl hk2,
        Or.inr ⟨by rw [← ht_eq]; exact hlt, by rw [ht_eq]⟩, hm3⟩)

/-! ## 3. Main WP Proof -/

/-- FrameCalc WP soundness proof of `kissat_def_kitten_watch` against `defKittenWatchSpec`. -/
public theorem kissat_def_kitten_watch_wp (Γ : Env) :
    ∀ a m Q X, defKittenWatchSpec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_body a m Q X := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hlen_lt := fidK6BufOk_len_lt hok
  have hnc_le := hok.2.2.2.2.1
  have h4214 : 4214 < scr.length := k_hdr_lt hfit rfl
  generalize hmv_def : scr[4214]'h4214 = mv
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some, hmv_def]
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le
  have hnoop : (4 * mv.toNat ≤ cid.toNat ∨ 2 * mv.toNat ≤ l0.toNat ∨ 2 * mv.toNat ≤ l1.toNat) →
      Q () m := fun hbad =>
    hQ scr m rfl (fun _ _ _ => rfl)
      (fun _ _ hnv_le hcid hl0 hl1 _ _ _ _ _ _ => by
        rw [hmv_eq] at hnv_le
        rcases hbad with h1 | h2 | h3
        · exact absurd (Nat.lt_of_lt_of_le hcid hnc_le) (Nat.not_lt.mpr h1)
        · exact absurd (n_lt_2mv_of_nv hl0 hnv_le) (Nat.not_lt.mpr h2)
        · exact absurd (n_lt_2mv_of_nv hl1 hnv_le) (Nat.not_lt.mpr h3)) hm
  have hmc : (mv <<< (2 : Nat)).toNat = 4 * mv.toNat := fa1_bv32_shl2 (n_mul_u32 4 hmv_hi rfl)
  have hm2 : (mv <<< (1 : Nat)).toNat = 2 * mv.toNat := fa1_bv32_shl1 (n_mul_u32 2 hmv_hi rfl)
  refine func_wp_eq rfl ?_
  refine head_wp_add (va := hp) (vb := 920#64) rfl rfl <| wp_ld_hdr_scr hm <|
    head_wp_zext (va := 4214#32) rfl (d_true rfl) <|
    head_wp_mul (va := (4214#32 : BitVec 32).setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.scratch_buf) (vb := (4214#32 : BitVec 32).setWidth 64 * 4#64) rfl rfl ?_
  rw [scr_addr_eq, show (4214#32 : BitVec 32).toNat = 4214 from rfl]
  refine wp_load_array (t := i32) (d_true rfl) rfl h4214 (sep_arr_front hm) ?_
  rw [hmv_def]
  refine head_wp_shl_imm (va := mv) (c := 2) rfl rfl <|
    head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
      (fun hlt => absurd (of_decide_eq_true hlt) (Nat.not_lt.mpr hmv_lo)) fun _ =>
    head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
      (fun hgt => absurd (of_decide_eq_true hgt) (Nat.not_lt.mpr hmv_hi)) fun _ =>
    scr_jnz_uge (fun hge => head_wp_ret rfl (hnoop (Or.inl (hmc ▸ hge)))) fun hcid_lt =>
    head_wp_shl_imm (va := mv) (c := 1) rfl rfl <|
    scr_jnz_uge (fun hge => head_wp_ret rfl (hnoop (Or.inr (Or.inl (hm2 ▸ hge))))) fun hl0_lt =>
    head_wp_shl_imm (va := mv) (c := 1) rfl rfl <|
    scr_jnz_uge (fun hge => head_wp_ret rfl (hnoop (Or.inr (Or.inr (hm2 ▸ hge))))) fun hl1_lt => ?_
  rw [hmc] at hcid_lt; rw [hm2] at hl0_lt hl1_lt
  refine head_wp_mul (va := 11#32) (vb := mv) rfl rfl <|
    head_wp_add (va := 4224#32) (vb := 11#32 * mv) rfl rfl <|
    head_wp_mul (va := 13#32) (vb := mv) rfl rfl <|
    head_wp_add (va := 4224#32) (vb := 13#32 * mv) rfl rfl <|
    head_wp_mul (va := 21#32) (vb := mv) rfl rfl <|
    head_wp_add (va := 4224#32) (vb := 21#32 * mv) rfl rfl <|
    head_wp_mul (va := 45#32) (vb := mv) rfl rfl <|
    head_wp_add (va := 4224#32) (vb := 45#32 * mv) rfl rfl ?_
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun bf => (bf, ()))
    (fun bf => bf = if sz = 2#32 then 0x80000000#32 else 0#32)
    (fun _ bf hbf => ?_)
    (fun _ hJb => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun heq => head_wp_jump rfl rfl
        (hJb 0x80000000#32 (by rw [show sz = 2#32 from beq_iff_eq.mp heq]; rfl)))
      (fun hne => head_wp_jump rfl rfl
        (hJb 0#32 (by simp [show sz ≠ 2#32 from beq_eq_false_iff_ne.mp hne]))))
  rw [Blocks.get_here]
  refine head_wp_shl_imm (va := cid) (c := 1) rfl rfl <|
    head_wp_or (va := cid <<< (1 : Nat)) (vb := 1#32) rfl rfl ?_
  have h2cid_lt : 2 * cid.toNat < 8 * mv.toNat := by
    rw [show 8 * mv.toNat = 2 * (4 * mv.toNat) by rw [← Nat.mul_assoc]]
    exact n_mul2_lt hcid_lt
  have h2cid1_lt : 2 * cid.toNat + 1 < 8 * mv.toNat := by
    rw [show 8 * mv.toNat = 2 * (4 * mv.toNat) by rw [← Nat.mul_assoc]]
    exact n_mul2_add1_lt hcid_lt
  have hw0_n : (cid <<< (1 : Nat)).toNat = 2 * cid.toNat :=
    fa1_bv32_shl1 (n_lt_8mv_lt_u32 h2cid_lt hmv_hi)
  have hw1_n : ((cid <<< (1 : Nat)) ||| 1#32).toNat = 2 * cid.toNat + 1 :=
    fa1_bv32_shl1_or1 (n_lt_8mv_lt_u32 h2cid1_lt hmv_hi)
  have hw0_lt : (cid <<< (1 : Nat)).toNat < 8 * mv.toNat := hw0_n ▸ h2cid_lt
  have hw1_lt : ((cid <<< (1 : Nat)) ||| 1#32).toNat < 8 * mv.toNat := hw1_n ▸ h2cid1_lt
  have hfit0 : 4224 + 47 * mv.toNat ≤ scr.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  have ho11 := watch_off_base 11 hmv_hi rfl
  have ho13 := watch_off_base 13 hmv_hi rfl
  have ho21 := watch_off_base 21 hmv_hi rfl
  have ho45 := watch_off_base 45 hmv_hi rfl
  refine watch_side_wp hmv_hi hfit0 hlen_lt hmc ho11 ho13 ho21 ho45 hw0_lt hl0_lt hm
    fun scra1 _ hka1 hst1 hm1 => ?_
  let scr1 := scra1.set (4224 + 45 * mv.toNat + l0.toNat) (cid <<< (1 : Nat))
  have hk1 : WatchKeep scr mv.toNat scr1 := watchKeep_set_nat 45 2 hl0_lt rfl hka1
  obtain ⟨hok1, hmv1_eq, hnv1_eq, hnc1_eq, hcl1_sz, hcl1_lit⟩ :=
    dk6_watch_bufOk_keep hmv_eq hok hk1
  refine watch_side_wp hmv_hi (hk1.1.symm ▸ hfit0) (hk1.1.symm ▸ hlen_lt)
    hmc ho11 ho13 ho21 ho45 hw1_lt hl1_lt hm1 fun scra2 m2 hka2 hst2 hm2 => ?_
  let scr2 := scra2.set (4224 + 45 * mv.toNat + l1.toNat) ((cid <<< (1 : Nat)) ||| 1#32)
  have hk2 : WatchKeep scr mv.toNat scr2 :=
    watchKeep_trans hk1 (watchKeep_set_nat 45 2 hl1_lt rfl hka2)
  refine head_wp_ret rfl (hQ scr2 m2 hk2.1 (fun idx hi hor => hk2.2 idx hi (hmv_eq ▸ hor)) ?_ hm2)
  intro chains hw0 hnv_le hcid hl0 hl1 hsz2 hsz_eq hl0_e hl1_e hf0 hf1
  rw [hmv_eq] at hnv_le
  have hnot_old : ∀ x, x / 2 = cid.toNat → x ∉ chains.flatten := fun x hx hm' =>
    (n_eq_2c_or_2c1 hx).elim (fun h0 => hf0 (h0 ▸ hm')) (fun h1 => hf1 (h1 ▸ hm'))
  have hres1 := dk6_watch_one_side hmv_eq hok hw0 hnv_le hl0
    (hw0_n ▸ n_mul2_lt hcid) (hw0_n ▸ hf0)
    (by rw [hw0_n, n_mul2_div2]; exact hsz2)
    (by rw [hw0_n, n_mul2_div2]; exact Or.inl hl0_e)
    hl1 (dk6_watch_bf_eq (by rw [hw0_n, n_mul2_div2]; exact hsz_eq) hbf)
    (by rw [hw0_n, n_mul2_div2]; exact Or.inl ⟨hl0_e, hl1_e⟩)
    (fun l' hl' u hu hdiv => by
      rw [hw0_n, n_mul2_div2] at hdiv
      have hl'_ch : l' < chains.length := hw0.1.symm ▸ hl'
      rw [List.getElem?_eq_getElem hl'_ch, Option.getD_some] at hu
      exact absurd (List.mem_flatten.mpr ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, hu⟩)
        (hnot_old u hdiv))
    hka1 hst1
  have hres1' : DefK6WatchesOkWith scr1
      (chains.set l0.toNat (chains[l0.toNat]?.getD [] ++ [2 * cid.toNat])) := by
    simpa only [hw0_n] using hres1
  have hres2 := dk6_watch_one_side hmv1_eq hok1 hres1'
    (by rw [hnv1_eq]; exact hnv_le) (by rw [hnv1_eq]; exact hl1)
    (by rw [hnc1_eq, hw1_n]; exact n_mul2_add1_lt hcid)
    (by rw [hw1_n]; exact dk6_watch_fresh1 hf1)
    (by rw [hw1_n, n_mul2_add1_div2, hcl1_sz _ hcid]; exact hsz2)
    (by rw [hw1_n, n_mul2_add1_div2, hcl1_lit _ hcid 1 (Nat.lt_of_lt_of_le (d_true rfl) hsz2)]
        exact Or.inr hl1_e)
    (by rw [hnv1_eq]; exact hl0)
    (dk6_watch_bf_eq (by rw [hw1_n, n_mul2_add1_div2, hcl1_sz _ hcid]; exact hsz_eq) hbf)
    (by rw [hw1_n, n_mul2_add1_div2,
          hcl1_lit _ hcid 0 (Nat.lt_of_lt_of_le (d_true rfl) hsz2),
          hcl1_lit _ hcid 1 (Nat.lt_of_lt_of_le (d_true rfl) hsz2)]
        exact Or.inr ⟨hl1_e, hl0_e⟩)
    (fun l' hl' u hu hdiv => by
      rw [hw1_n, n_mul2_add1_div2] at hdiv ⊢
      rw [hcl1_lit _ hcid 0 (Nat.lt_of_lt_of_le (d_true rfl) hsz2),
        hcl1_lit _ hcid 1 (Nat.lt_of_lt_of_le (d_true rfl) hsz2)]
      have hl'_ch : l' < chains.length := by rw [hw0.1, ← hnv1_eq]; exact hl'
      by_cases hle : l' = l0.toNat
      · subst hle; exact Or.inr ⟨hl1_e, hl0_e⟩
      · rw [List.getElem?_set_ne (Ne.symm hle), List.getElem?_eq_getElem hl'_ch,
          Option.getD_some] at hu
        exact absurd (List.mem_flatten.mpr ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, hu⟩)
          (hnot_old u hdiv))
    hka2 hst2
  simpa only [dk6WatchChains, hw1_n] using hres2

end LeanQbe.T.Examples.Kissat.Proofs.Definition
