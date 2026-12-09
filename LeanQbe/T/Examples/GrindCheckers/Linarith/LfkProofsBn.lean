/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsI128
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.Linarith.LfkProofsBn`: `LcnfC0BigNum` Helper WP Proofs for `LFK1`

Proves:
- Multi-limb slot & flat-workspace split/unsplit helpers (`split_bn_work`, `unsplit_bn_work`,
  `eq_of_cmpResult64_zero`, `limbsVal_pos_of_trimLenLoop_ne_zero`, `limbSlot_splice`)
- `lfk_bn_add_acc_wp`
- `lfk_accum_hyp_bn_wp`
- `lfk_check_eq_bn_wp`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure Multi-Limb, Slot & Pointer Helpers -/

export Common (addr_mul8 addr_mul8_add)

private theorem bv64_shr_toNat (x y : BitVec 64) :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  change (x >>> y.toNat).toNat = x.toNat / 2 ^ y.toNat
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact decide_eq_true_eq.mp h

private theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

private theorem lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.not_le.mp (decide_eq_false_iff_not.mp h)

private theorem bv64_mul_toNat (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem bv64_add_nat_toNat (b : BitVec 64) {n k : Nat}
    (hb : b.toNat = n) (hk : k < 2 ^ 64) (hsum : n + k < 2 ^ 64) :
    (b + BitVec.ofNat 64 k).toNat = n + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hsum]

private theorem bn_work_lt_2p58 {nv cap : Nat} (hnv : nv ≤ 0x100000) (hcap : cap ≤ 1026) :
    2 * (nv * cap) + 2 * nv + 2 + 2 * cap < 2 ^ 58 := by
  have h1 : nv * cap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnv hcap
  have h2 : 2 * (nv * cap) + 2 * nv + 2 + 2 * cap ≤
      2 * (0x100000 * 1026) + 2 * 0x100000 + 2 + 2 * 1026 :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 h1)
      (Nat.mul_le_mul_left 2 hnv)) 2) (Nat.mul_le_mul_left 2 hcap)
  exact Nat.lt_of_le_of_lt h2 (by decide)

public theorem eq_of_cmpResult64_zero {x y : Nat} (h : cmpResult64 x y = 0#64) : x = y := by
  unfold cmpResult64 at h
  rcases Nat.lt_trichotomy x y with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte] at h; exact absurd h (by decide)
  · rfl
  · have hn : ¬ x < y := Nat.not_lt_of_gt hgt
    simp only [hn, hgt, ↓reduceIte] at h; exact absurd h (by decide)

private theorem limbsVal_append (xs ys : List (BitVec 64)) :
    limbsVal (xs ++ ys) = limbsVal xs + 2 ^ (64 * xs.length) * limbsVal ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
      limbsVal, Nat.zero_add]
  | cons x rest ih =>
    simp only [List.cons_append, limbsVal, ih, List.length_cons]
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (64 * rest.length) 64, Nat.pow_add]
    rw [hpow, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

public theorem limbsVal_pos_of_trimLenLoop_ne_zero (xs : List (BitVec 64)) :
    ∀ n, n ≤ xs.length → trimLenLoop xs n ≠ 0 → 0 < limbsVal (xs.take n)
  | 0, _, hne => absurd rfl hne
  | k + 1, hle, hne => by
    unfold trimLenLoop at hne
    have hk : k < xs.length := hle
    have hkle : k ≤ xs.length := Nat.le_of_lt hk
    rw [List.take_succ_eq_append_getElem hk, limbsVal_append]
    have hget : xs[k]! = xs[k]'hk := getElem!_pos xs k hk
    by_cases hz : xs[k]! == 0#64
    · simp only [hz, ↓reduceIte] at hne
      have ih := limbsVal_pos_of_trimLenLoop_ne_zero xs k hkle hne
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
    · have hne0 : xs[k]'hk ≠ 0#64 := by
        intro heq; apply hz; rw [hget, heq]; rfl
      have hpos : 0 < (xs[k]'hk).toNat :=
        Nat.pos_of_ne_zero (fun h0 => hne0 (BitVec.eq_of_toNat_eq h0))
      have hpow : 0 < 2 ^ (64 * (xs.take k).length) := Nat.two_pow_pos _
      have h1 : limbsVal [xs[k]'hk] = (xs[k]'hk).toNat := by
        simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
      rw [h1]
      exact Nat.lt_of_lt_of_le (Nat.mul_pos hpow hpos) (Nat.le_add_left _ _)

public theorem limbSlot_splice (arr : List (BitVec 64)) (v accCap : Nat)
    (slot' : List (BitVec 64)) (hslot : slot'.length = accCap)
    (hlen : (v + 1) * accCap ≤ arr.length) (u : Nat) :
    limbSlot (arr.take (v * accCap) ++ slot' ++ arr.drop ((v + 1) * accCap)) u accCap =
      if u = v then slot' else limbSlot arr u accCap := by
  have hsucc : (v + 1) * accCap = v * accCap + accCap := Nat.succ_mul v accCap
  have hv_le : v * accCap ≤ arr.length :=
    Nat.le_trans (Nat.mul_le_mul_right accCap (Nat.le_succ v)) hlen
  have htk : (arr.take (v * accCap)).length = v * accCap := List.length_take_of_le hv_le
  have hlen1 : (arr.take (v * accCap) ++ slot').length = (v + 1) * accCap := by
    rw [List.length_append, htk, hslot, ← hsucc]
  unfold limbSlot
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, List.append_assoc]
    have hd : (arr.take (u * accCap) ++ (slot' ++ arr.drop ((u + 1) * accCap))).drop
        (arr.take (u * accCap)).length = slot' ++ arr.drop ((u + 1) * accCap) := List.drop_left
    rw [htk] at hd
    rw [hd]
    have ht : (slot' ++ arr.drop ((u + 1) * accCap)).take slot'.length = slot' := List.take_left
    rwa [hslot] at ht
  · simp only [huv, ↓reduceIte]
    by_cases hlt : u < v
    · have hle : (u + 1) * accCap ≤ v * accCap := Nat.mul_le_mul_right accCap hlt
      have hus : (u + 1) * accCap = u * accCap + accCap := Nat.succ_mul u accCap
      have hule : u * accCap ≤ (arr.take (v * accCap)).length := by
        rw [htk]; exact Nat.mul_le_mul_right accCap (Nat.le_of_lt hlt)
      have hacc_le : accCap ≤ ((arr.take (v * accCap)).drop (u * accCap)).length := by
        rw [List.length_drop, htk]
        exact Nat.le_sub_of_add_le (Nat.add_comm _ accCap ▸ hus ▸ hle)
      have hmin : min accCap (v * accCap - u * accCap) = accCap :=
        Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm _ accCap ▸ hus ▸ hle))
      rw [List.append_assoc, List.drop_append_of_le_length hule,
        List.take_append_of_le_length hacc_le, List.drop_take, List.take_take, hmin]
    · have hge : v + 1 ≤ u := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm huv)
      have hge' : (v + 1) * accCap ≤ u * accCap := Nat.mul_le_mul_right accCap hge
      rw [List.drop_append, hlen1, List.drop_eq_nil_of_le (hlen1 ▸ hge'), List.nil_append,
        List.drop_drop, Nat.add_sub_cancel' hge']

private theorem array64_split_drop (p : BitVec 64) (ws : List (BitVec 64)) (off len : Nat)
    (hle : off + len ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 (p + BitVec.ofNat 64 (8 * off)) (ws.drop off) =
      (array64 (p + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (off + len))) (ws.drop (off + len))) := by
  have hdrop_len : len ≤ (ws.drop off).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm off len ▸ hle)
  have hdrop_fit : 8 * (ws.drop off).length ≤ 2 ^ 64 := by
    rw [List.length_drop]; exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.sub_le _ _)) hfit
  have hs := array64_split (p + BitVec.ofNat 64 (8 * off)) (ws.drop off) len hdrop_len hdrop_fit
  have haddr : p + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len) =
      p + BitVec.ofNat 64 (8 * (off + len)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.mul_add]
  rwa [List.drop_drop, haddr] at hs

/-- Split flat `work` array into the 9 disjoint slices used by `lfk_accum_bn`. -/
public theorem split_bn_work (workPtr : BitVec 64) (wws : List (BitVec 64))
    (nVars accCap : Nat) (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wws.length)
    (hfit : 8 * wws.length ≤ 2 ^ 64) :
    let nvCap := nVars * accCap
    let s0 := wws.take nvCap
    let s1 := (wws.drop nvCap).take nvCap
    let s2 := (wws.drop (2 * nvCap)).take nVars
    let s3 := (wws.drop (2 * nvCap + nVars)).take nVars
    let s4 := (wws.drop (2 * nvCap + 2 * nVars)).take 1
    let s5 := (wws.drop (2 * nvCap + 2 * nVars + 1)).take 1
    let s6 := (wws.drop (2 * nvCap + 2 * nVars + 2)).take accCap
    let s7 := (wws.drop (2 * nvCap + 2 * nVars + 2 + accCap)).take accCap
    let s8 := wws.drop (2 * nvCap + 2 * nVars + 2 + 2 * accCap)
    array64 workPtr wws =
      (array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) s5 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) s7 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))) s8) := by
  dsimp only
  let nvCap := nVars * accCap
  have hb7 : 2 * nvCap + 2 * nVars + 2 + accCap + accCap ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul]; exact hneed
  have hb6 : 2 * nvCap + 2 * nVars + 2 + accCap ≤ wws.length :=
    Nat.le_trans (Nat.le_add_right _ accCap) hb7
  have hb5 : 2 * nvCap + 2 * nVars + 1 + 1 ≤ wws.length :=
    Nat.le_trans (Nat.le_add_right _ accCap) hb6
  have hb4 : 2 * nvCap + 2 * nVars + 1 ≤ wws.length :=
    Nat.le_trans (Nat.le_add_right _ 1) hb5
  have hb3 : 2 * nvCap + nVars + nVars ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul]
    exact Nat.le_trans (Nat.le_add_right _ 1) hb4
  have hb2 : 2 * nvCap + nVars ≤ wws.length :=
    Nat.le_trans (Nat.le_add_right _ nVars) hb3
  have hb1 : nvCap + nvCap ≤ wws.length := by
    rw [← Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right _ nVars) hb2
  have hb0 : nvCap ≤ wws.length := Nat.le_trans (Nat.le_add_right _ nvCap) hb1
  have h0 := array64_split workPtr wws nvCap hb0 hfit
  have h1 := array64_split_drop workPtr wws nvCap nvCap hb1 hfit
  have h2 := array64_split_drop workPtr wws (2 * nvCap) nVars hb2 hfit
  have h3 := array64_split_drop workPtr wws (2 * nvCap + nVars) nVars hb3 hfit
  have h4 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars) 1 hb4 hfit
  have h5 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars + 1) 1 hb5 hfit
  have h6 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars + 2) accCap hb6 hfit
  have h7 := array64_split_drop workPtr wws (2 * nvCap + 2 * nVars + 2 + accCap) accCap hb7 hfit
  rw [Nat.two_mul nvCap |>.symm] at h1
  rw [Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars] at h3
  rw [Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1] at h5
  rw [Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul accCap] at h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [sep_assoc]
  rfl

private theorem drop_append_take_eq {α : Type} (pre mid post : List α) (k m : Nat)
    (hk : pre.length = k) (hm : mid.length = m) :
    ((pre ++ (mid ++ post)).drop k).take m = mid := by
  rw [← hk, List.drop_left, ← hm, List.take_left]

/-- Reassemble the 9 disjoint `work` slices back into `array64 workPtr wws'`. -/
public theorem unsplit_bn_work (workPtr : BitVec 64)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 : List (BitVec 64)) (nVars accCap : Nat)
    (h0 : s0.length = nVars * accCap) (h1 : s1.length = nVars * accCap)
    (h2 : s2.length = nVars) (h3 : s3.length = nVars)
    (h4 : s4.length = 1) (h5 : s5.length = 1)
    (h6 : s6.length = accCap) (h7 : s7.length = accCap)
    (hfit : 8 * (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + s8.length) ≤ 2 ^ 64) :
    let wws' := s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8
    let nvCap := nVars * accCap
    (array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) s5 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) s7 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))) s8) =
      array64 workPtr wws' := by
  dsimp only
  let wws' := s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8
  let nvCap := nVars * accCap
  have hlen : wws'.length = s0.length + s1.length + s2.length + s3.length + s4.length +
      s5.length + s6.length + s7.length + s8.length := by
    simp only [wws', List.length_append]
  have hlen_norm : wws'.length = 2 * nvCap + 2 * nVars + 2 + 2 * accCap + s8.length := by
    rw [hlen, h0, h1, h2, h3, h4, h5, h6, h7]
    rw [← Nat.two_mul nvCap, Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars,
      Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1,
      Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul accCap]
  have hneed : 2 * nvCap + 2 * nVars + 2 + 2 * accCap ≤ wws'.length := by
    rw [hlen_norm]; exact Nat.le_add_right _ _
  have hsp := split_bn_work workPtr wws' nVars accCap hneed (hlen ▸ hfit)
  dsimp only at hsp
  have ht0 : wws'.take nvCap = s0 := by
    simp only [wws', List.append_assoc]; dsimp only [nvCap]; rw [← h0]; exact List.take_left
  have ht1 : (wws'.drop nvCap).take nvCap = s1 := by
    have ha : wws' = s0 ++ (s1 ++ (s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8)) := by
      simp only [wws', List.append_assoc]
    rw [ha]; exact drop_append_take_eq _ _ _ _ _ h0 h1
  have ht2 : (wws'.drop (2 * nvCap)).take nVars = s2 := by
    have hl : (s0 ++ s1).length = 2 * nvCap := by rw [List.length_append, h0, h1, ← Nat.two_mul]
    have ha : wws' = (s0 ++ s1) ++ (s2 ++ (s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8)) := by
      simp only [wws', List.append_assoc]
    rw [ha]; exact drop_append_take_eq _ _ _ _ _ hl h2
  have ht3 : (wws'.drop (2 * nvCap + nVars)).take nVars = s3 := by
    have hl : (s0 ++ s1 ++ s2).length = 2 * nvCap + nVars := by
      rw [List.length_append, List.length_append, h0, h1, h2, ← Nat.two_mul]
    have ha : wws' = (s0 ++ s1 ++ s2) ++ (s3 ++ (s4 ++ s5 ++ s6 ++ s7 ++ s8)) := by
      simp only [wws', List.append_assoc]
    rw [ha]; exact drop_append_take_eq _ _ _ _ _ hl h3
  have ht4 : (wws'.drop (2 * nvCap + 2 * nVars)).take 1 = s4 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3).length = 2 * nvCap + 2 * nVars := by
      rw [List.length_append, List.length_append, List.length_append, h0, h1, h2, h3,
        ← Nat.two_mul nvCap, Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars]
    have ha : wws' = (s0 ++ s1 ++ s2 ++ s3) ++ (s4 ++ (s5 ++ s6 ++ s7 ++ s8)) := by
      simp only [wws', List.append_assoc]
    rw [ha]; exact drop_append_take_eq _ _ _ _ _ hl h4
  have ht5 : (wws'.drop (2 * nvCap + 2 * nVars + 1)).take 1 = s5 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 2 * nvCap + 2 * nVars + 1 := by
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        h0, h1, h2, h3, h4, ← Nat.two_mul nvCap, Nat.add_assoc (2 * nvCap) nVars nVars,
        ← Nat.two_mul nVars]
    have ha : wws' = (s0 ++ s1 ++ s2 ++ s3 ++ s4) ++ (s5 ++ (s6 ++ s7 ++ s8)) := by
      simp only [wws', List.append_assoc]
    rw [ha]; exact drop_append_take_eq _ _ _ _ _ hl h5
  have ht6 : (wws'.drop (2 * nvCap + 2 * nVars + 2)).take accCap = s6 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = 2 * nvCap + 2 * nVars + 2 := by
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_append, h0, h1, h2, h3, h4, h5, ← Nat.two_mul nvCap,
        Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars,
        Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1]
    have ha : wws' = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) ++ (s6 ++ (s7 ++ s8)) := by
      simp only [wws', List.append_assoc]
    rw [ha]; exact drop_append_take_eq _ _ _ _ _ hl h6
  have ht7 : (wws'.drop (2 * nvCap + 2 * nVars + 2 + accCap)).take accCap = s7 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length =
        2 * nvCap + 2 * nVars + 2 + accCap := by
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_append, List.length_append, h0, h1, h2, h3, h4, h5, h6, ← Nat.two_mul nvCap,
        Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars,
        Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1]
    have ha : wws' = (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) ++ (s7 ++ s8) := by
      simp only [wws', List.append_assoc]
    rw [ha]; exact drop_append_take_eq _ _ _ _ _ hl h7
  have ht8 : wws'.drop (2 * nvCap + 2 * nVars + 2 + 2 * accCap) = s8 := by
    have hl : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7).length =
        2 * nvCap + 2 * nVars + 2 + 2 * accCap := by
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_append, List.length_append, List.length_append, h0, h1, h2, h3, h4, h5, h6, h7,
        ← Nat.two_mul nvCap, Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars,
        Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1,
        Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul accCap]
    rw [← hl]; exact List.drop_left
  rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8] at hsp
  exact hsp.symm

/-! ## 2. `lfk_bn_add_acc_wp` -/

/-- `lfk_bn_add_acc` satisfies `lfkBnAddAccSpec`. -/
public theorem lfk_bn_add_acc_wp (Γ : Env)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, lfkBnAddAccSpec xs m Q X → Func.wp Γ lfk_bn_add_acc_body xs m Q X := by
  rintro ⟨accPtr, accLen, accCap, prodPtr, prodLen, sumPtr, ⟨⟩⟩ mem Q X
    ⟨accWs, prodWs, sumWs, R, hm, haccl, hsuml, hlenLe, hplenLe, hplenFit, hcapFit, hQ⟩
  unfold Func.wp lfk_bn_add_acc_body
  wp_unfold
  refine wp_join_group (ts := [i64]) (fun mv m' => m' = mem ∧
      mv.1.toNat = max accLen.toNat prodLen.toNat) ?_ ?_
  · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩
    subst m1; dsimp only [Blocks.get_here] at hmv ⊢; wp_unfold
    refine ⟨fun _ => hQ 18446744073709551615#64 accWs sumWs mem rfl rfl hm
        (fun h => absurd rfl h), fun hfit => ?_⟩
    have hmax58 : max accLen.toNat prodLen.toNat < 2 ^ 58 :=
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt hlenLe hcapFit, hplenFit⟩
    have hmv1 : (mv + 1).toNat = mv.toNat + 1 :=
      bv64_add1_toNat mv (Nat.lt_trans (Nat.succ_lt_succ (hmv ▸ hmax58)) (by decide))
    have hm1_le : max accLen.toNat prodLen.toNat + 1 ≤ accCap.toNat := by
      have h1 := le_of_ult_false hfit
      rwa [hmv1, hmv] at h1
    refine ⟨fun r m2 => ∃ sumWs',
        sumWs'.length = sumWs.length ∧
        r.1 = BitVec.ofNat 64 (limbLenNat (limbsVal (accWs.take accLen.toNat) +
          limbsVal (prodWs.take prodLen.toNat))) ∧
        limbLenNat (limbsVal (accWs.take accLen.toNat) +
          limbsVal (prodWs.take prodLen.toNat)) ≤ sumWs.length ∧
        limbsVal (sumWs'.take (limbLenNat (limbsVal (accWs.take accLen.toNat) +
          limbsVal (prodWs.take prodLen.toNat)))) =
          limbsVal (accWs.take accLen.toNat) + limbsVal (prodWs.take prodLen.toNat) ∧
        (array64 accPtr accWs ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sumWs' ⋆ R) m2,
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · exact hAdd _ mem _ X ⟨accWs, prodWs, sumWs, R,
        by dsimp only [Arg.val]; exact haccl.symm ▸ hlenLe,
        by dsimp only [Arg.val]; exact hplenLe,
        by dsimp only [Arg.val]; exact hsuml.symm ▸ hm1_le,
        by
          dsimp only [Arg.val]
          exact Nat.lt_trans (Nat.succ_lt_succ hmax58) (by decide : 2 ^ 58 + 1 < 2 ^ 64),
        hm,
        fun sumWs' m2 hsl htn hval hm2 => ⟨sumWs', hsl, rfl, htn, hval, hm2⟩⟩
    · rintro ⟨nl, ⟨⟩⟩ m2 ⟨sumWs', hsl', rfl, htn, hval, hm2⟩
      let tn := limbLenNat (limbsVal (accWs.take accLen.toNat) +
        limbsVal (prodWs.take prodLen.toNat))
      have htn_cap : tn ≤ accCap.toNat := hsuml ▸ htn
      have htn_64 : tn < 2 ^ 64 :=
        Nat.lt_of_le_of_lt htn_cap (Nat.lt_trans hcapFit (by decide : 2 ^ 58 < 2 ^ 64))
      have htn_eq : (BitVec.ofNat 64 tn).toNat = tn := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htn_64]
      refine ⟨fun _ m3 => (array64 accPtr (sumWs'.take tn ++ accWs.drop tn) ⋆
          array64 prodPtr prodWs ⋆ array64 sumPtr sumWs' ⋆ R) m3,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · have hm2_c : (array64 accPtr accWs ⋆ array64 sumPtr sumWs' ⋆
            (array64 prodPtr prodWs ⋆ R)) m2 := by
          have hm' := hm2
          rw [sep_assoc (array64 accPtr accWs),
            sep_comm (array64 prodPtr prodWs) (array64 sumPtr sumWs'),
            ← sep_assoc (array64 accPtr accWs),
            sep_assoc (array64 accPtr accWs ⋆ array64 sumPtr sumWs')] at hm'
          exact hm'
        exact hCopy _ m2 _ X ⟨accWs, sumWs', _,
          by dsimp only [Arg.val]; rw [htn_eq, haccl]; exact htn_cap,
          by dsimp only [Arg.val]; rw [htn_eq, hsl', hsuml]; exact htn_cap,
          hm2_c, fun m3 hm3 => by
            dsimp only [Arg.val] at hm3 ⊢
            change (array64 accPtr (sumWs'.take (BitVec.ofNat 64 tn).toNat ++
                accWs.drop (BitVec.ofNat 64 tn).toNat) ⋆ array64 sumPtr sumWs' ⋆
              (array64 prodPtr prodWs ⋆ R)) m3 at hm3
            rw [htn_eq] at hm3
            rw [← sep_assoc (array64 accPtr _ ⋆ array64 sumPtr sumWs'),
              sep_assoc (array64 accPtr _),
              sep_comm (array64 sumPtr sumWs') (array64 prodPtr prodWs),
              ← sep_assoc (array64 accPtr _)] at hm3
            exact hm3⟩
      · rintro ⟨⟩ m3 hm3
        wp_unfold
        let accWs' := sumWs'.take tn ++ accWs.drop tn
        have hsl_tn : tn ≤ sumWs'.length := hsl' ▸ htn
        have htk : accWs'.take tn = sumWs'.take tn := by
          have hl : (sumWs'.take tn).length = tn := List.length_take_of_le hsl_tn
          have h1 : (sumWs'.take tn ++ accWs.drop tn).take (sumWs'.take tn).length =
              sumWs'.take tn := List.take_left
          rwa [hl] at h1
        have hlen' : accWs'.length = accWs.length := by
          have htn_acc : tn ≤ accWs.length := haccl.symm ▸ htn_cap
          rw [List.length_append, List.length_take_of_le hsl_tn, List.length_drop,
            Nat.add_sub_cancel' htn_acc]
        refine hQ (BitVec.ofNat 64 tn) accWs' sumWs' m3 hlen' hsl' hm3
          fun _ => ⟨htn_eq.symm ▸ htn_cap, by rw [htn_eq, htk, hval]⟩
  · intro Jm hJm
    wp_unfold
    exact ⟨fun hgt => hJm (accLen, ()) mem ⟨rfl, by
        dsimp only
        have hlt : prodLen.toNat < accLen.toNat := lt_of_ult_true hgt
        exact (Nat.max_eq_left (Nat.le_of_lt hlt)).symm⟩,
      fun hle => hJm (prodLen, ()) mem ⟨rfl, by
        dsimp only
        have hge : accLen.toNat ≤ prodLen.toNat := le_of_ult_false hle
        exact (Nat.max_eq_right hge).symm⟩⟩

private theorem sep4_23 {A B C RF : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ RF) m) : (A ⋆ C ⋆ (B ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep4_23_out {A B C RF : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ RF)) m) : (A ⋆ B ⋆ C ⋆ RF) m := sep_cast h (by ac_rfl)

private theorem sep6_side_in {T S D L P Sm RF : Mem 64 → Prop} {m : Mem 64}
    (h : (((T ⋆ S) ⋆ D) ⋆ L ⋆ P ⋆ Sm ⋆ RF) m) :
    (S ⋆ P ⋆ Sm ⋆ (T ⋆ D ⋆ L ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep6_side_out {T S D L P Sm RF : Mem 64 → Prop} {m : Mem 64}
    (h : (S ⋆ P ⋆ Sm ⋆ (T ⋆ D ⋆ L ⋆ RF)) m) :
    (((T ⋆ S) ⋆ D) ⋆ L ⋆ P ⋆ Sm ⋆ RF) m := sep_cast h (by ac_rfl)

private theorem sep5_head_swap {A L P Sm RF : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ L ⋆ P ⋆ Sm ⋆ RF) m) : (L ⋆ (A ⋆ P ⋆ Sm ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep5_head_unswap {A L P Sm RF : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ (A ⋆ P ⋆ Sm ⋆ RF)) m) : (A ⋆ L ⋆ P ⋆ Sm ⋆ RF) m := sep_cast h (by ac_rfl)

private theorem sep10_head {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF) m) :
    (C0 ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep10_cf_in {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF) m) :
    (C6 ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C7 ⋆ C8 ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep10_mul_in {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C6 ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C7 ⋆ C8 ⋆ RF)) m) :
    (C1 ⋆ C6 ⋆ C7 ⋆ (C0 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C8 ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep10_mul_out {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C1 ⋆ C6 ⋆ C7 ⋆ (C0 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C8 ⋆ RF)) m) :
    (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF) m := sep_cast h (by ac_rfl)

private theorem sep10_pos_in {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF) m) :
    (C2 ⋆ C4 ⋆ C7 ⋆ C8 ⋆ (C0 ⋆ C1 ⋆ C3 ⋆ C5 ⋆ C6 ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep10_pos_out {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ C4 ⋆ C7 ⋆ C8 ⋆ (C0 ⋆ C1 ⋆ C3 ⋆ C5 ⋆ C6 ⋆ RF)) m) :
    (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF) m := sep_cast h (by ac_rfl)

private theorem sep10_neg_in {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF) m) :
    (C3 ⋆ C5 ⋆ C7 ⋆ C8 ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C4 ⋆ C6 ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep10_neg_out {C0 C1 C2 C3 C4 C5 C6 C7 C8 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (C3 ⋆ C5 ⋆ C7 ⋆ C8 ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C4 ⋆ C6 ⋆ RF)) m) :
    (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ RF) m := sep_cast h (by ac_rfl)

private theorem sep8_chk_in {P1 P2 P3 N1 N2 N3 L1 L2 RF : Mem 64 → Prop} {m : Mem 64}
    (h : (((P1 ⋆ P2) ⋆ P3) ⋆ ((N1 ⋆ N2) ⋆ N3) ⋆ L1 ⋆ L2 ⋆ RF) m) :
    (P2 ⋆ N2 ⋆ (P1 ⋆ P3 ⋆ N1 ⋆ N3 ⋆ L1 ⋆ L2 ⋆ RF)) m := sep_cast h (by ac_rfl)

/-- Shared helper for updating either the `pos` or `neg` multi-limb accumulator slot `v` in
`lfk_accum_hyp_bn` via `lfk_bn_add_acc` followed by storing the updated limb length. -/
private theorem lfk_bn_update_side {Γ : Env}
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec)
    {Q : Post [i64]} {X : XPost} {m_mul : Mem 64}
    {arrPtr lenPtr prodPtr sumPtr accPtr lenElemPtr : BitVec 64}
    {accCapBv plenBv : BitVec 64} {v nVars accCap : Nat}
    {arrWs lenWs prodWs sumWs : List (BitVec 64)} {RF : Mem 64 → Prop}
    {prodVal : Nat}
    (hv_lt : v < nVars) (hcapEq : accCapBv.toNat = accCap) (hcapLe : accCap ≤ 1026)
    (harrl : arrWs.length = nVars * accCap) (hlenl : lenWs.length = nVars)
    (hprodl : prodWs.length = accCap) (hsuml : sumWs.length = accCap)
    (hcurLe : (lenWs.getD v 0#64).toNat ≤ accCap)
    (hplenLe : plenBv.toNat ≤ accCap)
    (hprodVal : limbsVal (prodWs.take plenBv.toNat) = prodVal)
    (haccPtr : accPtr = arrPtr + BitVec.ofNat 64 (8 * (v * accCap)))
    (hlenElemPtr : lenElemPtr = lenPtr + BitVec.ofNat 64 (8 * v))
    (hfit : 8 * (nVars * accCap) ≤ 2 ^ 64)
    (hm : (array64 arrPtr arrWs ⋆ array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆
      array64 sumPtr sumWs ⋆ RF) m_mul)
    (hFail : ∀ arr1 sum1 m1, arr1.length = nVars * accCap → sum1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆
        array64 sumPtr sum1 ⋆ RF) m1 → Q (0#64, ()) m1)
    (k : Cont [])
    (hK : ∀ arr1 len1 sum1 m2,
      arr1.length = nVars * accCap → len1.length = nVars → sum1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr len1 ⋆ array64 prodPtr prodWs ⋆
        array64 sumPtr sum1 ⋆ RF) m2 →
      (len1.getD v 0#64).toNat ≤ accCap ∧
      (∀ u, u ≠ v → len1.getD u 0#64 = lenWs.getD u 0#64) ∧
      bnSlotVal arr1 len1 v accCap = bnSlotVal arrWs lenWs v accCap + prodVal ∧
      (∀ u, u ≠ v → bnSlotVal arr1 len1 u accCap = bnSlotVal arrWs lenWs u accCap) →
      k () m2) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_bn_add_acc"
        (Arg.var accPtr, Arg.var (lenWs[v]'(hlenl ▸ hv_lt)), Arg.var accCapBv,
         Arg.var prodPtr, Arg.var plenBv, Arg.var sumPtr, PUnit.unit)
        fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.imm 18446744073709551615, PUnit.unit) }
            fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                (Expr.store (t := i64) (Arg.var p.fst) (Arg.var lenElemPtr)
                  (Expr.jump k PUnit.unit))) m_mul := by
  have hv_cap_le : (v + 1) * accCap ≤ arrWs.length := by
    rw [harrl]; exact Nat.mul_le_mul_right accCap hv_lt
  have hsucc : (v + 1) * accCap = v * accCap + accCap := Nat.succ_mul v accCap
  have hvc_le : v * accCap ≤ arrWs.length :=
    Nat.le_trans (Nat.mul_le_mul_right accCap (Nat.le_succ v)) hv_cap_le
  have hvc_plus : v * accCap + accCap ≤ arrWs.length := hsucc ▸ hv_cap_le
  have harr8 : 8 * arrWs.length ≤ 2 ^ 64 := harrl.symm ▸ hfit
  have hsl := array64_slice arrPtr arrWs (v * accCap) accCap hvc_plus harr8
  let slot := (arrWs.drop (v * accCap)).take accCap
  have hdrop_le : accCap ≤ (arrWs.drop (v * accCap)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ accCap ▸ hvc_plus)
  have hslot_len : slot.length = accCap := List.length_take_of_le hdrop_le
  have hm_add_in : (array64 (arrPtr + BitVec.ofNat 64 (8 * (v * accCap))) slot ⋆
      array64 prodPtr prodWs ⋆ array64 sumPtr sumWs ⋆
      (array64 arrPtr (arrWs.take (v * accCap)) ⋆
       array64 (arrPtr + BitVec.ofNat 64 (8 * (v * accCap + accCap)))
         (arrWs.drop (v * accCap + accCap)) ⋆
       array64 lenPtr lenWs ⋆ RF)) m_mul := by
    rw [hsl] at hm; exact sep6_side_in hm
  have hplen_lt58 : plenBv.toNat < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hplenLe hcapLe) (by decide : 1026 < 2 ^ 58)
  have hcap_lt58 : accCapBv.toNat < 2 ^ 58 := by
    rw [hcapEq]; exact Nat.lt_of_le_of_lt hcapLe (by decide : 1026 < 2 ^ 58)
  rw [wp]
  refine ⟨fun r m_add => ∃ slot' sum1 : List (BitVec 64),
      slot'.length = accCap ∧ sum1.length = accCap ∧
      (array64 arrPtr (arrWs.take (v * accCap) ++ slot' ++ arrWs.drop ((v + 1) * accCap)) ⋆
       array64 lenPtr lenWs ⋆ array64 prodPtr prodWs ⋆ array64 sumPtr sum1 ⋆ RF) m_add ∧
      (r.1 ≠ 18446744073709551615#64 → r.1.toNat ≤ accCap ∧
        limbsVal (slot'.take r.1.toNat) = bnSlotVal arrWs lenWs v accCap + prodVal),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [vals, Arg.val]
    rw [haccPtr]
    exact hAddAcc _ m_mul _ X ⟨slot, prodWs, sumWs, _, hm_add_in,
      hcapEq ▸ hslot_len, hcapEq ▸ hsuml,
      by rw [hcapEq, lfk_getElem_getD0]; exact hcurLe,
      hprodl.symm ▸ hplenLe, hplen_lt58, hcap_lt58,
      fun rc slot' sum1 m_add hsl' hsm' hm_add hrc => by
        have hsl'' : slot'.length = accCap := hslot_len ▸ hsl'
        have hsm'' : sum1.length = accCap := hsuml ▸ hsm'
        have htk : (arrWs.take (v * accCap)).length = v * accCap := List.length_take_of_le hvc_le
        have hsum_len : (arrWs.take (v * accCap)).length + slot'.length +
            (arrWs.drop ((v + 1) * accCap)).length = nVars * accCap := by
          rw [htk, hsl'', ← hsucc, List.length_drop, Nat.add_sub_cancel' hv_cap_le, harrl]
        have ha := array64_unslice arrPtr (arrWs.take (v * accCap)) slot'
          (arrWs.drop ((v + 1) * accCap)) (hsum_len ▸ hfit)
        rw [htk, hsl'', ← hsucc] at ha
        have hm_add' : (array64 (arrPtr + BitVec.ofNat 64 (8 * (v * accCap))) slot' ⋆
            array64 prodPtr prodWs ⋆ array64 sumPtr sum1 ⋆
            (array64 arrPtr (arrWs.take (v * accCap)) ⋆
             array64 (arrPtr + BitVec.ofNat 64 (8 * ((v + 1) * accCap)))
               (arrWs.drop ((v + 1) * accCap)) ⋆
             array64 lenPtr lenWs ⋆ RF)) m_add := by
          rw [hsucc]; exact hm_add
        have hgrp := sep6_side_out hm_add'
        rw [ha] at hgrp
        refine ⟨slot', sum1, hsl'', hsm'', hgrp, fun hne => ?_⟩
        obtain ⟨hle, hval⟩ := hrc hne
        rw [hcapEq] at hle
        rw [hprodVal, lfk_getElem_getD0] at hval
        exact ⟨hle, hval⟩⟩
  · rintro ⟨nl, ⟨⟩⟩ m_add ⟨slot', sum1, hsl', hsm', hm_add, hnl⟩
    let arr1 := arrWs.take (v * accCap) ++ slot' ++ arrWs.drop ((v + 1) * accCap)
    have htk : (arrWs.take (v * accCap)).length = v * accCap := List.length_take_of_le hvc_le
    have harr1l : arr1.length = nVars * accCap := by
      dsimp only [arr1]
      rw [List.length_append, List.length_append, htk, hsl', ← hsucc, List.length_drop,
        Nat.add_sub_cancel' hv_cap_le, harrl]
    wp_unfold
    refine ⟨fun _ => hFail arr1 sum1 m_add harr1l hsm' hm_add, fun hne => ?_⟩
    obtain ⟨hnl_le, hnl_val⟩ := hnl hne
    have hv_len : v < lenWs.length := hlenl ▸ hv_lt
    have hm_len := sep5_head_swap hm_add
    obtain ⟨hst_ok, hst_mem⟩ := store_array64 nl (i := v) hv_len hm_len
    rw [hlenElemPtr]
    have hset_len : (lenWs.set v nl).length = nVars := by rw [List.length_set, hlenl]
    refine ⟨hst_ok, hK arr1 (lenWs.set v nl) sum1 _ harr1l hset_len hsm'
      (sep5_head_unswap hst_mem) ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [getD_set_self lenWs v nl 0#64 hv_len]; exact hnl_le
    · intro u hne_u; exact getD_set_ne lenWs v u nl 0#64 hne_u
    · have hgd := getD_set_self lenWs v nl 0#64 hv_len
      have hspl := limbSlot_splice arrWs v accCap slot' hsl' hv_cap_le v
      unfold bnSlotVal
      rw [hspl]; simp only [↓reduceIte, hgd]; exact hnl_val
    · intro u hne_u
      have hgd := getD_set_ne lenWs v u nl 0#64 hne_u
      have hspl := limbSlot_splice arrWs v accCap slot' hsl' hv_cap_le u
      unfold bnSlotVal
      rw [hspl]; simp only [hne_u, ↓reduceIte, hgd]

/-! ## 3. `lfk_accum_hyp_bn_wp` -/

private theorem signedMag_limbsVal_mul (val : Nat) (wneg cneg cmag cW : BitVec 64)
    (hw : wneg = 0#64 ∨ wneg = 1#64) (hc : cneg = 0#64 ∨ cneg = 1#64)
    (hcRaw : signedMag cmag.toNat cneg = cW.toInt) :
    signedMag val wneg * cW.toInt =
      if wneg = cneg then ((val * cmag.toNat : Nat) : Int)
      else -((val * cmag.toNat : Nat) : Int) := by
  rw [← hcRaw]
  rcases hw with rfl | rfl <;> rcases hc with rfl | rfl
  · simp only [↓reduceIte, signedMag, Int.natCast_mul]
  · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte, signedMag,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, Int.mul_neg, Int.natCast_mul]
  · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte, signedMag,
      Int.neg_mul, Int.natCast_mul]
  · simp only [↓reduceIte, signedMag, show (1#64 : BitVec 64) ≠ 0#64 by decide,
      Int.neg_mul_neg, Int.natCast_mul]

private theorem lfk_bn_hyp_meta_ptrs (workPtr metaWord wdesc : BitVec 64)
    {nVars accCap wlimbs : Nat} {wneg : BitVec 64}
    (hnvDef : nVars = metaWord.toNat % 2 ^ 32)
    (hcapDef : accCap = metaWord.toNat / 2 ^ 32)
    (hwnDef : wneg = wdesc &&& 1#64)
    (hwlDef : wlimbs = wdesc.toNat / 2)
    (hnvLe : nVars ≤ 0x100000) (hcapLe : accCap ≤ 1026) :
    let nvCap := nVars * accCap
    let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
    let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
    let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
    let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
    let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
    let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
    (metaWord &&& (4294967295 : BitVec 64)).toNat = nVars ∧
    (metaWord >>> (32 : BitVec 64)).toNat = accCap ∧
    (wneg = 0#64 ∨ wneg = 1#64) ∧
    (wdesc >>> (1 : BitVec 64)).toNat = wlimbs ∧
    nvCap ≤ 0x100000 * 1026 ∧
    workPtr + (metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64)) * 8 =
      negPtr ∧
    workPtr + (2 : BitVec 64) *
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64))) * 8 =
      plenPtr ∧
    plenPtr + (metaWord &&& (4294967295 : BitVec 64)) * 8 = nlenPtr ∧
    nlenPtr + (metaWord &&& (4294967295 : BitVec 64)) * 8 = coeffPtr ∧
    coeffPtr + (2 : BitVec 64) * 8 = prodPtr ∧
    prodPtr + (metaWord >>> (32 : BitVec 64)) * 8 = sumPtr := by
  subst hnvDef hcapDef hwnDef hwlDef
  intro nvCap negPtr plenPtr nlenPtr coeffPtr prodPtr sumPtr
  have hnvBv : (metaWord &&& (4294967295 : BitVec 64)).toNat = metaWord.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hcapBv : (metaWord >>> (32 : BitVec 64)).toNat = metaWord.toNat / 2 ^ 32 :=
    bv64_shr_toNat metaWord 32
  have hwneg_eq : (wdesc &&& 1#64) = 0#64 ∨ (wdesc &&& 1#64) = 1#64 := by
    have h1 : (wdesc &&& 1#64).toNat = wdesc.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    have hle1 : (wdesc &&& 1#64).toNat ≤ 1 :=
      h1 ▸ Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1')
  have hwlimbsBv : (wdesc >>> (1 : BitVec 64)).toNat = wdesc.toNat / 2 := by
    simpa only [show (1 : BitVec 64).toNat = 1 from rfl, Nat.pow_one] using bv64_shr_toNat wdesc 1
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnvLe hcapLe
  have hlt58 := bn_work_lt_2p58 hnvLe hcapLe
  have hnv_lt58 : metaWord.toNat % 2 ^ 32 < 2 ^ 58 :=
    Nat.lt_of_le_of_lt hnvLe (by decide : 0x100000 < 2 ^ 58)
  have hcap_lt58 : metaWord.toNat / 2 ^ 32 < 2 ^ 58 :=
    Nat.lt_of_le_of_lt hcapLe (by decide : 1026 < 2 ^ 58)
  have hnvCap_64 : nvCap < 2 ^ 64 := Nat.lt_of_le_of_lt hnvCap_le (by decide)
  have hnvCap_bv :
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64))).toNat =
      nvCap := by
    rw [BitVec.toNat_mul, hnvBv, hcapBv, Nat.mod_eq_of_lt hnvCap_64]
  have h2nvCap_lt58 : 2 * nvCap < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32))))) hlt58
  have h2nvCap_bv : ((2 : BitVec 64) *
      ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64)))).toNat =
      2 * nvCap := by
    rw [BitVec.toNat_mul, hnvCap_bv, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans h2nvCap_lt58 (by decide))]
  have h2nv_nv_lt58 : 2 * nvCap + metaWord.toNat % 2 ^ 32 < 2 ^ 58 := by
    have h1 := Nat.le_add_right (2 * nvCap + metaWord.toNat % 2 ^ 32) (metaWord.toNat % 2 ^ 32)
    rw [Nat.add_assoc (2 * nvCap), ← Nat.two_mul] at h1
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32))))) hlt58
  have h2nv_2nv_lt58 : 2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32)))) hlt58
  have hcoeff_lt58 : 2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) + 2 < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ (2 * (metaWord.toNat / 2 ^ 32))) hlt58
  have h_nlen := addr_mul8_add workPtr (2 * nvCap + metaWord.toNat % 2 ^ 32)
    (metaWord &&& (4294967295 : BitVec 64)) (metaWord.toNat % 2 ^ 32) h2nv_nv_lt58 hnvBv hnv_lt58
  have h2e : 2 * nvCap + metaWord.toNat % 2 ^ 32 + metaWord.toNat % 2 ^ 32 =
      2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) := by
    rw [Nat.add_assoc, ← Nat.two_mul]
  rw [h2e] at h_nlen
  refine ⟨hnvBv, hcapBv, hwneg_eq, hwlimbsBv, hnvCap_le,
    addr_mul8 workPtr _ nvCap hnvCap_bv,
    addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv,
    addr_mul8_add workPtr (2 * nvCap) _ _ h2nvCap_lt58 hnvBv hnv_lt58, h_nlen,
    addr_mul8_add workPtr (2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32)) 2 2 h2nv_2nv_lt58 rfl
      (by decide),
    addr_mul8_add workPtr (2 * nvCap + 2 * (metaWord.toNat % 2 ^ 32) + 2) _ _ hcoeff_lt58 hcapBv
      hcap_lt58⟩

private theorem accValBn_upd_side (isPos : Bool)
    (posWs1 negWs1 plenWs1 nlenWs1 posWs' negWs' plenWs' nlenWs' : List (BitVec 64))
    (v nVars accCap prodVal : Nat) (prodSign : Int)
    (hsgn : prodSign = if isPos then (prodVal : Int) else -(prodVal : Int))
    (hupd : ∀ u < nVars,
      if isPos then
        negWs1 = negWs' ∧ nlenWs1 = nlenWs' ∧
        (plenWs1.getD u 0#64).toNat ≤ accCap ∧ (nlenWs'.getD u 0#64).toNat ≤ accCap ∧
        bnSlotVal posWs1 plenWs1 v accCap = bnSlotVal posWs' plenWs' v accCap + prodVal ∧
        (u ≠ v → bnSlotVal posWs1 plenWs1 u accCap = bnSlotVal posWs' plenWs' u accCap)
      else
        posWs1 = posWs' ∧ plenWs1 = plenWs' ∧
        (plenWs'.getD u 0#64).toNat ≤ accCap ∧ (nlenWs1.getD u 0#64).toNat ≤ accCap ∧
        bnSlotVal negWs1 nlenWs1 v accCap = bnSlotVal negWs' nlenWs' v accCap + prodVal ∧
        (u ≠ v → bnSlotVal negWs1 nlenWs1 u accCap = bnSlotVal negWs' nlenWs' u accCap)) :
    ∀ u < nVars,
      (plenWs1.getD u 0#64).toNat ≤ accCap ∧ (nlenWs1.getD u 0#64).toNat ≤ accCap ∧
      accValBn posWs1 negWs1 plenWs1 nlenWs1 u accCap =
        accValBn posWs' negWs' plenWs' nlenWs' u accCap + (if v = u then prodSign else 0) := by
  intro u hu
  have h := hupd u hu
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at h hsgn
    rcases h with ⟨rfl, rfl, hpl, hnl, hslot_eq, hslot_ne⟩
    refine ⟨hpl, hnl, ?_⟩
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]; unfold accValBn
      rw [hslot_eq, hsgn, Int.natCast_add]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
    · simp only [Ne.symm huv, ↓reduceIte, Int.add_zero]
      unfold accValBn; rw [hslot_ne huv]
  · simp only [↓reduceIte] at h hsgn
    rcases h with ⟨rfl, rfl, hpl, hnl, hslot_eq, hslot_ne⟩
    refine ⟨hpl, hnl, ?_⟩
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]; unfold accValBn
      rw [hslot_eq, hsgn, Int.natCast_add]
      simp only [Int.sub_eq_add_neg]
      exact Int.add_right_comm _ _ _
    · simp only [Ne.symm huv, ↓reduceIte, Int.add_zero]
      unfold accValBn; rw [hslot_ne huv]

private theorem lfk_bn_accum_side_step {Γ : Env}
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec)
    {Q : Post [i64]} {X : XPost} {m_mul : Mem 64} {Jp : Cont []}
    {arrPtr lenPtr prodPtr sumPtr accPtr lenElemPtr prodPtrRaw sumPtrRaw accCapBv plenBv :
      BitVec 64}
    {v nVars accCap prodVal : Nat}
    {arrWs lenWs prodWs1 sumWs' : List (BitVec 64)} {RF : Mem 64 → Prop}
    (hv_lt : v < nVars) (hcapBv : accCapBv.toNat = accCap)
    (hcapLe : accCap ≤ 1026) (hnvCap_le : nVars * accCap ≤ 0x100000 * 1026)
    (harrl : arrWs.length = nVars * accCap) (hlenl : lenWs.length = nVars)
    (hpr1l : prodWs1.length = accCap) (hsuml' : sumWs'.length = accCap)
    (hcurLe : (lenWs.getD v 0#64).toNat ≤ accCap) (hplen_le : plenBv.toNat ≤ accCap)
    (hprod_val : limbsVal (prodWs1.take plenBv.toNat) = prodVal)
    (haccPtr : accPtr = arrPtr + BitVec.ofNat 64 (8 * (v * accCap)))
    (hlenPtr : lenElemPtr = lenPtr + BitVec.ofNat 64 (8 * v))
    (hptr_pr : prodPtrRaw = prodPtr) (hptr_sm : sumPtrRaw = sumPtr)
    (hm_side : (array64 arrPtr arrWs ⋆ array64 lenPtr lenWs ⋆
      array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs' ⋆ RF) m_mul)
    (hFail : ∀ arr1 sm1 m1, arr1.length = nVars * accCap → sm1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr lenWs ⋆ array64 prodPtr prodWs1 ⋆
        array64 sumPtr sm1 ⋆ RF) m1 → Q (0#64, ()) m1)
    (hOk : ∀ arr1 len1 sm1 m2,
      arr1.length = nVars * accCap → len1.length = nVars → sm1.length = accCap →
      (array64 arrPtr arr1 ⋆ array64 lenPtr len1 ⋆ array64 prodPtr prodWs1 ⋆
        array64 sumPtr sm1 ⋆ RF) m2 →
      ((len1.getD v 0#64).toNat ≤ accCap ∧
       (∀ u, u ≠ v → len1.getD u 0#64 = lenWs.getD u 0#64) ∧
       bnSlotVal arr1 len1 v accCap = bnSlotVal arrWs lenWs v accCap + prodVal ∧
       (∀ u, u ≠ v → bnSlotVal arr1 len1 u accCap = bnSlotVal arrWs lenWs u accCap)) →
      Jp () m2) :
    ∃ lv, loadVal m_mul i64 lenElemPtr = some lv ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "lfk_bn_add_acc"
        (Arg.var accPtr, Arg.var lv, Arg.var accCapBv, Arg.var prodPtrRaw,
         Arg.var plenBv, Arg.var sumPtrRaw, PUnit.unit)
        fun p => Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
            args := (Arg.var p.fst, Arg.imm 18446744073709551615, PUnit.unit) }
          fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
            (Expr.store (t := i64) (Arg.var p.fst) (Arg.var lenElemPtr)
              (Expr.jump Jp PUnit.unit))) m_mul := by
  have hv_len : v < lenWs.length := hlenl ▸ hv_lt
  have hm_ld : (array64 lenPtr lenWs ⋆
      (array64 arrPtr arrWs ⋆ array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs' ⋆ RF)) m_mul :=
    sep5_head_swap hm_side
  have hld_len : loadVal m_mul i64 lenElemPtr = some (lenWs[v]'hv_len) := by
    rw [hlenPtr]; exact loadVal_array64 hv_len hm_ld
  refine ⟨lenWs[v]'hv_len, hld_len, ?_⟩
  rw [hptr_pr, hptr_sm]
  have hfit8 : 8 * (nVars * accCap) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 8 hnvCap_le) (by decide)
  exact lfk_bn_update_side hAddAcc hv_lt hcapBv hcapLe harrl hlenl hpr1l hsuml'
    hcurLe hplen_le hprod_val haccPtr hlenPtr hfit8 hm_side hFail Jp hOk

private theorem lfk_bn_hyp_step_inv (terms : List LinTerm) (posWs negWs plenWs nlenWs
    posWs' negWs' plenWs' nlenWs' pos1 neg1 pl1 nl1 : List (BitVec 64))
    (wWs : List (BitVec 64)) (wneg : BitVec 64) (wlimbs : Nat)
    (t v nVars accCap : Nat) (cW : BitVec 64)
    (ht_lt : t < terms.length) (htm_eq : terms[t]'ht_lt = ⟨v, cW.toInt⟩)
    (hv_lt : v < nVars)
    (hvars : ∀ x ∈ terms.take t, x.var < nVars)
    (hacc : ∀ u < nVars,
      (plenWs'.getD u 0#64).toNat ≤ accCap ∧ (nlenWs'.getD u 0#64).toNat ≤ accCap ∧
      accValBn posWs' negWs' plenWs' nlenWs' u accCap =
        accValBn posWs negWs plenWs nlenWs u accCap +
          signedMag (limbsVal (wWs.take wlimbs)) wneg * termsCoeff (terms.take t) u)
    (hupd : ∀ u < nVars,
      (pl1.getD u 0#64).toNat ≤ accCap ∧ (nl1.getD u 0#64).toNat ≤ accCap ∧
      accValBn pos1 neg1 pl1 nl1 u accCap =
        accValBn posWs' negWs' plenWs' nlenWs' u accCap +
          (if v = u then signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt else 0)) :
    (∀ x ∈ terms.take (t + 1), x.var < nVars) ∧
    (∀ u < nVars,
      (pl1.getD u 0#64).toNat ≤ accCap ∧ (nl1.getD u 0#64).toNat ≤ accCap ∧
      accValBn pos1 neg1 pl1 nl1 u accCap =
        accValBn posWs negWs plenWs nlenWs u accCap +
          signedMag (limbsVal (wWs.take wlimbs)) wneg * termsCoeff (terms.take (t + 1)) u) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [List.take_succ_eq_append_getElem ht_lt, List.mem_append, List.mem_singleton] at hx
    rcases hx with hprev | rfl
    · exact hvars x hprev
    · rw [htm_eq]; exact hv_lt
  · intro u hu
    obtain ⟨hpu, hnu, hau⟩ := hupd u hu
    refine ⟨hpu, hnu, ?_⟩
    rw [termsCoeff_take_succ terms ht_lt u, htm_eq, Int.mul_add, ← Int.add_assoc,
      ← (hacc u hu).2.2, hau]
    by_cases huv : v = u
    · simp only [huv, ↓reduceIte]
    · simp only [huv, ↓reduceIte, Int.mul_zero, Int.add_zero]

/-- `lfk_accum_hyp_bn` satisfies `lfkAccumHypBnSpec`. -/
public theorem lfk_accum_hyp_bn_wp (Γ : Env)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hAddAcc : Γ.Has "lfk_bn_add_acc" lfkBnAddAccSpec) :
    ∀ xs m Q X, lfkAccumHypBnSpec xs m Q X → Func.wp Γ lfk_accum_hyp_bn_body xs m Q X := by
  rintro ⟨termsPtr, nt, wptr, wdesc, workPtr, metaWord, ⟨⟩⟩ mem Q X
    ⟨ts, wWs, posWs, negWs, plenWs, nlenWs, coeffWs, prodWs, sumWs, R,
     hm, htsl, htfit, hwl, hwcap, hposl, hnegl, hplenl, hnlenl, hcoeffl, hprodl, hsuml,
     hnvPos, hnvLe, hcapGe, hcapLe, hlenOk, hQ⟩
  let nVars := metaWord.toNat % 2 ^ 32
  let accCap := metaWord.toNat / 2 ^ 32
  let wneg := wdesc &&& 1#64
  let wlimbs := wdesc.toNat / 2
  let nvCap := nVars * accCap
  let terms := decodeTerms ts 0 nt.toNat
  have htmLen : terms.length = nt.toNat := decodeTerms_length ts 0 nt.toNat
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
  let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
  let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
  let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
  obtain ⟨hnvBv, hcapBv, hwneg_eq, hwlimbsBv, hnvCap_le, ha_neg, ha_plen, ha_nlen,
    ha_coeff, ha_prod, ha_sum⟩ :=
    lfk_bn_hyp_meta_ptrs workPtr metaWord wdesc (nVars := nVars) (accCap := accCap)
      (wneg := wneg) (wlimbs := wlimbs) rfl rfl rfl rfl hnvLe hcapLe
  have hnt64 : nt.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (Nat.lt_trans (htsl ▸ htfit) (by decide : 2 ^ 58 < 2 ^ 64))
  unfold Func.wp lfk_accum_hyp_bn_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (t, ()) ml => ∃ posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' : List (BitVec 64),
      t.toNat ≤ nt.toNat ∧
      posWs'.length = nvCap ∧ negWs'.length = nvCap ∧
      plenWs'.length = nVars ∧ nlenWs'.length = nVars ∧
      coeffWs'.length = 1 ∧ prodWs'.length = accCap ∧ sumWs'.length = accCap ∧
      (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
       array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆ array64 coeffPtr coeffWs' ⋆
       array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆ R) ml ∧
      (∀ tm ∈ terms.take t.toNat, tm.var < nVars) ∧
      (∀ v < nVars,
        (plenWs'.getD v 0#64).toNat ≤ accCap ∧ (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
        accValBn posWs' negWs' plenWs' nlenWs' v accCap =
          accValBn posWs negWs plenWs nlenWs v accCap +
            signedMag (limbsVal (wWs.take wlimbs)) wneg * termsCoeff (terms.take t.toNat) v))
    (fun (t, ()) _ => nt.toNat - t.toNat) (fun J hJ => ?_) (fun J (t, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨posWs, negWs, plenWs, nlenWs, coeffWs, prodWs, sumWs,
      Nat.zero_le _, hposl, hnegl, hplenl, hnlenl, hcoeffl, hprodl, hsuml, hm,
      (fun _ h => by
        rw [BitVec.toNat_zero, List.take_zero] at h; exact False.elim (List.not_mem_nil h)),
      fun v hv => ⟨(hlenOk v hv).1, (hlenOk v hv).2, by
        simp only [BitVec.toNat_zero, List.take_zero, termsCoeff, Int.mul_zero, Int.add_zero]⟩⟩
  · rcases hi with ⟨posWs', negWs', plenWs', nlenWs', coeffWs', prodWs', sumWs',
      htl, hposl', hnegl', hplenl', hnlenl', hcoeffl', hprodl', hsuml', hml, hvars, hacc⟩
    dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have ht_lt_nt : t.toNat < nt.toNat := lt_of_ult_true hlt
      have ht_lt : t.toNat < terms.length := htmLen ▸ ht_lt_nt
      have ht1 : (t + 1).toNat = t.toNat + 1 :=
        bv64_add1_toNat t (Nat.lt_of_le_of_lt ht_lt_nt hnt64)
      have h2tle : 2 * t.toNat + 2 ≤ ts.length := by
        rw [htsl]
        have h := Nat.mul_le_mul_left 2 ht_lt_nt
        rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h
      have h2t_lt : 2 * t.toNat < ts.length :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) h2tle
      have h2t1_lt : 2 * t.toNat + 1 < ts.length := h2tle
      have h2t64 : 2 * t.toNat < 2 ^ 64 :=
        Nat.lt_trans h2t_lt (Nat.lt_trans htfit (by decide : 2 ^ 58 < 2 ^ 64))
      have h2t164 : 2 * t.toNat + 1 < 2 ^ 64 :=
        Nat.lt_trans h2t1_lt (Nat.lt_trans htfit (by decide : 2 ^ 58 < 2 ^ 64))
      have h2t_eq : (2 * t).toNat = 2 * t.toNat :=
        bv64_mul_toNat 2 t (show (2 : BitVec 64).toNat * t.toNat < 2 ^ 64 from h2t64)
      have h2t1_eq : (2 * t + 1).toNat = 2 * t.toNat + 1 :=
        bv64_add_nat_toNat (2 * t) h2t_eq (by decide) h2t164
      have ha_v := addr_mul8 termsPtr (2 * t) (2 * t.toNat) h2t_eq
      have ha_c := addr_mul8 termsPtr (2 * t + 1) (2 * t.toNat + 1) h2t1_eq
      let vW := ts[2 * t.toNat]'h2t_lt
      let cW := ts[2 * t.toNat + 1]'h2t1_lt
      have hvW_gd : vW = ts.getD (2 * t.toNat) 0#64 := lfk_getElem_getD0 ts _ h2t_lt
      have hcW_gd : cW = ts.getD (2 * t.toNat + 1) 0#64 := lfk_getElem_getD0 ts _ h2t1_lt
      have htm_eq : terms[t.toNat]'ht_lt = ⟨vW.toNat, cW.toInt⟩ := by
        rw [hvW_gd, hcW_gd]
        simpa only [terms, Nat.zero_add] using decodeTerms_getElem ts 0 nt.toNat t.toNat ht_lt_nt
      have hml_t := sep10_head hml
      have hld_v : loadVal ml i64 (termsPtr + 2 * t * 8) = some vW := by
        rw [ha_v]; exact loadVal_array64 h2t_lt hml_t
      have hld_c : loadVal ml i64 (termsPtr + (2 * t + 1) * 8) = some cW := by
        rw [ha_c]; exact loadVal_array64 h2t1_lt hml_t
      refine ⟨vW, hld_v, cW, hld_c,
        fun _ => hQ 0#64 posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' ml
          hposl' hnegl' hplenl' hnlenl' hcoeffl' hprodl' hsuml' hml (fun h => absurd rfl h),
        fun hv_ok => ?_⟩
      have hv_lt : vW.toNat < nVars := hnvBv ▸ lt_of_ule_false hv_ok
      refine wp_join_group (ts := []) (fun _ m' =>
        ∃ posWs1 negWs1 plenWs1 nlenWs1 coeffWs1 prodWs1 sumWs1 : List (BitVec 64),
          posWs1.length = nvCap ∧ negWs1.length = nvCap ∧
          plenWs1.length = nVars ∧ nlenWs1.length = nVars ∧
          coeffWs1.length = 1 ∧ prodWs1.length = accCap ∧ sumWs1.length = accCap ∧
          (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs1 ⋆ array64 negPtr negWs1 ⋆
           array64 plenPtr plenWs1 ⋆ array64 nlenPtr nlenWs1 ⋆ array64 coeffPtr coeffWs1 ⋆
           array64 prodPtr prodWs1 ⋆ array64 sumPtr sumWs1 ⋆ R) m' ∧
          (∀ u < nVars,
            (plenWs1.getD u 0#64).toNat ≤ accCap ∧ (nlenWs1.getD u 0#64).toNat ≤ accCap ∧
            accValBn posWs1 negWs1 plenWs1 nlenWs1 u accCap =
              accValBn posWs' negWs' plenWs' nlenWs' u accCap +
                (if vW.toNat = u then
                  signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt else 0)))
        ?_ ?_
      · rintro _ ⟨⟩ m' ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1,
            hp1, hn1, hpl1, hnl1, hcf1, hpr1, hsm1, hm', hupd⟩
        dsimp only [Blocks.get_here]; wp_unfold
        obtain ⟨hvars', hacc'⟩ := lfk_bn_hyp_step_inv terms posWs negWs plenWs nlenWs
          posWs' negWs' plenWs' nlenWs' pos1 neg1 pl1 nl1 wWs wneg wlimbs t.toNat vW.toNat
          nVars accCap cW ht_lt htm_eq hv_lt hvars hacc hupd
        refine ih (t + 1, ()) m'
          (by dsimp only; rw [ht1]; exact Nat.sub_succ_lt_self nt.toNat t.toNat ht_lt_nt)
          ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1, ht1 ▸ ht_lt_nt,
            hp1, hn1, hpl1, hnl1, hcf1, hpr1, hsm1, hm', ht1 ▸ hvars', ht1 ▸ hacc'⟩
      · intro Jskip hJskip
        have hskip : ∀ (hz : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt = 0),
            Jskip () ml := by
          intro hz
          exact hJskip () ml ⟨posWs', negWs', plenWs', nlenWs', coeffWs', prodWs', sumWs',
            hposl', hnegl', hplenl', hnlenl', hcoeffl', hprodl', hsuml', hml,
            fun u hu => ⟨(hacc u hu).1, (hacc u hu).2.1,
              by simp only [hz, ite_self, Int.add_zero]⟩⟩
        wp_unfold
        refine ⟨fun hwl_nz => ⟨fun hcw_nz => ?_, fun hcw_z => hskip (by
            have hcw' : cW = 0#64 := hcw_z
            simp only [hcw', BitVec.toInt_zero, Int.mul_zero])⟩,
          fun hwl_z => hskip (by
            have h0 : wdesc >>> (1 : BitVec 64) = 0#64 := hwl_z
            have hw0 : wlimbs = 0 := by rw [← hwlimbsBv, h0]; rfl
            simp only [hw0, List.take_zero, limbsVal, Int.ofNat_zero, signedMag, Int.neg_zero,
              ite_self, Int.zero_mul])⟩
        let cneg := cW >>> (63 : BitVec 64)
        have hcneg : cneg = 0#64 ∨ cneg = 1#64 := bv_shr63_eq cW
        refine wp_join_group (ts := [i64]) (fun cm m' => m' = ml ∧
            cm.1 = (if cneg ≠ 0#64 then 0#64 - cW else cW)) ?_ ?_
        · rintro _ ⟨cmag, ⟨⟩⟩ m_cm ⟨hm_cm, hcmag⟩
          subst m_cm; dsimp only [Blocks.get_here] at hcmag ⊢
          have hcRaw : signedMag cmag.toNat cneg = cW.toInt := hcmag ▸ signedMag_of_raw cW
          wp_unfold
          let coeffRaw := workPtr + (2 : BitVec 64) *
              ((metaWord &&& (4294967295 : BitVec 64)) * (metaWord >>> (32 : BitVec 64))) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8 +
              (metaWord &&& (4294967295 : BitVec 64)) * 8
          have hptr_cf : coeffRaw = coeffPtr := by
            dsimp only [coeffRaw]; rw [ha_plen, ha_nlen, ha_coeff]
          have hptr_pr : coeffRaw + (2 : BitVec 64) * 8 = prodPtr := by rw [hptr_cf, ha_prod]
          have hptr_sm : coeffRaw + (2 : BitVec 64) * 8 + (metaWord >>> (32 : BitVec 64)) * 8 =
              sumPtr := by rw [hptr_pr, ha_sum]
          have hcf_addr := addr_mul8 coeffPtr 0 0 rfl
          have hml_cf := sep10_cf_in hml
          obtain ⟨hst_ok, hst_mem⟩ :=
            store_array64 cmag (i := 0) (hcoeffl' ▸ Nat.zero_lt_one) hml_cf
          have hcf_all : coeffRaw + 0 * 8 = coeffPtr + BitVec.ofNat 64 (8 * 0) := by
            rw [hptr_cf, hcf_addr]
          refine ⟨by change storeOk ml i64 (coeffRaw + 0 * 8); rw [hcf_all]; exact hst_ok, ?_⟩
          let m_cf := storeMem ml i64 (coeffPtr + BitVec.ofNat 64 (8 * 0)) cmag
          let coeffWs1 := coeffWs'.set 0 cmag
          have hcf1_len : coeffWs1.length = 1 := by simp only [coeffWs1, List.length_set, hcoeffl']
          have hcf1_val : limbsVal (coeffWs1.take 1) = cmag.toNat := by
            cases coeffWs' with
            | nil => exact absurd hcoeffl' (Nat.ne_of_lt (Nat.zero_lt_one))
            | cons x rest =>
              cases rest with
              | nil =>
                simp only [coeffWs1, List.set_cons_zero, List.take_succ_cons, List.take_zero,
                  limbsVal, Nat.mul_zero, Nat.add_zero]
              | cons _ _ =>
                exact absurd hcoeffl' (Nat.ne_of_gt (by
                  rw [List.length_cons, List.length_cons]
                  exact Nat.succ_lt_succ (Nat.zero_lt_succ _)))
          refine ⟨fun r m_mul => ∃ prodWs1 : List (BitVec 64),
              prodWs1.length = accCap ∧
              r.1.toNat ≤ accCap ∧
              limbsVal (prodWs1.take r.1.toNat) = limbsVal (wWs.take wlimbs) * cmag.toNat ∧
              (array64 termsPtr ts ⋆ array64 wptr wWs ⋆ array64 workPtr posWs' ⋆
               array64 negPtr negWs' ⋆ array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
               array64 coeffPtr coeffWs1 ⋆ array64 prodPtr prodWs1 ⋆
               array64 sumPtr sumWs' ⋆ R) m_mul,
            X, ?_, ?_, fun _ _ _ _ h => h⟩
          · have hm_mul_in :
                (array64 wptr wWs ⋆ array64 coeffPtr coeffWs1 ⋆ array64 prodPtr prodWs' ⋆
                 (array64 termsPtr ts ⋆ array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
                  array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
                  array64 sumPtr sumWs' ⋆ R)) m_cf := sep10_mul_in hst_mem
            change Γ "bn_mul" [i64, i64, i64, i64, i64] [i64]
              (wptr, wdesc >>> (1 : BitVec 64), coeffRaw, 1, coeffRaw + (2 : BitVec 64) * 8, ())
              (storeMem ml i64 (coeffRaw + 0 * 8) cmag) _ X
            rw [hptr_cf, ha_prod, hcf_addr]
            exact hMul _ m_cf _ X ⟨wWs, coeffWs1, prodWs', _,
              hwlimbsBv ▸ hwl,
              by rw [show (1 : BitVec 64).toNat = 1 from rfl, hcf1_len]; exact Nat.le_refl _,
              by rw [hwlimbsBv, show (1 : BitVec 64).toNat = 1 from rfl, hprodl']; exact hwcap,
              by rw [hwlimbsBv, show (1 : BitVec 64).toNat = 1 from rfl]
                 exact Nat.lt_of_le_of_lt (Nat.le_trans hwcap hcapLe) (by decide),
              hm_mul_in,
              fun prodWs1 m_mul hpl1 htn hval hm_mul => by
                rw [hwlimbsBv, show (1 : BitVec 64).toNat = 1 from rfl, hcf1_val] at htn hval ⊢
                have htn_cap : limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat) ≤ accCap :=
                  Nat.le_trans htn (Nat.le_of_eq hprodl')
                have htn_64 : limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat) < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt htn_cap (Nat.lt_of_le_of_lt hcapLe (by decide : 1026 < 2 ^ 64))
                have htn_eq :
                    (BitVec.ofNat 64 (limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat))).toNat =
                    limbLenNat (limbsVal (wWs.take wlimbs) * cmag.toNat) := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htn_64]
                exact ⟨prodWs1, hprodl' ▸ hpl1, htn_eq.symm ▸ htn_cap, htn_eq.symm ▸ hval,
                  sep10_mul_out hm_mul⟩⟩
          · rintro ⟨plenBv, ⟨⟩⟩ m_mul ⟨prodWs1, hpr1l, hplen_le, hprod_val, hm_mul⟩
            dsimp only at hplen_le hprod_val
            rw [wp]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals]
            refine wp_join_group (ts := []) (fun _ m' => Jskip () m')
              (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h)
              (fun Jp hJp => ?_)
            wp_unfold
            have hpsign_eq : (wneg ^^^ cneg = 0#64 ↔ wneg = cneg) := by
              rcases hwneg_eq with hw | hw <;> rcases hcneg with hc | hc <;>
                rw [hw, hc] <;> decide
            have hvc_lt64 : vW.toNat * accCap < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right accCap (Nat.le_of_lt hv_lt))
                hnvCap_le) (by decide)
            have hvc_bv : (vW * (metaWord >>> (32 : BitVec 64))).toNat = vW.toNat * accCap := by
              rw [bv64_mul_toNat vW _ (hcapBv ▸ hvc_lt64), hcapBv]
            have hsgn_all := signedMag_limbsVal_mul (limbsVal (wWs.take wlimbs)) wneg cneg cmag cW
              hwneg_eq hcneg hcRaw
            refine ⟨fun hps0 => ?_, fun hps1 => ?_⟩
            · have hptr_v : workPtr + vW * (metaWord >>> (32 : BitVec 64)) * 8 =
                  workPtr + BitVec.ofNat 64 (8 * (vW.toNat * accCap)) :=
                addr_mul8 workPtr _ (vW.toNat * accCap) hvc_bv
              have hpl_ptr : workPtr + (2 : BitVec 64) *
                  ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                  vW * 8 = plenPtr + BitVec.ofNat 64 (8 * vW.toNat) := by
                rw [ha_plen, addr_mul8 plenPtr vW vW.toNat rfl]
              have hsgn : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt =
                  if true then ((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int)
                  else -((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int) := by
                rw [hsgn_all]; simp only [eq_true (hpsign_eq.mp hps0), ↓reduceIte]
              exact lfk_bn_accum_side_step hAddAcc hv_lt hcapBv hcapLe hnvCap_le hposl'
                hplenl' hpr1l hsuml' (hacc vW.toNat hv_lt).1 hplen_le hprod_val hptr_v hpl_ptr
                hptr_pr hptr_sm (sep10_pos_in hm_mul)
                (fun pos1 sm1 m1 hp1 hsm1 hm1 =>
                  hQ 0#64 pos1 negWs' plenWs' nlenWs' coeffWs1 prodWs1 sm1 m1
                    hp1 hnegl' hplenl' hnlenl' hcf1_len hpr1l hsm1 (sep10_pos_out hm1)
                    (fun h => absurd rfl h))
                (fun pos1 pl1 sm1 m2 hp1 hpl1 hsm1 hm2 ⟨hvl_le, hlen_ne, hslot_eq, hslot_ne⟩ =>
                  hJp () m2 (hJskip () m2 ⟨pos1, negWs', pl1, nlenWs', coeffWs1, prodWs1, sm1,
                    hp1, hnegl', hpl1, hnlenl', hcf1_len, hpr1l, hsm1, sep10_pos_out hm2,
                    accValBn_upd_side true pos1 negWs' pl1 nlenWs' posWs' negWs' plenWs' nlenWs'
                      vW.toNat nVars accCap (limbsVal (wWs.take wlimbs) * cmag.toNat) _ hsgn
                      (fun u hu => ⟨rfl, rfl,
                        (if huv : u = vW.toNat then by
                          subst huv; exact hvl_le
                         else by rw [hlen_ne u huv]; exact (hacc u hu).1),
                        (hacc u hu).2.1, hslot_eq, hslot_ne u⟩)⟩))
            · have hptr_v : workPtr + (metaWord &&& (4294967295 : BitVec 64)) *
                  (metaWord >>> (32 : BitVec 64)) * 8 +
                  vW * (metaWord >>> (32 : BitVec 64)) * 8 =
                  negPtr + BitVec.ofNat 64 (8 * (vW.toNat * accCap)) := by
                rw [ha_neg]; exact addr_mul8 negPtr _ (vW.toNat * accCap) hvc_bv
              have hnl_ptr : workPtr + (2 : BitVec 64) *
                  ((metaWord &&& (4294967295 : BitVec 64)) *
                      (metaWord >>> (32 : BitVec 64))) * 8 +
                  (metaWord &&& (4294967295 : BitVec 64)) * 8 + vW * 8 =
                  nlenPtr + BitVec.ofNat 64 (8 * vW.toNat) := by
                rw [ha_plen, ha_nlen, addr_mul8 nlenPtr vW vW.toNat rfl]
              have hwne : wneg ≠ cneg := fun h => hps1 (hpsign_eq.mpr h)
              have hsgn : signedMag (limbsVal (wWs.take wlimbs)) wneg * cW.toInt =
                  if false then ((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int)
                  else -((limbsVal (wWs.take wlimbs) * cmag.toNat : Nat) : Int) := by
                rw [hsgn_all]; simp only [eq_false hwne, Bool.false_eq_true, ↓reduceIte]
              exact lfk_bn_accum_side_step hAddAcc hv_lt hcapBv hcapLe hnvCap_le hnegl'
                hnlenl' hpr1l hsuml' (hacc vW.toNat hv_lt).2.1 hplen_le hprod_val hptr_v hnl_ptr
                hptr_pr hptr_sm (sep10_neg_in hm_mul)
                (fun neg1 sm1 m1 hn1 hsm1 hm1 =>
                  hQ 0#64 posWs' neg1 plenWs' nlenWs' coeffWs1 prodWs1 sm1 m1
                    hposl' hn1 hplenl' hnlenl' hcf1_len hpr1l hsm1 (sep10_neg_out hm1)
                    (fun h => absurd rfl h))
                (fun neg1 nl1 sm1 m2 hn1 hnl1 hsm1 hm2 ⟨hvl_le, hlen_ne, hslot_eq, hslot_ne⟩ =>
                  hJp () m2 (hJskip () m2 ⟨posWs', neg1, plenWs', nl1, coeffWs1, prodWs1, sm1,
                    hposl', hn1, hplenl', hnl1, hcf1_len, hpr1l, hsm1, sep10_neg_out hm2,
                    accValBn_upd_side false posWs' neg1 plenWs' nl1 posWs' negWs' plenWs' nlenWs'
                      vW.toNat nVars accCap (limbsVal (wWs.take wlimbs) * cmag.toNat) _ hsgn
                      (fun u hu => ⟨rfl, rfl, (hacc u hu).1,
                        (if huv : u = vW.toNat then by
                          subst huv; exact hvl_le
                         else by rw [hlen_ne u huv]; exact (hacc u hu).2.1),
                        hslot_eq, hslot_ne u⟩)⟩))
        · intro Jcm hJcm; wp_unfold
          exact ⟨fun hne => hJcm (0 - cW, ()) ml ⟨rfl, by
              have h : cneg ≠ 0#64 := hne
              change 0 - cW = if cneg ≠ 0#64 then 0#64 - cW else cW
              simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]; rfl⟩,
            fun heq => hJcm (cW, ()) ml ⟨rfl, by
              have h : cneg = 0#64 := heq
              change cW = if cneg ≠ 0#64 then 0#64 - cW else cW
              simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]⟩⟩
    · have ht_ge : nt.toNat ≤ t.toNat := le_of_ult_false hge
      have htake : terms.take t.toNat = terms := by
        rw [Nat.le_antisymm htl ht_ge, ← htmLen, List.take_length]
      rw [htake] at hvars hacc
      exact hQ 1#64 posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' ml
        hposl' hnegl' hplenl' hnlenl' hcoeffl' hprodl' hsuml' hml fun _ => ⟨hvars, hacc⟩

/-! ## 4. `lfk_check_eq_bn_wp` -/

private theorem sep5_chk_plen {A B C D RF : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ RF) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem sep5_chk_nlen {A B C D RF : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ RF) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ RF)) m := sep_cast h (by ac_rfl)

private theorem limbSlot_length (arr : List (BitVec 64)) (v accCap : Nat)
    (h : (v + 1) * accCap ≤ arr.length) : (limbSlot arr v accCap).length = accCap := by
  have hle : accCap ≤ (arr.drop (v * accCap)).length := by
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le (Nat.add_comm (v * accCap) accCap ▸ Nat.succ_mul v accCap ▸ h)
  exact List.length_take_of_le hle

/-- `lfk_check_eq_bn` satisfies `lfkCheckEqBnSpec`. -/
public theorem lfk_check_eq_bn_wp (Γ : Env)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) :
    ∀ xs m Q X, lfkCheckEqBnSpec xs m Q X → Func.wp Γ lfk_check_eq_bn_body xs m Q X := by
  rintro ⟨workPtr, nVars, accCap, ⟨⟩⟩ mem Q X
    ⟨posWs, negWs, plenWs, nlenWs, R, hm, hposl, hnegl, hplenl, hnlenl, hnvLe, hcapLe, hlenOk, hQ⟩
  let nvCap := nVars.toNat * accCap.toNat
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnvLe hcapLe
  have hlt58 := bn_work_lt_2p58 hnvLe hcapLe
  have hnv_lt58 : nVars.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnvLe (by decide : 0x100000 < 2 ^ 58)
  have hnvCap_64 : nvCap < 2 ^ 64 := Nat.lt_of_le_of_lt hnvCap_le (by decide)
  have h2nvCap_lt58 : 2 * nvCap < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ (2 * accCap.toNat)))) hlt58
  have hnvCap_bv : (nVars * accCap).toNat = nvCap := bv64_mul_toNat nVars accCap hnvCap_64
  have h2nvCap_bv : (2 * (nVars * accCap)).toNat = 2 * nvCap := by
    rw [bv64_mul_toNat 2 (nVars * accCap)
        (hnvCap_bv ▸ Nat.lt_trans h2nvCap_lt58 (by decide : 2 ^ 58 < 2 ^ 64)),
      show (2 : BitVec 64).toNat = 2 from rfl, hnvCap_bv]
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars.toNat))
  have ha_neg : workPtr + nVars * accCap * 8 = negPtr := addr_mul8 workPtr _ nvCap hnvCap_bv
  have ha_plen : workPtr + 2 * (nVars * accCap) * 8 = plenPtr :=
    addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv
  have ha_nlen : plenPtr + nVars * 8 = nlenPtr :=
    addr_mul8_add workPtr (2 * nvCap) nVars nVars.toNat h2nvCap_lt58 rfl hnv_lt58
  have hfit8 : 8 * nvCap ≤ 2 ^ 64 := Nat.le_trans (Nat.mul_le_mul_left 8 hnvCap_le) (by decide)
  have hnv64 : nVars.toNat < 2 ^ 64 := Nat.lt_trans hnv_lt58 (by decide)
  unfold Func.wp lfk_check_eq_bn_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) ml => ml = mem ∧ v.toNat ≤ nVars.toNat ∧
      (∀ u < v.toNat, accValBn posWs negWs plenWs nlenWs u accCap.toNat = 0))
    (fun (v, ()) _ => nVars.toNat - v.toNat) (fun J hJ => ?_) (fun J (v, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rcases hi with ⟨rfl, _, hzero⟩
    dsimp only [Blocks.get_here]; wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hv_lt : v.toNat < nVars.toNat := lt_of_ult_true hlt
      have hv_pl : v.toNat < plenWs.length := hplenl ▸ hv_lt
      have hv_nl : v.toNat < nlenWs.length := hnlenl ▸ hv_lt
      have hld_pl : loadVal ml i64 (plenPtr + v * 8) = some (plenWs[v.toNat]'hv_pl) := by
        rw [addr_mul8 plenPtr v v.toNat rfl]
        exact loadVal_array64 hv_pl (sep5_chk_plen hm)
      have hld_nl : loadVal ml i64 (nlenPtr + v * 8) = some (nlenWs[v.toNat]'hv_nl) := by
        rw [addr_mul8 nlenPtr v v.toNat rfl]
        exact loadVal_array64 hv_nl (sep5_chk_nlen hm)
      rw [ha_plen, ha_nlen]
      refine ⟨plenWs[v.toNat]'hv_pl, hld_pl, nlenWs[v.toNat]'hv_nl, hld_nl, ?_⟩
      have hv_cap_le : (v.toNat + 1) * accCap.toNat ≤ nvCap :=
        Nat.mul_le_mul_right accCap.toNat hv_lt
      have hsucc_v : (v.toNat + 1) * accCap.toNat = v.toNat * accCap.toNat + accCap.toNat :=
        Nat.succ_mul v.toNat accCap.toNat
      have hvc_plus_pos : v.toNat * accCap.toNat + accCap.toNat ≤ posWs.length :=
        hposl.symm ▸ hsucc_v ▸ hv_cap_le
      have hvc_plus_neg : v.toNat * accCap.toNat + accCap.toNat ≤ negWs.length :=
        hnegl.symm ▸ hsucc_v ▸ hv_cap_le
      have hvc_lt64 : v.toNat * accCap.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hv_lt)) hnvCap_le)
          (by decide)
      have hpsl := array64_slice workPtr posWs (v.toNat * accCap.toNat) accCap.toNat
        hvc_plus_pos (hposl.symm ▸ hfit8)
      have hnsl := array64_slice negPtr negWs (v.toNat * accCap.toNat) accCap.toNat
        hvc_plus_neg (hnegl.symm ▸ hfit8)
      have hptr_p : workPtr + v * accCap * 8 =
          workPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)) :=
        addr_mul8 workPtr _ (v.toNat * accCap.toNat) (bv64_mul_toNat v accCap hvc_lt64)
      have hptr_n : workPtr + nVars * accCap * 8 + v * accCap * 8 =
          negPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)) := by
        rw [ha_neg]
        exact addr_mul8 negPtr _ (v.toNat * accCap.toNat) (bv64_mul_toNat v accCap hvc_lt64)
      have hpSlot_len : (limbSlot posWs v.toNat accCap.toNat).length = accCap.toNat :=
        limbSlot_length posWs v.toNat accCap.toNat (hposl.symm ▸ hv_cap_le)
      have hnSlot_len : (limbSlot negWs v.toNat accCap.toNat).length = accCap.toNat :=
        limbSlot_length negWs v.toNat accCap.toNat (hnegl.symm ▸ hv_cap_le)
      have hm_cmp : (array64 (workPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)))
            ((posWs.drop (v.toNat * accCap.toNat)).take accCap.toNat) ⋆
          array64 (negPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat)))
            ((negWs.drop (v.toNat * accCap.toNat)).take accCap.toNat) ⋆
          (array64 workPtr (posWs.take (v.toNat * accCap.toNat)) ⋆
           array64 (workPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat + accCap.toNat)))
             (posWs.drop (v.toNat * accCap.toNat + accCap.toNat)) ⋆
           array64 negPtr (negWs.take (v.toNat * accCap.toNat)) ⋆
           array64 (negPtr + BitVec.ofNat 64 (8 * (v.toNat * accCap.toNat + accCap.toNat)))
             (negWs.drop (v.toNat * accCap.toNat + accCap.toNat)) ⋆
           array64 plenPtr plenWs ⋆ array64 nlenPtr nlenWs ⋆ R)) ml := by
        have hm1 := hm
        rw [hpsl, hnsl] at hm1
        exact sep8_chk_in hm1
      rw [hptr_p, hptr_n]
      refine ⟨fun r m' => m' = ml ∧
          r.1 = cmpResult64 (bnSlotVal posWs plenWs v.toNat accCap.toNat)
            (bnSlotVal negWs nlenWs v.toNat accCap.toNat),
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · exact hCmp _ ml _ X ⟨_, _, _,
          by dsimp only [Arg.val]; rw [lfk_getElem_getD0]
             exact Nat.le_trans (hlenOk v.toNat hv_lt).1
               (by rw [← limbSlot, hpSlot_len]; exact Nat.le_refl _),
          by dsimp only [Arg.val]; rw [lfk_getElem_getD0]
             exact Nat.le_trans (hlenOk v.toNat hv_lt).2
               (by rw [← limbSlot, hnSlot_len]; exact Nat.le_refl _),
          hm_cmp,
          ⟨rfl, by dsimp only [Arg.val]; simp only [bnSlotVal, limbSlot, lfk_getElem_getD0]⟩⟩
      · rintro ⟨c, ⟨⟩⟩ m' ⟨hm_eq, hc⟩
        subst m'
        dsimp only at hc
        wp_unfold
        refine ⟨fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun hc0 => ?_⟩
        have hc0' : c = 0#64 := hc0
        have heq_val : bnSlotVal posWs plenWs v.toNat accCap.toNat =
            bnSlotVal negWs nlenWs v.toNat accCap.toNat :=
          eq_of_cmpResult64_zero (hc.symm.trans hc0')
        have hv1 : (v + 1).toNat = v.toNat + 1 :=
          bv64_add1_toNat v (Nat.lt_of_le_of_lt hv_lt hnv64)
        refine ih (v + 1, ()) ml
          (by dsimp only; rw [hv1]; exact Nat.sub_succ_lt_self nVars.toNat v.toNat hv_lt)
          ⟨rfl, hv1 ▸ hv_lt, fun u hu => ?_⟩
        rw [hv1] at hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt' | rfl
        · exact hzero u hlt'
        · unfold accValBn; rw [heq_val, Int.sub_self]
    · have hv_ge : nVars.toNat ≤ v.toNat := le_of_ult_false hge
      exact hQ 1#64 (fun _ u hu => hzero u (Nat.lt_of_lt_of_le hu hv_ge))

end LeanQbe.T.Examples.GrindCheckers.Linarith
