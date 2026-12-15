/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.BuilderFilter2`: Sigma-Cap, Spike-Mask & Banded-Cholesky WP Proofs

Proves pure memory-safety + termination WP theorems (`<= std3`, zero `sorry`) for the last `2`
filter/Cholesky Part-B functions of `bwen_spectral_cond.h`, re-exported by `BuilderFilter`:
1. `bwen_sc_cap_sigma_and_spikes_wp`
2. `bwen_sc_form_normal_and_chol_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter2

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Shared BitVec & Array Framing Helpers -/
private theorem bv64_toNat_0 : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_1 : ((1 : BitVec 64)).toNat = 1 := rfl
private theorem bv64_toNat_2 : ((2 : BitVec 64)).toNat = 2 := rfl
private theorem bv64_toNat_3 : ((3 : BitVec 64)).toNat = 3 := rfl
private theorem bv64_toNat_7 : ((7 : BitVec 64)).toNat = 7 := rfl
private theorem bv64_toNat_32 : ((32 : BitVec 64)).toNat = 32 := rfl
private theorem bv64_toNat_64 : ((64 : BitVec 64)).toNat = 64 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv64_toNat_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem bv64_add_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bv64_sub_small {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem bv64_mul_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
private theorem mul_succ_le_of_lt {a b k : Nat} (h : a < b) : a * k + k ≤ b * k := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k h
private theorem bv_inc_tot {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 65 * 1048576) :
    (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt hn (by decide)))
private theorem bv_inc_n {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 1048576) :
    (x + 1).toNat = x.toNat + 1 := bv_inc_tot hx (Nat.le_trans hn (by decide))
private theorem dec_sub {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : n - (t + 1).toNat < n - t.toNat :=
  h1 ▸ Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)
private theorem inc_le {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : (t + 1).toNat ≤ n := h1 ▸ ht
private theorem dec_sub_n {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 1048576) :
    n - (t + 1).toNat < n - t.toNat := dec_sub (bv_inc_n ht hn) ht
private theorem inc_le_n {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 1048576) :
    (t + 1).toNat ≤ n := inc_le (bv_inc_n ht hn) ht
private theorem dec_sub_tot {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65 * 1048576) :
    n - (t + 1).toNat < n - t.toNat := dec_sub (bv_inc_tot ht hn) ht
private theorem inc_le_tot {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65 * 1048576) :
    (t + 1).toNat ≤ n := inc_le (bv_inc_tot ht hn) ht
private theorem add_two_mul_self (n : Nat) : 2 * n + n = 3 * n := by rw [Nat.succ_mul 2 n]
private theorem len_drop_take {α : Type} {xs : List α} {a b : Nat} (h : a + b ≤ xs.length) :
    ((xs.drop a).take b).length = b := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem n_le_mul_succ {b n L : Nat} (h : (b + 1) * n ≤ L) : n ≤ L :=
  Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.succ_pos b)) h
private theorem sub_sub_comm1 (n j : Nat) : n - 1 - j = n - (j + 1) := by
  rw [Nat.sub_sub, Nat.add_comm 1 j]
private theorem sub_lt_of_lt_add_succ {c1 c2 b : Nat} (hlo : c1 ≤ c2) (hhi : c2 < c1 + b + 1) :
    c2 - c1 ≤ b :=
  Nat.le_of_lt_succ (Nat.sub_lt_left_of_lt_add hlo ((Nat.add_assoc c1 b 1).symm ▸ hhi))
private theorem band_row_bd {d b n L : Nat} (hd : d ≤ b) (hL : (b + 1) * n ≤ L) : d * n + n ≤ L :=
  Nat.le_trans (Nat.succ_mul d n ▸ Nat.mul_le_mul_right n (Nat.add_le_add_right hd 1)) hL
private theorem bv_mul_n_eq {d nBV : BitVec 64} (hd : d.toNat ≤ 65) (hn : nBV.toNat ≤ 1048576) :
    (d * nBV).toNat = d.toNat * nBV.toNat :=
  bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul hd hn) (by decide))
private theorem bv_add_add1 {a b : BitVec 64} (ha : a.toNat ≤ 1048576) (hb : b.toNat ≤ 64) :
    (a + b + 1).toNat = a.toNat + b.toNat + 1 := by
  have hab : a.toNat + b.toNat ≤ 1048576 + 64 := Nat.add_le_add ha hb
  have h1a := bv64_add_small (a := a) (b := b) (Nat.lt_of_le_of_lt hab (by decide))
  rw [bv64_add_small (h1a.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hab 1) (by decide)),
    h1a, bv64_toNat_1]
private theorem ite_sub_add_ge {j0 i m : Nat} (h : j0 = if m < i then i - m else 0) :
    i ≤ j0 + m := by
  by_cases hlt : m < i
  · rw [ite_eq_left hlt] at h; rw [h, Nat.sub_add_cancel (Nat.le_of_lt hlt)]; exact Nat.le_refl _
  · rw [ite_eq_right hlt] at h; rw [h, Nat.zero_add]; exact Nat.le_of_not_lt hlt
private theorem ite_sub_le_min {j0 j1 i m n : Nat}
    (h0 : j0 = if m < i then i - m else 0) (h1 : j1 = min n (i + m + 1)) (hi : i < n) :
    j0 ≤ j1 := by
  rw [h1]; refine Nat.le_min.mpr ⟨?_, ?_⟩
  · by_cases hlt : m < i
    · rw [ite_eq_left hlt] at h0; exact h0 ▸ Nat.le_trans (Nat.sub_le i m) (Nat.le_of_lt hi)
    · rw [ite_eq_right hlt] at h0; exact h0 ▸ Nat.zero_le _
  · by_cases hlt : m < i
    · rw [ite_eq_left hlt] at h0
      exact h0 ▸ Nat.le_trans (Nat.sub_le i m) (Nat.le_trans (Nat.le_add_right i m) (Nat.le_succ _))
    · rw [ite_eq_right hlt] at h0; exact h0 ▸ Nat.zero_le _
private theorem chol_j_s_bounds {nBV bBV dm r s : BitVec 64} {L : Nat}
    (hnMax : nBV.toNat ≤ 1048576) (hbLe : bBV.toNat ≤ 64) (hdmB : dm.toNat ≤ bBV.toNat)
    (hlL : (bBV.toNat + 1) * nBV.toNat ≤ L) (hrInc : (r + 1).toNat = r.toNat + 1)
    (hrem : (dm - r).toNat = dm.toNat - r.toNat) (hsLt : s.toNat < dm.toNat - r.toNat) :
    (s + 1).toNat = s.toNat + 1 ∧ s.toNat * nBV.toNat + nBV.toNat ≤ L ∧
    (r.toNat + 1 + s.toNat) * nBV.toNat + nBV.toNat ≤ L ∧
    (s * nBV).toNat = s.toNat * nBV.toNat ∧ (r + 1 + s).toNat = r.toNat + 1 + s.toNat ∧
    ((r + 1 + s) * nBV).toNat = (r.toNat + 1 + s.toNat) * nBV.toNat := by
  have hdm64 : dm.toNat ≤ 64 := Nat.le_trans hdmB hbLe
  have hsB : s.toNat ≤ bBV.toNat :=
    Nat.le_trans (Nat.le_of_lt hsLt) (Nat.le_trans (Nat.sub_le _ _) hdmB)
  have hrsLe : r.toNat + 1 + s.toNat ≤ dm.toNat := by
    have h1 := Nat.add_lt_of_lt_sub' hsLt
    rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]; exact h1
  have hr1s : (r + 1 + s).toNat = r.toNat + 1 + s.toNat := by
    have h := Nat.lt_of_le_of_lt (Nat.le_trans hrsLe hdm64) (by decide : 64 < 2 ^ 64)
    rw [bv64_add_small (hrInc.symm ▸ h), hrInc]
  have hsInc := bv_inc_n (hrem.symm ▸ hsLt)
    (hrem.symm ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hdm64 (by decide)))
  exact ⟨hsInc, band_row_bd hsB hlL, band_row_bd (Nat.le_trans hrsLe hdmB) hlL,
    bv_mul_n_eq (Nat.le_trans (Nat.le_trans hsB hbLe) (by decide)) hnMax, hr1s,
    hr1s ▸ bv_mul_n_eq (hr1s ▸ Nat.le_trans hrsLe (Nat.le_trans hdm64 (by decide))) hnMax⟩
private theorem chol_m_c2_bounds {nBV bBV c1 c2 c2m : BitVec 64} {L : Nat}
    (hnMax : nBV.toNat ≤ 1048576) (hbLe : bBV.toNat ≤ 64)
    (hmL : (bBV.toNat + 1) * nBV.toNat ≤ L) (hc1N : c1.toNat < nBV.toNat)
    (hc2Lo : c1.toNat ≤ c2.toNat) (hc2Lt : c2.toNat < c2m.toNat)
    (hc2mC1 : c2m.toNat ≤ c1.toNat + bBV.toNat + 1) :
    (c2 - c1).toNat = c2.toNat - c1.toNat ∧
    (c2.toNat - c1.toNat) * nBV.toNat + nBV.toNat ≤ L ∧
    ((c2 - c1) * nBV + c1).toNat = (c2.toNat - c1.toNat) * nBV.toNat + c1.toNat ∧
    (c2.toNat - c1.toNat) * nBV.toNat + c1.toNat + 1 ≤ L := by
  have hsub : (c2 - c1).toNat = c2.toNat - c1.toNat := bv64_sub_small hc2Lo
  have hdiffLe : c2.toNat - c1.toNat ≤ bBV.toNat :=
    sub_lt_of_lt_add_succ hc2Lo (Nat.lt_of_lt_of_le hc2Lt hc2mC1)
  have hdnBd : (c2.toNat - c1.toNat) * nBV.toNat + nBV.toNat ≤ L := band_row_bd hdiffLe hmL
  have hdn65 := Nat.mul_le_mul
    (Nat.le_trans (Nat.le_trans hdiffLe hbLe) (by decide : 64 ≤ 65)) hnMax
  have hdnM : ((c2 - c1) * nBV).toNat = (c2.toNat - c1.toNat) * nBV.toNat :=
    hsub ▸ bv_mul_n_eq (hsub ▸ Nat.le_trans (Nat.le_trans hdiffLe hbLe) (by decide)) hnMax
  have hsum := Nat.add_le_add hdn65 (Nat.le_trans (Nat.le_of_lt hc1N) hnMax)
  have hidxM : ((c2 - c1) * nBV + c1).toNat = (c2.toNat - c1.toNat) * nBV.toNat + c1.toNat := by
    rw [bv64_add_small (hdnM.symm ▸ Nat.lt_of_le_of_lt hsum (by decide)), hdnM]
  have hidxBd : (c2.toNat - c1.toNat) * nBV.toNat + c1.toNat + 1 ≤ L := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hc1N _) hdnBd
  exact ⟨hsub, hdnBd, hidxM, hidxBd⟩
private theorem bv64_and_lo32 (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
private theorem bv64_ushr_nat (x : BitVec 64) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem bv64_and_255 (x : BitVec 64) : (x &&& 255#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
private theorem bv64_mul8_eq (k : BitVec 64) {n : Nat} (hk : k.toNat = n) :
    k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hk, BitVec.toNat_ofNat, show ((8 : BitVec 64)).toNat = 8 from rfl,
    Nat.mul_comm]
private theorem bv64_add_mul8_eq (base a b : BitVec 64) {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) :
    base + a * (8 : BitVec 64) + b * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * (na + nb)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, ha, hb, BitVec.toNat_ofNat,
    show ((8 : BitVec 64)).toNat = 8 from rfl,
    show na * 8 % 2 ^ 64 = (8 * na) % 2 ^ 64 by rw [Nat.mul_comm],
    show nb * 8 % 2 ^ 64 = (8 * nb) % 2 ^ 64 by rw [Nat.mul_comm], ← Nat.add_mod, ← Nat.mul_add]
private theorem array64_slice_split (base : BitVec 64) (xs : List (BitVec 64))
    (off len : Nat) (h : off + len ≤ xs.length) :
    array64 base xs =
      (array64 base (xs.take off) ⋆
        array64 (base + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))) := by
  rw [array64_split_at base xs off (le_of_add_le_left h),
    array64_split_add base (xs.drop off) off len
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h),
    List.drop_drop, sep_assoc]
private theorem array64_slice_join (base : BitVec 64) {off len : Nat}
    (l0 l1 l2 : List (BitVec 64)) (h0 : l0.length = off) (h1 : l1.length = len) :
    (array64 base l0 ⋆ array64 (base + BitVec.ofNat 64 (8 * off)) l1 ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + len))) l2) =
      array64 base (l0 ++ l1 ++ l2) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, h0, h1, sep_assoc]
private theorem cell_rejoin {base cellPtr : BitVec 64} {idx : Nat}
    {xs pk : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hidx : idx + 1 ≤ xs.length) (hpk : pk.length = 1)
    (hptr : base + BitVec.ofNat 64 (8 * idx) = cellPtr)
    (hm : (array64 base (xs.take idx) ⋆
      (array64 cellPtr pk ⋆
        (array64 (base + BitVec.ofNat 64 (8 * (idx + 1))) (xs.drop (idx + 1)) ⋆ R))) m) :
    ∃ xs' : List (BitVec 64), xs'.length = xs.length ∧ (array64 base xs' ⋆ R) m := by
  have hpreL : (xs.take idx).length = idx := List.length_take_of_le (le_of_add_le_left hidx)
  refine ⟨xs.take idx ++ pk ++ xs.drop (idx + 1), by
    rw [List.length_append, List.length_append, hpreL, hpk, List.length_drop,
      Nat.add_sub_of_le hidx], ?_⟩
  rw [← array64_slice_join base (xs.take idx) pk (xs.drop (idx + 1)) hpreL hpk, hptr]
  exact sep_cast hm (by sep_perm)
private theorem array64_split2_n (p : BitVec 64) (xs : List (BitVec 64)) (n : Nat)
    (h : 2 * n ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take n) ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) ((xs.drop n).take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (2 * n))) (xs.drop (2 * n))) := by
  have hnn : n + n = 2 * n := (Nat.two_mul n).symm
  rw [array64_split_at p xs n (le_of_add_le_left (hnn ▸ h)), array64_split_add p (xs.drop n) n n
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (hnn ▸ h)),
    List.drop_drop, hnn, sep_assoc]
private theorem array64_join2_n (p : BitVec 64) {n : Nat} (a b c : List (BitVec 64))
    (ha : a.length = n) (hb : b.length = n) :
    (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) b ⋆
      array64 (p + BitVec.ofNat 64 (8 * (2 * n))) c) = array64 p (a ++ b ++ c) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, ha, hb, (Nat.two_mul n).symm, sep_assoc]
private theorem array64_split3_n (p : BitVec 64) (xs : List (BitVec 64)) (n : Nat)
    (h : 3 * n ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take n) ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) ((xs.drop n).take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (2 * n))) ((xs.drop (2 * n)).take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (3 * n))) (xs.drop (3 * n))) := by
  have h3n : 2 * n + n = 3 * n := add_two_mul_self n
  rw [array64_split2_n p xs n (le_of_add_le_left (h3n ▸ h)),
    array64_split_add p (xs.drop (2 * n)) (2 * n) n
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (h3n ▸ h)),
    List.drop_drop, h3n]
  sep_perm
private theorem array64_join3_n (p : BitVec 64) {n : Nat} (a b c d : List (BitVec 64))
    (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) :
    (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) b ⋆
      array64 (p + BitVec.ofNat 64 (8 * (2 * n))) c ⋆
      array64 (p + BitVec.ofNat 64 (8 * (3 * n))) d) = array64 p (a ++ b ++ c ++ d) := by
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, ha, hb, hc, (Nat.two_mul n).symm, add_two_mul_self n, sep_assoc]

/-! ## 2. `bwen_sc_cap_sigma_and_spikes_wp` -/
private def CapState (outPtr maskPtr scrPtr d2Ptr sbPtr yPtr : BitVec 64) (n : Nat)
    (yws : List (BitVec 64)) (Rcap : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ sigO maskO s0 s1 s2 : List (BitVec 64),
    sigO.length = n ∧ maskO.length = n ∧ s0.length = n ∧ s1.length = n ∧ s2.length = n ∧
    (array64 outPtr sigO ⋆ array64 maskPtr maskO ⋆ array64 scrPtr s0 ⋆ array64 d2Ptr s1 ⋆
      array64 sbPtr s2 ⋆ array64 yPtr yws ⋆ Rcap) m
private theorem wp_call_sort {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {a1 a2 : Arg Val i64} {ptr nBV : BitVec 64} {k : Tup Val [] → Expr Val Cont [.bool]}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : a1.val = ptr) (h2 : a2.val = nBV)
    (hnMax : nBV.toNat ≤ 1048576) (hL : xs.length = nBV.toNat)
    (hm : (array64 ptr xs ⋆ R) m)
    (hk : ∀ (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = nBV.toNat → (array64 ptr xs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call («as» := [i64, i64]) (bs := []) "bwen_sc_sort_f64" (a1, a2, ()) k) m := by
  refine call_step (S := bwenScSortF64Spec) hSort ⟨fun _ => hk xs m hL hm, fun _ _ => ?_⟩
  exact ⟨h2.symm ▸ hnMax, xs, R, h1 ▸ hm, h2 ▸ hL,
    fun xs' m' hL' hm' => hk xs' m' (h2 ▸ hL') (h1 ▸ hm')⟩
private c0_subexpr! capSigInSub from bwen_sc_cap_sigma_and_spikes_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT]
private theorem cap_sig_in_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {sigPtr outPtr scrPtr nBV maskPtr effCap : BitVec 64} {J : Tup Cont [[i64]]}
    {sigWs sigO0 maskO0 s00 : List (BitVec 64)} {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hsigL : nBV.toNat ≤ sigWs.length)
    (hso0 : sigO0.length = nBV.toNat) (hmo0 : maskO0.length = nBV.toNat)
    (hs00 : s00.length = nBV.toNat)
    (hm0 : (array64 outPtr sigO0 ⋆ array64 maskPtr maskO0 ⋆ array64 scrPtr s00 ⋆
      array64 sigPtr sigWs ⋆ Rrest) m0)
    (hJ : ∀ (i : BitVec 64) (sigO maskO s0 : List (BitVec 64)) (m' : Mem 64),
      sigO.length = nBV.toNat → maskO.length = nBV.toNat → s0.length = nBV.toNat →
      (array64 outPtr sigO ⋆ array64 maskPtr maskO ⋆ array64 scrPtr s0 ⋆
        array64 sigPtr sigWs ⋆ Rrest) m' → J.1 (i, ()) m') :
    wp Γ Q X (capSigInSub sigPtr outPtr scrPtr nBV maskPtr effCap J) m0 := by
  unfold capSigInSub; have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1; have hmid := bv64_ushr_nat nBV 1
  have hnAnd1 : (nBV &&& (1 : BitVec 64)).toNat = nBV.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  sym =>
    floop_inv (inv := fun (i, ()) ml =>
        i.toNat ≤ nBV.toNat ∧ ∃ s0 : List (BitVec 64), s0.length = nBV.toNat ∧
          (array64 outPtr sigO0 ⋆ array64 maskPtr maskO0 ⋆ array64 scrPtr s0 ⋆
            array64 sigPtr sigWs ⋆ Rrest) ml)
      (μ := fun (i, ()) => nBV.toNat - i.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, s00, hs00, hm0⟩
    · ftactic =>
        rename_i ml ihi hiLe s0 hs0L hml
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < nBV.toNat := by assumption
              have hiInc := bv_inc_n hiLt hnMax
              sym =>
                fjoin_same
                · fsteps_nogrp
                  · tactic => exact dec_sub hiInc hiLt
                  · tactic =>
                      refine ⟨inc_le hiInc hiLt, _, ?_, sep_cast (by assumption) (by fperm)⟩
                      exact Eq.trans (by assumption) hs0L
                · fsteps_nogrp
          · ftactic =>
              refine wp_call_sort hSort rfl rfl hnMax hs0L (sep_cast hml (by fperm))
                fun s0' m1 hs0' hm1 => ?_
              have hm1' : (array64 outPtr sigO0 ⋆ array64 maskPtr maskO0 ⋆ array64 scrPtr s0' ⋆
                  array64 sigPtr sigWs ⋆ Rrest) m1 := sep_cast hm1 (by fperm)
              clear hm1
              sym =>
                fsteps_nogrp
                fjoin_same
                · fjoin_same
                  · fsteps_nogrp
                    floop_inv (inv := fun (i, ()) m2 =>
                        i.toNat ≤ nBV.toNat ∧ ∃ sigO maskO : List (BitVec 64),
                          sigO.length = nBV.toNat ∧ maskO.length = nBV.toNat ∧
                          (array64 outPtr sigO ⋆ array64 maskPtr maskO ⋆ array64 scrPtr s0' ⋆
                            array64 sigPtr sigWs ⋆ Rrest) m2)
                      (μ := fun (i, ()) => nBV.toNat - i.toNat)
                    · fjump; tactic => exact ⟨Nat.zero_le _, sigO0, maskO0, hso0, hmo0, hm1'⟩
                    · ftactic =>
                        rename_i m2 ihi2 hiLe2 sigO maskO hsoL hmoL hm2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hiLt : i.toNat < nBV.toNat := by assumption
                              have hiInc := bv_inc_n hiLt hnMax
                              sym =>
                                fjoin_same
                                · fjoin_same
                                  · fsteps_nogrp
                                    · tactic => exact dec_sub hiInc hiLt
                                    · tactic =>
                                        refine ⟨inc_le hiInc hiLt, _, _, ?_, ?_,
                                          sep_cast (by assumption) (by fperm)⟩
                                        · exact Eq.trans (by assumption) hsoL
                                        · exact Eq.trans (by assumption) hmoL
                                  · fsteps_nogrp
                                · fsteps_nogrp
                          · tactic => exact hJ i sigO maskO s0' m2 hsoL hmoL hs0' hm2
                  · fsteps_nogrp
                · fsteps_nogrp
private def SpikeTailState (maskPtr scrPtr d2Ptr sbPtr : BitVec 64) (n : Nat)
    (Rtail : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ maskO s0 s1 s2 : List (BitVec 64),
    maskO.length = n ∧ s0.length = n ∧ s1.length = n ∧ s2.length = n ∧
    (array64 maskPtr maskO ⋆ array64 scrPtr s0 ⋆ array64 d2Ptr s1 ⋆ array64 sbPtr s2 ⋆ Rtail) m
private c0_subexpr! capSpikeSub from bwen_sc_cap_sigma_and_spikes_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0]
private c0_subexpr! capSpikeTailSub from capSpikeSub at
  [to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   after_call "bwen_sc_sort_f64" 1]
private c0_subexpr! capSpikeEndSub from capSpikeTailSub at
  [body 0, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF, after_call "bwen_sc_sort_f64" 1]
private theorem cap_spike_end_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {scrPtr nBV maskPtr d2Ptr sbPtr madM : BitVec 64}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hn7 : 7 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576)
    (hSt0 : SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m0)
    (hQ : ∀ m', SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m' → Q (true, ()) m') :
    wp Γ Q X (capSpikeEndSub scrPtr nBV maskPtr d2Ptr sbPtr madM) m0 := by
  unfold capSpikeEndSub; have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1; have hmid := bv64_ushr_nat nBV 1
  have hnAnd1 : (nBV &&& (1 : BitVec 64)).toNat = nBV.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  rcases hSt0 with ⟨maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
  sym =>
    fsteps_nogrp
    fjoin_same
    · fsteps_nogrp
      fjoin_same
      · floop_inv (inv := fun (i, _, ()) m4 => m4 = m0 ∧ i.toNat ≤ nBV.toNat)
          (μ := fun (i, _, ()) => nBV.toNat - i.toNat)
        · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
        · ftactic =>
            rename_i ih3 hiLe3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hiLt : i.toNat < nBV.toNat := by assumption
                  have hiInc := bv_inc_n hiLt hnMax
                  sym =>
                    fjoin_same
                    · fsteps_nogrp
                      · tactic => exact dec_sub hiInc hiLt
                      · tactic => exact ⟨rfl, inc_le hiInc hiLt⟩
                    · fsteps_nogrp
              · fjoin (fun (_, ()) m5 =>
                  SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m5)
                · ftactic =>
                    rename_i m5 hSt5
                    sym =>
                      fsteps_nogrp
                      tactic => exact hSt5
                · fsteps_nogrp
                  fjoin_same
                  · fsteps_nogrp
                    · floop_inv
                        (inv := fun (i, ()) m5 =>
                          i.toNat ≤ nBV.toNat ∧
                          SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m5)
                        (μ := fun (i, ()) => nBV.toNat - i.toNat)
                      · fjump
                        tactic => exact ⟨Nat.zero_le _, maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
                      · ftactic =>
                          rename_i m5 ih5 hiLe5 hSt5
                          rcases hSt5 with ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hiLt : i.toNat < nBV.toNat := by assumption
                                have hiInc := bv_inc_n hiLt hnMax
                                sym =>
                                  fjoin0 (SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail)
                                  · ftactic =>
                                      rename_i m6 hS6
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact dec_sub hiInc hiLt
                                        · tactic => exact ⟨inc_le hiInc hiLt, hS6⟩
                                  · fsteps_nogrp
                                    · tactic =>
                                        refine ⟨_, s05, s15, s25, ?_, hs05, hs15, hs25,
                                          sep_cast (by assumption) (by fperm)⟩
                                        exact Eq.trans (by assumption) hmo5
                                    · tactic =>
                                        exact ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                                    · tactic =>
                                        exact ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                            · tactic => exact ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                    · tactic => exact ⟨maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
                  · fsteps_nogrp
      · fsteps_nogrp
    · fsteps_nogrp
private theorem cap_spike_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {scrPtr nBV maskPtr d2Ptr sbPtr : BitVec 64}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hn7 : 7 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576)
    (hSt0 : SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m0)
    (hQ : ∀ m', SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m' → Q (true, ()) m') :
    wp Γ Q X (capSpikeTailSub scrPtr nBV maskPtr d2Ptr sbPtr) m0 := by
  unfold capSpikeTailSub; have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1; have hmid := bv64_ushr_nat nBV 1
  have hnAnd1 : (nBV &&& (1 : BitVec 64)).toNat = nBV.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  rcases hSt0 with ⟨maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
  sym =>
    fsteps_nogrp
    fjoin_same
    · fsteps_nogrp
      fjoin_same
      · floop_inv
          (inv := fun (i, ()) m2 =>
            i.toNat ≤ nBV.toNat ∧ SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m2)
          (μ := fun (i, ()) => nBV.toNat - i.toNat)
        · fjump; tactic => exact ⟨Nat.zero_le _, maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
        · ftactic =>
            rename_i m2 ihi2 hiLe2 hSt2
            rcases hSt2 with ⟨maskO2, s02, s12, s22, hmo2, hs02, hs12, hs22, hm2⟩
            sym =>
              fsteps_nogrp
              · tactic => exact dec_sub_n (by assumption) hnMax
              · tactic =>
                  refine ⟨inc_le_n (by assumption) hnMax, maskO2, s02, s12, _, hmo2, hs02, hs12,
                    ?_, sep_cast (by assumption) (by fperm)⟩
                  exact Eq.trans (by assumption) hs22
              · ftactic =>
                  refine wp_call_sort hSort (ptr := sbPtr) (nBV := nBV) rfl rfl hnMax hs22
                    (sep_cast hm2 (by fperm)) fun s23 m3 hs23 hm3 => ?_
                  exact cap_spike_end_wp hn7 hnMax
                    ⟨maskO2, s02, s12, s23, hmo2, hs02, hs12, hs23, sep_cast hm3 (by fperm)⟩ hQ
      · fsteps_nogrp
    · fsteps_nogrp
private theorem cap_spike_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {yPtr scrPtr nBV outPtr maskPtr : BitVec 64} {doSp shByp : Bool}
    {yws : List (BitVec 64)} {Rcap : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hyLen : nBV.toNat ≤ yws.length)
    (hSt0 : CapState outPtr maskPtr scrPtr (scrPtr + nBV * 8) (scrPtr + 2 * nBV * 8)
      yPtr nBV.toNat yws Rcap m0)
    (hQ : ∀ m', CapState outPtr maskPtr scrPtr (scrPtr + nBV * 8) (scrPtr + 2 * nBV * 8)
      yPtr nBV.toNat yws Rcap m' → Q (true, ()) m') :
    wp Γ Q X (capSpikeSub yPtr scrPtr nBV doSp shByp maskPtr) m0 := by
  unfold capSpikeSub
  let d2Ptr := scrPtr + nBV * 8; let sbPtr := scrPtr + 2 * nBV * 8
  have h0 := bv64_toNat_0; have h1 := bv64_toNat_1; have h2 := bv64_toNat_2; have h7 := bv64_toNat_7
  sym =>
    fsteps_nogrp
    · tactic => exact hSt0
    · tactic => exact hSt0
    · ftactic =>
        have hn7 : 7 ≤ nBV.toNat := Nat.le_of_not_lt (by assumption)
        sym =>
          fsteps_nogrp
          floop_inv (inv := fun (i, ()) ml =>
              i.toNat ≤ nBV.toNat ∧
              CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap ml)
            (μ := fun (i, ()) => nBV.toNat - i.toNat)
          · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
          · ftactic =>
              rename_i ml ihi hiLe hSt
              rcases hSt with ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hml⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < nBV.toNat := by assumption
                    have hiInc := bv_inc_n hiLt hnMax
                    sym =>
                      fjoin_same (fun (im2 : BitVec 64) => im2.toNat < nBV.toNat)
                      · ftactic =>
                          rename_i im2 him2
                          sym =>
                            fjoin_same (fun (im1 : BitVec 64) => im1.toNat < nBV.toNat)
                            · ftactic =>
                                rename_i im1 him1
                                sym =>
                                  fjoin_same (fun (ip1 : BitVec 64) => ip1.toNat < nBV.toNat)
                                  · ftactic =>
                                      rename_i ip1 hip1
                                      sym =>
                                        fjoin_same (fun (ip2 : BitVec 64) => ip2.toNat < nBV.toNat)
                                        · ftactic =>
                                            rename_i ip2 hip2
                                            sym =>
                                              fsteps_nogrp
                                              fjoin_same
                                              · fjoin_same
                                                · fjoin_same
                                                  · fjoin_same
                                                    · fsteps_nogrp
                                                      · tactic => exact dec_sub hiInc hiLt
                                                      · tactic =>
                                                          refine ⟨inc_le hiInc hiLt, sigO,
                                                            maskO, _, _, _, hsoL, hmoL, ?_, ?_, ?_,
                                                            sep_cast (by assumption) (by fperm)⟩
                                                          · exact Eq.trans (by assumption) hs0L
                                                          · exact Eq.trans (by assumption) hs1L
                                                          · exact Eq.trans (by assumption) hs2L
                                                    · fsteps_nogrp
                                                  · fsteps_nogrp
                                                · fsteps_nogrp
                                              · fsteps_nogrp
                                        · fsteps_nogrp
                                          · tactic =>
                                              have hadd := bv64_add_small (a := i) (b := 2)
                                                (Nat.lt_of_le_of_lt
                                                  (Nat.add_le_add (Nat.le_trans (Nat.le_of_lt hiLt)
                                                    hnMax) (Nat.le_refl 2)) (by decide))
                                              rw [hadd, h2]; exact by assumption
                                          · tactic =>
                                              rw [bv64_sub_small (a := nBV) (b := 1) hn1, h1]
                                              exact Nat.sub_lt hn1 (by decide)
                                  · fsteps_nogrp
                                    · tactic => rw [hiInc]; exact by assumption
                                    · tactic =>
                                        rw [bv64_sub_small (a := nBV) (b := 1) hn1, h1]
                                        exact Nat.sub_lt hn1 (by decide)
                            · fsteps_nogrp
                              · tactic =>
                                  rw [bv64_sub_small (a := i) (b := 1) (by assumption), h1]
                                  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt
                              · tactic => exact hn1
                      · fsteps_nogrp
                        · tactic =>
                            rw [bv64_sub_small (a := i) (b := 2) (by assumption), h2]
                            exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt
                        · tactic => exact hn1
                · ftactic =>
                    refine wp_call_sort hSort (ptr := sbPtr) (nBV := nBV) rfl rfl hnMax hs2L
                      (sep_cast hml (by fperm)) fun s2' m1 hs2L' hm1 => ?_
                    exact cap_spike_tail_wp hSort hn7 hnMax
                      (Rtail := array64 outPtr sigO ⋆ array64 yPtr yws ⋆ Rcap)
                      ⟨maskO, s0, s1, s2', hmoL, hs0L, hs1L, hs2L', sep_cast hm1 (by fperm)⟩
                      fun m' ⟨maskO', s0', s1', s2'', hmo', hs0', hs1', hs2'', hm'⟩ =>
                        hQ m' ⟨sigO, maskO', s0', s1', s2'', hsoL, hmo', hs0', hs1', hs2'',
                          sep_cast hm' (by fperm)⟩
    · tactic => exact hSt0

public theorem bwen_sc_cap_sigma_and_spikes_wp (Γ : Env)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec) :
    ∀ xs m Q X, bwenScCapSigmaAndSpikesSpec xs m Q X →
      Func.wp Γ bwen_sc_cap_sigma_and_spikes_body xs m Q X := by
  rintro ⟨yPtr, sigPtr, nFlags, capRatio, outPtr, scrPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_cap_sigma_and_spikes_body; have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1; have h2 := bv64_toNat_2
  have hMax := bv64_toNat_maxDim; have hnDef := bv64_and_lo32 nFlags
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic =>
        have hEq : (nFlags &&& 0xFFFFFFFF#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hEq]; rfl))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (hnDef.symm ▸ by assumption))))
    · ftactic =>
        have hYNe : yPtr ≠ 0#64 := by assumption
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ (nFlags &&& 0xFFFFFFFF#64).toNat := bv64_toNat_ne_zero (by assumption)
        have hnMax : (nFlags &&& 0xFFFFFFFF#64).toNat ≤ bwenMaxDim := hnDef.symm ▸ by assumption
        obtain ⟨yws, sigWs, ows0, sws0, R, hm0, hyLen, hsigLen, hoLen, hsLen, hQ⟩ :=
          hGood hYNe hOutNe hScrNe hn1 hnMax
        unfold bwenMaxDim at hnMax
        let nBV : BitVec 64 := nFlags &&& 0xFFFFFFFF#64
        have hnBVeq : nBV.toNat = nFlags.toNat % 2 ^ 32 := hnDef; have hn1' : 1 ≤ nBV.toNat := hn1
        have hnMax' : nBV.toNat ≤ 1048576 := hnMax
        have h2nBV : ((2 : BitVec 64) * nBV).toNat = 2 * nBV.toNat :=
          bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnMax') (by decide))
        let maskPtr : BitVec 64 := outPtr + nBV * 8; let d2Ptr : BitVec 64 := scrPtr + nBV * 8
        let sbPtr : BitVec 64 := scrPtr + 2 * nBV * 8
        have hmaskPtr : outPtr + BitVec.ofNat 64 (8 * nBV.toNat) = maskPtr := by
          dsimp only [maskPtr]; rw [bv64_mul8_eq nBV rfl]
        have hd2Ptr : scrPtr + BitVec.ofNat 64 (8 * nBV.toNat) = d2Ptr := by
          dsimp only [d2Ptr]; rw [bv64_mul8_eq nBV rfl]
        have hsbPtr : scrPtr + BitVec.ofNat 64 (8 * (2 * nBV.toNat)) = sbPtr := by
          dsimp only [sbPtr]; rw [bv64_mul8_eq (2 * nBV) h2nBV]
        let outRest := ows0.drop (2 * nBV.toNat); let scrRest := sws0.drop (3 * nBV.toNat)
        let Rbase : Mem 64 → Prop :=
          array64 (outPtr + BitVec.ofNat 64 (8 * (2 * nBV.toNat))) outRest ⋆
            array64 (scrPtr + BitVec.ofNat 64 (8 * (3 * nBV.toNat))) scrRest ⋆ R
        let Rcap : Mem 64 → Prop := (if sigPtr = 0#64 then emp else array64 sigPtr sigWs) ⋆ Rbase
        have h2nn : nBV.toNat + nBV.toNat = 2 * nBV.toNat := (Nat.two_mul _).symm
        have h3nn : 2 * nBV.toNat + nBV.toNat = 3 * nBV.toNat := add_two_mul_self _
        have hSt0 : CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap mem := by
          have hs2 : 2 * nBV.toNat ≤ sws0.length := le_of_add_le_left (h3nn ▸ hsLen)
          refine ⟨ows0.take nBV.toNat, (ows0.drop nBV.toNat).take nBV.toNat,
            sws0.take nBV.toNat, (sws0.drop nBV.toNat).take nBV.toNat,
            (sws0.drop (2 * nBV.toNat)).take nBV.toNat,
            List.length_take_of_le (le_of_add_le_left (h2nn ▸ hoLen)),
            len_drop_take (h2nn ▸ hoLen),
            List.length_take_of_le (le_of_add_le_left (h2nn ▸ hs2)),
            len_drop_take (h2nn ▸ hs2), len_drop_take (h3nn ▸ hsLen), ?_⟩
          rw [array64_split2_n outPtr ows0 nBV.toNat hoLen,
            array64_split3_n scrPtr sws0 nBV.toNat hsLen, hmaskPtr, hd2Ptr, hsbPtr] at hm0
          exact sep_cast hm0 (by dsimp only [Rcap, Rbase]; fperm)
        have hCapQ : ∀ m', CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap m' →
            Q (true, ()) m' := by
          rintro m' ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hm'⟩
          refine hQ true (sigO ++ maskO ++ outRest) (s0 ++ s1 ++ s2 ++ scrRest) m'
            (by simp only [List.length_append, hsoL, hmoL, outRest, List.length_drop, h2nn]
                exact Nat.add_sub_of_le hoLen)
            (by simp only [List.length_append, hs0L, hs1L, hs2L, scrRest, List.length_drop, h2nn,
                  h3nn]
                exact Nat.add_sub_of_le hsLen)
            ?_
          rw [← array64_join2_n outPtr sigO maskO outRest hsoL hmoL,
            ← array64_join3_n scrPtr s0 s1 s2 scrRest hs0L hs1L hs2L,
            hmaskPtr, hd2Ptr, hsbPtr]
          exact sep_cast hm' (by dsimp only [Rcap, Rbase]; fperm)
        sym =>
          fsteps_nogrp
          fjoin_same
          · fjoin (fun (_, ()) m1 =>
              CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap m1)
            · ftactic =>
                rename_i m1 hSt1
                exact cap_spike_wp hSort hn1' hnMax' hyLen hSt1 hCapQ
            · fsteps_nogrp
              · ftactic =>
                  have hSigNe : sigPtr ≠ 0#64 := by assumption
                  have hsInL := hsigLen hSigNe
                  rcases hSt0 with ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hm⟩
                  have hRcapEq : Rcap = (array64 sigPtr sigWs ⋆ Rbase) := by
                    dsimp only [Rcap]; rw [ite_eq_right hSigNe]
                  rw [hRcapEq] at hm
                  exact cap_sig_in_wp hSort hn1' hnMax' hsInL hsoL hmoL hs0L
                    (Rrest := array64 d2Ptr s1 ⋆ array64 sbPtr s2 ⋆ array64 yPtr yws ⋆ Rbase)
                    (sep_cast hm (by fperm))
                    fun i sigO' maskO' s0' m' hso' hmo' hs0' hm' => by
                      apply_assumption
                      exact ⟨sigO', maskO', s0', s1, s2, hso', hmo', hs0', hs1L, hs2L,
                        by rw [hRcapEq]; exact sep_cast hm' (by fperm)⟩
              · floop_inv
                  (inv := fun (i, ()) ml =>
                    i.toNat ≤ nBV.toNat ∧
                    CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap ml)
                  (μ := fun (i, ()) => nBV.toNat - i.toNat)
                · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
                · ftactic =>
                    rename_i ml ihi hiLe hSt
                    rcases hSt with ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hml⟩
                    sym =>
                      fsteps_nogrp
                      · tactic => exact dec_sub_n (hnBVeq.symm ▸ by assumption) hnMax'
                      · tactic =>
                          refine ⟨inc_le_n (hnBVeq.symm ▸ by assumption) hnMax', _, _, s0, s1, s2,
                            ?_, ?_, hs0L, hs1L, hs2L, sep_cast (by assumption) (by fperm)⟩
                          · exact Eq.trans (by assumption) hsoL
                          · exact Eq.trans (by assumption) hmoL
                      · tactic => exact ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hml⟩
          · fsteps_nogrp

/-! ## 3. `bwen_sc_form_normal_and_chol_wp` -/
private def CholMLState (mPtr lPtr : BitVec 64) (mLen lLen : Nat) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ mws lws : List (BitVec 64), mws.length = mLen ∧ lws.length = lLen ∧
    (array64 mPtr mws ⋆ array64 lPtr lws ⋆ R) m
private def CholLState (lPtr : BitVec 64) (lLen : Nat) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ lws : List (BitVec 64), lws.length = lLen ∧ (array64 lPtr lws ⋆ R) m
private c0_subexpr! formNormalBlkSub from bwen_sc_form_normal_and_chol_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1]
private c0_subexpr! formCholSub from bwen_sc_form_normal_and_chol_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0]
private c0_subexpr! formCholJSub from formCholSub at
  [body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]
private theorem add_le_sub1_lt {j dm n : Nat} (hj : j < n) (h : dm ≤ n - 1 - j) : j + dm < n := by
  have h1 : j + dm + 1 ≤ n := by
    rw [Nat.sub_sub, Nat.add_comm 1 j] at h
    have h2 := Nat.add_le_add_right h (j + 1)
    rw [Nat.sub_add_cancel hj, Nat.add_comm dm (j + 1), Nat.add_assoc, Nat.add_comm 1 dm,
      ← Nat.add_assoc] at h2
    exact h2
  exact h1
private theorem form_chol_j_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {lPtr nBV bBV att tBV : BitVec 64} {J : Tup Cont [[i64, i64]]}
    {lLen : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hbLe : bBV.toNat ≤ 64)
    (hlLen : (bBV.toNat + 1) * nBV.toNat ≤ lLen)
    (hSt0 : CholLState lPtr lLen R m0)
    (hQtrue : ∀ m', CholLState lPtr lLen R m' → Q (true, ()) m')
    (hJnext : ∀ m', CholLState lPtr lLen R m' → J.1 (tBV, att + 1, ()) m') :
    wp Γ Q X (formCholJSub lPtr nBV bBV J att tBV) m0 := by
  unfold formCholJSub; have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1; have hb65 : bBV.toNat + 1 ≤ 65 := Nat.add_le_add_right hbLe 1
  have hTotLe : (bBV.toNat + 1) * nBV.toNat ≤ 65 * 1048576 := Nat.mul_le_mul hb65 hnMax
  have hnLeL : nBV.toNat ≤ lLen := n_le_mul_succ hlLen
  sym =>
    floop_inv (inv := fun (_, j, ()) mj => j.toNat ≤ nBV.toNat ∧ CholLState lPtr lLen R mj)
      (μ := fun (_, j, ()) => nBV.toNat - j.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
    · ftactic =>
        rename_i mj ihj hjLe hSt
        sym =>
          fjoin0 (CholLState lPtr lLen R)
          · ftactic =>
              rename_i mEx hEx
              sym =>
                fsteps_nogrp
                · tactic => exact hEx
                · tactic => exact hJnext mEx hEx
          · ftactic =>
              rcases hSt with ⟨lws, hlL, hmj⟩
              have hCur : CholLState lPtr lLen R mj := ⟨lws, hlL, hmj⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hjLt : j.toNat < nBV.toNat := by assumption
                    have hjInc := bv_inc_n hjLt hnMax
                    sym =>
                      fjoin (fun (_, ()) m1 => CholLState lPtr lLen R m1)
                      · ftactic =>
                          rename_i m1 hSt1
                          sym =>
                            fsteps_nogrp
                            · tactic => exact dec_sub hjInc hjLt
                            · tactic => exact ⟨inc_le hjInc hjLt, hSt1⟩
                      · fsteps_nogrp
                        · ftactic =>
                            have hn1s : (nBV - (1 : BitVec 64)).toNat = nBV.toNat - 1 :=
                              bv64_sub_small hn1
                            have hn1j : (nBV - 1 - j).toNat = nBV.toNat - 1 - j.toNat := by
                              rw [bv64_sub_small (hn1s.symm ▸ Nat.le_pred_of_lt hjLt), hn1s]
                            sym =>
                              fjoin_same (fun (dm : BitVec 64) =>
                                dm.toNat = min bBV.toNat (nBV.toNat - 1 - j.toNat))
                              · ftactic =>
                                  rename_i dm hdm
                                  have hdmB : dm.toNat ≤ bBV.toNat := hdm ▸ Nat.min_le_left _ _
                                  have hdm64 : dm.toNat ≤ 64 := Nat.le_trans hdmB hbLe
                                  have hdmN : j.toNat + dm.toNat < nBV.toNat :=
                                    add_le_sub1_lt hjLt (hdm ▸ Nat.min_le_right _ _)
                                  sym =>
                                    fjoin0 (CholLState lPtr lLen R)
                                    · ftactic =>
                                        rename_i m2 hSt2
                                        sym => fsteps_nogrp; tactic => exact hSt2
                                    · fsteps_nogrp
                                      · floop_inv
                                          (inv := fun (d, ()) md =>
                                            1 ≤ d.toNat ∧ d.toNat ≤ dm.toNat + 1 ∧
                                            CholLState lPtr lLen R md)
                                          (μ := fun (d, ()) => dm.toNat + 1 - d.toNat)
                                        · fjump
                                          tactic =>
                                            refine ⟨Nat.le_refl 1, Nat.le_add_left 1 _, _, ?_,
                                              sep_cast (by assumption) (by fperm)⟩
                                            exact Eq.trans (by assumption) hlL
                                        · ftactic =>
                                            rename_i md ihd hd1 hdLe hStd
                                            rcases hStd with ⟨lwsD, hlLD, hmd⟩
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hdLeDm : d.toNat ≤ dm.toNat := by assumption
                                                  have hdLt1 : d.toNat < dm.toNat + 1 :=
                                                    Nat.lt_succ_of_le hdLeDm
                                                  have hdInc := bv_inc_n hdLt1
                                                    (Nat.le_trans (Nat.add_le_add_right hdm64 1)
                                                      (by decide))
                                                  have hdnBd : d.toNat * nBV.toNat + nBV.toNat ≤
                                                      lwsD.length :=
                                                    band_row_bd (Nat.le_trans hdLeDm hdmB)
                                                      (hlLD.symm ▸ hlLen)
                                                  have hdnM : (d * nBV).toNat =
                                                      d.toNat * nBV.toNat :=
                                                    bv_mul_n_eq
                                                      (Nat.le_trans (Nat.le_trans hdLeDm hdm64)
                                                        (by decide)) hnMax
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic => exact dec_sub hdInc hdLt1
                                                    · tactic =>
                                                        refine ⟨hdInc ▸ Nat.le_add_left 1 _,
                                                          inc_le hdInc hdLt1, _, ?_,
                                                          sep_cast (by assumption) (by fperm)⟩
                                                        exact Eq.trans (by assumption) hlLD
                                              · floop_inv
                                                  (inv := fun (r, ()) mr =>
                                                    r.toNat ≤ dm.toNat ∧ CholLState lPtr lLen R mr)
                                                  (μ := fun (r, ()) => dm.toNat - r.toNat)
                                                · fjump
                                                  tactic => exact ⟨Nat.zero_le _, lwsD, hlLD, hmd⟩
                                                · ftactic =>
                                                    rename_i mr ihr hrLe hStr
                                                    rcases hStr with ⟨lwsR, hlLR, hmr⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hrLt : r.toNat < dm.toNat :=
                                                            by assumption
                                                          have hrInc := bv_inc_n hrLt
                                                            (Nat.le_trans hdm64 (by decide))
                                                          have hr1nBd :
                                                              (r.toNat + 1) * nBV.toNat +
                                                                nBV.toNat ≤ lwsR.length :=
                                                            band_row_bd (Nat.le_trans hrLt hdmB)
                                                              (hlLR.symm ▸ hlLen)
                                                          have hr1n : ((r + 1) * nBV).toNat =
                                                              (r.toNat + 1) * nBV.toNat :=
                                                            hrInc ▸ bv_mul_n_eq
                                                              (hrInc ▸ Nat.le_trans hrLt
                                                                (Nat.le_trans hdm64 (by decide)))
                                                              hnMax
                                                          have hkEq : (j + 1 + r).toNat =
                                                              j.toNat + 1 + r.toNat := by
                                                            have hbd : j.toNat + 1 + r.toNat ≤
                                                                1048576 + 64 :=
                                                              Nat.add_le_add
                                                                (Nat.le_trans hjLt hnMax)
                                                                (Nat.le_trans (Nat.le_of_lt hrLt)
                                                                  hdm64)
                                                            rw [bv64_add_small
                                                              (hjInc.symm ▸ Nat.lt_of_le_of_lt hbd
                                                                (by decide)), hjInc]
                                                          have hremEq : (dm - r).toNat =
                                                              dm.toNat - r.toNat :=
                                                            bv64_sub_small (Nat.le_of_lt hrLt)
                                                          sym =>
                                                            fsteps_nogrp
                                                            floop_inv (inv := fun (s, ()) ms =>
                                                                s.toNat ≤ (dm - r).toNat ∧
                                                                CholLState lPtr lLen R ms)
                                                              (μ := fun (s, ()) =>
                                                                (dm - r).toNat - s.toNat)
                                                            · fjump
                                                              tactic =>
                                                                exact ⟨Nat.zero_le _, lwsR, hlLR,
                                                                  hmr⟩
                                                            · ftactic =>
                                                                rename_i ms ihs hsLe hSts
                                                                rcases hSts with
                                                                  ⟨lwsS, hlLS, hms⟩
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      have hsLt : s.toNat <
                                                                          dm.toNat - r.toNat :=
                                                                        by assumption
                                                                      have hsLtD :=
                                                                        hremEq.symm ▸ hsLt
                                                                      have ⟨hsInc, hsnBd, hrsBd,
                                                                        hsn, hr1s, hrsn⟩ :=
                                                                        chol_j_s_bounds hnMax hbLe
                                                                          hdmB (hlLS.symm ▸ hlLen)
                                                                          hrInc hremEq hsLt
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · tactic =>
                                                                            exact dec_sub hsInc
                                                                              hsLtD
                                                                        · tactic =>
                                                                            refine ⟨inc_le hsInc
                                                                              hsLtD, _, ?_,
                                                                              sep_cast
                                                                                (by assumption)
                                                                                (by fperm)⟩
                                                                            exact Eq.trans
                                                                              (by assumption) hlLS
                                                                  · tactic =>
                                                                      exact dec_sub hrInc hrLt
                                                                  · tactic =>
                                                                      exact ⟨inc_le hrInc hrLt,
                                                                        lwsS, hlLS, hms⟩
                                                      · tactic => exact ⟨lwsR, hlLR, hmr⟩
                                      · tactic =>
                                          refine ⟨_, ?_, sep_cast (by assumption) (by fperm)⟩
                                          exact Eq.trans (by assumption) hlL
                              · fsteps_nogrp
                                · tactic =>
                                    have h : bBV.toNat ≤ nBV.toNat - 1 - j.toNat :=
                                      sub_sub_comm1 nBV.toNat j.toNat ▸ Nat.le_of_lt (by assumption)
                                    exact (Nat.min_eq_left h).symm
                                · tactic =>
                                    have h : nBV.toNat - 1 - j.toNat ≤ bBV.toNat :=
                                      sub_sub_comm1 nBV.toNat j.toNat ▸ (by assumption)
                                    exact hn1j.trans (Nat.min_eq_right h).symm
                        · tactic => exact hCur
                        · tactic => exact hCur
                · tactic => exact hCur
                · tactic => exact hCur
private theorem form_chol_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {mPtr lPtr nBV bBV totBV t0 : BitVec 64} {mLen lLen : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hbLe : bBV.toNat ≤ 64)
    (htot : totBV.toNat = (bBV.toNat + 1) * nBV.toNat)
    (hmLen : (bBV.toNat + 1) * nBV.toNat ≤ mLen) (hlLen : (bBV.toNat + 1) * nBV.toNat ≤ lLen)
    (hSt0 : CholMLState mPtr lPtr mLen lLen R m0)
    (hQ : ∀ (ok : Bool) (m' : Mem 64), CholMLState mPtr lPtr mLen lLen R m' → Q (ok, ()) m') :
    wp Γ Q X (formCholSub mPtr lPtr nBV bBV totBV t0) m0 := by
  unfold formCholSub; have h0 := bv64_toNat_0; have h1 := bv64_toNat_1; have h2 := bv64_toNat_2
  have hTotBd : totBV.toNat ≤ 65 * 1048576 :=
    htot.symm ▸ Nat.mul_le_mul (Nat.add_le_add_right hbLe 1) hnMax
  have hnLeM : nBV.toNat ≤ mLen := n_le_mul_succ hmLen
  sym =>
    floop_inv (inv := fun (_, att, ()) ml => att.toNat ≤ 2 ∧ CholMLState mPtr lPtr mLen lLen R ml)
      (μ := fun (_, att, ()) => 2 - att.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
    · ftactic =>
        rename_i ml iha hattLe hSt
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hattLt : att.toNat < 2 := by assumption
              have hattInc := bv_inc_n hattLt (by decide)
              sym =>
                fjoin0 (CholMLState mPtr lPtr mLen lLen R)
                · ftactic =>
                    rename_i m1 hSt1
                    sym =>
                      floop_inv (inv := fun (t, ()) mt =>
                          t.toNat ≤ totBV.toNat ∧ CholMLState mPtr lPtr mLen lLen R mt)
                        (μ := fun (t, ()) => totBV.toNat - t.toNat)
                      · fjump; tactic => exact ⟨Nat.zero_le _, hSt1⟩
                      · ftactic =>
                          rename_i mt iht htLe hStt; rcases hStt with ⟨mws, lws, hmL, hlL, hmt⟩
                          sym =>
                            fsteps_nogrp
                            · tactic => exact dec_sub_tot (by assumption) hTotBd
                            · tactic =>
                                refine ⟨inc_le_tot (by assumption) hTotBd, mws, _, hmL, ?_,
                                  sep_cast (by assumption) (by fperm)⟩
                                exact Eq.trans (by assumption) hlL
                            · ftactic =>
                                exact form_chol_j_wp hn1 hnMax hbLe hlLen
                                  (R := array64 mPtr mws ⋆ R)
                                  ⟨lws, hlL, sep_cast hmt (by fperm)⟩
                                  (fun m' ⟨lws', hlL', hm'⟩ =>
                                    hQ true m' ⟨mws, lws', hmL, hlL', sep_cast hm' (by fperm)⟩)
                                  (fun m' ⟨lws', hlL', hm'⟩ =>
                                    iha (t, att + 1, ()) m' (dec_sub hattInc hattLt)
                                      ⟨inc_le hattInc hattLt, mws, lws', hmL, hlL',
                                        sep_cast hm' (by fperm)⟩)
                · ftactic =>
                    rcases hSt with ⟨mws0, lws0, hmL0, hlL0, hml⟩
                    sym =>
                      fsteps_nogrp
                      · floop_inv (inv := fun (_, j, ()) mj => mj = ml ∧ j.toNat ≤ nBV.toNat)
                          (μ := fun (_, j, ()) => nBV.toNat - j.toNat)
                        · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                        · ftactic =>
                            rename_i ihj hjLe
                            sym =>
                              fsteps_nogrp
                              · tactic => exact dec_sub_n (by assumption) hnMax
                              · tactic => exact ⟨rfl, inc_le_n (by assumption) hnMax⟩
                              · fsteps_nogrp
                                fjoin_same
                                · fsteps_nogrp
                                  floop_inv (inv := fun (j, ()) mj2 =>
                                      j.toNat ≤ nBV.toNat ∧ CholMLState mPtr lPtr mLen lLen R mj2)
                                    (μ := fun (j, ()) => nBV.toNat - j.toNat)
                                  · fjump
                                    tactic => exact ⟨Nat.zero_le _, mws0, lws0, hmL0, hlL0, hml⟩
                                  · ftactic =>
                                      rename_i mj2 ihj2 hjLe2 hSt2
                                      rcases hSt2 with ⟨mws2, lws2, hmL2, hlL2, hmj2⟩
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact dec_sub_n (by assumption) hnMax
                                        · tactic =>
                                            refine ⟨inc_le_n (by assumption) hnMax, _, lws2, ?_,
                                              hlL2, sep_cast (by assumption) (by fperm)⟩
                                            exact Eq.trans (by assumption) hmL2
                                        · tactic => exact ⟨mws2, lws2, hmL2, hlL2, hmj2⟩
                                · fsteps_nogrp
                      · tactic => exact ⟨mws0, lws0, hmL0, hlL0, hml⟩
          · tactic => exact hSt
private theorem form_normal_blk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {fPtr wPtr delta mPtr lPtr nBV mBV nbBV bBV totBV t0 wBV : BitVec 64}
    {fws wws : List (BitVec 64)} {mLen lLen : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hmLe : mBV.toNat ≤ 32)
    (_hnb1 : 1 ≤ nbBV.toNat) (hnbLe : nbBV.toNat ≤ 3) (hbLe : bBV.toNat ≤ 64)
    (hwBV : wBV.toNat = 2 * mBV.toNat + 1) (htot : totBV.toNat = (bBV.toNat + 1) * nBV.toNat)
    (hfLen : nbBV.toNat * (nBV.toNat * (2 * mBV.toNat + 1)) ≤ fws.length)
    (hwLen : nbBV.toNat * nBV.toNat ≤ wws.length)
    (hmLen : (bBV.toNat + 1) * nBV.toNat ≤ mLen) (hlLen : (bBV.toNat + 1) * nBV.toNat ≤ lLen)
    (hSt0 : CholMLState mPtr lPtr mLen lLen (array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (m' : Mem 64),
      CholMLState mPtr lPtr mLen lLen (array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m' →
        Q (ok, ()) m') :
    wp Γ Q X (formNormalBlkSub fPtr wPtr delta mPtr lPtr nBV mBV nbBV bBV totBV t0 wBV) m0 := by
  unfold formNormalBlkSub; have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1; let w : Nat := 2 * mBV.toNat + 1
  let Rfull : Mem 64 → Prop := array64 fPtr fws ⋆ array64 wPtr wws ⋆ R
  have hw65 : w ≤ 65 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe) 1
  have hnwLe : nBV.toNat * w ≤ 1048576 * 65 := Nat.mul_le_mul hnMax hw65
  have hnwBV : (nBV * wBV).toNat = nBV.toNat * w := by
    rw [bv64_mul_small (by rw [hwBV]; exact Nat.lt_of_le_of_lt hnwLe (by decide)), hwBV]
  have hnLeM : nBV.toNat ≤ mLen := n_le_mul_succ hmLen
  sym =>
    floop_inv
      (inv := fun (blk, ()) mb => blk.toNat ≤ nbBV.toNat ∧ CholMLState mPtr lPtr mLen lLen Rfull mb)
      (μ := fun (blk, ()) => nbBV.toNat - blk.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
    · ftactic =>
        rename_i mb ihb hblkLe hStb
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hblkLt : blk.toNat < nbBV.toNat := by assumption
              have hblk3 : blk.toNat ≤ 3 := Nat.le_trans (Nat.le_of_lt hblkLt) hnbLe
              have hblkInc := bv_inc_n hblkLt (Nat.le_trans hnbLe (by decide))
              have hbn : (blk * nBV).toNat = blk.toNat * nBV.toNat :=
                bv_mul_n_eq (Nat.le_trans hblk3 (by decide)) hnMax
              have hbnw : (blk * (nBV * wBV)).toNat = blk.toNat * (nBV.toNat * w) := by
                have hbd : blk.toNat * (nBV.toNat * w) ≤ 3 * (1048576 * 65) :=
                  Nat.mul_le_mul hblk3 hnwLe
                rw [bv64_mul_small (hnwBV.symm ▸ Nat.lt_of_le_of_lt hbd (by decide)), hnwBV]
              have hwBd : blk.toNat * nBV.toNat + nBV.toNat ≤ wws.length :=
                Nat.le_trans (mul_succ_le_of_lt hblkLt) hwLen
              let wBlkPtr := wPtr + blk * nBV * 8
              have hwBlkPtr : wPtr + BitVec.ofNat 64 (8 * (blk.toNat * nBV.toNat)) = wBlkPtr := by
                dsimp only [wBlkPtr]; rw [bv64_mul8_eq _ hbn]
              let wBlkWs := (wws.drop (blk.toNat * nBV.toNat)).take nBV.toNat
              have hwBlkL : wBlkWs.length = nBV.toNat := len_drop_take hwBd
              let RwBlk : Mem 64 → Prop := array64 wPtr (wws.take (blk.toNat * nBV.toNat)) ⋆
                array64 (wPtr + BitVec.ofNat 64 (8 * (blk.toNat * nBV.toNat + nBV.toNat)))
                  (wws.drop (blk.toNat * nBV.toNat + nBV.toNat)) ⋆ R
              have hWsplit : array64 wPtr wws =
                  (array64 wBlkPtr wBlkWs ⋆ array64 wPtr (wws.take (blk.toNat * nBV.toNat)) ⋆
                    array64 (wPtr + BitVec.ofNat 64 (8 * (blk.toNat * nBV.toNat + nBV.toNat)))
                      (wws.drop (blk.toNat * nBV.toNat + nBV.toNat))) := by
                rw [array64_slice_split wPtr wws (blk.toNat * nBV.toNat) nBV.toNat hwBd,
                  hwBlkPtr]; fperm
              sym =>
                fsteps_nogrp
                floop_inv (inv := fun (i, ()) mi =>
                    i.toNat ≤ nBV.toNat ∧
                    CholMLState mPtr lPtr mLen lLen
                      (array64 fPtr fws ⋆ array64 wBlkPtr wBlkWs ⋆ RwBlk) mi)
                  (μ := fun (i, ()) => nBV.toNat - i.toNat)
                · fjump
                  tactic =>
                    rcases hStb with ⟨mwsB, lwsB, hmB, hlB, hmb⟩
                    refine ⟨Nat.zero_le _, mwsB, lwsB, hmB, hlB, ?_⟩
                    dsimp only [Rfull] at hmb; rw [hWsplit] at hmb
                    exact sep_cast hmb (by dsimp only [RwBlk]; fperm)
                · ftactic =>
                    rename_i mi ihi hiLe hSti; rcases hSti with ⟨mwsI, lwsI, hmI, hlI, hmi⟩
                    let Ri := array64 fPtr fws ⋆ array64 wBlkPtr wBlkWs ⋆ RwBlk
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hiLt : i.toNat < nBV.toNat := by assumption
                          have hiInc := bv_inc_n hiLt hnMax
                          sym =>
                            fjoin0 (CholMLState mPtr lPtr mLen lLen Ri)
                            · ftactic =>
                                rename_i mi' hSi'
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact dec_sub hiInc hiLt
                                  · tactic => exact ⟨inc_le hiInc hiLt, hSi'⟩
                            · fsteps_nogrp
                              · ftactic =>
                                  have hiw : (i * wBV).toNat = i.toNat * w := by
                                    have hbd : i.toNat * w ≤ 1048576 * 65 :=
                                      Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hiLt) hnMax) hw65
                                    rw [bv64_mul_small (by
                                      rw [hwBV]; exact Nat.lt_of_le_of_lt hbd (by decide)), hwBV]
                                  let fOff := blk.toNat * (nBV.toNat * w) + i.toNat * w
                                  have hfBd : fOff + w ≤ fws.length := by
                                    have h1i : i.toNat * w + w ≤ nBV.toNat * w :=
                                      mul_succ_le_of_lt hiLt
                                    have h1b : blk.toNat * (nBV.toNat * w) + nBV.toNat * w ≤
                                        nbBV.toNat * (nBV.toNat * w) := mul_succ_le_of_lt hblkLt
                                    dsimp only [fOff]; rw [Nat.add_assoc]
                                    exact Nat.le_trans (Nat.add_le_add_left h1i _)
                                      (Nat.le_trans h1b hfLen)
                                  let rowPtr := fPtr + blk * (nBV * wBV) * 8 + i * wBV * 8
                                  have hrowPtr : fPtr + BitVec.ofNat 64 (8 * fOff) = rowPtr := by
                                    dsimp only [rowPtr, fOff]
                                    exact (bv64_add_mul8_eq fPtr (blk * (nBV * wBV)) (i * wBV)
                                      hbnw hiw).symm
                                  let rowWs := (fws.drop fOff).take w
                                  have hrowL : rowWs.length = w := len_drop_take hfBd
                                  let RfRow : Mem 64 → Prop := array64 fPtr (fws.take fOff) ⋆
                                    array64 (fPtr + BitVec.ofNat 64 (8 * (fOff + w)))
                                      (fws.drop (fOff + w)) ⋆
                                    array64 wBlkPtr wBlkWs ⋆ RwBlk
                                  have hFsplit : array64 fPtr fws =
                                      (array64 rowPtr rowWs ⋆ array64 fPtr (fws.take fOff) ⋆
                                        array64 (fPtr + BitVec.ofNat 64 (8 * (fOff + w)))
                                          (fws.drop (fOff + w))) := by
                                    rw [array64_slice_split fPtr fws fOff w hfBd, hrowPtr]; fperm
                                  sym =>
                                    fjoin_same (fun (j0 : BitVec 64) =>
                                      j0.toNat = if mBV.toNat < i.toNat then i.toNat - mBV.toNat
                                        else 0)
                                    · ftactic =>
                                        rename_i j0 hj0
                                        sym =>
                                          fsteps_nogrp
                                          fjoin_same (fun (j1 : BitVec 64) =>
                                            j1.toNat = min nBV.toNat (i.toNat + mBV.toNat + 1))
                                          · ftactic =>
                                              rename_i j1 hj1
                                              have hj0Lo : i.toNat ≤ j0.toNat + mBV.toNat :=
                                                ite_sub_add_ge hj0
                                              have hj0Le1 : j0.toNat ≤ j1.toNat :=
                                                ite_sub_le_min hj0 hj1 hiLt
                                              have hj1N : j1.toNat ≤ nBV.toNat :=
                                                hj1 ▸ Nat.min_le_left _ _
                                              have hj1IM : j1.toNat ≤ i.toNat + mBV.toNat + 1 :=
                                                hj1 ▸ Nat.min_le_right _ _
                                              sym =>
                                                fsteps_nogrp
                                                floop_inv (inv := fun (c1, ()) mc1 =>
                                                    j0.toNat ≤ c1.toNat ∧ c1.toNat ≤ j1.toNat ∧
                                                    CholMLState mPtr lPtr mLen lLen
                                                      (array64 rowPtr rowWs ⋆ RfRow) mc1)
                                                  (μ := fun (c1, ()) => j1.toNat - c1.toNat)
                                                · fjump
                                                  tactic =>
                                                    refine ⟨Nat.le_refl _, hj0Le1, mwsI, lwsI, hmI,
                                                      hlI, ?_⟩
                                                    rw [hFsplit] at hmi
                                                    exact sep_cast hmi
                                                      (by dsimp only [RfRow]; fperm)
                                                · ftactic =>
                                                    rename_i mc1 ihc1 hc1Lo hc1Hi hStc1
                                                    rcases hStc1 with ⟨mws1, lws1, hm1, hl1, hmc1⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hc1Lt : c1.toNat < j1.toNat :=
                                                            by assumption
                                                          have hc1N : c1.toNat < nBV.toNat :=
                                                            Nat.lt_of_lt_of_le hc1Lt hj1N
                                                          have hc1Inc := bv_inc_n hc1Lt
                                                            (Nat.le_trans hj1N hnMax)
                                                          sym =>
                                                            fjoin_same (fun (c2m : BitVec 64) =>
                                                              c2m.toNat = min j1.toNat
                                                                  (c1.toNat + bBV.toNat + 1))
                                                            · ftactic =>
                                                                rename_i c2m hc2m
                                                                have hc2mJ1 :
                                                                    c2m.toNat ≤ j1.toNat :=
                                                                  hc2m ▸ Nat.min_le_left _ _
                                                                have hc2mC1 : c2m.toNat ≤
                                                                      c1.toNat + bBV.toNat + 1 :=
                                                                  hc2m ▸ Nat.min_le_right _ _
                                                                have hc1LeC2m :
                                                                    c1.toNat ≤ c2m.toNat :=
                                                                  hc2m.symm ▸ Nat.le_min.mpr
                                                                    ⟨Nat.le_of_lt hc1Lt,
                                                                      Nat.le_trans
                                                                        (Nat.le_add_right _ _)
                                                                        (Nat.le_succ _)⟩
                                                                sym =>
                                                                  floop_inv
                                                                    (inv := fun (c2, ()) mc2 =>
                                                                      c1.toNat ≤ c2.toNat ∧
                                                                      c2.toNat ≤ c2m.toNat ∧
                                                                      CholMLState mPtr lPtr mLen
                                                                        lLen (array64 rowPtr rowWs
                                                                          ⋆ RfRow) mc2)
                                                                    (μ := fun (c2, ()) =>
                                                                      c2m.toNat - c2.toNat)
                                                                  · fjump
                                                                    tactic =>
                                                                      exact ⟨Nat.le_refl _,
                                                                        hc1LeC2m, mws1, lws1, hm1,
                                                                        hl1, hmc1⟩
                                                                  · ftactic =>
                                                                      rename_i mc2 ihc2 hc2Lo hc2Hi
                                                                        hStc2
                                                                      rcases hStc2 with ⟨mws2, lws2,
                                                                        hm2, hl2, hmc2⟩
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · ftactic =>
                                                                            have hc2Lt :
                                                                                c2.toNat < c2m.toNat
                                                                              := by assumption
                                                                            have hc2J1 :=
                                                                              Nat.lt_of_lt_of_le
                                                                                hc2Lt hc2mJ1
                                                                            have hc2Inc := bv_inc_n
                                                                              hc2Lt (Nat.le_trans
                                                                                (Nat.le_trans hc2mJ1
                                                                                  hj1N) hnMax)
                                                                            have ⟨hsub, hdnBd,
                                                                              hidxM, hidxBd⟩ :=
                                                                              chol_m_c2_bounds hnMax
                                                                                hbLe (hm2.symm ▸
                                                                                  hmLen) hc1N hc2Lo
                                                                                hc2Lt hc2mC1
                                                                            let idxM := (c2.toNat -
                                                                              c1.toNat) * nBV.toNat
                                                                              + c1.toNat
                                                                            let cellPtr := mPtr +
                                                                              ((c2 - c1) * nBV + c1)
                                                                                * 8
                                                                            have hcellPtr : mPtr +
                                                                                BitVec.ofNat 64
                                                                                  (8 * idxM) =
                                                                                cellPtr :=
                                                                              by dsimp only
                                                                                  [cellPtr, idxM]
                                                                                 rw [bv64_mul8_eq _
                                                                                  hidxM]
                                                                            have hcurML :
                                                                                (List.take 1
                                                                                  (List.drop idxM
                                                                                    mws2)).length =
                                                                                  1 :=
                                                                              len_drop_take hidxBd
                                                                            let Rc :=
                                                                              array64 lPtr lws2 ⋆
                                                                              (array64 rowPtr rowWs
                                                                                ⋆ RfRow)
                                                                            have hMsplit :=
                                                                              array64_slice_split
                                                                                mPtr mws2 idxM 1
                                                                                hidxBd
                                                                            rw [hcellPtr] at hMsplit
                                                                            rw [hMsplit] at hmc2
                                                                            sym =>
                                                                              fsteps_nogrp
                                                                              · tactic =>
                                                                                  exact dec_sub
                                                                                    hc2Inc hc2Lt
                                                                              · tactic =>
                                                                                  rename_i pk _ hpk
                                                                                    hst
                                                                                  obtain ⟨mws3, h3L,
                                                                                    hm3⟩ :=
                                                                                    cell_rejoin
                                                                                      (xs := mws2)
                                                                                      (pk := pk)
                                                                                      (R := Rc)
                                                                                      hidxBd
                                                                                      (hpk.trans
                                                                                        hcurML)
                                                                                      hcellPtr hst
                                                                                  exact ⟨hc2Inc ▸
                                                                                    Nat.le_trans
                                                                                      hc2Lo
                                                                                      (Nat.le_succ
                                                                                        _),
                                                                                    inc_le hc2Inc
                                                                                      hc2Lt, mws3,
                                                                                    lws2,
                                                                                    h3L.trans hm2,
                                                                                    hl2, sep_cast
                                                                                      hm3
                                                                                      (by dsimp only
                                                                                            [Rc]
                                                                                          fperm)⟩
                                                                        · tactic =>
                                                                            exact dec_sub hc1Inc
                                                                              hc1Lt
                                                                        · tactic =>
                                                                            exact ⟨hc1Inc ▸
                                                                              Nat.le_trans hc1Lo
                                                                                (Nat.le_succ _),
                                                                              inc_le hc1Inc hc1Lt,
                                                                              mws2, lws2, hm2, hl2,
                                                                              hmc2⟩
                                                            · fsteps_nogrp
                                                              · tactic =>
                                                                  exact (Nat.min_eq_left
                                                                    (Nat.le_of_lt
                                                                      (by assumption))).symm
                                                              · tactic =>
                                                                  exact (bv_add_add1
                                                                    (Nat.le_trans
                                                                      (Nat.le_of_lt hc1N) hnMax)
                                                                    hbLe).trans
                                                                    (Nat.min_eq_right
                                                                      (by assumption)).symm
                                                      · tactic =>
                                                          refine ⟨mws1, lws1, hm1, hl1, ?_⟩
                                                          dsimp only [Ri]; rw [hFsplit]
                                                          exact sep_cast hmc1
                                                            (by dsimp only [RfRow]; fperm)
                                          · fsteps_nogrp
                                            · tactic =>
                                                exact (Nat.min_eq_left
                                                  (Nat.le_of_lt (by assumption))).symm
                                            · tactic =>
                                                exact (bv_add_add1
                                                  (Nat.le_trans (Nat.le_of_lt hiLt) hnMax)
                                                  (Nat.le_trans hmLe (by decide))).trans
                                                  (Nat.min_eq_right (by assumption)).symm
                                    · fsteps_nogrp
                                      · tactic =>
                                          rw [bv64_sub_small (Nat.le_of_lt (by assumption)),
                                            ite_eq_left (by assumption)]
                                      · tactic => rw [ite_eq_right (by assumption)]; exact h0
                              · tactic => exact ⟨mwsI, lwsI, hmI, hlI, hmi⟩
                      · tactic => exact dec_sub hblkInc hblkLt
                      · tactic =>
                          refine ⟨inc_le hblkInc hblkLt, mwsI, lwsI, hmI, hlI, ?_⟩
                          dsimp only [Rfull]; rw [hWsplit]
                          exact sep_cast hmi (by dsimp only [RwBlk]; fperm)
          · fjoin0 (CholMLState mPtr lPtr mLen lLen Rfull)
            · ftactic =>
                rename_i mD hStD
                exact form_chol_wp hn1 hnMax hbLe htot hmLen hlLen hStD hQ
            · fsteps_nogrp
              · floop_inv
                  (inv := fun (j, ()) mj =>
                    j.toNat ≤ nBV.toNat ∧ CholMLState mPtr lPtr mLen lLen Rfull mj)
                  (μ := fun (j, ()) => nBV.toNat - j.toNat)
                · fjump; tactic => exact ⟨Nat.zero_le _, hStb⟩
                · ftactic =>
                    rename_i mj ihj hjLe hStj; rcases hStj with ⟨mwsJ, lwsJ, hmJ, hlJ, hmj⟩
                    sym =>
                      fsteps_nogrp
                      · tactic => exact dec_sub_n (by assumption) hnMax
                      · tactic =>
                          refine ⟨inc_le_n (by assumption) hnMax, _, lwsJ, ?_, hlJ,
                            sep_cast (by assumption) (by fperm)⟩
                          exact Eq.trans (by assumption) hmJ
                      · tactic => exact ⟨mwsJ, lwsJ, hmJ, hlJ, hmj⟩
              · tactic => exact hStb

public theorem bwen_sc_form_normal_and_chol_wp (Γ : Env) :
    ∀ xs m Q X, bwenScFormNormalAndCholSpec xs m Q X →
      Func.wp Γ bwen_sc_form_normal_and_chol_body xs m Q X := by
  rintro ⟨fPtr, wPtr, nmn, delta, mPtr, lPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_form_normal_and_chol_body; have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1; have h2 := bv64_toNat_2
  have h3 := bv64_toNat_3; have h32 := bv64_toNat_32
  have h64 := bv64_toNat_64; have hMax := bv64_toNat_maxDim; have hnDef := bv64_and_lo32 nmn
  have hmDef : ((nmn >>> 32#64) &&& 255#64).toNat = (nmn.toNat / 2 ^ 32) % 256 := by
    rw [bv64_and_255]
    change (nmn >>> (32 : Nat)).toNat % 256 = _
    rw [bv64_ushr_nat]
  have hnbDef : ((nmn >>> 40#64) &&& 255#64).toNat = (nmn.toNat / 2 ^ 40) % 256 := by
    rw [bv64_and_255]
    change (nmn >>> (40 : Nat)).toNat % 256 = _
    rw [bv64_ushr_nat]
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic =>
        have hEq : (nmn &&& 0xFFFFFFFF#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hEq]; rfl)))))
    · tactic =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hnDef.symm ▸ by assumption))))))
    · tactic =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (hmDef.symm ▸ by assumption)))))))
    · tactic =>
        have hEq2 : ((nmn >>> (40 : Nat)) &&& 255#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          change ((nmn >>> (40 : Nat)) &&& 255#64).toNat = 0; rw [hEq2]; rfl))))))))
    · tactic =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hnbDef.symm ▸ by assumption))))))))
    · ftactic =>
        have hFNe : fPtr ≠ 0#64 := by assumption
        have hWNe : wPtr ≠ 0#64 := by assumption
        have hMNe : mPtr ≠ 0#64 := by assumption
        have hLNe : lPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ (nmn &&& 0xFFFFFFFF#64).toNat := bv64_toNat_ne_zero (by assumption)
        have hnMax : (nmn &&& 0xFFFFFFFF#64).toNat ≤ bwenMaxDim := hnDef.symm ▸ by assumption
        have hmLe : ((nmn >>> 32#64) &&& 255#64).toNat ≤ 32 := hmDef.symm ▸ by assumption
        have hnb1 : 1 ≤ ((nmn >>> 40#64) &&& 255#64).toNat := bv64_toNat_ne_zero (by assumption)
        have hnbLe : ((nmn >>> 40#64) &&& 255#64).toNat ≤ 3 := hnbDef.symm ▸ by assumption
        obtain ⟨fws, wws, mws0, lws0, R, hm0, hfLen, hwLen, hmLen, hlLen, hQ⟩ :=
          hGood hFNe hWNe hMNe hLNe hn1 hnMax hmLe hnb1 hnbLe
        unfold bwenMaxDim at hnMax
        let nBV : BitVec 64 := nmn &&& (4294967295 : BitVec 64)
        let mBV : BitVec 64 := (nmn >>> (32 : Nat)) &&& (255 : BitVec 64)
        let nbBV : BitVec 64 := (nmn >>> (40 : Nat)) &&& (255 : BitVec 64)
        have hnEq : nBV.toNat = nmn.toNat % 2 ^ 32 := hnDef
        have hmEq : mBV.toNat = (nmn.toNat / 2 ^ 32) % 256 := hmDef
        have hnbEq : nbBV.toNat = (nmn.toNat / 2 ^ 40) % 256 := hnbDef
        have hn1' : 1 ≤ nBV.toNat := hn1; have hnMax' : nBV.toNat ≤ 1048576 := hnMax
        have hmLe' : mBV.toNat ≤ 32 := hmLe; have hnb1' : 1 ≤ nbBV.toNat := hnb1
        have hnbLe' : nbBV.toNat ≤ 3 := hnbLe
        let Rfull : Mem 64 → Prop := array64 fPtr fws ⋆ array64 wPtr wws ⋆ R
        have hSt0 : CholMLState mPtr lPtr mws0.length lws0.length Rfull mem :=
          ⟨mws0, lws0, rfl, rfl, sep_cast hm0 (by dsimp only [Rfull]; fperm)⟩
        have hQfull : ∀ (ok : Bool) (m' : Mem 64),
            CholMLState mPtr lPtr mws0.length lws0.length Rfull m' → Q (ok, ()) m' := by
          rintro ok m' ⟨mws', lws', hmL', hlL', hm'⟩
          exact hQ ok mws' lws' m' hmL' hlL' (sep_cast hm' (by dsimp only [Rfull]; fperm))
        sym =>
          fsteps_nogrp
          fjoin_same (fun (bBV : BitVec 64) => bBV.toNat = min (nBV.toNat - 1) (2 * mBV.toNat))
          · ftactic =>
              rename_i bBV hbEq
              have hbLe : bBV.toNat ≤ 64 :=
                hbEq.symm ▸ Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left 2 hmLe')
              have hb65 : bBV.toNat + 1 ≤ 65 := Nat.add_le_add_right hbLe 1
              have hTotEq : ((bBV + 1) * nBV).toNat = (bBV.toNat + 1) * nBV.toNat := by
                have hb1 := bv_inc_n (Nat.lt_succ_of_le hbLe) (by decide)
                exact hb1 ▸ bv_mul_n_eq (hb1 ▸ hb65) hnMax'
              have hmLenB : (bBV.toNat + 1) * nBV.toNat ≤ mws0.length := by rw [hbEq]; exact hmLen
              have hlLenB : (bBV.toNat + 1) * nBV.toNat ≤ lws0.length := by rw [hbEq]; exact hlLen
              have hTotBd : ((bBV + 1) * nBV).toNat ≤ 65 * 1048576 :=
                hTotEq.symm ▸ Nat.mul_le_mul hb65 hnMax'
              have hTotLeM : ((bBV + 1) * nBV).toNat ≤ mws0.length := by rw [hTotEq]; exact hmLenB
              have hwBV : ((2 : BitVec 64) * mBV + 1).toNat = 2 * mBV.toNat + 1 := by
                have h2mLe : 2 * mBV.toNat ≤ 64 := Nat.mul_le_mul_left 2 hmLe'
                have h2m : ((2 : BitVec 64) * mBV).toNat = 2 * mBV.toNat :=
                  bv64_mul_small (Nat.lt_of_le_of_lt h2mLe (by decide))
                rw [bv64_add_small
                  (h2m.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right h2mLe 1) (by decide)),
                  h2m, h1]
              sym =>
                fsteps_nogrp
                floop_inv (inv := fun (t, ()) mt =>
                    t.toNat ≤ ((bBV + 1) * nBV).toNat ∧
                    CholMLState mPtr lPtr mws0.length lws0.length Rfull mt)
                  (μ := fun (t, ()) => ((bBV + 1) * nBV).toNat - t.toNat)
                · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
                · ftactic =>
                    rename_i mt iht htLe hStt; rcases hStt with ⟨mws, lws, hmL, hlL, hmt⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have htLt : t.toNat < ((bBV + 1) * nBV).toNat := by
                            rw [hTotEq, hnEq]; assumption
                          exact dec_sub_tot htLt hTotBd
                      · tactic =>
                          have htLt : t.toNat < ((bBV + 1) * nBV).toNat := by
                            rw [hTotEq, hnEq]; assumption
                          refine ⟨inc_le_tot htLt hTotBd, _, lws, ?_, hlL,
                            sep_cast (by assumption) (by fperm)⟩
                          exact Eq.trans (by assumption) hmL
                      · ftactic =>
                          exact form_normal_blk_wp hn1' hnMax' hmLe' hnb1' hnbLe' hbLe hwBV hTotEq
                            hfLen hwLen hmLenB hlLenB ⟨mws, lws, hmL, hlL, hmt⟩ hQfull
          · fsteps_nogrp
            · tactic =>
                rw [bv64_sub_small (a := nBV) (b := 1) hn1', h1]
                exact (Nat.min_eq_left (Nat.le_of_lt (hnEq.symm ▸ hmEq.symm ▸ by assumption))).symm
            · tactic =>
                rw [bv64_mul_small (a := 2) (b := mBV)
                  (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmLe') (by decide)), h2]
                exact (Nat.min_eq_right (hnEq.symm ▸ hmEq.symm ▸ by assumption)).symm

#assert_std3 bwen_sc_cap_sigma_and_spikes_wp
#assert_std3 bwen_sc_form_normal_and_chol_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter2
