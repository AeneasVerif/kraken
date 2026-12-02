/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_radix_sort
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.SortHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_vector_radix_sort`
(`Proofs.Watch.kissat_vector_radix_sort`)

Verifies `Src.Watch.kissat_vector_radix_sort_body` against `Spec.Watch.vectorRadixSortSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private def countEqUpTo (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    (k b : Nat) : Nat :=
  ((xs.take k).filter (fun x => f x == b)).length

private def countLt (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    (k b : Nat) : Nat :=
  ((xs.take k).filter (fun x => f x < b)).length

private def bktPlace (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    (n j : Nat) : Nat :=
  countLt f xs n (f (xs[j]?.getD 0#32)) + countEqUpTo f xs j (f (xs[j]?.getD 0#32))

private theorem countLt_zero (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    (k : Nat) : countLt f xs k 0 = 0 := by
  unfold countLt
  induction (xs.take k) <;> simp [*]

private theorem countEqUpTo_zero (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    (b : Nat) : countEqUpTo f xs 0 b = 0 := by
  simp [countEqUpTo]

private theorem countEqUpTo_succ (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    {k : Nat} (hk : k < xs.length) (b : Nat) :
    countEqUpTo f xs (k + 1) b =
      countEqUpTo f xs k b + if f (xs[k]'hk) == b then 1 else 0 := by
  unfold countEqUpTo
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp

private theorem countEqUpTo_succ_self (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    {j : Nat} (hj : j < xs.length) :
    countEqUpTo f xs j (f (xs[j]?.getD 0#32)) + 1 ≤
      countEqUpTo f xs (j + 1) (f (xs[j]?.getD 0#32)) := by
  rw [countEqUpTo_succ f xs hj, List.getElem?_eq_getElem hj, Option.getD_some]
  simp

private theorem countEqUpTo_mono {f : BitVec 32 → Nat} {xs : List (BitVec 32)}
    {b a m : Nat} (ham : a ≤ m) :
    countEqUpTo f xs a b ≤ countEqUpTo f xs m b := by
  induction m with
  | zero => simp [show a = 0 by omega]
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; exact Nat.le_refl _
    · have := ih (by omega)
      by_cases hklen : k < xs.length
      · have := countEqUpTo_succ f xs hklen b; omega
      · have h1 : countEqUpTo f xs (k + 1) b = countEqUpTo f xs k b := by
          simp [countEqUpTo, List.take_of_length_le (by omega : k + 1 ≥ xs.length),
            List.take_of_length_le (by omega : k ≥ xs.length)]
        omega

private theorem countLt_succ_bkt (f : BitVec 32 → Nat) (xs : List (BitVec 32))
    (k b : Nat) :
    countLt f xs k (b + 1) = countLt f xs k b + countEqUpTo f xs k b := by
  unfold countLt countEqUpTo
  induction (xs.take k) with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h1 : f a < b
    · have h3 : (f a == b) = false := beq_false_of_ne (by omega)
      simp [h1, show f a < b + 1 by omega, h3, ih]; omega
    · by_cases h2 : f a = b
      · subst h2; simp [h1, Nat.lt_succ_self _, ih]; omega
      · have h4 : (f a == b) = false := beq_false_of_ne h2
        simp [h1, show ¬ (f a < b + 1) by omega, h4, ih]

private theorem countLt_mono {f : BitVec 32 → Nat} {xs : List (BitVec 32)}
    {n a b : Nat} (hab : a ≤ b) :
    countLt f xs n a ≤ countLt f xs n b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; exact Nat.le_refl _
    · rw [countLt_succ_bkt]; have := ih (by omega); omega

private theorem countLt_eq_length {f : BitVec 32 → Nat} {xs : List (BitVec 32)}
    {n B : Nat} (hle : n ≤ xs.length) (hf : ∀ j < n, f (xs[j]?.getD 0#32) < B) :
    countLt f xs n B = n := by
  have h1 : (xs.take n).filter (fun x => f x < B) = xs.take n := by
    rw [List.filter_eq_self]
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjn : j < n := by simp [hle] at hj; exact hj
    rw [List.getElem_take]
    have hjf := hf j hjn
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hjf
    exact decide_eq_true hjf
  unfold countLt; rw [h1, List.length_take]; omega

private theorem countLt_add_countEq_lt {f : BitVec 32 → Nat} {xs : List (BitVec 32)}
    {n j : Nat} (hj : j < n) (hle : n ≤ xs.length)
    (hf : ∀ i < n, f (xs[i]?.getD 0#32) < 256) :
    bktPlace f xs n j < n := by
  unfold bktPlace
  have hb := hf j hj
  have hs := countLt_succ_bkt f xs n (f (xs[j]?.getD 0#32))
  have hsucc := countEqUpTo_succ_self f xs (Nat.lt_of_lt_of_le hj hle)
  have hmono :=
    countEqUpTo_mono (f := f) (xs := xs) (b := f (xs[j]?.getD 0#32)) (by omega : j + 1 ≤ n)
  have htot := countLt_mono (f := f) (xs := xs) (n := n)
    (by omega : f (xs[j]?.getD 0#32) + 1 ≤ 256)
  rw [countLt_eq_length hle hf, hs] at htot; omega

private theorem bktPlace_lt_of_f_lt {f : BitVec 32 → Nat} {xs : List (BitVec 32)}
    {n a b : Nat} (ha : a < n) (_hb : b < n) (hle : n ≤ xs.length)
    (hlt : f (xs[a]?.getD 0#32) < f (xs[b]?.getD 0#32)) :
    bktPlace f xs n a < bktPlace f xs n b := by
  unfold bktPlace
  have := countEqUpTo_succ_self f xs (by omega : a < xs.length)
  have := countEqUpTo_mono (f := f) (xs := xs) (b := f (xs[a]?.getD 0#32)) (by omega : a + 1 ≤ n)
  have := countLt_succ_bkt f xs n (f (xs[a]?.getD 0#32))
  have := countLt_mono (f := f) (xs := xs) (n := n)
    (by omega : f (xs[a]?.getD 0#32) + 1 ≤ f (xs[b]?.getD 0#32))
  omega

private theorem bktPlace_inj {f : BitVec 32 → Nat} {xs : List (BitVec 32)}
    {n i j : Nat} (hij : i < j) (hj : j < n) (hle : n ≤ xs.length)
    (_hf : ∀ k < n, f (xs[k]?.getD 0#32) < 256) :
    bktPlace f xs n i ≠ bktPlace f xs n j := by
  rcases Nat.lt_trichotomy (f (xs[i]?.getD 0#32)) (f (xs[j]?.getD 0#32)) with hlt | heq | hgt
  · exact Nat.ne_of_lt (bktPlace_lt_of_f_lt (by omega) hj hle hlt)
  · unfold bktPlace; rw [heq]
    have := countEqUpTo_succ_self f xs (by omega : i < xs.length)
    rw [heq] at this
    have := countEqUpTo_mono (f := f) (xs := xs) (b := f (xs[j]?.getD 0#32)) (by omega : i + 1 ≤ j)
    omega
  · exact Nat.ne_of_gt (bktPlace_lt_of_f_lt hj (by omega) hle hgt)

private theorem radix_mod_split (key : BitVec 32 → Nat) (sh : Nat) (x : BitVec 32) :
    key x % 2 ^ (sh + 8) = ((key x / 2 ^ sh) % 256) * 2 ^ sh + key x % 2 ^ sh := by
  have hpow : 2 ^ (sh + 8) = 2 ^ sh * 256 := Nat.pow_add 2 sh 8
  have hpos : 0 < 2 ^ sh := Nat.pos_of_ne_zero (by simp)
  have hlt : (key x % 2 ^ (sh + 8)) % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ hpos
  have hdiv2 : key x / 2 ^ sh =
      (key x % 2 ^ (sh + 8)) / 2 ^ sh + 256 * (key x / 2 ^ (sh + 8)) := by
    have hm1 := Nat.div_add_mod (key x) (2 ^ (sh + 8))
    have hm2 := Nat.div_add_mod (key x % 2 ^ (sh + 8)) (2 ^ sh)
    conv => lhs; rw [show key x = 2 ^ sh * ((key x % 2 ^ (sh + 8)) / 2 ^ sh +
      256 * (key x / 2 ^ (sh + 8))) + (key x % 2 ^ (sh + 8)) % 2 ^ sh by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow]; omega]
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hlt_b : (key x % 2 ^ (sh + 8)) / 2 ^ sh < 256 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    calc key x % 2 ^ (sh + 8) < 2 ^ (sh + 8) := Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
      _ = 256 * 2 ^ sh := by rw [hpow, Nat.mul_comm]
  have hf_eq : (key x / 2 ^ sh) % 256 = (key x % 2 ^ (sh + 8)) / 2 ^ sh := by
    rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_b]
  have hmod_eq : key x % 2 ^ sh = (key x % 2 ^ (sh + 8)) % 2 ^ sh :=
    (Nat.mod_mod_of_dvd (key x) (Nat.pow_dvd_pow 2 (by omega : sh ≤ sh + 8))).symm
  have := Nat.div_add_mod (key x % 2 ^ (sh + 8)) (2 ^ sh)
  rw [hf_eq, hmod_eq, Nat.mul_comm _ (2 ^ sh)]; omega

private theorem radix_scatter_post {key : BitVec 32 → Nat} {sh n : Nat}
    {ws tmp : List (BitVec 32)}
    (hn_ws : n ≤ ws.length) (hn_tmp : n ≤ tmp.length)
    (hsrt0 : SortedRange (fun l => (key (BitVec.ofNat 32 l)) % 2 ^ sh) ws 0 n)
    (hplace : ∀ i < n,
      tmp[bktPlace (fun x => (key x / 2 ^ sh) % 256) ws n i]? = ws[i]?) :
    (tmp.take n).Perm (ws.take n) ∧
    SortedRange (fun l => (key (BitVec.ofNat 32 l)) % 2 ^ (sh + 8)) tmp 0 n := by
  let f := fun x : BitVec 32 => (key x / 2 ^ sh) % 256
  have hf : ∀ i < n, f (ws[i]?.getD 0#32) < 256 := fun _ _ => Nat.mod_lt _ (by decide)
  have hb_lt : ∀ i : Fin n, bktPlace f ws n i.1 < n := fun i => countLt_add_countEq_lt i.2 hn_ws hf
  let pFn : Fin n → Fin n := fun i => ⟨bktPlace f ws n i.1, hb_lt i⟩
  have hfin_inj : Function.Injective pFn := fun a b hab => by
    have hv := congrArg Fin.val hab
    rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hv (bktPlace_inj hlt b.2 hn_ws hf)
    · exact Fin.ext heq
    · exact absurd hv.symm (bktPlace_inj hgt a.2 hn_ws hf)
  have hfin_perm : ((List.finRange n).map pFn).Perm (List.finRange n) :=
    perm_of_nodup_subset_len
      ((List.nodup_finRange n).map pFn (fun _ _ h hne => h (hfin_inj hne)))
      (fun u _ => List.mem_finRange u) (by simp)
  have hmap_src : ∀ u < n, ∃ iu < n, bktPlace f ws n iu = u ∧ tmp[u]? = ws[iu]? := by
    intro u hu
    obtain ⟨i, _, hi⟩ := List.mem_map.mp (hfin_perm.mem_iff.mpr (List.mem_finRange ⟨u, hu⟩))
    have hveq : bktPlace f ws n i.1 = u := congrArg Fin.val hi
    exact ⟨i.1, i.2, hveq, hveq ▸ hplace i.1 i.2⟩
  have hperm_fin : (tmp.take n).Perm (ws.take n) := by
    have htake_eq : ∀ {xs : List (BitVec 32)} (hl : n ≤ xs.length),
        xs.take n =
          (List.finRange n).map (fun i : Fin n => xs[i.1]'(Nat.lt_of_lt_of_le i.2 hl)) :=
      fun hl => List.ext_getElem (by simp [hl]) fun k _ _ => by simp
    have h1 := (hfin_perm.map (fun u : Fin n => tmp[u.1]'(by omega))).symm
    rw [List.map_map] at h1
    have hfn : ((fun u : Fin n => tmp[u.1]'(Nat.lt_of_lt_of_le u.2 hn_tmp)) ∘ pFn) =
        (fun i : Fin n => ws[i.1]'(Nat.lt_of_lt_of_le i.2 hn_ws)) := funext fun i => by
      have hp := hplace i.1 i.2
      rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (hb_lt i) hn_tmp),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.2 hn_ws), Option.some.injEq] at hp
      exact hp
    rw [htake_eq hn_tmp, htake_eq hn_ws]; simpa [hfn] using h1
  refine ⟨hperm_fin, fun u v _ huv hvn => ?_⟩
  obtain ⟨iu, hiu, hplace_u, htu⟩ := hmap_src u (by omega)
  obtain ⟨iv, hiv, hplace_v, htv⟩ := hmap_src v hvn
  have key_of_elem : ∀ {xs : List (BitVec 32)} {k : Nat} (hk : k < xs.length),
      key (BitVec.ofNat 32 (wsVal xs k)) = key (xs[k]'hk) := fun hk => by
    simp [wsVal, List.getElem?_eq_getElem hk]
  have hwu : wsVal tmp u = wsVal ws iu := by unfold wsVal; rw [htu]
  have hwv : wsVal tmp v = wsVal ws iv := by unfold wsVal; rw [htv]
  change key (BitVec.ofNat 32 (wsVal tmp u)) % 2 ^ (sh + 8) ≤
      key (BitVec.ofNat 32 (wsVal tmp v)) % 2 ^ (sh + 8)
  rw [hwu, hwv, key_of_elem (Nat.lt_of_lt_of_le hiu hn_ws),
    key_of_elem (Nat.lt_of_lt_of_le hiv hn_ws), radix_mod_split key sh, radix_mod_split key sh]
  have hiu_w : iu < ws.length := Nat.lt_of_lt_of_le hiu hn_ws
  have hiv_w : iv < ws.length := Nat.lt_of_lt_of_le hiv hn_ws
  have hbu_eq : f (ws[iu]'hiu_w) = f (ws[iu]?.getD 0#32) := by
    rw [List.getElem?_eq_getElem hiu_w, Option.getD_some]
  have hbv_eq : f (ws[iv]'hiv_w) = f (ws[iv]?.getD 0#32) := by
    rw [List.getElem?_eq_getElem hiv_w, Option.getD_some]
  rcases Nat.lt_trichotomy (f (ws[iu]'hiu_w)) (f (ws[iv]'hiv_w)) with hlt | heq | hgt
  · have hlt_mul : (f (ws[iu]'hiu_w) + 1) * 2 ^ sh ≤ f (ws[iv]'hiv_w) * 2 ^ sh :=
      Nat.mul_le_mul_right (2 ^ sh) hlt
    have hrm : key (ws[iu]'hiu_w) % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
    dsimp only [f] at hlt_mul
    rw [Nat.add_mul, Nat.one_mul] at hlt_mul; change _ ≤ _; omega
  · change f (ws[iu]'hiu_w) * 2 ^ sh + _ ≤ f (ws[iv]'hiv_w) * 2 ^ sh + _; rw [heq]
    have hle_i : iu ≤ iv := Classical.byContradiction fun hlt_i => by
      have hiv_lt : iv < iu := Nat.lt_of_not_le hlt_i
      have := countEqUpTo_succ_self f ws hiv_w
      have := countEqUpTo_mono (f := f) (xs := ws) (b := f (ws[iv]?.getD 0#32))
        (by omega : iv + 1 ≤ iu)
      have hb_eq : f (ws[iu]?.getD 0#32) = f (ws[iv]?.getD 0#32) := by rw [← hbu_eq, ← hbv_eq, heq]
      unfold bktPlace at hplace_u hplace_v; rw [hb_eq] at hplace_u; omega
    have hs := hsrt0 iu iv (Nat.zero_le _) hle_i hiv; dsimp only at hs
    rw [key_of_elem hiu_w, key_of_elem hiv_w] at hs; omega
  · exfalso
    have := bktPlace_lt_of_f_lt (f := f) hiv hiu hn_ws (by rw [← hbv_eq, ← hbu_eq]; exact hgt)
    omega

private theorem radix_bkt_eq {wvec : List (BitVec 32)} {lit : BitVec 32} {shift : BitVec 64}
    (hlt : 2 * lit.toNat < wvec.length) (hsh : shift.toNat < 32) :
    let v := wvec[2 * lit.toNat]'hlt
    ((v.setWidth 64 >>> (shift.toNat % 64)) &&& 255#64).toNat =
      (watchOff wvec lit.toNat / 2 ^ shift.toNat) % 256 := by
  intro v
  have hmod : shift.toNat % 64 = shift.toNat := Nat.mod_eq_of_lt (by omega)
  have hv_off : v.toNat = watchOff wvec lit.toNat := by
    unfold watchOff
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  have h255 : (255#64 : BitVec 64).toNat = 255 := rfl
  rw [hmod, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    wt_bv32_setWidth64 v, Nat.shiftRight_eq_div_pow, hv_off, h255]
  rw [Nat.and_two_pow_sub_one_eq_mod _ 8]

private theorem radix_sorted_finish {wvec ws : List (BitVec 32)} {n sh : Nat}
    {max_off : BitVec 64} (hmax : max_off.toNat < 2 ^ 32)
    (hkeys : ∀ j < n, watchOff wvec (wsVal ws j) ≤ max_off.toNat)
    (hstop : ¬ (sh < 32 ∧ (max_off >>> sh) ≠ 0#64)) (hsh_le : sh ≤ 32)
    (hsrt : SortedRange (fun l => watchOff wvec l % 2 ^ sh) ws 0 n) :
    SortedRange (watchOff wvec) ws 0 n := by
  have hlt_pow : ∀ k ≤ max_off.toNat, k < 2 ^ sh := by
    intro k hk
    by_cases h32 : sh < 32
    · have hzero : max_off >>> sh = 0#64 :=
        Classical.byContradiction fun hne => hstop ⟨h32, hne⟩
      have hdiv0 : max_off.toNat / 2 ^ sh = 0 := by
        have := congrArg BitVec.toNat hzero
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
        simpa using this
      have := (Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero (by simp))).mp hdiv0
      omega
    · have hsh32 : sh = 32 := by omega
      rw [hsh32]; omega
  intro i j _ hij hjn
  have hi := Nat.mod_eq_of_lt (hlt_pow _ (hkeys i (by omega)))
  have hj := Nat.mod_eq_of_lt (hlt_pow _ (hkeys j hjn))
  have hs := hsrt i j (Nat.zero_le _) hij hjn
  dsimp only at hs
  rw [hi, hj] at hs
  exact hs

private theorem sortedRange_u32_bridge {wvec ws : List (BitVec 32)} {n sh : Nat}
    (hsrt : SortedRange (fun l => watchOff wvec l % 2 ^ sh) ws 0 n) :
    SortedRange
      (fun l => watchOff wvec (BitVec.ofNat 32 l).toNat % 2 ^ sh) ws 0 n :=
  fun a b ha hab hb => by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wsVal_lt_2p32 ws _)]
    exact hsrt a b ha hab hb

private theorem sortedRange_u32_unbridge {wvec ws : List (BitVec 32)} {n sh : Nat}
    (hsrt : SortedRange
      (fun l => watchOff wvec (BitVec.ofNat 32 l).toNat % 2 ^ sh) ws 0 n) :
    SortedRange (fun l => watchOff wvec l % 2 ^ sh) ws 0 n :=
  fun a b ha hab hb => by
    have h0 := hsrt a b ha hab hb
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wsVal_lt_2p32 ws _)] at h0; exact h0

private theorem radix_hist_cnt_inv {f : BitVec 32 → Nat} {ws cnt2 : List (BitVec 32)}
    {j n : Nat} (hj_lt : j < n) (hn_ws : n ≤ ws.length) (hcnt2_len : 256 ≤ cnt2.length)
    (bkt : Nat) (hbkt_eq : bkt = f (ws[j]?.getD 0#32)) (hbkt_lt : bkt < 256)
    (hcnt_le_j : (cnt2[bkt]'(by omega)).toNat ≤ j) (hn_bd : n < 2 ^ 31)
    (hcnt2_eq : ∀ x < 256, (cnt2[x]?.getD 0#32).toNat = countEqUpTo f ws j x) :
    ∀ x < 256,
      ((cnt2.set bkt ((cnt2[bkt]'(by omega)) + 1#32))[x]?.getD 0#32).toNat =
        countEqUpTo f ws (j + 1) x := by
  intro x hx
  rw [countEqUpTo_succ f ws (by omega) x]
  have hlit_ws : ws[j]'(by omega) = ws[j]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hxb : bkt = x
  · subst hxb
    rw [List.getElem?_set_self (by omega), Option.getD_some]
    have hadd : ((cnt2[bkt]'(by omega)) + 1#32).toNat = (cnt2[bkt]'(by omega)).toNat + 1 := by
      bv_omega
    rw [hadd, hlit_ws, ← hbkt_eq]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hprev := hcnt2_eq bkt hx
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hprev
    exact congrArg (· + 1) hprev
  · rw [List.getElem?_set_ne hxb, hlit_ws, ← hbkt_eq]
    have hne_beq : (bkt == x) = false := beq_false_of_ne hxb
    rw [hne_beq]; simp
    exact hcnt2_eq x hx

private theorem radix_scatter_step_inv {f : BitVec 32 → Nat} {ws cnt4 : List (BitVec 32)}
    {j n bkt : Nat} (hj_lt : j < n) (hn_ws : n ≤ ws.length) (hcnt4_len : 256 ≤ cnt4.length)
    (hbkt_eq : bkt = f (ws[j]?.getD 0#32)) (hbkt_lt : bkt < 256)
    (hpos_eq : (cnt4[bkt]'(by omega)).toNat = bktPlace f ws n j)
    (hpos_lt : bktPlace f ws n j < n) (hn_bd : n < 2 ^ 31)
    (hcnt4_eq : ∀ x < 256,
      (cnt4[x]?.getD 0#32).toNat = countLt f ws n x + countEqUpTo f ws j x) :
    ∀ x < 256,
      ((cnt4.set bkt (((cnt4[bkt]'(by omega)).setWidth 64 + 1#64).setWidth 32))[x]?.getD
        0#32).toNat = countLt f ws n x + countEqUpTo f ws (j + 1) x := by
  intro x hx
  rw [countEqUpTo_succ f ws (by omega) x]
  have hlit_ws : ws[j]'(by omega) = ws[j]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hxb : bkt = x
  · subst hxb
    rw [List.getElem?_set_self (by omega), Option.getD_some,
      BitVec.toNat_setWidth, BitVec.toNat_add, wt_bv32_setWidth64,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : _ + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : _ + 1 < 2 ^ 32), hpos_eq, hlit_ws, ← hbkt_eq]
    simp only [beq_self_eq_true, ↓reduceIte]
    have h1 := hcnt4_eq bkt hx
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    unfold bktPlace at hpos_eq ⊢; rw [← hbkt_eq]; omega
  · rw [List.getElem?_set_ne hxb, hlit_ws, ← hbkt_eq]
    have hne_beq : (bkt == x) = false := beq_false_of_ne hxb
    rw [hne_beq]; simp
    exact hcnt4_eq x hx

private abbrev RadixMem (wvec_ptr ws_ptr tmp_ptr cnt_ptr : BitVec 64)
    (wvec ws tmp cnt : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws ⋆
    array (t := i32) tmp_ptr tmp ⋆ array (t := i32) cnt_ptr cnt ⋆ R

/-- FrameCalc WP soundness proof for `kissat_vector_radix_sort`. -/
public theorem kissat_vector_radix_sort_wp (Γ : Env) :
    ∀ a m Q X, vectorRadixSortSpec a m Q X →
      Func.wp Γ kissat_vector_radix_sort_body a m Q X := by
  rintro ⟨wvec_ptr, ws_ptr, tmp_ptr, cnt_ptr, n, max_off, ⟨⟩⟩ m Q X
    ⟨wvec, ws, tmp, cnt, R, hn_ws, hn_tmp, hcnt_len, hn_bd, hmax_bd, hkeys, hm, hQ⟩
  unfold Func.wp kissat_vector_radix_sort_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64)
        (α := BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32))
        (·.1) (fun (shift, _) => 32 - shift.toNat)
        (fun (shift, wsS, tmpS, cntS) ms =>
          shift.toNat ≤ 32 ∧ shift.toNat % 8 = 0 ∧
          wsS.length = ws.length ∧ tmpS.length = tmp.length ∧ cntS.length = cnt.length ∧
          (wsS.take n.toNat).Perm (ws.take n.toNat) ∧
          SortedRange (fun l => watchOff wvec l % 2 ^ shift.toNat) wsS 0 n.toNat ∧
          (∀ i, n.toNat ≤ i → wsS[i]? = ws[i]?) ∧
          (∀ j < n.toNat, 2 * wsVal wsS j + 1 < wvec.length ∧
            watchOff wvec (wsVal wsS j) ≤ max_off.toNat) ∧
          RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmpS cntS R ms)
        (fun J hJ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ (0#64, ws, tmp, cnt) m ⟨Nat.zero_le _, by simp, rfl, rfl, rfl,
                .refl _, fun _ _ _ _ _ => by simp [Nat.mod_one], fun _ _ => rfl, hkeys, hm⟩)
        (fun J (shift, wsS, tmpS, cntS) ms
            ⟨hsh_le, hsh_mod, hwsS_len, htmpS_len, hcntS_len, hpermS, hsrtS, hsufS, hkeysS, hmS⟩
            ih => ?_)
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsh_lt : shift.toNat < 32 := by bv_omega
            let f : BitVec 32 → Nat := fun x => (watchOff wvec x.toNat / 2 ^ shift.toNat) % 256
            have hf_lt : ∀ i < n.toNat, f (wsS[i]?.getD 0#32) < 256 :=
              fun _ _ => Nat.mod_lt _ (by decide)
            · -- Loop 1: zero cnt[0..255]
                  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                    (·.1) (fun (b, _) => 256 - b.toNat)
                    (fun (b, cnt1) m1 => b.toNat ≤ 256 ∧ cnt1.length = cntS.length ∧
                      (∀ x < b.toNat, cnt1[x]? = some 0#32) ∧
                      RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmpS cnt1 R m1)
                    (fun J1 h1 => by
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact h1 (0#64, cntS) ms
                            ⟨Nat.zero_le _, rfl, fun _ h => by simp at h, hmS⟩)
                    (fun J1 (b, cnt1) m1 ⟨hb_le, hcnt1_len, hcnt1_z, hm1⟩ ih1 => ?_)
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hb_lt : b.toNat < 256 := by bv_omega
                        refine ih1 (b + 1#64, cnt1.set b.toNat 0#32) _ (by bv_omega)
                          ⟨by bv_omega, by rw [List.length_set, hcnt1_len], fun x hx => ?_, ?_⟩
                        · by_cases hxb : x = b.toNat
                          · subst hxb; exact List.getElem?_set_self (by omega)
                          · rw [List.getElem?_set_ne (Ne.symm hxb)]; exact hcnt1_z x (by bv_omega)
                        · framecalc
                    · ftactic =>
                        have hb_eq : b.toNat = 256 := by bv_omega
                        have hcnt1_all : ∀ x < 256, cnt1[x]? = some 0#32 :=
                          fun x hx => hcnt1_z x (hb_eq ▸ hx)
                        -- Loop 2: histogram
                        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                          (·.1) (fun (j, _) => n.toNat - j.toNat)
                          (fun (j, cnt2) m2 => j.toNat ≤ n.toNat ∧ cnt2.length = cntS.length ∧
                            (∀ x < 256, (cnt2[x]?.getD 0#32).toNat = countEqUpTo f wsS j.toNat x) ∧
                            RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmpS cnt2 R m2)
                          (fun J2 h2 => by
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine h2 (0#64, cnt1) m1 ⟨Nat.zero_le _, hcnt1_len, fun x hx => ?_,
                                  hm1⟩
                                rw [show (0#64 : BitVec 64).toNat = 0 from rfl, hcnt1_all x hx,
                                  Option.getD_some, countEqUpTo_zero]; rfl)
                          (fun J2 (j, cnt2) m2 ⟨hj_le, hcnt2_len, hcnt2_eq, hm2⟩ ih2 => ?_)
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hj_lt : j.toNat < n.toNat := by bv_omega
                              have h2_lit : 2 * (wsS[j.toNat]'(by omega)).toNat < wvec.length := by
                                have := (hkeysS j.toNat hj_lt).1
                                rw [wsVal_getElem (by omega)] at this; omega
                              let lit := wsS[j.toNat]'(by omega)
                              let bkt64 : BitVec 64 :=
                                ((wvec[2 * lit.toNat]'h2_lit).setWidth 64 >>>
                                  (shift.toNat % 64)) &&& 255#64
                              have hbkt_eq : bkt64.toNat = f (wsS[j.toNat]?.getD 0#32) := by
                                dsimp only [bkt64, lit, f]
                                rw [radix_bkt_eq h2_lit hsh_lt,
                                  List.getElem?_eq_getElem (by omega : j.toNat < wsS.length),
                                  Option.getD_some]
                              have hbkt_lt : bkt64.toNat < 256 := by
                                rw [hbkt_eq]; exact hf_lt _ hj_lt
                              have hcnt_le_j : (cnt2[bkt64.toNat]'(by omega)).toNat ≤ j.toNat := by
                                have h1 := hcnt2_eq bkt64.toNat hbkt_lt
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
                                have := List.length_filter_le
                                  (fun x => f x == bkt64.toNat) (wsS.take j.toNat)
                                have htl : (wsS.take j.toNat).length ≤ j.toNat := by
                                  rw [List.length_take]; exact Nat.min_le_left _ _
                                unfold countEqUpTo at h1; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ih2 (j + 1#64,
                                      cnt2.set bkt64.toNat ((cnt2[bkt64.toNat]'(by omega)) + 1#32))
                                    _ (by bv_omega) ⟨by bv_omega,
                                      by rw [List.length_set, hcnt2_len], ?_, ?_⟩
                                  · rw [show (j + 1#64).toNat = j.toNat + 1 by bv_omega]
                                    exact radix_hist_cnt_inv hj_lt (by omega) (by omega)
                                      bkt64.toNat hbkt_eq hbkt_lt hcnt_le_j hn_bd hcnt2_eq
                                  · dsimp only [bkt64]; framecalc
                          · ftactic =>
                              have hj_eq : j.toNat = n.toNat := by bv_omega
                              have hcnt2_all : ∀ x < 256,
                                  (cnt2[x]?.getD 0#32).toNat = countEqUpTo f wsS n.toNat x :=
                                fun x hx => by simpa [hj_eq] using hcnt2_eq x hx
                              -- Loop 3: prefix sums
                              refine wp_while_state (ts := [i64, i64])
                                (α := BitVec 64 × BitVec 64 × List (BitVec 32))
                                (fun (b, sum, _) => (b, sum, ()))
                                (fun (b, _, _) => 256 - b.toNat)
                                (fun (b, sum, cnt3) m3 => b.toNat ≤ 256 ∧
                                  sum.toNat = countLt f wsS n.toNat b.toNat ∧
                                  cnt3.length = cntS.length ∧
                                  (∀ x < b.toNat,
                                    (cnt3[x]?.getD 0#32).toNat = countLt f wsS n.toNat x) ∧
                                  (∀ x, b.toNat ≤ x → x < 256 →
                                    (cnt3[x]?.getD 0#32).toNat = countEqUpTo f wsS n.toNat x) ∧
                                  RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmpS cnt3 R m3)
                                (fun J3 h3 => by
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact h3 (0#64, 0#64, cnt2) m2 ⟨Nat.zero_le _,
                                        by simp [countLt_zero], hcnt2_len,
                                        fun _ h => by simp at h, fun x _ hx => hcnt2_all x hx, hm2⟩)
                                (fun J3 (b, sum, cnt3) m3
                                    ⟨hb_le3, hsum_eq, hcnt3_len, hcnt3_lo, hcnt3_hi, hm3⟩ ih3 => ?_)
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hb_lt3 : b.toNat < 256 := by bv_omega
                                    have hcount_le_n : ∀ k, countLt f wsS n.toNat k ≤ n.toNat :=
                                      fun k => by
                                        unfold countLt
                                        have h1 := List.length_filter_le (fun x => f x < k)
                                          (wsS.take n.toNat)
                                        have h2 : (wsS.take n.toNat).length ≤ n.toNat := by
                                          rw [List.length_take]; exact Nat.min_le_left _ _
                                        omega
                                    have hsum_le : sum.toNat ≤ n.toNat := by
                                      rw [hsum_eq]; exact hcount_le_n _
                                    have hc_b_eq : (cnt3[b.toNat]'(by omega)).toNat =
                                        countEqUpTo f wsS n.toNat b.toNat := by
                                      have := hcnt3_hi b.toNat (Nat.le_refl _) hb_lt3
                                      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                        at this
                                    have hsum_next : sum.toNat +
                                        (cnt3[b.toNat]'(by omega)).toNat =
                                        countLt f wsS n.toNat (b.toNat + 1) := by
                                      rw [hsum_eq, hc_b_eq, ← countLt_succ_bkt]
                                    have hsum_next_le : sum.toNat +
                                        (cnt3[b.toNat]'(by omega)).toNat ≤ n.toNat := by
                                      rw [hsum_next]; exact hcount_le_n _
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine ih3 (b + 1#64,
                                            sum + (cnt3[b.toNat]'(by omega)).setWidth 64,
                                            cnt3.set b.toNat (sum.setWidth 32))
                                          _ (by bv_omega)
                                          ⟨by bv_omega, ?_, by rw [List.length_set, hcnt3_len],
                                           fun x hx => ?_, fun x hbx hx => ?_, ?_⟩
                                        · rw [BitVec.toNat_add, wt_bv32_setWidth64,
                                            Nat.mod_eq_of_lt (by omega : sum.toNat + _ < 2 ^ 64),
                                            hsum_next, show (b + 1#64).toNat = b.toNat + 1 by
                                              bv_omega]
                                        · by_cases hxb : x = b.toNat
                                          · subst hxb
                                            rw [List.getElem?_set_self (by omega), Option.getD_some,
                                              BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
                                              hsum_eq]
                                          · rw [List.getElem?_set_ne (Ne.symm hxb)]
                                            exact hcnt3_lo x (by bv_omega)
                                        · rw [List.getElem?_set_ne (by bv_omega)]
                                          exact hcnt3_hi x (by bv_omega) hx
                                        · framecalc
                                · ftactic =>
                                    have hb_eq3 : b.toNat = 256 := by bv_omega
                                    -- Loop 4: scatter to tmp
                                    refine wp_while_state1 (t := i64)
                                      (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
                                      (·.1) (fun (j, _) => n.toNat - j.toNat)
                                      (fun (j, tmp4, cnt4) m4 => j.toNat ≤ n.toNat ∧
                                        tmp4.length = tmpS.length ∧ cnt4.length = cntS.length ∧
                                        (∀ x < 256,
                                          (cnt4[x]?.getD 0#32).toNat =
                                            countLt f wsS n.toNat x +
                                              countEqUpTo f wsS j.toNat x) ∧
                                        (∀ i < j.toNat, tmp4[bktPlace f wsS n.toNat i]? = wsS[i]?) ∧
                                        RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr
                                          wvec wsS tmp4 cnt4 R m4)
                                      (fun J4 h4 => by
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact h4 (0#64, tmpS, cnt3) m3
                                              ⟨Nat.zero_le _, rfl, hcnt3_len,
                                               fun x hx => by
                                                 simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                                                   countEqUpTo_zero, Nat.add_zero]
                                                 exact hcnt3_lo x (hb_eq3 ▸ hx),
                                               fun _ h => by simp at h, hm3⟩)
                                      (fun J4 (j, tmp4, cnt4) m4
                                          ⟨hj_le4, htmp4_len, hcnt4_len, hcnt4_eq, hplace4, hm4⟩
                                          ih4 => ?_)
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hj_lt4 : j.toNat < n.toNat := by bv_omega
                                          have h2_lit :
                                              2 * (wsS[j.toNat]'(by omega)).toNat <
                                                wvec.length := by
                                            have := (hkeysS j.toNat hj_lt4).1
                                            rw [wsVal_getElem (by omega)] at this; omega
                                          let lit := wsS[j.toNat]'(by omega)
                                          let bkt64 : BitVec 64 :=
                                            ((wvec[2 * lit.toNat]'h2_lit).setWidth 64 >>>
                                              (shift.toNat % 64)) &&& 255#64
                                          have hbkt_eq :
                                              bkt64.toNat = f (wsS[j.toNat]?.getD 0#32) := by
                                            dsimp only [bkt64, lit, f]
                                            rw [radix_bkt_eq h2_lit hsh_lt,
                                              List.getElem?_eq_getElem
                                                (by omega : j.toNat < wsS.length),
                                              Option.getD_some]
                                          have hbkt_lt : bkt64.toNat < 256 := by
                                            rw [hbkt_eq]; exact hf_lt _ hj_lt4
                                          have hpos_eq : (cnt4[bkt64.toNat]'(by omega)).toNat =
                                              bktPlace f wsS n.toNat j.toNat := by
                                            have h1 := hcnt4_eq bkt64.toNat hbkt_lt
                                            rw [List.getElem?_eq_getElem (by omega),
                                              Option.getD_some] at h1
                                            unfold bktPlace; rw [← hbkt_eq, h1]
                                          have hpos_lt :
                                              bktPlace f wsS n.toNat j.toNat < n.toNat :=
                                            countLt_add_countEq_lt hj_lt4 (by omega) hf_lt
                                          have hpos64_lt :
                                              ((cnt4[bkt64.toNat]'(by omega)).setWidth 64).toNat <
                                                tmp4.length := by
                                            rw [wt_bv32_setWidth64, hpos_eq]; omega
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine ih4 (j + 1#64,
                                                  tmp4.set ((cnt4[bkt64.toNat]'(by omega)).setWidth
                                                    64).toNat (wsS[j.toNat]'(by omega)),
                                                  cnt4.set bkt64.toNat
                                                    (((cnt4[bkt64.toNat]'(by omega)).setWidth 64 +
                                                      1#64).setWidth 32))
                                                _ (by bv_omega)
                                                ⟨by bv_omega, by rw [List.length_set, htmp4_len],
                                                 by rw [List.length_set, hcnt4_len], ?_,
                                                 fun i hi => ?_, ?_⟩
                                              · rw [show (j + 1#64).toNat = j.toNat + 1 by bv_omega]
                                                exact radix_scatter_step_inv hj_lt4 (by omega)
                                                  (by omega) hbkt_eq hbkt_lt hpos_eq hpos_lt hn_bd
                                                  hcnt4_eq
                                              · have hdst :
                                                    ((cnt4[bkt64.toNat]'(by omega)).setWidth
                                                      64).toNat =
                                                      bktPlace f wsS n.toNat j.toNat := by
                                                  rw [wt_bv32_setWidth64, hpos_eq]
                                                rw [hdst]; by_cases hij : i = j.toNat
                                                · subst hij
                                                  rw [List.getElem?_set_self (by omega),
                                                    List.getElem?_eq_getElem (by omega)]
                                                · rw [List.getElem?_set_ne
                                                    (Ne.symm (bktPlace_inj (by bv_omega) hj_lt4
                                                      (by omega) hf_lt))]
                                                  exact hplace4 i (by bv_omega)
                                              · dsimp only [bkt64]; framecalc
                                      · ftactic =>
                                          have hj_eq4 : j.toNat = n.toNat := by bv_omega
                                          have hpost := radix_scatter_post (by omega)
                                            (by rw [htmp4_len, htmpS_len]; exact hn_tmp)
                                            (sortedRange_u32_bridge hsrtS)
                                            (fun i hi => hplace4 i (hj_eq4 ▸ hi))
                                          -- Loop 5: copy back tmp -> ws
                                          refine wp_while_state1 (t := i64)
                                            (α := BitVec 64 × List (BitVec 32))
                                            (·.1) (fun (j, _) => n.toNat - j.toNat)
                                            (fun (j, ws5) m5 => j.toNat ≤ n.toNat ∧
                                              ws5.length = wsS.length ∧
                                              (∀ i < j.toNat, ws5[i]? = tmp4[i]?) ∧
                                              (∀ i, n.toNat ≤ i → ws5[i]? = wsS[i]?) ∧
                                              RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr
                                                wvec ws5 tmp4 cnt4 R m5)
                                            (fun J5 h5 => by
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  exact h5 (0#64, wsS) m4 ⟨Nat.zero_le _, rfl,
                                                    fun _ h => by simp at h, fun _ _ => rfl, hm4⟩)
                                            (fun J5 (j, ws5) m5
                                                ⟨hj_le5, hws5_len, hws5_pref, hws5_suf, hm5⟩
                                                ih5 => ?_)
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hj_lt5 : j.toNat < n.toNat := by bv_omega
                                                refine ih5 (j + 1#64,
                                                    ws5.set j.toNat (tmp4[j.toNat]'(by omega)))
                                                  _ (by bv_omega)
                                                  ⟨by bv_omega, by rw [List.length_set, hws5_len],
                                                   fun i hi => ?_, fun i hi => ?_, ?_⟩
                                                · by_cases hij : i = j.toNat
                                                  · subst hij
                                                    rw [List.getElem?_set_self (by omega),
                                                      List.getElem?_eq_getElem (by omega)]
                                                  · rw [List.getElem?_set_ne (Ne.symm hij)]
                                                    exact hws5_pref i (by bv_omega)
                                                · rw [List.getElem?_set_ne (by omega : j.toNat ≠ i)]
                                                  exact hws5_suf i hi
                                                · framecalc
                                            · ftactic =>
                                                have hj_eq5 : j.toNat = n.toNat := by bv_omega
                                                have htake_ws5 :
                                                    ws5.take n.toNat = tmp4.take n.toNat := by
                                                  apply List.ext_getElem
                                                    (by simp [hws5_len, htmp4_len, hwsS_len,
                                                      htmpS_len, hn_ws, hn_tmp])
                                                  intro k hk1 _
                                                  simp only [List.length_take] at hk1
                                                  have hkn : k < n.toNat := by omega
                                                  have hk := hws5_pref k (hj_eq5 ▸ hkn)
                                                  rw [List.getElem?_eq_getElem (by omega),
                                                    List.getElem?_eq_getElem (by omega),
                                                    Option.some.injEq] at hk
                                                  simp only [List.getElem_take]; exact hk
                                                have hsrt_ws5 :
                                                    SortedRange (fun l =>
                                                      watchOff wvec l % 2 ^ (shift.toNat + 8))
                                                      ws5 0 n.toNat := by
                                                  refine sortedRange_u32_unbridge
                                                    fun a b _ hab hbn => ?_
                                                  have ha := hws5_pref a (hj_eq5 ▸ (by omega))
                                                  have hb := hws5_pref b (hj_eq5 ▸ hbn)
                                                  have hwa : wsVal ws5 a = wsVal tmp4 a := by
                                                    unfold wsVal; rw [ha]
                                                  have hwb : wsVal ws5 b = wsVal tmp4 b := by
                                                    unfold wsVal; rw [hb]
                                                  change watchOff wvec (BitVec.ofNat 32
                                                      (wsVal ws5 a)).toNat % 2 ^ (shift.toNat + 8) ≤
                                                    watchOff wvec (BitVec.ofNat 32
                                                      (wsVal ws5 b)).toNat % 2 ^ (shift.toNat + 8)
                                                  rw [hwa, hwb]
                                                  exact hpost.2 a b (Nat.zero_le _) hab hbn
                                                have hsh_add : (shift + 8#64).toNat =
                                                    shift.toNat + 8 := by bv_omega
                                                have htake_eq : ∀ j < n.toNat,
                                                    ∃ k < n.toNat, wsVal ws5 j = wsVal wsS k := by
                                                  intro j hj
                                                  have hin0 : (ws5.take n.toNat)[j]'(by
                                                        simp [hws5_len, hwsS_len, hn_ws, hj]) ∈
                                                      ws5.take n.toNat := List.getElem_mem _
                                                  have hin : ws5[j]'(by omega) ∈
                                                      ws5.take n.toNat := by
                                                    simpa [List.getElem_take] using hin0
                                                  have hin2 : ws5[j]'(by omega) ∈
                                                      wsS.take n.toNat :=
                                                    (htake_ws5 ▸ hpost.1).mem_iff.mp hin
                                                  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin2
                                                  have hkn : k < n.toNat := by
                                                    simp [hwsS_len, hn_ws] at hk; exact hk
                                                  rw [List.getElem_take] at hkeq
                                                  refine ⟨k, hkn, ?_⟩
                                                  unfold wsVal
                                                  rw [List.getElem?_eq_getElem (by omega),
                                                    List.getElem?_eq_getElem (by omega), hkeq]
                                                refine ih (shift + 8#64, ws5, tmp4, cnt4) m5
                                                  (by dsimp only; rw [hsh_add]; omega)
                                                  ⟨by rw [hsh_add]; omega, by rw [hsh_add]; omega,
                                                   hws5_len.trans hwsS_len,
                                                   htmp4_len.trans htmpS_len,
                                                   hcnt4_len.trans hcntS_len,
                                                   (htake_ws5 ▸ hpost.1).trans hpermS,
                                                   by rw [hsh_add]; exact hsrt_ws5,
                                                   fun i hi => (hws5_suf i hi).trans (hsufS i hi),
                                                   fun j hj => ?_, hm5⟩
                                                obtain ⟨k, hk, heq⟩ := htake_eq j hj
                                                rw [heq]; exact hkeysS k hk
        · ftactic =>
            have hzero : max_off >>> shift.toNat = 0#64 := by bv_omega
            have hsrt_full := radix_sorted_finish hmax_bd (fun j hj => (hkeysS j hj).2)
              (fun h => h.2 hzero) hsh_le hsrtS
            exact hQ wsS tmpS cntS ms hwsS_len htmpS_len hcntS_len hpermS
              hsrt_full hsufS hmS
        · ftactic =>
            have hsh_ge32 : ¬ shift.toNat < 32 := by bv_omega
            have hsrt_full := radix_sorted_finish hmax_bd (fun j hj => (hkeysS j hj).2)
              (fun h => hsh_ge32 h.1) hsh_le hsrtS
            exact hQ wsS tmpS cntS ms hwsS_len htmpS_len hcntS_len hpermS hsrt_full hsufS hmS

end LeanQbe.T.Examples.Kissat.Proofs.Watch
