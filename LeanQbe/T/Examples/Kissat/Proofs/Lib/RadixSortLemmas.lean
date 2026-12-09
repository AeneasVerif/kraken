/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# Shared LSD Radix-Sort & C0 Array/Loop Proof Kit (`Proofs.Lib.RadixSortLemmas`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas

open Std.ExtHashMap LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-! ## 1. Closed-Form Stride-8, Offset, Byte-Extract & Truncation Lemmas -/

private theorem bv64_mul8_eq (a : BitVec 64) : BitVec.ofNat 64 (8 * a.toNat) = a * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]
public theorem bv64_add_off_toNat (k : Nat) {a : BitVec 64} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]
public theorem bv64_sub_off_toNat (k : Nat) {a : BitVec 64} (hk : k < 2 ^ 64) (h : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have hle : BitVec.ofNat 64 k ≤ a :=
    BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact h)
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
public theorem bv64_trunc32_toNat {a : BitVec 64} (h : a.toNat < 2 ^ 32) :
    (a.setWidth 32).toNat = a.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
public theorem bv64_trunc32_eq_ofNat {a : BitVec 64} (h : a.toNat < 2 ^ 32) :
    a.setWidth 32 = BitVec.ofNat 32 a.toNat :=
  BitVec.eq_of_toNat_eq (by rw [bv64_trunc32_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])
public theorem bv32_zext64_add1_trunc32 (x : BitVec 32) :
    (x.setWidth 64 + 1#64).setWidth 32 = x + 1#32 := by
  apply BitVec.eq_of_toNat_eq; have hx := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, bv32_zext64_toNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by pruned_omega : x.toNat + 1 < 2 ^ 64),
    BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
private theorem bv64_and255_toNat (x : BitVec 64) : (x &&& 255#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
public theorem bv64_byte_nat_toNat (x : BitVec 64) (sh : Nat) :
    ((x >>> sh) &&& 255#64).toNat = (x.toNat / 2 ^ sh) % 256 := by
  rw [bv64_and255_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
public theorem bv64_byte_nat_lt (x : BitVec 64) (sh : Nat) :
    ((x >>> sh) &&& 255#64).toNat < 256 := by
  rw [bv64_and255_toNat]; exact Nat.mod_lt _ (by decide)

/-! ## 2. Pure 256-Way LSD Radix-Sort Counting, Prefix Sums & Stable Scatter -/

public noncomputable def rdxCount (f : Nat → Nat) (k b : Nat) : Nat :=
  ((List.range k).filter (fun i => f i == b)).length
public noncomputable def rdxPrefix (f : Nat → Nat) (n b : Nat) : Nat :=
  ((List.range n).filter (fun i => decide (f i < b))).length
public noncomputable def rdxPlace (f : Nat → Nat) (n j : Nat) : Nat :=
  rdxPrefix f n (f j) + rdxCount f j (f j)
public theorem rdxCount_zero (f : Nat → Nat) (b : Nat) : rdxCount f 0 b = 0 := by
  unfold rdxCount; rfl
private theorem rdxCount_succ (f : Nat → Nat) (k b : Nat) :
    rdxCount f (k + 1) b = rdxCount f k b + if f k = b then 1 else 0 := by
  unfold rdxCount; rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : f k = b <;> simp [h]
private theorem rdxCount_le (f : Nat → Nat) (k b : Nat) : rdxCount f k b ≤ k := by
  unfold rdxCount; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
private theorem rdxCount_mono (f : Nat → Nat) {a m : Nat} (ham : a ≤ m) (b : Nat) :
    rdxCount f a b ≤ rdxCount f m b := by
  induction m with
  | zero => rw [Nat.eq_zero_of_le_zero ham]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le ham with hlt | rfl
    · rw [rdxCount_succ]; exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_add_right _ _)
    · exact Nat.le_refl _
private theorem rdxCount_lt_of_eq (f : Nat → Nat) {i n b : Nat} (hin : i < n) (heq : f i = b) :
    rdxCount f i b < rdxCount f n b := by
  have h1 : rdxCount f i b < rdxCount f (i + 1) b := by
    rw [rdxCount_succ, ite_eq_left heq]; exact Nat.lt_succ_self _
  exact Nat.lt_of_lt_of_le h1 (rdxCount_mono f hin b)
private theorem filter_false_nil {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs <;> simp [*]
private theorem rdxPrefix_zero (f : Nat → Nat) (n : Nat) : rdxPrefix f n 0 = 0 := by
  unfold rdxPrefix; simp [filter_false_nil]
private theorem rdxPrefix_succ (f : Nat → Nat) (n b : Nat) :
    rdxPrefix f n (b + 1) = rdxPrefix f n b + rdxCount f n b := by
  unfold rdxPrefix rdxCount
  induction (List.range n) with
  | nil => rfl
  | cons i t ih =>
    simp only [List.filter_cons]
    by_cases h1 : f i < b
    · simp [h1, Nat.lt_succ_of_lt h1, beq_false_of_ne (Nat.ne_of_lt h1), ih]; omega
    · by_cases h2 : f i = b
      · subst h2; simp [h1, Nat.lt_succ_self _, ih]; omega
      · simp [h1, show ¬ f i < b + 1 by omega, beq_false_of_ne h2, ih]
private theorem rdxPrefix_mono (f : Nat → Nat) (n : Nat) {a b : Nat} (hab : a ≤ b) :
    rdxPrefix f n a ≤ rdxPrefix f n b := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero hab]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · rw [rdxPrefix_succ]; exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_add_right _ _)
    · exact Nat.le_refl _
private theorem rdxPrefix_le_n (f : Nat → Nat) (n b : Nat) : rdxPrefix f n b ≤ n := by
  unfold rdxPrefix; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
private theorem rdxPrefix_add_count_le (f : Nat → Nat) (n b : Nat) :
    rdxPrefix f n b + rdxCount f n b ≤ n := by
  rw [← rdxPrefix_succ]; exact rdxPrefix_le_n f n (b + 1)
private theorem rdxPlace_lt {f : Nat → Nat} {n j : Nat} (hj : j < n) : rdxPlace f n j < n := by
  unfold rdxPlace; have := rdxCount_lt_of_eq f hj rfl; have := rdxPrefix_add_count_le f n (f j)
  omega
private theorem rdxPlace_lt_of_f_lt {f : Nat → Nat} {n a b : Nat} (ha : a < n) (hlt : f a < f b) :
    rdxPlace f n a < rdxPlace f n b := by
  unfold rdxPlace; have := rdxCount_lt_of_eq f ha rfl; have := rdxPrefix_succ f n (f a)
  have := rdxPrefix_mono f n (by omega : f a + 1 ≤ f b); omega
private theorem rdxPlace_inj_lt {f : Nat → Nat} {n i j : Nat} (hij : i < j) (hj : j < n) :
    rdxPlace f n i ≠ rdxPlace f n j := by
  rcases Nat.lt_trichotomy (f i) (f j) with hlt | heq | hgt
  · exact Nat.ne_of_lt (rdxPlace_lt_of_f_lt (Nat.lt_trans hij hj) hlt)
  · unfold rdxPlace; rw [heq]; have := rdxCount_lt_of_eq f hij heq; omega
  · exact Nat.ne_of_gt (rdxPlace_lt_of_f_lt hj hgt)
private theorem rdxPlace_inj {f : Nat → Nat} {n i j : Nat}
    (hij : i ≠ j) (hi : i < n) (hj : j < n) : rdxPlace f n i ≠ rdxPlace f n j := by
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact rdxPlace_inj_lt hlt hj
  · exact absurd rfl hij
  · exact Ne.symm (rdxPlace_inj_lt hgt hi)
private theorem perm_of_nodup_subset_len {α : Type _} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) (hlen : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons _ _ => simp at hlen
  | cons a t ih =>
    have ha_nd := List.nodup_cons.mp hnd
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (hsub a List.mem_cons_self)
    refine (List.Perm.cons a (ih ha_nd.2 (fun x hx => ?_)
      (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega))).trans
      List.perm_middle.symm
    have hxy := hsub x (List.mem_cons_of_mem a hx)
    simp only [List.mem_append, List.mem_cons] at hxy ⊢
    exact hxy.elim Or.inl (fun h => h.elim (fun h' => absurd (h' ▸ hx) ha_nd.1) Or.inr)
private theorem rdx_place_surj {f : Nat → Nat} {n : Nat} :
    ((List.finRange n).map (fun i : Fin n => (⟨rdxPlace f n i.1, rdxPlace_lt i.2⟩ : Fin n))).Perm
      (List.finRange n) ∧ ∀ u < n, ∃ iu < n, rdxPlace f n iu = u := by
  let pFn : Fin n → Fin n := fun i => ⟨rdxPlace f n i.1, rdxPlace_lt i.2⟩
  have hinj : Function.Injective pFn := fun a b hab =>
    Classical.byContradiction fun hne =>
      rdxPlace_inj (fun h => hne (Fin.ext h)) a.2 b.2 (congrArg Fin.val hab)
  have hperm : ((List.finRange n).map pFn).Perm (List.finRange n) :=
    perm_of_nodup_subset_len ((List.nodup_finRange n).map pFn fun _ _ h hne => h (hinj hne))
      (fun u _ => List.mem_finRange u) (by simp)
  refine ⟨hperm, fun u hu => ?_⟩
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (hperm.mem_iff.mpr (List.mem_finRange ⟨u, hu⟩))
  exact ⟨i.1, i.2, congrArg Fin.val hi⟩
public theorem rdx_scatter_perm {α : Type} {f : Nat → Nat} {n : Nat} {src dst : List α}
    (hsrc : n ≤ src.length) (hdst : n ≤ dst.length)
    (hplace : ∀ i < n, dst[rdxPlace f n i]? = src[i]?) : (dst.take n).Perm (src.take n) := by
  have hfin := (rdx_place_surj (f := f) (n := n)).1
  have htake : ∀ {xs : List α} (hl : n ≤ xs.length),
      xs.take n = (List.finRange n).map (fun i : Fin n => xs[i.1]'(Nat.lt_of_lt_of_le i.2 hl)) :=
    fun hl => List.ext_getElem (by simp [hl]) fun _ _ _ => by simp
  have h1 := (hfin.map (fun u : Fin n => dst[u.1]'(Nat.lt_of_lt_of_le u.2 hdst))).symm
  rw [List.map_map] at h1
  have hfn : ((fun u : Fin n => dst[u.1]'(Nat.lt_of_lt_of_le u.2 hdst)) ∘
      (fun i : Fin n => (⟨rdxPlace f n i.1, rdxPlace_lt i.2⟩ : Fin n))) =
      (fun i : Fin n => src[i.1]'(Nat.lt_of_lt_of_le i.2 hsrc)) := funext fun i => by
    have hp := hplace i.1 i.2
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (rdxPlace_lt i.2) hdst),
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.2 hsrc), Option.some.injEq] at hp
    exact hp
  rw [htake hdst, htake hsrc, ← hfn]; exact h1
private theorem rdx_mod_split (k sh : Nat) :
    k % 2 ^ (sh + 8) = ((k / 2 ^ sh) % 256) * 2 ^ sh + k % 2 ^ sh := by
  have hpow : 2 ^ (sh + 8) = 2 ^ sh * 256 := Nat.pow_add 2 sh 8
  have hpos : 0 < 2 ^ sh := Nat.pos_of_ne_zero (by simp)
  have hlt : (k % 2 ^ (sh + 8)) % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ hpos
  have hdiv2 : k / 2 ^ sh = (k % 2 ^ (sh + 8)) / 2 ^ sh + 256 * (k / 2 ^ (sh + 8)) := by
    have hm1 := Nat.div_add_mod k (2 ^ (sh + 8))
    have hm2 := Nat.div_add_mod (k % 2 ^ (sh + 8)) (2 ^ sh)
    conv => lhs; rw [show k = 2 ^ sh * ((k % 2 ^ (sh + 8)) / 2 ^ sh +
      256 * (k / 2 ^ (sh + 8))) + (k % 2 ^ (sh + 8)) % 2 ^ sh by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow]; omega]
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hlt_b : (k % 2 ^ (sh + 8)) / 2 ^ sh < 256 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    calc k % 2 ^ (sh + 8) < 2 ^ (sh + 8) := Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
      _ = 256 * 2 ^ sh := by rw [hpow, Nat.mul_comm]
  have hf_eq : (k / 2 ^ sh) % 256 = (k % 2 ^ (sh + 8)) / 2 ^ sh := by
    rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_b]
  have hmod_eq : k % 2 ^ sh = (k % 2 ^ (sh + 8)) % 2 ^ sh :=
    (Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 (Nat.le_add_right sh 8))).symm
  have := Nat.div_add_mod (k % 2 ^ (sh + 8)) (2 ^ sh)
  rw [hf_eq, hmod_eq, Nat.mul_comm _ (2 ^ sh)]; omega
public theorem rdx_scatter_perm_sorted {α : Type} (d : α) (key : α → Nat) {sh n : Nat}
    {src dst : List α} (hsrc : n ≤ src.length) (hdst : n ≤ dst.length)
    (hsrt0 : ∀ i j, i ≤ j → j < n → key (src[i]?.getD d) % 2 ^ sh ≤ key (src[j]?.getD d) % 2 ^ sh)
    (hplace : ∀ i < n,
      dst[rdxPlace (fun i => (key (src[i]?.getD d) / 2 ^ sh) % 256) n i]? = src[i]?) :
    (dst.take n).Perm (src.take n) ∧
    (∀ u v, u ≤ v → v < n →
      key (dst[u]?.getD d) % 2 ^ (sh + 8) ≤ key (dst[v]?.getD d) % 2 ^ (sh + 8)) := by
  let f : Nat → Nat := fun i => (key (src[i]?.getD d) / 2 ^ sh) % 256
  refine ⟨rdx_scatter_perm hsrc hdst hplace, fun u v huv hvn => ?_⟩
  have hsurj := (rdx_place_surj (f := f) (n := n)).2
  obtain ⟨iu, hiu, hpu⟩ := hsurj u (Nat.lt_of_le_of_lt huv hvn)
  obtain ⟨iv, hiv, hpv⟩ := hsurj v hvn
  have htu : dst[u]? = src[iu]? := hpu ▸ hplace iu hiu
  have htv : dst[v]? = src[iv]? := hpv ▸ hplace iv hiv
  rw [htu, htv, rdx_mod_split _ sh, rdx_mod_split _ sh]
  change f iu * 2 ^ sh + key (src[iu]?.getD d) % 2 ^ sh ≤
    f iv * 2 ^ sh + key (src[iv]?.getD d) % 2 ^ sh
  rcases Nat.lt_trichotomy (f iu) (f iv) with hlt | heq | hgt
  · have hmul : (f iu + 1) * 2 ^ sh ≤ f iv * 2 ^ sh := Nat.mul_le_mul_right (2 ^ sh) hlt
    have hrm : key (src[iu]?.getD d) % 2 ^ sh < 2 ^ sh :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · rw [heq]
    have hle_i : iu ≤ iv := Classical.byContradiction fun hnot => by
      have hcnt_lt := rdxCount_lt_of_eq f (Nat.lt_of_not_le hnot) rfl
      unfold rdxPlace at hpu hpv; rw [heq] at hpu; omega
    exact Nat.add_le_add_left (hsrt0 iu iv hle_i hiv) _
  · exact absurd (rdxPlace_lt_of_f_lt hiv hgt) (by rw [hpu, hpv]; omega)
public theorem rdx_sorted_finish {key : Nat → Nat} {n sh : Nat} {max_off : BitVec 64}
    (hmax : max_off.toNat < 2 ^ 32) (hkeys : ∀ j < n, key j ≤ max_off.toNat)
    (hstop : ¬ (sh < 32 ∧ (max_off >>> sh) ≠ 0#64)) (hsh_le : sh ≤ 32)
    (hsrt : ∀ i j, i ≤ j → j < n → key i % 2 ^ sh ≤ key j % 2 ^ sh) :
    ∀ i j, i ≤ j → j < n → key i ≤ key j := by
  have hlt_pow : ∀ k ≤ max_off.toNat, k < 2 ^ sh := fun k hk => by
    rcases Nat.lt_or_eq_of_le hsh_le with h32 | rfl
    · have hzero : max_off >>> sh = 0#64 := Classical.byContradiction fun hne => hstop ⟨h32, hne⟩
      have h0 := congrArg BitVec.toNat hzero
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h0
      exact Nat.lt_of_le_of_lt hk
        ((Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero (by simp))).mp (by simpa using h0))
    · exact Nat.lt_of_le_of_lt hk hmax
  intro i j hij hjn; have hs := hsrt i j hij hjn
  rwa [Nat.mod_eq_of_lt (hlt_pow _ (hkeys i (Nat.lt_of_le_of_lt hij hjn))),
    Nat.mod_eq_of_lt (hlt_pow _ (hkeys j hjn))] at hs

/-! ## 3. Width-Polymorphic Counter, Prefix-Sum & Scatter Step Invariants -/

private theorem bvw_add_toNat {w : Nat} {a b : BitVec w} (h : a.toNat + b.toNat < 2 ^ w) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bvw_add1_toNat {w : Nat} (hw : 1 < 2 ^ w) {a : BitVec w}
    (h : a.toNat + 1 < 2 ^ w) : (a + BitVec.ofNat w 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt h]
private theorem rdx_zero_step {α : Type} (z : α) {cnt : List α} {b : Nat}
    (hb : b < cnt.length) (hprev : ∀ k < b, cnt[k]? = some z) :
    ∀ k < b + 1, (cnt.set b z)[k]? = some z := fun k hk => by
  by_cases hkb : k = b
  · subst hkb; exact List.getElem?_set_self hb
  · rw [List.getElem?_set_ne (Ne.symm hkb)]; exact hprev k (by pruned_omega)
private theorem rdx_hist_step {w : Nat} (hw : 1 < 2 ^ w) {f : Nat → Nat} {cnt : List (BitVec w)}
    {j bkt : Nat} (hj_bd : j + 1 < 2 ^ w) (hbkt_lt : bkt < 256) (hbkt_len : bkt < cnt.length)
    (hbkt_eq : bkt = f j) (hprev : ∀ k < 256, (cnt[k]?.getD 0#w).toNat = rdxCount f j k) :
    ∀ k < 256, ((cnt.set bkt (cnt[bkt]'hbkt_len + BitVec.ofNat w 1))[k]?.getD 0#w).toNat =
      rdxCount f (j + 1) k := fun k hk => by
  rw [rdxCount_succ]
  by_cases hkb : k = bkt
  · subst hkb
    have hval : (cnt[k]'hbkt_len).toNat = rdxCount f j k := by
      have h1 := hprev k hbkt_lt; rwa [List.getElem?_eq_getElem hbkt_len, Option.getD_some] at h1
    have hle := rdxCount_le f j k
    rw [List.getElem?_set_self hbkt_len, Option.getD_some,
      bvw_add1_toNat hw (a := cnt[k]'hbkt_len) (by rw [hval]; omega), hval,
      ite_eq_left hbkt_eq.symm]
  · rw [List.getElem?_set_ne (Ne.symm hkb), hprev k hk,
      ite_eq_right (fun heq => hkb (heq.symm.trans hbkt_eq.symm)), Nat.add_zero]
public theorem rdx_hist_step32 {f : Nat → Nat} {cnt : List (BitVec 32)} {j bkt : Nat}
    (hj_bd : j + 1 < 2 ^ 32) (hbkt_lt : bkt < 256) (hbkt_len : bkt < cnt.length)
    (hbkt_eq : bkt = f j) (hprev : ∀ k < 256, (cnt[k]?.getD 0#32).toNat = rdxCount f j k) :
    ∀ k < 256, ((cnt.set bkt (cnt[bkt]'hbkt_len + 1#32))[k]?.getD 0#32).toNat =
      rdxCount f (j + 1) k := rdx_hist_step (by decide) hj_bd hbkt_lt hbkt_len hbkt_eq hprev
public theorem rdx_hist_step64 {f : Nat → Nat} {cnt : List (BitVec 64)} {j bkt : Nat}
    (hj_bd : j + 1 < 2 ^ 64) (hbkt_lt : bkt < 256) (hbkt_len : bkt < cnt.length)
    (hbkt_eq : bkt = f j) (hprev : ∀ k < 256, (cnt[k]?.getD 0#64).toNat = rdxCount f j k) :
    ∀ k < 256, ((cnt.set bkt (cnt[bkt]'hbkt_len + 1#64))[k]?.getD 0#64).toNat =
      rdxCount f (j + 1) k := rdx_hist_step (by decide) hj_bd hbkt_lt hbkt_len hbkt_eq hprev
private theorem rdx_prefix_step {w : Nat} {f : Nat → Nat} {cnt : List (BitVec w)} {b n : Nat}
    {pos : BitVec w} (hn : n < 2 ^ w) (hb_lt : b < 256) (hb_len : b < cnt.length)
    (hpos : pos.toNat = rdxPrefix f n b)
    (hlo : ∀ k < b, (cnt[k]?.getD 0#w).toNat = rdxPrefix f n k)
    (hhi : ∀ k, b ≤ k → k < 256 → (cnt[k]?.getD 0#w).toNat = rdxCount f n k) :
    (pos + cnt[b]'hb_len).toNat = rdxPrefix f n (b + 1) ∧
    (∀ k < b + 1, ((cnt.set b pos)[k]?.getD 0#w).toNat = rdxPrefix f n k) ∧
    (∀ k, b + 1 ≤ k → k < 256 → ((cnt.set b pos)[k]?.getD 0#w).toNat = rdxCount f n k) := by
  have hc : (cnt[b]'hb_len).toNat = rdxCount f n b := by
    have h1 := hhi b (Nat.le_refl _) hb_lt
    rwa [List.getElem?_eq_getElem hb_len, Option.getD_some] at h1
  have hsum_le := rdxPrefix_add_count_le f n b
  refine ⟨?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [bvw_add_toNat (a := pos) (b := cnt[b]'hb_len) (by rw [hpos, hc]; omega),
      hpos, hc, ← rdxPrefix_succ]
  · by_cases hkb : k = b
    · subst hkb; rw [List.getElem?_set_self hb_len, Option.getD_some, hpos]
    · rw [List.getElem?_set_ne (Ne.symm hkb)]; exact hlo k (by pruned_omega)
  · rw [List.getElem?_set_ne (by pruned_omega)]; exact hhi k (by pruned_omega) hk2
private theorem rdx_scatter_step {w : Nat} (hw : 1 < 2 ^ w) {α : Type} {f : Nat → Nat}
    {src dst : List α} {cnt : List (BitVec w)} {j n bkt : Nat}
    (hj : j < n) (hn_src : n ≤ src.length) (hn_dst : n ≤ dst.length) (hn : n < 2 ^ w)
    (hbkt_lt : bkt < 256) (hbkt_len : bkt < cnt.length) (hbkt_eq : bkt = f j)
    (hcnt : ∀ k < 256, (cnt[k]?.getD 0#w).toNat = rdxPrefix f n k + rdxCount f j k)
    (hplace : ∀ i < j, dst[rdxPlace f n i]? = src[i]?) :
    let p := cnt[bkt]'hbkt_len
    p.toNat < n ∧ p.toNat < dst.length ∧
    (∀ k < 256, ((cnt.set bkt (p + BitVec.ofNat w 1))[k]?.getD 0#w).toNat =
      rdxPrefix f n k + rdxCount f (j + 1) k) ∧
    (∀ i < j + 1,
      (dst.set p.toNat (src[j]'(Nat.lt_of_lt_of_le hj hn_src)))[rdxPlace f n i]? = src[i]?) := by
  intro p
  have hp_eq : p.toNat = rdxPlace f n j := by
    have h1 := hcnt bkt hbkt_lt
    rw [List.getElem?_eq_getElem hbkt_len, Option.getD_some] at h1
    unfold rdxPlace; rw [← hbkt_eq]; exact h1
  have hp_lt_n : p.toNat < n := hp_eq ▸ rdxPlace_lt hj
  have hp_lt_d : p.toNat < dst.length := Nat.lt_of_lt_of_le hp_lt_n hn_dst
  refine ⟨hp_lt_n, hp_lt_d, fun k hk => ?_, fun i hi => ?_⟩
  · rw [rdxCount_succ]
    by_cases hkb : k = bkt
    · subst hkb
      have h1 := hcnt k hbkt_lt; rw [List.getElem?_eq_getElem hbkt_len, Option.getD_some] at h1
      rw [List.getElem?_set_self hbkt_len, Option.getD_some,
        bvw_add1_toNat hw (a := p) (Nat.lt_of_le_of_lt hp_lt_n hn), ite_eq_left hbkt_eq.symm]
      dsimp only [p]; rw [h1, Nat.add_assoc]
    · rw [List.getElem?_set_ne (Ne.symm hkb), hcnt k hk,
        ite_eq_right (fun heq => hkb (heq.symm.trans hbkt_eq.symm)), Nat.add_zero]
  · by_cases hij : i = j
    · subst hij; rw [hp_eq, List.getElem?_set_self (hp_eq ▸ hp_lt_d),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hn_src)]
    · have hi_lt : i < j := by pruned_omega
      rw [hp_eq, List.getElem?_set_ne (Ne.symm (rdxPlace_inj_lt hi_lt hj))]; exact hplace i hi_lt
public theorem rdx_scatter_step32 {α : Type} {f : Nat → Nat} {src dst : List α}
    {cnt : List (BitVec 32)} {j n bkt : Nat}
    (hj : j < n) (hn_src : n ≤ src.length) (hn_dst : n ≤ dst.length) (hn32 : n < 2 ^ 32)
    (hbkt_lt : bkt < 256) (hbkt_len : bkt < cnt.length) (hbkt_eq : bkt = f j)
    (hcnt : ∀ k < 256, (cnt[k]?.getD 0#32).toNat = rdxPrefix f n k + rdxCount f j k)
    (hplace : ∀ i < j, dst[rdxPlace f n i]? = src[i]?) :
    let p32 := cnt[bkt]'hbkt_len
    p32.toNat < n ∧ p32.toNat < dst.length ∧
    (∀ k < 256, ((cnt.set bkt (p32 + 1#32))[k]?.getD 0#32).toNat =
      rdxPrefix f n k + rdxCount f (j + 1) k) ∧
    (∀ i < j + 1,
      (dst.set p32.toNat (src[j]'(Nat.lt_of_lt_of_le hj hn_src)))[rdxPlace f n i]? = src[i]?) :=
  rdx_scatter_step (by decide) hj hn_src hn_dst hn32 hbkt_lt hbkt_len hbkt_eq hcnt hplace
public theorem rdx_scatter_step64 {α : Type} {f : Nat → Nat} {src dst : List α}
    {cnt : List (BitVec 64)} {j n bkt : Nat}
    (hj : j < n) (hn_src : n ≤ src.length) (hn_dst : n ≤ dst.length) (hn64 : n < 2 ^ 64)
    (hbkt_lt : bkt < 256) (hbkt_len : bkt < cnt.length) (hbkt_eq : bkt = f j)
    (hcnt : ∀ k < 256, (cnt[k]?.getD 0#64).toNat = rdxPrefix f n k + rdxCount f j k)
    (hplace : ∀ i < j, dst[rdxPlace f n i]? = src[i]?) :
    let p64 := cnt[bkt]'hbkt_len
    p64.toNat < n ∧ p64.toNat < dst.length ∧
    (∀ k < 256, ((cnt.set bkt (p64 + 1#64))[k]?.getD 0#64).toNat =
      rdxPrefix f n k + rdxCount f (j + 1) k) ∧
    (∀ i < j + 1,
      (dst.set p64.toNat (src[j]'(Nat.lt_of_lt_of_le hj hn_src)))[rdxPlace f n i]? = src[i]?) :=
  rdx_scatter_step (by decide) hj hn_src hn_dst hn64 hbkt_lt hbkt_len hbkt_eq hcnt hplace

/-! ## 4. Zero-Grind C0 Branch, Array & Loop WP Combinators -/

section WpComb
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

public theorem rdx_jnz_ult {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont []}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hf : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (a.val.toNat < b.val.toNat)
    (by change a.val.ult b.val = decide _; rw [BitVec.ult]) ht (fun hn => hf (Nat.le_of_not_lt hn))
public theorem rdx_jnz_ule {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont []}
    (ht : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hf : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (a.val.toNat ≤ b.val.toNat)
    (by change a.val.ule b.val = decide _; rw [BitVec.ule]) ht (fun hn => hf (Nat.lt_of_not_le hn))
public theorem rdx_jnz_ugt {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont []}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hf : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (b.val.toNat < a.val.toNat)
    (by change b.val.ult a.val = decide _; rw [BitVec.ult]) ht (fun hn => hf (Nat.le_of_not_lt hn))
public theorem rdx_jnz_uge {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont []}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hf : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (b.val.toNat ≤ a.val.toNat)
    (by change b.val.ule a.val = decide _; rw [BitVec.ule]) ht (fun hn => hf (Nat.lt_of_not_le hn))
public theorem rdx_jnz_eq {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont []}
    (ht : a.val = b.val → wp Γ Q X e₁ m) (hf : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (a.val = b.val) (by simp) ht hf
public theorem rdx_jnz_ne {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont []}
    (ht : a.val ≠ b.val → wp Γ Q X e₁ m) (hf : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (a.val ≠ b.val) (by simp) ht (fun hn => hf (Classical.not_not.mp hn))
public theorem rdx_zext_32_64 {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a.val.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m := by
  rw [wp_let_zext_eq]; exact ⟨by decide, hk⟩
public theorem rdx_sext_32_64 {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [wp_let_sext_eq]; exact ⟨by decide, hk⟩
public theorem rdx_trunc_64_32 {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a.val.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (a, ())) k) m := by
  rw [wp_let_trunc_eq]; exact ⟨by decide, hk⟩
public theorem rdx_byte64 {x shift : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hsh : shift.toNat < 64) (hk : wp Γ Q X (k ((x >>> shift.toNat) &&& 255#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (.var x, .var shift, ())) fun p =>
      .let_ (Op.mk (.and i64) (.var p.1, .imm 255, ())) k) m := by
  rw [wp_let_lshr_eq, wp_let_and_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]
  rwa [Nat.mod_eq_of_lt hsh]
public theorem rdx_addr_u32 {base idx : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * idx.toNat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) k) m := by
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]
  rwa [bv_OfNat_eq, ← bv64_mul4_eq]
public theorem rdx_addr_u64 {base idx : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * idx.toNat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) k) m := by
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]
  rwa [bv_OfNat_eq, ← bv64_mul8_eq]
public theorem rdx_store_at_u32 {base : BitVec 64} {i : Nat} {v : Arg Val i32}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hm : (array (t := i32) base xs ⋆ R) m) (hi : i < xs.length)
    (hk : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (base + BitVec.ofNat 64 (4 * i))) k) m :=
  wp_store_array (i := i) (by decide) rfl hi hm hk
public theorem rdx_store_at_u64 {base : BitVec 64} {i : Nat} {v : Arg Val i64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hm : (array64 base xs ⋆ R) m) (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (base + BitVec.ofNat 64 (8 * i))) k) m :=
  wp_store_array64 (i := i) rfl hi hm hk
public theorem rdx_store_u32_arg {base idx : BitVec 64} {v : Arg Val i32}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hm : (array (t := i32) base xs ⋆ R) m) (hi : idx.toNat < xs.length)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var base, .var p.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m := rdx_addr_u32 (rdx_store_at_u32 hm hi hk)
public theorem rdx_load_u64 {base idx : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont []} (hm : (array64 base xs ⋆ R) m)
    (hi : idx.toNat < xs.length) (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 8, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var base, .var p.1, ())) fun p => .load i64 (.var p.1) k) m :=
  rdx_addr_u64 (wp_load_array64 (i := idx.toNat) rfl hi hm hk)
public theorem rdx_store_u64 {base idx : BitVec 64} {v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont []} (hm : (array64 base xs ⋆ R) m)
    (hi : idx.toNat < xs.length)
    (hk : ∀ m', (array64 base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 8, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var base, .var p.1, ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := rdx_addr_u64 (rdx_store_at_u64 hm hi hk)
public theorem rdx_zext_load_u32 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont []}
    (hm : (array (t := i32) base xs ⋆ R) m) (hi : idx.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var base, .var p.1, ())) fun p => .load i32 (.var p.1) k) m := by
  refine rdx_zext_32_64 ?_; dsimp only [Arg.val]
  have heq : (idx.setWidth 64).toNat = idx.toNat := bv32_zext64_toNat idx
  exact bv_load_u32 hm (heq ▸ hi) (by simpa only [heq] using hk)
public theorem rdx_zext_load_u64 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont []}
    (hm : (array64 base xs ⋆ R) m) (hi : idx.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var base, .var p.1, ())) fun p => .load i64 (.var p.1) k) m := by
  refine rdx_zext_32_64 ?_; dsimp only [Arg.val]
  have heq : (idx.setWidth 64).toNat = idx.toNat := bv32_zext64_toNat idx
  exact rdx_load_u64 hm (heq ▸ hi) (by simpa only [heq] using hk)
public theorem rdx_zext_store_u64 {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hm : (array64 base xs ⋆ R) m) (hi : idx.toNat < xs.length)
    (hk : ∀ m', (array64 base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var base, .var p.1, ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine rdx_zext_32_64 ?_; dsimp only [Arg.val]
  have heq : (idx.setWidth 64).toNat = idx.toNat := bv32_zext64_toNat idx
  exact rdx_store_u64 hm (heq ▸ hi) (by simpa only [heq] using hk)
public theorem rdx_swap_u32 {base i j : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont []} (hm : (array (t := i32) base xs ⋆ R) m)
    (hi : i.toNat < xs.length) (hj : j.toNat < xs.length)
    (hk : ∀ m',
      (array (t := i32) base ((xs.set i.toNat (xs[j.toNat]'hj)).set j.toNat (xs[i.toNat]'hi)) ⋆
        R) m' → wp Γ Q X (k (xs[i.toNat]'hi)) m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var i, .imm 4, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 => .load i32 (.var p2.1) fun t =>
       .let_ (Op.mk (.mul i64) (.var i, .imm 4, ())) fun p3 =>
       .let_ (Op.mk (.add i64) (.var base, .var p3.1, ())) fun p4 =>
       .let_ (Op.mk (.mul i64) (.var j, .imm 4, ())) fun p5 =>
       .let_ (Op.mk (.add i64) (.var base, .var p5.1, ())) fun p6 => .load i32 (.var p6.1) fun vj =>
       .store (t := i32) (.var vj) (.var p4.1)
         (.let_ (Op.mk (.mul i64) (.var j, .imm 4, ())) fun p7 =>
          .let_ (Op.mk (.add i64) (.var base, .var p7.1, ())) fun p8 =>
          .store (t := i32) (.var t) (.var p8.1) (k t))) m :=
  bv_load_u32 hm hi <| rdx_addr_u32 <| bv_load_u32 hm hj <| rdx_store_at_u32 hm hi fun m1 hm1 =>
    rdx_store_u32_arg (m := m1) hm1 (by rw [List.length_set]; exact hj) hk
public theorem rdx_swap0_u32 {base j : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Expr Val Cont []} (hm : (array (t := i32) base xs ⋆ R) m)
    (h0 : 0 < xs.length) (hj : j.toNat < xs.length)
    (hk : ∀ m',
      (array (t := i32) base ((xs.set 0 (xs[j.toNat]'hj)).set j.toNat (xs[0]'h0)) ⋆ R) m' →
        wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 => .load i32 (.var p3.1) fun t =>
       .let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun p4 =>
       .let_ (Op.mk (.mul i64) (.var p4.1, .imm 4, ())) fun p5 =>
       .let_ (Op.mk (.add i64) (.var base, .var p5.1, ())) fun p6 =>
       .let_ (Op.mk (.mul i64) (.var j, .imm 4, ())) fun p7 =>
       .let_ (Op.mk (.add i64) (.var base, .var p7.1, ())) fun p8 => .load i32 (.var p8.1) fun vj =>
       .store (t := i32) (.var vj) (.var p6.1)
         (.let_ (Op.mk (.mul i64) (.var j, .imm 4, ())) fun p9 =>
          .let_ (Op.mk (.add i64) (.var base, .var p9.1, ())) fun p10 =>
          .store (t := i32) (.var t) (.var p10.1) k)) m :=
  rdx_sext_32_64 <| bv_load_u32 hm (show (0#64).toNat < xs.length from h0) <|
    rdx_sext_32_64 <| rdx_addr_u32 <| bv_load_u32 hm hj <|
      rdx_store_at_u32 (i := 0) hm h0 fun m1 hm1 =>
        rdx_store_u32_arg (m := m1) hm1 (by rw [List.length_set]; exact hj) hk

end WpComb

/-! ## 5. Reusable Full C0 Loop WP Combinators for LSD Radix Passes -/

section LoopComb
variable {Γ : Env} {Q : Post []} {X : XPost}

private theorem rdx_zero_cnt_w_wp {w : Nat} {stride : BitVec 64}
    (hb : (Ty.bits w).bytes ≤ 2 ^ 64)
    (hmul : ∀ b : BitVec 64, b * stride = BitVec.ofNat 64 ((Ty.bits w).bytes * b.toNat))
    {cnt_ptr : BitVec 64} {cnt : List (BitVec w)} {Frame : Mem 64 → Prop} {m : Mem 64}
    {next : Tup Val [i64] → Expr Val Cont []}
    (hcnt : 256 ≤ cnt.length) (hm : (array (t := .bits w) cnt_ptr cnt ⋆ Frame) m)
    (hnext : ∀ (b : BitVec 64) (cnt1 : List (BitVec w)) (m1 : Mem 64),
      b.toNat = 256 → cnt1.length = cnt.length → (∀ k < 256, cnt1[k]? = some 0) →
      (array (t := .bits w) cnt_ptr cnt1 ⋆ Frame) m1 → wp Γ Q X (next (b, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .imm 256, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm stride, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p2.1, ())) fun p3 =>
           .store (t := .bits w) (.imm 0) (.var p3.1)
             (.let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p4 => .jump Js.1 (.var p4.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec w))
    (·.1) (fun (b, _) => 256 - b.toNat)
    (fun (b, cnt1) m1 => b.toNat ≤ 256 ∧ cnt1.length = cnt.length ∧
      (∀ k < b.toNat, cnt1[k]? = some 0) ∧ (array (t := .bits w) cnt_ptr cnt1 ⋆ Frame) m1)
    (fun _ hJ => by
      rw [wp_jump]
      exact hJ (0#64, cnt) m ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm⟩)
    fun _ ⟨b, cnt1⟩ m1 ⟨hb_le, hlen1, hz1, hm1⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine rdx_jnz_ult (fun hb_lt => ?_) (fun hb_ge => ?_)
  · change b.toNat < 256 at hb_lt
    have hb_len : b.toNat < cnt1.length := by pruned_omega
    have hbp1 : (b + 1#64).toNat = b.toNat + 1 := by bv_arith
    rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]
    refine wp_store_array (i := b.toNat) hb (congrArg (cnt_ptr + ·) (hmul b)) hb_len hm1
      fun m2 hm2 => ?_
    rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]; rw [wp_jump]
    exact ih (b + 1#64, cnt1.set b.toNat 0) m2 (by dsimp only; rw [hbp1]; pruned_omega)
      ⟨by rw [hbp1]; pruned_omega, by rw [List.length_set, hlen1],
       by rw [hbp1]; exact rdx_zero_step 0 hb_len hz1, hm2⟩
  · have hbeq : b.toNat = 256 := Nat.le_antisymm hb_le hb_ge
    exact hnext b cnt1 m1 hbeq hlen1 (fun k hk => hz1 k (hbeq ▸ hk)) hm1
public theorem rdx_zero_cnt32_wp {cnt_ptr : BitVec 64} {cnt : List (BitVec 32)}
    {Frame : Mem 64 → Prop} {m : Mem 64} {next : Tup Val [i64] → Expr Val Cont []}
    (hcnt : 256 ≤ cnt.length) (hm : (array (t := i32) cnt_ptr cnt ⋆ Frame) m)
    (hnext : ∀ (b : BitVec 64) (cnt1 : List (BitVec 32)) (m1 : Mem 64),
      b.toNat = 256 → cnt1.length = cnt.length → (∀ k < 256, cnt1[k]? = some 0#32) →
      (array (t := i32) cnt_ptr cnt1 ⋆ Frame) m1 → wp Γ Q X (next (b, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .imm 256, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p2.1, ())) fun p3 =>
           .store (t := i32) (.imm 0) (.var p3.1)
             (.let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p4 => .jump Js.1 (.var p4.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, ())) m :=
  rdx_zero_cnt_w_wp (by decide) (fun b => (bv64_mul4_eq b).symm) hcnt hm hnext
public theorem rdx_zero_cnt64_wp {cnt_ptr : BitVec 64} {cnt : List (BitVec 64)}
    {Frame : Mem 64 → Prop} {m : Mem 64} {next : Tup Val [i64] → Expr Val Cont []}
    (hcnt : 256 ≤ cnt.length) (hm : (array64 cnt_ptr cnt ⋆ Frame) m)
    (hnext : ∀ (b : BitVec 64) (cnt1 : List (BitVec 64)) (m1 : Mem 64),
      b.toNat = 256 → cnt1.length = cnt.length → (∀ k < 256, cnt1[k]? = some 0#64) →
      (array64 cnt_ptr cnt1 ⋆ Frame) m1 → wp Γ Q X (next (b, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .imm 256, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p2.1, ())) fun p3 =>
           .store (t := i64) (.imm 0) (.var p3.1)
             (.let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p4 => .jump Js.1 (.var p4.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  rw [array64_eq_array] at hm
  exact rdx_zero_cnt_w_wp (by decide) (fun b => (bv64_mul8_eq b).symm) hcnt hm
    fun b cnt1 m1 hb hlen hz hm1 => hnext b cnt1 m1 hb hlen hz (by rwa [array64_eq_array])
private theorem rdx_prefix_cnt_w_wp {w : Nat} {stride : BitVec 64}
    (hb : (Ty.bits w).bytes ≤ 2 ^ 64) (hf_no : (Ty.bits w).hasFloat = false)
    (hmul : ∀ b : BitVec 64, b * stride = BitVec.ofNat 64 ((Ty.bits w).bytes * b.toNat))
    {f : Nat → Nat} {n : Nat} {cnt_ptr : BitVec 64} {cnt : List (BitVec w)}
    {Frame : Mem 64 → Prop} {m : Mem 64} {next : Tup Val [i64, .bits w] → Expr Val Cont []}
    (hn : n < 2 ^ w) (hcnt : 256 ≤ cnt.length)
    (hhist : ∀ k < 256, (cnt[k]?.getD 0#w).toNat = rdxCount f n k)
    (hm : (array (t := .bits w) cnt_ptr cnt ⋆ Frame) m)
    (hnext : ∀ (b : BitVec 64) (pos : BitVec w) (cnt1 : List (BitVec w)) (m1 : Mem 64),
      b.toNat = 256 → cnt1.length = cnt.length →
      (∀ k < 256, (cnt1[k]?.getD 0#w).toNat = rdxPrefix f n k) →
      (array (t := .bits w) cnt_ptr cnt1 ⋆ Frame) m1 → wp Γ Q X (next (b, pos, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64, .bits w]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .imm 256, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm stride, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p2.1, ())) fun p3 =>
           .load (.bits w) (.var p3.1) fun ld =>
           .let_ (Op.mk (.mul i64) (.var p.1, .imm stride, ())) fun p4 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p4.1, ())) fun p5 =>
           .store (t := .bits w) (.var p.2.1) (.var p5.1)
             (.let_ (Op.mk (.add (.bits w)) (.var p.2.1, .var ld, ())) fun p6 =>
              .let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p7 =>
              .jump Js.1 (.var p7.1, .var p6.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, .imm 0, ())) m := by
  refine wp_while_state (ts := [i64, .bits w]) (α := BitVec 64 × BitVec w × List (BitVec w))
    (fun (b, pos, _) => (b, pos, ())) (fun (b, _, _) => 256 - b.toNat)
    (fun (b, pos, cnt1) m1 => b.toNat ≤ 256 ∧ pos.toNat = rdxPrefix f n b.toNat ∧
      cnt1.length = cnt.length ∧ (∀ k < b.toNat, (cnt1[k]?.getD 0#w).toNat = rdxPrefix f n k) ∧
      (∀ k, b.toNat ≤ k → k < 256 → (cnt1[k]?.getD 0#w).toNat = rdxCount f n k) ∧
      (array (t := .bits w) cnt_ptr cnt1 ⋆ Frame) m1)
    (fun _ hJ => by
      rw [wp_jump]; exact hJ (0#64, 0, cnt) m ⟨Nat.zero_le _,
        by rw [bv_OfNat_eq w 0, BitVec.toNat_ofNat, Nat.zero_mod, bv64_zero_toNat, rdxPrefix_zero],
        rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun k _ hk => hhist k hk, hm⟩)
    fun _ ⟨b, pos, cnt1⟩ m1 ⟨hb_le, hpos, hlen1, hlo, hhi, hm1⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine rdx_jnz_ult (fun hb_lt => ?_) (fun hb_ge => ?_)
  · change b.toNat < 256 at hb_lt
    have hb_len : b.toNat < cnt1.length := by pruned_omega
    have hbp1 : (b + 1#64).toNat = b.toNat + 1 := by bv_arith
    have hst := rdx_prefix_step hn hb_lt hb_len hpos hlo hhi
    rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]
    refine wp_load_array (i := b.toNat) hb (congrArg (cnt_ptr + ·) (hmul b)) hb_len hm1 ?_
    rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]
    refine wp_store_array (i := b.toNat) hb (congrArg (cnt_ptr + ·) (hmul b)) hb_len hm1
      fun m2 hm2 => ?_
    rw [wp_let_add_eq, ite_eq_right (by simp [hf_no]), wp_let_add_eq]
    dsimp only [Ty.hasFloat, lift2, Arg.val]; rw [wp_jump]
    exact ih (b + 1#64, pos + cnt1[b.toNat]'hb_len, cnt1.set b.toNat pos) m2
      (by dsimp only; rw [hbp1]; pruned_omega)
      ⟨by rw [hbp1]; pruned_omega, by rw [hbp1]; exact hst.1, by rw [List.length_set, hlen1],
       by rw [hbp1]; exact hst.2.1, by rw [hbp1]; exact hst.2.2, hm2⟩
  · have hbeq : b.toNat = 256 := Nat.le_antisymm hb_le hb_ge
    exact hnext b pos cnt1 m1 hbeq hlen1 (fun k hk => hlo k (hbeq ▸ hk)) hm1
public theorem rdx_prefix_cnt32_wp {f : Nat → Nat} {n : Nat} {cnt_ptr : BitVec 64}
    {cnt : List (BitVec 32)} {Frame : Mem 64 → Prop} {m : Mem 64}
    {next : Tup Val [i64, i32] → Expr Val Cont []}
    (hn32 : n < 2 ^ 32) (hcnt : 256 ≤ cnt.length)
    (hhist : ∀ k < 256, (cnt[k]?.getD 0#32).toNat = rdxCount f n k)
    (hm : (array (t := i32) cnt_ptr cnt ⋆ Frame) m)
    (hnext : ∀ (b : BitVec 64) (pos : BitVec 32) (cnt1 : List (BitVec 32)) (m1 : Mem 64),
      b.toNat = 256 → cnt1.length = cnt.length →
      (∀ k < 256, (cnt1[k]?.getD 0#32).toNat = rdxPrefix f n k) →
      (array (t := i32) cnt_ptr cnt1 ⋆ Frame) m1 → wp Γ Q X (next (b, pos, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .imm 256, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p2.1, ())) fun p3 =>
           .load i32 (.var p3.1) fun ld =>
           .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p4 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p4.1, ())) fun p5 =>
           .store (t := i32) (.var p.2.1) (.var p5.1)
             (.let_ (Op.mk (.add i32) (.var p.2.1, .var ld, ())) fun p6 =>
              .let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p7 =>
              .jump Js.1 (.var p7.1, .var p6.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, .imm 0, ())) m :=
  rdx_prefix_cnt_w_wp (by decide) rfl (fun b => (bv64_mul4_eq b).symm) hn32 hcnt hhist hm hnext
public theorem rdx_prefix_cnt64_wp {f : Nat → Nat} {n : Nat} {cnt_ptr : BitVec 64}
    {cnt : List (BitVec 64)} {Frame : Mem 64 → Prop} {m : Mem 64}
    {next : Tup Val [i64, i64] → Expr Val Cont []}
    (hn64 : n < 2 ^ 64) (hcnt : 256 ≤ cnt.length)
    (hhist : ∀ k < 256, (cnt[k]?.getD 0#64).toNat = rdxCount f n k)
    (hm : (array64 cnt_ptr cnt ⋆ Frame) m)
    (hnext : ∀ (b pos : BitVec 64) (cnt1 : List (BitVec 64)) (m1 : Mem 64),
      b.toNat = 256 → cnt1.length = cnt.length →
      (∀ k < 256, (cnt1[k]?.getD 0#64).toNat = rdxPrefix f n k) →
      (array64 cnt_ptr cnt1 ⋆ Frame) m1 → wp Γ Q X (next (b, pos, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .imm 256, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p2.1, ())) fun p3 =>
           .load i64 (.var p3.1) fun ld =>
           .let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun p4 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p4.1, ())) fun p5 =>
           .store (t := i64) (.var p.2.1) (.var p5.1)
             (.let_ (Op.mk (.add i64) (.var p.2.1, .var ld, ())) fun p6 =>
              .let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p7 =>
              .jump Js.1 (.var p7.1, .var p6.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, .imm 0, ())) m := by
  rw [array64_eq_array] at hm
  exact rdx_prefix_cnt_w_wp (by decide) rfl (fun b => (bv64_mul8_eq b).symm) hn64 hcnt hhist hm
    fun b pos cnt1 m1 hb hlen hp hm1 => hnext b pos cnt1 m1 hb hlen hp (by rwa [array64_eq_array])
public theorem rdx_prefix_cnt32_sum64_wp {f : Nat → Nat} {n : Nat} {cnt_ptr : BitVec 64}
    {cnt : List (BitVec 32)} {Frame : Mem 64 → Prop} {m : Mem 64}
    {next : Tup Val [i64, i64] → Expr Val Cont []}
    (hn32 : n < 2 ^ 32) (hcnt : 256 ≤ cnt.length)
    (hhist : ∀ k < 256, (cnt[k]?.getD 0#32).toNat = rdxCount f n k)
    (hm : (array (t := i32) cnt_ptr cnt ⋆ Frame) m)
    (hnext : ∀ (b sum : BitVec 64) (cnt1 : List (BitVec 32)) (m1 : Mem 64),
      b.toNat = 256 → cnt1.length = cnt.length →
      (∀ k < 256, (cnt1[k]?.getD 0#32).toNat = rdxPrefix f n k) →
      (array (t := i32) cnt_ptr cnt1 ⋆ Frame) m1 → wp Γ Q X (next (b, sum, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .imm 256, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p2.1, ())) fun p3 =>
           .load i32 (.var p3.1) fun ld =>
           .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p4 =>
           .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p5 =>
           .let_ (Op.mk (.add i64) (.var cnt_ptr, .var p5.1, ())) fun p6 =>
           .let_ (Op.mk (.trunc 64 32) (.var p.2.1, ())) fun p7 =>
           .store (t := i32) (.var p7.1) (.var p6.1)
             (.let_ (Op.mk (.add i64) (.var p.2.1, .var p4.1, ())) fun p8 =>
              .let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p9 =>
              .jump Js.1 (.var p9.1, .var p8.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, .imm 0, ())) m := by
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun (b, sum, _) => (b, sum, ())) (fun (b, _, _) => 256 - b.toNat)
    (fun (b, sum, cnt1) m1 => b.toNat ≤ 256 ∧ sum.toNat = rdxPrefix f n b.toNat ∧
      cnt1.length = cnt.length ∧ (∀ k < b.toNat, (cnt1[k]?.getD 0#32).toNat = rdxPrefix f n k) ∧
      (∀ k, b.toNat ≤ k → k < 256 → (cnt1[k]?.getD 0#32).toNat = rdxCount f n k) ∧
      (array (t := i32) cnt_ptr cnt1 ⋆ Frame) m1)
    (fun _ hJ => by
      rw [wp_jump]; exact hJ (0#64, 0#64, cnt) m ⟨Nat.zero_le _, (rdxPrefix_zero f n).symm, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun k _ hk => hhist k hk, hm⟩)
    fun _ ⟨b, sum, cnt1⟩ m1 ⟨hb_le, hsum, hlen1, hlo, hhi, hm1⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine rdx_jnz_ult (fun hb_lt => ?_) (fun hb_ge => ?_)
  · change b.toNat < 256 at hb_lt
    have hb_len : b.toNat < cnt1.length := by pruned_omega
    have hbp1 : (b + 1#64).toNat = b.toNat + 1 := by bv_arith
    have hsum_le : sum.toNat ≤ n := hsum ▸ rdxPrefix_le_n f n b.toNat
    have hpos32 : (sum.setWidth 32).toNat = rdxPrefix f n b.toNat := by
      rw [bv64_trunc32_toNat (by pruned_omega), hsum]
    have hst := rdx_prefix_step hn32 hb_lt hb_len hpos32 hlo hhi
    have hsum_next : (sum + (cnt1[b.toNat]'hb_len).setWidth 64).toNat =
        rdxPrefix f n (b.toNat + 1) := by
      have hc : (cnt1[b.toNat]'hb_len).toNat = rdxCount f n b.toNat := by
        have h1 := hhi b.toNat (Nat.le_refl _) hb_lt
        rwa [List.getElem?_eq_getElem hb_len, Option.getD_some] at h1
      have hle2 := rdxPrefix_add_count_le f n b.toNat
      have hn64 : n < 2 ^ 64 := Nat.lt_trans hn32 (by decide)
      rw [bv64_add_toNat (a := sum) (b := (cnt1[b.toNat]'hb_len).setWidth 64)
        (by rw [bv32_zext64_toNat, hsum, hc]; pruned_omega),
        bv32_zext64_toNat, hsum, hc, ← rdxPrefix_succ]
    refine bv_load_u32 hm1 hb_len <| rdx_zext_32_64 <| rdx_addr_u32 <| rdx_trunc_64_32 <|
      rdx_store_at_u32 hm1 hb_len fun m2 hm2 => ?_
    rw [wp_let_add_eq, wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]; rw [wp_jump]
    exact ih (b + 1#64, sum + (cnt1[b.toNat]'hb_len).setWidth 64,
        cnt1.set b.toNat (sum.setWidth 32)) m2
      (by dsimp only; rw [hbp1]; pruned_omega)
      ⟨by rw [hbp1]; pruned_omega, by rw [hbp1]; exact hsum_next, by rw [List.length_set, hlen1],
       by rw [hbp1]; exact hst.2.1, by rw [hbp1]; exact hst.2.2, hm2⟩
  · have hbeq : b.toNat = 256 := Nat.le_antisymm hb_le hb_ge
    exact hnext b sum cnt1 m1 hbeq hlen1 (fun k hk => hlo k (hbeq ▸ hk)) hm1
public theorem rdx_copy_u32_wp {dst_ptr src_ptr n : BitVec 64} {dst src : List (BitVec 32)}
    {Frame : Mem 64 → Prop} {m : Mem 64} {next : Tup Val [i64] → Expr Val Cont []}
    (hn_dst : n.toNat ≤ dst.length) (hn_src : n.toNat ≤ src.length)
    (hm : (array (t := i32) dst_ptr dst ⋆ array (t := i32) src_ptr src ⋆ Frame) m)
    (hnext : ∀ (i : BitVec 64) (dst1 : List (BitVec 32)) (m1 : Mem 64),
      i.toNat = n.toNat → dst1.length = dst.length →
      (∀ k < n.toNat, dst1[k]? = src[k]?) → (∀ k, n.toNat ≤ k → dst1[k]? = dst[k]?) →
      (array (t := i32) dst_ptr dst1 ⋆ array (t := i32) src_ptr src ⋆ Frame) m1 →
      wp Γ Q X (next (i, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .var n, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var dst_ptr, .var p2.1, ())) fun p3 =>
           .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p4 =>
           .let_ (Op.mk (.add i64) (.var src_ptr, .var p4.1, ())) fun p5 =>
           .load i32 (.var p5.1) fun ld => .store (t := i32) (.var ld) (.var p3.1)
             (.let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p6 => .jump Js.1 (.var p6.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
    (·.1) (fun (i, _) => n.toNat - i.toNat)
    (fun (i, dst1) m1 => i.toNat ≤ n.toNat ∧ dst1.length = dst.length ∧
      (∀ k < i.toNat, dst1[k]? = src[k]?) ∧ (∀ k, i.toNat ≤ k → dst1[k]? = dst[k]?) ∧
      (array (t := i32) dst_ptr dst1 ⋆ array (t := i32) src_ptr src ⋆ Frame) m1)
    (fun _ hJ => by
      rw [wp_jump]; exact hJ (0#64, dst) m
        ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, hm⟩)
    fun _ ⟨i, dst1⟩ m1 ⟨hi_le, hlen1, hpref, hsuf, hm1⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · have hi_d : i.toNat < dst1.length := by pruned_omega
    have hi_s : i.toNat < src.length := by pruned_omega
    have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
    have hm1_s : (array (t := i32) src_ptr src ⋆ (array (t := i32) dst_ptr dst1 ⋆ Frame)) m1 := by
      have h := hm1; rwa [sep_comm (p := array (t := i32) dst_ptr dst1), sep_assoc] at h
    refine rdx_addr_u32 <| bv_load_u32 hm1_s hi_s <|
      rdx_store_at_u32 (R := array (t := i32) src_ptr src ⋆ Frame)
        (by rwa [sep_assoc] at hm1) hi_d fun m2 hm2 => ?_
    rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]; rw [wp_jump]
    refine ih (i + 1#64, dst1.set i.toNat (src[i.toNat]'hi_s)) m2
      (by dsimp only; rw [hip1]; pruned_omega)
      ⟨by rw [hip1]; pruned_omega, by rw [List.length_set, hlen1], fun k hk => ?_,
       fun k hk => ?_, by rwa [← sep_assoc] at hm2⟩
    · rw [hip1] at hk
      by_cases hki : k = i.toNat
      · subst hki; rw [List.getElem?_set_self hi_d, List.getElem?_eq_getElem hi_s]
      · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hpref k (by pruned_omega)
    · rw [hip1] at hk; rw [List.getElem?_set_ne (by pruned_omega)]; exact hsuf k (by pruned_omega)
  · have hieq : i.toNat = n.toNat := Nat.le_antisymm hi_le hi_ge
    exact hnext i dst1 m1 hieq hlen1 (fun k hk => hpref k (hieq ▸ hk))
      (fun k hk => hsuf k (hieq ▸ hk)) hm1
public theorem rdx_copy_trunc64_to_32_wp {dst_ptr src_ptr n : BitVec 64}
    {dst : List (BitVec 32)} {src : List (BitVec 64)} {Frame : Mem 64 → Prop} {m : Mem 64}
    {next : Tup Val [i64] → Expr Val Cont []}
    (hn_dst : n.toNat ≤ dst.length) (hn_src : n.toNat ≤ src.length)
    (hm : (array (t := i32) dst_ptr dst ⋆ array64 src_ptr src ⋆ Frame) m)
    (hnext : ∀ (i : BitVec 64) (dst1 : List (BitVec 32)) (m1 : Mem 64),
      i.toNat = n.toNat → dst1.length = dst.length →
      (∀ k < n.toNat, dst1[k]? = some ((src[k]?.getD 0#64).setWidth 32)) →
      (∀ k, n.toNat ≤ k → dst1[k]? = dst[k]?) →
      (array (t := i32) dst_ptr dst1 ⋆ array64 src_ptr src ⋆ Frame) m1 →
      wp Γ Q X (next (i, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .var n, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var dst_ptr, .var p2.1, ())) fun p3 =>
           .let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun p4 =>
           .let_ (Op.mk (.add i64) (.var src_ptr, .var p4.1, ())) fun p5 =>
           .load i64 (.var p5.1) fun ld => .let_ (Op.mk (.trunc 64 32) (.var ld, ())) fun p6 =>
           .store (t := i32) (.var p6.1) (.var p3.1)
             (.let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p7 => .jump Js.1 (.var p7.1, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
    (·.1) (fun (i, _) => n.toNat - i.toNat)
    (fun (i, dst1) m1 => i.toNat ≤ n.toNat ∧ dst1.length = dst.length ∧
      (∀ k < i.toNat, dst1[k]? = some ((src[k]?.getD 0#64).setWidth 32)) ∧
      (∀ k, i.toNat ≤ k → dst1[k]? = dst[k]?) ∧
      (array (t := i32) dst_ptr dst1 ⋆ array64 src_ptr src ⋆ Frame) m1)
    (fun _ hJ => by
      rw [wp_jump]; exact hJ (0#64, dst) m
        ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, hm⟩)
    fun _ ⟨i, dst1⟩ m1 ⟨hi_le, hlen1, hpref, hsuf, hm1⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · have hi_d : i.toNat < dst1.length := by pruned_omega
    have hi_s : i.toNat < src.length := by pruned_omega
    have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
    have hm1_s : (array64 src_ptr src ⋆ (array (t := i32) dst_ptr dst1 ⋆ Frame)) m1 := by
      have h := hm1; rwa [sep_comm (p := array (t := i32) dst_ptr dst1), sep_assoc] at h
    refine rdx_addr_u32 <| rdx_load_u64 hm1_s hi_s <| rdx_trunc_64_32 <|
      rdx_store_at_u32 (R := array64 src_ptr src ⋆ Frame)
        (by rwa [sep_assoc] at hm1) hi_d fun m2 hm2 => ?_
    rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]; rw [wp_jump]
    refine ih (i + 1#64, dst1.set i.toNat ((src[i.toNat]'hi_s).setWidth 32)) m2
      (by dsimp only; rw [hip1]; pruned_omega)
      ⟨by rw [hip1]; pruned_omega, by rw [List.length_set, hlen1], fun k hk => ?_,
       fun k hk => ?_, by rwa [← sep_assoc] at hm2⟩
    · rw [hip1] at hk
      by_cases hki : k = i.toNat
      · subst hki; rw [List.getElem?_set_self hi_d, List.getElem?_eq_getElem hi_s, Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hpref k (by pruned_omega)
    · rw [hip1] at hk; rw [List.getElem?_set_ne (by pruned_omega)]; exact hsuf k (by pruned_omega)
  · have hieq : i.toNat = n.toNat := Nat.le_antisymm hi_le hi_ge
    exact hnext i dst1 m1 hieq hlen1 (fun k hk => hpref k (hieq ▸ hk))
      (fun k hk => hsuf k (hieq ▸ hk)) hm1

end LoopComb

end LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas
