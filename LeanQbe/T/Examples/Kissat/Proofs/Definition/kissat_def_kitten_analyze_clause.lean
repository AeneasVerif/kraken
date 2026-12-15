/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_analyze_clause`
(`Proofs.Definition.kissat_def_kitten_analyze_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-! ## 0. Pure `Nat` & Scratch-Region Micro-Kit -/

private theorem n_eq_of_lt_succ {a b : Nat} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem n_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem n_mul2_le {a b : Nat} (h : a ≤ b) : 2 * a ≤ 2 * b := Nat.mul_le_mul_left 2 h
private theorem n_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem n_lt_mul2_of_div2_lt {l n : Nat} (h : l / 2 < n) : l < 2 * n := by
  have h1 := Nat.add_lt_add_left (Nat.mod_lt l Nat.zero_lt_two) (2 * (l / 2))
  rw [Nat.div_add_mod] at h1
  have h2 : 2 * (l / 2 + 1) ≤ 2 * n := n_mul2_le h
  rw [Nat.mul_add, Nat.mul_one] at h2
  exact Nat.lt_of_lt_of_le h1 h2
private theorem n_eq_or_xor1 {a b : Nat} (h : a / 2 = b / 2) : a = b ∨ a = b ^^^ 1 := by
  have ha := (Nat.div_add_mod a 2).symm; have hb := (Nat.div_add_mod b 2).symm
  have hx := fa1_nat_xor1_eq b; rw [h] at ha; generalize b / 2 = q at ha hb
  rcases Nat.mod_two_eq_zero_or_one a with hma | hma <;>
    rcases Nat.mod_two_eq_zero_or_one b with hmb | hmb
  · exact Or.inl (by rw [ha, hma, ← hmb, ← hb])
  · exact Or.inr (by rw [hmb] at hb; rw [hx, hmb, hb, ha, hma, Nat.add_zero,
      show 2 * 1 = 2 from rfl, Nat.add_assoc, show 1 + 1 = 2 from rfl, Nat.add_sub_cancel])
  · exact Or.inr (by rw [hmb] at hb; rw [hx, hmb, hb, ha, hma, show 2 * 0 = 0 from rfl,
      Nat.sub_zero, Nat.add_zero])
  · exact Or.inl (by rw [ha, hma, ← hmb, ← hb])
private theorem n_add1_u32 {x b : Nat} (hx : x ≤ b) (hb : decide (b + 1 < 2 ^ 32) = true) :
    x + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hx 1) (of_decide_eq_true hb)
private theorem n_add1_lt_u32 {x b : Nat} (hx : x < b) (hb : decide (b < 2 ^ 32) = true) :
    x + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hx (of_decide_eq_true hb)
private theorem n_mul2_u32 {mv : Nat} (h : mv ≤ 8192) : 2 * mv < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (n_mul2_le h) (by decide)
private theorem n_mul2_add1_u32 {mv : Nat} (h : mv ≤ 8192) : 2 * mv + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (n_mul2_le h) 1) (by decide)
private theorem k_hdr_lt {i mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (of_decide_eq_true hi)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit))
private theorem k_hdr_ne_reg {i a b : Nat} (hi : decide (i < 4224) = true) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (of_decide_eq_true hi)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
private theorem k_reg_lt_base (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (of_decide_eq_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_reg_lt_reg (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg_lt_base k1 c1 k2 hx hk) (Nat.le_add_right _ _)
private theorem k_reg_ge_base (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right mv (of_decide_eq_true hk)) 4224)
    (Nat.le_add_right _ _)
private theorem k_reg_lt_len (k c : Nat) {mv x acap len : Nat} (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len := Nat.lt_of_lt_of_le (k_reg_lt_reg k c 47 hx hk) hfit
private theorem k_reg0_lt_len {mv x acap len : Nat} (hx : x < mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + x < len := by
  have h := k_reg_lt_len 0 1 (n_mul1 hx) hfit rfl; rwa [Nat.zero_mul, Nat.add_zero] at h
private theorem k_ar_lt_len {mv x acap len : Nat} (hx : x < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) hfit
private theorem k_reg_ne_lo (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (k_reg_lt_reg k1 c1 k2 hx hk)
private theorem k_reg_ne_hi (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k2 * mv + y ≠ 4224 + k1 * mv + x :=
  (k_reg_ne_lo k1 c1 k2 hx hk).symm
private theorem k_reg_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem dk6_off_add_lt_of_end {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend

/-! ## 1. Pure Helpers: Pigeonhole, Filter Flip, and `AnaClKeep` -/

private theorem or2_and2 (x : BitVec 32) : ((x ||| 2#32) &&& 2#32) = 2#32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases (2#32 : BitVec 32)[i] <;> simp

private theorem nodup_range_lt_of_not_mem {n nv v : Nat} {f : Nat → Nat}
    (hlt : ∀ i < n, f i < nv)
    (hinj : ∀ i j, i < j → j < n → f i ≠ f j)
    (hv : v < nv) (hnot : ∀ i < n, f i ≠ v) : n < nv := by
  have hnd : (v :: (List.range n).map f).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, fa1_nodup_range_map hinj⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨i, hi, hfi⟩
    exact hnot i (List.mem_range.mp hi) hfi
  have hlt_all : ∀ x ∈ v :: (List.range n).map f, x < nv := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact hlt i (List.mem_range.mp hi)
  have hle := fa1_nodup_lt_length_le hnd hlt_all
  simp only [List.length_cons, List.length_map, List.length_range] at hle
  exact hle

private theorem filter_range_eq_of_eq {n : Nat} {p q : Nat → Bool}
    (h : ∀ i < n, p i = q i) :
    ((List.range n).filter p).length = ((List.range n).filter q).length := by
  congr 1
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp only [List.filter, h k (Nat.lt_succ_self k)]

private theorem filter_range_flip_one {n j : Nat} {p q : Nat → Bool}
    (hj : j < n) (hp : p j = false) (hq : q j = true)
    (hoth : ∀ i < n, i ≠ j → p i = q i) :
    ((List.range n).filter q).length = ((List.range n).filter p).length + 1 := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    by_cases hjk : j = k
    · subst hjk
      have heq := filter_range_eq_of_eq (n := j)
        (fun i hi => (hoth i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)).symm)
      simp [hp, hq, heq]
    · have hj' : j < k := n_lt_of_lt_succ_ne hj hjk
      have hrec := ih hj' (fun i hi hne => hoth i (Nat.lt_succ_of_lt hi) hne)
      have hk := hoth k (Nat.lt_succ_self k) (Ne.symm hjk)
      rw [hrec, Nat.add_right_comm]; simp only [List.filter, hk]

private structure AnaClKeep (scr0 : List (BitVec 32)) (mv : Nat)
    (scr : List (BitVec 32)) : Prop where
  len : scr.length = scr0.length
  pres : ∀ idx < scr0.length,
    idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
    (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
    (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem anaClKeep_refl (scr0 : List (BitVec 32)) (mv : Nat) :
    AnaClKeep scr0 mv scr0 := ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
private theorem anaClKeep_hdr_of_lt {scr0 scr : List (BitVec 32)} {mv i : Nat}
    (hk : AnaClKeep scr0 mv scr) (hlt : i < scr0.length)
    (hi : decide (i < 4224 ∧ i ≠ fkhNana ∧ i ≠ fkhNkl ∧ i ≠ fkhNres ∧ i ≠ fkhOpen) = true) :
    scr[i]? = scr0[i]? := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true hi
  exact hk.pres i hlt h2 h3 h4 h5 (Or.inl (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
    (Or.inl (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
private theorem anaClKeep_hdr {scr0 scr : List (BitVec 32)} {mv acap i : Nat}
    (hk : AnaClKeep scr0 mv scr) (hfit : 4224 + 47 * mv + acap ≤ scr0.length)
    (hi : decide (i < 4224 ∧ i ≠ fkhNana ∧ i ≠ fkhNkl ∧ i ≠ fkhNres ∧ i ≠ fkhOpen) = true) :
    scr[i]? = scr0[i]? :=
  anaClKeep_hdr_of_lt hk (k_hdr_lt hfit (decide_eq_true (of_decide_eq_true hi).1)) hi
private theorem anaClKeep_reg (k c : Nat) {scr0 scr : List (BitVec 32)} {mv x acap : Nat}
    (hk : AnaClKeep scr0 mv scr) (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ scr0.length)
    (hc : decide ((k + c ≤ 6 ∨ 9 ≤ k) ∧ (k + c ≤ 43 ∨ 45 ≤ k) ∧ k + c ≤ 47) = true) :
    scr[4224 + k * mv + x]? = scr0[4224 + k * mv + x]? := by
  obtain ⟨ha, hb, h47⟩ := of_decide_eq_true hc
  exact hk.pres _ (k_reg_lt_len k c hx hfit (decide_eq_true h47))
    (k_hdr_ne_reg rfl).symm (k_hdr_ne_reg rfl).symm
    (k_hdr_ne_reg rfl).symm (k_hdr_ne_reg rfl).symm
    (ha.elim (fun h => Or.inl (k_reg_lt_base k c 6 hx (decide_eq_true h)))
             (fun h => Or.inr (k_reg_ge_base 9 k (decide_eq_true h))))
    (hb.elim (fun h => Or.inl (k_reg_lt_base k c 43 hx (decide_eq_true h)))
             (fun h => Or.inr (k_reg_ge_base 45 k (decide_eq_true h))))
private theorem anaClKeep_reg0 {scr0 scr : List (BitVec 32)} {mv x acap : Nat}
    (hk : AnaClKeep scr0 mv scr) (hx : x < mv) (hfit : 4224 + 47 * mv + acap ≤ scr0.length) :
    scr[4224 + x]? = scr0[4224 + x]? := by
  have h := anaClKeep_reg 0 1 hk (n_mul1 hx) hfit rfl; rwa [Nat.zero_mul, Nat.add_zero] at h
private theorem anaClKeep_reg1 {scr0 scr : List (BitVec 32)} {mv x acap : Nat}
    (hk : AnaClKeep scr0 mv scr) (hx : x < mv) (hfit : 4224 + 47 * mv + acap ≤ scr0.length) :
    scr[4224 + mv + x]? = scr0[4224 + mv + x]? := by
  have h := anaClKeep_reg 1 1 hk (n_mul1 hx) hfit rfl; rwa [Nat.one_mul] at h
private theorem anaClKeep_ar {scr0 scr : List (BitVec 32)} {mv x acap : Nat}
    (hk : AnaClKeep scr0 mv scr) (hx : x < acap) (hfit : 4224 + 47 * mv + acap ≤ scr0.length) :
    scr[4224 + 47 * mv + x]? = scr0[4224 + 47 * mv + x]? :=
  hk.pres _ (k_ar_lt_len hx hfit) (k_hdr_ne_reg rfl).symm (k_hdr_ne_reg rfl).symm
    (k_hdr_ne_reg rfl).symm (k_hdr_ne_reg rfl).symm
    (Or.inr (k_reg_ge_base 9 47 rfl)) (Or.inr (k_reg_ge_base 45 47 rfl))
private theorem anaClKeep_set {scr0 scra : List (BitVec 32)} {mv idx : Nat} {v : BitVec 32}
    (hk : AnaClKeep scr0 mv scra)
    (hidx : idx = fkhNana ∨ idx = fkhNkl ∨ idx = fkhNres ∨ idx = fkhOpen ∨
      (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨
      (4224 + 43 * mv ≤ idx ∧ idx < 4224 + 45 * mv)) :
    AnaClKeep scr0 mv (scra.set idx v) :=
  ⟨by rw [List.length_set, hk.len], fun i hi h08 h09 h10 h12 ha hb => by
    have hne : idx ≠ i := by
      rcases hidx with rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact h08.symm
      · exact h09.symm
      · exact h10.symm
      · exact h12.symm
      · exact ha.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h hlo))
          (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h))
      · exact hb.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h hlo))
          (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h))
    rw [List.getElem?_set_ne hne]; exact hk.pres i hi h08 h09 h10 h12 ha hb⟩
private theorem anaClKeep_set_reg (k c : Nat) {scr0 scra : List (BitVec 32)} {mv x : Nat}
    {v : BitVec 32} (hk : AnaClKeep scr0 mv scra) (hx : x < c * mv)
    (hc : decide ((6 ≤ k ∧ k + c ≤ 9) ∨ (43 ≤ k ∧ k + c ≤ 45)) = true) :
    AnaClKeep scr0 mv (scra.set (4224 + k * mv + x) v) :=
  anaClKeep_set hk ((of_decide_eq_true hc).elim
    (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k_reg_ge_base 6 k (decide_eq_true h.1), k_reg_lt_base k c 9 hx (decide_eq_true h.2)⟩)))))
    (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨k_reg_ge_base 43 k (decide_eq_true h.1),
       k_reg_lt_base k c 45 hx (decide_eq_true h.2)⟩))))))

private theorem anaClKeep_base_congr {scr0 scr : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hk : AnaClKeep scr0 mv.toNat scr)
    (hcl : DefK6ClausesOk scr0) (hu : DefK6UnitsOk scr0)
    (hw : DefK6WatchesOk scr0) (htr : DefK6TrailOk scr0) :
    DefK6ClausesOk scr ∧ DefK6UnitsOk scr ∧ DefK6WatchesOk scr ∧ DefK6TrailOk scr := by
  have hfit := fidK6BufOk_fit hok; have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hfit hnc_le
  have hnv_le := hcl.1; rw [hmv_eq] at hnv_le
  have hte_le := htr.1
  have hmv' := anaClKeep_hdr hk hfit (i := fkhMaxV) rfl
  have hnv' := anaClKeep_hdr hk hfit (i := fkhNv) rfl
  have hnc' := anaClKeep_hdr hk hfit (i := fkhNc) rfl
  have honc' := anaClKeep_hdr hk hfit (i := fkhOrigNc) rfl
  have hal' := anaClKeep_hdr hk hfit (i := fkhAlen) rfl
  have hcl_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv_eq]; have hc4 := Nat.lt_of_lt_of_le hc hnc_le
    exact ⟨anaClKeep_reg 29 4 hk hc4 hfit rfl, anaClKeep_reg 33 4 hk hc4 hfit rfl,
      anaClKeep_reg 37 4 hk hc4 hfit rfl⟩
  have har_eq : ∀ k < (scr0[fkhAlen]?.getD 0#32).toNat,
      scr[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr0[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk' => by
    rw [hmv_eq]; exact anaClKeep_ar hk (Nat.lt_of_lt_of_le hk' hal_le) hfit
  have hsz_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, dk6Sz scr c = dk6Sz scr0 c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr0 c,
      dk6Lit scr c k = dk6Lit scr0 c k := fun c hc k hk' => by
    have hka := dk6_off_add_lt_of_end (hcl.2.2.1 c hc).1 hk'
    dsimp only [dk6Lit, dk6Off]; rw [hmv', (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat +
        (scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + (dk6Off scr0 c + k) :=
      Nat.add_assoc _ _ _
    rw [heq, har_eq _ hka]
  rcases hw with ⟨chs, hch⟩
  refine ⟨dk6_clauses_congr hmv' hnv' hnc' honc' hal' hcl_eq har_eq hcl,
    dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
      (anaClKeep_hdr hk hfit (i := fkhNunits) rfl)
      (fun ui hui => by
        have h1 := hu.1; rw [hmv_eq] at h1 ⊢
        exact anaClKeep_reg 41 2 hk (Nat.lt_of_lt_of_le hui h1) hfit rfl)
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hu,
    ⟨chs, dk6_watches_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (fun l hl => by
        rw [hmv_eq]; have hl2 := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
        exact ⟨anaClKeep_reg 11 2 hk hl2 hfit rfl, anaClKeep_reg 45 2 hk hl2 hfit rfl⟩)
      (fun w hw' => by
        rw [hmv_eq]
        have hw8 : w < 8 * mv.toNat := Nat.lt_of_lt_of_le hw'
          (by rw [show 8 * mv.toNat = 2 * (4 * mv.toNat) from Nat.mul_assoc 2 4 _]
              exact n_mul2_le hnc_le)
        exact ⟨anaClKeep_reg 13 8 hk hw8 hfit rfl, anaClKeep_reg 21 8 hk hw8 hfit rfl⟩)
      (fun c hc => ⟨hsz_eq c hc, fun h2 =>
        ⟨hlit_eq c hc 0 (Nat.lt_of_lt_of_le Nat.zero_lt_two h2),
         hlit_eq c hc 1 (Nat.lt_of_lt_of_le (by decide : 1 < 2) h2)⟩⟩) hch⟩,
    dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (anaClKeep_hdr hk hfit (i := fkhLvl) rfl)
      (anaClKeep_hdr hk hfit (i := fkhTrlEnd) rfl)
      (anaClKeep_hdr hk hfit (i := fkhIncons) rfl)
      (fun v hv => by
        rw [hmv_eq]; have hvm := Nat.lt_of_lt_of_le hv hnv_le
        exact ⟨anaClKeep_reg0 hk hvm hfit, anaClKeep_reg1 hk hvm hfit⟩)
      (fun i hi => by
        rw [hmv_eq]
        exact anaClKeep_reg 5 1 hk
          (n_mul1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hte_le) hnv_le)) hfit rfl)
      (fun l hl => by
        rw [hmv_eq]
        exact anaClKeep_reg 9 2 hk (Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)) hfit rfl)
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun l h => by
          rcases h with ⟨m, hm, hlm⟩
          exact ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩) htr⟩

private theorem anaCl_open_le {scr scrl scra : List (BitVec 32)} {mv : BitVec 32} {idx : Nat}
    (hkeep : AnaClKeep scr mv.toNat scrl)
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hmv_hi : mv.toNat ≤ 8192)
    (h4214 : 4214 < scr.length)
    (hanal : DefK6AnaInv scrl idx)
    (hi_op : fkhOpen < scra.length)
    (hopena : scra[fkhOpen]? = scrl[fkhOpen]?) :
    (scra[fkhOpen]'hi_op).toNat ≤ 8192 := by
  have h1 := hanal.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h3 := hanal.2.2.2.2.2.1; have h4 := hanal.2.2.2.1.1; have h5 := hanal.1.1
  have hmv_l : scrl[fkhMaxV]? = scr[fkhMaxV]? := anaClKeep_hdr_of_lt hkeep h4214 rfl
  rw [hmv_l, hmv_eq] at h5
  have h2 := List.length_filter_le (l := List.range idx)
    (p := fun j =>
      let v := (scrl[4224 + 5 * (scrl[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrl[4224 + v]?.getD 0#32).toNat = (scrl[fkhLvl]?.getD 0#32).toNat ∧
        (scrl[4224 + 6 * (scrl[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32))
  rw [List.length_range] at h2
  rw [← Option.getD_some (a := scra[fkhOpen]'hi_op) (b := 0#32),
    ← List.getElem?_eq_getElem hi_op, hopena, h1]
  exact Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 hmv_hi)))

private theorem anaCl_nana_lt_nv {scr scrl : List (BitVec 32)} {mv nv : BitVec 32}
    {idx v_nat acap : Nat}
    (hkeep : AnaClKeep scr mv.toNat scrl)
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hnv_eq : scr[fkhNv]?.getD 0#32 = nv)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap ≤ scr.length)
    (hanal : DefK6AnaInv scrl idx)
    (hv_lt : v_nat < nv.toNat)
    (hunmk' : (scrl[4224 + 6 * mv.toNat + v_nat]?.getD 0#32 &&& 2#32) = 0#32) :
    (scrl[fkhNana]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat := by
  have hll : scrl.length = scr.length := hkeep.len
  have hmv_l : scrl[fkhMaxV]? = scr[fkhMaxV]? := anaClKeep_hdr hkeep hfit rfl
  have hnv_l : scrl[fkhNv]? = scr[fkhNv]? := anaClKeep_hdr hkeep hfit rfl
  exact nodup_range_lt_of_not_mem (v := v_nat)
    (f := fun ai => (scrl[4224 + 7 * mv.toNat + ai]?.getD 0#32).toNat)
    (fun ai hai => by
      have h0 := hanal.2.2.2.2.2.2.2.2.1 ai hai; rwa [hmv_l, hmv_eq, hnv_l] at h0)
    (fun a b hab hb heq => by
      have h0 := hanal.2.2.2.2.2.2.2.2.2.1 a b hab hb; rw [hmv_l, hmv_eq] at h0
      have hna_le := hanal.2.2.2.2.2.2.1; rw [hnv_l, hnv_eq] at hna_le
      have ha_el : 4224 + 7 * mv.toNat + a < scrl.length :=
        k_reg_lt_len 7 1 (n_mul1 (Nat.lt_of_lt_of_le (Nat.lt_trans hab hb)
          (Nat.le_trans hna_le hnv_le))) (hll ▸ hfit) rfl
      have hb_el : 4224 + 7 * mv.toNat + b < scrl.length :=
        k_reg_lt_len 7 1 (n_mul1 (Nat.lt_of_lt_of_le hb
          (Nat.le_trans hna_le hnv_le))) (hll ▸ hfit) rfl
      rw [List.getElem?_eq_getElem ha_el, List.getElem?_eq_getElem hb_el,
        Option.getD_some, Option.getD_some] at heq
      rw [List.getElem?_eq_getElem ha_el, List.getElem?_eq_getElem hb_el] at h0
      exact h0 (by simpa only [Option.getD_some] using BitVec.eq_of_toNat_eq heq))
    (by rw [hnv_eq]; exact hv_lt)
    (fun ai hai heq => by
      have hiff := hanal.2.2.2.2.2.2.2.2.2.2.1 v_nat (by rw [hnv_l, hnv_eq]; exact hv_lt)
      rw [hmv_l, hmv_eq] at hiff
      exact hiff.mpr ⟨ai, hai, heq⟩ hunmk')

/-! ## 2. Loop Invariant & Pure Transition Lemmas -/

private structure AnaClLoopInv (scr0 : List (BitVec 32)) (mv cid skip_v : BitVec 32)
    (i : Nat) (scrl : List (BitVec 32)) : Prop where
  keep : AnaClKeep scr0 mv.toNat scrl
  sem : ∀ idx : Nat,
    DefK6AnaInv scr0 idx → cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat →
    (∀ k < dk6Sz scr0 cid.toNat, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
      ∃ j < idx, (scr0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
        dk6Lit scr0 cid.toNat k ^^^ 1) →
    DefK6AnaInv scrl idx ∧
    ((scrl[fkhNres]?.getD 0#32).toNat ≤ 2 * mv.toNat →
      (scr0[fkhNres]?.getD 0#32).toNat < (scrl[fkhNres]?.getD 0#32).toNat ∧
      (∀ r < (scr0[fkhNres]?.getD 0#32).toNat,
        scrl[4224 + 43 * mv.toNat + r]? = scr0[4224 + 43 * mv.toNat + r]?) ∧
      (scrl[4224 + 43 * mv.toNat + (scr0[fkhNres]?.getD 0#32).toNat]?.getD 0#32).toNat =
        cid.toNat) ∧
    ((scrl[fkhNkl]?.getD 0#32).toNat ≤ mv.toNat →
      (scr0[fkhNkl]?.getD 0#32).toNat ≤ (scrl[fkhNkl]?.getD 0#32).toNat ∧
      ∀ k, 1 ≤ k → k < (scr0[fkhNkl]?.getD 0#32).toNat →
        scrl[4224 + 8 * mv.toNat + k]? = scr0[4224 + 8 * mv.toNat + k]?) ∧
    (∀ v < (scr0[fkhNv]?.getD 0#32).toNat,
      (scr0[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scrl[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (∀ k < i, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
      (scrl[4224 + 6 * mv.toNat + dk6Lit scr0 cid.toNat k / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)

private theorem anaCl_anaInv_of_lo43 {scr0 scr1 : List (BitVec 32)} {mv : BitVec 32} {idx : Nat}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hk1 : AnaClKeep scr0 mv.toNat scr1)
    (hlo : ∀ i < 4224 + 43 * mv.toNat, i ≠ fkhNres → scr1[i]? = scr0[i]?)
    (hana : DefK6AnaInv scr0 idx)
    (hnres : (scr1[fkhNres]?.getD 0#32).toNat ≤ 2 * mv.toNat →
      ∀ r < (scr1[fkhNres]?.getD 0#32).toNat,
        (scr1[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat < (scr0[fkhNc]?.getD 0#32).toNat) :
    DefK6AnaInv scr1 idx := by
  obtain ⟨hcl1, hu1, hw1, htr1⟩ := anaClKeep_base_congr hok hmv_eq hk1
    hana.1 hana.2.1 hana.2.2.1 hana.2.2.2.1
  have hlo_hdr : ∀ i, decide (i < 4224 ∧ i ≠ fkhNres) = true → scr1[i]? = scr0[i]? := fun i hi =>
    hlo i (Nat.lt_of_lt_of_le (of_decide_eq_true hi).1 (Nat.le_add_right _ _))
      (of_decide_eq_true hi).2
  have hlo_reg : ∀ k c x, x < c * mv.toNat → decide (k + c ≤ 43) = true →
      scr1[4224 + k * mv.toNat + x]? = scr0[4224 + k * mv.toNat + x]? := fun k c x hx hc =>
    hlo _ (k_reg_lt_base k c 43 hx hc) (k_hdr_ne_reg rfl).symm
  have hlo_0 : ∀ x < mv.toNat, scr1[4224 + x]? = scr0[4224 + x]? := fun x hx => by
    have h := hlo_reg 0 1 x (n_mul1 hx) rfl; rwa [Nat.zero_mul, Nat.add_zero] at h
  have hmv1 := hlo_hdr fkhMaxV rfl; have hnv1 := hlo_hdr fkhNv rfl
  have hnc1 := hlo_hdr fkhNc rfl; have hlvl1 := hlo_hdr fkhLvl rfl
  have hte1 := hlo_hdr fkhTrlEnd rfl; have hnana1 := hlo_hdr fkhNana rfl
  have hnkl1 := hlo_hdr fkhNkl rfl; have hopen1 := hlo_hdr fkhOpen rfl
  have hnv_le : (scr0[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
    have h := hcl1.1; rwa [hnv1, hmv1, hmv_eq] at h
  have hfl1 : ∀ v < (scr0[fkhNv]?.getD 0#32).toNat,
      scr1[4224 + 6 * mv.toNat + v]? = scr0[4224 + 6 * mv.toNat + v]? := fun v hv =>
    hlo_reg 6 1 v (n_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl
  have hana_arr : ∀ ai < (scr0[fkhNana]?.getD 0#32).toNat,
      scr1[4224 + 7 * mv.toNat + ai]? = scr0[4224 + 7 * mv.toNat + ai]? := fun ai hai =>
    hlo_reg 7 1 ai (n_mul1 (Nat.lt_of_lt_of_le hai (Nat.le_trans hana.2.2.2.2.2.2.1 hnv_le))) rfl
  refine ⟨hcl1, hu1, hw1, htr1, by rw [hlvl1]; exact hana.2.2.2.2.1,
    by rw [hte1]; exact hana.2.2.2.2.2.1, by rw [hnana1, hnv1]; exact hana.2.2.2.2.2.2.1,
    by rw [hnkl1]; exact hana.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ai hai; rw [hnana1] at hai; rw [hmv1, hmv_eq, hnv1, hana_arr ai hai]
    simpa only [hmv_eq] using hana.2.2.2.2.2.2.2.2.1 ai hai
  · intro i j hij hj; rw [hnana1] at hj
    rw [hmv1, hmv_eq, hana_arr i (Nat.lt_trans hij hj), hana_arr j hj]
    simpa only [hmv_eq] using hana.2.2.2.2.2.2.2.2.2.1 i j hij hj
  · intro v hv; rw [hnv1] at hv; rw [hmv1, hmv_eq, hnana1, hfl1 v hv]
    have h0 := hana.2.2.2.2.2.2.2.2.2.2.1 v hv; rw [hmv_eq] at h0
    refine h0.trans ⟨fun h => by
        rcases h with ⟨ai, hai, heq⟩; exact ⟨ai, hai, by rw [hana_arr ai hai]; exact heq⟩,
      fun h => by
        rcases h with ⟨ai, hai, heq⟩; exact ⟨ai, hai, by rw [← hana_arr ai hai]; exact heq⟩⟩
  · intro hle r hr; rw [hmv1, hmv_eq] at hle; rw [hmv1, hmv_eq, hnc1]; exact hnres hle r hr
  · intro hnkl_le; rw [hnkl1, hmv1] at hnkl_le
    have h0 := hana.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl_le; rw [hmv_eq] at h0 hnkl_le
    refine ⟨fun k hk1 hk2 => ?_, fun v hv hfl hlvl l hlv hval => ?_⟩
    · rw [hnkl1] at hk2; rw [hmv1, hmv_eq, hnv1, hlvl1, hte1,
        hlo_reg 8 1 k (n_mul1 (Nat.lt_of_lt_of_le hk2 hnkl_le)) rfl]
      obtain ⟨hl1, hl2, j, hj, hjeq⟩ := h0.1 k hk1 hk2
      exact ⟨hl1, by rwa [hlo_0 _ (Nat.lt_of_lt_of_le (n_div2_lt hl1) hnv_le)], j, hj,
        by rwa [hlo_reg 5 1 j
          (n_mul1 (Nat.lt_of_lt_of_le hj (Nat.le_trans hana.2.2.2.1.1 hnv_le))) rfl]⟩
    · rw [hnv1] at hv; rw [hmv1, hmv_eq, hfl1 v hv] at hfl
      rw [hlvl1, hlo_0 v (Nat.lt_of_lt_of_le hv hnv_le)] at hlvl
      rw [hmv1, hmv_eq, hlo_reg 9 2 l
        (Nat.lt_of_lt_of_le (n_lt_mul2_of_div2_lt (hlv.symm ▸ hv)) (n_mul2_le hnv_le)) rfl] at hval
      obtain ⟨k, hk1, hk2, hkeq⟩ := h0.2 v hv hfl hlvl l hlv hval
      exact ⟨k, hk1, by rw [hnkl1]; exact hk2,
        by rw [hmv1, hmv_eq, hlo_reg 8 1 k (n_mul1 (Nat.lt_of_lt_of_le hk2 hnkl_le)) rfl]
           exact hkeq⟩
  · rw [hopen1]; refine hana.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (filter_range_eq_of_eq fun j hj => ?_)
    have hj_te : j < (scr0[fkhTrlEnd]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hj hana.2.2.2.2.2.1
    have hlj_lt := (hana.2.2.2.1.2.2.2.2.2.1 j hj_te).1; rw [hmv_eq] at hlj_lt
    have hvj := Nat.lt_of_lt_of_le (n_div2_lt hlj_lt) hnv_le
    dsimp only
    rw [hmv1, hmv_eq, hlvl1,
      hlo_reg 5 1 j (n_mul1 (Nat.lt_of_lt_of_le hj_te (Nat.le_trans hana.2.2.2.1.1 hnv_le))) rfl,
      hlo_0 _ hvj, hlo_reg 6 1 _ (n_mul1 hvj) rfl]

private theorem anaCl_init_push {scr0 : List (BitVec 32)} {mv cid skip_v nres0 : BitVec 32}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hnres_eq : scr0[fkhNres]?.getD 0#32 = nres0) (hnres_lt : nres0.toNat < 2 * mv.toNat) :
    AnaClLoopInv scr0 mv cid skip_v 0
      ((scr0.set (4224 + 43 * mv.toNat + nres0.toNat) cid).set fkhNres (nres0 + 1#32)) := by
  have hmv_hi := fidK6BufOk_mv_hi hok; have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hmv_hi hfit
  let scr1 := (scr0.set (4224 + 43 * mv.toNat + nres0.toNat) cid).set fkhNres (nres0 + 1#32)
  have hk1 : AnaClKeep scr0 mv.toNat scr1 :=
    anaClKeep_set (anaClKeep_set_reg 43 2 (anaClKeep_refl scr0 mv.toNat) hnres_lt rfl)
      (Or.inr (Or.inr (Or.inl rfl)))
  have hne : ∀ i, i ≠ fkhNres → i ≠ 4224 + 43 * mv.toNat + nres0.toNat →
      scr1[i]? = scr0[i]? := fun i h1 h2 => by
    dsimp only [scr1]; rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hlo : ∀ i < 4224 + 43 * mv.toNat, i ≠ fkhNres → scr1[i]? = scr0[i]? :=
    fun i hi h1 => hne i h1 (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
  have hn1 : (nres0 + 1#32).toNat = nres0.toNat + 1 :=
    scr_bv32_add1 (n_add1_lt_u32 (Nat.lt_of_lt_of_le hnres_lt (n_mul2_le hmv_hi)) rfl)
  have hnres1 : scr1[fkhNres]?.getD 0#32 = nres0 + 1#32 := by
    dsimp only [scr1]
    rw [List.getElem?_set_self (by rw [List.length_set]; exact k_hdr_lt hfit rfl), Option.getD_some]
  have hres_lt : ∀ r < nres0.toNat,
      scr1[4224 + 43 * mv.toNat + r]? = scr0[4224 + 43 * mv.toNat + r]? := fun r hr =>
    hne _ (k_hdr_ne_reg rfl).symm (k_reg_same_ne (Nat.ne_of_lt hr))
  have hres_eq : scr1[4224 + 43 * mv.toNat + nres0.toNat]?.getD 0#32 = cid := by
    dsimp only [scr1]
    rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
      List.getElem?_set_self (k_reg_lt_len 43 2 hnres_lt hfit rfl), Option.getD_some]
  have hnkl1 : scr1[fkhNkl]? = scr0[fkhNkl]? :=
    hlo fkhNkl (Nat.lt_of_lt_of_le (by decide : fkhNkl < 4224) (Nat.le_add_right _ _)) (by decide)
  refine ⟨hk1, fun idx hana hcid _ => ⟨anaCl_anaInv_of_lo43 hok hmv_eq hk1 hlo hana ?_, ?_, ?_, ?_,
    fun _ hk0 => absurd hk0 (Nat.not_lt_zero _)⟩⟩
  · intro _ r hr; rw [hnres1, hn1] at hr
    by_cases hrl : r < nres0.toNat
    · rw [hres_lt r hrl]
      have h0 := hana.2.2.2.2.2.2.2.2.2.2.2.1
        (by rw [hmv_eq, hnres_eq]; exact Nat.le_of_lt hnres_lt) r (by rw [hnres_eq]; exact hrl)
      rwa [hmv_eq] at h0
    · rw [n_eq_of_lt_succ hr hrl, hres_eq]; exact hcid
  · intro _; rw [hnres1, hn1, hnres_eq, hres_eq]; exact ⟨Nat.lt_succ_self _, hres_lt, rfl⟩
  · intro hnkl_le; rw [hnkl1] at hnkl_le ⊢
    exact ⟨Nat.le_refl _, fun k _ hk2 => hlo _ (k_reg_lt_base 8 1 43
      (n_mul1 (Nat.lt_of_lt_of_le hk2 hnkl_le)) rfl) (k_hdr_ne_reg rfl).symm⟩
  · intro v hv hfl; have hnv_le := hana.1.1; rw [hmv_eq] at hnv_le
    rwa [hlo _ (k_reg_lt_base 6 1 43 (n_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl)
      (k_hdr_ne_reg rfl).symm]

private theorem anaCl_init_overflow {scr0 : List (BitVec 32)} {mv cid skip_v : BitVec 32}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) :
    AnaClLoopInv scr0 mv cid skip_v 0 (scr0.set fkhNres ((mv <<< (1 : Nat)) + 1#32)) := by
  have hmv_hi := fidK6BufOk_mv_hi hok; have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hmv_hi hfit
  let scr1 := scr0.set fkhNres ((mv <<< (1 : Nat)) + 1#32)
  have hk1 : AnaClKeep scr0 mv.toNat scr1 :=
    anaClKeep_set (anaClKeep_refl scr0 mv.toNat) (Or.inr (Or.inr (Or.inl rfl)))
  have hne : ∀ i, i ≠ fkhNres → scr1[i]? = scr0[i]? := fun i h => List.getElem?_set_ne h.symm
  have hnres_gt : (scr1[fkhNres]?.getD 0#32).toNat = 2 * mv.toNat + 1 := by
    dsimp only [scr1]
    rw [List.getElem?_set_self (k_hdr_lt hfit rfl), Option.getD_some,
      scr_bv32_add1 (by rw [scr_bv32_shl1_nat (n_mul2_u32 hmv_hi)]; exact n_mul2_add1_u32 hmv_hi),
      scr_bv32_shl1_nat (n_mul2_u32 hmv_hi)]
  refine ⟨hk1, fun idx hana _ _ => ⟨anaCl_anaInv_of_lo43 hok hmv_eq hk1 (fun i _ h => hne i h) hana
      (fun hle => absurd (hnres_gt ▸ hle) (Nat.not_le.mpr (Nat.lt_succ_self _))),
    fun hle => absurd (hnres_gt ▸ hle) (Nat.not_le.mpr (Nat.lt_succ_self _)),
    fun _ => ⟨by rw [hne fkhNkl (by decide)]; exact Nat.le_refl _,
      fun _ _ _ => hne _ (k_hdr_ne_reg rfl).symm⟩,
    fun _ _ hfl => by rwa [hne _ (k_hdr_ne_reg rfl).symm],
    fun _ hk0 => absurd hk0 (Nat.not_lt_zero _)⟩⟩

private theorem anaCl_step_skip {scr0 scrl : List (BitVec 32)} {mv cid skip_v : BitVec 32} {i : Nat}
    (_hok : FidK6BufOk scr0) (_hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (_hi_lt : i < dk6Sz scr0 cid.toNat)
    (hinv : AnaClLoopInv scr0 mv cid skip_v i scrl)
    (hskip : DefK6ClausesOk scr0 → cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat →
      dk6Lit scr0 cid.toNat i / 2 = skip_v.toNat ∨
      (scrl[4224 + 6 * mv.toNat + dk6Lit scr0 cid.toNat i / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    AnaClLoopInv scr0 mv cid skip_v (i + 1) scrl :=
  ⟨hinv.keep, fun idx hana hcid hcov => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv.sem idx hana hcid hcov
    refine ⟨h1, h2, h3, h4, fun k hk hne => ?_⟩
    by_cases hki : k < i
    · exact h5 k hki hne
    · have hkeq : k = i := n_eq_of_lt_succ hk hki
      subst hkeq
      rcases hskip hana.1 hcid with hbad | hmk
      · exact absurd hbad hne
      · exact hmk⟩

private theorem anaCl_lit_info {scr0 scrl : List (BitVec 32)} {mv cid skip_v l : BitVec 32}
    {i idx : Nat}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hinv : AnaClLoopInv scr0 mv cid skip_v i scrl)
    (hana : DefK6AnaInv scr0 idx) (hcid : cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat)
    (hi_lt : i < dk6Sz scr0 cid.toNat)
    (hl_eq : l.toNat = dk6Lit scr0 cid.toNat i)
    (hcov : ∀ k < dk6Sz scr0 cid.toNat, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
      ∃ j < idx, (scr0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
        dk6Lit scr0 cid.toNat k ^^^ 1)
    (hne_skip : l.toNat / 2 ≠ skip_v.toNat) :
    let v := l.toNat / 2
    let nv := (scr0[fkhNv]?.getD 0#32).toNat
    let clvl := (scr0[fkhLvl]?.getD 0#32).toNat
    l.toNat < 2 * nv ∧ v < nv ∧
    (scrl[4224 + v]?.getD 0#32).toNat ≤ clvl ∧
    scrl[4224 + 9 * mv.toNat + l.toNat]?.getD 0#32 = 2#32 ∧
    scrl[4224 + 9 * mv.toNat + (l.toNat ^^^ 1)]?.getD 0#32 = 1#32 ∧
    ∃ j < idx, (scrl[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l.toNat ^^^ 1 ∧
      ∀ j' < idx, (scrl[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2 = v → j' = j := by
  have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hfit
  have hnv_le := hana.1.1; rw [hmv_eq] at hnv_le
  have hl_lt : l.toNat < 2 * (scr0[fkhNv]?.getD 0#32).toNat := by
    rw [hl_eq]; exact (hana.1.2.2.1 cid.toNat hcid).2.1 i hi_lt
  have hv_lt : l.toNat / 2 < (scr0[fkhNv]?.getD 0#32).toNat := n_div2_lt hl_lt
  obtain ⟨j, hj_idx, hj_eq⟩ := hcov i hi_lt (by rw [← hl_eq]; exact hne_skip)
  rw [← hl_eq] at hj_eq
  have hte_le := hana.2.2.2.1.1
  have hj_te : j < (scr0[fkhTrlEnd]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hj_idx hana.2.2.2.2.2.1
  have htrl_j := hana.2.2.2.1.2.2.2.2.2.1 j hj_te
  rw [hmv_eq, hj_eq] at htrl_j
  have htr_eq := anaClKeep_reg 5 1 hinv.keep
    (n_mul1 (Nat.lt_of_lt_of_le hj_te (Nat.le_trans hte_le hnv_le))) hfit rfl
  have hvl_eq := anaClKeep_reg0 hinv.keep (Nat.lt_of_lt_of_le hv_lt hnv_le) hfit
  have hval_l := anaClKeep_reg 9 2 hinv.keep (Nat.lt_of_lt_of_le hl_lt (n_mul2_le hnv_le)) hfit rfl
  have hval_x := anaClKeep_reg 9 2 hinv.keep
    (Nat.lt_of_lt_of_le (fa1_nat_xor1_lt hl_lt) (n_mul2_le hnv_le)) hfit rfl
  have hxdiv : (l.toNat ^^^ 1) / 2 = l.toNat / 2 := fa1_nat_xor1_div2 l.toNat
  have hxx : (l.toNat ^^^ 1) ^^^ 1 = l.toNat := fa1_nat_xor1_inv l.toNat
  dsimp only at htrl_j
  rw [hxdiv, hxx] at htrl_j
  refine ⟨hl_lt, hv_lt, by rw [hvl_eq]; exact htrl_j.2.2.2.1,
    by rw [hval_l]; exact htrl_j.2.2.1, by rw [hval_x]; exact htrl_j.2.1,
    j, hj_idx, by rw [htr_eq]; exact hj_eq, fun j' hj' hdiv => ?_⟩
  have hj'_te : j' < (scr0[fkhTrlEnd]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hj' hana.2.2.2.2.2.1
  have htr_j' := anaClKeep_reg 5 1 hinv.keep
    (n_mul1 (Nat.lt_of_lt_of_le hj'_te (Nat.le_trans hte_le hnv_le))) hfit rfl
  rw [htr_j'] at hdiv
  by_cases hne : j' = j
  · exact hne
  · exfalso
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hnd := (hana.2.2.2.1.2.2.2.2.2.2.1 j' j hlt hj_te).1; rw [hmv_eq, hj_eq, hxdiv] at hnd
      exact hnd hdiv
    · have hnd := (hana.2.2.2.1.2.2.2.2.2.2.1 j j' hgt hj'_te).1; rw [hmv_eq, hj_eq, hxdiv] at hnd
      exact hnd hdiv.symm

private theorem anaCl_step_mark_commit {scr0 scrl scr' : List (BitVec 32)}
    {mv cid skip_v l : BitVec 32} {i : Nat}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hi_lt : i < dk6Sz scr0 cid.toNat) (hl_eq : l.toNat = dk6Lit scr0 cid.toNat i)
    (hne_skip : l.toNat / 2 ≠ skip_v.toNat)
    (hunmk : (scrl[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) = 0#32)
    (hinv : AnaClLoopInv scr0 mv cid skip_v i scrl) (hk' : AnaClKeep scr0 mv.toNat scr')
    (hstep : ∀ (idx : Nat), DefK6AnaInv scr0 idx → cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat →
      (∀ k < dk6Sz scr0 cid.toNat, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
        ∃ j < idx, (scr0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
          dk6Lit scr0 cid.toNat k ^^^ 1) →
      let nana := (scrl[fkhNana]?.getD 0#32).toNat
      let nkl := (scrl[fkhNkl]?.getD 0#32).toNat
      let openC := (scrl[fkhOpen]?.getD 0#32).toNat
      let clvl := (scr0[fkhLvl]?.getD 0#32).toNat
      let vlvl := (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat
      scr'[fkhNres]? = scrl[fkhNres]? ∧
      (∀ r < 2 * mv.toNat, scr'[4224 + 43 * mv.toNat + r]? = scrl[4224 + 43 * mv.toNat + r]?) ∧
      (scr'[fkhNana]?.getD 0#32).toNat = nana + 1 ∧
      (∀ ai < nana, scr'[4224 + 7 * mv.toNat + ai]? = scrl[4224 + 7 * mv.toNat + ai]?) ∧
      (scr'[4224 + 7 * mv.toNat + nana]?.getD 0#32).toNat = l.toNat / 2 ∧
      (∀ u < mv.toNat, u ≠ l.toNat / 2 →
        scr'[4224 + 6 * mv.toNat + u]? = scrl[4224 + 6 * mv.toNat + u]?) ∧
      (scr'[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (if vlvl = clvl then
          (scr'[fkhOpen]?.getD 0#32).toNat = openC + 1 ∧
          scr'[fkhNkl]? = scrl[fkhNkl]? ∧
          ∀ k < mv.toNat, scr'[4224 + 8 * mv.toNat + k]? = scrl[4224 + 8 * mv.toNat + k]?
       else
          scr'[fkhOpen]? = scrl[fkhOpen]? ∧
          ((nkl < mv.toNat ∧ (scr'[fkhNkl]?.getD 0#32).toNat = nkl + 1 ∧
            (∀ k < nkl, scr'[4224 + 8 * mv.toNat + k]? = scrl[4224 + 8 * mv.toNat + k]?) ∧
            (scr'[4224 + 8 * mv.toNat + nkl]?.getD 0#32).toNat = l.toNat) ∨
           (mv.toNat ≤ nkl ∧ (scr'[fkhNkl]?.getD 0#32).toNat = mv.toNat + 1)))) :
    AnaClLoopInv scr0 mv cid skip_v (i + 1) scr' := by
  have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hfit
  refine ⟨hk', fun idx hana hcid hcov => ?_⟩
  obtain ⟨hanal, hresl, hkll, hmonol, hcovl⟩ := hinv.sem idx hana hcid hcov
  obtain ⟨hl_lt, hv_lt, hvl_le, _, hval1, j0, hj0_idx, hj0_eq, hj0_uniq⟩ :=
    anaCl_lit_info hok hmv_eq hinv hana hcid hi_lt hl_eq hcov hne_skip
  obtain ⟨hnres', hores', hnana', hoana_lt, hoana_eq, hfl_ne, hfl_eq, hbranch⟩ :=
    hstep idx hana hcid hcov
  obtain ⟨hcl', hu', hw', htr'⟩ := anaClKeep_base_congr hok hmv_eq hk'
    hana.1 hana.2.1 hana.2.2.1 hana.2.2.2.1
  have hpr_reg : ∀ k c {x}, x < c * mv.toNat →
      decide ((k + c ≤ 6 ∨ 9 ≤ k) ∧ (k + c ≤ 43 ∨ 45 ≤ k) ∧ k + c ≤ 47) = true →
      scr'[4224 + k * mv.toNat + x]? = scrl[4224 + k * mv.toNat + x]? :=
    fun k c {_} hx hc => (anaClKeep_reg k c hk' hx hfit hc).trans
      (anaClKeep_reg k c hinv.keep hx hfit hc).symm
  have hpr_reg0 : ∀ {x}, x < mv.toNat → scr'[4224 + x]? = scrl[4224 + x]? :=
    fun {_} hx => (anaClKeep_reg0 hk' hx hfit).trans (anaClKeep_reg0 hinv.keep hx hfit).symm
  have hmv_l := anaClKeep_hdr hinv.keep hfit (i := fkhMaxV) rfl
  have hmv' := anaClKeep_hdr hk' hfit (i := fkhMaxV) rfl
  have hnv_l := anaClKeep_hdr hinv.keep hfit (i := fkhNv) rfl
  have hnv' := anaClKeep_hdr hk' hfit (i := fkhNv) rfl
  have hnc_l := anaClKeep_hdr hinv.keep hfit (i := fkhNc) rfl
  have hnc' := anaClKeep_hdr hk' hfit (i := fkhNc) rfl
  have hlvl_l := anaClKeep_hdr hinv.keep hfit (i := fkhLvl) rfl
  have hlvl' := anaClKeep_hdr hk' hfit (i := fkhLvl) rfl
  have hte_l := anaClKeep_hdr hinv.keep hfit (i := fkhTrlEnd) rfl
  have hte' := anaClKeep_hdr hk' hfit (i := fkhTrlEnd) rfl
  have hnv_le := hana.1.1; rw [hmv_eq] at hnv_le
  have hte_le := hana.2.2.2.1.1
  have hpr_vl : ∀ {u}, u < (scr0[fkhNv]?.getD 0#32).toNat →
      scr'[4224 + u]? = scrl[4224 + u]? := fun {_} hu => hpr_reg0 (Nat.lt_of_lt_of_le hu hnv_le)
  have hpr_tr : ∀ {j}, j < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
      scr'[4224 + 5 * mv.toNat + j]? = scrl[4224 + 5 * mv.toNat + j]? :=
    fun {_} hj => hpr_reg 5 1 (n_mul1 (Nat.lt_of_lt_of_le hj (Nat.le_trans hte_le hnv_le))) rfl
  have hnot_in_ana : ∀ ai < (scrl[fkhNana]?.getD 0#32).toNat,
      (scrl[4224 + 7 * mv.toNat + ai]?.getD 0#32).toNat ≠ l.toNat / 2 := fun ai hai heq => by
    have hiff := hanal.2.2.2.2.2.2.2.2.2.2.1 (l.toNat / 2) (by rw [hnv_l]; exact hv_lt)
    rw [hmv_l, hmv_eq] at hiff
    exact hiff.mpr ⟨ai, hai, heq⟩ hunmk
  have hnana_lt_nv : (scrl[fkhNana]?.getD 0#32).toNat < (scr0[fkhNv]?.getD 0#32).toNat :=
    anaCl_nana_lt_nv hinv.keep hmv_eq rfl hnv_le hfit hanal hv_lt hunmk
  have hfl_mono : ∀ u < (scr0[fkhNv]?.getD 0#32).toNat,
      (scrl[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scr'[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 := fun u hu hmk => by
    by_cases heq : u = l.toNat / 2
    · subst heq; exact hfl_eq
    · rw [hfl_ne u (Nat.lt_of_lt_of_le hu hnv_le) heq]; exact hmk
  have hnkl_ge1 : 1 ≤ (scr'[fkhNkl]?.getD 0#32).toNat := by
    have h1 := hanal.2.2.2.2.2.2.2.1
    split at hbranch
    · rw [hbranch.2.1]; exact h1
    · rcases hbranch.2 with ⟨_, h2, _, _⟩ | ⟨_, h2⟩ <;>
        (rw [h2]; exact Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨?_, ?_, ?_, fun v hv hmk => hfl_mono v hv (hmonol v hv hmk), fun k hk hne => ?_⟩
  · refine ⟨hcl', hu', hw', htr', by rw [hlvl']; exact hana.2.2.2.2.1,
      by rw [hte']; exact hana.2.2.2.2.2.1,
      by rw [hnana', hnv']; exact hnana_lt_nv, hnkl_ge1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ai hai; rw [hnana'] at hai; rw [hmv', hmv_eq, hnv']
      by_cases hlt : ai < (scrl[fkhNana]?.getD 0#32).toNat
      · rw [hoana_lt ai hlt]
        have h0 := hanal.2.2.2.2.2.2.2.2.1 ai hlt; rwa [hmv_l, hmv_eq, hnv_l] at h0
      · have haieq : ai = (scrl[fkhNana]?.getD 0#32).toNat := n_eq_of_lt_succ hai hlt
        subst haieq; rw [hoana_eq]; exact hv_lt
    · intro a b hab hb; rw [hnana'] at hb; rw [hmv', hmv_eq]
      by_cases hblt : b < (scrl[fkhNana]?.getD 0#32).toNat
      · rw [hoana_lt a (Nat.lt_trans hab hblt), hoana_lt b hblt]
        have h0 := hanal.2.2.2.2.2.2.2.2.2.1 a b hab hblt; rwa [hmv_l, hmv_eq] at h0
      · have hbeq : b = (scrl[fkhNana]?.getD 0#32).toNat := n_eq_of_lt_succ hb hblt
        subst hbeq; rw [hoana_lt a hab]
        intro heq
        have hget := congrArg BitVec.toNat heq
        rw [hoana_eq] at hget; exact hnot_in_ana a hab hget
    · intro u hu; rw [hnv'] at hu; rw [hmv', hmv_eq, hnana']
      by_cases hueq : u = l.toNat / 2
      · subst hueq
        exact ⟨fun _ => ⟨(scrl[fkhNana]?.getD 0#32).toNat, Nat.lt_succ_self _, hoana_eq⟩,
          fun _ => hfl_eq⟩
      · rw [hfl_ne u (Nat.lt_of_lt_of_le hu hnv_le) hueq]
        have h0 := hanal.2.2.2.2.2.2.2.2.2.2.1 u (by rw [hnv_l]; exact hu)
        rw [hmv_l, hmv_eq] at h0
        refine h0.trans
          ⟨fun h => by
            rcases h with ⟨ai, hai, haieq⟩
            exact ⟨ai, Nat.lt_succ_of_lt hai, by rw [hoana_lt ai hai]; exact haieq⟩,
          fun h => by
            rcases h with ⟨ai, hai, haieq⟩
            by_cases hlt : ai < (scrl[fkhNana]?.getD 0#32).toNat
            · exact ⟨ai, hlt, by rw [← hoana_lt ai hlt]; exact haieq⟩
            · have haieq2 : ai = (scrl[fkhNana]?.getD 0#32).toNat := n_eq_of_lt_succ hai hlt
              subst haieq2; rw [hoana_eq] at haieq; exact absurd haieq.symm hueq⟩
    · intro hnres_le r hr; rw [hmv', hmv_eq, hnres'] at hnres_le; rw [hnres'] at hr
      rw [hmv', hmv_eq, hnc', hores' r (Nat.lt_of_lt_of_le hr hnres_le)]
      have h0 := hanal.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hmv_l, hmv_eq]; exact hnres_le) r hr
      rwa [hmv_l, hmv_eq, hnc_l] at h0
    · intro hnkl_le; rw [hmv', hmv_eq] at hnkl_le
      by_cases hveq : (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat = (scr0[fkhLvl]?.getD 0#32).toNat
      · simp only [hveq, ite_true] at hbranch
        rw [hbranch.2.1] at hnkl_le
        have hnkl_le_l : (scrl[fkhNkl]?.getD 0#32).toNat ≤ (scrl[fkhMaxV]?.getD 0#32).toNat := by
          rw [hmv_l, hmv_eq]; exact hnkl_le
        have h0 := hanal.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl_le_l
        rw [hmv_l, hmv_eq, hnv_l, hlvl_l, hte_l] at h0
        refine ⟨fun k hk1 hk2 => ?_, fun u hu hfl hlvl_u l' hl' hval' => ?_⟩
        · rw [hbranch.2.1] at hk2
          rw [hmv', hmv_eq, hnv', hlvl', hte', hbranch.2.2 k (Nat.lt_of_lt_of_le hk2 hnkl_le)]
          obtain ⟨hl1, hl2, j, hj, hjeq⟩ := h0.1 k hk1 hk2
          exact ⟨hl1, by rwa [hpr_vl (n_div2_lt hl1)], j, hj, by rwa [hpr_tr hj]⟩
        · rw [hnv'] at hu; rw [hmv', hmv_eq] at hfl; rw [hlvl', hpr_vl hu] at hlvl_u
          have hne_u : u ≠ l.toNat / 2 := fun heq => by subst heq; exact Nat.ne_of_lt hlvl_u hveq
          rw [hfl_ne u (Nat.lt_of_lt_of_le hu hnv_le) hne_u] at hfl
          rw [hmv', hmv_eq, hpr_reg 9 2
            (Nat.lt_of_lt_of_le (n_lt_mul2_of_div2_lt (hl'.symm ▸ hu)) (n_mul2_le hnv_le)) rfl]
            at hval'
          obtain ⟨k, hk1, hk2, hkeq⟩ := h0.2 u hu hfl hlvl_u l' hl' hval'
          exact ⟨k, hk1, by rw [hbranch.2.1]; exact hk2,
            by rw [hmv', hmv_eq, hbranch.2.2 k (Nat.lt_of_lt_of_le hk2 hnkl_le)]; exact hkeq⟩
      · simp only [hveq, ite_false] at hbranch
        rcases hbranch.2 with ⟨hnkl_lt, hnkl', hokl_lt, hokl_eq⟩ | ⟨_, hnkl'⟩
        · have hnkl_le_l : (scrl[fkhNkl]?.getD 0#32).toNat ≤ (scrl[fkhMaxV]?.getD 0#32).toNat := by
            rw [hmv_l, hmv_eq]; exact Nat.le_of_lt hnkl_lt
          have h0 := hanal.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl_le_l
          rw [hmv_l, hmv_eq, hnv_l, hlvl_l, hte_l] at h0
          have hj0_te : j0 < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
            Nat.lt_of_lt_of_le hj0_idx hana.2.2.2.2.2.1
          refine ⟨fun k hk1 hk2 => ?_, fun u hu hfl hlvl_u l' hl' hval' => ?_⟩
          · rw [hnkl'] at hk2; rw [hmv', hmv_eq, hnv', hlvl', hte']
            by_cases hk_old : k < (scrl[fkhNkl]?.getD 0#32).toNat
            · rw [hokl_lt k hk_old]
              obtain ⟨hl1, hl2, j, hj, hjeq⟩ := h0.1 k hk1 hk_old
              exact ⟨hl1, by rwa [hpr_vl (n_div2_lt hl1)], j, hj, by rwa [hpr_tr hj]⟩
            · have hkeq : k = (scrl[fkhNkl]?.getD 0#32).toNat := n_eq_of_lt_succ hk2 hk_old
              subst hkeq; rw [hokl_eq]
              exact ⟨hl_lt, by rw [hpr_vl hv_lt]; exact Nat.lt_of_le_of_ne hvl_le hveq,
                j0, hj0_te, by rw [hpr_tr hj0_te]; exact hj0_eq⟩
          · rw [hnv'] at hu; rw [hmv', hmv_eq] at hfl; rw [hlvl', hpr_vl hu] at hlvl_u
            rw [hmv', hmv_eq, hpr_reg 9 2
              (Nat.lt_of_lt_of_le (n_lt_mul2_of_div2_lt (hl'.symm ▸ hu)) (n_mul2_le hnv_le)) rfl]
              at hval'
            by_cases hueq : u = l.toNat / 2
            · subst hueq
              have hl'_eq : l' = l.toNat := by
                rcases n_eq_or_xor1 hl' with rfl | rfl
                · rfl
                · rw [hval1] at hval'; exact absurd hval' (by decide)
              exact ⟨(scrl[fkhNkl]?.getD 0#32).toNat, hanal.2.2.2.2.2.2.2.1,
                by rw [hnkl']; exact Nat.lt_succ_self _, by rw [hmv', hmv_eq, hokl_eq, hl'_eq]⟩
            · rw [hfl_ne u (Nat.lt_of_lt_of_le hu hnv_le) hueq] at hfl
              obtain ⟨k, hk1, hk2, hkeq⟩ := h0.2 u hu hfl hlvl_u l' hl' hval'
              exact ⟨k, hk1, by rw [hnkl']; exact Nat.lt_succ_of_lt hk2,
                by rw [hmv', hmv_eq, hokl_lt k hk2]; exact hkeq⟩
        · exact absurd hnkl_le (Nat.not_le.mpr (hnkl' ▸ Nat.lt_succ_self _))
    · have hopen_l := hanal.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hmv_l, hmv_eq, hlvl_l] at hopen_l
      rw [hmv', hmv_eq, hlvl']
      have hj0_te : j0 < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
        Nat.lt_of_lt_of_le hj0_idx hana.2.2.2.2.2.1
      by_cases hveq : (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat = (scr0[fkhLvl]?.getD 0#32).toNat
      · simp only [hveq, ite_true] at hbranch
        rw [hbranch.1, hopen_l]
        refine (filter_range_flip_one hj0_idx ?_ ?_ fun j' hj' hne => ?_).symm
        · dsimp only; rw [hj0_eq, fa1_nat_xor1_div2, hunmk]; simp
        · dsimp only
          rw [hpr_tr hj0_te, hj0_eq, fa1_nat_xor1_div2, hpr_vl hv_lt]
          exact decide_eq_true ⟨hveq, hfl_eq⟩
        · dsimp only
          have hj'_te : j' < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
            Nat.lt_of_lt_of_le hj' hana.2.2.2.2.2.1
          have hlj' := (hanal.2.2.2.1.2.2.2.2.2.1 j' (by rw [hte_l]; exact hj'_te)).1
          rw [hmv_l, hmv_eq, hnv_l] at hlj'
          have hdiv_ne : (scrl[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2 ≠ l.toNat / 2 :=
            fun heq => hne (hj0_uniq j' hj' heq)
          have hvj' := Nat.lt_of_lt_of_le (n_div2_lt hlj') hnv_le
          rw [hpr_tr hj'_te, hpr_reg0 hvj', hfl_ne _ hvj' hdiv_ne]
      · simp only [hveq, ite_false] at hbranch
        rw [hbranch.1, hopen_l]
        refine filter_range_eq_of_eq fun j' hj' => ?_
        dsimp only
        have hj'_te : j' < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
          Nat.lt_of_lt_of_le hj' hana.2.2.2.2.2.1
        have hlj' := (hanal.2.2.2.1.2.2.2.2.2.1 j' (by rw [hte_l]; exact hj'_te)).1
        rw [hmv_l, hmv_eq, hnv_l] at hlj'
        have hvj' := Nat.lt_of_lt_of_le (n_div2_lt hlj') hnv_le
        rw [hpr_tr hj'_te, hpr_reg0 hvj']
        by_cases hdiv_eq : (scrl[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2 = l.toNat / 2
        · rw [hdiv_eq]; simp [hveq]
        · rw [hfl_ne _ hvj' hdiv_eq]
  · intro hnres_le; rw [hnres'] at hnres_le ⊢
    obtain ⟨h1, h2, h3⟩ := hresl hnres_le
    refine ⟨h1, fun r hr => (hores' r (Nat.lt_of_lt_of_le (Nat.lt_trans hr h1) hnres_le)).trans
        (h2 r hr), ?_⟩
    rw [hores' _ (Nat.lt_of_lt_of_le h1 hnres_le)]; exact h3
  · intro hnkl_le
    split at hbranch
    · rw [hbranch.2.1] at hnkl_le ⊢
      obtain ⟨h1, h2⟩ := hkll hnkl_le
      exact ⟨h1, fun k hk1 hk2 =>
        (hbranch.2.2 k (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk2 h1) hnkl_le)).trans
          (h2 k hk1 hk2)⟩
    · rcases hbranch.2 with ⟨hnkl_lt, hnkl', hokl_lt, _⟩ | ⟨_, hnkl'⟩
      · obtain ⟨h1, h2⟩ := hkll (Nat.le_of_lt hnkl_lt)
        exact ⟨hnkl' ▸ Nat.le_succ_of_le h1, fun k hk1 hk2 =>
          (hokl_lt k (Nat.lt_of_lt_of_le hk2 h1)).trans (h2 k hk1 hk2)⟩
      · exact absurd hnkl_le (Nat.not_le.mpr (hnkl' ▸ Nat.lt_succ_self _))
  · by_cases hki : k < i
    · have hv_k := n_div2_lt ((hana.1.2.2.1 cid.toNat hcid).2.1 k (Nat.lt_trans hki hi_lt))
      exact hfl_mono _ hv_k (hcovl k hki hne)
    · have hkeq : k = i := n_eq_of_lt_succ hk hki
      subst hkeq; rw [← hl_eq]; exact hfl_eq

/-! ## 3. Main WP Proof (`kissat_def_kitten_analyze_clause_wp`) -/

private c0_subexpr_slice! anaClPrologueSub from kissat_def_kitten_analyze_clause_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem anaCl_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {cid : BitVec 32} {h : FullHdr}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont []}
    (hok : FidK6BufOk scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hnoop : ((scr[fkhNc]?.getD 0#32).toNat ≤ cid.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat) → Q () m)
    (hCont : ∀ (mv nv clvl off sz : BitVec 32),
      4214 < scr.length →
      scr[fkhMaxV]?.getD 0#32 = mv →
      scr[fkhNv]?.getD 0#32 = nv →
      clvl = scr[fkhLvl]?.getD 0#32 →
      256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat →
      sz.toNat ≤ 65535 →
      off.toNat + sz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat →
      4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length →
      dk6Sz scr cid.toNat = sz.toNat →
      dk6Off scr cid.toNat = off.toNat →
      wp Γ Q X (cont h.scratch_buf mv nv (mv <<< 1)
        (4224 + 6 * mv) (4224 + 7 * mv) (4224 + 8 * mv)
        (4224 + 43 * mv) (4224 + 47 * mv) clvl off sz) m) :
    wp Γ Q X (anaClPrologueSub hp cid cont) m := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; have hnc_le := fidK6BufOk_nc_le hok
  have h4214 : 4214 < scr.length := k_hdr_lt hfit rfl
  have h4193 : 4193 < scr.length := k_hdr_lt hfit rfl
  have h4192 : 4192 < scr.length := k_hdr_lt hfit rfl
  have h4207 : 4207 < scr.length := k_hdr_lt hfit rfl
  have h4195 : 4195 < scr.length := k_hdr_lt hfit rfl
  generalize hmv_def : scr[4214]'h4214 = mv
  generalize hnc_def : scr[4193]'h4193 = nc
  generalize hnv_def : scr[4192]'h4192 = nv
  generalize hac_def : scr[4207]'h4207 = acap
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := (scr_getElem_getD h4214).symm.trans hmv_def
  have hnc_eq : scr[fkhNc]?.getD 0#32 = nc := (scr_getElem_getD h4193).symm.trans hnc_def
  have hnv_eq : scr[fkhNv]?.getD 0#32 = nv := (scr_getElem_getD h4192).symm.trans hnv_def
  have hac_eq : scr[fkhAcap]?.getD 0#32 = acap := (scr_getElem_getD h4207).symm.trans hac_def
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le; rw [hnc_eq] at hnc_le
  have hret_noop : (nc.toNat ≤ cid.toNat ∨ mv.toNat < nv.toNat) → Q () m := by
    rw [← hnc_eq, ← hmv_eq, ← hnv_eq]; exact hnoop
  unfold anaClPrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h1 : (scr[16772 / 4]).toNat ≤ cid.toNat := by assumption
        change (scr[4193]'h4193).toNat ≤ cid.toNat at h1
        rw [hnc_def] at h1
        exact hret_noop (Or.inl h1)
    · ftactic =>
        have h1 : (scr[16856 / 4]).toNat < (scr[16768 / 4]).toNat := by assumption
        change (scr[4214]'h4214).toNat < (scr[4192]'h4192).toNat at h1
        rw [hmv_def, hnv_def] at h1
        exact hret_noop (Or.inr h1)
    · ftactic =>
        have hcid_lt : cid.toNat < nc.toNat := by
          have hnot : ¬ (scr[16772 / 4]).toNat ≤ cid.toNat := by assumption
          change ¬ (scr[4193]'h4193).toNat ≤ cid.toNat at hnot
          rw [hnc_def] at hnot; exact Nat.lt_of_not_le hnot
        have hcl_buf := hok.2.2.2.2.2.2 cid.toNat (by rw [hnc_eq]; exact hcid_lt)
        dsimp only at hcl_buf; rw [hmv_eq, hac_eq] at hcl_buf
        have hi29 := scr_reg_lt_ac 29 4 (Nat.lt_of_lt_of_le hcid_lt hnc_le) hfit
        have hi33 := scr_reg_lt_ac 33 4 (Nat.lt_of_lt_of_le hcid_lt hnc_le) hfit
        rw [← scr_getElem_getD hi29, ← scr_getElem_getD hi33] at hcl_buf
        have hgt : (scr[4207]'h4207).toNat <
            ((scr[4224 + 29 * (scr[4214]'h4214).toNat + cid.toNat]'(by
              simpa only [hmv_def] using hi29)).toNat +
            (scr[4224 + 33 * (scr[4214]'h4214).toNat + cid.toNat]'(by
              simpa only [hmv_def] using hi33) &&& 65535#32).toNat) % 2 ^ 32 := by assumption
        have hgt' : acap.toNat < ((scr[4224 + 29 * mv.toNat + cid.toNat]'hi29).toNat +
            (scr[4224 + 33 * mv.toNat + cid.toNat]'hi33 &&& 65535#32).toNat) % 2 ^ 32 := by
          simpa only [hmv_def, hac_def] using hgt
        exact absurd hgt' (Nat.not_lt.mpr (Nat.le_trans (Nat.mod_le _ _) hcl_buf.1))
    · ftactic =>
        have hcid_lt : cid.toNat < nc.toNat := by
          have hnot : ¬ (scr[16772 / 4]).toNat ≤ cid.toNat := by assumption
          change ¬ (scr[4193]'h4193).toNat ≤ cid.toNat at hnot
          rw [hnc_def] at hnot; exact Nat.lt_of_not_le hnot
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ (scr[16856 / 4]).toNat < (scr[16768 / 4]).toNat := by assumption
          change ¬ (scr[4214]'h4214).toNat < (scr[4192]'h4192).toNat at hnot
          rw [hmv_def, hnv_def] at hnot; exact Nat.le_of_not_lt hnot
        have hcid4 : cid.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hcid_lt hnc_le
        have hi29 := scr_reg_lt_ac 29 4 hcid4 hfit
        have hi33 := scr_reg_lt_ac 33 4 hcid4 hfit
        let clvl := scr[4195]'h4195
        let off := scr[4224 + 29 * mv.toNat + cid.toNat]'hi29
        let sz : BitVec 32 := (scr[4224 + 33 * mv.toNat + cid.toNat]'hi33) &&& 65535
        have hsz_le : sz.toNat ≤ 65535 := scr_bv32_and_ffff_le _
        have hcl_buf := hok.2.2.2.2.2.2 cid.toNat (by rw [hnc_eq]; exact hcid_lt)
        dsimp only at hcl_buf; rw [hmv_eq] at hcl_buf
        have hoff_gd : scr[4224 + 29 * mv.toNat + cid.toNat]?.getD 0#32 = off :=
          scr_getElem_getD hi29 |>.symm
        have hcm_gd : scr[4224 + 33 * mv.toNat + cid.toNat]?.getD 0#32 =
            scr[4224 + 33 * mv.toNat + cid.toNat]'hi33 := scr_getElem_getD hi33 |>.symm
        rw [hoff_gd, hcm_gd] at hcl_buf
        have hos_le : off.toNat + sz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat := hcl_buf.1
        have hsz_dk : dk6Sz scr cid.toNat = sz.toNat := by
          dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hcm_gd]; rfl
        have hoff_dk : dk6Off scr cid.toNat = off.toNat := by
          dsimp only [dk6Off]; rw [hmv_eq, hoff_gd]
        dsimp only
        have hc := hCont mv nv clvl off sz h4214 hmv_eq hnv_eq (scr_getElem_getD h4195)
          hmv_lo hmv_hi hnv_le hsz_le hos_le hfit hsz_dk hoff_dk
        dsimp only [clvl, off, sz] at hc
        simpa only [hmv_def, hnv_def] using hc

/-- FrameCalc WP soundness proof of `kissat_def_kitten_analyze_clause` against
`defKittenAnalyzeClauseSpec`. -/
public theorem kissat_def_kitten_analyze_clause_wp (Γ : Env) :
    ∀ a m Q X, defKittenAnalyzeClauseSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_body a m Q X := by
  rintro ⟨hp, cid, skip_v, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hlt30 := fidK6BufOk_len_lt hok
  have hnoop : ((scr[fkhNc]?.getD 0#32).toNat ≤ cid.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat) → Q () m := fun hbad =>
    hQ scr m rfl (fun _ _ _ _ _ _ _ _ => rfl) (fun _ hana hcid _ => by
      rcases hbad with h1 | h2
      · exact absurd hcid (Nat.not_lt.mpr h1)
      · exact absurd hana.1.1 (Nat.not_le.mpr h2)) hm
  unfold Func.wp
  rw [anaClPrologueSub_eq]
  refine anaCl_prologue_wp hok hm hnoop ?_
  intro mv nv clvl off sz h4214 hmv_eq hnv_eq hcl_eq _ hmv_hi hnv_le hsz_le hos_le hfit
    hsz_dk hoff_dk
  exact (by
        refine wp_join0 (fun m1 => ∃ scr1, AnaClLoopInv scr mv cid skip_v 0 scr1 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
          (fun _ m1 h1 => ?_) (fun J1 hJ1 => ?_)
        · rcases h1 with ⟨scr1, hinv1, hm1⟩
          rw [Blocks.get_here]
          refine wp_loop_group (ts := [i32])
            (fun rem p ml => ∃ scrl, p.1.toNat ≤ sz.toNat ∧ rem = sz.toNat - p.1.toNat ∧
              AnaClLoopInv scr mv cid skip_v p.1.toNat scrl ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml)
            ?_ (fun Li hLi => head_wp_jump rfl rfl (hLi sz.toNat (0#32, ()) m1
              ⟨scr1, Nat.zero_le _, by simp, hinv1, hm1⟩))
          rintro Li rem ⟨i, ⟨⟩⟩ ml hLi ⟨scrl, hi_le, hrem, hinvl, hml⟩
          subst hrem; rw [Blocks.get_here]
          have hll : scrl.length = scr.length := hinvl.keep.len
          refine scr_jnz_ult (fun hi_lt => ?_) (fun hi_ge => head_wp_ret rfl ?_)
          · change i.toNat < sz.toNat at hi_lt
            have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
              scr_bv32_add1 (n_add1_lt_u32 (Nat.lt_of_lt_of_le hi_lt hsz_le) rfl)
            have hoi_lt : off.toNat + i.toNat < (scr[fkhAcap]?.getD 0#32).toNat :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hos_le
            have hi_ar : 4224 + 47 * mv.toNat + off.toNat + i.toNat < scrl.length :=
              hll ▸ scr_ar2_lt hoi_lt hfit
            refine scr_add2_load_wp (scr_off_k_add2 (mv := mv) (a := off) (b := i) 47
              (Nat.lt_trans (hll ▸ hi_ar) (Nat.lt_trans hlt30 (by decide)))) hi_ar hml ?_
            refine head_wp_lshr_imm rfl rfl ?_
            let l := scrl[4224 + 47 * mv.toNat + off.toNat + i.toNat]'hi_ar
            let v := l >>> (1 : Nat)
            have hv_n : v.toNat = l.toNat / 2 := scr_bv32_lshr1_nat l
            have hl_dk : l.toNat = dk6Lit scr cid.toNat i.toNat := by
              have h1 := anaClKeep_ar hinvl.keep hoi_lt hfit
              rw [← Nat.add_assoc] at h1
              dsimp only [dk6Lit]
              rw [hmv_eq, hoff_dk, ← h1, List.getElem?_eq_getElem hi_ar, Option.getD_some]
            refine wp_join0 (fun mj => ∃ scrj, AnaClLoopInv scr mv cid skip_v (i.toNat + 1) scrj ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj)
              (fun _ mj hj => by
                rcases hj with ⟨scrj, hinvj, hmj⟩
                rw [Blocks.get_here]
                refine head_wp_add rfl rfl ?_
                exact head_wp_jump rfl rfl (hLi (sz.toNat - (i + 1#32).toNat) (i + 1#32, ()) mj
                  (by rw [hi1]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
                  ⟨scrj, by rw [hi1]; exact hi_lt, rfl, by rw [hi1]; exact hinvj, hmj⟩))
              (fun Jstep hJstep => ?_)
            refine scr_jnz_ult (fun hv_lt => ?_)
              (fun hv_ge => head_wp_jump rfl rfl (hJstep ml ⟨scrl,
              anaCl_step_skip hok hmv_eq (hsz_dk ▸ hi_lt) hinvl (fun hcl hcid' => by
                change nv.toNat ≤ v.toNat at hv_ge
                have hl2 := (hcl.2.2.1 cid.toNat hcid').2.1 i.toNat (hsz_dk ▸ hi_lt)
                rw [hnv_eq, ← hl_dk] at hl2
                exact absurd (hv_n ▸ n_div2_lt hl2) (Nat.not_lt.mpr hv_ge)), hml⟩))
            refine scr_jnz_ne (fun hv_ne => ?_) (fun hv_eq => head_wp_jump rfl rfl (hJstep ml ⟨scrl,
              anaCl_step_skip hok hmv_eq (hsz_dk ▸ hi_lt) hinvl (fun _ _ =>
                Or.inl (by change v = skip_v at hv_eq; rw [← hl_dk, ← hv_n, hv_eq])), hml⟩))
            change v.toNat < nv.toNat at hv_lt; change v ≠ skip_v at hv_ne
            have hv_mv : v.toNat < mv.toNat := Nat.lt_of_lt_of_le hv_lt hnv_le
            have hv_ne_nat : l.toNat / 2 ≠ skip_v.toNat :=
              fun h => hv_ne (BitVec.eq_of_toNat_eq (hv_n.trans h))
            have hi_fl := k_reg_lt_len 6 1 (n_mul1 hv_mv) (hll ▸ hfit) rfl
            refine scr_off_load_wp (scr_off_k_add_lt 6 hi_fl (hll ▸ hlt30)) hi_fl hml ?_
            refine scr_jnz_and_eq0 (fun hunmk => ?_)
              (fun hmk => head_wp_jump rfl rfl (hJstep ml ⟨scrl,
                anaCl_step_skip hok hmv_eq (hsz_dk ▸ hi_lt) hinvl (fun _ _ => Or.inr (by
                  rw [← hl_dk, ← hv_n, List.getElem?_eq_getElem hi_fl, Option.getD_some]
                  exact hmk)), hml⟩))
            have hunmk' : (scrl[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) = 0#32 := by
              rw [← hv_n, List.getElem?_eq_getElem hi_fl, Option.getD_some]; exact hunmk
            refine head_wp_add rfl rfl <| scr_ptr_wp (scr_off_k_add_lt 6 hi_fl (hll ▸ hlt30)) <|
              scr_off_load_wp (scr_off_k_add_lt 6 hi_fl (hll ▸ hlt30)) hi_fl hml <|
              head_wp_or rfl rfl <| scr_store_at_wp hi_fl hml fun m_f hm_f => ?_
            let scrl1 := scrl.set (4224 + 6 * mv.toNat + v.toNat)
              ((scrl[4224 + 6 * mv.toNat + v.toNat]'hi_fl) ||| 2#32)
            have hl1 : scrl1.length = scr.length := by rw [List.length_set, hll]
            have hk_f : AnaClKeep scr mv.toNat scrl1 :=
              anaClKeep_set_reg 6 1 hinvl.keep (n_mul1 hv_mv) rfl
            refine wp_join0 (fun ma => ∃ scra, AnaClKeep scr mv.toNat scra ∧
                scra[fkhNres]? = scrl[fkhNres]? ∧ scra[fkhOpen]? = scrl[fkhOpen]? ∧
                scra[fkhNkl]? = scrl[fkhNkl]? ∧
                (∀ r < 2 * mv.toNat,
                  scra[4224 + 43 * mv.toNat + r]? = scrl[4224 + 43 * mv.toNat + r]?) ∧
                (∀ k < mv.toNat, scra[4224 + 8 * mv.toNat + k]? = scrl[4224 + 8 * mv.toNat + k]?) ∧
                (∀ u < mv.toNat, u ≠ l.toNat / 2 →
                  scra[4224 + 6 * mv.toNat + u]? = scrl[4224 + 6 * mv.toNat + u]?) ∧
                (scra[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
                (∀ idx, DefK6AnaInv scr idx → cid.toNat < (scr[fkhNc]?.getD 0#32).toNat →
                  (∀ k < dk6Sz scr cid.toNat, dk6Lit scr cid.toNat k / 2 ≠ skip_v.toNat →
                    ∃ j < idx, (scr[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
                      dk6Lit scr cid.toNat k ^^^ 1) →
                  (scra[fkhNana]?.getD 0#32).toNat = (scrl[fkhNana]?.getD 0#32).toNat + 1 ∧
                  (∀ ai < (scrl[fkhNana]?.getD 0#32).toNat,
                    scra[4224 + 7 * mv.toNat + ai]? = scrl[4224 + 7 * mv.toNat + ai]?) ∧
                  (scra[4224 + 7 * mv.toNat + (scrl[fkhNana]?.getD 0#32).toNat]?.getD 0#32).toNat =
                    l.toNat / 2) ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
              (fun _ ma ha => ?_)
              (fun Ja hJa => ?_)
            · rcases ha with ⟨scra, hka, hnresa, hopena, hnkla, horesa, hokla,
                hfl_nea, hfl_eqa, hanaa, hma⟩
              rw [Blocks.get_here]
              have hla : scra.length = scr.length := hka.len
              have hi_vlvl : 4224 + v.toNat < scra.length := k_reg0_lt_len hv_mv (hla ▸ hfit)
              refine scr_off_load_wp (scr_off0_add (x := v)
                (Nat.lt_of_lt_of_le hv_mv (Nat.le_trans hmv_hi (by decide)))) hi_vlvl hma ?_
              let vlvl := scra[4224 + v.toNat]'hi_vlvl
              have hvl_eq : vlvl = scrl[4224 + l.toNat / 2]?.getD 0#32 := by
                have h1 := anaClKeep_reg0 hka hv_mv hfit
                have h2 := anaClKeep_reg0 hinvl.keep hv_mv hfit
                rw [← hv_n, h2, ← h1, List.getElem?_eq_getElem hi_vlvl, Option.getD_some]
              refine wp_join0 (fun mj => ∃ scrj, AnaClLoopInv scr mv cid skip_v (i.toNat + 1) scrj ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj)
                (fun _ mj h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJstep mj h))
                fun Jif1 hJif1 => ?_
              refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
                (fun hvl_eq_c => ?_) (fun hvl_ne_c => ?_)
              · have hvl_eq_c : vlvl = clvl := beq_iff_eq.mp hvl_eq_c
                have hi_op : fkhOpen < scra.length := k_hdr_lt (hla ▸ hfit) rfl
                refine scr_imm_ptr_wp (n := fkhOpen) rfl <|
                  scr_imm_load_wp (n := fkhOpen) rfl hi_op hma <|
                  head_wp_add rfl rfl <| scr_store_at_wp hi_op hma fun m2 hm2 => ?_
                refine head_wp_jump rfl rfl (hJif1 m2 ⟨_, ?_, hm2⟩)
                refine anaCl_step_mark_commit hok hmv_eq (hsz_dk ▸ hi_lt) hl_dk hv_ne_nat hunmk'
                  hinvl (anaClKeep_set hka (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                  fun idx hana hcid' hcov => ?_
                obtain ⟨hnana', hoana_lt, hoana_eq⟩ := hanaa idx hana hcid' hcov
                have hanal := (hinvl.sem idx hana hcid' hcov).1
                have hop_le := anaCl_open_le hinvl.keep hmv_eq hmv_hi h4214 hanal hi_op hopena
                have hop1 : ((scra[fkhOpen]'hi_op) + 1#32).toNat =
                    (scrl[fkhOpen]?.getD 0#32).toNat + 1 := by
                  rw [scr_bv32_add1 (n_add1_u32 hop_le rfl),
                    ← Option.getD_some (a := scra[fkhOpen]'hi_op) (b := 0#32),
                    ← List.getElem?_eq_getElem hi_op, hopena]
                have hveq_n :
                    (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat = (scr[fkhLvl]?.getD 0#32).toNat :=
                  by rw [← hvl_eq, hvl_eq_c, hcl_eq]
                refine ⟨by rw [List.getElem?_set_ne (by decide)]; exact hnresa,
                  fun r hr => by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact horesa r hr,
                  by rw [List.getElem?_set_ne (by decide)]; exact hnana',
                  fun ai hai => by
                    rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hoana_lt ai hai,
                  by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hoana_eq,
                  fun u hu hne => by
                    rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hfl_nea u hu hne,
                  by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hfl_eqa, ?_⟩
                simp only [hveq_n, ite_true]
                exact ⟨by
                    rw [List.getElem?_set_self hi_op, Option.getD_some]
                    dsimp only [Arg.val]; exact hop1,
                  by rw [List.getElem?_set_ne (by decide)]; exact hnkla,
                  fun k hk => by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hokla k hk⟩
              · have hvl_ne_c : vlvl ≠ clvl := beq_eq_false_iff_ne.mp hvl_ne_c
                have hvne_n :
                    (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat ≠ (scr[fkhLvl]?.getD 0#32).toNat :=
                  fun h => hvl_ne_c (BitVec.eq_of_toNat_eq (by rw [hvl_eq, hcl_eq]; exact h))
                have hi_nkl : fkhNkl < scra.length := k_hdr_lt (hla ▸ hfit) rfl
                refine wp_join0
                  (fun mj => ∃ scrj, AnaClLoopInv scr mv cid skip_v (i.toNat + 1) scrj ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj)
                  (fun _ mj h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJif1 mj h))
                  fun Jif2 hJif2 => ?_
                refine scr_imm_load_wp (n := fkhNkl) rfl hi_nkl hma ?_
                refine scr_jnz_ult (fun hnkl_lt => ?_) (fun hnkl_ge => ?_)
                · let nkl := scra[fkhNkl]'hi_nkl
                  change nkl.toNat < mv.toNat at hnkl_lt
                  have hnkl_gd : nkl = scrl[fkhNkl]?.getD 0#32 := by
                    rw [← hnkla, List.getElem?_eq_getElem hi_nkl, Option.getD_some]
                  have hi_kl := k_reg_lt_len 8 1 (n_mul1 hnkl_lt) (hla ▸ hfit) rfl
                  refine scr_imm_load_wp (n := fkhNkl) rfl hi_nkl hma <|
                    scr_off_store_wp (scr_off_k_add_lt 8 hi_kl (hla ▸ hlt30)) hi_kl hma
                      fun m2 hm2 => ?_
                  have hi_nkl2 :
                      fkhNkl < (scra.set (4224 + 8 * mv.toNat + nkl.toNat) l).length := by
                    rw [List.length_set]; exact hi_nkl
                  refine scr_imm_ptr_wp (n := fkhNkl) rfl <|
                    scr_imm_load_wp (n := fkhNkl) rfl hi_nkl2 hm2 <|
                    head_wp_add rfl rfl <| scr_store_at_wp hi_nkl2 hm2 fun m3 hm3 => ?_
                  refine head_wp_jump rfl rfl (hJif2 m3 ⟨_, ?_, hm3⟩)
                  have hk3 : AnaClKeep scr mv.toNat
                      ((scra.set (4224 + 8 * mv.toNat + nkl.toNat) l).set fkhNkl
                        (((scra.set (4224 + 8 * mv.toNat + nkl.toNat) l)[fkhNkl]'hi_nkl2) +
                          1#32)) :=
                    anaClKeep_set (anaClKeep_set_reg 8 1 hka (n_mul1 hnkl_lt) rfl)
                      (Or.inr (Or.inl rfl))
                  have hget_nkl :
                      (scra.set (4224 + 8 * mv.toNat + nkl.toNat) l)[fkhNkl]'hi_nkl2 = nkl := by
                    rw [List.getElem_set_ne (k_hdr_ne_reg rfl).symm]
                  refine anaCl_step_mark_commit hok hmv_eq (hsz_dk ▸ hi_lt) hl_dk hv_ne_nat hunmk'
                    hinvl hk3 fun idx hana hcid' hcov => ?_
                  obtain ⟨hnana', hoana_lt, hoana_eq⟩ := hanaa idx hana hcid' hcov
                  have hanal := (hinvl.sem idx hana hcid' hcov).1
                  have hna_lt : (scrl[fkhNana]?.getD 0#32).toNat < mv.toNat :=
                    Nat.lt_of_lt_of_le (hnv_eq ▸ anaCl_nana_lt_nv hinvl.keep hmv_eq hnv_eq
                      hnv_le hfit hanal (hv_n ▸ hv_lt) hunmk') hnv_le
                  refine ⟨
                    by rw [List.getElem?_set_ne (by decide),
                         List.getElem?_set_ne (k_hdr_ne_reg rfl).symm]
                       exact hnresa,
                    fun r hr => by
                      rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                        List.getElem?_set_ne (k_reg_ne_lo 8 1 43 (n_mul1 hnkl_lt) rfl)]
                      exact horesa r hr,
                    by rw [List.getElem?_set_ne (by decide),
                         List.getElem?_set_ne (k_hdr_ne_reg rfl).symm]
                       exact hnana',
                    fun ai hai => by
                      rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                        List.getElem?_set_ne (k_reg_ne_hi 7 1 8 (n_mul1 (Nat.lt_trans hai hna_lt))
                          rfl)]
                      exact hoana_lt ai hai,
                    by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                         List.getElem?_set_ne (k_reg_ne_hi 7 1 8 (n_mul1 hna_lt) rfl)]
                       exact hoana_eq,
                    fun u hu hne => by
                      rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                        List.getElem?_set_ne (k_reg_ne_hi 6 1 8 (n_mul1 hu) rfl)]
                      exact hfl_nea u hu hne,
                    by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                         List.getElem?_set_ne (k_reg_ne_hi 6 1 8 (n_mul1 (hv_n ▸ hv_mv)) rfl)]
                       exact hfl_eqa, ?_⟩
                  simp only [hvne_n, ite_false]
                  refine ⟨
                    by rw [List.getElem?_set_ne (by decide),
                         List.getElem?_set_ne (k_hdr_ne_reg rfl).symm]
                       exact hopena,
                    Or.inl ⟨by rw [← hnkl_gd]; exact hnkl_lt, ?_, fun k hk => ?_, ?_⟩⟩
                  · rw [List.getElem?_set_self hi_nkl2, Option.getD_some, hget_nkl]
                    dsimp only [Arg.val]; change (nkl + 1#32).toNat = _
                    rw [scr_bv32_add1 (n_add1_lt_u32 (Nat.lt_of_lt_of_le hnkl_lt hmv_hi) rfl),
                      hnkl_gd]
                  · rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                      List.getElem?_set_ne (k_reg_same_ne (Nat.ne_of_gt (hnkl_gd ▸ hk)))]
                    exact hokla k (Nat.lt_trans (hnkl_gd ▸ hk) hnkl_lt)
                  · rw [List.getElem?_set_ne (k_hdr_ne_reg rfl), ← hnkl_gd,
                      List.getElem?_set_self hi_kl, Option.getD_some]
                · change mv.toNat ≤ (scra[fkhNkl]'hi_nkl).toNat at hnkl_ge
                  refine scr_imm_ptr_wp (n := fkhNkl) rfl <| head_wp_add rfl rfl <|
                    scr_store_at_wp hi_nkl hma fun m2 hm2 => ?_
                  refine head_wp_jump rfl rfl (hJif2 m2 ⟨_, ?_, hm2⟩)
                  refine anaCl_step_mark_commit hok hmv_eq (hsz_dk ▸ hi_lt) hl_dk hv_ne_nat hunmk'
                    hinvl (anaClKeep_set hka (Or.inr (Or.inl rfl)))
                    fun idx hana hcid' hcov => ?_
                  obtain ⟨hnana', hoana_lt, hoana_eq⟩ := hanaa idx hana hcid' hcov
                  have hnkl_gd : scra[fkhNkl]'hi_nkl = scrl[fkhNkl]?.getD 0#32 := by
                    rw [← hnkla, List.getElem?_eq_getElem hi_nkl, Option.getD_some]
                  refine ⟨by rw [List.getElem?_set_ne (by decide)]; exact hnresa,
                    fun r hr => by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact horesa r hr,
                    by rw [List.getElem?_set_ne (by decide)]; exact hnana',
                    fun ai hai => by
                      rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hoana_lt ai hai,
                    by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hoana_eq,
                    fun u hu hne => by
                      rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hfl_nea u hu hne,
                    by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl)]; exact hfl_eqa, ?_⟩
                  simp only [hvne_n, ite_false]
                  exact ⟨by rw [List.getElem?_set_ne (by decide)]; exact hopena,
                    Or.inr ⟨by rw [← hnkl_gd]; exact hnkl_ge,
                      by
                        rw [List.getElem?_set_self hi_nkl, Option.getD_some]
                        dsimp only [Arg.val]; change (mv + 1#32).toNat = _
                        rw [scr_bv32_add1 (n_add1_u32 hmv_hi rfl)]⟩⟩
            · have hi_nana : fkhNana < scrl1.length := k_hdr_lt (hl1 ▸ hfit) rfl
              refine scr_imm_load_wp (n := fkhNana) rfl hi_nana hm_f ?_
              have hnana_gd : scrl1[fkhNana]'hi_nana = scrl[fkhNana]?.getD 0#32 := by
                dsimp only [scrl1]
                rw [List.getElem_set_ne (k_hdr_ne_reg rfl).symm, scr_getElem_getD]
              have hfl_eq1 :
                  (scrl1[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
                dsimp only [scrl1]; rw [← hv_n, List.getElem?_set_self hi_fl, Option.getD_some,
                  or2_and2]; decide
              have hnres1 : scrl1[fkhNres]? = scrl[fkhNres]? :=
                List.getElem?_set_ne (k_hdr_ne_reg rfl).symm
              have hopen1 : scrl1[fkhOpen]? = scrl[fkhOpen]? :=
                List.getElem?_set_ne (k_hdr_ne_reg rfl).symm
              have hnkl1 : scrl1[fkhNkl]? = scrl[fkhNkl]? :=
                List.getElem?_set_ne (k_hdr_ne_reg rfl).symm
              have hores1 : ∀ r < 2 * mv.toNat,
                  scrl1[4224 + 43 * mv.toNat + r]? = scrl[4224 + 43 * mv.toNat + r]? :=
                fun _ _ => List.getElem?_set_ne (k_reg_ne_lo 6 1 43 (n_mul1 hv_mv) rfl)
              have hokl1 : ∀ k < mv.toNat,
                  scrl1[4224 + 8 * mv.toNat + k]? = scrl[4224 + 8 * mv.toNat + k]? :=
                fun _ _ => List.getElem?_set_ne (k_reg_ne_lo 6 1 8 (n_mul1 hv_mv) rfl)
              have hfl_ne1 : ∀ u < mv.toNat, u ≠ l.toNat / 2 →
                  scrl1[4224 + 6 * mv.toNat + u]? = scrl[4224 + 6 * mv.toNat + u]? :=
                fun _ _ hne => List.getElem?_set_ne (k_reg_same_ne (by rw [hv_n]; exact hne.symm))
              refine scr_jnz_ult (fun hnana_lt => ?_) (fun hnana_ge => ?_)
              · let na := scrl1[fkhNana]'hi_nana
                change na.toNat < mv.toNat at hnana_lt
                have hi_a := k_reg_lt_len 7 1 (n_mul1 hnana_lt) (hl1 ▸ hfit) rfl
                refine scr_imm_load_wp (n := fkhNana) rfl hi_nana hm_f <|
                  scr_off_store_wp (scr_off_k_add_lt 7 hi_a (hl1 ▸ hlt30)) hi_a hm_f
                    fun m2 hm2 => ?_
                have hi_nana2 :
                    fkhNana < (scrl1.set (4224 + 7 * mv.toNat + na.toNat) v).length := by
                  rw [List.length_set]; exact hi_nana
                refine scr_imm_ptr_wp (n := fkhNana) rfl <|
                  scr_imm_load_wp (n := fkhNana) rfl hi_nana2 hm2 <|
                  head_wp_add rfl rfl <| scr_store_at_wp hi_nana2 hm2 fun m3 hm3 => ?_
                refine head_wp_jump rfl rfl (hJa m3 ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm3⟩)
                · exact anaClKeep_set (anaClKeep_set_reg 7 1 hk_f (n_mul1 hnana_lt) rfl)
                    (Or.inl rfl)
                · rw [List.getElem?_set_ne (by decide),
                    List.getElem?_set_ne (k_hdr_ne_reg rfl).symm]; exact hnres1
                · rw [List.getElem?_set_ne (by decide),
                    List.getElem?_set_ne (k_hdr_ne_reg rfl).symm]; exact hopen1
                · rw [List.getElem?_set_ne (by decide),
                    List.getElem?_set_ne (k_hdr_ne_reg rfl).symm]; exact hnkl1
                · intro r hr
                  rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                    List.getElem?_set_ne (k_reg_ne_lo 7 1 43 (n_mul1 hnana_lt) rfl)]
                  exact hores1 r hr
                · intro k hk
                  rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                    List.getElem?_set_ne (k_reg_ne_lo 7 1 8 (n_mul1 hnana_lt) rfl)]
                  exact hokl1 k hk
                · intro u hu hne
                  rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                    List.getElem?_set_ne (k_reg_ne_hi 6 1 7 (n_mul1 hu) rfl)]
                  exact hfl_ne1 u hu hne
                · rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                    List.getElem?_set_ne (k_reg_ne_hi 6 1 7 (n_mul1 (hv_n ▸ hv_mv)) rfl)]
                  exact hfl_eq1
                · intro _ _ _ _
                  have hget_na :
                      (scrl1.set (4224 + 7 * mv.toNat + na.toNat) v)[fkhNana]'hi_nana2 = na := by
                    rw [List.getElem_set_ne (k_hdr_ne_reg rfl).symm]
                  refine ⟨by
                      rw [List.getElem?_set_self hi_nana2, Option.getD_some, hget_na]
                      dsimp only [Arg.val]; change (na + 1#32).toNat = _
                      rw [scr_bv32_add1 (n_add1_lt_u32 (Nat.lt_of_lt_of_le hnana_lt hmv_hi) rfl)]
                      dsimp only [na]; rw [hnana_gd],
                    fun ai hai => by
                      rw [List.getElem?_set_ne (k_hdr_ne_reg rfl),
                        List.getElem?_set_ne (by
                          dsimp only [na]; rw [hnana_gd]; exact k_reg_same_ne (Nat.ne_of_gt hai))]
                      exact List.getElem?_set_ne (k_reg_ne_lo 6 1 7 (n_mul1 hv_mv) rfl),
                    by rw [List.getElem?_set_ne (k_hdr_ne_reg rfl), ← hnana_gd,
                      List.getElem?_set_self hi_a, Option.getD_some, hv_n]⟩
              · change mv.toNat ≤ (scrl1[fkhNana]'hi_nana).toNat at hnana_ge
                refine head_wp_jump rfl rfl (hJa m_f ⟨scrl1, hk_f, hnres1, hopen1, hnkl1,
                  hores1, hokl1, hfl_ne1, hfl_eq1, fun idx hana hcid' hcov => ?_, hm_f⟩)
                have hanal := (hinvl.sem idx hana hcid' hcov).1
                have hlt_nv := anaCl_nana_lt_nv hinvl.keep hmv_eq hnv_eq hnv_le hfit hanal
                  (hv_n ▸ hv_lt) hunmk'
                rw [hnana_gd] at hnana_ge; rw [hnv_eq] at hlt_nv
                exact absurd (Nat.lt_of_lt_of_le hlt_nv hnv_le) (Nat.not_lt.mpr hnana_ge)
          · change sz.toNat ≤ i.toNat at hi_ge
            have hi_eq : i.toNat = sz.toNat := Nat.le_antisymm hi_le hi_ge
            refine hQ scrl ml hll (fun idx hi h08 h09 h10 h12 ha hb => ?_)
              (fun idx hana hcid' hcov => ?_) hml
            · rw [hmv_eq] at ha hb; exact hinvl.keep.pres idx hi h08 h09 h10 h12 ha hb
            · rw [hmv_eq] at hcov ⊢
              have hres := hinvl.sem idx hana hcid' hcov
              rw [hi_eq, ← hsz_dk] at hres; exact hres
        · have h4210 : fkhNres < scr.length := k_hdr_lt hfit rfl
          refine scr_imm_load_wp (n := fkhNres) rfl h4210 hm ?_
          have hmax_o : (mv <<< (1 : Nat)).toNat = 2 * mv.toNat :=
            scr_bv32_shl1_nat (n_mul2_u32 hmv_hi)
          refine scr_jnz_ult (fun hnres_lt => ?_) (fun _ => ?_)
          · change (scr[fkhNres]'h4210).toNat < (mv <<< (1 : Nat)).toNat at hnres_lt
            rw [hmax_o] at hnres_lt
            let nr := scr[fkhNres]'h4210
            have hi43 := k_reg_lt_len 43 2 hnres_lt hfit rfl
            refine scr_imm_load_wp (n := fkhNres) rfl h4210 hm <|
              scr_off_store_wp (scr_off_k_add_lt 43 hi43 hlt30) hi43 hm fun m1 hm1 => ?_
            have h4210_1 : fkhNres < (scr.set (4224 + 43 * mv.toNat + nr.toNat) cid).length := by
              rw [List.length_set]; exact h4210
            refine scr_imm_ptr_wp (n := fkhNres) rfl <|
              scr_imm_load_wp (n := fkhNres) rfl h4210_1 hm1 <|
              head_wp_add rfl rfl <| scr_store_at_wp h4210_1 hm1 fun m2 hm2 => ?_
            have hget_nr :
                (scr.set (4224 + 43 * mv.toNat + nr.toNat) cid)[fkhNres]'h4210_1 = nr := by
              rw [List.getElem_set_ne (k_hdr_ne_reg rfl).symm]
            refine head_wp_jump rfl rfl (hJ1 m2 ⟨_, ?_, hm2⟩)
            rw [hget_nr]
            exact anaCl_init_push hok hmv_eq (scr_getElem_getD h4210 |>.symm) hnres_lt
          · refine scr_imm_ptr_wp (n := fkhNres) rfl <| head_wp_add rfl rfl <|
              scr_store_at_wp h4210 hm fun m1 hm1 => ?_
            exact head_wp_jump rfl rfl (hJ1 m1 ⟨_, anaCl_init_overflow hok hmv_eq, hm1⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
