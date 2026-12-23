/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Base Mathematical Soundness Proofs for Stage V2 `NativeBRepVKernelAlg`
  (`BRep/Proofs/VKernelAlgMathBase.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `admit`, `0` ISA imports, `0` `Flint.Proofs.RealGrind`,
`0` `BRep.Proofs.CRealBridge`, `100%` `#assert_std3`) foundation:
1. Arbitrary-precision base-`2^32` limb arithmetic & monotonic arena extension lemmas.
2. Certified dyadic-ball fast-path soundness (`vkAlg_ball_eval_poly1_sound`).
3. Exact homogeneous multi-limb Horner sign exactness (`vkAlg_poly1_eval_rat_sgn_exact`).
4. Univariate polynomial algebra (`vkAlg_pseudo_rem_identity`, `vkAlg_gcd_divides`,
   `vkAlg_squarefree_same_roots`, plus `vkAlg_evalPoly1Real_cont` continuity).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `RealGrind`) -/

private noncomputable def vkCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCRealPowNC x n

private noncomputable def vkCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCRealPowNC x n
  | .negSucc n => (vkCRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCRealZPowNC⟩

public theorem vkAlg_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

public theorem vkAlg_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = (0 : CReal)
  · rw [ha, CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ (0 : CReal) := fun h0 => by
      have h := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vk_zpow_neg (a : CReal) (n : Int) :
    vkCRealZPowNC a (-n) = (vkCRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkCRealPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkCRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCRealPowNC a n)
  zpow_neg := vk_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

public theorem vkAlg_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

public theorem vkAlg_lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · intro ⟨hab, hne⟩; exact ⟨hab, fun hba => hne (CReal.le_antisymm hab hba)⟩
  · intro ⟨hab, hnba⟩; exact ⟨hab, fun heq => hnba (heq ▸ CReal.le_refl _)⟩

private local instance : Std.LawfulOrderLT CReal where
  lt_iff := vkAlg_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

public theorem vkAlg_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkAlg_ofRat_lt_iff 0 1).mpr (by decide)

public theorem vkAlg_zero_lt_two : (0 : CReal) < (2 : CReal) :=
  (vkAlg_ofRat_lt_iff 0 2).mpr (by decide)

public theorem vkAlg_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  have hle : c * a ≤ c * b := CReal.mul_le_mul_of_nonneg_left h.1 hc.1
  refine ⟨hle, fun heq => ?_⟩
  have hsub : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp hsub with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

public theorem vkAlg_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]
  exact vkAlg_mul_lt_of_pos_left h hc

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkAlg_zero_lt_one
  mul_lt_mul_of_pos_left := vkAlg_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := vkAlg_mul_lt_of_pos_right

public theorem vkAlg_ofInt_add (a b : Int) :
    CReal.ofRat (((a + b : Int) : Rat)) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]

public theorem vkAlg_ofInt_sub (a b : Int) :
    CReal.ofRat (((a - b : Int) : Rat)) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]

public theorem vkAlg_ofInt_neg (a : Int) :
    CReal.ofRat (((-a : Int) : Rat)) = -CReal.ofRat (a : Rat) := by
  rw [Rat.intCast_neg, CReal.ofRat_neg]

public theorem vkAlg_ofInt_mul (a b : Int) :
    CReal.ofRat (((a * b : Int) : Rat)) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

public theorem vkAlg_ofInt_pos {z : Int} (hz : 0 < z) : (0 : CReal) < CReal.ofRat (z : Rat) :=
  (vkAlg_ofRat_lt_iff 0 (z : Rat)).mpr (by exact_mod_cast hz)

public theorem vkAlg_ofInt_ne_zero {z : Int} (hz : z ≠ 0) :
    CReal.ofRat (z : Rat) ≠ (0 : CReal) := by
  intro heq
  exact hz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp heq))

public theorem vkAlg_realPow_pos {x : CReal} (hx : (0 : CReal) < x) (n : Nat) :
    (0 : CReal) < vkAlgRealPow x n := by
  induction n with
  | zero => exact vkAlg_zero_lt_one
  | succ k ih =>
    unfold vkAlgRealPow
    have h := vkAlg_mul_lt_of_pos_left ih hx
    rwa [CReal.mul_zero] at h

public theorem vkAlg_inv_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < x⁻¹ := by
  rcases CReal.le_total (0 : CReal) x⁻¹ with hle | hle
  · refine ⟨hle, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel hx.2.symm
    rw [← h0, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left hle hx.1
    rw [CReal.mul_zero, CReal.mul_inv_cancel hx.2.symm] at h1
    exact (vkAlg_lt_iff 0 1).mp vkAlg_zero_lt_one |>.2 h1

public theorem vkAlg_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]
  have h := vkAlg_mul_lt_of_pos_left (vkAlg_inv_pos hb) ha
  rwa [CReal.mul_zero] at h

/-! ## 1. Base-`2^32` Multi-Limb Arithmetic & Monotonic Arena Extension Lemmas -/

public theorem vkAlgLimbsVal_append (xs ys : List Nat) :
    vkAlgLimbsVal (xs ++ ys) =
      vkAlgLimbsVal xs + vkAlgLimbBase ^ xs.length * vkAlgLimbsVal ys := by
  induction xs with
  | nil => simp [vkAlgLimbsVal]
  | cons w ws ih =>
    simp only [List.cons_append, vkAlgLimbsVal, List.length_cons, ih]
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm (vkAlgLimbBase ^ ws.length) vkAlgLimbBase,
      Nat.mul_assoc, Nat.add_assoc]

public theorem vkAlgLimbsVal_snoc (xs : List Nat) (w : Nat) :
    vkAlgLimbsVal (xs ++ [w]) = vkAlgLimbsVal xs + vkAlgLimbBase ^ xs.length * w := by
  rw [vkAlgLimbsVal_append]; simp [vkAlgLimbsVal]

public theorem vkAlgLimbsVal_lt_pow (xs : List Nat) (hb : ∀ w ∈ xs, w < vkAlgLimbBase) :
    vkAlgLimbsVal xs < vkAlgLimbBase ^ xs.length := by
  induction xs with
  | nil => simp [vkAlgLimbsVal]
  | cons w ws ih =>
    simp only [vkAlgLimbsVal, List.length_cons]
    have hw : w < vkAlgLimbBase := hb w (List.mem_cons_self ..)
    have hws : vkAlgLimbsVal ws < vkAlgLimbBase ^ ws.length :=
      ih fun u hu => hb u (List.mem_cons_of_mem w hu)
    have hle : vkAlgLimbsVal ws + 1 ≤ vkAlgLimbBase ^ ws.length := hws
    rw [Nat.pow_succ, Nat.mul_comm _ vkAlgLimbBase]
    calc w + vkAlgLimbBase * vkAlgLimbsVal ws
        < vkAlgLimbBase + vkAlgLimbBase * vkAlgLimbsVal ws := Nat.add_lt_add_right hw _
      _ = vkAlgLimbBase * (vkAlgLimbsVal ws + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ vkAlgLimbBase * vkAlgLimbBase ^ ws.length := Nat.mul_le_mul_left vkAlgLimbBase hle

private theorem vk_list_snoc_last {α : Type} (xs : List α) (hpos : 0 < xs.length) :
    xs = xs.take (xs.length - 1) ++ [xs[xs.length - 1]'(by omega)] := by
  induction xs with
  | nil => simp at hpos
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have hrec := ih (Nat.zero_lt_succ _)
      simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons, List.cons_append]
      congr 1

public theorem vkAlgLimbsVal_pos_of_top {xs : List Nat} (hne : xs ≠ [])
    (htop : 0 < xs.getD (xs.length - 1) 0) : 0 < vkAlgLimbsVal xs := by
  have hlen : 0 < xs.length := match xs, hne with | _ :: _, _ => Nat.zero_lt_succ _
  have hsplit := vk_list_snoc_last xs hlen
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at htop
  simp only [Option.getD_some] at htop
  rw [hsplit, vkAlgLimbsVal_snoc]
  have hpow : 0 < vkAlgLimbBase ^ (xs.take (xs.length - 1)).length :=
    Nat.pow_pos (by unfold vkAlgLimbBase; omega)
  exact Nat.add_pos_right _ (Nat.mul_pos hpow htop)

public theorem vkAlgNumSlice_length {limbs : List Nat} {n : VkAlgNumModel}
    (_hoff : n.off ≤ limbs.length) (hlen : n.len ≤ limbs.length - n.off) :
    (vkAlgNumSlice limbs n).length = n.len := by
  unfold vkAlgNumSlice
  rw [List.length_take, List.length_drop, Nat.min_eq_left hlen]

public theorem vkAlgNumSlice_getD {limbs : List Nat} {n : VkAlgNumModel} {k : Nat}
    (hoff : n.off ≤ limbs.length) (hlen : n.len ≤ limbs.length - n.off) (hk : k < n.len) :
    (vkAlgNumSlice limbs n).getD k 0 = limbs.getD (n.off + k) 0 := by
  unfold vkAlgNumSlice
  have hk' : k < ((limbs.drop n.off).take n.len).length := by
    rw [List.length_take, List.length_drop]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
    List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

public theorem vkAlgNumVal_mag_pos {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) (hpos : 0 < n.len) :
    0 < vkAlgLimbsVal (vkAlgNumSlice limbs n) := by
  have hlen := vkAlgNumSlice_length hwf.1 hwf.2.1
  have hne : vkAlgNumSlice limbs n ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
  apply vkAlgLimbsVal_pos_of_top hne
  rw [hlen, vkAlgNumSlice_getD hwf.1 hwf.2.1 (by omega)]
  have htop := hwf.2.2.2.2.2 hpos
  rwa [show n.off + (n.len - 1) = n.off + n.len - 1 by omega]

public theorem vkAlgNumVal_eq_zero_iff {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) : vkAlgNumVal limbs n = 0 ↔ n.len = 0 := by
  constructor
  · intro hz
    by_cases h0 : n.len = 0
    · exact h0
    · exfalso
      have hm := vkAlgNumVal_mag_pos hwf (Nat.pos_of_ne_zero h0)
      unfold vkAlgNumVal at hz
      dsimp only at hz
      split at hz <;> omega
  · intro h0
    have hsl : vkAlgNumSlice limbs n = [] := by
      unfold vkAlgNumSlice; rw [h0]; rfl
    unfold vkAlgNumVal; rw [hsl]; simp [vkAlgLimbsVal, hwf.2.2.2.1 h0]

public theorem vkAlgNumVal_lt_zero_iff {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) : vkAlgNumVal limbs n < 0 ↔ 0 < n.len ∧ n.neg = 1 := by
  constructor
  · intro hlt
    have hpos : 0 < n.len := Nat.pos_of_ne_zero fun h0 => by
      have := (vkAlgNumVal_eq_zero_iff hwf).mpr h0; omega
    refine ⟨hpos, ?_⟩
    unfold vkAlgNumVal at hlt
    dsimp only at hlt
    split at hlt
    · assumption
    · omega
  · rintro ⟨hpos, hneg⟩
    have hm := vkAlgNumVal_mag_pos hwf hpos
    unfold vkAlgNumVal; dsimp only; simp [hneg]; omega

public theorem vkAlgNumVal_gt_zero_iff {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) : 0 < vkAlgNumVal limbs n ↔ 0 < n.len ∧ n.neg = 0 := by
  constructor
  · intro hgt
    have hpos : 0 < n.len := Nat.pos_of_ne_zero fun h0 => by
      have := (vkAlgNumVal_eq_zero_iff hwf).mpr h0; omega
    refine ⟨hpos, ?_⟩
    have hle := hwf.2.2.1
    unfold vkAlgNumVal at hgt
    dsimp only at hgt
    split at hgt <;> omega
  · rintro ⟨hpos, hneg⟩
    have hm := vkAlgNumVal_mag_pos hwf hpos
    unfold vkAlgNumVal; dsimp only; simp [hneg]; omega

public theorem vkAlgNumVal_extends {s1 s2 : VkAlgArenaState} {n : VkAlgNumModel}
    (hwf1 : s1.Wf) (hwf2 : s2.Wf) (hext : s1.Extends s2)
    (hin : n.off + n.len ≤ s1.len) (hn : VkAlgNumWf s1.limbs n) :
    n.off + n.len ≤ s2.len ∧ VkAlgNumWf s2.limbs n ∧
    vkAlgNumVal s2.limbs n = vkAlgNumVal s1.limbs n := by
  have h1le := hwf1.1; have h2le := hwf2.1
  have hlen1 := hwf1.2.2.1; have hlen2 := hwf2.2.2.1
  have hcapEq := hext.1; have hlenLe := hext.2.1
  have hin2 : n.off + n.len ≤ s2.len := Nat.le_trans hin hlenLe
  have hoff1 : n.off ≤ s1.limbs.length := by omega
  have hln1 : n.len ≤ s1.limbs.length - n.off := by omega
  have hoff2 : n.off ≤ s2.limbs.length := by omega
  have hln2 : n.len ≤ s2.limbs.length - n.off := by omega
  have hSliceEq : vkAlgNumSlice s2.limbs n = vkAlgNumSlice s1.limbs n := by
    apply List.ext_getElem
    · rw [vkAlgNumSlice_length hoff2 hln2, vkAlgNumSlice_length hoff1 hln1]
    · intro k hk2 hk1
      have hk : k < n.len := by rwa [vkAlgNumSlice_length hoff2 hln2] at hk2
      have h1 := vkAlgNumSlice_getD hoff1 hln1 hk
      have h2 := vkAlgNumSlice_getD hoff2 hln2 hk
      have heq := hext.2.2 (n.off + k) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at h2
      rw [h2, heq, ← h1]
  refine ⟨hin2, ⟨hoff2, hln2, hn.2.2.1, hn.2.2.2.1, ?_, ?_⟩, ?_⟩
  · intro k hk; rw [hext.2.2 (n.off + k) (by omega)]; exact hn.2.2.2.2.1 k hk
  · intro hpos; rw [hext.2.2 (n.off + n.len - 1) (by omega)]; exact hn.2.2.2.2.2 hpos
  · unfold vkAlgNumVal; rw [hSliceEq]

public theorem vkAlgLimbsVal_cmp_hi_to_lo {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hbx : ∀ w ∈ xs, w < vkAlgLimbBase) (_hby : ∀ w ∈ ys, w < vkAlgLimbBase)
    {idx : Nat} (hidx : idx < xs.length)
    (hhi : ∀ k, idx < k → k < xs.length → xs.getD k 0 = ys.getD k 0)
    (hlt : xs.getD idx 0 < ys.getD idx 0) :
    vkAlgLimbsVal xs < vkAlgLimbsVal ys := by
  have hsplit : ∀ (l : List Nat), idx < l.length →
      l = l.take idx ++ [l.getD idx 0] ++ l.drop (idx + 1) := by
    intro l hidxL
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    have htl : (l.take idx).length = idx := by simp; omega
    by_cases h1 : i < idx
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      simp
    · by_cases h2 : i = idx
      · subst h2
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [htl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxL]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [htl, show idx + 1 + (i - (idx + 1)) = i by omega]
  have hxsp := hsplit xs hidx
  have hysp := hsplit ys (by omega)
  have hdropEq : xs.drop (idx + 1) = ys.drop (idx + 1) := by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    simp only [List.getElem_drop]
    have hkl : idx + 1 + k < xs.length := by simp at hk1; omega
    have hEq := hhi (idx + 1 + k) (by omega) hkl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hEq
    exact hEq
  have htkX : (xs.take idx).length = idx := by simp; omega
  have htkY : (ys.take idx).length = idx := by simp; omega
  have hltPow : vkAlgLimbsVal (xs.take idx) < vkAlgLimbBase ^ idx := by
    have h := vkAlgLimbsVal_lt_pow (xs.take idx) fun w hw => hbx w (List.mem_of_mem_take hw)
    rwa [htkX] at h
  have hvalX : vkAlgLimbsVal xs =
      vkAlgLimbsVal (xs.take idx) + vkAlgLimbBase ^ idx * xs.getD idx 0 +
      vkAlgLimbBase ^ (idx + 1) * vkAlgLimbsVal (xs.drop (idx + 1)) := by
    conv => lhs; rw [hxsp]
    rw [vkAlgLimbsVal_append, vkAlgLimbsVal_snoc, List.length_append, List.length_singleton, htkX]
  have hvalY : vkAlgLimbsVal ys =
      vkAlgLimbsVal (ys.take idx) + vkAlgLimbBase ^ idx * ys.getD idx 0 +
      vkAlgLimbBase ^ (idx + 1) * vkAlgLimbsVal (ys.drop (idx + 1)) := by
    conv => lhs; rw [hysp]
    rw [vkAlgLimbsVal_append, vkAlgLimbsVal_snoc, List.length_append, List.length_singleton, htkY]
  rw [hvalX, hvalY, hdropEq]
  have hstep : vkAlgLimbsVal (xs.take idx) + vkAlgLimbBase ^ idx * xs.getD idx 0 <
      vkAlgLimbBase ^ idx * ys.getD idx 0 := by
    have h1 : xs.getD idx 0 + 1 ≤ ys.getD idx 0 := hlt
    calc vkAlgLimbsVal (xs.take idx) + vkAlgLimbBase ^ idx * xs.getD idx 0
        < vkAlgLimbBase ^ idx + vkAlgLimbBase ^ idx * xs.getD idx 0 :=
          Nat.add_lt_add_right hltPow _
      _ = vkAlgLimbBase ^ idx * (xs.getD idx 0 + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ vkAlgLimbBase ^ idx * ys.getD idx 0 := Nat.mul_le_mul_left _ h1
  omega

/-! ## 2. Certified Dyadic-Ball Fast-Path Soundness (`vkAlg_ball_eval_poly1_sound`) -/

private theorem vk_dyadicVal_one_pos (e : Int) : (0 : Rat) < dyadicVal 1 e := by
  unfold dyadicVal; split
  · rw [Rat.intCast_one, Rat.one_mul]; exact Rat.pow_pos (by decide)
  · rw [Rat.intCast_one, Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem vk_pow2Real_pos (e : Int) : (0 : CReal) < vkAlgPow2Real e :=
  (vkAlg_ofRat_lt_iff 0 (dyadicVal 1 e)).mpr (vk_dyadicVal_one_pos e)

private theorem vk_dyadicVal_one_zero : dyadicVal 1 0 = (1 : Rat) := by
  unfold dyadicVal; simp

private theorem vk_pow2Real_zero : vkAlgPow2Real 0 = (1 : CReal) := by
  unfold vkAlgPow2Real; rw [vk_dyadicVal_one_zero]; rfl

private theorem vk_dyadicVal_one_add (e1 e2 : Int) :
    dyadicVal 1 (e1 + e2) = dyadicVal 1 e1 * dyadicVal 1 e2 := by
  have hpow : ∀ n : Nat, (2 : Rat) ^ n ≠ 0 := fun n => Rat.ne_of_gt (Rat.pow_pos (by decide))
  have hpow_add : ∀ a b : Nat, (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b := fun a b => by
    induction b with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]
  unfold dyadicVal
  split <;> split <;> split <;> simp only [Rat.intCast_one, Rat.one_mul]
  · rw [show (e1 + e2).toNat = e1.toNat + e2.toNat by omega, hpow_add]
  · have hsub : e1.toNat = (e1 + e2).toNat + (-e2).toNat := by omega
    rw [hsub, hpow_add, Rat.div_def, Rat.one_mul, Rat.mul_assoc,
      Rat.mul_inv_cancel _ (hpow (-e2).toNat), Rat.mul_one]
  · have hsub : e2.toNat = (e1 + e2).toNat + (-e1).toNat := by omega
    rw [hsub, hpow_add, Rat.div_def, Rat.one_mul, Rat.mul_comm ((2 : Rat) ^ (-e1).toNat)⁻¹,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (hpow (-e1).toNat), Rat.mul_one]
  · omega
  · omega
  · have hsub : (-e2).toNat = (-(e1 + e2)).toNat + e1.toNat := by omega
    rw [hsub, hpow_add, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev]
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (hpow e1.toNat), Rat.one_mul]
  · have hsub : (-e1).toNat = (-(e1 + e2)).toNat + e2.toNat := by omega
    rw [hsub, hpow_add, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev]
    have hc := Rat.mul_inv_cancel _ (hpow e2.toNat)
    grind
  · rw [show (-(e1 + e2)).toNat = (-e1).toNat + (-e2).toNat by omega, hpow_add,
      Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
      Rat.inv_mul_rev, Rat.mul_comm]

private theorem vk_pow2Real_add (e1 e2 : Int) :
    vkAlgPow2Real (e1 + e2) = vkAlgPow2Real e1 * vkAlgPow2Real e2 := by
  unfold vkAlgPow2Real; rw [vk_dyadicVal_one_add, CReal.ofRat_mul]

private theorem vk_pow2Real_one : vkAlgPow2Real 1 = CReal.ofRat ((2 : Int) : Rat) := by
  unfold vkAlgPow2Real dyadicVal; simp

private theorem vk_pow2Real_ofNat (sh : Nat) :
    vkAlgPow2Real (sh : Int) = CReal.ofRat (((2 ^ sh : Nat) : Int) : Rat) := by
  unfold vkAlgPow2Real dyadicVal
  have hge : (0 : Int) ≤ (sh : Int) := Int.natCast_nonneg sh
  simp [hge]

public theorem vkAlg_ball_halfStep_sound {b : VkAlgBall} {x : CReal}
    (hx : vkAlgBallContains b x) : vkAlgBallContains (vkAlgBallHalfStep b) x := by
  unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi at hx ⊢
  unfold vkAlgBallHalfStep; dsimp only
  rw [vk_pow2Real_add, vk_pow2Real_one]
  have hp : (0 : CReal) < vkAlgPow2Real b.exp := vk_pow2Real_pos b.exp
  have hf : 2 * (b.mid / 2) ≤ b.mid ∧ b.mid ≤ 2 * (b.mid / 2) + 1 := by omega
  have hr : (b.rad : Int) + 1 ≤ 2 * (((b.rad + 2) / 2 : Nat) : Int) := by omega
  have hloI : (b.mid / 2 - (((b.rad + 2) / 2 : Nat) : Int)) * 2 ≤ b.mid - (b.rad : Int) := by
    omega
  have hhiI : b.mid + (b.rad : Int) ≤ (b.mid / 2 + (((b.rad + 2) / 2 : Nat) : Int)) * 2 := by
    omega
  have hloR : CReal.ofRat ((b.mid / 2 - (((b.rad + 2) / 2 : Nat) : Int) : Int) : Rat) *
      CReal.ofRat ((2 : Int) : Rat) ≤ CReal.ofRat ((b.mid - (b.rad : Int) : Int) : Rat) := by
    rw [← vkAlg_ofInt_mul, CReal.ofRat_le_iff]; exact Rat.intCast_le_intCast.mpr hloI
  have hhiR : CReal.ofRat ((b.mid + (b.rad : Int) : Int) : Rat) ≤
      CReal.ofRat ((b.mid / 2 + (((b.rad + 2) / 2 : Nat) : Int) : Int) : Rat) *
      CReal.ofRat ((2 : Int) : Rat) := by
    rw [← vkAlg_ofInt_mul, CReal.ofRat_le_iff]; exact Rat.intCast_le_intCast.mpr hhiI
  constructor
  · have h1 := CReal.mul_le_mul_of_nonneg_right hloR hp.1
    rw [CReal.mul_assoc, CReal.mul_comm (CReal.ofRat ((2 : Int) : Rat)) (vkAlgPow2Real b.exp),
      ← CReal.mul_assoc] at h1
    rw [← CReal.mul_assoc]; exact CReal.le_trans h1 hx.1
  · have h1 := CReal.mul_le_mul_of_nonneg_right hhiR hp.1
    rw [CReal.mul_assoc, CReal.mul_comm (CReal.ofRat ((2 : Int) : Rat)) (vkAlgPow2Real b.exp),
      ← CReal.mul_assoc] at h1
    rw [← CReal.mul_assoc]; exact CReal.le_trans hx.2 h1

public theorem vkAlg_ball_norm_sound (fuel : Nat) {b : VkAlgBall} {x : CReal}
    (hx : vkAlgBallContains b x) : vkAlgBallContains (vkAlgBallNorm fuel b) x := by
  induction fuel generalizing b with
  | zero => exact hx
  | succ k ih =>
    unfold vkAlgBallNorm
    split
    · exact hx
    · exact ih (vkAlg_ball_halfStep_sound hx)

public theorem vkAlg_ball_mul_sound {a b : VkAlgBall} {x y : CReal}
    (hx : vkAlgBallContains a x) (hy : vkAlgBallContains b y) :
    vkAlgBallContains (vkAlgBallMul a b) (x * y) := by
  unfold vkAlgBallMul
  apply vkAlg_ball_norm_sound
  unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi at hx hy ⊢
  dsimp only
  rw [vk_pow2Real_add]
  have hpa := vk_pow2Real_pos a.exp
  have hpb := vk_pow2Real_pos b.exp
  let dx : CReal := x / vkAlgPow2Real a.exp - CReal.ofRat (a.mid : Rat)
  let dy : CReal := y / vkAlgPow2Real b.exp - CReal.ofRat (b.mid : Rat)
  have hxa : x = (CReal.ofRat (a.mid : Rat) + dx) * vkAlgPow2Real a.exp := by
    dsimp [dx]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hpa.2.symm]
  have hyb : y = (CReal.ofRat (b.mid : Rat) + dy) * vkAlgPow2Real b.exp := by
    dsimp [dy]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hpb.2.symm]
  have hdx : -(CReal.ofRat ((a.rad : Int) : Rat)) ≤ dx ∧
      dx ≤ CReal.ofRat ((a.rad : Int) : Rat) := by
    have h1 := CReal.mul_le_mul_of_nonneg_right hx.1 (vkAlg_inv_pos hpa).1
    have h2 := CReal.mul_le_mul_of_nonneg_right hx.2 (vkAlg_inv_pos hpa).1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hpa.2.symm, CReal.mul_one, ← CReal.div_eq_mul_inv,
      vkAlg_ofInt_sub] at h1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hpa.2.symm, CReal.mul_one, ← CReal.div_eq_mul_inv,
      vkAlg_ofInt_add] at h2
    dsimp [dx]; grind
  have hdy : -(CReal.ofRat ((b.rad : Int) : Rat)) ≤ dy ∧
      dy ≤ CReal.ofRat ((b.rad : Int) : Rat) := by
    have h1 := CReal.mul_le_mul_of_nonneg_right hy.1 (vkAlg_inv_pos hpb).1
    have h2 := CReal.mul_le_mul_of_nonneg_right hy.2 (vkAlg_inv_pos hpb).1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hpb.2.symm, CReal.mul_one, ← CReal.div_eq_mul_inv,
      vkAlg_ofInt_sub] at h1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hpb.2.symm, CReal.mul_one, ← CReal.div_eq_mul_inv,
      vkAlg_ofInt_add] at h2
    dsimp [dy]; grind
  have hbound : ∀ (u v B : CReal), -B ≤ u → u ≤ B → ∀ (C : CReal), -C ≤ v → v ≤ C →
      -(B * C) ≤ u * v ∧ u * v ≤ B * C := by
    intro u v B hu1 hu2 C hv1 hv2
    have hB0 : (0 : CReal) ≤ B := by grind
    have hC0 : (0 : CReal) ≤ C := by grind
    have hBC : (0 : CReal) ≤ B * C := by
      have := CReal.mul_le_mul_of_nonneg_left hC0 hB0; rwa [CReal.mul_zero] at this
    rcases CReal.le_total 0 u with hu0 | hu0 <;> rcases CReal.le_total 0 v with hv0 | hv0
    · have h1 := CReal.mul_le_mul_of_nonneg_left hv2 hu0
      have h2 := CReal.mul_le_mul_of_nonneg_right hu2 hC0
      have h3 := CReal.mul_le_mul_of_nonneg_left hv0 hu0; rw [CReal.mul_zero] at h3
      exact ⟨by grind, CReal.le_trans h1 h2⟩
    · have h1 := CReal.mul_le_mul_of_nonneg_left hv1 hu0
      have h2 := CReal.mul_le_mul_of_nonneg_right hu2 hC0
      have h3 := CReal.mul_le_mul_of_nonneg_left hv0 hu0; rw [CReal.mul_zero] at h3
      have h4 : -(B * C) ≤ u * (-C) := by rw [CReal.mul_neg]; exact CReal.neg_le_neg h2
      exact ⟨CReal.le_trans h4 h1, by grind⟩
    · have h1 := CReal.mul_le_mul_of_nonneg_right hu1 hv0
      have h2 := CReal.mul_le_mul_of_nonneg_left hv2 hB0
      have h3 := CReal.mul_le_mul_of_nonneg_right hu0 hv0; rw [CReal.zero_mul] at h3
      have h4 : -(B * C) ≤ (-B) * v := by rw [CReal.neg_mul]; exact CReal.neg_le_neg h2
      exact ⟨CReal.le_trans h4 h1, by grind⟩
    · have h1 := CReal.mul_le_mul_of_nonneg_left (by grind : -v ≤ C) (by grind : (0 : CReal) ≤ -u)
      have h2 := CReal.mul_le_mul_of_nonneg_right (by grind : -u ≤ B) hC0
      have h3 := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ -v)
        (by grind : (0 : CReal) ≤ -u)
      rw [CReal.mul_zero] at h3
      have hprod : (-u) * (-v) = u * v := by grind
      rw [hprod] at h1 h3
      exact ⟨by grind, CReal.le_trans h1 h2⟩
  have haAbs : -(CReal.ofRat ((a.mid.natAbs : Int) : Rat)) ≤ CReal.ofRat (a.mid : Rat) ∧
      CReal.ofRat (a.mid : Rat) ≤ CReal.ofRat ((a.mid.natAbs : Int) : Rat) := by
    rw [← vkAlg_ofInt_neg, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
    exact ⟨Rat.intCast_le_intCast.mpr (by omega), Rat.intCast_le_intCast.mpr (by omega)⟩
  have hbAbs : -(CReal.ofRat ((b.mid.natAbs : Int) : Rat)) ≤ CReal.ofRat (b.mid : Rat) ∧
      CReal.ofRat (b.mid : Rat) ≤ CReal.ofRat ((b.mid.natAbs : Int) : Rat) := by
    rw [← vkAlg_ofInt_neg, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
    exact ⟨Rat.intCast_le_intCast.mpr (by omega), Rat.intCast_le_intCast.mpr (by omega)⟩
  have hb1 := hbound _ _ _ haAbs.1 haAbs.2 _ hdy.1 hdy.2
  have hb2 := hbound _ _ _ hbAbs.1 hbAbs.2 _ hdx.1 hdx.2
  have hb3 := hbound _ _ _ hdx.1 hdx.2 _ hdy.1 hdy.2
  have hxy : x * y = (CReal.ofRat ((a.mid * b.mid : Int) : Rat) +
      (CReal.ofRat (a.mid : Rat) * dy + CReal.ofRat (b.mid : Rat) * dx + dx * dy)) *
      (vkAlgPow2Real a.exp * vkAlgPow2Real b.exp) := by
    rw [hxa, hyb, vkAlg_ofInt_mul]; grind
  have hradEq : CReal.ofRat ((((a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad :
      Nat) : Int) : Rat)) =
      CReal.ofRat ((a.mid.natAbs : Int) : Rat) * CReal.ofRat ((b.rad : Int) : Rat) +
      CReal.ofRat ((b.mid.natAbs : Int) : Rat) * CReal.ofRat ((a.rad : Int) : Rat) +
      CReal.ofRat ((a.rad : Int) : Rat) * CReal.ofRat ((b.rad : Int) : Rat) := by
    push_cast; simp only [CReal.ofRat_add, CReal.ofRat_mul]
  have hpp : (0 : CReal) ≤ vkAlgPow2Real a.exp * vkAlgPow2Real b.exp := by
    have := CReal.mul_le_mul_of_nonneg_left hpb.1 hpa.1; rwa [CReal.mul_zero] at this
  rw [hxy, vkAlg_ofInt_sub, vkAlg_ofInt_add, hradEq]
  exact ⟨CReal.mul_le_mul_of_nonneg_right (by grind) hpp,
    CReal.mul_le_mul_of_nonneg_right (by grind) hpp⟩

public theorem vkAlg_ball_addInt_sound {a : VkAlgBall} {c : Int} {x : CReal}
    (hmid : a.mid.natAbs ≤ vkAlgBallMantMax) (hrad : a.rad ≤ vkAlgBallMantMax)
    (hc : c.natAbs ≤ vkAlgBallMantMax) (hx : vkAlgBallContains a x) :
    vkAlgBallContains (vkAlgBallAddInt a c) (x + CReal.ofRat (c : Rat)) := by
  unfold vkAlgBallAddInt
  split
  · rename_i hc0; subst hc0
    change vkAlgBallContains a (x + (0 : CReal)); rwa [CReal.add_zero]
  · split
    · rename_i he0
      apply vkAlg_ball_norm_sound
      unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi at hx ⊢
      rw [he0, vk_pow2Real_zero, CReal.mul_one, CReal.mul_one] at hx
      dsimp only; rw [vk_pow2Real_zero, CReal.mul_one, CReal.mul_one]
      rw [vkAlg_ofInt_sub, vkAlg_ofInt_add] at hx
      rw [vkAlg_ofInt_sub, vkAlg_ofInt_add, vkAlg_ofInt_add, vkAlg_ofInt_add]
      exact ⟨by grind, by grind⟩
    · split
      · rename_i hpos
        dsimp only
        split
        · rename_i hle29
          apply vkAlg_ball_norm_sound
          unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi at hx ⊢
          dsimp only; rw [vk_pow2Real_zero, CReal.mul_one, CReal.mul_one]
          have heq : a.exp = (a.exp.toNat : Int) := by omega
          rw [heq, vk_pow2Real_ofNat, vkAlg_ofInt_sub, vkAlg_ofInt_add] at hx
          have hcast : ((a.rad * 2 ^ a.exp.toNat : Nat) : Int) =
              (a.rad : Int) * ((2 ^ a.exp.toNat : Nat) : Int) := Int.natCast_mul _ _
          rw [vkAlg_ofInt_sub, vkAlg_ofInt_add, vkAlg_ofInt_add, vkAlg_ofInt_add,
            vkAlg_ofInt_mul, hcast, vkAlg_ofInt_mul]
          exact ⟨by grind, by grind⟩
        · rename_i hgt29
          apply vkAlg_ball_norm_sound
          unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi at hx ⊢
          dsimp only
          have hpowGe : ((2 ^ 30 : Nat) : Int) ≤ ((2 ^ a.exp.toNat : Nat) : Int) :=
            Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))
          have hcLePow : -CReal.ofRat (((2 ^ a.exp.toNat : Nat) : Int) : Rat) ≤
              CReal.ofRat (c : Rat) ∧
              CReal.ofRat (c : Rat) ≤ CReal.ofRat (((2 ^ a.exp.toNat : Nat) : Int) : Rat) := by
            unfold vkAlgBallMantMax at hc
            rw [← vkAlg_ofInt_neg, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
            exact ⟨Rat.intCast_le_intCast.mpr (by omega), Rat.intCast_le_intCast.mpr (by omega)⟩
          have heq : a.exp = (a.exp.toNat : Int) := by omega
          rw [← vk_pow2Real_ofNat, ← heq] at hcLePow
          have hcast : ((a.rad + 1 : Nat) : Int) = (a.rad : Int) + 1 := by omega
          rw [hcast, vkAlg_ofInt_sub, vkAlg_ofInt_add, vkAlg_ofInt_add, vkAlg_ofInt_add]
          rw [vkAlg_ofInt_sub, vkAlg_ofInt_add] at hx
          have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
          rw [h1c]
          exact ⟨by grind, by grind⟩
      · rename_i hcne hene hnpos
        dsimp only
        split
        · rename_i hd29
          apply vkAlg_ball_norm_sound
          unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi at hx ⊢
          dsimp only
          have hsh : a.exp + ((-a.exp).toNat : Int) = 0 := by omega
          have hmul1 : vkAlgPow2Real ((-a.exp).toNat : Int) * vkAlgPow2Real a.exp =
              (1 : CReal) := by
            rw [← vk_pow2Real_add, Int.add_comm, hsh, vk_pow2Real_zero]
          rw [vk_pow2Real_ofNat] at hmul1
          have hcEq : CReal.ofRat (c : Rat) =
              CReal.ofRat ((c * ((2 ^ (-a.exp).toNat : Nat) : Int) : Int) : Rat) *
              vkAlgPow2Real a.exp := by
            rw [vkAlg_ofInt_mul, CReal.mul_assoc, hmul1, CReal.mul_one]
          rw [hcEq, vkAlg_ofInt_sub, vkAlg_ofInt_add, vkAlg_ofInt_add, vkAlg_ofInt_add]
          rw [vkAlg_ofInt_sub, vkAlg_ofInt_add] at hx
          exact ⟨by grind, by grind⟩
        · rename_i hdgt29
          unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi at hx ⊢
          dsimp only
          rw [vk_pow2Real_zero, CReal.mul_one, CReal.mul_one, vkAlg_ofInt_sub, vkAlg_ofInt_add]
          have hsh : a.exp + ((-a.exp).toNat : Int) = 0 := by omega
          have hmul1 : vkAlgPow2Real ((-a.exp).toNat : Int) * vkAlgPow2Real a.exp =
              (1 : CReal) := by
            rw [← vk_pow2Real_add, Int.add_comm, hsh, vk_pow2Real_zero]
          rw [vk_pow2Real_ofNat] at hmul1
          have hpowGe : ((2 ^ 30 : Nat) : Int) ≤ ((2 ^ (-a.exp).toNat : Nat) : Int) :=
            Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))
          unfold vkAlgBallMantMax at hmid hrad
          have hloB : -((2 ^ (-a.exp).toNat : Nat) : Int) ≤ a.mid - (a.rad : Int) := by omega
          have hhiB : a.mid + (a.rad : Int) ≤ ((2 ^ (-a.exp).toNat : Nat) : Int) := by omega
          have hp := vk_pow2Real_pos a.exp
          have hxLo : -(1 : CReal) ≤ x := by
            have h1 : -(CReal.ofRat (((2 ^ (-a.exp).toNat : Nat) : Int) : Rat)) ≤
                CReal.ofRat ((a.mid - (a.rad : Int) : Int) : Rat) := by
              rw [← vkAlg_ofInt_neg, CReal.ofRat_le_iff]; exact Rat.intCast_le_intCast.mpr hloB
            have h2 := CReal.mul_le_mul_of_nonneg_right h1 hp.1
            rw [CReal.neg_mul, hmul1] at h2
            exact CReal.le_trans h2 hx.1
          have hxHi : x ≤ (1 : CReal) := by
            have h1 : CReal.ofRat ((a.mid + (a.rad : Int) : Int) : Rat) ≤
                CReal.ofRat (((2 ^ (-a.exp).toNat : Nat) : Int) : Rat) := by
              rw [CReal.ofRat_le_iff]; exact Rat.intCast_le_intCast.mpr hhiB
            have h2 := CReal.mul_le_mul_of_nonneg_right h1 hp.1
            rw [hmul1] at h2
            exact CReal.le_trans hx.2 h2
          have h1c : CReal.ofRat (((1 : Nat) : Int) : Rat) = (1 : CReal) := rfl
          rw [h1c]; exact ⟨by grind, by grind⟩

private theorem vk_ballNorm_bounded (fuel : Nat) {b : VkAlgBall}
    (h : b.mid.natAbs ≤ 2 ^ (28 + fuel) ∧ b.rad ≤ 2 ^ (28 + fuel) + 2) :
    (vkAlgBallNorm fuel b).mid.natAbs ≤ vkAlgBallMantMax ∧
    (vkAlgBallNorm fuel b).rad ≤ vkAlgBallMantMax := by
  induction fuel generalizing b with
  | zero =>
    unfold vkAlgBallNorm vkAlgBallMantMax; omega
  | succ k ih =>
    unfold vkAlgBallNorm
    split
    · assumption
    · apply ih
      unfold vkAlgBallHalfStep; dsimp only
      have hpow : 2 ^ (28 + (k + 1)) = 2 * 2 ^ (28 + k) := by
        rw [show 28 + (k + 1) = (28 + k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

private theorem vk_ballEval_cont_and_bd (cs : List Int) (ball : VkAlgBall) (x : CReal)
    (hbm : ball.mid.natAbs ≤ vkAlgBallMantMax) (hbr : ball.rad ≤ vkAlgBallMantMax)
    (hcs : ∀ c ∈ cs, c.natAbs ≤ vkAlgBallMantMax)
    (hx : vkAlgBallContains ball x) :
    let res := vkAlgBallEvalPoly1Aux cs ball
    res.mid.natAbs ≤ vkAlgBallMantMax ∧ res.rad ≤ vkAlgBallMantMax ∧
    vkAlgBallContains res (vkAlgEvalPoly1Real cs x) := by
  induction cs with
  | nil =>
    unfold vkAlgBallEvalPoly1Aux vkAlgEvalPoly1Real vkAlgBallContains vkAlgBallLo vkAlgBallHi
      vkAlgBallMantMax
    dsimp only
    refine ⟨by omega, by omega, ?_, ?_⟩ <;>
      (rw [vk_pow2Real_zero, CReal.mul_one]; exact CReal.le_refl _)
  | cons c rest ih =>
    have hc : c.natAbs ≤ vkAlgBallMantMax := hcs c (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, d.natAbs ≤ vkAlgBallMantMax :=
      fun d hd => hcs d (List.mem_cons_of_mem c hd)
    obtain ⟨hmr, hrr, hcont⟩ := ih hrest
    let acc := vkAlgBallEvalPoly1Aux rest ball
    let prod := vkAlgBallMul acc ball
    have hprodCont : vkAlgBallContains prod (vkAlgEvalPoly1Real rest x * x) :=
      vkAlg_ball_mul_sound hcont hx
    have hprodBd : prod.mid.natAbs ≤ vkAlgBallMantMax ∧ prod.rad ≤ vkAlgBallMantMax := by
      unfold prod vkAlgBallMul
      apply vk_ballNorm_bounded 64
      dsimp only
      unfold vkAlgBallMantMax at hmr hrr hbm hbr
      have h1 : (acc.mid * ball.mid).natAbs = acc.mid.natAbs * ball.mid.natAbs := Int.natAbs_mul _ _
      have h2 : acc.mid.natAbs * ball.mid.natAbs ≤ 536870912 * 536870912 :=
        Nat.mul_le_mul hmr hbm
      have h3 : acc.mid.natAbs * ball.rad ≤ 536870912 * 536870912 := Nat.mul_le_mul hmr hbr
      have h4 : ball.mid.natAbs * acc.rad ≤ 536870912 * 536870912 := Nat.mul_le_mul hbm hrr
      have h5 : acc.rad * ball.rad ≤ 536870912 * 536870912 := Nat.mul_le_mul hrr hbr
      have hcap : 3 * (536870912 * 536870912) ≤ 2 ^ (28 + 64) := by decide
      omega
    have haddCont : vkAlgBallContains (vkAlgBallAddInt prod c)
        (vkAlgEvalPoly1Real rest x * x + CReal.ofRat (c : Rat)) :=
      vkAlg_ball_addInt_sound hprodBd.1 hprodBd.2 hc hprodCont
    have haddBd : (vkAlgBallAddInt prod c).mid.natAbs ≤ vkAlgBallMantMax ∧
        (vkAlgBallAddInt prod c).rad ≤ vkAlgBallMantMax := by
      unfold vkAlgBallAddInt
      split
      · exact hprodBd
      · split
        · apply vk_ballNorm_bounded 64; dsimp only
          unfold vkAlgBallMantMax at hprodBd hc
          have : 2 * 536870912 ≤ 2 ^ (28 + 64) := by decide
          omega
        · split
          · dsimp only; split
            · rename_i hle29
              apply vk_ballNorm_bounded 64; dsimp only
              have hsh : 2 ^ prod.exp.toNat ≤ 2 ^ 29 :=
                Nat.pow_le_pow_right (by omega) (by omega)
              unfold vkAlgBallMantMax at hprodBd hc
              have h1 : (prod.mid * ((2 ^ prod.exp.toNat : Nat) : Int)).natAbs =
                  prod.mid.natAbs * 2 ^ prod.exp.toNat := by rw [Int.natAbs_mul]; rfl
              have h2 : prod.mid.natAbs * 2 ^ prod.exp.toNat ≤ 536870912 * 2 ^ 29 :=
                Nat.mul_le_mul hprodBd.1 hsh
              have h3 : prod.rad * 2 ^ prod.exp.toNat ≤ 536870912 * 2 ^ 29 :=
                Nat.mul_le_mul hprodBd.2 hsh
              have hcap : 536870912 * 2 ^ 29 + 536870912 ≤ 2 ^ (28 + 64) := by decide
              omega
            · apply vk_ballNorm_bounded 64; dsimp only
              unfold vkAlgBallMantMax at hprodBd
              have : 536870912 + 1 ≤ 2 ^ (28 + 64) := by decide
              omega
          · dsimp only; split
            · rename_i hd29
              apply vk_ballNorm_bounded 64; dsimp only
              have hsh : 2 ^ (-prod.exp).toNat ≤ 2 ^ 29 :=
                Nat.pow_le_pow_right (by omega) (by omega)
              unfold vkAlgBallMantMax at hprodBd hc
              have h1 : (c * ((2 ^ (-prod.exp).toNat : Nat) : Int)).natAbs =
                  c.natAbs * 2 ^ (-prod.exp).toNat := by rw [Int.natAbs_mul]; rfl
              have h2 : c.natAbs * 2 ^ (-prod.exp).toNat ≤ 536870912 * 2 ^ 29 :=
                Nat.mul_le_mul hc hsh
              have hcap : 536870912 + 536870912 * 2 ^ 29 ≤ 2 ^ (28 + 64) := by decide
              omega
            · dsimp only; unfold vkAlgBallMantMax at hc ⊢; omega
    refine ⟨haddBd.1, haddBd.2, ?_⟩
    simp only [vkAlgBallEvalPoly1Aux, vkAlgEvalPoly1Real]
    rwa [CReal.add_comm, CReal.mul_comm]

/-- **Certified Dyadic-Ball Sign Filter Soundness**: whenever `vkAlgBallSign` returns `s = ±1`,
`sgn(P(x)) = ±1` holds strictly for EVERY `x ∈ ball` over `CReal`! -/
public theorem vkAlg_ball_eval_poly1_sound {cs : List Int} {ball : VkAlgBall} {s : Int}
    (hbm : ball.mid.natAbs ≤ vkAlgBallMantMax) (hbr : ball.rad ≤ vkAlgBallMantMax)
    (hcs : ∀ c ∈ cs, c.natAbs ≤ vkAlgBallMantMax)
    (hs : vkAlgBallSign (vkAlgBallEvalPoly1Aux cs ball) = s) (hne : s ≠ 0) :
    ∀ x : CReal, vkAlgBallContains ball x → vkAlgRealHasSign (vkAlgEvalPoly1Real cs x) s := by
  intro x hx
  obtain ⟨_, _, hcont⟩ := vk_ballEval_cont_and_bd cs ball x hbm hbr hcs hx
  let res := vkAlgBallEvalPoly1Aux cs ball
  have hp := vk_pow2Real_pos res.exp
  change vkAlgBallSign res = s at hs
  unfold vkAlgBallSign at hs
  split at hs
  · rename_i hpos
    subst hs
    left; refine ⟨rfl, ?_⟩
    have hloPos : (0 : CReal) < vkAlgBallLo res := by
      unfold vkAlgBallLo
      have h1 := vkAlg_ofInt_pos (by omega : 0 < res.mid - (res.rad : Int))
      have h2 := vkAlg_mul_lt_of_pos_right h1 hp
      rwa [CReal.zero_mul] at h2
    exact (vkAlg_lt_iff 0 _).mpr ⟨CReal.le_trans hloPos.1 hcont.1, fun hle =>
      (vkAlg_lt_iff 0 _).mp hloPos |>.2 (CReal.le_trans hcont.1 hle)⟩
  · split at hs
    · rename_i hneg
      subst hs
      right; left; refine ⟨rfl, ?_⟩
      have hhiNeg : vkAlgBallHi res < (0 : CReal) := by
        unfold vkAlgBallHi
        have h1 : CReal.ofRat ((res.mid + (res.rad : Int) : Int) : Rat) < (0 : CReal) :=
          (vkAlg_ofRat_lt_iff _ 0).mpr
            (by exact_mod_cast (by omega : res.mid + (res.rad : Int) < 0))
        have h2 := vkAlg_mul_lt_of_pos_right h1 hp
        rwa [CReal.zero_mul] at h2
      exact (vkAlg_lt_iff _ 0).mpr ⟨CReal.le_trans hcont.2 hhiNeg.1, fun hle =>
        (vkAlg_lt_iff _ 0).mp hhiNeg |>.2 (CReal.le_trans hle hcont.2)⟩
    · exact absurd hs.symm hne

/-! ## 3. Exact Homogeneous Multi-Limb Horner Sign (`vkAlg_poly1_eval_rat_sgn_exact`) -/

private theorem vk_evalPoly1HomAux_exact (p q : Int) (hq : 0 < q) :
    ∀ cs : List Int,
      let r := vkAlgEvalPoly1HomAux p q cs
      CReal.ofRat (r.2 : Rat) = vkAlgRealPow (CReal.ofRat (q : Rat)) (cs.length - 1) ∧
      CReal.ofRat (r.1 : Rat) =
        vkAlgEvalPoly1Real cs (vkAlgRatToReal ⟨p, q⟩) *
          vkAlgRealPow (CReal.ofRat (q : Rat)) (cs.length - 1) := by
  intro cs
  induction cs with
  | nil =>
    simp only [vkAlgEvalPoly1HomAux, vkAlgEvalPoly1Real, List.length_nil]
    exact ⟨rfl, by rw [CReal.zero_mul]; rfl⟩
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [vkAlgEvalPoly1HomAux, vkAlgEvalPoly1Real, vkAlgRealPow, List.length_singleton,
        Nat.sub_self]
      refine ⟨rfl, ?_⟩
      rw [CReal.mul_zero, CReal.add_zero, CReal.mul_one]
    | cons c2 tail =>
      obtain ⟨hpow, hval⟩ := ih
      simp only [vkAlgEvalPoly1HomAux]
      have hlen : (c :: c2 :: tail).length - 1 = ((c2 :: tail).length - 1) + 1 := by simp
      rw [hlen, vkAlgRealPow, vkAlg_ofInt_mul, hpow, CReal.mul_comm (CReal.ofRat (q : Rat))]
      refine ⟨rfl, ?_⟩
      rw [vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, hval, vkAlg_ofInt_mul, hpow]
      simp only [vkAlgEvalPoly1Real, vkAlgRatToReal]
      have hqne : CReal.ofRat (q : Rat) ≠ (0 : CReal) := vkAlg_ofInt_ne_zero (by omega)
      have h1 : CReal.ofRat (p : Rat) / CReal.ofRat (q : Rat) *
          CReal.ofRat (q : Rat) = CReal.ofRat (p : Rat) := by
        rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hqne, CReal.mul_one]
      grind

/-- **Exact Homogeneous Horner Sign Theorem**: `vkAlgEvalPoly1Hom` produces the exact sign of
`P(p / q)` in `CReal` for every `q > 0` (ZERO division!). -/
public theorem vkAlg_poly1_eval_rat_sgn_exact (cs : List Int) (x : VkAlgRat) (hx : x.Valid) :
    vkAlgRealHasSign (vkAlgEvalPoly1Real cs (vkAlgRatToReal x))
      (vkAlgIntSign (vkAlgEvalPoly1Hom cs x.num x.den)) := by
  have ⟨_, hval⟩ := vk_evalPoly1HomAux_exact x.num x.den hx cs
  have hpowPos : (0 : CReal) < vkAlgRealPow (CReal.ofRat (x.den : Rat)) (cs.length - 1) :=
    vkAlg_realPow_pos (vkAlg_ofInt_pos hx) _
  unfold vkAlgEvalPoly1Hom
  unfold vkAlgIntSign
  split
  · rename_i hlt
    right; left; refine ⟨rfl, ?_⟩
    have hneg : CReal.ofRat ((vkAlgEvalPoly1HomAux x.num x.den cs).1 : Rat) < (0 : CReal) :=
      (vkAlg_ofRat_lt_iff _ 0).mpr (by exact_mod_cast hlt)
    rw [hval] at hneg
    rcases CReal.le_total (0 : CReal) (vkAlgEvalPoly1Real cs (vkAlgRatToReal x)) with hge | hle
    · exfalso
      have h0 : (0 : CReal) ≤ vkAlgEvalPoly1Real cs (vkAlgRatToReal x) *
          vkAlgRealPow (CReal.ofRat (x.den : Rat)) (cs.length - 1) := by
        have := CReal.mul_le_mul_of_nonneg_right hge hpowPos.1; rwa [CReal.zero_mul] at this
      exact (vkAlg_lt_iff _ 0).mp hneg |>.2 h0
    · refine ⟨hle, fun h0 => ?_⟩
      rw [h0, CReal.zero_mul] at hneg; exact hneg.2 rfl
  · split
    · rename_i hgt
      left; refine ⟨rfl, ?_⟩
      have hpos : (0 : CReal) < CReal.ofRat ((vkAlgEvalPoly1HomAux x.num x.den cs).1 : Rat) :=
        vkAlg_ofInt_pos hgt
      rw [hval] at hpos
      rcases CReal.le_total (0 : CReal) (vkAlgEvalPoly1Real cs (vkAlgRatToReal x)) with hge | hle
      · refine ⟨hge, fun h0 => ?_⟩
        rw [← h0, CReal.zero_mul] at hpos; exact hpos.2 rfl
      · exfalso
        have h0 : vkAlgEvalPoly1Real cs (vkAlgRatToReal x) *
            vkAlgRealPow (CReal.ofRat (x.den : Rat)) (cs.length - 1) ≤ (0 : CReal) := by
          have := CReal.mul_le_mul_of_nonneg_right hle hpowPos.1; rwa [CReal.zero_mul] at this
        exact (vkAlg_lt_iff 0 _).mp hpos |>.2 h0
    · rename_i h1 h2
      right; right; refine ⟨rfl, ?_⟩
      have h0 : (vkAlgEvalPoly1HomAux x.num x.den cs).1 = 0 := by omega
      rw [h0] at hval
      rcases CReal.mul_eq_zero_iff.mp hval.symm with hp0 | hpw0
      · exact hp0
      · exact absurd hpw0 hpowPos.2.symm

/-! ## 4. Univariate Polynomial Algebra: Pseudo-Remainder, GCD, & Square-Free -/

public theorem vkAlgEvalPoly1Real_add (a b : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Add a b) x =
      vkAlgEvalPoly1Real a x + vkAlgEvalPoly1Real b x := by
  induction a generalizing b with
  | nil => simp only [vkAlgPoly1Add, vkAlgEvalPoly1Real, CReal.zero_add]
  | cons a0 as ih =>
    cases b with
    | nil => simp only [vkAlgPoly1Add, vkAlgEvalPoly1Real, CReal.add_zero]
    | cons b0 bs =>
      simp only [vkAlgPoly1Add, vkAlgEvalPoly1Real, ih bs, vkAlg_ofInt_add]; grind

public theorem vkAlgEvalPoly1Real_neg (p : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Neg p) x = -vkAlgEvalPoly1Real p x := by
  induction p with
  | nil => simp only [vkAlgPoly1Neg, List.map_nil, vkAlgEvalPoly1Real]; exact CReal.neg_zero.symm
  | cons c cs ih =>
    change vkAlgEvalPoly1Real ((-c) :: vkAlgPoly1Neg cs) x = -vkAlgEvalPoly1Real (c :: cs) x
    simp only [vkAlgEvalPoly1Real, vkAlg_ofInt_neg, ih]; grind

public theorem vkAlgEvalPoly1Real_sub (a b : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Sub a b) x =
      vkAlgEvalPoly1Real a x - vkAlgEvalPoly1Real b x := by
  induction a generalizing b with
  | nil =>
    change vkAlgEvalPoly1Real (vkAlgPoly1Neg b) x = (0 : CReal) - vkAlgEvalPoly1Real b x
    rw [CReal.zero_sub]; exact vkAlgEvalPoly1Real_neg b x
  | cons a0 as ih =>
    cases b with
    | nil => simp only [vkAlgPoly1Sub, vkAlgEvalPoly1Real, CReal.sub_zero]
    | cons b0 bs =>
      simp only [vkAlgPoly1Sub, vkAlgEvalPoly1Real, ih bs, vkAlg_ofInt_sub]; grind

public theorem vkAlgEvalPoly1Real_scale (s : Int) (p : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Scale s p) x =
      CReal.ofRat (s : Rat) * vkAlgEvalPoly1Real p x := by
  induction p with
  | nil => simp only [vkAlgPoly1Scale, List.map_nil, vkAlgEvalPoly1Real, CReal.mul_zero]
  | cons c cs ih =>
    change vkAlgEvalPoly1Real ((s * c) :: vkAlgPoly1Scale s cs) x =
      CReal.ofRat (s : Rat) * vkAlgEvalPoly1Real (c :: cs) x
    simp only [vkAlgEvalPoly1Real, vkAlg_ofInt_mul, ih]; grind

public theorem vkAlgEvalPoly1Real_mul (a b : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Mul a b) x =
      vkAlgEvalPoly1Real a x * vkAlgEvalPoly1Real b x := by
  induction a with
  | nil => simp only [vkAlgPoly1Mul, vkAlgEvalPoly1Real, CReal.zero_mul]
  | cons a0 as ih =>
    simp only [vkAlgPoly1Mul, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_scale,
      vkAlgEvalPoly1Real, ih]
    have hz : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
    rw [hz]; grind

public theorem vkAlgEvalPoly1Real_shift (k : Nat) (p : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Shift k p) x = vkAlgRealPow x k * vkAlgEvalPoly1Real p x := by
  induction k with
  | zero => simp only [vkAlgPoly1Shift, vkAlgRealPow, CReal.one_mul]
  | succ m ih =>
    simp only [vkAlgPoly1Shift, vkAlgRealPow, vkAlgEvalPoly1Real, ih]
    have hz : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
    rw [hz, CReal.zero_add, CReal.mul_assoc]

private theorem vk_evalPoly1Real_append_zeros (p : List Int) (k : Nat) (x : CReal) :
    vkAlgEvalPoly1Real (p ++ List.replicate k 0) x = vkAlgEvalPoly1Real p x := by
  induction p with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, vkAlgEvalPoly1Real, ih, CReal.mul_zero, CReal.add_zero]; rfl
  | cons c cs ih =>
    simp only [List.cons_append, vkAlgEvalPoly1Real, ih]

public theorem vkAlgEvalPoly1Real_norm (p : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Norm p) x = vkAlgEvalPoly1Real p x := by
  have haux : ∀ l : List Int,
      vkAlgEvalPoly1Real (l.dropWhile (· == 0)).reverse x = vkAlgEvalPoly1Real l.reverse x := by
    intro l
    induction l with
    | nil => rfl
    | cons h t ih =>
      by_cases hz : (h == 0) = true
      · have hh : h = 0 := beq_iff_eq.mp hz
        subst hh
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
        rw [ih, show t.reverse ++ [0] = t.reverse ++ List.replicate 1 0 from rfl,
          vk_evalPoly1Real_append_zeros]
      · simp [hz]
  simpa [vkAlgPoly1Norm, List.reverse_reverse] using haux p.reverse

/-- **Exact Strictly-Positive-Multiplier Pseudo-Remainder Identity**:
at every reduction step with `c = |lc(B)| > 0`, `R' = |lc(B)| * R - (sgn(lc(B)) * r_top) * x^sh * B`
satisfies `c * R(x) = Q_step(x) * B(x) + R'(x)` identically over `CReal`! -/
public theorem vkAlg_pseudo_rem_identity (a b : List Int) (c : Int) (q r : List Int) (hc : 0 < c)
    (hid : ∀ x : CReal, CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real a x =
      vkAlgEvalPoly1Real q x * vkAlgEvalPoly1Real b x + vkAlgEvalPoly1Real r x)
    (rtop : Int) (sh : Nat) (hblc : vkAlgPoly1Lc b ≠ 0) :
    let lcAbs : Int := ((vkAlgPoly1Lc b).natAbs : Int)
    let qcoef : Int := vkAlgIntSign (vkAlgPoly1Lc b) * rtop
    let r' := vkAlgPoly1Sub (vkAlgPoly1Scale lcAbs r)
                (vkAlgPoly1Scale qcoef (vkAlgPoly1Shift sh b))
    let q' := vkAlgPoly1Add (vkAlgPoly1Scale lcAbs q)
                (vkAlgPoly1Scale qcoef (vkAlgPoly1Shift sh [1]))
    0 < lcAbs * c ∧
    (∀ x : CReal, CReal.ofRat ((lcAbs * c : Int) : Rat) * vkAlgEvalPoly1Real a x =
      vkAlgEvalPoly1Real q' x * vkAlgEvalPoly1Real b x + vkAlgEvalPoly1Real r' x) := by
  intro lcAbs qcoef r' q'
  have hlcPos : 0 < lcAbs := by dsimp [lcAbs]; omega
  refine ⟨Int.mul_pos hlcPos hc, fun x => ?_⟩
  have hax := hid x
  have hq' : vkAlgEvalPoly1Real q' x =
      CReal.ofRat (lcAbs : Rat) * vkAlgEvalPoly1Real q x +
      CReal.ofRat (qcoef : Rat) * vkAlgRealPow x sh := by
    dsimp [q']
    rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_scale,
      vkAlgEvalPoly1Real_shift]
    simp only [vkAlgEvalPoly1Real]
    have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
    rw [h1c, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
  have hr' : vkAlgEvalPoly1Real r' x =
      CReal.ofRat (lcAbs : Rat) * vkAlgEvalPoly1Real r x -
      CReal.ofRat (qcoef : Rat) * (vkAlgRealPow x sh * vkAlgEvalPoly1Real b x) := by
    dsimp [r']
    rw [vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_scale,
      vkAlgEvalPoly1Real_shift]
  rw [vkAlg_ofInt_mul, CReal.mul_assoc, hax, hq', hr']; grind

/-- **Exact PRS GCD Common-Root & Divisibility Theorem**: if `c * A = Q * B + R` (`c ≠ 0`), then
`A` and `B` have the exact same common roots as `B` and `R` over `CReal`, and any exact divisor
`G | A` transfers every root of `G` to `A`! -/
public theorem vkAlg_gcd_divides {a b q r g : List Int} {c : Int} (hc : c ≠ 0)
    (hrem : ∀ x : CReal, CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real a x =
      vkAlgEvalPoly1Real q x * vkAlgEvalPoly1Real b x + vkAlgEvalPoly1Real r x)
    (hga : vkAlgPoly1DividesReal g a) (hgb : vkAlgPoly1DividesReal g b) :
    (∀ x : CReal, (vkAlgEvalPoly1Real a x = 0 ∧ vkAlgEvalPoly1Real b x = 0) ↔
      (vkAlgEvalPoly1Real b x = 0 ∧ vkAlgEvalPoly1Real r x = 0)) ∧
    (∀ x : CReal, vkAlgEvalPoly1Real g x = 0 →
      vkAlgEvalPoly1Real a x = 0 ∧ vkAlgEvalPoly1Real b x = 0) := by
  have hcne : CReal.ofRat (c : Rat) ≠ (0 : CReal) := vkAlg_ofInt_ne_zero hc
  refine ⟨fun x => ?_, fun x hgx => ?_⟩
  · constructor
    · rintro ⟨ha0, hb0⟩
      have h1 := hrem x
      rw [ha0, hb0, CReal.mul_zero, CReal.mul_zero, CReal.zero_add] at h1
      exact ⟨hb0, h1.symm⟩
    · rintro ⟨hb0, hr0⟩
      have h1 := hrem x
      rw [hb0, hr0, CReal.mul_zero, CReal.add_zero] at h1
      rcases CReal.mul_eq_zero_iff.mp h1 with h0 | ha0
      · exact absurd h0 hcne
      · exact ⟨ha0, hb0⟩
  · obtain ⟨ca, qa, hca, haeq⟩ := hga
    obtain ⟨cb, qb, hcb, hbeq⟩ := hgb
    have ha1 := haeq x; rw [hgx, CReal.mul_zero] at ha1
    have hb1 := hbeq x; rw [hgx, CReal.mul_zero] at hb1
    exact ⟨(CReal.mul_eq_zero_iff.mp ha1).resolve_left (vkAlg_ofInt_ne_zero hca),
      (CReal.mul_eq_zero_iff.mp hb1).resolve_left (vkAlg_ofInt_ne_zero hcb)⟩

/-- Noncomputable Horner evaluation of a real-coefficient polynomial `List CReal` at `x : CReal`.
Kept `noncomputable` so `audit_axioms --strict-std3` never sees `@[csimp]` IR from `Flint`. -/
@[expose] public noncomputable def vkEvalRealPoly : List CReal → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: cs, x => c + x * vkEvalRealPoly cs x

private noncomputable def vkRuffiniReal : List CReal → CReal → List CReal × CReal
  | [], _ => ([], (0 : CReal))
  | [c], _ => ([], c)
  | c :: cs, r =>
    let res := vkRuffiniReal cs r
    (res.2 :: res.1, c + r * res.2)

private theorem vkRuffiniReal_rem (p : List CReal) (r : CReal) :
    (vkRuffiniReal p r).2 = vkEvalRealPoly p r := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [vkRuffiniReal, vkEvalRealPoly, CReal.mul_zero, CReal.add_zero]
    | cons d ds =>
      change c + r * (vkRuffiniReal (d :: ds) r).2 = c + r * vkEvalRealPoly (d :: ds) r
      rw [ih]

private theorem vkRuffiniReal_eval (p : List CReal) (r x : CReal) :
    vkEvalRealPoly p x =
      (x - r) * vkEvalRealPoly (vkRuffiniReal p r).1 x + (vkRuffiniReal p r).2 := by
  induction p with
  | nil => simp [vkRuffiniReal, vkEvalRealPoly, CReal.mul_zero, CReal.add_zero]
  | cons c cs ih =>
    cases cs with
    | nil => simp [vkRuffiniReal, vkEvalRealPoly, CReal.mul_zero, CReal.add_zero, CReal.zero_add]
    | cons d ds =>
      change c + x * vkEvalRealPoly (d :: ds) x =
        (x - r) * ((vkRuffiniReal (d :: ds) r).2 +
          x * vkEvalRealPoly (vkRuffiniReal (d :: ds) r).1 x) +
        (c + r * (vkRuffiniReal (d :: ds) r).2)
      rw [ih]; grind

private theorem vkRuffiniReal_length {p : List CReal} (hp : p ≠ []) (r : CReal) :
    (vkRuffiniReal p r).1.length + 1 = p.length := by
  induction p with
  | nil => exact absurd rfl hp
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      change (vkRuffiniReal (d :: ds) r).1.length + 1 + 1 = (d :: ds).length + 1
      rw [ih (List.cons_ne_nil d ds)]

private theorem vkEvalRealPoly_factor_of_root {p : List CReal} {r : CReal} (hp : p ≠ [])
    (hroot : vkEvalRealPoly p r = 0) :
    ∃ q : List CReal, q.length + 1 = p.length ∧
      ∀ x : CReal, vkEvalRealPoly p x = (x - r) * vkEvalRealPoly q x := by
  refine ⟨(vkRuffiniReal p r).1, vkRuffiniReal_length hp r, fun x => ?_⟩
  have h := vkRuffiniReal_eval p r x
  rwa [vkRuffiniReal_rem, hroot, CReal.add_zero] at h

private theorem vkEvalRealPoly_eq_zero_of_all_zero {p : List CReal}
    (h : ∀ c ∈ p, c = 0) (x : CReal) : vkEvalRealPoly p x = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [vkEvalRealPoly, h a (List.mem_cons_self ..),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), CReal.mul_zero, CReal.add_zero]

private noncomputable def vkNatPts (s : Nat) : Nat → List CReal
  | 0 => []
  | k + 1 => CReal.ofRat ((s + 1 : Nat) : Rat) :: vkNatPts (s + 1) k

private theorem vkNatPts_length (s k : Nat) : (vkNatPts s k).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ m ih => simp [vkNatPts, ih]

private theorem vkNatPts_mem {s k : Nat} {y : CReal} (hy : y ∈ vkNatPts s k) :
    ∃ j : Nat, s ≤ j ∧ y = CReal.ofRat ((j + 1 : Nat) : Rat) := by
  induction k generalizing s with
  | zero => simp [vkNatPts] at hy
  | succ m ih =>
    simp only [vkNatPts, List.mem_cons] at hy
    rcases hy with rfl | h
    · exact ⟨s, Nat.le_refl _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih h; exact ⟨j, by omega, rfl⟩

private theorem vkNatPts_pw (s k : Nat) : PairwiseNe (vkNatPts s k) := by
  induction k generalizing s with
  | zero => trivial
  | succ m ih =>
    refine ⟨fun y hy heq => ?_, ih (s + 1)⟩
    obtain ⟨j, hj, rfl⟩ := vkNatPts_mem hy
    have hnat := Rat.natCast_inj.mp (CReal.ofRat_inj.mp heq); omega

/-- Root-count bound (`noncomputable`, `0` `@[csimp]` IR): if `p : List CReal` vanishes at
`rs.length ≥ p.length` pairwise distinct points, then every coefficient of `p` is `0`. -/
public theorem vkEvalRealPoly_eq_zero_of_too_many_roots (p : List CReal) (rs : List CReal)
    (hnd : PairwiseNe rs) (hlen : p.length ≤ rs.length)
    (hroots : ∀ r ∈ rs, vkEvalRealPoly p r = 0) :
    ∀ c ∈ p, c = 0 := by
  suffices hmain : ∀ (n : Nat) (p rs : List CReal), p.length ≤ n → PairwiseNe rs →
      p.length ≤ rs.length → (∀ r ∈ rs, vkEvalRealPoly p r = 0) → ∀ c ∈ p, c = 0 from
    hmain p.length p rs (Nat.le_refl _) hnd hlen hroots
  intro n; induction n with
  | zero =>
    intro p _ hpn _ _ _ c hc
    cases p with
    | nil => simp at hc
    | cons _ _ => simp at hpn
  | succ k ih =>
    intro p rs hpn hnd hlen hroots
    cases p with
    | nil => intro _ hc; simp at hc
    | cons a as =>
      cases rs with
      | nil => simp at hlen
      | cons r rs' =>
        obtain ⟨q, hqlen, hqeval⟩ :=
          vkEvalRealPoly_factor_of_root (p := a :: as) (by simp) (hroots r (by simp))
        have hq_roots : ∀ r' ∈ rs', vkEvalRealPoly q r' = 0 := by
          intro r' hr'
          have h0 := hroots r' (by simp [hr']); rw [hqeval r'] at h0
          cases CReal.mul_eq_zero_iff.mp h0 with
          | inl hsub => exact absurd (CReal.sub_eq_zero_iff.mp hsub).symm (hnd.1 r' hr')
          | inr hq0 => exact hq0
        have hq0 : ∀ c ∈ q, c = 0 :=
          ih q rs' (by simp at hpn hqlen; omega) hnd.2 (by simp at hlen hqlen; omega) hq_roots
        have hpeval0 : ∀ x : CReal, vkEvalRealPoly (a :: as) x = 0 := fun x => by
          rw [hqeval x, vkEvalRealPoly_eq_zero_of_all_zero hq0 x, CReal.mul_zero]
        have ha0 : a = 0 := by
          have := hpeval0 0
          simp [vkEvalRealPoly, CReal.zero_mul, CReal.add_zero] at this; exact this
        have has_roots : ∀ y ∈ vkNatPts 0 as.length, vkEvalRealPoly as y = 0 := by
          intro y hy
          obtain ⟨j, _, rfl⟩ := vkNatPts_mem hy
          have h := hpeval0 (CReal.ofRat ((j + 1 : Nat) : Rat))
          simp only [vkEvalRealPoly, ha0, CReal.zero_add] at h
          have hne : CReal.ofRat ((j + 1 : Nat) : Rat) ≠ 0 := fun h0 => by
            have := CReal.ofRat_inj.mp h0
            have hpos : (0 : Rat) < ((j + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos j)
            exact absurd this (Rat.ne_of_gt hpos)
          exact (CReal.mul_eq_zero_iff.mp h).resolve_left hne
        have has0 : ∀ c ∈ as, c = 0 :=
          ih as (vkNatPts 0 as.length) (by simp at hpn; omega) (vkNatPts_pw 0 as.length)
            (by rw [vkNatPts_length]; exact Nat.le_refl _) has_roots
        intro c hc; simp only [List.mem_cons] at hc
        rcases hc with rfl | hcas
        · exact ha0
        · exact has0 c hcas

public theorem vkAlg_eval_eq_evalRealPoly (p : List Int) (x : CReal) :
    vkAlgEvalPoly1Real p x = vkEvalRealPoly (p.map fun (c : Int) => CReal.ofRat (c : Rat)) x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [vkAlgEvalPoly1Real, List.map_cons, vkEvalRealPoly, ih]

private theorem vk_derivAux_eval_shift (idx : Nat) (p : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1DerivAux (idx + 1) p) x =
      vkAlgEvalPoly1Real (vkAlgPoly1DerivAux idx p) x + vkAlgEvalPoly1Real p x := by
  induction p generalizing idx with
  | nil => simp only [vkAlgPoly1DerivAux, vkAlgEvalPoly1Real, CReal.add_zero]
  | cons c cs ih =>
    simp only [vkAlgPoly1DerivAux, vkAlgEvalPoly1Real, ih (idx + 1)]
    have h1 : (((idx + 1 : Nat) : Int) * c) = ((idx : Int) * c) + c := by
      rw [Int.natCast_add, Int.add_mul]; simp
    rw [h1, vkAlg_ofInt_add]; grind

private theorem vk_taylor_deriv (p : List Int) (r : CReal) :
    ∃ q : List CReal,
      (∀ x : CReal, vkAlgEvalPoly1Real p x - vkAlgEvalPoly1Real p r =
        (x - r) * vkEvalRealPoly q x) ∧
      vkEvalRealPoly q r = vkAlgEvalPoly1Real (vkAlgPoly1Deriv p) r := by
  have haux : ∀ l : List Int,
      ∃ q : List CReal,
        (∀ x : CReal, vkAlgEvalPoly1Real l x - vkAlgEvalPoly1Real l r =
          (x - r) * vkEvalRealPoly q x) ∧
        vkEvalRealPoly q r = vkAlgEvalPoly1Real
          (match l with | [] => [] | _ :: rest => vkAlgPoly1DerivAux 1 rest) r := by
    intro l
    induction l with
    | nil =>
      refine ⟨[], fun x => ?_, rfl⟩
      simp only [vkAlgEvalPoly1Real, vkEvalRealPoly, CReal.sub_self, CReal.mul_zero]
    | cons c rest ih =>
      obtain ⟨q, hq, hqr⟩ := ih
      cases rest with
      | nil =>
        refine ⟨[], fun x => ?_, rfl⟩
        simp only [vkAlgEvalPoly1Real, vkEvalRealPoly, CReal.mul_zero, CReal.add_zero,
          CReal.sub_self]
      | cons c1 tail =>
        refine ⟨(vkAlgEvalPoly1Real (c1 :: tail) r) :: q, fun x => ?_, ?_⟩
        · change CReal.ofRat (c : Rat) + x * vkAlgEvalPoly1Real (c1 :: tail) x -
              (CReal.ofRat (c : Rat) + r * vkAlgEvalPoly1Real (c1 :: tail) r) =
              (x - r) * (vkAlgEvalPoly1Real (c1 :: tail) r + x * vkEvalRealPoly q x)
          have hx := hq x
          have h1 : x * vkAlgEvalPoly1Real (c1 :: tail) x -
              r * vkAlgEvalPoly1Real (c1 :: tail) r =
              (x - r) * vkAlgEvalPoly1Real (c1 :: tail) r +
              x * (vkAlgEvalPoly1Real (c1 :: tail) x - vkAlgEvalPoly1Real (c1 :: tail) r) := by
            grind
          have h2 : CReal.ofRat (c : Rat) + x * vkAlgEvalPoly1Real (c1 :: tail) x -
              (CReal.ofRat (c : Rat) + r * vkAlgEvalPoly1Real (c1 :: tail) r) =
              x * vkAlgEvalPoly1Real (c1 :: tail) x - r * vkAlgEvalPoly1Real (c1 :: tail) r := by
            grind
          rw [h2, h1, hx]; grind
        · simp only [vkEvalRealPoly, hqr, vkAlgPoly1DerivAux]
          simp only [vkAlgEvalPoly1Real, vk_derivAux_eval_shift 1 tail r]
          have h1 : ((1 : Nat) : Int) * c1 = c1 := by omega
          rw [h1]; grind
  obtain ⟨q, hq, hqr⟩ := haux p
  refine ⟨q, hq, ?_⟩
  cases p with
  | nil => exact hqr
  | cons c rest =>
    unfold vkAlgPoly1Deriv
    rw [vkAlgEvalPoly1Real_norm]; exact hqr

/-- Continuity of any `vkEvalRealPoly l` at `r : CReal`. -/
public theorem vkAlg_evalRealPoly_cont (l : List CReal) (r : CReal) :
    ∀ ε : CReal, (0 : CReal) < ε →
      ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ t : CReal, r - δ < t → t < r + δ →
        vkEvalRealPoly l r - ε < vkEvalRealPoly l t ∧
        vkEvalRealPoly l t < vkEvalRealPoly l r + ε := by
  induction l with
  | nil =>
    intro ε hε; refine ⟨(1 : CReal), vkAlg_zero_lt_one, fun t _ _ => ?_⟩
    simp only [vkEvalRealPoly]; exact ⟨by grind, by grind⟩
  | cons a rest ih =>
    intro ε hε
    let rr : CReal := vkEvalRealPoly rest r
    haveI := Classical.propDecidable
    let bR : CReal := (if (0 : CReal) ≤ r then r else -r) + (1 : CReal)
    let bVal : CReal := (if (0 : CReal) ≤ rr then rr else -rr) + (2 : CReal)
    let M : CReal := bR + bVal
    have hM1 : (1 : CReal) < M := by dsimp [M, bR, bVal]; split <;> split <;> grind
    have hMpos : (0 : CReal) < M := by grind
    have h2Mpos : (0 : CReal) < (2 : CReal) * M := by grind
    have heps1 : (0 : CReal) < ε / ((2 : CReal) * M) := vkAlg_div_pos hε h2Mpos
    let ε' : CReal := if ε / ((2 : CReal) * M) < (1 : CReal) then ε / ((2 : CReal) * M) else 1
    have hε'pos : (0 : CReal) < ε' := by dsimp [ε']; split; exact heps1; exact vkAlg_zero_lt_one
    have hε'le1 : ε' ≤ (1 : CReal) := by dsimp [ε']; split <;> grind
    have hε'leE : ε' ≤ ε / ((2 : CReal) * M) := by dsimp [ε']; split <;> grind
    obtain ⟨δ1, hδ1pos, hδ1⟩ := ih ε' hε'pos
    let δ : CReal := if δ1 < ε' then δ1 else ε'
    have hδpos : (0 : CReal) < δ := by dsimp [δ]; split <;> assumption
    have hδle1 : δ ≤ δ1 := by dsimp [δ]; split <;> grind
    have hδleE : δ ≤ ε' := by dsimp [δ]; split <;> grind
    refine ⟨δ, hδpos, fun t ht1 ht2 => ?_⟩
    have hrestB := hδ1 t (by grind) (by grind)
    have hdt : -ε' < t - r ∧ t - r < ε' := ⟨by grind, by grind⟩
    have hdr : -ε' < vkEvalRealPoly rest t - rr ∧ vkEvalRealPoly rest t - rr < ε' := by
      dsimp [rr]; exact ⟨by grind, by grind⟩
    have hrtBd : -bVal < vkEvalRealPoly rest t ∧ vkEvalRealPoly rest t < bVal := by
      dsimp [bVal, rr]; split <;> grind
    have hrBd : -bR < r ∧ r < bR := by dsimp [bR]; split <;> grind
    have hmulAbs : ∀ (u v B C : CReal), (0 : CReal) < B → (0 : CReal) < C →
        -B < u → u < B → -C < v → v < C → -(B * C) < u * v ∧ u * v < B * C := by
      intro u v B C hB hC hu1 hu2 hv1 hv2
      have hBC : (0 : CReal) < B * C := by
        have := vkAlg_mul_lt_of_pos_left hC hB; rwa [CReal.mul_zero] at this
      rcases CReal.le_total 0 u with hu0 | hu0 <;> rcases CReal.le_total 0 v with hv0 | hv0
      · have h0 : (0 : CReal) ≤ u * v := by
          have := CReal.mul_le_mul_of_nonneg_left hv0 hu0; rwa [CReal.mul_zero] at this
        have ha := CReal.mul_le_mul_of_nonneg_left hv2.1 hu0
        have hb := vkAlg_mul_lt_of_pos_right hu2 hC
        exact ⟨by grind, (vkAlg_lt_iff _ _).mpr ⟨CReal.le_trans ha hb.1, fun h =>
          (vkAlg_lt_iff _ _).mp hb |>.2 (CReal.le_trans h ha)⟩⟩
      · have h0 : u * v ≤ (0 : CReal) := by
          have := CReal.mul_le_mul_of_nonneg_left hv0 hu0; rwa [CReal.mul_zero] at this
        have ha := CReal.mul_le_mul_of_nonneg_left (by grind : -v ≤ C) hu0
        have hb := vkAlg_mul_lt_of_pos_right hu2 hC
        have hlt : u * (-v) < B * C := (vkAlg_lt_iff _ _).mpr ⟨CReal.le_trans ha hb.1, fun h =>
          (vkAlg_lt_iff _ _).mp hb |>.2 (CReal.le_trans h ha)⟩
        rw [CReal.mul_neg] at hlt; exact ⟨by grind, by grind⟩
      · have h0 : u * v ≤ (0 : CReal) := by
          have := CReal.mul_le_mul_of_nonneg_right hu0 hv0; rwa [CReal.zero_mul] at this
        have ha := CReal.mul_le_mul_of_nonneg_left hv2.1 (by grind : (0 : CReal) ≤ -u)
        have hb := vkAlg_mul_lt_of_pos_right (by grind : -u < B) hC
        have hlt : (-u) * v < B * C := (vkAlg_lt_iff _ _).mpr ⟨CReal.le_trans ha hb.1, fun h =>
          (vkAlg_lt_iff _ _).mp hb |>.2 (CReal.le_trans h ha)⟩
        rw [CReal.neg_mul] at hlt; exact ⟨by grind, by grind⟩
      · have h0 : (0 : CReal) ≤ (-u) * (-v) := by
          have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ -v)
            (by grind : (0 : CReal) ≤ -u)
          rwa [CReal.mul_zero] at this
        have ha := CReal.mul_le_mul_of_nonneg_left (by grind : -v ≤ C)
          (by grind : (0 : CReal) ≤ -u)
        have hb := vkAlg_mul_lt_of_pos_right (by grind : -u < B) hC
        have hlt : (-u) * (-v) < B * C := (vkAlg_lt_iff _ _).mpr ⟨CReal.le_trans ha hb.1, fun h =>
          (vkAlg_lt_iff _ _).mp hb |>.2 (CReal.le_trans h ha)⟩
        have heq : (-u) * (-v) = u * v := by grind
        rw [heq] at h0 hlt; exact ⟨by grind, hlt⟩
    have hbVpos : (0 : CReal) < bVal := by dsimp [bVal]; split <;> grind
    have hbRpos : (0 : CReal) < bR := by dsimp [bR]; split <;> grind
    have hterm1 := hmulAbs _ _ ε' bVal hε'pos hbVpos hdt.1 hdt.2 hrtBd.1 hrtBd.2
    have hterm2 := hmulAbs _ _ bR ε' hbRpos hε'pos hrBd.1 hrBd.2 hdr.1 hdr.2
    have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
    have hsumB : ε' * bVal + bR * ε' ≤ ε / (2 : CReal) := by
      have h1 : ε' * bVal + bR * ε' = ε' * M := by dsimp [M]; grind
      rw [h1]
      have h2 := CReal.mul_le_mul_of_nonneg_right hε'leE hMpos.1
      have hMne : M ≠ 0 := hMpos.2.symm
      have h2Mne : (2 : CReal) * M ≠ 0 := fun h0 =>
        (CReal.mul_eq_zero_iff.mp h0).elim h2ne hMne
      have hinvMul : ((2 : CReal) * M)⁻¹ * M = (2 : CReal)⁻¹ := by
        have h := congrArg (· * (2 : CReal)⁻¹) (CReal.inv_mul_cancel h2Mne)
        rw [CReal.one_mul, CReal.mul_assoc, CReal.mul_comm (2 : CReal) M, CReal.mul_assoc,
          CReal.mul_inv_cancel h2ne, CReal.mul_one] at h
        rwa [CReal.mul_comm M (2 : CReal)] at h
      have h3 : (ε / ((2 : CReal) * M)) * M = ε / (2 : CReal) := by
        rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.mul_assoc, hinvMul]
      rwa [h3] at h2
    have hhalfLt : ε / (2 : CReal) < ε := by
      have hmul := vkAlg_mul_lt_of_pos_left (by grind : (1 : CReal) < (2 : CReal))
        (vkAlg_div_pos hε vkAlg_zero_lt_two)
      rw [CReal.mul_one, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel h2ne,
        CReal.mul_one] at hmul
      rwa [CReal.div_eq_mul_inv]
    simp only [vkEvalRealPoly]
    have hdiff : a + t * vkEvalRealPoly rest t - (a + r * rr) =
        (t - r) * vkEvalRealPoly rest t + r * (vkEvalRealPoly rest t - rr) := by grind
    have hlt1 :
        -(ε / (2 : CReal)) < (t - r) * vkEvalRealPoly rest t + r * (vkEvalRealPoly rest t - rr) :=
      by grind
    have hlt2 :
        (t - r) * vkEvalRealPoly rest t + r * (vkEvalRealPoly rest t - rr) < ε / (2 : CReal) :=
      by grind
    dsimp [rr] at hdiff; exact ⟨by grind, by grind⟩

public theorem vkAlg_evalPoly1Real_cont (p : List Int) (r : CReal) (ε : CReal)
    (hε : (0 : CReal) < ε) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ t : CReal, r - δ < t → t < r + δ →
      vkAlgEvalPoly1Real p r - ε < vkAlgEvalPoly1Real p t ∧
      vkAlgEvalPoly1Real p t < vkAlgEvalPoly1Real p r + ε := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    vkAlg_evalRealPoly_cont (p.map fun (c : Int) => CReal.ofRat (c : Rat)) r ε hε
  refine ⟨δ, hδpos, fun t ht1 ht2 => ?_⟩
  rw [vkAlg_eval_eq_evalRealPoly, vkAlg_eval_eq_evalRealPoly]
  exact hδ t ht1 ht2

/-- **Exact Square-Free Root Preservation & Simplicity Theorem (`vkAlg_squarefree_same_roots`)**:
for any factorization `c * P = G * SF` (`c ≠ 0`) where `∀ r, P(r) = 0 → G(r) = 0 → SF(r) = 0`:
1. `SF` and `P` have the **EXACT SAME REAL ROOT SET** over `CReal` (`SF(r) = 0 ↔ P(r) = 0`);
2. Every real root `r` of `SF` with `SF'(r) ≠ 0` has a strict local sign-crossing neighborhood
   `(r - δ, r + δ)` where `SF` changes sign from `-sgn(SF'(r))` to `+sgn(SF'(r))`! -/
public theorem vkAlg_squarefree_same_roots {p g sf : List Int} {c : Int} (hc : c ≠ 0)
    (hfac : ∀ x : CReal, CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real p x =
      vkAlgEvalPoly1Real g x * vkAlgEvalPoly1Real sf x)
    (hcov : ∀ r : CReal, vkAlgEvalPoly1Real p r = 0 → vkAlgEvalPoly1Real g r = 0 →
      vkAlgEvalPoly1Real sf r = 0) :
    (∀ r : CReal, vkAlgEvalPoly1Real sf r = 0 ↔ vkAlgEvalPoly1Real p r = 0) ∧
    (∀ r : CReal, vkAlgEvalPoly1Real sf r = 0 →
      vkAlgEvalPoly1Real (vkAlgPoly1Deriv sf) r ≠ 0 →
      ∃ δ : CReal, (0 : CReal) < δ ∧
        (∀ t : CReal, r - δ < t → t < r →
          vkAlgEvalPoly1Real sf t * vkAlgEvalPoly1Real (vkAlgPoly1Deriv sf) r < (0 : CReal)) ∧
        (∀ t : CReal, r < t → t < r + δ →
          (0 : CReal) < vkAlgEvalPoly1Real sf t * vkAlgEvalPoly1Real (vkAlgPoly1Deriv sf) r)) := by
  have hcne := vkAlg_ofInt_ne_zero hc
  refine ⟨fun r => ?_, fun r hsr hdsr => ?_⟩
  · constructor
    · intro hsf0
      have h1 := hfac r; rw [hsf0, CReal.mul_zero] at h1
      exact (CReal.mul_eq_zero_iff.mp h1).resolve_left hcne
    · intro hp0
      have h1 := hfac r; rw [hp0, CReal.mul_zero] at h1
      rcases CReal.mul_eq_zero_iff.mp h1.symm with hg0 | hsf0
      · exact hcov r hp0 hg0
      · exact hsf0
  · obtain ⟨q, hq, hqr⟩ := vk_taylor_deriv sf r
    let d := vkAlgEvalPoly1Real (vkAlgPoly1Deriv sf) r
    have hdne : d ≠ 0 := hdsr
    haveI := Classical.propDecidable
    let eps : CReal := (if (0 : CReal) < d then d else -d) / (2 : CReal)
    have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
    have habsPos : (0 : CReal) < (if (0 : CReal) < d then d else -d) := by
      split
      · assumption
      · rename_i hnd
        rcases CReal.le_total 0 d with hge | hle
        · exact absurd ⟨hge, hdne.symm⟩ hnd
        · exact (vkAlg_lt_iff 0 (-d)).mpr ⟨by grind, fun h => hdne (by grind)⟩
    have hepsPos : (0 : CReal) < eps := vkAlg_div_pos habsPos vkAlg_zero_lt_two
    obtain ⟨δ, hδpos, hδ⟩ := vkAlg_evalRealPoly_cont q r eps hepsPos
    have hqdPos : ∀ t : CReal, r - δ < t → t < r + δ → (0 : CReal) < vkEvalRealPoly q t * d := by
      intro t ht1 ht2
      have hqt := hδ t ht1 ht2
      rw [hqr] at hqt
      rcases CReal.le_total 0 d with hge | hle
      · have hdpos : (0 : CReal) < d := ⟨hge, hdne.symm⟩
        have hqpos : (0 : CReal) < vkEvalRealPoly q t := by
          have hepsEq : eps = d / (2 : CReal) := by dsimp [eps]; simp [hdpos]
          rw [hepsEq] at hqt
          have hhalf : d / (2 : CReal) < d := by
            have := vkAlg_mul_lt_of_pos_left (by grind : (1 : CReal) < (2 : CReal))
              (vkAlg_div_pos hdpos vkAlg_zero_lt_two)
            grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
          grind
        have := vkAlg_mul_lt_of_pos_right hqpos hdpos; rwa [CReal.zero_mul] at this
      · have hdneg : d < (0 : CReal) := ⟨hle, hdne⟩
        have hnd : ¬ (0 : CReal) < d := fun h => hdne (CReal.le_antisymm hle h.1)
        have hqneg : vkEvalRealPoly q t < (0 : CReal) := by
          have hepsEq : eps = (-d) / (2 : CReal) := by dsimp [eps]; simp [hnd]
          rw [hepsEq] at hqt
          have hhalf : (-d) / (2 : CReal) < -d := by
            have hndpos : (0 : CReal) < -d := by grind
            have := vkAlg_mul_lt_of_pos_left (by grind : (1 : CReal) < (2 : CReal))
              (vkAlg_div_pos hndpos vkAlg_zero_lt_two)
            grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
          grind
        have := vkAlg_mul_lt_of_pos_right (by grind : (0 : CReal) < -vkEvalRealPoly q t)
          (by grind : (0 : CReal) < -d)
        rw [CReal.zero_mul] at this
        have heq : (-vkEvalRealPoly q t) * (-d) = vkEvalRealPoly q t * d := by grind
        rwa [heq] at this
    refine ⟨δ, hδpos, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
    · have hsfT : vkAlgEvalPoly1Real sf t = (t - r) * vkEvalRealPoly q t := by
        have := hq t; rw [hsr, CReal.sub_zero] at this; exact this
      rw [hsfT]
      have := vkAlg_mul_lt_of_pos_right (by grind : t - r < (0 : CReal)) (hqdPos t ht1 (by grind))
      rw [CReal.zero_mul] at this; rwa [CReal.mul_assoc]
    · have hsfT : vkAlgEvalPoly1Real sf t = (t - r) * vkEvalRealPoly q t := by
        have := hq t; rw [hsr, CReal.sub_zero] at this; exact this
      rw [hsfT]
      have := vkAlg_mul_lt_of_pos_right (by grind : (0 : CReal) < t - r) (hqdPos t (by grind) ht2)
      rw [CReal.zero_mul] at this; rwa [CReal.mul_assoc]

private theorem vk_twoPowInv_pos (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem vk_twoPowInv_zero : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero]; grind

private theorem vk_twoPowInv_succ (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ]; grind

private theorem vk_twoPowInv_mul_pow (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  induction k with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc, vk_twoPowInv_succ, Rat.pow_succ]; grind

private theorem vk_rat_le_two_pow (q : Rat) (_hq : 0 ≤ q) : ∃ s : Nat, q ≤ (2 : Rat) ^ s := by
  have hge1 : ∀ k : Nat, (1 : Rat) ≤ (2 : Rat) ^ k := fun k => by
    induction k with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ u ihu =>
      rw [Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_right ihu (by decide : (0 : Rat) ≤ 2); grind
  have hpow : ∀ m : Nat, (m : Rat) ≤ (2 : Rat) ^ m := by
    intro m; induction m with
    | zero => rw [Rat.pow_zero]; decide
    | succ k ih =>
      have := hge1 k
      rw [Rat.pow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  refine ⟨q.num.natAbs, Rat.le_trans ?_ (hpow q.num.natAbs)⟩
  rw [Rat.le_iff]
  change q.num * ((q.num.natAbs : Rat).den : Int) ≤ (q.num.natAbs : Rat).num * (q.den : Int)
  have h1 : (q.num.natAbs : Rat).num = (q.num.natAbs : Int) := rfl
  have h2 : (q.num.natAbs : Rat).den = 1 := rfl
  rw [h1, h2, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
  have hle : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
  have hmul : (q.num.natAbs : Int) * 1 ≤ (q.num.natAbs : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (by exact_mod_cast q.den_pos) (Int.natCast_nonneg _)
  omega

private noncomputable def vkBisectZ (p : List Int) (a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b)
  | k + 1 =>
    let iv := vkBisectZ p a b k
    let mid := (iv.1 + iv.2) / 2
    letI := Classical.propDecidable
    if vkAlgEvalPoly1Real p (CReal.ofRat mid) ≤ (0 : CReal) then (mid, iv.2) else (iv.1, mid)

/-- Self-contained `noncomputable` IVT for `vkAlgEvalPoly1Real p` on `[a, b]` (`0` `@[csimp]`). -/
public theorem vkAlg_poly_ivt_rat (p : List Int) {a b : Rat} (hab : a < b)
    (ha : vkAlgEvalPoly1Real p (CReal.ofRat a) ≤ (0 : CReal))
    (hb : (0 : CReal) ≤ vkAlgEvalPoly1Real p (CReal.ofRat b)) :
    ∃ r : CReal, CReal.ofRat a ≤ r ∧ r ≤ CReal.ofRat b ∧ vkAlgEvalPoly1Real p r = (0 : CReal) := by
  have hab_le : a ≤ b := Rat.le_of_lt hab
  have hinv : ∀ k, (vkBisectZ p a b k).1 ≤ (vkBisectZ p a b k).2 ∧
      vkAlgEvalPoly1Real p (CReal.ofRat (vkBisectZ p a b k).1) ≤ (0 : CReal) ∧
      (0 : CReal) ≤ vkAlgEvalPoly1Real p (CReal.ofRat (vkBisectZ p a b k).2) := by
    intro k; induction k with
    | zero => exact ⟨hab_le, ha, hb⟩
    | succ m ih =>
      dsimp only [vkBisectZ]
      split
      · rename_i hle; exact ⟨by grind, hle, ih.2.2⟩
      · rename_i hgt
        exact ⟨by grind, ih.2.1, (CReal.le_total _ _).resolve_left hgt⟩
  have hwid : ∀ k, (vkBisectZ p a b k).2 - (vkBisectZ p a b k).1 = (b - a) * twoPowInv k := by
    intro k; induction k with
    | zero => simp [vkBisectZ, vk_twoPowInv_zero]
    | succ m ih =>
      dsimp only [vkBisectZ]; rw [vk_twoPowInv_succ]; split <;> grind
  have hstep : ∀ k, (vkBisectZ p a b k).1 ≤ (vkBisectZ p a b (k + 1)).1 ∧
      (vkBisectZ p a b (k + 1)).2 ≤ (vkBisectZ p a b k).2 := by
    intro k; have hi := hinv k; dsimp only [vkBisectZ]; split <;> grind
  have hnest : ∀ {i j}, i ≤ j →
      (vkBisectZ p a b i).1 ≤ (vkBisectZ p a b j).1 ∧
      (vkBisectZ p a b j).2 ≤ (vkBisectZ p a b i).2 := by
    intro i j hij; induction j with
    | zero => rw [Nat.le_zero.mp hij]; exact ⟨Rat.le_refl, Rat.le_refl⟩
    | succ m ih =>
      by_cases h : i = m + 1
      · subst h; exact ⟨Rat.le_refl, Rat.le_refl⟩
      · have h1 := ih (by omega); have h2 := hstep m
        exact ⟨Rat.le_trans h1.1 h2.1, Rat.le_trans h2.2 h1.2⟩
  obtain ⟨s, hs⟩ := vk_rat_le_two_pow (b - a) (by grind)
  let seq : RegSeq := {
    approx := fun n => (vkBisectZ p a b (n + s)).1
    regular := fun m n => by
      have hpair : ∀ i j, i ≤ j →
          ((vkBisectZ p a b (i + s)).1 - (vkBisectZ p a b (j + s)).1).abs ≤
            twoPowInv i + twoPowInv j := by
        intro i j hij
        have hn := hnest (show i + s ≤ j + s by omega)
        have hi := hinv (j + s); have hw := hwid (i + s)
        have hbd : (b - a) * twoPowInv (i + s) ≤ twoPowInv i := by
          have h1 := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt (vk_twoPowInv_pos (i + s)))
          rwa [vk_twoPowInv_mul_pow] at h1
        have habs : ((vkBisectZ p a b (i + s)).1 - (vkBisectZ p a b (j + s)).1).abs =
            (vkBisectZ p a b (j + s)).1 - (vkBisectZ p a b (i + s)).1 := by
          rw [Rat.abs_sub_comm, Rat.abs_of_nonneg (by grind)]
        have hj0 := Rat.le_of_lt (vk_twoPowInv_pos j); rw [habs]; grind
      rcases Nat.le_total m n with h | h
      · exact hpair m n h
      · rw [Rat.abs_sub_comm, Rat.add_comm]; exact hpair n m h }
  let r : CReal := Quotient.mk RegSeq.setoid seq
  have hbounds : ∀ k,
      CReal.ofRat (vkBisectZ p a b k).1 ≤ r ∧ r ≤ CReal.ofRat (vkBisectZ p a b k).2 := by
    intro k; let lo := (vkBisectZ p a b k).1; let hi := (vkBisectZ p a b k).2
    have hinvk := hinv k
    let bk : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, by grind⟩
    have hball : CReal.inBall r bk := by
      apply CReal.inBall_of_approx seq bk; intro n; dsimp only [bk, seq]
      have hnn := Rat.le_of_lt (vk_twoPowInv_pos n)
      have habsIff : ∀ x y : Rat, x.abs ≤ y ↔ -y ≤ x ∧ x ≤ y := fun x y => by
        constructor
        · intro h; by_cases hx : 0 ≤ x
          · rw [Rat.abs_of_nonneg hx] at h; grind
          · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx))] at h; grind
        · intro h; by_cases hx : 0 ≤ x
          · rw [Rat.abs_of_nonneg hx]; exact h.2
          · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx))]; grind
      rcases Nat.le_total k (n + s) with hle | hle
      · have hn := hnest hle; have hin := hinv (n + s)
        rw [habsIff]; grind
      · have hn := hnest hle; have hin := hinv (n + s); have hw := hwid (n + s)
        have hbd : (b - a) * twoPowInv (n + s) ≤ twoPowInv n := by
          have := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt (vk_twoPowInv_pos (n + s)))
          rwa [vk_twoPowInv_mul_pow] at this
        rw [habsIff]; grind
    have h1 := hball.1; have h2 := hball.2
    rw [show bk.mid - bk.rad = lo by dsimp [bk]; grind] at h1
    rw [show bk.mid + bk.rad = hi by dsimp [bk]; grind] at h2
    exact ⟨h1, h2⟩
  refine ⟨r, (hbounds 0).1, (hbounds 0).2, ?_⟩
  have hexSmall : ∀ δ : CReal, (0 : CReal) < δ →
      ∃ k : Nat, CReal.ofRat ((b - a) * twoPowInv k) < δ := fun δ hδ => by
    apply Classical.byContradiction; intro hall
    have hle : δ ≤ (0 : CReal) := by
      apply CReal.le_of_forall_add_twoPowInv (C := b - a) (by grind)
      intro n; rw [CReal.zero_add]
      apply Classical.byContradiction; intro hnot
      exact hall ⟨n, (vkAlg_lt_iff _ _).mpr ⟨(CReal.le_total _ _).resolve_left hnot, hnot⟩⟩
    exact (vkAlg_lt_iff _ _).mp hδ |>.2 hle
  apply Classical.byContradiction; intro hne
  rcases CReal.le_total (0 : CReal) (vkAlgEvalPoly1Real p r) with hge | hle
  · have hpos : (0 : CReal) < vkAlgEvalPoly1Real p r :=
      (vkAlg_lt_iff _ _).mpr ⟨hge, fun h => hne (CReal.le_antisymm h hge)⟩
    obtain ⟨δ, hδp, hδ⟩ := vkAlg_evalPoly1Real_cont p r (vkAlgEvalPoly1Real p r) hpos
    obtain ⟨k, hk⟩ := hexSmall δ hδp
    have ⟨hlo, hhi⟩ := hbounds k
    have hlt1 : r - δ < CReal.ofRat (vkBisectZ p a b k).1 := by
      have hw : CReal.ofRat (vkBisectZ p a b k).2 - CReal.ofRat (vkBisectZ p a b k).1 =
          CReal.ofRat ((b - a) * twoPowInv k) := by rw [← CReal.ofRat_sub, hwid]
      grind
    have hlt2 : CReal.ofRat (vkBisectZ p a b k).1 < r + δ := by grind
    have hposLo := (hδ _ hlt1 hlt2).1
    have hleLo := (hinv k).2.1; grind
  · have hneg : vkAlgEvalPoly1Real p r < (0 : CReal) :=
      (vkAlg_lt_iff _ _).mpr ⟨hle, fun h => hne (CReal.le_antisymm hle h)⟩
    obtain ⟨δ, hδp, hδ⟩ := vkAlg_evalPoly1Real_cont p r (-vkAlgEvalPoly1Real p r) (by grind)
    obtain ⟨k, hk⟩ := hexSmall δ hδp
    have ⟨hlo, hhi⟩ := hbounds k
    have hlt1 : r - δ < CReal.ofRat (vkBisectZ p a b k).2 := by grind
    have hlt2 : CReal.ofRat (vkBisectZ p a b k).2 < r + δ := by
      have hw : CReal.ofRat (vkBisectZ p a b k).2 - CReal.ofRat (vkBisectZ p a b k).1 =
          CReal.ofRat ((b - a) * twoPowInv k) := by rw [← CReal.ofRat_sub, hwid]
      grind
    have hnegHi := (hδ _ hlt1 hlt2).2
    have hgeHi := (hinv k).2.2; grind

#assert_std3 vkAlg_inv_one
#assert_std3 vkAlg_inv_inv
#assert_std3 vkAlg_ofRat_lt_iff
#assert_std3 vkAlg_lt_iff
#assert_std3 vkAlg_zero_lt_one
#assert_std3 vkAlg_zero_lt_two
#assert_std3 vkAlg_mul_lt_of_pos_left
#assert_std3 vkAlg_mul_lt_of_pos_right
#assert_std3 vkAlg_ofInt_add
#assert_std3 vkAlg_ofInt_sub
#assert_std3 vkAlg_ofInt_neg
#assert_std3 vkAlg_ofInt_mul
#assert_std3 vkAlg_ofInt_pos
#assert_std3 vkAlg_ofInt_ne_zero
#assert_std3 vkAlg_realPow_pos
#assert_std3 vkAlg_inv_pos
#assert_std3 vkAlg_div_pos
#assert_std3 vkAlgLimbsVal_append
#assert_std3 vkAlgLimbsVal_snoc
#assert_std3 vkAlgLimbsVal_lt_pow
#assert_std3 vkAlgLimbsVal_pos_of_top
#assert_std3 vkAlgNumSlice_length
#assert_std3 vkAlgNumSlice_getD
#assert_std3 vkAlgNumVal_mag_pos
#assert_std3 vkAlgNumVal_eq_zero_iff
#assert_std3 vkAlgNumVal_lt_zero_iff
#assert_std3 vkAlgNumVal_gt_zero_iff
#assert_std3 vkAlgNumVal_extends
#assert_std3 vkAlgLimbsVal_cmp_hi_to_lo
#assert_std3 vkAlg_ball_halfStep_sound
#assert_std3 vkAlg_ball_norm_sound
#assert_std3 vkAlg_ball_mul_sound
#assert_std3 vkAlg_ball_addInt_sound
#assert_std3 vkAlg_ball_eval_poly1_sound
#assert_std3 vkAlg_poly1_eval_rat_sgn_exact
#assert_std3 vkAlgEvalPoly1Real_add
#assert_std3 vkAlgEvalPoly1Real_neg
#assert_std3 vkAlgEvalPoly1Real_sub
#assert_std3 vkAlgEvalPoly1Real_scale
#assert_std3 vkAlgEvalPoly1Real_mul
#assert_std3 vkAlgEvalPoly1Real_shift
#assert_std3 vkAlgEvalPoly1Real_norm
#assert_std3 vkAlg_pseudo_rem_identity
#assert_std3 vkAlg_gcd_divides
#assert_std3 vkEvalRealPoly
#assert_std3 vkEvalRealPoly_eq_zero_of_too_many_roots
#assert_std3 vkAlg_eval_eq_evalRealPoly
#assert_std3 vkAlg_evalRealPoly_cont
#assert_std3 vkAlg_evalPoly1Real_cont
#assert_std3 vkAlg_squarefree_same_roots
#assert_std3 vkAlg_poly_ivt_rat

end LeanQbe.T.Examples.BRep.Proofs
