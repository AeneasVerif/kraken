/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Flagship `CReal³` Exactness Proof for Export 1 (`brep_nurbs_eval_rat_curve`)
  (`BRep/Proofs/NurbsSsiEvalMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`):
Proves `nurbs_eval_rat_curve_exact`: exact integer-scaled de Boor evaluation for degrees `1, 2, 3`
produces strictly positive `out.w > 0` and agrees identically with Cox-de Boor
`nurbsSsiCurveEvalCReal c (tNum / tDen)` in `CReal³`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `Lean.Grind.Field CReal` & Micro-Kit -/

private noncomputable def nsePowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * nsePowNC x n

private noncomputable def nseZPowNC (x : CReal) : Int → CReal
  | .ofNat n => nsePowNC x n
  | .negSucc n => (nsePowNC x (n + 1))⁻¹

private theorem nse_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem nse_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem nse_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem nse_zpow_neg (a : CReal) (n : Int) :
    nseZPowNC a (-n) = (nseZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact nse_inv_one.symm | succ _ => rfl
  | negSucc j => exact (nse_inv_inv (nsePowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨nsePowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨nseZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (nsePowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  ofNat_eq_natCast _ := rfl
  zsmul_natCast_eq_nsmul n a := by
    change CReal.ofRat ((n : Int) : Rat) * a = CReal.ofRat (n : Rat) * a; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  intCast_ofNat _ := rfl
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (nsePowNC a n)
  zpow_neg := nse_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private theorem nse_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun h => h1.2 (CReal.le_antisymm h1.1 (h ▸ h2))⟩
private theorem nse_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have hne : a ≠ 0 := fun h => ha.2 h.symm
  have h1 : a * a⁻¹ = 1 := CReal.mul_inv_cancel hne
  rcases CReal.le_total (0 : CReal) a⁻¹ with hge | hle
  · exact ⟨hge, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
  · have h2 := CReal.mul_le_mul_of_nonneg_left hle ha.1
    rw [h1, CReal.mul_zero] at h2
    have h01 : (0 : CReal) < 1 := (nse_ofRat_lt_iff 0 1).mpr (by decide)
    exact absurd (CReal.le_antisymm h01.1 h2) h01.2
private theorem nse_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  refine ⟨CReal.mul_le_mul_of_nonneg_right h.1 hc.1, fun heq => ?_⟩
  have h0 : (b - a) * c = 0 := by rw [CReal.sub_mul, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hba | hc0
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba).symm
  · exact hc.2 hc0.symm
private theorem nse_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a := by
  refine ⟨CReal.sub_nonneg_iff.mpr h.1, fun hz => h.2 (CReal.sub_eq_zero_iff.mp hz.symm).symm⟩

private theorem nse_ofI_add (a b : Int) :
    nurbsSsiCRealOfInt (a + b) = nurbsSsiCRealOfInt a + nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_add, CReal.ofRat_add]
private theorem nse_ofI_sub (a b : Int) :
    nurbsSsiCRealOfInt (a - b) = nurbsSsiCRealOfInt a - nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]
private theorem nse_ofI_mul (a b : Int) :
    nurbsSsiCRealOfInt (a * b) = nurbsSsiCRealOfInt a * nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]
private theorem nse_ofI_le {a b : Int} (h : a ≤ b) :
    nurbsSsiCRealOfInt a ≤ nurbsSsiCRealOfInt b :=
  (CReal.ofRat_le_iff _ _).mpr (by exact_mod_cast h)
private theorem nse_ofI_lt {a b : Int} (h : a < b) :
    nurbsSsiCRealOfInt a < nurbsSsiCRealOfInt b :=
  (nse_ofRat_lt_iff _ _).mpr (by exact_mod_cast h)
private theorem nse_ofI_pos {a : Int} (h : 0 < a) : (0 : CReal) < nurbsSsiCRealOfInt a :=
  nse_ofI_lt h
private theorem nse_ofI_ne_zero {a : Int} (h : a ≠ 0) : nurbsSsiCRealOfInt a ≠ 0 :=
  fun heq => h (by have := CReal.ofRat_inj.mp heq; exact_mod_cast this)

private theorem nse_cdiv_eq_div {a b : CReal} (h : b ≠ 0) : nurbsSsiCdiv a b = a / b := by
  unfold nurbsSsiCdiv; rw [ite_eq_right h]
private theorem nse_basis0_eq_one {u : Nat → CReal} {i : Nat} {t : CReal}
    (h : u i ≤ t ∧ t < u (i + 1)) : nurbsSsiBSplineBasis u 0 i t = 1 := by
  unfold nurbsSsiBSplineBasis; rw [ite_eq_left h]
private theorem nse_basis0_eq_zero {u : Nat → CReal} {i : Nat} {t : CReal}
    (h : ¬(u i ≤ t ∧ t < u (i + 1))) : nurbsSsiBSplineBasis u 0 i t = 0 := by
  unfold nurbsSsiBSplineBasis; rw [ite_eq_right h]

private theorem nse_div_cancel_left {c a b : CReal} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by grind

private theorem nse_div_div_cancel {a b d : CReal} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = (a / d) / (b / d) := by grind

private theorem nse_eq_of_mul_eq {x y d : CReal} (hd : d ≠ 0) (h : x * d = y * d) : x = y := by
  grind

private theorem nse_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by grind

private theorem nse_pos_combo (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  rcases Int.lt_or_eq_of_le ha with hp | hz
  · have := Int.mul_pos hp hx; have := Int.mul_nonneg hb (Int.le_of_lt hy); omega
  · rw [← hz, Int.zero_mul, Int.zero_add]; exact Int.mul_pos (by omega) hy

private theorem nse_knots_mono {c : NurbsSsiCurveModel} {mc : Nat} {cb wb : Int}
    (hc : NurbsSsiCurveValid c mc cb wb) :
    ∀ a b, a ≤ b → b < c.nCtrl + c.deg + 1 →
      nurbsSsiKnotAt c.knots a ≤ nurbsSsiKnotAt c.knots b := by
  intro a b hab hb
  induction b with
  | zero => rw [show a = 0 by omega]; exact Int.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact Int.le_refl _
    · exact Int.le_trans (ih (by omega) (by omega))
        ((hc.2.2.2.2.2.2.2.2.2.1 (b + 1) hb).2.2.2.2 (by omega))

private theorem nse_b0_span {u : Nat → CReal} {k n : Nat} {tC : CReal}
    (hmono : ∀ a b, a ≤ b → b ≤ n → u a ≤ u b) (hkn : k + 1 ≤ n)
    (hlo : u k ≤ tC) (hhi : tC < u (k + 1)) (i : Nat) (hi : i + 1 ≤ n) :
    nurbsSsiBSplineBasis u 0 i tC = if i = k then 1 else 0 := by
  by_cases hik : i = k
  · subst hik; rw [ite_eq_left rfl]; exact nse_basis0_eq_one ⟨hlo, hhi⟩
  · rw [ite_eq_right hik]
    apply nse_basis0_eq_zero
    rintro ⟨h1, h2⟩
    by_cases hlt : i < k
    · have hle := CReal.le_trans (hmono (i + 1) k (by omega) (by omega)) hlo
      exact h2.2 (CReal.le_antisymm h2.1 hle)
    · have hle := hmono (k + 1) i (by omega) (by omega)
      exact (nse_lt_of_lt_of_le hhi hle).2 (CReal.le_antisymm (nse_lt_of_lt_of_le hhi hle).1 h1)

/-- Generic summation collapse: when `g i = 0` outside `[k - d, k]`, `sumUpTo g (n - 1)` equals
the local `(d + 1)`-term sum! -/
private theorem nse_sum_local {n k d : Nat} (hdk : d ≤ k) (hkn : k < n) (g : Nat → CReal)
    (hzero : ∀ i, i < n → (i < k - d ∨ k < i) → g i = 0) :
    sumUpTo g (n - 1) = sumUpTo (fun j => g (k - d + j)) d := by
  have haux : ∀ m, m < n →
      sumUpTo g m =
        if m < k - d then 0
        else if m ≤ k then sumUpTo (fun j => g (k - d + j)) (m - (k - d))
        else sumUpTo (fun j => g (k - d + j)) d := by
    intro m hm
    induction m with
    | zero =>
      simp only [sumUpTo]
      by_cases h0 : 0 < k - d
      · rw [ite_eq_left h0, hzero 0 hm (Or.inl h0)]
      · have hkd : k - d = 0 := by omega
        rw [ite_eq_right h0, ite_eq_left (Nat.zero_le k)]
        simp only [Nat.zero_sub, sumUpTo, hkd, Nat.zero_add]
    | succ m ihm =>
      simp only [sumUpTo, ihm (by omega)]
      by_cases h1 : m + 1 < k - d
      · rw [ite_eq_left (show m < k - d by omega), ite_eq_left h1, hzero (m + 1) hm (Or.inl h1),
          CReal.add_zero]
      · rw [ite_eq_right h1]
        by_cases h2 : m + 1 ≤ k
        · rw [ite_eq_left h2]
          by_cases h0 : m < k - d
          · rw [ite_eq_left h0, CReal.zero_add, show m + 1 - (k - d) = 0 by omega]
            simp only [sumUpTo, show k - d + 0 = m + 1 by omega]
          · rw [ite_eq_right h0, ite_eq_left (show m ≤ k by omega),
              show m + 1 - (k - d) = (m - (k - d)) + 1 by omega]
            simp only [sumUpTo, show k - d + (m - (k - d) + 1) = m + 1 by omega]
        · rw [ite_eq_right h2, hzero (m + 1) hm (Or.inr (by omega)), CReal.add_zero]
          by_cases h0 : m < k - d
          · omega
          · rw [ite_eq_right h0]
            by_cases hmk : m ≤ k
            · rw [ite_eq_left hmk, show m - (k - d) = d by omega]
            · rw [ite_eq_right hmk]
  have h1 := haux (n - 1) (by omega)
  rw [ite_eq_right (show ¬(n - 1 < k - d) by omega)] at h1
  by_cases hle : n - 1 ≤ k
  · rw [ite_eq_left hle, show n - 1 - (k - d) = d by omega] at h1; exact h1
  · rw [ite_eq_right hle] at h1; exact h1

/-! ## 1. Exact Degree 1, Degree 2, & Degree 3 de Boor Proofs -/

private theorem nse_eval_deg1_exact {c : NurbsSsiCurveModel} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 16 65536 2048) (hdeg : c.deg = 1)
    (htd1 : 1 ≤ tDen) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let k := nurbsSsiFindSpan c tNum tDen
    let o := nurbsSsiEvalDeg1 c k tNum tDen
    0 < o.w ∧
    (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w) =
    nurbsSsiCurveEvalCReal c (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen) := by
  let k := nurbsSsiFindSpan c tNum tDen
  have hsp : c.deg ≤ k ∧ k < c.nCtrl ∧
      nurbsSsiKnotAt c.knots k < nurbsSsiKnotAt c.knots (k + 1) ∧
      tDen * nurbsSsiKnotAt c.knots k ≤ c.knotScale * tNum ∧
      (tNum < tDen → c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (k + 1)) ∧
      (tNum = tDen → k = c.nCtrl - 1 ∧ nurbsSsiKnotAt c.knots (k + 1) = c.knotScale) :=
    nurbsSsi_findSpan_spec (tNum := tNum) (tDen := tDen) hc (by omega) ht0 ht1
  have hmonoInt := nse_knots_mono hc
  obtain ⟨_, _, _, _, hdn, _, hks1, _, hctrl, _, _⟩ := hc
  let u : Nat → CReal := fun i => nurbsSsiCRealOfInt (nurbsSsiKnotAt c.knots i)
  have hmonoU : ∀ a b, a ≤ b → b ≤ c.nCtrl + c.deg → u a ≤ u b :=
    fun a b hab hb => nse_ofI_le (hmonoInt a b hab (by omega))
  have htdPos : (0 : CReal) < nurbsSsiCRealOfInt tDen := nse_ofI_pos (by omega)
  have htdNe : nurbsSsiCRealOfInt tDen ≠ 0 := fun z => htdPos.2 z.symm
  have hTauQLe : c.knotScale * tNum ≤ tDen * nurbsSsiKnotAt c.knots (k + 1) := by
    by_cases hteq : tNum = tDen
    · rw [hteq, (hsp.2.2.2.2.2 hteq).2]; grind
    · exact Int.le_of_lt (hsp.2.2.2.2.1 (by omega))
  have hA01Pos : 0 < (tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) +
      (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) := by
    have := Int.mul_pos (show 0 < tDen by omega)
      (show 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots k by omega)
    grind
  have hwPos : 0 < (nurbsSsiEvalDeg1 c k tNum tDen).w := by
    unfold nurbsSsiEvalDeg1
    exact nse_pos_combo _ _ _ _ (by omega) (by omega) hA01Pos
      (hctrl (k - 1) (by omega)).2.2.2.1 (hctrl k (by omega)).2.2.2.1
  refine ⟨hwPos, ?_⟩
  unfold nurbsSsiEvalDeg1 nurbsSsiCurveEvalCReal
  change
      (nurbsSsiCRealOfInt
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
              (nurbsSsiCtrlAt c.ctrl (k - 1)).wx +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
              (nurbsSsiCtrlAt c.ctrl k).wx) /
        nurbsSsiCRealOfInt
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
              (nurbsSsiCtrlAt c.ctrl (k - 1)).w +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
              (nurbsSsiCtrlAt c.ctrl k).w),
      nurbsSsiCRealOfInt
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
              (nurbsSsiCtrlAt c.ctrl (k - 1)).wy +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
              (nurbsSsiCtrlAt c.ctrl k).wy) /
        nurbsSsiCRealOfInt
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
              (nurbsSsiCtrlAt c.ctrl (k - 1)).w +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
              (nurbsSsiCtrlAt c.ctrl k).w),
      nurbsSsiCRealOfInt
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
              (nurbsSsiCtrlAt c.ctrl (k - 1)).wz +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
              (nurbsSsiCtrlAt c.ctrl k).wz) /
        nurbsSsiCRealOfInt
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
              (nurbsSsiCtrlAt c.ctrl (k - 1)).w +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
              (nurbsSsiCtrlAt c.ctrl k).w)) = _
  by_cases hteq : tNum = tDen
  · have h1Eq : nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen = 1 := by rw [hteq]; grind
    rw [ite_eq_left h1Eq]
    have hkn : k = c.nCtrl - 1 := (hsp.2.2.2.2.2 hteq).1
    have hk1Ks : nurbsSsiKnotAt c.knots (k + 1) = c.knotScale := (hsp.2.2.2.2.2 hteq).2
    have ha0z : tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum = 0 := by
      rw [hk1Ks, hteq]; grind
    have ha1Ne : nurbsSsiCRealOfInt (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) ≠ 0 :=
      nse_ofI_ne_zero (by omega)
    have hw1Ne : nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w ≠ 0 :=
      nse_ofI_ne_zero (by rw [← hkn]; have := (hctrl k (by omega)).2.2.2.1; omega)
    simp only [ha0z, Int.zero_mul, Int.zero_add, nse_ofI_mul]
    simp only [hkn] at ha1Ne ⊢
    exact Prod.ext (nse_div_cancel_left ha1Ne hw1Ne)
      (Prod.ext (nse_div_cancel_left ha1Ne hw1Ne) (nse_div_cancel_left ha1Ne hw1Ne))
  · have htLt : tNum < tDen := by omega
    have hne1 : nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen ≠ 1 := fun h => by
      have : nurbsSsiCRealOfInt tNum = nurbsSsiCRealOfInt tDen := by grind
      exact hteq (by have := CReal.ofRat_inj.mp this; exact_mod_cast this)
    rw [ite_eq_right hne1]; simp only [hdeg]
    let tC : CReal := nurbsSsiCRealOfInt c.knotScale *
      (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen)
    have hloC : u k ≤ tC := by
      have h1 :
          nurbsSsiCRealOfInt tDen * u k ≤
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum := by
        rw [← nse_ofI_mul, ← nse_ofI_mul]; exact nse_ofI_le hsp.2.2.2.1
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 (nse_inv_pos htdPos).1
      have hL : nurbsSsiCRealOfInt tDen * u k * (nurbsSsiCRealOfInt tDen)⁻¹ = u k := by grind
      have hR :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum *
            (nurbsSsiCRealOfInt tDen)⁻¹ = tC := by
        simp only [tC, CReal.div_eq_mul_inv]; grind
      rwa [hL, hR] at h2
    have hhiC : tC < u (k + 1) := by
      have h1 :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum <
          nurbsSsiCRealOfInt tDen * u (k + 1) := by
        rw [← nse_ofI_mul, ← nse_ofI_mul]; exact nse_ofI_lt (hsp.2.2.2.2.1 htLt)
      have h2 := nse_mul_lt_of_pos_right h1 (nse_inv_pos htdPos)
      have hL :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum *
            (nurbsSsiCRealOfInt tDen)⁻¹ = tC := by
        simp only [tC, CReal.div_eq_mul_inv]; grind
      have hR :
          nurbsSsiCRealOfInt tDen * u (k + 1) * (nurbsSsiCRealOfInt tDen)⁻¹ = u (k + 1) := by
        grind
      rwa [hL, hR] at h2
    have hB0 (i : Nat) (hi : i + 1 ≤ c.nCtrl + c.deg) :
        nurbsSsiBSplineBasis u 0 i tC = if i = k then 1 else 0 :=
      nse_b0_span hmonoU (by omega) hloC hhiC i hi
    have hDenNe : u (k + 1) - u k ≠ 0 := fun z => (nse_sub_pos (nse_ofI_lt hsp.2.2.1)).2 z.symm
    have hB1 (i : Nat) (hi : i < c.nCtrl) :
        nurbsSsiBSplineBasis u 1 i tC =
          if i = k - 1 then (u (k + 1) - tC) / (u (k + 1) - u k)
          else if i = k then (tC - u k) / (u (k + 1) - u k) else 0 := by
      rw [nurbsSsiBSplineBasis, hB0 i (by omega), hB0 (i + 1) (by omega)]
      by_cases h1 : i = k - 1
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right (show k - 1 ≠ k by omega),
          ite_eq_left (show k - 1 + 1 = k by omega), show k - 1 + 0 + 2 = k + 1 by omega,
          show k - 1 + 1 = k by omega, CReal.mul_zero, CReal.zero_add, CReal.mul_one]
        exact nse_cdiv_eq_div hDenNe
      · rw [ite_eq_right h1]
        by_cases h2 : i = k
        · subst h2
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (show k + 1 ≠ k by omega),
            show k + 0 + 1 = k + 1 by omega, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
          exact nse_cdiv_eq_div hDenNe
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (show i + 1 ≠ k by omega),
            CReal.mul_zero, CReal.mul_zero, CReal.add_zero]
    let S1 : CReal := nurbsSsiCRealOfInt tDen * (u (k + 1) - u k)
    have hS1Ne : S1 ≠ 0 := fun hz => by
      rcases CReal.mul_eq_zero_iff.mp hz with h | h
      · exact htdNe h
      · exact hDenNe h
    have hSumComp (f : NurbsSsiCtrlPtModel → Int) :
        sumUpTo (fun i => nurbsSsiBSplineBasis u 1 i tC *
          nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl i))) (c.nCtrl - 1) =
        nurbsSsiCRealOfInt ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
          f (nurbsSsiCtrlAt c.ctrl (k - 1)) +
          (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
          f (nurbsSsiCtrlAt c.ctrl k)) / S1 := by
      rw [nse_sum_local (k := k) (d := 1) (by omega) (by omega) _ (fun i hi hout => by
        rw [hB1 i hi, ite_eq_right (by omega), ite_eq_right (by omega), CReal.zero_mul])]
      simp only [sumUpTo, Nat.add_zero, show k - 1 + 1 = k by omega]
      rw [hB1 (k - 1) (by omega), ite_eq_left rfl,
        hB1 k (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      simp only [nse_ofI_add, nse_ofI_mul, nse_ofI_sub]
      change _ = _ / (nurbsSsiCRealOfInt tDen * (u (k + 1) - u k))
      let p0c := nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl (k - 1)))
      let p1c := nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl k))
      let td := nurbsSsiCRealOfInt tDen; let tn := nurbsSsiCRealOfInt tNum
      let ks := nurbsSsiCRealOfInt c.knotScale; let uk := u k; let uk1 := u (k + 1)
      have htd' : td ≠ 0 := htdNe; have hden' : uk1 - uk ≠ 0 := hDenNe
      change (uk1 - ks * (tn / td)) / (uk1 - uk) * p0c + (ks * (tn / td) - uk) / (uk1 - uk) * p1c =
        ((td * uk1 - ks * tn) * p0c + (ks * tn - td * uk) * p1c) / (td * (uk1 - uk))
      clear hB1 hB0 hloC hhiC hmonoU hmonoInt hsp hctrl
      grind
    have hW := hSumComp (·.w); have hX := hSumComp (·.wx)
    have hY := hSumComp (·.wy); have hZ := hSumComp (·.wz)
    have hWNe : nurbsSsiCRealOfInt (nurbsSsiEvalDeg1 c k tNum tDen).w ≠ 0 :=
      nse_ofI_ne_zero (by omega)
    unfold nurbsSsiEvalDeg1 at hWNe
    change (_, _, _) = (_, _, _)
    rw [hW, hX, hY, hZ]
    exact Prod.ext (nse_div_div_cancel hWNe hS1Ne)
      (Prod.ext (nse_div_div_cancel hWNe hS1Ne) (nse_div_div_cancel hWNe hS1Ne))

private theorem nse_eval_deg2_exact {c : NurbsSsiCurveModel} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 16 65536 2048) (hdeg : c.deg = 2)
    (htd1 : 1 ≤ tDen) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let k := nurbsSsiFindSpan c tNum tDen
    let o := nurbsSsiEvalDeg2 c k tNum tDen
    0 < o.w ∧
    (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w) =
    nurbsSsiCurveEvalCReal c (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen) := by
  let k := nurbsSsiFindSpan c tNum tDen
  have hsp : c.deg ≤ k ∧ k < c.nCtrl ∧
      nurbsSsiKnotAt c.knots k < nurbsSsiKnotAt c.knots (k + 1) ∧
      tDen * nurbsSsiKnotAt c.knots k ≤ c.knotScale * tNum ∧
      (tNum < tDen → c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (k + 1)) ∧
      (tNum = tDen → k = c.nCtrl - 1 ∧ nurbsSsiKnotAt c.knots (k + 1) = c.knotScale) :=
    nurbsSsi_findSpan_spec (tNum := tNum) (tDen := tDen) hc (by omega) ht0 ht1
  have hmonoInt := nse_knots_mono hc
  obtain ⟨_, _, _, _, hdn, _, hks1, _, hctrl, hknots, _⟩ := hc
  let u : Nat → CReal := fun i => nurbsSsiCRealOfInt (nurbsSsiKnotAt c.knots i)
  have hmonoU : ∀ a b, a ≤ b → b ≤ c.nCtrl + c.deg → u a ≤ u b :=
    fun a b hab hb => nse_ofI_le (hmonoInt a b hab (by omega))
  have htdPos : (0 : CReal) < nurbsSsiCRealOfInt tDen := nse_ofI_pos (by omega)
  have htdNe : nurbsSsiCRealOfInt tDen ≠ 0 := fun z => htdPos.2 z.symm
  have hd0Pos : 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1) := by
    have := hmonoInt (k - 1) k (by omega) (by omega); omega
  have hd1Pos : 0 < nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots k := by
    have := hmonoInt (k + 1) (k + 2) (by omega) (by omega); omega
  have hTauQLe : c.knotScale * tNum ≤ tDen * nurbsSsiKnotAt c.knots (k + 1) := by
    by_cases hteq : tNum = tDen
    · rw [hteq, (hsp.2.2.2.2.2 hteq).2]; grind
    · exact Int.le_of_lt (hsp.2.2.2.2.1 (by omega))
  have hr01Nn : 0 ≤ c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots (k - 1) := by
    have := Int.mul_le_mul_of_nonneg_left (hmonoInt (k - 1) k (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    omega
  have hr10Nn : 0 ≤ tDen * nurbsSsiKnotAt c.knots (k + 2) - c.knotScale * tNum := by
    have := Int.mul_le_mul_of_nonneg_left (hmonoInt (k + 1) (k + 2) (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    omega
  have hq0wPos : 0 < (tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
      (nurbsSsiCtrlAt c.ctrl (k - 2)).w +
      (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots (k - 1)) *
        (nurbsSsiCtrlAt c.ctrl (k - 1)).w :=
    nse_pos_combo _ _ _ _ (by omega) hr01Nn
      (by have := Int.mul_pos (show 0 < tDen by omega) hd0Pos; grind)
      (hctrl (k - 2) (by omega)).2.2.2.1 (hctrl (k - 1) (by omega)).2.2.2.1
  have hq1wPos : 0 < (tDen * nurbsSsiKnotAt c.knots (k + 2) - c.knotScale * tNum) *
      (nurbsSsiCtrlAt c.ctrl (k - 1)).w +
      (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) * (nurbsSsiCtrlAt c.ctrl k).w :=
    nse_pos_combo _ _ _ _ hr10Nn (by omega)
      (by have := Int.mul_pos (show 0 < tDen by omega) hd1Pos; grind)
      (hctrl (k - 1) (by omega)).2.2.2.1 (hctrl k (by omega)).2.2.2.1
  have hwPos : 0 < (nurbsSsiEvalDeg2 c k tNum tDen).w := by
    unfold nurbsSsiEvalDeg2; dsimp only
    exact nse_pos_combo _ _ _ _
      (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by
          have := Int.mul_pos (show 0 < tDen by omega)
            (show 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots k by omega)
          grind)
        hd1Pos hd0Pos)
      hq0wPos hq1wPos
  refine ⟨hwPos, ?_⟩
  have hGoalFold : (let o := nurbsSsiEvalDeg2 c (nurbsSsiFindSpan c tNum tDen) tNum tDen
      (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w)) =
      (let o := nurbsSsiEvalDeg2 c k tNum tDen
      (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w)) := rfl
  rw [hGoalFold]
  unfold nurbsSsiEvalDeg2 nurbsSsiCurveEvalCReal
  by_cases hteq : tNum = tDen
  · have h1Eq : nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen = 1 := by rw [hteq]; grind
    rw [ite_eq_left h1Eq]
    have hkn : k = c.nCtrl - 1 := (hsp.2.2.2.2.2 hteq).1
    have hk1Ks : nurbsSsiKnotAt c.knots (k + 1) = c.knotScale := (hsp.2.2.2.2.2 hteq).2
    have hk2Ks : nurbsSsiKnotAt c.knots (k + 2) = c.knotScale :=
      (hknots (k + 2) (by omega)).2.1 (by omega)
    have h0a : tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum = 0 := by
      rw [hk1Ks, hteq]; grind
    have h0b : tDen * nurbsSsiKnotAt c.knots (k + 2) - c.knotScale * tNum = 0 := by
      rw [hk2Ks, hteq]; grind
    have hpos1 : 0 < c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k := by
      have := Int.mul_pos (show 0 < tDen by omega)
        (show 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots k by omega)
      grind
    have hfac1Ne : nurbsSsiCRealOfInt ((c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
        (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1))) ≠ 0 :=
      nse_ofI_ne_zero (Int.ne_of_gt (Int.mul_pos hpos1 hd0Pos))
    have hfac2Ne : nurbsSsiCRealOfInt (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) ≠ 0 :=
      nse_ofI_ne_zero (by omega)
    have hwNe : nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w ≠ 0 :=
      nse_ofI_ne_zero (by rw [← hkn]; have := (hctrl k (by omega)).2.2.2.1; omega)
    have hfacNe : nurbsSsiCRealOfInt ((c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
        (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1))) *
        nurbsSsiCRealOfInt (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) ≠ 0 :=
      fun hz => (CReal.mul_eq_zero_iff.mp hz).elim hfac1Ne hfac2Ne
    simp only [h0a, h0b, Int.zero_mul, Int.zero_add, nse_ofI_mul, ← CReal.mul_assoc]
    simp only [nse_ofI_mul, hkn] at hfacNe
    simp only [hkn]
    exact Prod.ext (nse_div_cancel_left hfacNe hwNe)
      (Prod.ext (nse_div_cancel_left hfacNe hwNe) (nse_div_cancel_left hfacNe hwNe))
  · have htLt : tNum < tDen := by omega
    have hne1 : nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen ≠ 1 := fun h => by
      have : nurbsSsiCRealOfInt tNum = nurbsSsiCRealOfInt tDen := by grind
      exact hteq (by have := CReal.ofRat_inj.mp this; exact_mod_cast this)
    rw [ite_eq_right hne1]; simp only [hdeg]
    let tC : CReal := nurbsSsiCRealOfInt c.knotScale *
      (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen)
    have hloC : u k ≤ tC := by
      have h1 :
          nurbsSsiCRealOfInt tDen * u k ≤
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum := by
        rw [← nse_ofI_mul, ← nse_ofI_mul]; exact nse_ofI_le hsp.2.2.2.1
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 (nse_inv_pos htdPos).1
      have hL : nurbsSsiCRealOfInt tDen * u k * (nurbsSsiCRealOfInt tDen)⁻¹ = u k := by grind
      have hR :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum *
            (nurbsSsiCRealOfInt tDen)⁻¹ = tC := by
        simp only [tC, CReal.div_eq_mul_inv]; grind
      rwa [hL, hR] at h2
    have hhiC : tC < u (k + 1) := by
      have h1 :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum <
          nurbsSsiCRealOfInt tDen * u (k + 1) := by
        rw [← nse_ofI_mul, ← nse_ofI_mul]; exact nse_ofI_lt (hsp.2.2.2.2.1 htLt)
      have h2 := nse_mul_lt_of_pos_right h1 (nse_inv_pos htdPos)
      have hL :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum *
            (nurbsSsiCRealOfInt tDen)⁻¹ = tC := by
        simp only [tC, CReal.div_eq_mul_inv]; grind
      have hR :
          nurbsSsiCRealOfInt tDen * u (k + 1) * (nurbsSsiCRealOfInt tDen)⁻¹ = u (k + 1) := by
        grind
      rwa [hL, hR] at h2
    have hB0 (i : Nat) (hi : i + 1 ≤ c.nCtrl + c.deg) :
        nurbsSsiBSplineBasis u 0 i tC = if i = k then 1 else 0 :=
      nse_b0_span hmonoU (by omega) hloC hhiC i hi
    have hdKNe : u (k + 1) - u k ≠ 0 := fun z => (nse_sub_pos (nse_ofI_lt hsp.2.2.1)).2 z.symm
    have hd0Ne : u (k + 1) - u (k - 1) ≠ 0 :=
      fun z => (nse_sub_pos (nse_ofI_lt (by omega))).2 z.symm
    have hd1Ne : u (k + 2) - u k ≠ 0 := fun z => (nse_sub_pos (nse_ofI_lt (by omega))).2 z.symm
    have hB1 (i : Nat) (hi : i + 2 ≤ c.nCtrl + c.deg) :
        nurbsSsiBSplineBasis u 1 i tC =
          if i = k - 1 then (u (k + 1) - tC) / (u (k + 1) - u k)
          else if i = k then (tC - u k) / (u (k + 1) - u k) else 0 := by
      rw [nurbsSsiBSplineBasis, hB0 i (by omega), hB0 (i + 1) (by omega)]
      by_cases h1 : i = k - 1
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right (show k - 1 ≠ k by omega),
          ite_eq_left (show k - 1 + 1 = k by omega), show k - 1 + 0 + 2 = k + 1 by omega,
          show k - 1 + 1 = k by omega, CReal.mul_zero, CReal.zero_add, CReal.mul_one]
        exact nse_cdiv_eq_div hdKNe
      · rw [ite_eq_right h1]
        by_cases h2 : i = k
        · subst h2
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (show k + 1 ≠ k by omega),
            show k + 0 + 1 = k + 1 by omega, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
          exact nse_cdiv_eq_div hdKNe
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (show i + 1 ≠ k by omega),
            CReal.mul_zero, CReal.mul_zero, CReal.add_zero]
    have hB2 (i : Nat) (hi : i < c.nCtrl) :
        nurbsSsiBSplineBasis u 2 i tC =
          if i = k - 2 then
            ((u (k + 1) - tC) / (u (k + 1) - u (k - 1))) * ((u (k + 1) - tC) / (u (k + 1) - u k))
          else if i = k - 1 then
            ((tC - u (k - 1)) / (u (k + 1) - u (k - 1))) * ((u (k + 1) - tC) / (u (k + 1) - u k)) +
            ((u (k + 2) - tC) / (u (k + 2) - u k)) * ((tC - u k) / (u (k + 1) - u k))
          else if i = k then
            ((tC - u k) / (u (k + 2) - u k)) * ((tC - u k) / (u (k + 1) - u k))
          else 0 := by
      rw [nurbsSsiBSplineBasis, hB1 i (by omega), hB1 (i + 1) (by omega)]
      by_cases h1 : i = k - 2
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right (show k - 2 ≠ k - 1 by omega),
          ite_eq_right (show k - 2 ≠ k by omega), ite_eq_left (show k - 2 + 1 = k - 1 by omega),
          show k - 2 + 1 + 2 = k + 1 by omega, show k - 2 + 1 = k - 1 by omega,
          CReal.mul_zero, CReal.zero_add, nse_cdiv_eq_div hd0Ne]
      · rw [ite_eq_right h1]
        by_cases h2 : i = k - 1
        · subst h2
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (show k - 1 + 1 ≠ k - 1 by omega),
            ite_eq_left (show k - 1 + 1 = k by omega), show k - 1 + 1 + 1 = k + 1 by omega,
            show k - 1 + 1 + 2 = k + 2 by omega, show k - 1 + 1 = k by omega,
            nse_cdiv_eq_div hd0Ne, nse_cdiv_eq_div hd1Ne]
        · rw [ite_eq_right h2]
          by_cases h3 : i = k
          · subst h3
            rw [ite_eq_left rfl, ite_eq_right (show k ≠ k - 1 by omega), ite_eq_left rfl,
              ite_eq_right (show k + 1 ≠ k - 1 by omega), ite_eq_right (show k + 1 ≠ k by omega),
              show k + 1 + 1 = k + 2 by omega, CReal.mul_zero, CReal.add_zero,
              nse_cdiv_eq_div hd1Ne]
          · rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right (show i + 1 ≠ k - 1 by omega), ite_eq_right (show i + 1 ≠ k by omega),
              CReal.mul_zero, CReal.mul_zero, CReal.add_zero]
    let S2 : CReal := nurbsSsiCRealOfInt tDen * nurbsSsiCRealOfInt tDen *
      (u (k + 1) - u k) * (u (k + 1) - u (k - 1)) * (u (k + 2) - u k)
    have hS2Ne : S2 ≠ 0 := by
      intro hz; simp only [S2] at hz
      have h1 : nurbsSsiCRealOfInt tDen ≠ 0 := htdNe
      have h2 : u (k + 1) - u k ≠ 0 := hdKNe
      have h3 : u (k + 1) - u (k - 1) ≠ 0 := hd0Ne
      have h4 : u (k + 2) - u k ≠ 0 := hd1Ne
      clear hB2 hB1 hB0 hloC hhiC hmonoU hmonoInt hsp hctrl hknots
      grind
    have hSumComp (f : NurbsSsiCtrlPtModel → Int) :
        sumUpTo (fun i => nurbsSsiBSplineBasis u 2 i tC *
          nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl i))) (c.nCtrl - 1) =
        nurbsSsiCRealOfInt (
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
            (nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots k)) *
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
            f (nurbsSsiCtrlAt c.ctrl (k - 2)) +
           (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots (k - 1)) *
            f (nurbsSsiCtrlAt c.ctrl (k - 1))) +
          ((c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
            (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1))) *
          ((tDen * nurbsSsiKnotAt c.knots (k + 2) - c.knotScale * tNum) *
            f (nurbsSsiCtrlAt c.ctrl (k - 1)) +
           (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
            f (nurbsSsiCtrlAt c.ctrl k))) / S2 := by
      rw [nse_sum_local (k := k) (d := 2) (by omega) (by omega) _ (fun i hi hout => by
        rw [hB2 i hi, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          CReal.zero_mul])]
      simp only [sumUpTo, Nat.add_zero,
        show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega]
      rw [hB2 (k - 2) (by omega), ite_eq_left rfl,
        hB2 (k - 1) (by omega), ite_eq_right (by omega), ite_eq_left rfl,
        hB2 k (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      simp only [nse_ofI_add, nse_ofI_mul, nse_ofI_sub]
      let p0c := nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl (k - 2)))
      let p1c := nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl (k - 1)))
      let p2c := nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl k))
      let td := nurbsSsiCRealOfInt tDen; let tn := nurbsSsiCRealOfInt tNum
      let ks := nurbsSsiCRealOfInt c.knotScale
      let um1 := u (k - 1); let uk := u k; let up1 := u (k + 1); let up2 := u (k + 2)
      have htd' : td ≠ 0 := htdNe; have hdk' : up1 - uk ≠ 0 := hdKNe
      have hd0' : up1 - um1 ≠ 0 := hd0Ne; have hd1' : up2 - uk ≠ 0 := hd1Ne
      change
        ((up1 - ks * (tn / td)) / (up1 - um1)) * ((up1 - ks * (tn / td)) / (up1 - uk)) * p0c +
        (((ks * (tn / td) - um1) / (up1 - um1)) * ((up1 - ks * (tn / td)) / (up1 - uk)) +
         ((up2 - ks * (tn / td)) / (up2 - uk)) * ((ks * (tn / td) - uk) / (up1 - uk))) * p1c +
        ((ks * (tn / td) - uk) / (up2 - uk)) * ((ks * (tn / td) - uk) / (up1 - uk)) * p2c =
        (((td * up1 - ks * tn) * (up2 - uk)) *
            ((td * up1 - ks * tn) * p0c + (ks * tn - td * um1) * p1c) +
         ((ks * tn - td * uk) * (up1 - um1)) *
            ((td * up2 - ks * tn) * p1c + (ks * tn - td * uk) * p2c)) /
        (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk))
      clear hB2 hB1 hB0 hloC hhiC hmonoU hmonoInt hsp hctrl hknots hS2Ne
      have hDNe : td * td * (up1 - uk) * (up1 - um1) * (up2 - uk) ≠ 0 := by grind
      apply nse_eq_of_mul_eq hDNe
      rw [nse_div_mul_cancel hDNe]
      have h1 :
          ((up1 - ks * (tn / td)) / (up1 - um1)) * ((up1 - ks * (tn / td)) / (up1 - uk)) * p0c *
          (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
          (td * up1 - ks * tn) * (td * up1 - ks * tn) * (up2 - uk) * p0c := by
        have ht1 : (up1 - ks * (tn / td)) * td = td * up1 - ks * tn := by grind
        have :
            ((up1 - ks * (tn / td)) / (up1 - um1)) * ((up1 - ks * (tn / td)) / (up1 - uk)) * p0c *
            (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
            (((up1 - ks * (tn / td)) / (up1 - um1)) * (up1 - um1) * td) *
            (((up1 - ks * (tn / td)) / (up1 - uk)) * (up1 - uk) * td) * (up2 - uk) * p0c := by grind
        rw [this, nse_div_mul_cancel hd0', nse_div_mul_cancel hdk', ht1]
      have h2a :
          ((ks * (tn / td) - um1) / (up1 - um1)) * ((up1 - ks * (tn / td)) / (up1 - uk)) * p1c *
          (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
          (ks * tn - td * um1) * (td * up1 - ks * tn) * (up2 - uk) * p1c := by
        have ht1 : (ks * (tn / td) - um1) * td = ks * tn - td * um1 := by grind
        have ht2 : (up1 - ks * (tn / td)) * td = td * up1 - ks * tn := by grind
        have :
            ((ks * (tn / td) - um1) / (up1 - um1)) * ((up1 - ks * (tn / td)) / (up1 - uk)) * p1c *
            (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
            (((ks * (tn / td) - um1) / (up1 - um1)) * (up1 - um1) * td) *
            (((up1 - ks * (tn / td)) / (up1 - uk)) * (up1 - uk) * td) * (up2 - uk) * p1c := by grind
        rw [this, nse_div_mul_cancel hd0', nse_div_mul_cancel hdk', ht1, ht2]
      have h2b :
          ((up2 - ks * (tn / td)) / (up2 - uk)) * ((ks * (tn / td) - uk) / (up1 - uk)) * p1c *
          (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
          (td * up2 - ks * tn) * (ks * tn - td * uk) * (up1 - um1) * p1c := by
        have ht1 : (up2 - ks * (tn / td)) * td = td * up2 - ks * tn := by grind
        have ht2 : (ks * (tn / td) - uk) * td = ks * tn - td * uk := by grind
        have : ((up2 - ks * (tn / td)) / (up2 - uk)) * ((ks * (tn / td) - uk) / (up1 - uk)) * p1c *
            (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
            (((up2 - ks * (tn / td)) / (up2 - uk)) * (up2 - uk) * td) *
            (((ks * (tn / td) - uk) / (up1 - uk)) * (up1 - uk) * td) * (up1 - um1) * p1c := by grind
        rw [this, nse_div_mul_cancel hd1', nse_div_mul_cancel hdk', ht1, ht2]
      have h3 : ((ks * (tn / td) - uk) / (up2 - uk)) * ((ks * (tn / td) - uk) / (up1 - uk)) * p2c *
          (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
          (ks * tn - td * uk) * (ks * tn - td * uk) * (up1 - um1) * p2c := by
        have ht1 : (ks * (tn / td) - uk) * td = ks * tn - td * uk := by grind
        have : ((ks * (tn / td) - uk) / (up2 - uk)) * ((ks * (tn / td) - uk) / (up1 - uk)) * p2c *
            (td * td * (up1 - uk) * (up1 - um1) * (up2 - uk)) =
            (((ks * (tn / td) - uk) / (up2 - uk)) * (up2 - uk) * td) *
            (((ks * (tn / td) - uk) / (up1 - uk)) * (up1 - uk) * td) * (up1 - um1) * p2c := by grind
        rw [this, nse_div_mul_cancel hd1', nse_div_mul_cancel hdk', ht1]
      rw [CReal.add_mul, CReal.add_mul, CReal.add_mul, CReal.add_mul, h1, h2a, h2b, h3]
      grind
    have hW := hSumComp (·.w); have hX := hSumComp (·.wx)
    have hY := hSumComp (·.wy); have hZ := hSumComp (·.wz)
    have hWNe : nurbsSsiCRealOfInt (nurbsSsiEvalDeg2 c k tNum tDen).w ≠ 0 :=
      nse_ofI_ne_zero (by omega)
    unfold nurbsSsiEvalDeg2 at hWNe
    change (_, _, _) = (_, _, _)
    rw [hW, hX, hY, hZ]
    exact Prod.ext (nse_div_div_cancel hWNe hS2Ne)
      (Prod.ext (nse_div_div_cancel hWNe hS2Ne) (nse_div_div_cancel hWNe hS2Ne))

private theorem nse_deg3_rat_id
    (p0c p1c p2c p3c td tq um2 um1 uk up1 up2 up3 : CReal)
    (htd' : td ≠ 0) (hdk' : up1 - uk ≠ 0) (hd20' : up1 - um1 ≠ 0)
    (hd21' : up2 - uk ≠ 0) (hd0' : up1 - um2 ≠ 0)
    (hd1' : up2 - um1 ≠ 0) (hd2' : up3 - uk ≠ 0) :
    ((up1 - tq / td) / (up1 - um2)) *
        (((up1 - tq / td) / (up1 - um1)) * ((up1 - tq / td) / (up1 - uk))) * p0c +
    (((tq / td - um2) / (up1 - um2)) *
        (((up1 - tq / td) / (up1 - um1)) * ((up1 - tq / td) / (up1 - uk))) +
     ((up2 - tq / td) / (up2 - um1)) *
        (((tq / td - um1) / (up1 - um1)) * ((up1 - tq / td) / (up1 - uk)) +
         ((up2 - tq / td) / (up2 - uk)) * ((tq / td - uk) / (up1 - uk)))) * p1c +
    (((tq / td - um1) / (up2 - um1)) *
        (((tq / td - um1) / (up1 - um1)) * ((up1 - tq / td) / (up1 - uk)) +
         ((up2 - tq / td) / (up2 - uk)) * ((tq / td - uk) / (up1 - uk))) +
     ((up3 - tq / td) / (up3 - uk)) *
        (((tq / td - uk) / (up2 - uk)) * ((tq / td - uk) / (up1 - uk)))) * p2c +
    ((tq / td - uk) / (up3 - uk)) *
        (((tq / td - uk) / (up2 - uk)) * ((tq / td - uk) / (up1 - uk))) * p3c =
    (((td * up1 - tq) * ((up3 - uk) * (up2 - uk))) *
      ((td * up1 - tq) * (up2 - um1) * ((td * up1 - tq) * p0c + (tq - td * um2) * p1c) +
       (tq - td * um1) * (up1 - um2) * ((td * up2 - tq) * p1c + (tq - td * um1) * p2c)) +
     ((tq - td * uk) * ((up1 - um2) * (up1 - um1))) *
      ((td * up2 - tq) * (up3 - uk) * ((td * up2 - tq) * p1c + (tq - td * um1) * p2c) +
       (tq - td * uk) * (up2 - um1) * ((td * up3 - tq) * p2c + (tq - td * uk) * p3c))) /
    (td * td * td * (up1 - uk) * (up1 - um1) * (up2 - uk) *
      (up1 - um2) * (up2 - um1) * (up3 - uk)) := by
  let D := td * td * td * (up1 - uk) * (up1 - um1) * (up2 - uk) *
    (up1 - um2) * (up2 - um1) * (up3 - uk)
  have hDNe : D ≠ 0 := by simp only [D]; grind
  apply nse_eq_of_mul_eq hDNe
  rw [nse_div_mul_cancel hDNe]
  have h3p (a1 d1 a2 d2 a3 d3 r1 r2 r3 : CReal)
      (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
      (hD : D = td * td * td * d1 * d2 * d3 * r1 * r2 * r3) :
      (a1 / d1) * ((a2 / d2) * (a3 / d3)) * D =
      (a1 * td) * (a2 * td) * (a3 * td) * r1 * r2 * r3 := by
    rw [hD]
    have : (a1 / d1) * ((a2 / d2) * (a3 / d3)) * (td * td * td * d1 * d2 * d3 * r1 * r2 * r3) =
        ((a1 / d1) * d1 * td) * ((a2 / d2) * d2 * td) *
        ((a3 / d3) * d3 * td) * r1 * r2 * r3 := by grind
    rw [this, nse_div_mul_cancel hd1, nse_div_mul_cancel hd2, nse_div_mul_cancel hd3]
  have ht_p1 : (up1 - tq / td) * td = td * up1 - tq := by grind
  have ht_p2 : (up2 - tq / td) * td = td * up2 - tq := by grind
  have ht_p3 : (up3 - tq / td) * td = td * up3 - tq := by grind
  have ht_m2 : (tq / td - um2) * td = tq - td * um2 := by grind
  have ht_m1 : (tq / td - um1) * td = tq - td * um1 := by grind
  have ht_k  : (tq / td - uk)  * td = tq - td * uk  := by grind
  have ht0 := h3p (up1 - tq / td) (up1 - um2) (up1 - tq / td) (up1 - um1)
    (up1 - tq / td) (up1 - uk) (up2 - uk) (up2 - um1) (up3 - uk)
    hd0' hd20' hdk' (by simp only [D]; grind)
  have ht1a := h3p (tq / td - um2) (up1 - um2) (up1 - tq / td) (up1 - um1)
    (up1 - tq / td) (up1 - uk) (up2 - uk) (up2 - um1) (up3 - uk)
    hd0' hd20' hdk' (by simp only [D]; grind)
  have ht1b := h3p (up2 - tq / td) (up2 - um1) (tq / td - um1) (up1 - um1)
    (up1 - tq / td) (up1 - uk) (up2 - uk) (up1 - um2) (up3 - uk)
    hd1' hd20' hdk' (by simp only [D]; grind)
  have ht1c := h3p (up2 - tq / td) (up2 - um1) (up2 - tq / td) (up2 - uk)
    (tq / td - uk) (up1 - uk) (up1 - um1) (up1 - um2) (up3 - uk)
    hd1' hd21' hdk' (by simp only [D]; grind)
  have ht2a := h3p (tq / td - um1) (up2 - um1) (tq / td - um1) (up1 - um1)
    (up1 - tq / td) (up1 - uk) (up2 - uk) (up1 - um2) (up3 - uk)
    hd1' hd20' hdk' (by simp only [D]; grind)
  have ht2b := h3p (tq / td - um1) (up2 - um1) (up2 - tq / td) (up2 - uk)
    (tq / td - uk) (up1 - uk) (up1 - um1) (up1 - um2) (up3 - uk)
    hd1' hd21' hdk' (by simp only [D]; grind)
  have ht2c := h3p (up3 - tq / td) (up3 - uk) (tq / td - uk) (up2 - uk)
    (tq / td - uk) (up1 - uk) (up1 - um1) (up1 - um2) (up2 - um1)
    hd2' hd21' hdk' (by simp only [D]; grind)
  have ht3 := h3p (tq / td - uk) (up3 - uk) (tq / td - uk) (up2 - uk)
    (tq / td - uk) (up1 - uk) (up1 - um1) (up1 - um2) (up2 - um1)
    hd2' hd21' hdk' (by simp only [D]; grind)
  rw [ht_p1] at ht0; rw [ht_m2, ht_p1] at ht1a; rw [ht_p2, ht_m1, ht_p1] at ht1b
  rw [ht_p2, ht_k] at ht1c; rw [ht_m1, ht_p1] at ht2a; rw [ht_m1, ht_p2, ht_k] at ht2b
  rw [ht_p3, ht_k] at ht2c; rw [ht_k] at ht3
  have hMulDist (a b c' : CReal) : (a + b) * c' = a * c' + b * c' := CReal.add_mul a b c'
  have hDist : ∀ (a0 a1 b1 c1 d1 b2 e2 a3 p0 p1 p2 p3 X : CReal),
      (a0 * p0 + (a1 + b1 * (c1 + d1)) * p1 + (b2 * (c1 + d1) + e2) * p2 + a3 * p3) * X =
      (a0 * X) * p0 + (a1 * X + b1 * c1 * X + b1 * d1 * X) * p1 +
      (b2 * c1 * X + b2 * d1 * X + e2 * X) * p2 + (a3 * X) * p3 :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    clear ht0 ht1a ht1b ht1c ht2a ht2b ht2c ht3 h3p hDNe ht_p1 ht_p2 ht_p3 ht_m2 ht_m1 ht_k
      hMulDist hd0' hd1' hd2' hdk' hd20' hd21' htd' p0c p1c p2c p3c td tq um2 um1 uk up1 up2 up3 D
    grind
  have hLHS := hDist
    (((up1 - tq / td) / (up1 - um2)) *
      (((up1 - tq / td) / (up1 - um1)) * ((up1 - tq / td) / (up1 - uk))))
    (((tq / td - um2) / (up1 - um2)) *
      (((up1 - tq / td) / (up1 - um1)) * ((up1 - tq / td) / (up1 - uk))))
    ((up2 - tq / td) / (up2 - um1))
    (((tq / td - um1) / (up1 - um1)) * ((up1 - tq / td) / (up1 - uk)))
    (((up2 - tq / td) / (up2 - uk)) * ((tq / td - uk) / (up1 - uk)))
    ((tq / td - um1) / (up2 - um1))
    (((up3 - tq / td) / (up3 - uk)) *
      (((tq / td - uk) / (up2 - uk)) * ((tq / td - uk) / (up1 - uk))))
    (((tq / td - uk) / (up3 - uk)) *
      (((tq / td - uk) / (up2 - uk)) * ((tq / td - uk) / (up1 - uk))))
    p0c p1c p2c p3c D
  rw [hLHS, ht0, ht1a, ht1b, ht1c, ht2a, ht2b, ht2c, ht3]
  clear hDist hLHS ht0 ht1a ht1b ht1c ht2a ht2b ht2c ht3 h3p hDNe ht_p1 ht_p2 ht_p3 ht_m2 ht_m1
    ht_k hMulDist
  grind

private theorem nse_eval_deg3_exact {c : NurbsSsiCurveModel} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 16 65536 2048) (hdeg : c.deg = 3)
    (htd1 : 1 ≤ tDen) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let k := nurbsSsiFindSpan c tNum tDen
    let o := nurbsSsiEvalDeg3 c k tNum tDen
    0 < o.w ∧
    (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w) =
    nurbsSsiCurveEvalCReal c (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen) := by
  let k := nurbsSsiFindSpan c tNum tDen
  have hsp : c.deg ≤ k ∧ k < c.nCtrl ∧
      nurbsSsiKnotAt c.knots k < nurbsSsiKnotAt c.knots (k + 1) ∧
      tDen * nurbsSsiKnotAt c.knots k ≤ c.knotScale * tNum ∧
      (tNum < tDen → c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (k + 1)) ∧
      (tNum = tDen → k = c.nCtrl - 1 ∧ nurbsSsiKnotAt c.knots (k + 1) = c.knotScale) :=
    nurbsSsi_findSpan_spec (tNum := tNum) (tDen := tDen) hc (by omega) ht0 ht1
  have hmonoInt := nse_knots_mono hc
  obtain ⟨_, _, _, _, hdn, _, hks1, _, hctrl, hknots, _⟩ := hc
  let u : Nat → CReal := fun i => nurbsSsiCRealOfInt (nurbsSsiKnotAt c.knots i)
  have hmonoU : ∀ a b, a ≤ b → b ≤ c.nCtrl + c.deg → u a ≤ u b :=
    fun a b hab hb => nse_ofI_le (hmonoInt a b hab (by omega))
  have htdPos : (0 : CReal) < nurbsSsiCRealOfInt tDen := nse_ofI_pos (by omega)
  have htdNe : nurbsSsiCRealOfInt tDen ≠ 0 := fun z => htdPos.2 z.symm
  have hd0Pos : 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 2) := by
    have := hmonoInt (k - 2) k (by omega) (by omega); omega
  have hd1Pos : 0 < nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k - 1) := by
    have := hmonoInt (k - 1) k (by omega) (by omega)
    have := hmonoInt (k + 1) (k + 2) (by omega) (by omega); omega
  have hd2Pos : 0 < nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k := by
    have := hmonoInt (k + 1) (k + 3) (by omega) (by omega); omega
  have hd20Pos : 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1) := by
    have := hmonoInt (k - 1) k (by omega) (by omega); omega
  have hd21Pos : 0 < nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots k := by
    have := hmonoInt (k + 1) (k + 2) (by omega) (by omega); omega
  have hTauQLe : c.knotScale * tNum ≤ tDen * nurbsSsiKnotAt c.knots (k + 1) := by
    by_cases hteq : tNum = tDen
    · rw [hteq, (hsp.2.2.2.2.2 hteq).2]; grind
    · exact Int.le_of_lt (hsp.2.2.2.2.1 (by omega))
  have hq0wPos : 0 < nurbsSsiDeg3QComp c k 3 tNum tDen false := by
    unfold nurbsSsiDeg3QComp; simp only [Bool.not_false, ↓reduceIte, nurbsSsiCtrlComp]
    rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 3 = k + 1 by omega,
      show k - 2 + 4 = k + 2 by omega, show k - 3 + 1 = k - 2 by omega,
      show k - 3 + 2 = k - 1 by omega]
    have hm1 := Int.mul_le_mul_of_nonneg_left (hmonoInt (k - 2) k (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    have hm2 := Int.mul_le_mul_of_nonneg_left (hmonoInt (k - 1) k (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    have hm3 := Int.mul_le_mul_of_nonneg_left (hmonoInt (k + 1) (k + 2) (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    exact nse_pos_combo _ _ _ _
      (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by have := Int.mul_pos (show 0 < tDen by omega) hd20Pos; grind) hd1Pos hd0Pos)
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by have := Int.mul_pos (show 0 < tDen by omega) hd0Pos; grind)
        (hctrl (k - 3) (by omega)).2.2.2.1 (hctrl (k - 2) (by omega)).2.2.2.1)
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by have := Int.mul_pos (show 0 < tDen by omega) hd1Pos; grind)
        (hctrl (k - 2) (by omega)).2.2.2.1 (hctrl (k - 1) (by omega)).2.2.2.1)
  have hq1wPos : 0 < nurbsSsiDeg3QComp c k 3 tNum tDen true := by
    unfold nurbsSsiDeg3QComp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, nurbsSsiCtrlComp]
    rw [show k - 1 + 1 = k by omega, show k - 1 + 3 = k + 2 by omega,
      show k - 1 + 4 = k + 3 by omega, show k - 2 + 1 = k - 1 by omega,
      show k - 2 + 2 = k by omega]
    have hm2 := Int.mul_le_mul_of_nonneg_left (hmonoInt (k - 1) k (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    have hm3 := Int.mul_le_mul_of_nonneg_left (hmonoInt (k + 1) (k + 2) (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    have hm4 := Int.mul_le_mul_of_nonneg_left (hmonoInt (k + 1) (k + 3) (by omega) (by omega))
      (show 0 ≤ tDen by omega)
    exact nse_pos_combo _ _ _ _
      (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by have := Int.mul_pos (show 0 < tDen by omega) hd21Pos; grind) hd2Pos hd1Pos)
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by have := Int.mul_pos (show 0 < tDen by omega) hd1Pos; grind)
        (hctrl (k - 2) (by omega)).2.2.2.1 (hctrl (k - 1) (by omega)).2.2.2.1)
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by have := Int.mul_pos (show 0 < tDen by omega) hd2Pos; grind)
        (hctrl (k - 1) (by omega)).2.2.2.1 (hctrl k (by omega)).2.2.2.1)
  have hwPos : 0 < (nurbsSsiEvalDeg3 c k tNum tDen).w := by
    unfold nurbsSsiEvalDeg3; dsimp only
    exact nse_pos_combo _ _ _ _
      (Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos hd2Pos hd21Pos)))
      (Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos hd0Pos hd20Pos)))
      (nse_pos_combo _ _ _ _ (by omega) (by omega)
        (by
          have := Int.mul_pos (show 0 < tDen by omega)
            (show 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots k by omega)
          grind)
        (Int.mul_pos hd2Pos hd21Pos) (Int.mul_pos hd0Pos hd20Pos))
      hq0wPos hq1wPos
  refine ⟨hwPos, ?_⟩
  have hGoalFold : (let o := nurbsSsiEvalDeg3 c (nurbsSsiFindSpan c tNum tDen) tNum tDen
      (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w)) =
      (let o := nurbsSsiEvalDeg3 c k tNum tDen
      (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w)) := rfl
  rw [hGoalFold]
  unfold nurbsSsiEvalDeg3 nurbsSsiCurveEvalCReal
  by_cases hteq : tNum = tDen
  · have h1Eq : nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen = 1 := by rw [hteq]; grind
    rw [ite_eq_left h1Eq]
    have hkn : k = c.nCtrl - 1 := (hsp.2.2.2.2.2 hteq).1
    have hk1Ks : nurbsSsiKnotAt c.knots (k + 1) = c.knotScale := (hsp.2.2.2.2.2 hteq).2
    have hk2Ks : nurbsSsiKnotAt c.knots (k + 2) = c.knotScale :=
      (hknots (k + 2) (by omega)).2.1 (by omega)
    have hk3Ks : nurbsSsiKnotAt c.knots (k + 3) = c.knotScale :=
      (hknots (k + 3) (by omega)).2.1 (by omega)
    have h0a : tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum = 0 := by
      rw [hk1Ks, hteq]; grind
    have h0b : tDen * nurbsSsiKnotAt c.knots (k + 2) - c.knotScale * tNum = 0 := by
      rw [hk2Ks, hteq]; grind
    have h0c : tDen * nurbsSsiKnotAt c.knots (k + 3) - c.knotScale * tNum = 0 := by
      rw [hk3Ks, hteq]; grind
    have hq1Simp (comp : Nat) :
        nurbsSsiDeg3QComp c k comp tNum tDen true =
        ((c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
          (nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k - 1)) *
          (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k)) *
          nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl k) comp := by
      unfold nurbsSsiDeg3QComp
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show k - 1 + 1 = k by omega, show k - 1 + 3 = k + 2 by omega,
        show k - 1 + 4 = k + 3 by omega, show k - 2 + 2 = k by omega,
        h0b, h0c, Int.zero_mul, Int.zero_add, Int.mul_assoc]
    have hpos1 : 0 < c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k := by
      have := Int.mul_pos (show 0 < tDen by omega)
        (show 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots k by omega)
      grind
    have hwNe : nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w ≠ 0 :=
      nse_ofI_ne_zero (by rw [← hkn]; have := (hctrl k (by omega)).2.2.2.1; omega)
    have hfacNe : nurbsSsiCRealOfInt
        (((c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
          ((nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 2)) *
           (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1)))) *
         ((c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
          (nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k - 1)) *
          (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k))) ≠ 0 :=
      nse_ofI_ne_zero (Int.ne_of_gt (Int.mul_pos
        (Int.mul_pos hpos1 (Int.mul_pos hd0Pos hd20Pos))
        (Int.mul_pos (Int.mul_pos hpos1 hd1Pos) hpos1)))
    simp only [h0a, Int.zero_mul, Int.zero_add, hq1Simp, nurbsSsiCtrlComp, ← Int.mul_assoc,
      nse_ofI_mul]
    simp only [← Int.mul_assoc, nse_ofI_mul] at hfacNe
    simp only [hkn] at hfacNe ⊢
    exact Prod.ext (nse_div_cancel_left hfacNe hwNe)
      (Prod.ext (nse_div_cancel_left hfacNe hwNe) (nse_div_cancel_left hfacNe hwNe))
  · have htLt : tNum < tDen := by omega
    have hne1 : nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen ≠ 1 := fun h => by
      have : nurbsSsiCRealOfInt tNum = nurbsSsiCRealOfInt tDen := by grind
      exact hteq (by have := CReal.ofRat_inj.mp this; exact_mod_cast this)
    rw [ite_eq_right hne1]; simp only [hdeg]
    let tC : CReal := nurbsSsiCRealOfInt c.knotScale *
      (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen)
    have hloC : u k ≤ tC := by
      have h1 :
          nurbsSsiCRealOfInt tDen * u k ≤
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum := by
        rw [← nse_ofI_mul, ← nse_ofI_mul]; exact nse_ofI_le hsp.2.2.2.1
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 (nse_inv_pos htdPos).1
      have hL : nurbsSsiCRealOfInt tDen * u k * (nurbsSsiCRealOfInt tDen)⁻¹ = u k := by grind
      have hR :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum *
            (nurbsSsiCRealOfInt tDen)⁻¹ = tC := by
        simp only [tC, CReal.div_eq_mul_inv]; grind
      rwa [hL, hR] at h2
    have hhiC : tC < u (k + 1) := by
      have h1 :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum <
          nurbsSsiCRealOfInt tDen * u (k + 1) := by
        rw [← nse_ofI_mul, ← nse_ofI_mul]; exact nse_ofI_lt (hsp.2.2.2.2.1 htLt)
      have h2 := nse_mul_lt_of_pos_right h1 (nse_inv_pos htdPos)
      have hL :
          nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum *
            (nurbsSsiCRealOfInt tDen)⁻¹ = tC := by
        simp only [tC, CReal.div_eq_mul_inv]; grind
      have hR :
          nurbsSsiCRealOfInt tDen * u (k + 1) * (nurbsSsiCRealOfInt tDen)⁻¹ = u (k + 1) := by
        grind
      rwa [hL, hR] at h2
    have hB0 (i : Nat) (hi : i + 1 ≤ c.nCtrl + c.deg) :
        nurbsSsiBSplineBasis u 0 i tC = if i = k then 1 else 0 :=
      nse_b0_span hmonoU (by omega) hloC hhiC i hi
    have hdKNe : u (k + 1) - u k ≠ 0 := fun z => (nse_sub_pos (nse_ofI_lt hsp.2.2.1)).2 z.symm
    have hd20Ne : u (k + 1) - u (k - 1) ≠ 0 :=
      fun z => (nse_sub_pos (nse_ofI_lt (by omega))).2 z.symm
    have hd21Ne : u (k + 2) - u k ≠ 0 :=
      fun z => (nse_sub_pos (nse_ofI_lt (by omega))).2 z.symm
    have hd0Ne : u (k + 1) - u (k - 2) ≠ 0 :=
      fun z => (nse_sub_pos (nse_ofI_lt (by omega))).2 z.symm
    have hd1Ne : u (k + 2) - u (k - 1) ≠ 0 :=
      fun z => (nse_sub_pos (nse_ofI_lt (by omega))).2 z.symm
    have hd2Ne : u (k + 3) - u k ≠ 0 :=
      fun z => (nse_sub_pos (nse_ofI_lt (by omega))).2 z.symm
    have hB1 (i : Nat) (hi : i + 2 ≤ c.nCtrl + c.deg) :
        nurbsSsiBSplineBasis u 1 i tC =
          if i = k - 1 then (u (k + 1) - tC) / (u (k + 1) - u k)
          else if i = k then (tC - u k) / (u (k + 1) - u k) else 0 := by
      rw [nurbsSsiBSplineBasis, hB0 i (by omega), hB0 (i + 1) (by omega)]
      by_cases h1 : i = k - 1
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right (show k - 1 ≠ k by omega),
          ite_eq_left (show k - 1 + 1 = k by omega), show k - 1 + 0 + 2 = k + 1 by omega,
          show k - 1 + 1 = k by omega, CReal.mul_zero, CReal.zero_add, CReal.mul_one]
        exact nse_cdiv_eq_div hdKNe
      · rw [ite_eq_right h1]
        by_cases h2 : i = k
        · subst h2
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (show k + 1 ≠ k by omega),
            show k + 0 + 1 = k + 1 by omega, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
          exact nse_cdiv_eq_div hdKNe
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (show i + 1 ≠ k by omega),
            CReal.mul_zero, CReal.mul_zero, CReal.add_zero]
    have hB2 (i : Nat) (hi : i + 3 ≤ c.nCtrl + c.deg) :
        nurbsSsiBSplineBasis u 2 i tC =
          if i = k - 2 then
            ((u (k + 1) - tC) / (u (k + 1) - u (k - 1))) * ((u (k + 1) - tC) / (u (k + 1) - u k))
          else if i = k - 1 then
            ((tC - u (k - 1)) / (u (k + 1) - u (k - 1))) * ((u (k + 1) - tC) / (u (k + 1) - u k)) +
            ((u (k + 2) - tC) / (u (k + 2) - u k)) * ((tC - u k) / (u (k + 1) - u k))
          else if i = k then
            ((tC - u k) / (u (k + 2) - u k)) * ((tC - u k) / (u (k + 1) - u k))
          else 0 := by
      rw [nurbsSsiBSplineBasis, hB1 i (by omega), hB1 (i + 1) (by omega)]
      by_cases h1 : i = k - 2
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right (show k - 2 ≠ k - 1 by omega),
          ite_eq_right (show k - 2 ≠ k by omega), ite_eq_left (show k - 2 + 1 = k - 1 by omega),
          show k - 2 + 1 + 2 = k + 1 by omega, show k - 2 + 1 = k - 1 by omega,
          CReal.mul_zero, CReal.zero_add, nse_cdiv_eq_div hd20Ne]
      · rw [ite_eq_right h1]
        by_cases h2 : i = k - 1
        · subst h2
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (show k - 1 + 1 ≠ k - 1 by omega),
            ite_eq_left (show k - 1 + 1 = k by omega), show k - 1 + 1 + 1 = k + 1 by omega,
            show k - 1 + 1 + 2 = k + 2 by omega, show k - 1 + 1 = k by omega,
            nse_cdiv_eq_div hd20Ne, nse_cdiv_eq_div hd21Ne]
        · rw [ite_eq_right h2]
          by_cases h3 : i = k
          · subst h3
            rw [ite_eq_left rfl, ite_eq_right (show k ≠ k - 1 by omega), ite_eq_left rfl,
              ite_eq_right (show k + 1 ≠ k - 1 by omega), ite_eq_right (show k + 1 ≠ k by omega),
              show k + 1 + 1 = k + 2 by omega, CReal.mul_zero, CReal.add_zero,
              nse_cdiv_eq_div hd21Ne]
          · rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right (show i + 1 ≠ k - 1 by omega), ite_eq_right (show i + 1 ≠ k by omega),
              CReal.mul_zero, CReal.mul_zero, CReal.add_zero]
    have hB3 (i : Nat) (hi : i < c.nCtrl) :
        nurbsSsiBSplineBasis u 3 i tC =
          if i = k - 3 then
            ((u (k + 1) - tC) / (u (k + 1) - u (k - 2))) * nurbsSsiBSplineBasis u 2 (k - 2) tC
          else if i = k - 2 then
            ((tC - u (k - 2)) / (u (k + 1) - u (k - 2))) * nurbsSsiBSplineBasis u 2 (k - 2) tC +
            ((u (k + 2) - tC) / (u (k + 2) - u (k - 1))) * nurbsSsiBSplineBasis u 2 (k - 1) tC
          else if i = k - 1 then
            ((tC - u (k - 1)) / (u (k + 2) - u (k - 1))) * nurbsSsiBSplineBasis u 2 (k - 1) tC +
            ((u (k + 3) - tC) / (u (k + 3) - u k)) * nurbsSsiBSplineBasis u 2 k tC
          else if i = k then
            ((tC - u k) / (u (k + 3) - u k)) * nurbsSsiBSplineBasis u 2 k tC
          else 0 := by
      rw [nurbsSsiBSplineBasis]
      by_cases h0 : i = k - 3
      · subst h0
        rw [ite_eq_left rfl, hB2 (k - 3) (by omega),
          ite_eq_right (show k - 3 ≠ k - 2 by omega), ite_eq_right (show k - 3 ≠ k - 1 by omega),
          ite_eq_right (show k - 3 ≠ k by omega), CReal.mul_zero, CReal.zero_add,
          show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 + 2 = k + 1 by omega,
          nse_cdiv_eq_div hd0Ne]
      · rw [ite_eq_right h0]
        by_cases h1 : i = k - 2
        · subst h1
          rw [ite_eq_left rfl, show k - 2 + 1 = k - 1 by omega,
            show k - 2 + 2 + 1 = k + 1 by omega, show k - 2 + 2 + 2 = k + 2 by omega,
            nse_cdiv_eq_div hd0Ne, nse_cdiv_eq_div hd1Ne]
        · rw [ite_eq_right h1]
          by_cases h2 : i = k - 1
          · subst h2
            rw [ite_eq_left rfl, show k - 1 + 1 = k by omega,
              show k - 1 + 2 + 1 = k + 2 by omega, show k - 1 + 2 + 2 = k + 3 by omega,
              nse_cdiv_eq_div hd1Ne, nse_cdiv_eq_div hd2Ne]
          · rw [ite_eq_right h2]
            by_cases h3 : i = k
            · subst h3
              rw [ite_eq_left rfl, hB2 (k + 1) (by omega),
                ite_eq_right (show k + 1 ≠ k - 2 by omega),
                ite_eq_right (show k + 1 ≠ k - 1 by omega),
                ite_eq_right (show k + 1 ≠ k by omega), CReal.mul_zero, CReal.add_zero,
                show k + 2 + 1 = k + 3 by omega, nse_cdiv_eq_div hd2Ne]
            · rw [ite_eq_right h3, hB2 i (by omega), hB2 (i + 1) (by omega),
                ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right (show i + 1 ≠ k - 2 by omega),
                ite_eq_right (show i + 1 ≠ k - 1 by omega),
                ite_eq_right (show i + 1 ≠ k by omega),
                CReal.mul_zero, CReal.mul_zero, CReal.add_zero]
    let S3 : CReal :=
      nurbsSsiCRealOfInt tDen * nurbsSsiCRealOfInt tDen * nurbsSsiCRealOfInt tDen *
      (u (k + 1) - u k) * (u (k + 1) - u (k - 1)) * (u (k + 2) - u k) *
      (u (k + 1) - u (k - 2)) * (u (k + 2) - u (k - 1)) * (u (k + 3) - u k)
    have hS3Ne : S3 ≠ 0 := by
      intro hz; simp only [S3] at hz
      have h1 := htdNe; have h2 := hdKNe; have h3 := hd20Ne
      have h4 := hd21Ne; have h5 := hd0Ne; have h6 := hd1Ne; have h7 := hd2Ne
      clear hB3 hB2 hB1 hB0 hloC hhiC hmonoU hmonoInt hsp hctrl hknots
      grind
    have hSumComp (comp : Nat) :
        sumUpTo (fun i => nurbsSsiBSplineBasis u 3 i tC *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl i) comp)) (c.nCtrl - 1) =
        nurbsSsiCRealOfInt (
          ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) *
            ((nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k) *
              (nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots k))) *
            nurbsSsiDeg3QComp c k comp tNum tDen false +
          ((c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) *
            ((nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 2)) *
              (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1)))) *
            nurbsSsiDeg3QComp c k comp tNum tDen true) / S3 := by
      rw [nse_sum_local (k := k) (d := 3) (by omega) (by omega) _ (fun i hi hout => by
        rw [hB3 i hi, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), CReal.zero_mul])]
      simp only [sumUpTo, Nat.add_zero, show k - 3 + 1 = k - 2 by omega,
        show k - 3 + 2 = k - 1 by omega, show k - 3 + 3 = k by omega]
      rw [hB3 (k - 3) (by omega), ite_eq_left rfl,
        hB3 (k - 2) (by omega), ite_eq_right (by omega), ite_eq_left rfl,
        hB3 (k - 1) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
        hB3 k (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl,
        hB2 (k - 2) (by omega), ite_eq_left rfl,
        hB2 (k - 1) (by omega), ite_eq_right (by omega), ite_eq_left rfl,
        hB2 k (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      unfold nurbsSsiDeg3QComp
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega,
        show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega,
        show k - 2 + 3 = k + 1 by omega, show k - 2 + 4 = k + 2 by omega,
        show k - 1 + 1 = k by omega, show k - 1 + 3 = k + 2 by omega,
        show k - 1 + 4 = k + 3 by omega, nse_ofI_add, nse_ofI_mul, nse_ofI_sub]
      -- Abstract all 13 scalar CReals so `grind` verifies the rational identity cleanly!
      let p0c := nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (k - 3)) comp)
      let p1c := nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (k - 2)) comp)
      let p2c := nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (k - 1)) comp)
      let p3c := nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl k) comp)
      let td := nurbsSsiCRealOfInt tDen
      let tq := nurbsSsiCRealOfInt c.knotScale * nurbsSsiCRealOfInt tNum
      let um2 := u (k - 2); let um1 := u (k - 1); let uk := u k
      let up1 := u (k + 1); let up2 := u (k + 2); let up3 := u (k + 3)
      have htd' : td ≠ 0 := htdNe
      have htcEq : tC = tq / td := by simp only [tC, tq, td]; grind
      have hdk' : up1 - uk ≠ 0 := hdKNe; have hd20' : up1 - um1 ≠ 0 := hd20Ne
      have hd21' : up2 - uk ≠ 0 := hd21Ne; have hd0' : up1 - um2 ≠ 0 := hd0Ne
      have hd1' : up2 - um1 ≠ 0 := hd1Ne; have hd2' : up3 - uk ≠ 0 := hd2Ne
      -- Write in terms of `t = tq / td` and dispatch to the pure rational identity helper!
      rw [htcEq]
      exact nse_deg3_rat_id p0c p1c p2c p3c td tq um2 um1 uk up1 up2 up3
        htd' hdk' hd20' hd21' hd0' hd1' hd2'
    have hW := hSumComp 3; have hX := hSumComp 0; have hY := hSumComp 1; have hZ := hSumComp 2
    simp only [nurbsSsiCtrlComp, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hW hX hY hZ
    have hWNe : nurbsSsiCRealOfInt (nurbsSsiEvalDeg3 c k tNum tDen).w ≠ 0 :=
      nse_ofI_ne_zero (by omega)
    unfold nurbsSsiEvalDeg3 at hWNe
    change (_, _, _) =
      (sumUpTo (fun i =>
          nurbsSsiBSplineBasis u 3 i tC *
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).wx) (c.nCtrl - 1) /
       sumUpTo (fun i =>
          nurbsSsiBSplineBasis u 3 i tC *
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w) (c.nCtrl - 1),
       sumUpTo (fun i =>
          nurbsSsiBSplineBasis u 3 i tC *
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).wy) (c.nCtrl - 1) /
       sumUpTo (fun i =>
          nurbsSsiBSplineBasis u 3 i tC *
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w) (c.nCtrl - 1),
       sumUpTo (fun i =>
          nurbsSsiBSplineBasis u 3 i tC *
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).wz) (c.nCtrl - 1) /
       sumUpTo (fun i =>
          nurbsSsiBSplineBasis u 3 i tC *
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w) (c.nCtrl - 1))
    rw [hW, hX, hY, hZ]
    exact Prod.ext (nse_div_div_cancel hWNe hS3Ne)
      (Prod.ext (nse_div_div_cancel hWNe hS3Ne) (nse_div_div_cancel hWNe hS3Ne))

/-- **[EXPORT 1 EXACTNESS]** Exact integer-scaled de Boor evaluation produces `0 < out.w` and
agrees identically with Cox-de Boor `nurbsSsiCurveEvalCReal c (tNum / tDen)` in `CReal³`! -/
public theorem nurbs_eval_rat_curve_exact {c : NurbsSsiCurveModel} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 16 65536 2048) (htd1 : 1 ≤ tDen) (_htd10 : tDen ≤ 10)
    (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let o := nurbsSsiEvalCurve c tNum tDen
    0 < o.w ∧
    (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
     nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w) =
    nurbsSsiCurveEvalCReal c (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen) := by
  have hd : c.deg = 1 ∨ c.deg = 2 ∨ c.deg = 3 := by have := hc.2.2.1; have := hc.2.2.2.1; omega
  unfold nurbsSsiEvalCurve
  rcases hd with h1 | h2 | h3
  · rw [ite_eq_left h1]; exact nse_eval_deg1_exact hc h1 htd1 ht0 ht1
  · rw [ite_eq_right (by omega), ite_eq_left h2]; exact nse_eval_deg2_exact hc h2 htd1 ht0 ht1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact nse_eval_deg3_exact hc h3 htd1 ht0 ht1

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_eval_rat_curve_exact

end LeanQbe.T.Examples.BRep.Proofs
