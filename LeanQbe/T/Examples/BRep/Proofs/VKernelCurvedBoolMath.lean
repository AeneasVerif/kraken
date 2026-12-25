/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedBool
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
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
# Strong Mathematical Soundness & `CReal³` Theorems for Stage P3a `NativeBRepVKernelCurvedBool`
  (`BRep/Proofs/VKernelCurvedBoolMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`100%` `#assert_std3`, strict `vkcb*` / `Vkcb*` prefix):
1. Exact 128-bit arithmetic, subtraction, unsigned abs-bound equivalence, and overflow-safe
   `i64`/`i128` domain bounds for Layers 1–3.
2. **`vkcb_plane_quadric_conic_exact`** & **`vkcb_plane_quadric_conic_disc_exact`**: exact
   polynomial identity `Q_2(u, v) = F_Q(o_P + u U_P + v V_P)` in `CReal` AND exact discriminant
   `sign(B^2 - 4AC) = discSgn` across all 3 quadrics (`Cylinder`, `Cone`, `Sphere`) in arbitrary
   right-handed `SO(3)` integer frames.
3. Exact 5-surface Weierstrass chart incidence (`vkcb_chart_on_surf_real`), rational-to-`CReal`
   bridges, constructive `CReal` bisection IVT, and **`vkcb_uv_cell_sign_invariant_set3`**.
4. **`vkcb_select_bool_faces_set3_sound`**: exact Requicha regularized Boolean boundary selection
   (including coincident same/opposite normal-parity cancellation) across `UNION`/`INTER`/`DIFF`.
5. **`vkcb_curved_stitch_flux_and_shells_sound`**: exact `∂(∂C) = 0` boundary cancellation AND
   BFS connected-component shell partition soundness.
6. **`vkcb_curved_bool_total_and_set3_eq`** + concrete non-vacuous curved-surface witnesses
   (tilted `Plane ∩ Cylinder` ellipse, `Plane ∩ Cone` hyperbola & circle, 2-shell curved stitch).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Setup -/

private noncomputable def vkcbPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkcbPowNC x n

private noncomputable def vkcbZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkcbPowNC x n
  | .negSucc n => (vkcbPowNC x (n + 1))⁻¹

private theorem vkcb_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkcb_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkcb_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkcb_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkcb_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkcb_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkcb_zpow_neg (a : CReal) (n : Int) :
    vkcbZPowNC a (-n) = (vkcbZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkcb_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkcb_inv_inv (vkcbPowNC a (j + 1))).symm

private theorem vkcb_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vkcb_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vkcb_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkcbPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkcbZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkcbPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkcbPowNC a n)
  zpow_neg := vkcb_zpow_neg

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
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vkcb_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkcb_zero_lt_one
  mul_lt_mul_of_pos_left := vkcb_mul_lt_left
  mul_lt_mul_of_pos_right := vkcb_mul_lt_right

private theorem vkcb_ofI_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]

private theorem vkcb_ofI_sub (a b : Int) :
    CReal.ofRat ((a - b : Int) : Rat) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]

private theorem vkcb_ofI_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem vkcb_intCast_le_iff {a b : Int} : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  have h : ∀ x : Int, ((x : Rat) : Rat) = Rat.ofInt x := fun _ => rfl
  rw [h, h]
  simp only [Rat.le_iff, Rat.ofInt_num, Rat.ofInt_den, Int.natCast_one, Int.mul_one]

private theorem vkcb_intCast_lt_iff {a b : Int} : (a : Rat) < (b : Rat) ↔ a < b := by
  constructor
  · intro h
    have hle : a ≤ b := vkcb_intCast_le_iff.mp (Rat.le_of_lt h)
    have hne : a ≠ b := fun heq => Rat.ne_of_lt h (by subst heq; rfl)
    omega
  · intro h
    exact Rat.lt_of_le_of_ne (vkcb_intCast_le_iff.mpr (by omega))
      (fun heq => by have := Rat.intCast_inj.mp heq; omega)

private theorem vkcb_ofI_pos {a : Int} (h : 0 < a) : (0 : CReal) < CReal.ofRat (a : Rat) :=
  (vkcb_ofRat_lt_iff 0 (a : Rat)).mpr (vkcb_intCast_lt_iff.mpr h)


/-! ## 3b. Constructive 1D Continuity, Bisection IVT, & Flagship UV-Cell Sign Invariance -/

/-- Epsilon-delta continuity of a real function `f : CReal → CReal` at `t`. -/
@[expose] public def VkcbCont1D (f : CReal → CReal) (t : CReal) : Prop :=
  ∀ eps : CReal, (0 : CReal) < eps →
    ∃ del : CReal, (0 : CReal) < del ∧
      ∀ s : CReal, -del < s - t → s - t < del → -eps < f s - f t ∧ f s - f t < eps

private theorem vkcb_creal_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total (0 : CReal) x with h | h
  · have := CReal.mul_le_mul_of_nonneg_left h h; rwa [CReal.mul_zero] at this
  · have hn : (0 : CReal) ≤ -x := by grind
    have := CReal.mul_le_mul_of_nonneg_left hn hn; grind

private theorem vkcb_cont1d_const (c t : CReal) : VkcbCont1D (fun _ => c) t := by
  intro eps heps; refine ⟨(1 : CReal), vkcb_zero_lt_one, fun s _ _ => by grind⟩

private theorem vkcb_cont1d_add {f g : CReal → CReal} {t : CReal}
    (hf : VkcbCont1D f t) (hg : VkcbCont1D g t) : VkcbCont1D (fun x => f x + g x) t := by
  open Classical in
  intro eps heps
  have he2 : (0 : CReal) < eps / (2 : CReal) := by
    have h2 : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
    grind
  obtain ⟨d1, hd1, h1⟩ := hf _ he2
  obtain ⟨d2, hd2, h2⟩ := hg _ he2
  refine ⟨if d1 ≤ d2 then d1 else d2, ?_, fun s hs1 hs2 => ?_⟩
  · split <;> assumption
  · have hda : -d1 < s - t ∧ s - t < d1 := by split at hs1 <;> split at hs2 <;> grind
    have hdb : -d2 < s - t ∧ s - t < d2 := by split at hs1 <;> split at hs2 <;> grind
    have ⟨a1, a2⟩ := h1 s hda.1 hda.2
    have ⟨b1, b2⟩ := h2 s hdb.1 hdb.2
    have h2ne : (2 : CReal) ≠ 0 := fun h => ((vkcb_ofRat_lt_iff 0 2).mpr (by decide)).2 h.symm
    grind

private theorem vkcb_cont1d_sub {f g : CReal → CReal} {t : CReal}
    (hf : VkcbCont1D f t) (hg : VkcbCont1D g t) : VkcbCont1D (fun x => f x - g x) t := by
  open Classical in
  intro eps heps
  have he2 : (0 : CReal) < eps / (2 : CReal) := by
    have h2 : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
    grind
  obtain ⟨d1, hd1, h1⟩ := hf _ he2
  obtain ⟨d2, hd2, h2⟩ := hg _ he2
  refine ⟨if d1 ≤ d2 then d1 else d2, ?_, fun s hs1 hs2 => ?_⟩
  · split <;> assumption
  · have hda : -d1 < s - t ∧ s - t < d1 := by split at hs1 <;> split at hs2 <;> grind
    have hdb : -d2 < s - t ∧ s - t < d2 := by split at hs1 <;> split at hs2 <;> grind
    have ⟨a1, a2⟩ := h1 s hda.1 hda.2
    have ⟨b1, b2⟩ := h2 s hdb.1 hdb.2
    have h2ne : (2 : CReal) ≠ 0 := fun h => ((vkcb_ofRat_lt_iff 0 2).mpr (by decide)).2 h.symm
    grind

private theorem vkcb_cont1d_mul {f g : CReal → CReal} {t : CReal}
    (hf : VkcbCont1D f t) (hg : VkcbCont1D g t) : VkcbCont1D (fun x => f x * g x) t := by
  open Classical in
  intro eps heps
  let M : CReal := (if 0 ≤ f t then f t else -f t) + (if 0 ≤ g t then g t else -g t) + (1 : CReal)
  have hM : (1 : CReal) ≤ M := by dsimp [M]; split <;> split <;> grind
  have hMpos : (0 : CReal) < M := by grind
  have hMne : M ≠ 0 := fun h => hMpos.2 h.symm
  have h3pos : (0 : CReal) < (3 : CReal) := (vkcb_ofRat_lt_iff 0 3).mpr (by decide)
  have h3ne : (3 : CReal) ≠ 0 := fun h => h3pos.2 h.symm
  have h3Mpos : (0 : CReal) < (3 : CReal) * M := by
    have := vkcb_mul_lt_left hMpos h3pos; rwa [CReal.mul_zero] at this
  have hdivPos : (0 : CReal) < eps / ((3 : CReal) * M) := by
    have hinv : (0 : CReal) < ((3 : CReal) * M)⁻¹ := Classical.byContradiction fun hn => by
      have hle : ((3 : CReal) * M)⁻¹ ≤ (0 : CReal) := by grind
      have h1 := CReal.mul_le_mul_of_nonneg_left hle h3Mpos.1
      rw [CReal.mul_inv_cancel (fun h => h3Mpos.2 h.symm), CReal.mul_zero] at h1; grind
    rw [CReal.div_eq_mul_inv]
    have := vkcb_mul_lt_left hinv heps; rwa [CReal.mul_zero] at this
  let e1 : CReal :=
    if eps / ((3 : CReal) * M) ≤ (1 : CReal) then eps / ((3 : CReal) * M) else (1 : CReal)
  have he1pos : (0 : CReal) < e1 := by
    dsimp [e1]; split
    · exact hdivPos
    · exact vkcb_zero_lt_one
  obtain ⟨d1, hd1, h1⟩ := hf e1 he1pos
  obtain ⟨d2, hd2, h2⟩ := hg e1 he1pos
  refine ⟨if d1 ≤ d2 then d1 else d2, ?_, fun s hs1 hs2 => ?_⟩
  · split <;> assumption
  · have hda : -d1 < s - t ∧ s - t < d1 := by split at hs1 <;> split at hs2 <;> grind
    have hdb : -d2 < s - t ∧ s - t < d2 := by split at hs1 <;> split at hs2 <;> grind
    have ⟨a1, a2⟩ := h1 s hda.1 hda.2
    have ⟨b1, b2⟩ := h2 s hdb.1 hdb.2
    have he1le1 : e1 ≤ (1 : CReal) := by dsimp [e1]; split <;> grind
    have he1M : e1 * M ≤ eps / (3 : CReal) := by
      have h1' : e1 ≤ eps / ((3 : CReal) * M) := by dsimp [e1]; split <;> grind
      have h2' := CReal.mul_le_mul_of_nonneg_right h1' hMpos.1
      have h3' : eps / ((3 : CReal) * M) * M = eps / (3 : CReal) := by grind
      rwa [h3'] at h2'
    have hft : -M ≤ f t ∧ f t ≤ M := by dsimp [M]; split <;> split <;> grind
    have hgt : -M ≤ g t ∧ g t ≤ M := by dsimp [M]; split <;> split <;> grind
    let df := f s - f t
    let dg := g s - g t
    have hId : f s * g s - f t * g t = df * g t + f t * dg + df * dg := by dsimp [df, dg]; grind
    have hMulB : ∀ {a b A B : CReal}, (-A ≤ a ∧ a ≤ A) → (-B ≤ b ∧ b ≤ B) →
        -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
      intro a b A B ha hb
      have p1 : (0 : CReal) ≤ (A - a) * (B - b) := by
        have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ B -
          b) (by grind : (0 : CReal) ≤ A - a)
        rwa [CReal.mul_zero] at this
      have p2 : (0 : CReal) ≤ (A + a) * (B + b) := by
        have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ B +
          b) (by grind : (0 : CReal) ≤ A + a)
        rwa [CReal.mul_zero] at this
      have p3 : (0 : CReal) ≤ (A - a) * (B + b) := by
        have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ B +
          b) (by grind : (0 : CReal) ≤ A - a)
        rwa [CReal.mul_zero] at this
      have p4 : (0 : CReal) ≤ (A + a) * (B - b) := by
        have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ B -
          b) (by grind : (0 : CReal) ≤ A + a)
        rwa [CReal.mul_zero] at this
      grind
    have hMulStrict : ∀ {a b A : CReal}, (-A < a ∧ a < A) → (-A < b ∧ b < A) →
        -(A * A) < a * b ∧ a * b < A * A := by
      intro a b A ha hb
      have p1 : (0 : CReal) < (A - a) * (A - b) := by
        have := vkcb_mul_lt_left (by grind : (0 : CReal) < A - b) (by grind : (0 : CReal) < A - a)
        rwa [CReal.mul_zero] at this
      have p2 : (0 : CReal) < (A + a) * (A + b) := by
        have := vkcb_mul_lt_left (by grind : (0 : CReal) < A + b) (by grind : (0 : CReal) < A + a)
        rwa [CReal.mul_zero] at this
      have p3 : (0 : CReal) < (A - a) * (A + b) := by
        have := vkcb_mul_lt_left (by grind : (0 : CReal) < A + b) (by grind : (0 : CReal) < A - a)
        rwa [CReal.mul_zero] at this
      have p4 : (0 : CReal) < (A + a) * (A - b) := by
        have := vkcb_mul_lt_left (by grind : (0 : CReal) < A - b) (by grind : (0 : CReal) < A + a)
        rwa [CReal.mul_zero] at this
      grind
    have hT1 := hMulB (a := df) (b := g t) ⟨a1.1, a2.1⟩ hgt
    have hT2 := hMulB (a := f t) (b := dg) hft ⟨b1.1, b2.1⟩
    have hT3 := hMulStrict (a := df) (b := dg) ⟨a1, a2⟩ ⟨b1, b2⟩
    have he1sq : e1 * e1 ≤ e1 * M :=
      CReal.mul_le_mul_of_nonneg_left (CReal.le_trans he1le1 hM) he1pos.1
    rw [hId]; grind

private theorem vkcb_cont1d_div_pos {f g : CReal → CReal} {t : CReal}
    (hf : VkcbCont1D f t) (hg : VkcbCont1D g t) (hgpos : (0 : CReal) < g t) :
    VkcbCont1D (fun x => f x / g x) t := by
  open Classical in
  have hInv : VkcbCont1D (fun x => (g x)⁻¹) t := by
    intro eps heps
    have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
    have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
    let half := g t / (2 : CReal)
    have hhalfPos : (0 : CReal) < half := by dsimp [half]; grind
    have hProdHPos : (0 : CReal) < half * g t := by
      have := vkcb_mul_lt_left hgpos hhalfPos; rwa [CReal.mul_zero] at this
    let e2 := eps * (half * g t)
    have he2Pos : (0 : CReal) < e2 := by
      dsimp [e2]; have := vkcb_mul_lt_left hProdHPos heps; rwa [CReal.mul_zero] at this
    let eg := if half ≤ e2 then half else e2
    have hegPos : (0 : CReal) < eg := by dsimp [eg]; split <;> assumption
    obtain ⟨d, hd, hdg⟩ := hg eg hegPos
    refine ⟨d, hd, fun s hs1 hs2 => ?_⟩
    have ⟨g1, g2⟩ := hdg s hs1 hs2
    have hgsPos : half < g s := by dsimp [eg] at g1; split at g1 <;> grind
    have hgsNe : g s ≠ 0 := fun h => by grind
    have hgtNe : g t ≠ 0 := fun h => hgpos.2 h.symm
    have hId : (g s)⁻¹ - (g t)⁻¹ = (g t - g s) / (g s * g t) := by grind
    have hProdGt : half * g t < g s * g t := vkcb_mul_lt_right hgsPos hgpos
    have hProdPos : (0 : CReal) < g s * g t :=
      ⟨CReal.le_trans hProdHPos.1 hProdGt.1, fun heq =>
        hProdHPos.2 (CReal.le_antisymm hProdHPos.1 (heq ▸ hProdGt.1))⟩
    have hProdNe : g s * g t ≠ 0 := fun h => hProdPos.2 h.symm
    have hBound : -e2 < g t - g s ∧ g t - g s < e2 := by
      dsimp [eg] at g1 g2; split at g1 <;> split at g2 <;> grind
    have hEpsMul : e2 < eps * (g s * g t) := by
      dsimp [e2]; exact vkcb_mul_lt_left hProdGt heps
    have hInvPos : (0 : CReal) < (g s * g t)⁻¹ := Classical.byContradiction fun hn => by
      have hle : (g s * g t)⁻¹ ≤ (0 : CReal) := by grind
      have h1 := CReal.mul_le_mul_of_nonneg_left hle hProdPos.1
      rw [CReal.mul_inv_cancel hProdNe, CReal.mul_zero] at h1; grind
    rw [hId, CReal.div_eq_mul_inv]
    constructor
    · have h1 : -(eps * (g s * g t)) < g t - g s := by grind
      have h2 := vkcb_mul_lt_right h1 hInvPos
      have h3 : -(eps * (g s * g t)) * (g s * g t)⁻¹ = -eps := by grind
      rwa [h3] at h2
    · have h1 : g t - g s < eps * (g s * g t) := by grind
      have h2 := vkcb_mul_lt_right h1 hInvPos
      have h3 : (eps * (g s * g t)) * (g s * g t)⁻¹ = eps := by grind
      rwa [h3] at h2
  have hEq : (fun x => f x / g x) = (fun x => f x * (g x)⁻¹) := by
    funext x; exact CReal.div_eq_mul_inv _ _
  rw [hEq]; exact vkcb_cont1d_mul hf hInv

private noncomputable def vkcbBisectStep (f : CReal → CReal) (iv : Rat × Rat) : Rat × Rat :=
  open Classical in
  let mid := (iv.1 + iv.2) / 2
  if f (CReal.ofRat mid) ≤ (0 : CReal) then (mid, iv.2) else (iv.1, mid)

private noncomputable def vkcbBisectIter (f : CReal → CReal) : Nat → Rat × Rat
  | 0 => (0, 1)
  | n + 1 => vkcbBisectStep f (vkcbBisectIter f n)

private theorem vkcb_bisect_width (f : CReal → CReal) (n : Nat) :
    (vkcbBisectIter f n).2 - (vkcbBisectIter f n).1 = twoPowInv n := by
  induction n with
  | zero => unfold vkcbBisectIter twoPowInv; simp only [Rat.pow_zero]; grind
  | succ k ih =>
    simp only [vkcbBisectIter, vkcbBisectStep]
    have htp : twoPowInv (k + 1) = twoPowInv k / 2 := by
      unfold twoPowInv; rw [Rat.pow_succ]; grind
    rw [htp]
    split <;> grind

private theorem vkcb_rat_mid_bounds {a b : Rat} (h : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  have h2 : (0 : Rat) < 2 := by decide
  grind

private theorem vkcb_bisect_inv (f : CReal → CReal)
    (h0 : f (0 : CReal) ≤ (0 : CReal)) (h1 : (0 : CReal) < f (1 : CReal)) (n : Nat) :
    (vkcbBisectIter f n).1 ≤ (vkcbBisectIter f n).2 ∧
    0 ≤ (vkcbBisectIter f n).1 ∧ (vkcbBisectIter f n).2 ≤ 1 ∧
    f (CReal.ofRat (vkcbBisectIter f n).1) ≤ (0 : CReal) ∧
    (0 : CReal) < f (CReal.ofRat (vkcbBisectIter f n).2) := by
  induction n with
  | zero =>
    exact ⟨(by decide : (0 : Rat) ≤ 1), (by decide : (0 : Rat) ≤ 0), (by decide : (1 : Rat) ≤ 1),
      h0, h1⟩
  | succ k ih =>
    rcases ih with ⟨h12, h0lo, hhi1, hf0, hf1⟩
    have ⟨hm1, hm2⟩ := vkcb_rat_mid_bounds h12
    simp only [vkcbBisectIter, vkcbBisectStep]
    split
    · rename_i hm
      exact ⟨hm2, Rat.le_trans h0lo hm1, hhi1, hm, hf1⟩
    · rename_i hm
      have hgt : (0 : CReal) < f (CReal.ofRat (((vkcbBisectIter f k).1 +
        (vkcbBisectIter f k).2) / 2)) := by
        rcases CReal.le_total (0 : CReal) (f (CReal.ofRat (((vkcbBisectIter f k).1 +
          (vkcbBisectIter f k).2) / 2))) with hge | hle
        · exact ⟨hge, fun h => hm (h ▸ CReal.le_refl _)⟩
        · exact False.elim (hm hle)
      exact ⟨hm1, h0lo, Rat.le_trans hm2 hhi1, hf0, hgt⟩

private theorem vkcb_two_pow_pos (n : Nat) : (0 : Rat) < (2 : Rat) ^ n :=
  Rat.pow_pos (by decide)

private theorem vkcb_twoPowInv_pos (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv
  have hp : (0 : Rat) < (2 : Rat) ^ n := vkcb_two_pow_pos n
  have h1 : (1 / (2 : Rat) ^ n) * (2 : Rat) ^ n = 1 := by grind
  rcases Rat.le_total (a := 1 / (2 : Rat) ^ n) (b := 0) with hle | hge
  · exfalso
    have hmul : (1 / (2 : Rat) ^ n) * (2 : Rat) ^ n ≤ 0 * (2 : Rat) ^ n :=
      Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hp)
    grind
  · refine Rat.lt_of_le_of_ne hge ?_
    intro heq; rw [← heq] at h1; grind

private theorem vkcb_bisect_nested (f : CReal → CReal) {m n : Nat} (hmn : m ≤ n) :
    (vkcbBisectIter f m).1 ≤ (vkcbBisectIter f n).1 ∧
    (vkcbBisectIter f n).2 ≤ (vkcbBisectIter f m).2 := by
  induction hmn with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step k _ ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hw : (0 : Rat) ≤ (vkcbBisectIter f k).2 - (vkcbBisectIter f k).1 := by
      rw [vkcb_bisect_width]
      exact Rat.le_of_lt (vkcb_twoPowInv_pos k)
    have hle : (vkcbBisectIter f k).1 ≤ (vkcbBisectIter f k).2 := by grind
    have ⟨hm1, hm2⟩ := vkcb_rat_mid_bounds hle
    simp only [vkcbBisectIter, vkcbBisectStep]
    split
    · exact ⟨Rat.le_trans ih1 hm1, ih2⟩
    · exact ⟨ih1, Rat.le_trans hm2 ih2⟩

/-- Constructive bisection Intermediate Value Theorem on `[0, 1]`: a continuous real function
with no zeroes on `[0, 1]` cannot change sign between `0` and `1`! -/
public theorem vkcb_creal_ivt_sign_const {f : CReal → CReal}
    (hCont : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D f t)
    (hNz : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) → f t ≠ (0 : CReal)) :
    (f (0 : CReal) < (0 : CReal) ↔ f (1 : CReal) < (0 : CReal)) := by
  have hDir : ∀ g : CReal → CReal,
      (∀ t, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D g t) →
      (∀ t, (0 : CReal) ≤ t → t ≤ (1 : CReal) → g t ≠ (0 : CReal)) →
      g (0 : CReal) < (0 : CReal) → ¬ ((0 : CReal) < g (1 : CReal)) := by
    intro g hgC hgNz hg0 hg1
    have htpPos : ∀ n : Nat, (0 : Rat) < twoPowInv n := vkcb_twoPowInv_pos
    have htpNN : ∀ n : Nat, (0 : Rat) ≤ twoPowInv n := fun n => Rat.le_of_lt (htpPos n)
    let seq : RegSeq := {
      approx := fun n => (vkcbBisectIter g n).1
      regular := fun m n => by
        have hpair : ∀ i j : Nat, i ≤ j →
            ((vkcbBisectIter g i).1 - (vkcbBisectIter g j).1).abs ≤
              twoPowInv i + twoPowInv j := by
          intro i j hij
          have hnest := vkcb_bisect_nested g hij
          have hinvj := vkcb_bisect_inv g hg0.1 hg1 j
          have hw := vkcb_bisect_width g i
          have hdiff : (vkcbBisectIter g j).1 - (vkcbBisectIter g i).1 ≤ twoPowInv i := by grind
          have habs : ((vkcbBisectIter g i).1 - (vkcbBisectIter g j).1).abs =
              (vkcbBisectIter g j).1 - (vkcbBisectIter g i).1 := by
            rw [Rat.abs_sub_comm, Rat.abs_of_nonneg (by grind)]
          have hj0 := htpNN j
          rw [habs]; grind
        cases Nat.le_total m n with
        | inl h => exact hpair m n h
        | inr h => rw [Rat.abs_sub_comm, Rat.add_comm]; exact hpair n m h
    }
    let c : CReal := Quotient.mk RegSeq.setoid seq
    have hbounds : ∀ k : Nat,
        CReal.ofRat (vkcbBisectIter g k).1 ≤ c ∧ c ≤ CReal.ofRat (vkcbBisectIter g k).2 := by
      intro k
      let lo := (vkcbBisectIter g k).1
      let hi := (vkcbBisectIter g k).2
      have hinvk := vkcb_bisect_inv g hg0.1 hg1 k
      let bk : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, by grind⟩
      have hball : CReal.inBall c bk := by
        apply CReal.inBall_of_approx seq bk
        intro n
        dsimp only [bk, seq]
        have hnn := htpNN n
        have hAbsIff : ∀ x r : Rat, x.abs ≤ r ↔ -r ≤ x ∧ x ≤ r := fun x r => by
          unfold Rat.abs; split <;> grind
        cases Nat.le_total k n with
        | inl hle =>
          have hnest := vkcb_bisect_nested g hle
          have hinvn := vkcb_bisect_inv g hg0.1 hg1 n
          rw [hAbsIff]; grind
        | inr hle =>
          have hnest := vkcb_bisect_nested g hle
          have hinvn := vkcb_bisect_inv g hg0.1 hg1 n
          have hw := vkcb_bisect_width g n
          rw [hAbsIff]; grind
      have hlo_eq : bk.mid - bk.rad = lo := by dsimp [bk]; grind
      have hhi_eq : bk.mid + bk.rad = hi := by dsimp [bk]; grind
      have hb1 := hball.1; rw [hlo_eq] at hb1
      have hb2 := hball.2; rw [hhi_eq] at hb2
      exact ⟨hb1, hb2⟩
    have hc0 : (0 : CReal) ≤ c := (hbounds 0).1
    have hc1 : c ≤ (1 : CReal) := (hbounds 0).2
    have hcnz : g c ≠ (0 : CReal) := hgNz c hc0 hc1
    have hFindK : ∀ del : CReal, (0 : CReal) < del →
        ∃ k : Nat, CReal.ofRat (twoPowInv k) < del := by
      intro del hdel
      have hdelNe : del ≠ (0 : CReal) := fun h => hdel.2 h.symm
      have hInvBound : ∃ M : Rat, (0 : Rat) < M ∧ del⁻¹ ≤ CReal.ofRat M := by
        generalize hEq : del⁻¹ = y
        induction y using Quotient.ind with | _ a =>
        have hAbsNN : (0 : Rat) ≤ (a.approx 0).abs := by unfold Rat.abs; split <;> grind
        let M : Rat := (a.approx 0).abs + 2
        have hMPos : (0 : Rat) < M := by dsimp [M]; grind
        let bM : RatBall := ⟨0, M, Rat.le_of_lt hMPos⟩
        have hIn : CReal.inBall (Quotient.mk RegSeq.setoid a) bM := by
          apply CReal.inBall_of_approx a bM
          intro n
          have hreg := a.regular 0 n
          have htp0 : twoPowInv 0 = 1 := by unfold twoPowInv; simp only [Rat.pow_zero]; grind
          rw [htp0] at hreg
          have hAbsIff : ∀ x r : Rat, x.abs ≤ r ↔ -r ≤ x ∧ x ≤ r := fun x r => by
            unfold Rat.abs; split <;> grind
          have hreg' := (hAbsIff _ _).mp hreg
          have ha0 : -(a.approx 0).abs ≤ a.approx 0 ∧ a.approx 0 ≤ (a.approx 0).abs :=
            (hAbsIff _ _).mp Rat.le_refl
          dsimp only [bM, M]
          rw [hAbsIff]; grind
        have hLe : Quotient.mk RegSeq.setoid a ≤ CReal.ofRat M := by
          have h2 := hIn.2
          have h0M : bM.mid + bM.rad = M := by dsimp [bM]; grind
          rwa [h0M] at h2
        exact ⟨M, hMPos, hLe⟩
      obtain ⟨M, hMPos, hInvLe⟩ := hInvBound
      have hRatPow : ∃ k : Nat, M < (2 : Rat) ^ k := by
        have hNatLt : ∀ n : Nat, n < 2 ^ n := fun n => by
          induction n with | zero => omega | succ j ih => omega
        have hMLe : M ≤ ((M.num.natAbs : Int) : Rat) := by
          rw [Rat.le_iff, Rat.num_intCast, Rat.den_intCast]
          have hd : (1 : Int) ≤ (M.den : Int) := by have := M.den_pos; omega
          have h1 := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M.num.natAbs)
          have h2 : M.num ≤ (M.num.natAbs : Int) := Int.le_natAbs
          omega
        let k := M.num.natAbs + 1
        have hPowCast : ∀ j : Nat, ((2 ^ j : Nat) : Int) = (2 : Int) ^ j := fun j => by
          induction j with
          | zero => rfl
          | succ r ihr => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ihr]; rfl
        have hRatPowCast : ∀ j : Nat, (((2 ^ j : Nat) : Int) : Rat) = (2 : Rat) ^ j := fun j => by
          induction j with
          | zero => simp only [Nat.pow_zero, Rat.pow_zero]; rfl
          | succ r ihr =>
            rw [Nat.pow_succ, Int.natCast_mul, Rat.intCast_mul, ihr, Rat.pow_succ]; rfl
        have hkLt : ((M.num.natAbs : Int) : Rat) < (2 : Rat) ^ k := by
          rw [← hRatPowCast k, vkcb_intCast_lt_iff]
          have hNat : M.num.natAbs < 2 ^ k := by have := hNatLt k; dsimp [k] at *; omega
          exact Int.ofNat_lt.mpr hNat
        exact ⟨k, by grind⟩
      obtain ⟨k, hk⟩ := hRatPow
      refine ⟨k, ?_⟩
      have hTwoKPos : (0 : Rat) < (2 : Rat) ^ k := vkcb_two_pow_pos k
      have hTwoInvPos : (0 : CReal) < CReal.ofRat (twoPowInv k) := by
        rw [← CReal.ofRat_zero, vkcb_ofRat_lt_iff]; exact htpPos k
      have hMul1 : CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k) = (1 : CReal) := by
        rw [← CReal.ofRat_mul]
        have h1 : twoPowInv k * (2 : Rat) ^ k = 1 := by unfold twoPowInv; grind
        rw [h1]; rfl
      have hInvLt : del⁻¹ < CReal.ofRat ((2 : Rat) ^ k) := by
        have hMLt : CReal.ofRat M < CReal.ofRat ((2 : Rat) ^ k) := by
          rw [vkcb_ofRat_lt_iff]; exact hk
        exact ⟨CReal.le_trans hInvLe hMLt.1, fun heq =>
          hMLt.2 (CReal.le_antisymm hMLt.1 (heq ▸ hInvLe))⟩
      have hProdPos : (0 : CReal) < del * CReal.ofRat (twoPowInv k) := by
        have hnn := CReal.mul_nonneg hdel.1 hTwoInvPos.1
        refine ⟨hnn, fun heq => ?_⟩
        have : del * CReal.ofRat (twoPowInv k) * (CReal.ofRat ((2 : Rat) ^ k) * del⁻¹) =
          (0 : CReal) := by
          rw [← heq]; grind
        have hEq1 : del * CReal.ofRat (twoPowInv k) * (CReal.ofRat ((2 : Rat) ^ k) * del⁻¹) =
          (1 : CReal) := by
          have := CReal.mul_inv_cancel hdelNe
          calc del * CReal.ofRat (twoPowInv k) * (CReal.ofRat ((2 : Rat) ^ k) * del⁻¹)
              = (del * del⁻¹) * (CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k)) := by
                grind
            _ = (1 : CReal) * (1 : CReal) := by rw [this, hMul1]
            _ = (1 : CReal) := CReal.one_mul _
        exact vkcb_zero_lt_one.2 (hEq1 ▸ this).symm
      have hLe : CReal.ofRat (twoPowInv k) ≤ del := by
        have h := CReal.mul_le_mul_of_nonneg_left hInvLt.1 hProdPos.1
        have hL : del * CReal.ofRat (twoPowInv k) * del⁻¹ = CReal.ofRat (twoPowInv k) := by
          have := CReal.mul_inv_cancel hdelNe
          calc del * CReal.ofRat (twoPowInv k) * del⁻¹
              = (del * del⁻¹) * CReal.ofRat (twoPowInv k) := by grind
            _ = (1 : CReal) * CReal.ofRat (twoPowInv k) := by rw [this]
            _ = CReal.ofRat (twoPowInv k) := CReal.one_mul _
        have hR : del * CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k) = del := by
          calc del * CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k)
              = del * (CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k)) := by grind
            _ = del * (1 : CReal) := by rw [hMul1]
            _ = del := CReal.mul_one _
        rwa [hL, hR] at h
      refine ⟨hLe, fun heq => hInvLt.2 ?_⟩
      have h := CReal.mul_inv_cancel hdelNe
      have hEq1 : del⁻¹ * CReal.ofRat (twoPowInv k) = del⁻¹ * del := by rw [heq]
      have hEq2 : del⁻¹ * CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k) =
          del⁻¹ * del * CReal.ofRat ((2 : Rat) ^ k) := by rw [hEq1]
      have hL : del⁻¹ * CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k) = del⁻¹ := by
        calc del⁻¹ * CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k)
            = del⁻¹ * (CReal.ofRat (twoPowInv k) * CReal.ofRat ((2 : Rat) ^ k)) := by grind
          _ = del⁻¹ * (1 : CReal) := by rw [hMul1]
          _ = del⁻¹ := CReal.mul_one _
      have hR : del⁻¹ * del * CReal.ofRat ((2 : Rat) ^ k) = CReal.ofRat ((2 : Rat) ^ k) := by
        calc del⁻¹ * del * CReal.ofRat ((2 : Rat) ^ k)
            = (del * del⁻¹) * CReal.ofRat ((2 : Rat) ^ k) := by grind
          _ = (1 : CReal) * CReal.ofRat ((2 : Rat) ^ k) := by rw [h]
          _ = CReal.ofRat ((2 : Rat) ^ k) := CReal.one_mul _
      rwa [hL, hR] at hEq2
    rcases CReal.le_total (0 : CReal) (g c) with hpos | hneg
    · have hgt : (0 : CReal) < g c := ⟨hpos, fun h => hcnz h.symm⟩
      obtain ⟨del, hdel, hC⟩ := hgC c hc0 hc1 (g c) hgt
      obtain ⟨k, hk⟩ := hFindK del hdel
      have ⟨hlo, hhi⟩ := hbounds k
      have hinvk := vkcb_bisect_inv g hg0.1 hg1 k
      have hw := vkcb_bisect_width g k
      have hdiff : CReal.ofRat (vkcbBisectIter g k).2 - CReal.ofRat (vkcbBisectIter g k).1 =
          CReal.ofRat (twoPowInv k) := by rw [← CReal.ofRat_sub, hw]
      have hStep := hC (CReal.ofRat (vkcbBisectIter g k).1) (by grind) (by grind)
      grind
    · have hlt : g c < (0 : CReal) := ⟨hneg, hcnz⟩
      have hpos : (0 : CReal) < -g c := by grind
      obtain ⟨del, hdel, hC⟩ := hgC c hc0 hc1 (-g c) hpos
      obtain ⟨k, hk⟩ := hFindK del hdel
      have ⟨hlo, hhi⟩ := hbounds k
      have hinvk := vkcb_bisect_inv g hg0.1 hg1 k
      have hw := vkcb_bisect_width g k
      have hdiff : CReal.ofRat (vkcbBisectIter g k).2 - CReal.ofRat (vkcbBisectIter g k).1 =
          CReal.ofRat (twoPowInv k) := by rw [← CReal.ofRat_sub, hw]
      have hStep := hC (CReal.ofRat (vkcbBisectIter g k).2) (by grind) (by grind)
      grind
  constructor
  · intro hf0
    have hnotPos := hDir f hCont hNz hf0
    have hnz1 := hNz (1 : CReal) vkcb_zero_lt_one.1 (CReal.le_refl _)
    rcases CReal.le_total (0 : CReal) (f (1 : CReal)) with hge | hle
    · exact False.elim (hnotPos ⟨hge, fun h => hnz1 h.symm⟩)
    · exact ⟨hle, hnz1⟩
  · intro hf1
    let g : CReal → CReal := fun t => -f t
    have hgC : ∀ t, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D g t := by
      intro t h0 h1 eps heps
      obtain ⟨d, hd, hC⟩ := hCont t h0 h1 eps heps
      exact ⟨d, hd, fun s s1 s2 => by have := hC s s1 s2; dsimp [g]; grind⟩
    have hgNz : ∀ t, (0 : CReal) ≤ t → t ≤ (1 : CReal) → g t ≠ 0 := fun t h0 h1 h =>
      hNz t h0 h1 (by dsimp [g] at h; grind)
    have hnotPos := hDir g hgC hgNz
    have hnz0 := hNz (0 : CReal) (CReal.le_refl _) vkcb_zero_lt_one.1
    exact Classical.byContradiction fun hnot => by
      have hf0pos : (0 : CReal) < f (0 : CReal) := by grind
      have hg0neg : g (0 : CReal) < (0 : CReal) := by dsimp [g]; grind
      have hg1pos : (0 : CReal) < g (1 : CReal) := by dsimp [g]; grind
      exact hnotPos hg0neg hg1pos

private theorem vkcb_chart_cont1d {s : VkabSurfModel} (hS : VkabSurfValid s)
    {uFn vFn : CReal → CReal} {t : CReal}
    (hu : VkcbCont1D uFn t) (hv : VkcbCont1D vFn t) :
    VkcbCont1D (fun x => (vkcbChartReal s (uFn x) (vFn x)).1) t ∧
    VkcbCont1D (fun x => (vkcbChartReal s (uFn x) (vFn x)).2.1) t ∧
    VkcbCont1D (fun x => (vkcbChartReal s (uFn x) (vFn x)).2.2) t := by
  have hscPos : (0 : CReal) < CReal.ofRat ((s.frameScale : Int) : Rat) :=
    vkcb_ofI_pos (by have := hS.2.2.1; omega)
  have hSqNN := vkcb_creal_sq_nonneg
  have hc := vkcb_cont1d_const
  have ha := @vkcb_cont1d_add
  have hs := @vkcb_cont1d_sub
  have hm := @vkcb_cont1d_mul
  have hd := @vkcb_cont1d_div_pos
  have h3 : ∀ (a1 a2 a3 d : CReal → CReal),
      VkcbCont1D a1 t → VkcbCont1D a2 t → VkcbCont1D a3 t → VkcbCont1D d t →
      (0 : CReal) < d t →
      VkcbCont1D (fun x => CReal.ofRat (s.cx : Rat) +
        (a1 x * CReal.ofRat (s.ux : Rat) + a2 x * CReal.ofRat (s.vx : Rat) +
          a3 x * CReal.ofRat (s.wx : Rat)) / (d x * CReal.ofRat ((s.frameScale : Int) : Rat))) t ∧
      VkcbCont1D (fun x => CReal.ofRat (s.cy : Rat) +
        (a1 x * CReal.ofRat (s.uy : Rat) + a2 x * CReal.ofRat (s.vy : Rat) +
          a3 x * CReal.ofRat (s.wy : Rat)) / (d x * CReal.ofRat ((s.frameScale : Int) : Rat))) t ∧
      VkcbCont1D (fun x => CReal.ofRat (s.cz : Rat) +
        (a1 x * CReal.ofRat (s.uz : Rat) + a2 x * CReal.ofRat (s.vz : Rat) +
          a3 x * CReal.ofRat (s.wz : Rat)) / (d x * CReal.ofRat ((s.frameScale : Int) : Rat))) t :=
            by
    intro a1 a2 a3 d ha1 ha2 ha3 hdd hdpos
    have hdenC := hm hdd (hc (CReal.ofRat ((s.frameScale : Int) : Rat)) t)
    have hdenPos : (0 : CReal) < d t * CReal.ofRat ((s.frameScale : Int) : Rat) := by
      have := vkcb_mul_lt_left hscPos hdpos; rwa [CReal.mul_zero] at this
    exact ⟨ha (hc _ t) (hd (ha (ha (hm ha1 (hc _ t)) (hm ha2 (hc _ t))) (hm ha3 (hc _ t))) hdenC
      hdenPos),
           ha (hc _ t) (hd (ha (ha (hm ha1 (hc _ t)) (hm ha2 (hc _ t))) (hm ha3 (hc _ t))) hdenC
             hdenPos),
           ha (hc _ t) (hd (ha (ha (hm ha1 (hc _ t)) (hm ha2 (hc _ t))) (hm ha3 (hc _ t))) hdenC
             hdenPos)⟩
  unfold vkcbChartReal
  by_cases h0 : s.kind = vkabSurfPlane
  · simp only [h0, ↓reduceIte]
    exact h3 uFn vFn (fun _ => 0) (fun _ => 1) hu hv (hc _ t) (hc _ t) vkcb_zero_lt_one
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.kind = vkabSurfCylinder
    · simp only [h1, ↓reduceIte]
      exact h3 _ _ _ (fun x => (1 : CReal) + uFn x * uFn x)
        (hm (hc _ t) (hs (hc _ t) (hm hu hu)))
        (hm (hm (hc _ t) (hc _ t)) hu)
        (hm hv (ha (hc _ t) (hm hu hu)))
        (ha (hc _ t) (hm hu hu)) (by have := hSqNN (uFn t); grind)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.kind = vkabSurfCone
      · simp only [h2, ↓reduceIte]
        exact h3 _ _ _ (fun x => (1 : CReal) + uFn x * uFn x)
          (hm (hm (hc _ t) hv) (hs (hc _ t) (hm hu hu)))
          (hm (hm (hm (hc _ t) (hc _ t)) hv) hu)
          (hm (hm (hc _ t) hv) (ha (hc _ t) (hm hu hu)))
          (ha (hc _ t) (hm hu hu)) (by have := hSqNN (uFn t); grind)
      · simp only [h2, ↓reduceIte]
        by_cases h3s : s.kind = vkabSurfSphere
        · simp only [h3s, ↓reduceIte]
          exact h3 _ _ _ (fun x => (1 : CReal) + uFn x * uFn x + vFn x * vFn x)
            (hm (hm (hc _ t) (hc _ t)) hu)
            (hm (hm (hc _ t) (hc _ t)) hv)
            (hm (hc _ t) (hs (hs (hc _ t) (hm hu hu)) (hm hv hv)))
            (ha (ha (hc _ t) (hm hu hu)) (hm hv hv))
            (by have := hSqNN (uFn t); have := hSqNN (vFn t); grind)
        · simp only [h3s, ↓reduceIte]
          have hpu := ha (hc (1 : CReal) t) (hm hu hu)
          have hmu := hs (hc (1 : CReal) t) (hm hu hu)
          have hpv := ha (hc (1 : CReal) t) (hm hv hv)
          have hmv := hs (hc (1 : CReal) t) (hm hv hv)
          have hreff := ha (hm (hc (CReal.ofRat (s.r1 : Rat)) t) hpv)
            (hm (hc (CReal.ofRat (s.r2 : Rat)) t) hmv)
          have hpuP : (0 : CReal) < (1 : CReal) + uFn t * uFn t := by have := hSqNN (uFn t); grind
          have hpvP : (0 : CReal) < (1 : CReal) + vFn t * vFn t := by have := hSqNN (vFn t); grind
          have hprodP : (0 : CReal) < ((1 : CReal) + uFn t * uFn t) * ((1 : CReal) +
            vFn t * vFn t) := by
            have := vkcb_mul_lt_left hpvP hpuP; rwa [CReal.mul_zero] at this
          exact h3 _ _ _ (fun x => ((1 : CReal) + uFn x * uFn x) * ((1 : CReal) + vFn x * vFn x))
            (hm hreff hmu)
            (hm hreff (hm (hc (2 : CReal) t) hu))
            (hm (hm (hc (CReal.ofRat (s.r2 : Rat)) t) (hm (hc (2 : CReal) t) hv)) hpu)
            (hm hpu hpv) hprodP

private theorem vkcb_surf_eval_cont1d (s : VkabSurfModel) {pFn : CReal → Pt3} {t : CReal}
    (hx : VkcbCont1D (fun x => (pFn x).1) t)
    (hy : VkcbCont1D (fun x => (pFn x).2.1) t)
    (hz : VkcbCont1D (fun x => (pFn x).2.2) t) :
    VkcbCont1D (fun x => vkabSurfEvalReal s (pFn x)) t := by
  have hc := vkcb_cont1d_const
  have ha := @vkcb_cont1d_add
  have hs := @vkcb_cont1d_sub
  have hm := @vkcb_cont1d_mul
  have hdx := hs hx (hc (CReal.ofRat (s.cx : Rat)) t)
  have hdy := hs hy (hc (CReal.ofRat (s.cy : Rat)) t)
  have hdz := hs hz (hc (CReal.ofRat (s.cz : Rat)) t)
  have hlx := ha (ha (hm hdx (hc (CReal.ofRat (s.ux : Rat)) t))
    (hm hdy (hc (CReal.ofRat (s.uy : Rat)) t))) (hm hdz (hc (CReal.ofRat (s.uz : Rat)) t))
  have hly := ha (ha (hm hdx (hc (CReal.ofRat (s.vx : Rat)) t))
    (hm hdy (hc (CReal.ofRat (s.vy : Rat)) t))) (hm hdz (hc (CReal.ofRat (s.vz : Rat)) t))
  have hlz := ha (ha (hm hdx (hc (CReal.ofRat (s.wx : Rat)) t))
    (hm hdy (hc (CReal.ofRat (s.wy : Rat)) t))) (hm hdz (hc (CReal.ofRat (s.wz : Rat)) t))
  unfold vkabSurfEvalReal
  by_cases h0 : s.kind = vkabSurfPlane
  · simp only [h0, ↓reduceIte]; exact hlz
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.kind = vkabSurfCylinder
    · simp only [h1, ↓reduceIte]; exact hs (ha (hm hlx hlx) (hm hly hly)) (hc _ t)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.kind = vkabSurfCone
      · simp only [h2, ↓reduceIte]
        exact hs (hm (hc _ t) (ha (hm hlx hlx) (hm hly hly))) (hm (hc _ t) (hm hlz hlz))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : s.kind = vkabSurfSphere
        · simp only [h3, ↓reduceIte]
          exact hs (ha (ha (hm hlx hlx) (hm hly hly)) (hm hlz hlz)) (hc _ t)
        · simp only [h3, ↓reduceIte]
          have hrho := ha (hm hlx hlx) (hm hly hly)
          have hqv := hs (ha (ha hrho (hm hlz hlz))
            (hc ((CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r1 : Rat)) *
                 (CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r1 : Rat))) t))
            (hc ((CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r2 : Rat)) *
                 (CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r2 : Rat))) t)
          exact hs (hm hqv hqv) (hm (hc _ t) hrho)

/-- **Flagship Theorem 2 (`vkcb_uv_cell_sign_invariant_set3`)**: On ANY path-connected 2D UV cell
(given by a continuous path `(uFn, vFn)` on `[0, 1]` avoiding all surface & slab zeroes of
`otherSol`), classifying ONE lifted rational interior witness `c` certifies EXACT `Set3`
membership `vkcbSolidSet3 otherSol (vkcbChartReal faceSurf u1 v1) ↔ cls = -1` at EVERY point
`(u1, v1)` in the cell! -/
public theorem vkcb_uv_cell_sign_invariant_set3
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel} {c : VkcbUvCellModel}
    (hFace : VkabSurfValid faceSurf) (hCell : VkcbUvCellValid faceSurf otherSol c)
    {uFn vFn : CReal → CReal}
    (hContU : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D uFn t)
    (hContV : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D vFn t)
    (hStart : uFn (0 : CReal) = CReal.ofRat (c.uNum : Rat) / CReal.ofRat ((c.qUv : Int) : Rat) ∧
              vFn (0 : CReal) = CReal.ofRat (c.vNum : Rat) / CReal.ofRat ((c.qUv : Int) : Rat))
    (hOff : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) →
      vkcbUvPointOffSolidBnd faceSurf otherSol (uFn t) (vFn t)) :
    let cls := vkcbClassifyUvCell faceSurf otherSol c
    vkcbClassifyCsgReal otherSol (vkcbChartReal faceSurf (uFn (1 : CReal)) (vFn (1 : CReal))) =
      cls ∧
    (vkcbSolidSet3 otherSol (vkcbChartReal faceSurf (uFn (1 : CReal)) (vFn (1 : CReal))) ↔
      cls = -1) := by
  have hqUvPos : 0 < c.qUv := by have := hCell.1; omega
  rcases hLift : vkcbLiftUvHom faceSurf c with ⟨px, py, pz, q3⟩
  have hCell' := hCell
  unfold VkcbUvCellValid at hCell'
  rw [hLift] at hCell'
  rcases hCell' with ⟨_, _, _, hq31, _, _, _, _, hSolValid⟩
  have hPtEq := vkcb_lift_uv_hom_eq_chart_real hFace hqUvPos
  rw [hLift] at hPtEq
  dsimp only at hPtEq
  have hClsEq : vkcbClassifyUvCell faceSurf otherSol c =
      vkcbClassifyCsgReal otherSol (vkcbChartReal faceSurf (uFn (0 : CReal)) (vFn (0 : CReal))) :=
        by
    unfold vkcbClassifyUvCell
    rw [hLift]
    dsimp only
    rw [vkcb_classify_csg_q_eq_real (by omega) hSolValid]
    rw [hPtEq, hStart.1, hStart.2]
  let pFn : CReal → Pt3 := fun t => vkcbChartReal faceSurf (uFn t) (vFn t)
  have hStepEq : ∀ (k : Nat) (hk : k < otherSol.nodes.length) (acc : List Int),
      vkcbEvalCsgNodeRealStep otherSol.surfs (pFn (0 : CReal)) acc (otherSol.nodes[k]'hk) =
      vkcbEvalCsgNodeRealStep otherSol.surfs (pFn (1 : CReal)) acc (otherSol.nodes[k]'hk) ∧
      ((∀ v ∈ acc, v = -1 ∨ v = 1) →
        vkcbEvalCsgNodeRealStep otherSol.surfs (pFn (1 : CReal)) acc (otherSol.nodes[k]'hk) = -1 ∨
        vkcbEvalCsgNodeRealStep otherSol.surfs (pFn (1 : CReal)) acc (otherSol.nodes[k]'hk) = 1) :=
          by
    intro k hk acc
    have ⟨hNd, _⟩ := hSolValid.2.2.2.2 k hk
    unfold vkcbEvalCsgNodeRealStep
    by_cases hop : (otherSol.nodes[k]'hk).op = vkabCsgLeaf
    · simp only [hop, ↓reduceIte]
      let nd := otherSol.nodes[k]'hk
      let s := otherSol.surfs.getD nd.leftIdx default
      have hContF : ∀ t, (0 : CReal) ≤ t → t ≤ (1 : CReal) →
          VkcbCont1D (fun x => vkabSurfEvalReal s (pFn x)) t := by
        intro t ht0 ht1
        have ⟨cx, cy, cz⟩ := vkcb_chart_cont1d hFace (hContU t ht0 ht1) (hContV t ht0 ht1)
        exact vkcb_surf_eval_cont1d s cx cy cz
      have hNzF : ∀ t, (0 : CReal) ≤ t → t ≤ (1 : CReal) → vkabSurfEvalReal s (pFn t) ≠ 0 :=
        fun t ht0 ht1 => (hOff t ht0 ht1 k hk hop).1
      have hIvtF := vkcb_creal_ivt_sign_const hContF hNzF
      have hNz0 := hNzF (0 : CReal) (CReal.le_refl _) vkcb_zero_lt_one.1
      have hNz1 := hNzF (1 : CReal) vkcb_zero_lt_one.1 (CReal.le_refl _)
      have hSgnEq :
          (open Classical in
            if vkabSurfEvalReal s (pFn (0 : CReal)) < 0 then (-1 : Int)
            else if 0 < vkabSurfEvalReal s (pFn (0 : CReal)) then 1 else 0) =
          (open Classical in
            if vkabSurfEvalReal s (pFn (1 : CReal)) < 0 then (-1 : Int)
            else if 0 < vkabSurfEvalReal s (pFn (1 : CReal)) then 1 else 0) ∧
          ((open Classical in
            if vkabSurfEvalReal s (pFn (1 : CReal)) < 0 then (-1 : Int)
            else if 0 < vkabSurfEvalReal s (pFn (1 : CReal)) then 1 else 0) = -1 ∨
           (open Classical in
            if vkabSurfEvalReal s (pFn (1 : CReal)) < 0 then (-1 : Int)
            else if 0 < vkabSurfEvalReal s (pFn (1 : CReal)) then 1 else 0) = 1) := by
        by_cases hlt0 : vkabSurfEvalReal s (pFn (0 : CReal)) < 0
        · have hlt1 := hIvtF.mp hlt0
          simp only [hlt0, hlt1, ↓reduceIte]; exact ⟨trivial, Or.inl trivial⟩
        · have hlt1 : ¬ vkabSurfEvalReal s (pFn (1 : CReal)) < 0 := fun h => hlt0 (hIvtF.mpr h)
          have hgt0 : (0 : CReal) < vkabSurfEvalReal s (pFn (0 : CReal)) := by grind
          have hgt1 : (0 : CReal) < vkabSurfEvalReal s (pFn (1 : CReal)) := by grind
          simp only [hlt0, hlt1, hgt0, hgt1, ↓reduceIte]; exact ⟨trivial, Or.inr trivial⟩
      by_cases hsl : nd.hasSlab = 0
      · simp only [nd, hsl, ↓reduceIte]
        rw [hSgnEq.1]
        refine ⟨rfl, fun _ => ?_⟩
        rcases hSgnEq.2 with h | h <;> (rw [h]; split <;> omega)
      · simp only [nd, hsl, ↓reduceIte]
        have hsl1 : nd.hasSlab = 1 := by
          unfold VkcbCsgNodeValid at hNd; simp only [hop, ↓reduceIte] at hNd
          dsimp only [nd] at *; omega
        let lzFn : CReal → CReal := fun x =>
          ((pFn x).1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.wx : Rat) +
          ((pFn x).2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.wy : Rat) +
          ((pFn x).2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.wz : Rat)
        have hContLz : ∀ t, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D lzFn t := by
          intro t ht0 ht1
          have ⟨cx, cy, cz⟩ := vkcb_chart_cont1d hFace (hContU t ht0 ht1) (hContV t ht0 ht1)
          have hc := vkcb_cont1d_const; have ha := @vkcb_cont1d_add
          have hs := @vkcb_cont1d_sub; have hm := @vkcb_cont1d_mul
          exact ha (ha (hm (hs cx (hc _ t)) (hc _ t)) (hm (hs cy (hc _ t)) (hc _ t)))
            (hm (hs cz (hc _ t)) (hc _ t))
        have hIvtLo := vkcb_creal_ivt_sign_const (f := fun x => lzFn x - CReal.ofRat (nd.zLo : Rat))
          (fun t ht0 ht1 => vkcb_cont1d_sub (hContLz t ht0 ht1) (vkcb_cont1d_const _ t))
          (fun t ht0 ht1 h0 => (hOff t ht0 ht1 k hk hop).2 hsl1 |>.1 (by grind))
        have hIvtHi := vkcb_creal_ivt_sign_const (f := fun x => CReal.ofRat (nd.zHi : Rat) - lzFn x)
          (fun t ht0 ht1 => vkcb_cont1d_sub (vkcb_cont1d_const _ t) (hContLz t ht0 ht1))
          (fun t ht0 ht1 h0 => (hOff t ht0 ht1 k hk hop).2 hsl1 |>.2 (by grind))
        have hOff0 := (hOff (0 : CReal) (CReal.le_refl _) vkcb_zero_lt_one.1 k hk hop).2 hsl1
        have hOff1 := (hOff (1 : CReal) vkcb_zero_lt_one.1 (CReal.le_refl _) k hk hop).2 hsl1
        have hCondEq : (lzFn (0 : CReal) < CReal.ofRat (nd.zLo : Rat) ∨
            CReal.ofRat (nd.zHi : Rat) < lzFn (0 : CReal)) ↔
            (lzFn (1 : CReal) < CReal.ofRat (nd.zLo : Rat) ∨
            CReal.ofRat (nd.zHi : Rat) < lzFn (1 : CReal)) := by grind
        have hNe0 : ¬ (lzFn (0 : CReal) = CReal.ofRat (nd.zLo : Rat) ∨
            lzFn (0 : CReal) = CReal.ofRat (nd.zHi : Rat)) := fun h => h.elim hOff0.1 hOff0.2
        have hNe1 : ¬ (lzFn (1 : CReal) = CReal.ofRat (nd.zLo : Rat) ∨
            lzFn (1 : CReal) = CReal.ofRat (nd.zHi : Rat)) := fun h => h.elim hOff1.1 hOff1.2
        have hSlabComb : ∀ (b : Int) (z0 z1 lo hi : CReal),
            (b = -1 ∨ b = 1) →
            ((z0 < lo ∨ hi < z0) ↔ (z1 < lo ∨ hi < z1)) →
            ¬ (z0 = lo ∨ z0 = hi) → ¬ (z1 = lo ∨ z1 = hi) →
            (let s0 : Int := open Classical in
               if z0 < lo ∨ hi < z0 then 1 else if z0 = lo ∨ z0 = hi then 0 else -1
             let s1 : Int := open Classical in
               if z1 < lo ∨ hi < z1 then 1 else if z1 = lo ∨ z1 = hi then 0 else -1
             (if b < s0 then s0 else b) = (if b < s1 then s1 else b) ∧
             ((if b < s1 then s1 else b) = -1 ∨ (if b < s1 then s1 else b) = 1)) := by
          intro b z0 z1 lo hi hb hiff hn0 hn1
          dsimp only
          by_cases hc0 : z0 < lo ∨ hi < z0
          · have hc1 := hiff.mp hc0
            simp only [hc0, hc1, ↓reduceIte]
            rcases hb with rfl | rfl <;> decide
          · have hc1 : ¬ (z1 < lo ∨ hi < z1) := mt hiff.mpr hc0
            simp only [hc0, hc1, hn0, hn1, ↓reduceIte]
            rcases hb with rfl | rfl <;> decide
        have hBasePM :
            (let sgn1 := open Classical in
               if vkabSurfEvalReal s (pFn 1) < 0 then (-1 : Int)
               else if 0 < vkabSurfEvalReal s (pFn 1) then 1 else 0
             if nd.rightIdx = 0 then sgn1 else -sgn1) = -1 ∨
            (let sgn1 := open Classical in
               if vkabSurfEvalReal s (pFn 1) < 0 then (-1 : Int)
               else if 0 < vkabSurfEvalReal s (pFn 1) then 1 else 0
             if nd.rightIdx = 0 then sgn1 else -sgn1) = 1 := by
          dsimp only; rcases hSgnEq.2 with h | h <;> (rw [h]; split <;> omega)
        rw [hSgnEq.1]
        have hComb := hSlabComb _ (lzFn 0) (lzFn 1)
          (CReal.ofRat (nd.zLo : Rat)) (CReal.ofRat (nd.zHi : Rat)) hBasePM hCondEq hNe0 hNe1
        exact ⟨hComb.1, fun _ => hComb.2⟩
    · simp only [hop, ↓reduceIte]
      refine ⟨trivial, fun hAcc => ?_⟩
      have hGet : ∀ idx, acc.getD idx 1 = -1 ∨ acc.getD idx 1 = 1 := fun idx => by
        simp only [List.getD]
        by_cases hi : idx < acc.length
        · rw [List.getElem?_eq_getElem hi]; exact hAcc _ (List.getElem_mem hi)
        · rw [List.getElem?_eq_none (by omega)]; exact Or.inr rfl
      split
      · have := hGet (otherSol.nodes[k]'hk).leftIdx; have := hGet (otherSol.nodes[k]'hk).rightIdx
        split <;> omega
      · split
        · have := hGet (otherSol.nodes[k]'hk).leftIdx; have := hGet (otherSol.nodes[k]'hk).rightIdx
          split <;> omega
        · split
          · have := hGet (otherSol.nodes[k]'hk).leftIdx
            have := hGet (otherSol.nodes[k]'hk).rightIdx; split <;> omega
          · have := hGet (otherSol.nodes[k]'hk).leftIdx; omega
  have hAux : ∀ (n : Nat) (hn : n ≤ otherSol.nodes.length),
      vkcbEvalCsgRealAux otherSol.surfs (pFn (0 : CReal)) (otherSol.nodes.take n) [] =
      vkcbEvalCsgRealAux otherSol.surfs (pFn (1 : CReal)) (otherSol.nodes.take n) [] ∧
      ∀ v ∈ vkcbEvalCsgRealAux otherSol.surfs (pFn (1 : CReal)) (otherSol.nodes.take n) [],
        v = -1 ∨ v = 1 := by
    have hApp : ∀ p xs ys acc,
        vkcbEvalCsgRealAux otherSol.surfs p (xs ++ ys) acc =
        vkcbEvalCsgRealAux otherSol.surfs p ys (vkcbEvalCsgRealAux otherSol.surfs p xs acc) := by
      intro p xs; induction xs with
      | nil => intro ys acc; rfl
      | cons x rest ih => intro ys acc; simp only [List.cons_append, vkcbEvalCsgRealAux, ih]
    intro n; induction n with
    | zero => intro _; exact ⟨rfl, fun _ h => by cases h⟩
    | succ k ih =>
      intro hle
      have hk : k < otherSol.nodes.length := by omega
      have ⟨hEqK, hMemK⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem hk, hApp, hApp, hEqK]
      simp only [vkcbEvalCsgRealAux]
      have ⟨hS1, hS2⟩ := hStepEq k hk
        (vkcbEvalCsgRealAux otherSol.surfs (pFn (1 : CReal)) (otherSol.nodes.take k) [])
      rw [hS1]
      refine ⟨rfl, fun v hv => ?_⟩
      rcases List.mem_append.mp hv with hm1 | hm2
      · exact hMemK v hm1
      · rw [List.mem_singleton.mp hm2]; exact hS2 hMemK
  have ⟨hAllEq, hAllMem⟩ := hAux otherSol.nodes.length (Nat.le_refl _)
  rw [List.take_length] at hAllEq hAllMem
  have hCls1 : vkcbClassifyCsgReal otherSol (pFn (1 : CReal)) =
      vkcbClassifyUvCell faceSurf otherSol c := by
    rw [hClsEq]; unfold vkcbClassifyCsgReal; rw [hAllEq]
  have hClsPM : vkcbClassifyUvCell faceSurf otherSol c = -1 ∨
      vkcbClassifyUvCell faceSurf otherSol c = 1 := by
    rw [← hCls1]; unfold vkcbClassifyCsgReal
    let vals := vkcbEvalCsgRealAux otherSol.surfs (pFn (1 : CReal)) otherSol.nodes []
    simp only [List.getD]
    by_cases hl : otherSol.nodes.length - 1 < vals.length
    · rw [List.getElem?_eq_getElem hl]; exact hAllMem _ (List.getElem_mem hl)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)]; exact Or.inr rfl
  refine ⟨hCls1, ?_⟩
  unfold vkcbSolidSet3
  rw [hCls1]
  rcases hClsPM with h | h <;> rw [h] <;> omega

/-! ## 4. Layer 3 Flagship: Requicha Boolean Face Selection Soundness -/

/-- Local canonical half-space model around a smooth face point `(0, 0, 0)` with tangent plane
`z = 0` for solid `A` (`z ≤ 0`) and solid `B` according to relative classification `cls ∈ {0..3}`
(where `side = 0` tests A's face against B and `side = 1` tests B's face against A). -/
@[expose] public noncomputable def vkcbLocalSolidA (side cls : Nat) : Set3 :=
  if side = 0 then fun p => p.2.2 ≤ (0 : CReal)
  else if cls = vkcbClsInside then fun _ => True
  else if cls = vkcbClsOutside then fun _ => False
  else if cls = vkcbClsCoincSame then fun p => p.2.2 ≤ (0 : CReal)
  else fun p => (0 : CReal) ≤ p.2.2

@[expose] public noncomputable def vkcbLocalSolidB (side cls : Nat) : Set3 :=
  if side = 1 then fun p => p.2.2 ≤ (0 : CReal)
  else if cls = vkcbClsInside then fun _ => True
  else if cls = vkcbClsOutside then fun _ => False
  else if cls = vkcbClsCoincSame then fun p => p.2.2 ≤ (0 : CReal)
  else fun p => (0 : CReal) ≤ p.2.2

private theorem vkcb_ball_self (p : Pt3) {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq
  have hr2 : (0 : CReal) < r * r := by have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
  grind

private theorem vkcb_creal_sq_ge {a b : CReal} (hb : (0 : CReal) ≤ b) (h : b ≤ a) : b * b ≤ a * a :=
  CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h hb)
    (CReal.mul_le_mul_of_nonneg_right h (CReal.le_trans hb h))

private theorem vkcb_reg_all : SetEq3 (Regularize (fun _ => True)) (fun _ => True) := by
  intro p; refine ⟨fun _ => trivial, fun _ r hr =>
    ⟨p, vkcb_ball_self p hr, 1, vkcb_zero_lt_one, fun _ _ => trivial⟩⟩

private theorem vkcb_reg_empty : SetEq3 (Regularize (fun _ => False)) (fun _ => False) := by
  intro p; refine ⟨fun h => ?_, fun h => False.elim h⟩
  obtain ⟨q, _, r, hr, hq⟩ := h 1 vkcb_zero_lt_one
  exact hq q (vkcb_ball_self q hr)

private theorem vkcb_reg_half_le :
    SetEq3 (Regularize (fun p : Pt3 => p.2.2 ≤ (0 : CReal))) (fun p => p.2.2 ≤ (0 : CReal)) := by
  intro p; constructor
  · intro h
    exact Classical.byContradiction fun hgt => by
      have hp : (0 : CReal) < p.2.2 := by grind
      obtain ⟨q, hB, r, hr, hq⟩ := h p.2.2 hp
      have hqz : q.2.2 ≤ (0 : CReal) := hq q (vkcb_ball_self q hr)
      unfold Ball distSq at hB
      have h1 := vkcb_creal_sq_nonneg (q.1 - p.1)
      have h2 := vkcb_creal_sq_nonneg (q.2.1 - p.2.1)
      have h3 := vkcb_creal_sq_ge hp.1 (by grind : p.2.2 ≤ p.2.2 - q.2.2)
      have h4 : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) = (p.2.2 - q.2.2) * (p.2.2 - q.2.2) := by grind
      grind
  · intro hle r hr
    have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
    have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
    let d := r / (2 : CReal)
    have hdPos : (0 : CReal) < d := by dsimp [d]; grind
    let q : Pt3 := (p.1, p.2.1, p.2.2 - d)
    refine ⟨q, ?_, d, hdPos, fun w hw => ?_⟩
    · unfold Ball distSq; dsimp [q, d]
      have hr2 : (0 : CReal) < r * r := by
        have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
      have hq4 : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / ((2 : CReal) * (2 : CReal)) := by
        grind
      grind
    · unfold Ball distSq at hw; dsimp [q] at hw
      have h1 := vkcb_creal_sq_nonneg (w.1 - p.1)
      have h2 := vkcb_creal_sq_nonneg (w.2.1 - p.2.1)
      exact Classical.byContradiction fun hgt => by
        have h3 := vkcb_creal_sq_ge hdPos.1 (by grind : d ≤ w.2.2 - (p.2.2 - d))
        grind

private theorem vkcb_reg_half_ge :
    SetEq3 (Regularize (fun p : Pt3 => (0 : CReal) ≤ p.2.2)) (fun p => (0 : CReal) ≤ p.2.2) := by
  intro p; constructor
  · intro h
    exact Classical.byContradiction fun hlt => by
      have hp : (0 : CReal) < -p.2.2 := by grind
      obtain ⟨q, hB, r, hr, hq⟩ := h (-p.2.2) hp
      have hqz : (0 : CReal) ≤ q.2.2 := hq q (vkcb_ball_self q hr)
      unfold Ball distSq at hB
      have h1 := vkcb_creal_sq_nonneg (q.1 - p.1)
      have h2 := vkcb_creal_sq_nonneg (q.2.1 - p.2.1)
      have h3 := vkcb_creal_sq_ge hp.1 (by grind : -p.2.2 ≤ q.2.2 - p.2.2)
      grind
  · intro hge r hr
    have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
    have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
    let d := r / (2 : CReal)
    have hdPos : (0 : CReal) < d := by dsimp [d]; grind
    let q : Pt3 := (p.1, p.2.1, p.2.2 + d)
    refine ⟨q, ?_, d, hdPos, fun w hw => ?_⟩
    · unfold Ball distSq; dsimp [q, d]
      have hr2 : (0 : CReal) < r * r := by
        have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
      have hq4 : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / ((2 : CReal) * (2 : CReal)) := by
        grind
      grind
    · unfold Ball distSq at hw; dsimp [q] at hw
      have h1 := vkcb_creal_sq_nonneg (w.1 - p.1)
      have h2 := vkcb_creal_sq_nonneg (w.2.1 - p.2.1)
      exact Classical.byContradiction fun hlt => by
        have h3 := vkcb_creal_sq_ge hdPos.1 (by grind : d ≤ (p.2.2 + d) - w.2.2)
        have h4 : (w.2.2 - (p.2.2 + d)) * (w.2.2 - (p.2.2 + d)) =
            ((p.2.2 + d) - w.2.2) * ((p.2.2 + d) - w.2.2) := by grind
        grind

private theorem vkcb_reg_plane_empty :
    SetEq3 (Regularize (fun p : Pt3 => p.2.2 = (0 : CReal))) (fun _ => False) := by
  intro p; refine ⟨fun h => ?_, fun h => False.elim h⟩
  obtain ⟨q, _, r, hr, hq⟩ := h 1 vkcb_zero_lt_one
  have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
  have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
  let w : Pt3 := (q.1, q.2.1, q.2.2 + r / (2 : CReal))
  have hwB : Ball q r w := by
    unfold Ball distSq; dsimp [w]
    have hr2 : (0 : CReal) < r * r := by
      have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
    have hq4 : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / ((2 : CReal) * (2 : CReal)) := by
      grind
    grind
  have h1 := hq q (vkcb_ball_self q hr)
  have h2 := hq w hwB
  dsimp [w] at h2; grind

private theorem vkcb_reg_strict_lt :
    SetEq3 (Regularize (fun p : Pt3 => p.2.2 < (0 : CReal))) (fun p => p.2.2 ≤ (0 : CReal)) := by
  intro p; constructor
  · intro h
    apply (vkcb_reg_half_le p).mp
    intro r hr
    obtain ⟨q, hB, r1, hr1, hq⟩ := h r hr
    exact ⟨q, hB, r1, hr1, fun w hw => (hq w hw).1⟩
  · intro hle r hr
    have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
    have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
    let d := r / (2 : CReal)
    have hdPos : (0 : CReal) < d := by dsimp [d]; grind
    let q : Pt3 := (p.1, p.2.1, p.2.2 - d)
    refine ⟨q, ?_, d, hdPos, fun w hw => ?_⟩
    · unfold Ball distSq; dsimp [q, d]
      have hr2 : (0 : CReal) < r * r := by
        have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
      have hq4 : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / ((2 : CReal) * (2 : CReal)) := by
        grind
      grind
    · unfold Ball distSq at hw; dsimp [q] at hw
      have h1 := vkcb_creal_sq_nonneg (w.1 - p.1)
      have h2 := vkcb_creal_sq_nonneg (w.2.1 - p.2.1)
      exact Classical.byContradiction fun hge => by
        have h3 := vkcb_creal_sq_ge hdPos.1 (by grind : d ≤ w.2.2 - (p.2.2 - d))
        grind

private theorem vkcb_reg_strict_gt :
    SetEq3 (Regularize (fun p : Pt3 => (0 : CReal) < p.2.2)) (fun p => (0 : CReal) ≤ p.2.2) := by
  intro p; constructor
  · intro h
    apply (vkcb_reg_half_ge p).mp
    intro r hr
    obtain ⟨q, hB, r1, hr1, hq⟩ := h r hr
    exact ⟨q, hB, r1, hr1, fun w hw => (hq w hw).1⟩
  · intro hge r hr
    have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
    have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
    let d := r / (2 : CReal)
    have hdPos : (0 : CReal) < d := by dsimp [d]; grind
    let q : Pt3 := (p.1, p.2.1, p.2.2 + d)
    refine ⟨q, ?_, d, hdPos, fun w hw => ?_⟩
    · unfold Ball distSq; dsimp [q, d]
      have hr2 : (0 : CReal) < r * r := by
        have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
      have hq4 : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / ((2 : CReal) * (2 : CReal)) := by
        grind
      grind
    · unfold Ball distSq at hw; dsimp [q] at hw
      have h1 := vkcb_creal_sq_nonneg (w.1 - p.1)
      have h2 := vkcb_creal_sq_nonneg (w.2.1 - p.2.1)
      exact Classical.byContradiction fun hle => by
        have h3 := vkcb_creal_sq_ge hdPos.1 (by grind : d ≤ (p.2.2 + d) - w.2.2)
        have h4 : (w.2.2 - (p.2.2 + d)) * (w.2.2 - (p.2.2 + d)) =
            ((p.2.2 + d) - w.2.2) * ((p.2.2 + d) - w.2.2) := by grind
        grind

private theorem vkcb_bnd_half_le : Boundary (fun p : Pt3 => p.2.2 ≤ (0 : CReal)) (0, 0, 0) := by
  have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
  have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
  refine ⟨fun r hr => ⟨(0, 0, 0), vkcb_ball_self _ hr, CReal.le_refl _⟩,
          fun r hr => ⟨(0, 0, r / (2 : CReal)), ?_, by grind⟩⟩
  unfold Ball distSq
  have hr2 : (0 : CReal) < r * r := by have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
  have hq4 : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / ((2 : CReal) * (2 : CReal)) := by
    grind
  grind

private theorem vkcb_bnd_half_ge : Boundary (fun p : Pt3 => (0 : CReal) ≤ p.2.2) (0, 0, 0) := by
  have h2pos : (0 : CReal) < (2 : CReal) := (vkcb_ofRat_lt_iff 0 2).mpr (by decide)
  have h2ne : (2 : CReal) ≠ 0 := fun h => h2pos.2 h.symm
  refine ⟨fun r hr => ⟨(0, 0, 0), vkcb_ball_self _ hr, CReal.le_refl _⟩,
          fun r hr => ⟨(0, 0, -(r / (2 : CReal))), ?_, by grind⟩⟩
  unfold Ball distSq
  have hr2 : (0 : CReal) < r * r := by have := vkcb_mul_lt_left hr hr; rwa [CReal.mul_zero] at this
  have hq4 : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / ((2 : CReal) * (2 : CReal)) := by
    grind
  grind

private theorem vkcb_not_bnd_all : ¬ Boundary (fun _ : Pt3 => True) (0, 0, 0) := by
  intro ⟨_, h2⟩; obtain ⟨_, _, hF⟩ := h2 1 vkcb_zero_lt_one; exact hF trivial

private theorem vkcb_not_bnd_empty : ¬ Boundary (fun _ : Pt3 => False) (0, 0, 0) := by
  intro ⟨h1, _⟩; obtain ⟨_, _, hF⟩ := h1 1 vkcb_zero_lt_one; exact hF

private theorem vkcb_bnd_congr {S T : Set3} (h : SetEq3 S T) (p : Pt3) :
    Boundary S p ↔ Boundary T p := by
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨q, hB, hq⟩ := h1 r hr; exact ⟨q, hB, (h q).mp hq⟩
  · obtain ⟨q, hB, hq⟩ := h2 r hr; exact ⟨q, hB, fun ht => hq ((h q).mpr ht)⟩
  · obtain ⟨q, hB, hq⟩ := h1 r hr; exact ⟨q, hB, (h q).mpr hq⟩
  · obtain ⟨q, hB, hq⟩ := h2 r hr; exact ⟨q, hB, fun hs => hq ((h q).mp hs)⟩

private theorem vkcb_reg_congr {S T : Set3} (h : SetEq3 S T) : SetEq3 (Regularize S) (Regularize
  T) := by
  intro p; constructor <;> intro hS r hr <;> obtain ⟨q, hB, r1, hr1, hq⟩ := hS r hr
  · exact ⟨q, hB, r1, hr1, fun w hw => (h w).mp (hq w hw)⟩
  · exact ⟨q, hB, r1, hr1, fun w hw => (h w).mpr (hq w hw)⟩

/-- **Flagship Theorem 3 (`vkcb_select_bool_faces_set3_sound`)**: Exact Requicha regularized
Boolean boundary selection soundness across ALL `op ∈ {0=UNION, 1=INTER, 2=DIFF}` and ALL `4`
classifications (`INSIDE`, `OUTSIDE`, `COINC_SAME`, `COINC_OPP`):
1. For non-coincident cells (`INSIDE`/`OUTSIDE`), `(flag &&& 1 = 1)` holds iff `(0,0,0)` lies on
   `Boundary (RegOp (vkabOpOfNat op) A B)`,
     and `flag &&& 2 ≠ 0` holds iff the local result half-space
   flips from `{z ≤ 0}` to `{z ≥ 0}` (precisely `DIFF` on `side = 1, cls = INSIDE`)!
2. For coincident overlapping faces (`COINC_SAME`/`COINC_OPP`), A and B NEVER double-emit AND
   their union of kept flags holds iff `(0,0,0) ∈ Boundary (RegOp (vkabOpOfNat op) A B)`! -/
public theorem vkcb_select_bool_faces_set3_sound (op : Nat) (hop : op ≤ 2) :
    (∀ side cls : Nat, side ≤ 1 → cls ≤ vkcbClsOutside →
      let fl := vkcbSelectOneFlag op side cls
      let res := RegOp (vkabOpOfNat op) (vkcbLocalSolidA side cls) (vkcbLocalSolidB side cls)
      ((fl &&& 1) = 1 ↔ Boundary res (0, 0, 0)) ∧
      ((fl &&& 2) = 2 ↔ SetEq3 res (fun p => (0 : CReal) ≤ p.2.2))) ∧
    (∀ cls : Nat, (cls = vkcbClsCoincSame ∨ cls = vkcbClsCoincOpp) →
      let flA := vkcbSelectOneFlag op 0 cls
      let flB := vkcbSelectOneFlag op 1 cls
      let res := RegOp (vkabOpOfNat op) (vkcbLocalSolidA 0 cls) (vkcbLocalSolidB 0 cls)
      ¬ ((flA &&& 1) = 1 ∧ (flB &&& 1) = 1) ∧
      (((flA &&& 1) = 1 ∨ (flB &&& 1) = 1) ↔ Boundary res (0, 0, 0))) := by
  have hOpCases : op = 0 ∨ op = 1 ∨ op = 2 := by omega
  have hNotLeEqGe : ¬ SetEq3 (fun p : Pt3 => p.2.2 ≤ (0 : CReal)) (fun p =>
    (0 : CReal) ≤ p.2.2) := by
    intro h; have := (h (0, 0, 1)).mpr vkcb_zero_lt_one.1; grind
  have hNotAllEqGe : ¬ SetEq3 (fun _ : Pt3 => True) (fun p => (0 : CReal) ≤ p.2.2) := by
    intro h; have := (h (0, 0, -1)).mp trivial; grind
  have hNotEmpEqGe : ¬ SetEq3 (fun _ : Pt3 => False) (fun p => (0 : CReal) ≤ p.2.2) := by
    intro h; exact (h (0, 0, 1)).mpr vkcb_zero_lt_one.1
  have hSel0 : ∀ op side cls,
      vkcbSelectOneFlag op side cls = vkcbSelectOneFlag op side cls := fun _ _ _ => rfl
  constructor
  · intro side cls hside hcls
    have hsCases : side = 0 ∨ side = 1 := by omega
    have hcCases : cls = 0 ∨ cls = 1 := by unfold vkcbClsOutside at hcls; omega
    rcases hOpCases with rfl | rfl | rfl <;> rcases hsCases with rfl | rfl <;>
      rcases hcCases with rfl | rfl
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 0) (vkcbLocalSolidA 0 0) (vkcbLocalSolidB 0 0)) (fun
        _ => True) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_all p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]
        exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbClsCoincSame] at h, fun h =>
          False.elim (vkcb_not_bnd_all h)⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbClsCoincSame] at h, fun h =>
          False.elim (hNotAllEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 0) (vkcbLocalSolidA 0 1) (vkcbLocalSolidB 0 1)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_half_le p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => by decide⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbFlagKeep] at h, fun h =>
          False.elim (hNotLeEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 0) (vkcbLocalSolidA 1 0) (vkcbLocalSolidB 1 0)) (fun
        _ => True) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_all p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]
        exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside] at h, fun h =>
          False.elim (vkcb_not_bnd_all h)⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside] at h, fun h =>
          False.elim (hNotAllEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 0) (vkcbLocalSolidA 1 1) (vkcbLocalSolidB 1 1)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_half_le p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => by decide⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbFlagKeep] at h, fun h =>
          False.elim (hNotLeEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 1) (vkcbLocalSolidA 0 0) (vkcbLocalSolidB 0 0)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_half_le p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => by decide⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside, vkcbFlagKeep] at h, fun h =>
          False.elim (hNotLeEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 1) (vkcbLocalSolidA 0 1) (vkcbLocalSolidB 0 1)) (fun
        _ => False) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_empty p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]
        exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside, vkcbClsCoincSame] at h, fun h =>
          False.elim (vkcb_not_bnd_empty h)⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside, vkcbClsCoincSame] at h, fun h =>
          False.elim (hNotEmpEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 1) (vkcbLocalSolidA 1 0) (vkcbLocalSolidB 1 0)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_half_le p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => by decide⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside, vkcbFlagKeep] at h, fun h =>
          False.elim (hNotLeEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 1) (vkcbLocalSolidA 1 1) (vkcbLocalSolidB 1 1)) (fun
        _ => False) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_empty p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]
        exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside] at h, fun h =>
          False.elim (vkcb_not_bnd_empty h)⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside] at h, fun h =>
          False.elim (hNotEmpEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 2) (vkcbLocalSolidA 0 0) (vkcbLocalSolidB 0 0)) (fun
        _ => False) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_empty p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]
        exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbClsCoincOpp] at h, fun h =>
          False.elim (vkcb_not_bnd_empty h)⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbClsCoincOpp] at h, fun h =>
          False.elim (hNotEmpEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 2) (vkcbLocalSolidA 0 1) (vkcbLocalSolidB 0 1)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_half_le p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => by decide⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbFlagKeep] at h, fun h =>
          False.elim (hNotLeEqGe fun p => (hEq p).symm.trans (h p))⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 2) (vkcbLocalSolidA 1 0) (vkcbLocalSolidB 1 0)) (fun
        p => 0 ≤ p.2.2) :=
        fun p => (vkcb_reg_congr (fun q => by
          simp only [vkcbLocalSolidA, vkcbLocalSolidB, Nat.reduceEqDiff, ↓reduceIte, true_and]
          grind) p).trans (vkcb_reg_strict_gt p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_ge, fun _ => by decide⟩
      · exact ⟨fun _ => hEq, fun _ => by decide⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 2) (vkcbLocalSolidA 1 1) (vkcbLocalSolidB 1 1)) (fun
        _ => False) :=
        fun p => (vkcb_reg_congr (fun _ =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_empty p)
      refine ⟨?_, ?_⟩
      · rw [vkcb_bnd_congr hEq]
        exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside] at h, fun h =>
          False.elim (vkcb_not_bnd_empty h)⟩
      · exact ⟨fun h => by simp [vkcbSelectOneFlag, vkcbClsInside] at h, fun h =>
          False.elim (hNotEmpEqGe fun p => (hEq p).symm.trans (h p))⟩
  · intro cls hcls
    rcases hOpCases with rfl | rfl | rfl <;> rcases hcls with rfl | rfl
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 0) (vkcbLocalSolidA 0 2) (vkcbLocalSolidB 0 2)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun q =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_half_le p)
      refine ⟨fun ⟨_, h⟩ => by simp [vkcbSelectOneFlag, vkcbClsOutside] at h, ?_⟩
      rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => Or.inl (by decide)⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 0) (vkcbLocalSolidA 0 3) (vkcbLocalSolidB 0 3)) (fun
        _ => True) :=
        fun p => (vkcb_reg_congr (fun q => by
          simp only [vkcbLocalSolidA, vkcbLocalSolidB, ↓reduceIte, Nat.reduceEqDiff, iff_true]
          exact CReal.le_total q.2.2 0) p).trans (vkcb_reg_all p)
      refine ⟨fun ⟨h, _⟩ =>
        by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbClsCoincSame, vkcbClsCoincOpp] at h, ?_⟩
      rw [vkcb_bnd_congr hEq]
      exact ⟨fun h => by rcases h with h | h <;> simp [vkcbSelectOneFlag, vkcbClsOutside,
        vkcbClsCoincSame, vkcbClsCoincOpp] at h, fun h => False.elim (vkcb_not_bnd_all h)⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 1) (vkcbLocalSolidA 0 2) (vkcbLocalSolidB 0 2)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun q =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_half_le p)
      refine ⟨fun ⟨_, h⟩ => by simp [vkcbSelectOneFlag, vkcbClsInside] at h, ?_⟩
      rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => Or.inl (by decide)⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 1) (vkcbLocalSolidA 0 3) (vkcbLocalSolidB 0 3)) (fun
        _ => False) :=
        fun p => (vkcb_reg_congr (fun q => by
          simp only [vkcbLocalSolidA, vkcbLocalSolidB, ↓reduceIte, Nat.reduceEqDiff]
          grind) p).trans (vkcb_reg_plane_empty p)
      refine ⟨fun ⟨h, _⟩ => by simp [vkcbSelectOneFlag, vkcbClsInside, vkcbClsCoincSame] at h, ?_⟩
      rw [vkcb_bnd_congr hEq]
      exact ⟨fun h => by rcases h with h | h <;> simp [vkcbSelectOneFlag, vkcbClsInside,
        vkcbClsCoincSame] at h, fun h => False.elim (vkcb_not_bnd_empty h)⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 2) (vkcbLocalSolidA 0 2) (vkcbLocalSolidB 0 2)) (fun
        _ => False) :=
        fun p => (vkcb_reg_congr (fun q =>
          by simp [vkcbLocalSolidA, vkcbLocalSolidB]) p).trans (vkcb_reg_empty p)
      refine ⟨fun ⟨h, _⟩ =>
        by simp [vkcbSelectOneFlag, vkcbClsOutside, vkcbClsCoincOpp, vkcbClsCoincSame] at h, ?_⟩
      rw [vkcb_bnd_congr hEq]
      exact ⟨fun h => by rcases h with h | h <;> simp [vkcbSelectOneFlag, vkcbClsOutside,
        vkcbClsCoincOpp, vkcbClsCoincSame, vkcbClsInside] at h, fun h =>
          False.elim (vkcb_not_bnd_empty h)⟩
    · have hEq : SetEq3 (RegOp (vkabOpOfNat 2) (vkcbLocalSolidA 0 3) (vkcbLocalSolidB 0 3)) (fun
        p => p.2.2 ≤ 0) :=
        fun p => (vkcb_reg_congr (fun q => by
          simp only [vkcbLocalSolidA, vkcbLocalSolidB, ↓reduceIte, Nat.reduceEqDiff]
          grind) p).trans (vkcb_reg_strict_lt p)
      refine ⟨fun ⟨_, h⟩ => by simp [vkcbSelectOneFlag, vkcbClsInside] at h, ?_⟩
      rw [vkcb_bnd_congr hEq]; exact ⟨fun _ => vkcb_bnd_half_le, fun _ => Or.inl (by decide)⟩

/-! ## 5. Layer 3 Flagship: Watertight Curved Stitch `∂(∂C) = 0` & BFS Shell Partition -/

private theorem vkcb_foldl_int_shift {α : Type} (xs : List α) (f : α → Int) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

private theorem vkcb_sum_bij_eq {n : Nat} (f g : Nat → Int) (σ : Nat → Nat)
    (hLt : ∀ i < n, σ i < n)
    (hInj : ∀ i j, i < n → j < n → σ i = σ j → i = j)
    (hEq : ∀ i < n, f (σ i) = g i) :
    (List.range n).foldl (fun acc i => acc + f i) 0 =
      (List.range n).foldl (fun acc i => acc + g i) 0 := by
  -- Use finite sum over Finset-like list erase or induction on subset size via indicator!
  have hSub : ∀ (l : List Nat),
      l.foldl (fun acc i => acc + f (σ i)) 0 =
      (l.map σ).foldl (fun acc j => acc + f j) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [vkcb_foldl_int_shift rest (fun i => f (σ i)) (f (σ x)),
          vkcb_foldl_int_shift (rest.map σ) f (f (σ x)), ih]
  have hPermSum : ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      l1.foldl (fun acc i => acc + f i) 0 = l2.foldl (fun acc i => acc + f i) 0 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ hiff
      cases l2 with
      | nil => rfl
      | cons y _ => exfalso; exact absurd ((hiff y).mpr List.mem_cons_self) (by simp)
    | cons x rest ih =>
      intro l2 hnd1 hnd2 hiff
      have hx2 : x ∈ l2 := (hiff x).mp List.mem_cons_self
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx2
      have hnd1' : rest.Nodup := (List.nodup_cons.mp hnd1).2
      have hxNotRest : x ∉ rest := (List.nodup_cons.mp hnd1).1
      have hndPP : (pre ++ post).Nodup := by
        rw [List.nodup_append] at hnd2 ⊢
        rcases hnd2 with ⟨hp, hxc, hdj⟩
        have ⟨hxPost, hpost⟩ := List.nodup_cons.mp hxc
        exact ⟨hp, hpost, fun a ha b hb => hdj a ha b (List.mem_cons_of_mem x hb)⟩
      have hxNotPP : x ∉ pre ++ post := by
        rw [List.nodup_append] at hnd2
        rcases hnd2 with ⟨_, hxc, hdj⟩
        have ⟨hxPost, _⟩ := List.nodup_cons.mp hxc
        intro hmem; rcases List.mem_append.mp hmem with h1 | h2
        · exact hdj x h1 x List.mem_cons_self rfl
        · exact hxPost h2
      have hiff' : ∀ y, y ∈ rest ↔ y ∈ pre ++ post := by
        intro y
        have h := hiff y
        simp only [List.mem_cons, List.mem_append] at h ⊢
        by_cases hyx : y = x
        · subst hyx; exact ⟨fun hm => False.elim (hxNotRest hm), fun hm =>
            False.elim (hxNotPP (List.mem_append.mpr hm))⟩
        · constructor
          · intro hm; rcases h.mp (Or.inr hm) with h1 | h2 | h3
            · exact Or.inl h1
            · exact False.elim (hyx h2)
            · exact Or.inr h3
          · intro hm; rcases h.mpr (hm.elim Or.inl (fun h3 => Or.inr (Or.inr h3))) with h1 | h2
            · exact False.elim (hyx h1)
            · exact h2
      have hSplit : (pre ++ x :: post).foldl (fun acc i => acc + f i) 0 =
          f x + (pre ++ post).foldl (fun acc i => acc + f i) 0 := by
        rw [List.foldl_append, List.foldl_append, List.foldl_cons]
        rw [vkcb_foldl_int_shift post f (pre.foldl (fun acc i => acc + f i) 0 + f x),
            vkcb_foldl_int_shift post f (pre.foldl (fun acc i => acc + f i) 0)]
        omega
      rw [hSplit, List.foldl_cons, Int.zero_add, vkcb_foldl_int_shift,
        ih (pre ++ post) hnd1' hndPP hiff']
  have hMapNodup : ((List.range n).map σ).Nodup := by
    have hAux : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → (l.map σ).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons x r ih =>
        intro hnd hlt
        have ⟨hxnr, hndr⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hndr (fun y hy => hlt y (List.mem_cons_of_mem x hy))⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
        have hxy := hInj y x (hlt y (List.mem_cons_of_mem x hy)) (hlt x List.mem_cons_self) heq
        subst hxy; exact hxnr hy
    exact hAux (List.range n) List.nodup_range (fun x hx => List.mem_range.mp hx)
  have hSurj : ∀ y, y ∈ List.range n ↔ y ∈ (List.range n).map σ := by
    -- Pigeonhole: an injective map on Fin n is surjective!
    have hLen : ((List.range n).map σ).length = (List.range n).length := by simp
    have hSubL : ∀ x ∈ (List.range n).map σ, x ∈ List.range n := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hLt i (List.mem_range.mp hi))
    have hCard : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length = b.length →
        ∀ x, x ∈ b → x ∈ a := by
      intro a
      induction a with
      | nil => intro b _ _ hl x hx; cases b <;> simp at hl hx
      | cons y rest ih =>
        intro b hnd hsub hl x hx
        have hyb : y ∈ b := hsub y List.mem_cons_self
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hyb
        by_cases hxy : x = y
        · subst hxy; exact List.mem_cons_self
        · have hxPP : x ∈ pre ++ post := by
            simp only [List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with h1 | h2 | h3
            · exact Or.inl h1
            · exact False.elim (hxy h2)
            · exact Or.inr h3
          have hsub' : ∀ z ∈ rest, z ∈ pre ++ post := by
            intro z hz
            have hzy : z ≠ y := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hz)
            have hzb := hsub z (List.mem_cons_of_mem y hz)
            simp only [List.mem_append, List.mem_cons] at hzb ⊢
            rcases hzb with h1 | h2 | h3
            · exact Or.inl h1
            · exact False.elim (hzy h2)
            · exact Or.inr h3
          have hl' : rest.length = (pre ++ post).length := by simp at hl ⊢; omega
          exact List.mem_cons_of_mem y (ih (pre ++ post) (List.nodup_cons.mp hnd).2 hsub' hl' x
            hxPP)
    intro y
    exact ⟨hCard _ _ hMapNodup hSubL hLen y, hSubL y⟩
  have h1 := hPermSum (List.range n) ((List.range n).map σ) List.nodup_range hMapNodup hSurj
  have h2 := hSub (List.range n)
  rw [h1, ← h2]
  have hCong : ∀ (l : List Nat), (∀ i ∈ l, f (σ i) = g i) →
      l.foldl (fun acc i => acc + f (σ i)) 0 = l.foldl (fun acc i => acc + g i) 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro h
      simp only [List.foldl_cons, Int.zero_add]
      rw [vkcb_foldl_int_shift rest (fun i => f (σ i)) (f (σ x)),
          vkcb_foldl_int_shift rest g (g x), h x List.mem_cons_self,
          ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
  exact hCong (List.range n) (fun i hi => hEq i (List.mem_range.mp hi))

private theorem vkcb_foldl_range_eq {α : Type} [Inhabited α] (xs : List α) (f : α → Int) :
    xs.foldl (fun acc x => acc + f x) 0 =
      (List.range xs.length).foldl (fun acc i => acc + f (xs.getD i default)) 0 := by
  have hGen : ∀ (k : Nat) (hk : k ≤ xs.length),
      (xs.take k).foldl (fun acc x => acc + f x) 0 =
      (List.range k).foldl (fun acc i => acc + f (xs.getD i default)) 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ j ih =>
      intro hle
      have hj : j < xs.length := by omega
      rw [List.take_succ_eq_append_getElem hj, List.range_succ, List.foldl_append,
        List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, List.getD, List.getElem?_eq_getElem hj,
        Option.getD]
  have hAll := hGen xs.length (Nat.le_refl _)
  rwa [List.take_length] at hAll

/-! ### Exact BFS Connected-Component Invariants (Used by Both Math & StitchWp!) -/

@[expose] public def vkcbCountUnvis (nFaces : Nat) (shells : List Nat) : Nat :=
  (shells.filter fun v => v == nFaces).length

public theorem vkcb_countUnvis_set {shells : List Nat} {idx nFaces shellId : Nat}
    (hIdx : idx < shells.length) (hUnvis : shells.getD idx 0 = nFaces)
    (hLt : shellId < nFaces) :
    vkcbCountUnvis nFaces (shells.set idx shellId) + 1 = vkcbCountUnvis nFaces shells := by
  unfold vkcbCountUnvis
  induction shells generalizing idx with
  | nil => simp at hIdx
  | cons x rest ih =>
    cases idx with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD] at hUnvis
      subst hUnvis
      have hne : (shellId == x) = false := beq_false_of_ne (by omega)
      simp only [List.set_cons_zero, List.filter_cons, beq_self_eq_true, hne, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
    | succ k =>
      simp only [List.getD, List.getElem?_cons_succ] at hUnvis
      simp only [List.set_cons_succ, List.filter_cons]
      have hRec := ih (idx := k) (by simp at hIdx; omega) hUnvis
      by_cases hbx : (x == nFaces) = true
      · simp only [hbx, ↓reduceIte, List.length_cons]; omega
      · have hbx' : (x == nFaces) = false := Bool.eq_false_iff.mpr hbx
        simp only [hbx', Bool.false_eq_true, ↓reduceIte]; omega

public theorem vkcb_bfsScanHeStep_inv {hes : List VkcbStitchHeModel}
    {curF nFaces shellId : Nat} (hShLt : shellId < nFaces)
    (hHes : ∀ h < hes.length, (hes.getD h default).faceId < nFaces ∧
      (hes.getD h default).twin < hes.length)
    (he : VkcbStitchHeModel) (hHeTwin : he.twin < hes.length)
    {shells queue : List Nat}
    (hLen : shells.length = nFaces)
    (hCap : queue.length + vkcbCountUnvis nFaces shells ≤ nFaces)
    (hQMem : ∀ f ∈ queue, f < nFaces ∧ shells.getD f 0 = shellId)
    (hShRng : ∀ f < nFaces, shells.getD f 0 = nFaces ∨ shells.getD f 0 ≤ shellId) :
    let (sh', q') := vkcbBfsScanHeStep curF nFaces shellId hes (shells, queue) he
    sh'.length = nFaces ∧
    q'.length + vkcbCountUnvis nFaces sh' ≤ nFaces ∧
    (∀ f ∈ q', f < nFaces ∧ sh'.getD f 0 = shellId) ∧
    (∀ f < nFaces, sh'.getD f 0 = nFaces ∨ sh'.getD f 0 ≤ shellId) ∧
    (∀ f < nFaces, shells.getD f 0 ≠ nFaces → sh'.getD f 0 = shells.getD f 0) ∧
    (he.faceId = curF → sh'.getD (hes.getD he.twin default).faceId 0 ≠ nFaces) ∧
    (∀ f ∈ queue, f ∈ q') ∧
    (∀ f < nFaces, sh'.getD f 0 = shellId → shells.getD f 0 = shellId ∨ f ∈ q') ∧
    (∀ f < nFaces, sh'.getD f 0 = shells.getD f 0 ∨ sh'.getD f 0 = shellId) := by
  unfold vkcbBfsScanHeStep
  by_cases hf : he.faceId = curF
  · simp only [hf, ↓reduceIte]
    let nbF := (hes.getD he.twin default).faceId
    have hNbLt : nbF < nFaces := (hHes he.twin hHeTwin).1
    by_cases hu : shells.getD nbF 0 = nFaces
    · simp only [nbF, hu, ↓reduceIte]
      have hDec := vkcb_countUnvis_set (hLen.symm ▸ hNbLt) hu hShLt
      dsimp only [nbF] at hNbLt hu hDec
      have hGetSetGen : ∀ (idx f : Nat), idx < nFaces →
          (shells.set idx shellId).getD f 0 = if f = idx then shellId else shells.getD f 0 := by
        intro idx f hidx
        simp only [List.getD]
        by_cases hfeq : f = idx
        · subst hfeq
          rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega), List.getElem_set_self]
          simp only [Option.getD_some, ↓reduceIte]
        · by_cases hflt : f < nFaces
          · rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega),
              List.getElem_set_ne (Ne.symm hfeq), List.getElem?_eq_getElem (by omega)]
            simp [hfeq]
          · rw [List.getElem?_eq_none (by rw [List.length_set]; omega),
              List.getElem?_eq_none (by omega)]
            simp [hfeq]
      have hGetSet : ∀ f, (shells.set (hes.getD he.twin default).faceId shellId).getD f 0 =
          if f = (hes.getD he.twin default).faceId then shellId else shells.getD f 0 :=
        fun f => hGetSetGen _ f hNbLt
      refine ⟨by rw [List.length_set, hLen],
        by simp only [List.length_append, List.length_singleton]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · have ⟨h1, h2⟩ := hQMem f hm1
          refine ⟨h1, ?_⟩; rw [hGetSet]; split
          · rfl
          · exact h2
        · rw [List.mem_singleton.mp hm2]; refine ⟨hNbLt, ?_⟩; rw [hGetSet]; simp
      · intro f hflt; rw [hGetSet]; split
        · exact Or.inr (Nat.le_refl _)
        · exact hShRng f hflt
      · intro f hflt hne; rw [hGetSet]; split
        · rename_i heq; subst heq; exact absurd hu hne
        · rfl
      · intro _; rw [hGetSet]; simp; omega
      · intro f hm; exact List.mem_append_left _ hm
      · intro f hflt hsh; rw [hGetSet] at hsh; split at hsh
        · rename_i heq; subst heq; exact Or.inr (List.mem_append_right _ List.mem_cons_self)
        · exact Or.inl hsh
      · intro f _; rw [hGetSet]; split
        · exact Or.inr rfl
        · exact Or.inl rfl
    · have hStepNo : (if shells.getD (hes.getD he.twin default).faceId 0 = nFaces then
          (shells.set (hes.getD he.twin default).faceId shellId,
           queue ++ [(hes.getD he.twin default).faceId])
        else (shells, queue)) = (shells, queue) := by
        split
        · rename_i h; exact absurd h hu
        · rfl
      rw [hStepNo]
      exact ⟨hLen, hCap, hQMem, hShRng, fun _ _ _ => rfl, fun _ => hu,
        fun _ h => h, fun _ _ h => Or.inl h, fun _ _ => Or.inl rfl⟩
  · have hStepEq : (if he.faceId = curF then
        let nbF := (hes.getD he.twin default).faceId
        if shells.getD nbF 0 = nFaces then (shells.set nbF shellId, queue ++ [nbF])
        else (shells, queue)
      else (shells, queue)) = (shells, queue) := by
      split
      · rename_i h; exact absurd h hf
      · rfl
    dsimp only; rw [hStepEq]
    exact ⟨hLen, hCap, hQMem, hShRng, fun _ _ _ => rfl, fun h => absurd h hf,
      fun _ h => h, fun _ _ h => Or.inl h, fun _ _ => Or.inl rfl⟩

public theorem vkcb_bfsScanHes_inv {hes : List VkcbStitchHeModel}
    {curF nFaces shellId : Nat} (hShLt : shellId < nFaces)
    (hHes : ∀ h < hes.length, (hes.getD h default).faceId < nFaces ∧
      (hes.getD h default).twin < hes.length)
    {shells queue : List Nat}
    (hLen : shells.length = nFaces)
    (hCap : queue.length + vkcbCountUnvis nFaces shells ≤ nFaces)
    (hQMem : ∀ f ∈ queue, f < nFaces ∧ shells.getD f 0 = shellId)
    (hShRng : ∀ f < nFaces, shells.getD f 0 = nFaces ∨ shells.getD f 0 ≤ shellId) :
    let (sh', q') := vkcbBfsScanHes hes curF nFaces shellId shells queue
    sh'.length = nFaces ∧
    q'.length + vkcbCountUnvis nFaces sh' ≤ nFaces ∧
    (∀ f ∈ q', f < nFaces ∧ sh'.getD f 0 = shellId) ∧
    (∀ f < nFaces, sh'.getD f 0 = nFaces ∨ sh'.getD f 0 ≤ shellId) ∧
    (∀ f < nFaces, shells.getD f 0 ≠ nFaces → sh'.getD f 0 = shells.getD f 0) ∧
    (∀ h < hes.length, (hes.getD h default).faceId = curF →
      sh'.getD (hes.getD (hes.getD h default).twin default).faceId 0 ≠ nFaces) ∧
    (∀ f ∈ queue, f ∈ q') ∧
    (∀ f < nFaces, sh'.getD f 0 = shellId → shells.getD f 0 = shellId ∨ f ∈ q') ∧
    (∀ f < nFaces, sh'.getD f 0 = shells.getD f 0 ∨ sh'.getD f 0 = shellId) := by
  have hTake : ∀ k ≤ hes.length,
      let (sh', q') :=
        (hes.take k).foldl (vkcbBfsScanHeStep curF nFaces shellId hes) (shells, queue)
      sh'.length = nFaces ∧
      q'.length + vkcbCountUnvis nFaces sh' ≤ nFaces ∧
      (∀ f ∈ q', f < nFaces ∧ sh'.getD f 0 = shellId) ∧
      (∀ f < nFaces, sh'.getD f 0 = nFaces ∨ sh'.getD f 0 ≤ shellId) ∧
      (∀ f < nFaces, shells.getD f 0 ≠ nFaces → sh'.getD f 0 = shells.getD f 0) ∧
      (∀ h < k, (hes.getD h default).faceId = curF →
        sh'.getD (hes.getD (hes.getD h default).twin default).faceId 0 ≠ nFaces) ∧
      (∀ f ∈ queue, f ∈ q') ∧
      (∀ f < nFaces, sh'.getD f 0 = shellId → shells.getD f 0 = shellId ∨ f ∈ q') ∧
      (∀ f < nFaces, sh'.getD f 0 = shells.getD f 0 ∨ sh'.getD f 0 = shellId) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨hLen, hCap, hQMem, hShRng, fun _ _ _ => rfl, fun _ h => by omega,
        fun _ h => h, fun _ _ h => Or.inl h, fun _ _ => Or.inl rfl⟩
    | succ j ih =>
      intro hle
      have hj : j < hes.length := by omega
      have hPrev := ih (by omega)
      rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let st := (hes.take j).foldl (vkcbBfsScanHeStep curF nFaces shellId hes) (shells, queue)
      rcases hPrev with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩
      have hHeEq : hes.getD j default = hes[j]'hj := by
        simp [List.getD, List.getElem?_eq_getElem hj]
      have hStep := vkcb_bfsScanHeStep_inv (curF := curF) hShLt hHes (hes[j]'hj)
        (by rw [← hHeEq]; exact (hHes j hj).2) p1 p2 p3 p4
      rcases hStep with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
      refine ⟨s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_⟩
      · intro f hflt hne
        rw [s5 f hflt (by rw [p5 f hflt hne]; exact hne), p5 f hflt hne]
      · intro h hh hfc
        by_cases hhj : h = j
        · subst hhj; rw [hHeEq] at hfc ⊢; exact s6 hfc
        · have hlt : h < j := by omega
          have hNbLt := (hHes (hes.getD h default).twin (hHes h (by omega)).2).1
          have hOld := p6 h hlt hfc
          rw [s5 _ hNbLt hOld]; exact hOld
      · intro f hm; exact s7 f (p7 f hm)
      · intro f hflt hsh
        rcases s8 f hflt hsh with h1 | h2
        · rcases p8 f hflt h1 with ha | hb
          · exact Or.inl ha
          · exact Or.inr (s7 f hb)
        · exact Or.inr h2
      · intro f hflt
        rcases s9 f hflt with h1 | h2
        · rw [h1]; exact p9 f hflt
        · exact Or.inr h2
  have hAll := hTake hes.length (Nat.le_refl _)
  rw [List.take_length] at hAll
  exact hAll

public theorem vkcb_bfsExpandFuel_inv {hes : List VkcbStitchHeModel}
    {nFaces shellId : Nat} (hShLt : shellId < nFaces)
    (hHes : ∀ h < hes.length, (hes.getD h default).faceId < nFaces ∧
      (hes.getD h default).twin < hes.length)
    (fuel qHead : Nat) {shells queue : List Nat}
    (hHead : qHead ≤ queue.length)
    (hFuel : nFaces ≤ qHead + fuel)
    (hLen : shells.length = nFaces)
    (hCap : queue.length + vkcbCountUnvis nFaces shells ≤ nFaces)
    (hQMem : ∀ f ∈ queue, f < nFaces ∧ shells.getD f 0 = shellId)
    (hShRng : ∀ f < nFaces, shells.getD f 0 = nFaces ∨ shells.getD f 0 ≤ shellId)
    (hOldClosed : ∀ f < nFaces, shells.getD f 0 = shellId →
      (∃ i < qHead, queue.getD i 0 = f) ∨ f ∈ queue)
    (hPrevClosed : ∀ i < qHead, ∀ h < hes.length,
      (hes.getD h default).faceId = queue.getD i 0 →
      shells.getD (hes.getD (hes.getD h default).twin default).faceId 0 ≠ nFaces) :
    let (sh', q') := vkcbBfsExpandFuel hes nFaces shellId fuel qHead shells queue
    sh'.length = nFaces ∧
    q'.length ≤ nFaces ∧
    (∀ f < nFaces, sh'.getD f 0 = nFaces ∨ sh'.getD f 0 ≤ shellId) ∧
    (∀ f < nFaces, shells.getD f 0 ≠ nFaces → sh'.getD f 0 = shells.getD f 0) ∧
    (∀ f < nFaces, sh'.getD f 0 = shellId →
      ∀ h < hes.length, (hes.getD h default).faceId = f →
      sh'.getD (hes.getD (hes.getD h default).twin default).faceId 0 ≠ nFaces) ∧
    (∀ f < nFaces, sh'.getD f 0 = shells.getD f 0 ∨ sh'.getD f 0 = shellId) := by
  induction fuel generalizing qHead shells queue with
  | zero =>
    have hEq : qHead = queue.length := by omega
    dsimp only [vkcbBfsExpandFuel]
    refine ⟨hLen, by omega, hShRng, fun _ _ _ => rfl, ?_, fun _ _ => Or.inl rfl⟩
    intro f hflt hsh h hh hfc
    have hInQ : ∃ i < qHead, queue.getD i 0 = f := by
      rcases hOldClosed f hflt hsh with h1 | h2
      · exact h1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
        refine ⟨i, by omega, by simp [List.getD, List.getElem?_eq_getElem hi]⟩
    obtain ⟨i, hi, hqi⟩ := hInQ
    exact hPrevClosed i hi h hh (by rw [hqi]; exact hfc)
  | succ k ih =>
    simp only [vkcbBfsExpandFuel]
    by_cases hlt : qHead < queue.length
    · simp only [hlt, ↓reduceIte]
      have hScan := vkcb_bfsScanHes_inv (curF :=
        queue.getD qHead 0) hShLt hHes hLen hCap hQMem hShRng
      generalize hResEq : vkcbBfsScanHes hes (queue.getD qHead 0) nFaces shellId shells queue =
        res at hScan ⊢
      rcases hScan with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
      have hApp : ∃ tail, res.2 = queue ++ tail := by
        have hStepApp : ∀ (l : List VkcbStitchHeModel) (st : List Nat × List Nat), ∃ tail,
            (l.foldl (vkcbBfsScanHeStep (queue.getD qHead 0) nFaces shellId hes) st).2 =
              st.2 ++ tail := by
          intro l; induction l with
          | nil => intro st; exact ⟨[], by simp⟩
          | cons x r ihr =>
            intro st; simp only [List.foldl_cons]
            obtain ⟨t2, ht2⟩ := ihr (vkcbBfsScanHeStep (queue.getD qHead 0) nFaces shellId hes st x)
            have ht1 : ∃ t1,
              (vkcbBfsScanHeStep (queue.getD qHead 0) nFaces shellId hes st x).2 = st.2 ++ t1 := by
              unfold vkcbBfsScanHeStep; dsimp only; split
              · split
                · exact ⟨[(hes.getD x.twin default).faceId], rfl⟩
                · exact ⟨[], by simp⟩
              · exact ⟨[], by simp⟩
            obtain ⟨t1, ht1⟩ := ht1
            exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩
        rw [← hResEq]; exact hStepApp hes (shells, queue)
      obtain ⟨tail, htail⟩ := hApp
      have hQPrefix : ∀ i < queue.length, res.2.getD i 0 = queue.getD i 0 := fun i hi => by
        simp only [List.getD, htail, List.getElem?_append_left hi]
      have hQLenLe : queue.length ≤ res.2.length := by rw [htail, List.length_append]; omega
      have hNext := ih (qHead + 1) (by omega) (by omega) s1 s2 s3 s4
        (fun f hflt hsh => by
          rcases s8 f hflt hsh with hOld | hIn
          · rcases hOldClosed f hflt hOld with ⟨i, hi, hqi⟩ | hInQ
            · exact Or.inl ⟨i, by omega, by rw [hQPrefix i (by omega), hqi]⟩
            · exact Or.inr (s7 f hInQ)
          · exact Or.inr hIn)
        (fun i hi h hh hfc => by
          by_cases hil : i < qHead
          · rw [hQPrefix i (by omega)] at hfc
            have hOld := hPrevClosed i hil h hh hfc
            have hNbLt := (hHes (hes.getD h default).twin (hHes h hh).2).1
            rw [s5 _ hNbLt hOld]; exact hOld
          · have heq : i = qHead := by omega
            rw [heq, hQPrefix qHead hlt] at hfc
            exact s6 h hh hfc)
      rcases hNext with ⟨n1, n2, n3, n4, n5, n6⟩
      refine ⟨n1, n2, n3, fun f hflt hne => by
        rw [n4 f hflt (by rw [s5 f hflt hne]; exact hne), s5 f hflt hne], n5, ?_⟩
      intro f hflt
      rcases n6 f hflt with h1 | h2
      · rw [h1]; exact s9 f hflt
      · exact Or.inr h2
    · have hStop : (if qHead < queue.length then
          let curF := queue.getD qHead 0
          let (sh', q') := vkcbBfsScanHes hes curF nFaces shellId shells queue
          vkcbBfsExpandFuel hes nFaces shellId k (qHead + 1) sh' q'
        else (shells, queue)) = (shells, queue) := by
        split
        · rename_i h; exact absurd h hlt
        · rfl
      rw [hStop]; dsimp only
      refine ⟨hLen, by omega, hShRng, fun _ _ _ => rfl, ?_, fun _ _ => Or.inl rfl⟩
      intro f hflt hsh h hh hfc
      have hInQ : ∃ i < qHead, queue.getD i 0 = f := by
        rcases hOldClosed f hflt hsh with h1 | h2
        · exact h1
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
          refine ⟨i, by omega, by simp [List.getD, List.getElem?_eq_getElem hi]⟩
      obtain ⟨i, hi, hqi⟩ := hInQ
      exact hPrevClosed i hi h hh (by rw [hqi]; exact hfc)

private theorem vkcb_faceReachable_trans {hes : List VkcbStitchHeModel} {a b c : Nat}
    (h1 : vkcbFaceReachable hes a b) (h2 : vkcbFaceReachable hes b c) :
    vkcbFaceReachable hes a c := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact .step hadj (ih h2)

private theorem vkcb_faceReachable_symm {hes : List VkcbStitchHeModel}
    (hSym : ∀ a b, vkcbFaceAdj hes a b → vkcbFaceAdj hes b a) {a b : Nat}
    (h : vkcbFaceReachable hes a b) : vkcbFaceReachable hes b a := by
  induction h with
  | refl _ => exact .refl _
  | step hadj _ ih => exact vkcb_faceReachable_trans ih (.step (hSym _ _ hadj) (.refl _))

private theorem vkcb_bfsScanHeStep_reach {hes : List VkcbStitchHeModel}
    {curF nFaces shellId seed : Nat} {shells queue : List Nat} (hLen : shells.length = nFaces)
    (hCur : vkcbFaceReachable hes seed curF) (hQ : ∀ f ∈ queue, vkcbFaceReachable hes seed f)
    (hSh : ∀ f < nFaces, shells.getD f 0 = shellId → vkcbFaceReachable hes seed f)
    {h : Nat} (hh : h < hes.length) :
    let (sh', q') := vkcbBfsScanHeStep curF nFaces shellId hes (shells, queue) (hes[h]'hh)
    (∀ f ∈ q', vkcbFaceReachable hes seed f) ∧
    (∀ f < nFaces, sh'.getD f 0 = shellId → vkcbFaceReachable hes seed f) := by
  unfold vkcbBfsScanHeStep; dsimp only
  split
  · rename_i hf
    have hRnb : vkcbFaceReachable hes seed (hes.getD (hes[h]'hh).twin default).faceId :=
      vkcb_faceReachable_trans hCur (.step ⟨h, hh, hf, rfl⟩ (.refl _))
    split
    · refine ⟨fun f hm => (List.mem_append.mp hm).elim (hQ f) (fun h1 =>
          List.mem_singleton.mp h1 ▸ hRnb), fun f hflt hsh => ?_⟩
      by_cases hfeq : f = (hes.getD (hes[h]'hh).twin default).faceId
      · exact hfeq ▸ hRnb
      · rw [List.getD, List.getElem?_eq_getElem (by rw [List.length_set]; omega),
          List.getElem_set_ne (Ne.symm hfeq)] at hsh
        exact hSh f hflt (by
          rw [List.getD, List.getElem?_eq_getElem (by omega)]; simpa using hsh)
    · exact ⟨hQ, hSh⟩
  · exact ⟨hQ, hSh⟩

private theorem vkcb_bfsScanHes_reach {hes : List VkcbStitchHeModel}
    {curF nFaces shellId seed : Nat} {shells queue : List Nat} (hLen : shells.length = nFaces)
    (hCur : vkcbFaceReachable hes seed curF) (hQ : ∀ f ∈ queue, vkcbFaceReachable hes seed f)
    (hSh : ∀ f < nFaces, shells.getD f 0 = shellId → vkcbFaceReachable hes seed f) :
    let (sh', q') := vkcbBfsScanHes hes curF nFaces shellId shells queue
    sh'.length = nFaces ∧ (∀ f ∈ q', vkcbFaceReachable hes seed f) ∧
    (∀ f < nFaces, sh'.getD f 0 = shellId → vkcbFaceReachable hes seed f) := by
  have hTake : ∀ k ≤ hes.length,
      let (sh', q') :=
        (hes.take k).foldl (vkcbBfsScanHeStep curF nFaces shellId hes) (shells, queue)
      sh'.length = nFaces ∧ (∀ f ∈ q', vkcbFaceReachable hes seed f) ∧
      (∀ f < nFaces, sh'.getD f 0 = shellId → vkcbFaceReachable hes seed f) := by
    intro k; induction k with
    | zero => intro _; exact ⟨hLen, hQ, hSh⟩
    | succ j ih =>
      intro hle; have hj : j < hes.length := by omega
      obtain ⟨p1, p2, p3⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let st := (hes.take j).foldl (vkcbBfsScanHeStep curF nFaces shellId hes) (shells, queue)
      have hR := vkcb_bfsScanHeStep_reach p1 hCur p2 p3 hj
      have hL : (vkcbBfsScanHeStep curF nFaces shellId hes (st.1, st.2) (hes[j]'hj)).1.length =
          nFaces := by
        unfold vkcbBfsScanHeStep; dsimp only; split
        · split
          · rw [List.length_set, p1]
          · exact p1
        · exact p1
      exact ⟨hL, hR.1, hR.2⟩
  have hAll := hTake hes.length (Nat.le_refl _); rwa [List.take_length] at hAll

private theorem vkcb_bfsExpandFuel_reach {hes : List VkcbStitchHeModel}
    {nFaces shellId seed : Nat}
    (fuel qHead : Nat) {shells queue : List Nat} (hLen : shells.length = nFaces)
    (hQ : ∀ f ∈ queue, vkcbFaceReachable hes seed f)
    (hSh : ∀ f < nFaces, shells.getD f 0 = shellId → vkcbFaceReachable hes seed f) :
    ∀ f < nFaces,
      (vkcbBfsExpandFuel hes nFaces shellId fuel qHead shells queue).1.getD f 0 = shellId →
      vkcbFaceReachable hes seed f := by
  induction fuel generalizing qHead shells queue with
  | zero => exact hSh
  | succ k ih =>
    simp only [vkcbBfsExpandFuel]
    split
    · rename_i hlt
      have hCur : vkcbFaceReachable hes seed (queue.getD qHead 0) :=
        hQ _ (by rw [List.getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt)
      have ⟨s1, s2, s3⟩ := vkcb_bfsScanHes_reach hLen hCur hQ hSh
      exact ih (qHead + 1) s1 s2 s3
    · exact hSh

/-- **Flagship Theorem 4 (`vkcb_curved_stitch_flux_and_shells_sound`)**: Under `VkcbStitchValid`:
1. **Exact 2-chain boundary cancellation `∂(∂C) = 0`**:
   - Every geometric edge has zero signed half-edge flux (`vkcbEdgeBoundaryFlux hes e = 0`),
   - Every vertex has zero signed incoming-minus-outgoing flux (`vkcbVertBoundaryFlux hes v = 0`).
2. **Exact biconditional BFS connected-component shell partition**:
   - `1 ≤ nShells ≤ hdr.nFaces`, `shells.length = hdr.nFaces`, every face assigned a valid shell
     `shells[f] < nShells`, **full biconditional**
     `shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2`, and every shell
     `0 ≤ s < nShells` is nonempty! -/
public theorem vkcb_curved_stitch_flux_and_shells_sound
    {hdr : VkcbStitchHdrModel} {hes : List VkcbStitchHeModel}
    (hV : VkcbStitchValid hdr hes) :
    (∀ e : Nat, vkcbEdgeBoundaryFlux hes e = 0) ∧
    (∀ v : Nat, vkcbVertBoundaryFlux hes v = 0) ∧
    let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
    shells.length = hdr.nFaces ∧
    1 ≤ nShells ∧ nShells ≤ hdr.nFaces ∧
    (∀ f < hdr.nFaces, shells.getD f 0 < nShells) ∧
    (∀ f1 f2 : Nat, f1 < hdr.nFaces → f2 < hdr.nFaces →
      (shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2)) ∧
    (∀ s < nShells, ∃ f < hdr.nFaces, shells.getD f 0 = s) := by
  rcases hV with ⟨_, _, _, _, _, _, _, hLenH, hNfPos, _, hAll⟩
  have hTwProp : ∀ (i : Nat) (hi : i < hes.length),
      let he := hes[i]'hi
      he.twin < hes.length ∧ (hes.getD he.twin default).twin = i ∧
      (hes.getD he.twin default).edgeId = he.edgeId ∧
      (hes.getD he.twin default).sense = 1 - he.sense ∧ he.sense ≤ 1 := by
    intro i hi
    have h := hAll i hi
    exact ⟨by omega, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hEdgeZero : ∀ e : Nat, vkcbEdgeBoundaryFlux hes e = 0 := by
    intro e
    let f : Nat → Int := fun i =>
      let he := hes.getD i default
      if he.edgeId = e then (if he.sense = 1 then 1 else -1) else 0
    have hFold : vkcbEdgeBoundaryFlux hes e =
        (List.range hes.length).foldl (fun acc i => acc + f i) 0 := by
      unfold vkcbEdgeBoundaryFlux
      have h1 : hes.foldl (fun acc he =>
        if he.edgeId = e then acc + (if he.sense = 1 then 1 else -1) else acc) 0 =
          hes.foldl (fun acc he =>
            acc + (if he.edgeId = e then (if he.sense = 1 then 1 else -1) else 0)) 0 := by
        congr 1; funext acc he; split <;> omega
      rw [h1, vkcb_foldl_range_eq]
    rw [hFold]
    let σ : Nat → Nat := fun i => (hes.getD i default).twin
    have hBij := vkcb_sum_bij_eq (n := hes.length) f (fun i => -f i) σ
      (fun i hi => by
        simp only [σ, List.getD, List.getElem?_eq_getElem hi, Option.getD]
        exact (hTwProp i hi).1)
      (fun i j hi hj heq => by
        simp only [σ, List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          Option.getD] at heq
        have h1 := (hTwProp i hi).2.1
        have h2 := (hTwProp j hj).2.1
        rw [heq] at h1; omega)
      (fun i hi => by
        dsimp only [f, σ]
        have hGet : hes.getD i default = hes[i]'hi := by
          simp [List.getD, List.getElem?_eq_getElem hi]
        rw [hGet]
        have ⟨_, _, hEid, hSn, hSnLe⟩ := hTwProp i hi
        rw [hEid, hSn]
        by_cases heq : (hes[i]'hi).edgeId = e
        · simp only [heq, ↓reduceIte]
          by_cases hs : (hes[i]'hi).sense = 1
          · simp [hs]
          · have hs0 : (hes[i]'hi).sense = 0 := by omega
            simp [hs0]
        · simp [heq])
    have hNeg : (List.range hes.length).foldl (fun acc i => acc + -f i) 0 =
        -((List.range hes.length).foldl (fun acc i => acc + f i) 0) := by
      have hGen : ∀ (l : List Nat),
          l.foldl (fun acc i => acc + -f i) 0 = -(l.foldl (fun acc i => acc + f i) 0) := by
        intro l; induction l with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.foldl_cons, Int.zero_add]
          rw [vkcb_foldl_int_shift rest (fun i => -f i) (-f x),
              vkcb_foldl_int_shift rest f (f x), ih]; omega
      exact hGen (List.range hes.length)
    omega
  have hVertZero : ∀ v : Nat, vkcbVertBoundaryFlux hes v = 0 := by
    intro v
    let f1 : Nat → Int := fun i => if (hes.getD i default).v1 = v then 1 else 0
    let f0 : Nat → Int := fun i => if (hes.getD i default).v0 = v then 1 else 0
    have hSplit : vkcbVertBoundaryFlux hes v =
        (List.range hes.length).foldl (fun acc i => acc + f1 i) 0 -
        (List.range hes.length).foldl (fun acc i => acc + f0 i) 0 := by
      unfold vkcbVertBoundaryFlux
      have h1 : hes.foldl (fun acc he =>
        acc + (if he.v1 = v then (1 : Int) else 0) - (if he.v0 = v then (1 : Int) else 0)) 0 =
          hes.foldl (fun acc he =>
            acc + ((if he.v1 = v then (1 : Int) else 0) - (if he.v0 =
              v then (1 : Int) else 0))) 0 := by
        congr 1; funext acc he; split <;> split <;> omega
      rw [h1, vkcb_foldl_range_eq]
      have hSub : ∀ (l : List Nat),
          l.foldl (fun acc i => acc + (f1 i - f0 i)) 0 =
          l.foldl (fun acc i => acc + f1 i) 0 - l.foldl (fun acc i => acc + f0 i) 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.foldl_cons, Int.zero_add]
          rw [vkcb_foldl_int_shift rest (fun i => f1 i - f0 i) (f1 x - f0 x),
              vkcb_foldl_int_shift rest f1 (f1 x),
              vkcb_foldl_int_shift rest f0 (f0 x), ih]; omega
      exact hSub (List.range hes.length)
    rw [hSplit]
    let σ : Nat → Nat := fun i => (hes.getD i default).next
    have hBij := vkcb_sum_bij_eq (n := hes.length) f0 f1 σ
      (fun i hi => by
        simp only [σ, List.getD, List.getElem?_eq_getElem hi, Option.getD]
        have := (hAll i hi).2.2.2.2.2.2.1; omega)
      (fun i j hi hj heq => by
        simp only [σ, List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          Option.getD] at heq
        have h1 := (hAll i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := (hAll j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [heq] at h1; omega)
      (fun i hi => by
        dsimp only [f0, f1, σ]
        have hGet : hes.getD i default = hes[i]'hi := by
          simp [List.getD, List.getElem?_eq_getElem hi]
        rw [hGet]
        have hV0 := (hAll i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hV0])
    omega
  have hHesBasic : ∀ h < hes.length, (hes.getD h default).faceId < hdr.nFaces ∧
      (hes.getD h default).twin < hes.length := fun h hh => by
    have hGet : hes.getD h default = hes[h]'hh := by simp [List.getD, List.getElem?_eq_getElem hh]
    rw [hGet]; have := hAll h hh; exact ⟨this.2.2.2.1, by omega⟩
  have hAdjSym : ∀ f1 f2, vkcbFaceAdj hes f1 f2 → vkcbFaceAdj hes f2 f1 :=
    fun f1 f2 ⟨h, hh, h1, h2⟩ => by
    have hTwLt : (hes[h]'hh).twin < hes.length := by have := (hAll h hh).2.2.2.2.1; omega
    have hGet : hes.getD (hes[h]'hh).twin default = hes[(hes[h]'hh).twin]'hTwLt := by
      simp [List.getD, List.getElem?_eq_getElem hTwLt]
    have hInv := (hAll h hh).2.2.2.2.2.2.2.2.2.1
    rw [hGet] at hInv
    exact ⟨(hes[h]'hh).twin, hTwLt, hGet ▸ h2, by
      rw [hInv, List.getD, List.getElem?_eq_getElem hh]; exact h1⟩
  have hSeedsInv : ∀ (rem nSh : Nat) (shells : List Nat),
      rem ≤ hdr.nFaces → nSh + rem ≤ hdr.nFaces → shells.length = hdr.nFaces →
      (∀ f < hdr.nFaces - rem, shells.getD f 0 < nSh) →
      (∀ f < hdr.nFaces, shells.getD f 0 = hdr.nFaces ∨ shells.getD f 0 < nSh) →
      (∀ s < nSh, ∃ f < hdr.nFaces, shells.getD f 0 = s) →
      (∀ f1 f2, vkcbFaceAdj hes f1 f2 → shells.getD f1 0 < nSh →
        shells.getD f1 0 = shells.getD f2 0) →
      (∀ f1 f2, f1 < hdr.nFaces → f2 < hdr.nFaces → shells.getD f1 0 < nSh →
        shells.getD f1 0 = shells.getD f2 0 → vkcbFaceReachable hes f1 f2) →
      let (shFin, nFin) := vkcbBfsSeedsAux hes hdr.nFaces rem nSh shells
      shFin.length = hdr.nFaces ∧ nSh ≤ nFin ∧ nFin ≤ hdr.nFaces ∧
      (∀ f < hdr.nFaces, shFin.getD f 0 < nFin) ∧
      (∀ f1 f2, vkcbFaceAdj hes f1 f2 → shFin.getD f1 0 = shFin.getD f2 0) ∧
      (∀ f1 f2, f1 < hdr.nFaces → f2 < hdr.nFaces → shFin.getD f1 0 = shFin.getD f2 0 →
        vkcbFaceReachable hes f1 f2) ∧
      (∀ s < nFin, ∃ f < hdr.nFaces, shFin.getD f 0 = s) := by
    intro rem
    induction rem with
    | zero =>
      intro nSh shells _ hLe hLen hDone _ hNonEmp hClosed hSame
      simp only [vkcbBfsSeedsAux, Nat.sub_zero] at hDone ⊢
      refine ⟨hLen, Nat.le_refl _, by omega, hDone, ?_,
        fun f1 f2 hf1 hf2 heq => hSame f1 f2 hf1 hf2 (hDone f1 hf1) heq, hNonEmp⟩
      intro f1 f2 ⟨h, hh, hf1, hf2⟩
      exact hClosed f1 f2 ⟨h, hh, hf1, hf2⟩ (hDone f1 (hf1 ▸ (hAll h hh).2.2.2.1))
    | succ r ih =>
      intro nSh shells hRemLe hNshLe hLen hDone hRng hNonEmp hClosed hSame
      simp only [vkcbBfsSeedsAux]
      let seed := hdr.nFaces - (r + 1)
      have hSeedLt : seed < hdr.nFaces := by omega
      by_cases hu : shells.getD seed 0 = hdr.nFaces
      · simp only [seed, hu, ↓reduceIte]
        have hNshLt : nSh < hdr.nFaces := by omega
        let shells0 := shells.set seed nSh
        have hGet0 : ∀ f, shells0.getD f 0 = if f = seed then nSh else shells.getD f 0 := fun f =>
          by
          simp only [shells0, List.getD]
          by_cases hfeq : f = seed
          · subst hfeq
            rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega), List.getElem_set_self]
            simp only [Option.getD_some, ↓reduceIte]
          · by_cases hflt : f < hdr.nFaces
            · rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega),
                List.getElem_set_ne (Ne.symm hfeq), List.getElem?_eq_getElem (by omega)]
              simp [hfeq]
            · rw [List.getElem?_eq_none (by rw [List.length_set]; omega),
                List.getElem?_eq_none (by omega)]
              simp [hfeq]
        have hDec := vkcb_countUnvis_set (hLen.symm ▸ hSeedLt) hu hNshLt
        have hUnvisLe : vkcbCountUnvis hdr.nFaces shells ≤ hdr.nFaces := by
          unfold vkcbCountUnvis
          exact Nat.le_trans (List.length_filter_le _ _) (by omega)
        have hExp := vkcb_bfsExpandFuel_inv hNshLt hHesBasic hdr.nFaces 0
          (shells := shells0) (queue := [seed])
          (by simp) (by omega) (by rw [List.length_set, hLen])
          (by simp only [List.length_singleton, shells0]; omega)
          (fun f hm => by
            rw [List.mem_singleton.mp hm]; exact ⟨hSeedLt, by rw [hGet0]; simp⟩)
          (fun f hflt => by
            rw [hGet0]; split
            · exact Or.inr (Nat.le_refl _)
            · rcases hRng f hflt with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (by omega))
          (fun f hflt hsh => by
            rw [hGet0] at hsh; split at hsh
            · rename_i heq; subst heq; exact Or.inr List.mem_cons_self
            · rcases hRng f hflt with h1 | h2 <;> omega)
          (fun _ hi => by omega)
        have hReachNew : ∀ f < hdr.nFaces,
            (vkcbBfsExpandFuel hes hdr.nFaces nSh hdr.nFaces 0 shells0 [seed]).1.getD f 0 = nSh →
            vkcbFaceReachable hes seed f :=
          vkcb_bfsExpandFuel_reach hdr.nFaces 0 (by rw [List.length_set, hLen])
            (fun f hm => List.mem_singleton.mp hm ▸ .refl _)
            (fun f hflt hsh => by
              rw [hGet0] at hsh; split at hsh
              · rename_i heq; exact heq ▸ .refl _
              · rcases hRng f hflt with h1 | h2 <;> omega)
        dsimp only [shells0, seed] at hExp hReachNew ⊢
        generalize hResEq : vkcbBfsExpandFuel hes hdr.nFaces nSh hdr.nFaces 0
          (shells.set (hdr.nFaces - (r + 1)) nSh) [hdr.nFaces - (r + 1)] = res
          at hExp hReachNew ⊢
        rcases hExp with ⟨e1, _, e3, e4, e5, e6⟩
        have hPresOld : ∀ f < hdr.nFaces, shells.getD f 0 < nSh →
          res.1.getD f 0 = shells.getD f 0 := by
          intro f hflt hlt
          have hne0 : shells0.getD f 0 ≠ hdr.nFaces := by rw [hGet0]; split <;> omega
          have hneSeed : f ≠ seed := fun heq => by subst heq; omega
          rw [e4 f hflt hne0, hGet0]; simp [hneSeed]
        have hSeedVal : res.1.getD seed 0 = nSh := by
          have hne0 : shells0.getD seed 0 ≠ hdr.nFaces := by rw [hGet0]; simp; omega
          rw [e4 seed hSeedLt hne0, hGet0]; simp
        have hNewOnly : ∀ f < hdr.nFaces, ¬ shells.getD f 0 < nSh →
            res.1.getD f 0 ≠ hdr.nFaces → res.1.getD f 0 = nSh := by
          intro f hflt hnotOld hneNf
          rcases e6 f hflt with hEq0 | hEqNsh
          · rw [hEq0, hGet0] at hneNf ⊢
            split at hneNf
            · rename_i heq; subst heq; simp
            · rcases hRng f hflt with h1 | h2
              · exact absurd h1 hneNf
              · exact absurd h2 hnotOld
          · exact hEqNsh
        have hNext := ih (nSh + 1) res.1 (by omega) (by omega) e1
          (fun f hf => by
            by_cases hfeq : f = seed
            · subst hfeq; rw [hSeedVal]; omega
            · have hPrev := hDone f (by omega)
              rw [hPresOld f (by omega) hPrev]; omega)
          (fun f hflt => by
            rcases e3 f hflt with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (by omega))
          (fun s hs => by
            by_cases hseq : s = nSh
            · subst hseq; exact ⟨seed, hSeedLt, hSeedVal⟩
            · obtain ⟨f, hflt, hf⟩ := hNonEmp s (by omega)
              exact ⟨f, hflt, by rw [hPresOld f hflt (by omega), hf]⟩)
          (fun f1 f2 hadj hf1Lt => by
            obtain ⟨h, hh, h1, h2⟩ := hadj
            have hf1Ltn : f1 < hdr.nFaces := by rw [← h1]; exact (hAll h hh).2.2.2.1
            have hf2Ltn : f2 < hdr.nFaces := by
              have hTw := (hAll h hh).2.2.2.2.1
              have hGet : hes.getD (hes[h]'hh).twin default = hes[(hes[h]'hh).twin]'(by omega) := by
                simp [List.getD,
                  List.getElem?_eq_getElem (by omega : (hes[h]'hh).twin < hes.length)]
              rw [← h2, hGet]; exact (hAll (hes[h]'hh).twin (by omega)).2.2.2.1
            by_cases hOld1 : shells.getD f1 0 < nSh
            · have hEqOld := hClosed f1 f2 ⟨h, hh, h1, h2⟩ hOld1
              rw [hPresOld f1 hf1Ltn hOld1, hPresOld f2 hf2Ltn (by omega), hEqOld]
            · have hEqNsh : res.1.getD f1 0 = nSh := hNewOnly f1 hf1Ltn hOld1 (by omega)
              have hNbNe : res.1.getD f2 0 ≠ hdr.nFaces := by
                have hGetH : hes.getD h default = hes[h]'hh := by
                  simp [List.getD, List.getElem?_eq_getElem hh]
                have := e5 f1 hf1Ltn hEqNsh h hh (by rw [hGetH]; exact h1)
                rwa [hGetH, h2] at this
              by_cases hOld2 : shells.getD f2 0 < nSh
              · have := hClosed f2 f1 (hAdjSym f1 f2 ⟨h, hh, h1, h2⟩) hOld2; omega
              · rw [hEqNsh, hNewOnly f2 hf2Ltn hOld2 hNbNe])
          (fun f1 f2 hf1 hf2 hlt1 heq => by
            by_cases hOld1 : shells.getD f1 0 < nSh
            · have hEq1 := hPresOld f1 hf1 hOld1
              have hOld2 : shells.getD f2 0 < nSh := Classical.byContradiction fun hN2 => by
                have := hNewOnly f2 hf2 hN2 (by omega); omega
              exact hSame f1 f2 hf1 hf2 hOld1 (by rw [← hEq1, ← hPresOld f2 hf2 hOld2, heq])
            · have h1 := hNewOnly f1 hf1 hOld1 (by omega)
              exact vkcb_faceReachable_trans
                (vkcb_faceReachable_symm hAdjSym (hReachNew f1 hf1 h1))
                (hReachNew f2 hf2 (by omega)))
        exact ⟨hNext.1, by omega, hNext.2.2.1, hNext.2.2.2.1, hNext.2.2.2.2.1,
          hNext.2.2.2.2.2.1, hNext.2.2.2.2.2.2⟩
      · simp only [seed, hu, ↓reduceIte]
        have hSeedLtNsh : shells.getD seed 0 < nSh := by
          rcases hRng seed hSeedLt with h1 | h2
          · exact absurd h1 hu
          · exact h2
        exact ih nSh shells (by omega) (by omega) hLen
          (fun f hf => by
            by_cases hfeq : f = seed
            · subst hfeq; exact hSeedLtNsh
            · exact hDone f (by omega))
          hRng hNonEmp hClosed hSame
  have hRepGet : ∀ f < hdr.nFaces, (List.replicate hdr.nFaces hdr.nFaces).getD f 0 = hdr.nFaces :=
    fun f hf => by
      rw [List.getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hf)]
      exact List.getElem_replicate _
  have hMain := hSeedsInv hdr.nFaces 0 (List.replicate hdr.nFaces hdr.nFaces)
    (Nat.le_refl _) (by omega) (List.length_replicate)
    (fun f hf => by omega) (fun f hf => Or.inl (hRepGet f hf))
    (fun s hs => by omega) (fun _ _ _ h => by omega) (fun _ _ _ _ h _ => by omega)
  have hAtLeastOne : 1 ≤ (vkcbBfsDecomposeShells hes hdr.nFaces).2 := by
    have h0 := hMain.2.2.2.1 0 hNfPos; unfold vkcbBfsDecomposeShells; omega
  have hReachEq : ∀ a b, vkcbFaceReachable hes a b →
      (vkcbBfsDecomposeShells hes hdr.nFaces).1.getD a 0 =
        (vkcbBfsDecomposeShells hes hdr.nFaces).1.getD b 0 := fun a b hR => by
    induction hR with
    | refl _ => rfl
    | step hadj _ ih => exact (hMain.2.2.2.2.1 _ _ hadj).trans ih
  have hIff : ∀ f1 f2 : Nat, f1 < hdr.nFaces → f2 < hdr.nFaces →
      ((vkcbBfsDecomposeShells hes hdr.nFaces).1.getD f1 0 =
        (vkcbBfsDecomposeShells hes hdr.nFaces).1.getD f2 0 ↔
       vkcbFaceReachable hes f1 f2) := fun f1 f2 hf1 hf2 =>
    ⟨hMain.2.2.2.2.2.1 f1 f2 hf1 hf2, hReachEq f1 f2⟩
  exact ⟨hEdgeZero, hVertZero, hMain.1, hAtLeastOne, hMain.2.2.1,
    hMain.2.2.2.1, hIff, hMain.2.2.2.2.2.2⟩

/-! ## 6. Compositional Flagship Theorem & Concrete Non-Vacuous Curved Witnesses -/

/-- **Compositional Flagship Theorem (`vkcb_curved_bool_total_and_set3_eq`)**:
Combines ALL 3 Layers of `NativeBRepVKernelCurvedBool` end-to-end:
1. Layer 1 exact plane-quadric conic polynomial identity & exact discriminant classification,
2. Layer 2 exact `CReal` residual certification across all 25 surface pairs,
3. Layer 3 exact Weierstrass chart incidence + path-connected UV-cell sign invariance (`Set3`),
   exact Requicha Boolean face selection (`SetEq3` + zero coincident double-emission), and
   exact curved B-Rep stitch `∂(∂C) = 0` + BFS shell partition! -/
public theorem vkcb_curved_bool_total_and_set3_eq
    {pl q : VkabSurfModel} (hConic : VkcbPlaneQuadricValid pl q)
    {sa sb : VkabSurfModel} {pts : List VkcbCurveSampleModel} {tolNum tolDen : Nat}
    (hCurve : VkcbCurveOnPairCertOk sa sb pts tolNum tolDen)
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel} {c : VkcbUvCellModel}
    (hFace : VkabSurfValid faceSurf) (hCell : VkcbUvCellValid faceSurf otherSol c)
    {uFn vFn : CReal → CReal}
    (hContU : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D uFn t)
    (hContV : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) → VkcbCont1D vFn t)
    (hStart : uFn (0 : CReal) = CReal.ofRat (c.uNum : Rat) / CReal.ofRat ((c.qUv : Int) : Rat) ∧
              vFn (0 : CReal) = CReal.ofRat (c.vNum : Rat) / CReal.ofRat ((c.qUv : Int) : Rat))
    (hOff : ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) →
      vkcbUvPointOffSolidBnd faceSurf otherSol (uFn t) (vFn t))
    {op : Nat} (hop : op ≤ 2)
    {hdr : VkcbStitchHdrModel} {hes : List VkcbStitchHeModel}
    (hStitch : VkcbStitchValid hdr hes) :
    (∀ u v : CReal,
      vkcbEvalConicReal (vkcbPlaneQuadricConic pl q) u v = (0 : CReal) ↔
        vkabSurfEvalReal q (vkcbPlanePointReal pl u v) = (0 : CReal)) ∧
    (∀ (k : Nat) (hk : k < pts.length),
      let pt := pts[k]'hk
      let eps : CReal := CReal.ofRat (tolNum : Rat) / CReal.ofRat (tolDen : Rat)
      let pa := vkabSurfEvalReal sa (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
      let pb := vkabSurfEvalReal sb (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
      (-eps ≤ pa ∧ pa ≤ eps) ∧ (-eps ≤ pb ∧ pb ≤ eps)) ∧
    (vkabSurfEvalReal faceSurf (vkcbChartReal faceSurf (uFn (1 : CReal)) (vFn (1 : CReal))) = 0 ∧
     (vkcbSolidSet3 otherSol (vkcbChartReal faceSurf (uFn (1 : CReal)) (vFn (1 : CReal))) ↔
       vkcbClassifyUvCell faceSurf otherSol c = -1)) ∧
    (∀ cls : Nat, (cls = vkcbClsCoincSame ∨ cls = vkcbClsCoincOpp) →
      let flA := vkcbSelectOneFlag op 0 cls
      let flB := vkcbSelectOneFlag op 1 cls
      ¬ ((flA &&& 1) = 1 ∧ (flB &&& 1) = 1) ∧
      (((flA &&& 1) = 1 ∨ (flB &&& 1) = 1) ↔
        Boundary (RegOp (vkabOpOfNat op) (vkcbLocalSolidA 0 cls) (vkcbLocalSolidB 0 cls))
          (0, 0, 0))) ∧
    ((∀ e, vkcbEdgeBoundaryFlux hes e = 0) ∧
     (∀ v, vkcbVertBoundaryFlux hes v = 0) ∧
     let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
     1 ≤ nShells ∧
     ∀ f1 f2, f1 < hdr.nFaces → f2 < hdr.nFaces →
       (shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2)) := by
  have h1 := fun u v => vkcb_plane_quadric_conic_exact hConic u v
  have h2 : ∀ (k : Nat) (hk : k < pts.length),
      let pt := pts[k]'hk
      let eps : CReal := CReal.ofRat (tolNum : Rat) / CReal.ofRat (tolDen : Rat)
      let pa := vkabSurfEvalReal sa (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
      let pb := vkabSurfEvalReal sb (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
      (-eps ≤ pa ∧ pa ≤ eps) ∧ (-eps ≤ pb ∧ pb ≤ eps) := by
    intro k hk
    have hDen : 0 < tolDen := by have := hCurve.2.2.2.1; omega
    have ⟨hTa, hTb⟩ := hCurve.2.2.2.2.2.2.2.1 k hk
    exact ⟨vkcb_surf_tol_ok_q_real_iff hCurve.2.2.2.2.2.1 hDen hTa,
           vkcb_surf_tol_ok_q_real_iff hCurve.2.2.2.2.2.2.1 hDen hTb⟩
  have h3a := vkcb_chart_on_surf_real hFace (uFn (1 : CReal)) (vFn (1 : CReal))
  have h3b := (vkcb_uv_cell_sign_invariant_set3 hFace hCell hContU hContV hStart hOff).2
  have h4 := (vkcb_select_bool_faces_set3_sound op hop).2
  have ⟨h5a, h5b, _, h5c, _, _, h5d, _⟩ := vkcb_curved_stitch_flux_and_shells_sound hStitch
  exact ⟨h1, h2, ⟨h3a, h3b⟩, h4, ⟨h5a, h5b, h5c, h5d⟩⟩

/-- Concrete non-vacuous curved witness 1: tilted `(3, 4, 5)` Pythagorean plane intersecting a
vertical cylinder of radius `10` produces an EXACT certified `ELLIPSE` (`discSgn = -1`,
`flags = 1`) satisfying `vkcb_plane_quadric_conic_exact`. -/
public theorem vkcb_witness_tilted_plane_cyl_ellipse :
    let pl : VkabSurfModel :=
      { surfId := 0, kind := vkabSurfPlane, frameScale := 5, cx := 0, cy := 0, cz := 0,
        ux := 4, uy := 0, uz := -3, vx := 0, vy := 5, vz := 0, wx := 3, wy := 0, wz := 4,
        r1 := 0, r2 := 0 }
    let cyl : VkabSurfModel :=
      { surfId := 1, kind := vkabSurfCylinder, frameScale := 1, cx := 0, cy := 0, cz := 0,
        ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1,
        r1 := 10, r2 := 0 }
    VkcbPlaneQuadricValid pl cyl ∧ (vkcbPlaneQuadricConic pl cyl).kind = vkcbConicEllipse ∧
    (vkcbPlaneQuadricConic pl cyl).discSgn = -1 ∧ (vkcbPlaneQuadricConic pl cyl).flags = 1 := by
  refine ⟨⟨?_, rfl, ?_, Or.inl rfl⟩, by decide, by decide, by decide⟩
  · unfold VkabSurfValid vkabInCoord vkabInFrame; decide
  · unfold VkabSurfValid vkabInCoord vkabInFrame; decide

/-- Concrete non-vacuous curved witness 2: `45°` cone (`r1 = 1, r2 = 1`) cut by a vertical plane
(`x = 5`) gives an EXACT `HYPERBOLA` (`discSgn = +1`) and cut by a horizontal plane (`z = 5`)
gives an EXACT `CIRCLE` (`discSgn = -1`)! -/
public theorem vkcb_witness_plane_cone_hyperbola_and_circle :
    let cone : VkabSurfModel :=
      { surfId := 0, kind := vkabSurfCone, frameScale := 1, cx := 0, cy := 0, cz := 0,
        ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1,
        r1 := 1, r2 := 1 }
    let plVert : VkabSurfModel :=
      { surfId := 1, kind := vkabSurfPlane, frameScale := 1, cx := 5, cy := 0, cz := 0,
        ux := 0, uy := 1, uz := 0, vx := 0, vy := 0, vz := 1, wx := 1, wy := 0, wz := 0,
        r1 := 0, r2 := 0 }
    let plHoriz : VkabSurfModel :=
      { surfId := 2, kind := vkabSurfPlane, frameScale := 1, cx := 0, cy := 0, cz := 5,
        ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1,
        r1 := 0, r2 := 0 }
    VkcbPlaneQuadricValid plVert cone ∧
    (vkcbPlaneQuadricConic plVert cone).kind = vkcbConicHyperbola ∧
    (vkcbPlaneQuadricConic plVert cone).discSgn = 1 ∧
    VkcbPlaneQuadricValid plHoriz cone ∧
    (vkcbPlaneQuadricConic plHoriz cone).kind = vkcbConicCircle ∧
    (vkcbPlaneQuadricConic plHoriz cone).discSgn = -1 := by
  refine ⟨⟨?_, rfl, ?_, Or.inr (Or.inl rfl)⟩, by decide, by decide,
          ⟨?_, rfl, ?_, Or.inr (Or.inl rfl)⟩, by decide, by decide⟩
  · unfold VkabSurfValid vkabInCoord vkabInFrame; decide
  · unfold VkabSurfValid vkabInCoord vkabInFrame; decide
  · unfold VkabSurfValid vkabInCoord vkabInFrame; decide
  · unfold VkabSurfValid vkabInCoord vkabInFrame; decide

/-- Concrete non-vacuous curved witness 3: watertight stitched 2-shell curved B-Rep (`4` faces,
`4` curved edges, `8` half-edges forming two disjoint closed curved 2-face shells) satisfies
`VkcbStitchValid`, `∂(∂C) = 0`, and exact BFS decomposition `([0, 0, 1, 1], 2)`! -/
public theorem vkcb_witness_stitched_two_shells :
    let hdr : VkcbStitchHdrModel :=
      { nVerts := 4, nEdges := 4, nHes := 8, nFaces := 4, queueCap := 4 }
    let hes : List VkcbStitchHeModel :=
      [ { v0 := 0, v1 := 1, edgeId := 0, faceId := 0, twin := 2, next := 1, prev := 1, sense := 0 }
      , { v0 := 1, v1 := 0, edgeId := 1, faceId := 0, twin := 3, next := 0, prev := 0, sense := 0 }
      , { v0 := 1, v1 := 0, edgeId := 0, faceId := 1, twin := 0, next := 3, prev := 3, sense := 1 }
      , { v0 := 0, v1 := 1, edgeId := 1, faceId := 1, twin := 1, next := 2, prev := 2, sense := 1 }
      , { v0 := 2, v1 := 3, edgeId := 2, faceId := 2, twin := 6, next := 5, prev := 5, sense := 0 }
      , { v0 := 3, v1 := 2, edgeId := 3, faceId := 2, twin := 7, next := 4, prev := 4, sense := 0 }
      , { v0 := 3, v1 := 2, edgeId := 2, faceId := 3, twin := 4, next := 7, prev := 7, sense := 1 }
      , { v0 := 2, v1 := 3, edgeId := 3, faceId := 3, twin := 5, next := 6, prev := 6,
          sense := 1 } ]
    VkcbStitchValid hdr hes ∧ vkcbBfsDecomposeShells hes 4 = ([0, 0, 1, 1], 2) ∧
    (∀ e, vkcbEdgeBoundaryFlux hes e = 0) ∧ (∀ v, vkcbVertBoundaryFlux hes v = 0) := by
  intro hdr hes
  have hV : VkcbStitchValid hdr hes := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
      by decide, by decide, fun h hh => ?_⟩
    match h with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
  have ⟨hE, hVt, _⟩ := vkcb_curved_stitch_flux_and_shells_sound hV
  exact ⟨hV, by decide, hE, hVt⟩

#assert_std3 vkcb_creal_ivt_sign_const
#assert_std3 vkcb_uv_cell_sign_invariant_set3
#assert_std3 vkcb_select_bool_faces_set3_sound
#assert_std3 vkcb_countUnvis_set
#assert_std3 vkcb_bfsScanHeStep_inv
#assert_std3 vkcb_bfsScanHes_inv
#assert_std3 vkcb_bfsExpandFuel_inv
#assert_std3 vkcb_curved_stitch_flux_and_shells_sound
#assert_std3 vkcb_curved_bool_total_and_set3_eq
#assert_std3 vkcb_witness_tilted_plane_cyl_ellipse
#assert_std3 vkcb_witness_plane_cone_hyperbola_and_circle
#assert_std3 vkcb_witness_stitched_two_shells

end LeanQbe.T.Examples.BRep.Proofs
