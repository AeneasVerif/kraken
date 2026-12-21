/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore
public import Kraken.Float.RNEPortaFloat

/-!
# Ziv's Fast-Path Rounding Test & Danger-Zone Separation

Formal verification of **Ziv's rounding test** (`CORE-MATH` / `CRlibm` Table-Maker's Dilemma)
across all 5 IEEE-754 rounding modes (`RNE`, `RNA`, `RUP`, `RDN`, `RTZ`) in
`Kraken.Float.ArchFloatCore` and `Kraken.Float.RNEPortaFloat`:

1. **Universal Two-Endpoint Soundness (`ziv_two_endpoint_sound`, `ziv_two_endpoint_rne`,
   `ziv_ball_sound`, `ziv_ball_sound_rne`):** if `0 < lo ≤ fx ≤ hi` and both endpoints round to
   the same bit pattern `r` under any IEEE rounding mode `rm ≠ .rto`, then `fx` rounds to `r`.
2. **Double-Word Fast-Path Guard (`ziv_fastpath_rne_interior`, `ziv_fastpath_rne_symmetric`,
   `ziv_fastpath_directed_interior`):** interior criteria on a double-word approximation
   `y_h + y_l` with error bound `ε` guaranteeing single-step rounding.
3. **Danger-Zone Separation (`ziv_rne_passes_directed_fails`, `ziv_directed_passes_rne_fails`):**
   sharp separation on `binary32` between nearest-mode half-ULP danger zones and directed-mode
   exact-grid danger zones.
-/

@[expose] public section

namespace ZivRoundingTest

open NondetFloatCore ArchFloatCore
open Float.Model.Format (binary32)
open RNEPortaFloat (Rounds)

/-! ## Rational Arithmetic & Nearest-Cell Helpers -/

private theorem abs_nn {q : Rat} (h : 0 ≤ q) : q.abs = q := by
  unfold Rat.abs
  simp [h]

private theorem abs_le {a b : Rat} : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold Rat.abs
  split <;> grind

private theorem sign_pos {rm : Mode} {q : Rat} {s : Bool} (hq : 0 < q) :
    SignExact rm q (some false) s ↔ s = false := by
  simp [SignExact, Rat.not_lt.mpr (Rat.le_of_lt hq), hq]

private theorem nearest_mid {lo fx hi rv yv : Rat} {P : Prop} (hlo : lo ≤ fx) (hhi : fx ≤ hi)
    (hLo : (rv - lo).abs ≤ (yv - lo).abs ∧ ((rv - lo).abs = (yv - lo).abs → rv ≠ yv → P))
    (hHi : (rv - hi).abs ≤ (yv - hi).abs ∧ ((rv - hi).abs = (yv - hi).abs → rv ≠ yv → P)) :
    (rv - fx).abs ≤ (yv - fx).abs ∧ ((rv - fx).abs = (yv - fx).abs → rv ≠ yv → P) := by
  by_cases h : rv = yv
  · subst h; exact ⟨Rat.le_refl, fun _ hne => absurd rfl hne⟩
  · have hL : yv < rv → yv + rv ≤ 2 * lo := by
      have := hLo.1; unfold Rat.abs at this; split at this <;> split at this <;> grind
    have hH : rv < yv → 2 * hi ≤ rv + yv := by
      have := hHi.1; unfold Rat.abs at this; split at this <;> split at this <;> grind
    refine ⟨by unfold Rat.abs; split <;> split <;> grind, fun heq _ =>
      if hlt : yv < rv then
        hLo.2 (by
          unfold Rat.abs at heq ⊢
          split at heq <;> split at heq <;> split <;> split <;> grind) h
      else
        hHi.2 (by
          unfold Rat.abs at heq ⊢
          split at heq <;> split at heq <;> split <;> split <;> grind) h⟩

/-! ## Bridge between `RNEPortaFloat.Rounds` and `ArchFloatCore.RoundsMode .rne` -/

theorem rounds_iff_roundsMode_rne (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) :
    Rounds f q zs r ↔ RoundsMode f .rne q zs r := by
  unfold Rounds RoundsMode
  have hne : (Mode.rne == Mode.rdn) = false := rfl
  cases r.val with
  | nan => rfl
  | inf s =>
    simp [RNEPortaFloat.signRNE, SignExact, zeroSign, hne, RNEPortaFloat.Overflows,
      OverflowsToInf, RNEPortaFloat.halfMaxUlp, ArchFloatCore.halfMaxUlp]
  | fin s rv =>
    simp only [RNEPortaFloat.signRNE, SignExact, zeroSign, hne, RNEPortaFloat.Overflows,
      OverflowsToInf, RNEPortaFloat.halfMaxUlp, ArchFloatCore.halfMaxUlp, Representable]
    constructor <;> (rintro ⟨hs, hno, hn⟩; refine ⟨hs, hno, ?_⟩)
    · exact fun y yv hy => let ⟨h1, h2⟩ := hn yv ⟨y, hy⟩; ⟨h1, fun h => h2 h.symm⟩
    · exact fun yv ⟨y, hy⟩ => let ⟨h1, h2⟩ := hn y yv hy; ⟨h1, fun h => h2 h.symm⟩

/-! ## 1. Universal Ziv Two-Endpoint Rounding Test -/

/-- **Universal Ziv Two-Endpoint Rounding Test** across all 5 IEEE-754 rounding modes
(`RNE`, `RNA`, `RUP`, `RDN`, `RTZ`, i.e., `rm ≠ .rto`): if `0 < lo ≤ fx ≤ hi` and both endpoints
`lo` and `hi` round to the same bit pattern `r`, then `fx` rounds to `r`. -/
theorem ziv_two_endpoint_sound (f : Format) (rm : Mode) (hrm : rm ≠ .rto)
    (lo fx hi : Rat) (hpos : 0 < lo) (hlo : lo ≤ fx) (hhi : fx ≤ hi) (r : Bits f)
    (hRlo : RoundsMode f rm lo (some false) r)
    (hRhi : RoundsMode f rm hi (some false) r) :
    RoundsMode f rm fx (some false) r := by
  have hfx : 0 < fx := by grind
  have hloA := abs_nn (q := lo) (by grind)
  have hfxA := abs_nn (q := fx) (by grind)
  have hhiA := abs_nn (q := hi) (by grind)
  unfold RoundsMode at hRlo hRhi ⊢
  generalize r.val = v at hRlo hRhi ⊢
  cases v with
  | nan => exact hRlo
  | inf s =>
    rcases hRlo with ⟨hs, hL⟩; rcases hRhi with ⟨_, hH⟩
    refine ⟨(sign_pos hfx).mpr ((sign_pos hpos).mp hs), ?_⟩
    cases rm <;> unfold OverflowsToInf at hL hH ⊢ <;> grind
  | fin s rv =>
    rcases hRlo with ⟨hs, hL, hmL⟩; rcases hRhi with ⟨_, hH, hmH⟩
    refine ⟨(sign_pos hfx).mpr ((sign_pos hpos).mp hs),
      by cases rm <;> unfold OverflowsToInf at hL hH ⊢ <;> grind, ?_⟩
    cases rm with
    | rne | rna => exact fun y yv hy => nearest_mid hlo hhi (hmL y yv hy) (hmH y yv hy)
    | rup => exact ⟨Rat.le_trans hhi hmH.1, fun y hy h => hmL.2 y hy (Rat.le_trans hlo h)⟩
    | rdn => exact ⟨Rat.le_trans hmL.1 hlo, fun y hy h => hmH.2 y hy (Rat.le_trans h hhi)⟩
    | rtz =>
      rw [hloA] at hmL; rw [hhiA] at hmH; rw [hfxA]
      exact ⟨Rat.le_trans hmL.1 hlo, fun y hy h => hmH.2 y hy (Rat.le_trans h hhi)⟩
    | rto => exact absurd rfl hrm

/-- Specialization of Ziv's two-endpoint rounding test to `RNEPortaFloat.Rounds`. -/
theorem ziv_two_endpoint_rne (f : Format) (lo fx hi : Rat)
    (hpos : 0 < lo) (hlo : lo ≤ fx) (hhi : fx ≤ hi) (r : Bits f)
    (hRlo : Rounds f lo (some false) r) (hRhi : Rounds f hi (some false) r) :
    Rounds f fx (some false) r :=
  (rounds_iff_roundsMode_rne ..).mpr <|
    ziv_two_endpoint_sound f .rne (by decide) lo fx hi hpos hlo hhi r
      ((rounds_iff_roundsMode_rne ..).mp hRlo) ((rounds_iff_roundsMode_rne ..).mp hRhi)

/-- Symmetric ball form of Ziv's rounding test: if `0 < y - ε`, `|fx - y| ≤ ε`, and both
`y - ε` and `y + ε` round to `r` under `rm ≠ .rto`, then `fx` rounds to `r`. -/
theorem ziv_ball_sound (f : Format) (rm : Mode) (hrm : rm ≠ .rto)
    (y ε fx : Rat) (hpos : 0 < y - ε) (hball : (fx - y).abs ≤ ε) (r : Bits f)
    (hRlo : RoundsMode f rm (y - ε) (some false) r)
    (hRhi : RoundsMode f rm (y + ε) (some false) r) :
    RoundsMode f rm fx (some false) r := by
  have := abs_le.mp hball
  exact ziv_two_endpoint_sound f rm hrm (y - ε) fx (y + ε) hpos (by grind) (by grind) r hRlo hRhi

/-- Symmetric ball form of Ziv's rounding test for `RNEPortaFloat.Rounds`. -/
theorem ziv_ball_sound_rne (f : Format) (y ε fx : Rat)
    (hpos : 0 < y - ε) (hball : (fx - y).abs ≤ ε) (r : Bits f)
    (hRlo : Rounds f (y - ε) (some false) r) (hRhi : Rounds f (y + ε) (some false) r) :
    Rounds f fx (some false) r :=
  (rounds_iff_roundsMode_rne ..).mpr <|
    ziv_ball_sound f .rne (by decide) y ε fx hpos hball r
      ((rounds_iff_roundsMode_rne ..).mp hRlo) ((rounds_iff_roundsMode_rne ..).mp hRhi)

/-! ## 2. Grid Spacing & Double-Word Fast-Path Guards (`CORE-MATH` / `CRlibm`) -/

private theorem zpow2_pos (k : Int) : (0 : Rat) < (2 : Rat) ^ k := by
  have hp : ∀ n : Nat, (0 : Rat) < (2 : Rat) ^ n := fun n => by
    induction n with
    | zero => decide
    | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by decide)
  cases k with
  | ofNat n => exact hp n
  | negSucc n => exact Rat.inv_pos.mpr (hp (n + 1))

private theorem zpow2_add (a b : Int) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b

private theorem cast_pow2 (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) := by
  change ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n
  induction n with
  | zero => rfl
  | succ _ ih => rw [Nat.pow_succ, Rat.natCast_mul, ih, Rat.pow_succ]; rfl

private theorem zpow2_le {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  rw [show b = a + ((b - a).toNat : Int) by omega, zpow2_add, ← cast_pow2]
  have h1 : (1 : Rat) ≤ ((2 ^ (b - a).toNat : Nat) : Rat) := by
    exact_mod_cast Nat.one_le_two_pow (n := (b - a).toNat)
  simpa using Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (zpow2_pos a))

private theorem mul_lt_r {a b c : Rat} (hc : 0 < c) : a * c < b * c ↔ a < b :=
  ⟨fun h => if hlt : a < b then hlt else by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.mp hlt) (Rat.le_of_lt hc); grind,
   fun h => by have := Rat.mul_pos (a := b - a) (by grind) hc; grind⟩

private theorem mul_le_r {a b c : Rat} (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b :=
  ⟨fun h => if hle : a ≤ b then hle else by
    have := (mul_lt_r hc).mpr (Rat.not_le.mp hle); grind,
   fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)⟩

private theorem repr_grid_or_lt {f : Format} {e : Int} (he : f.minExponent ≤ e)
    {y : Rat} (hy : Representable f y) :
    y.abs < ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ e ∨
    ∃ n : Nat, y.abs = (n : Rat) * (2 : Rat) ^ e := by
  rcases hy with ⟨a, ha⟩
  unfold Bits.toRat? at ha
  cases hval : a.val with
  | nan | inf _ => simp [hval] at ha
  | fin s q =>
    simp [hval] at ha; subst ha
    unfold Bits.val at hval
    split at hval
    · split at hval <;> cases hval
    · cases hval
      let p := f.mantissaBitsWithoutImplicit
      let m : Rat :=
        if a.exp == 0#_ then (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
        else ((2 ^ p + a.mant.toNat : Nat) : Rat) *
          (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - p)
      have hm_nn : 0 ≤ m := by
        dsimp only [m]; split <;>
          exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (zpow2_pos _))
      rw [show (if a.sign = true then -m else m).abs = m by cases a.sign <;> simp [abs_nn hm_nn]]
      dsimp only [m]; split
      · left
        have : (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent ≤
            (a.mant.toNat : Rat) * (2 : Rat) ^ e :=
          Rat.mul_le_mul_of_nonneg_left (zpow2_le he) (by exact_mod_cast Nat.zero_le _)
        have : (a.mant.toNat : Rat) * (2 : Rat) ^ e < ((2 ^ p : Nat) : Rat) * (2 : Rat) ^ e :=
          (mul_lt_r (zpow2_pos e)).mpr (by exact_mod_cast a.mant.isLt)
        grind
      · let ey : Int := (a.exp.toNat : Int) - f.exponentBias - p
        let k : Nat := 2 ^ p + a.mant.toNat
        change (k : Rat) * (2 : Rat) ^ ey < _ ∨ ∃ n : Nat, (k : Rat) * (2 : Rat) ^ ey = _
        by_cases hlt : ey < e
        · left
          have hk : k < 2 ^ (p + 1) := by
            have : a.mant.toNat < 2 ^ p := a.mant.isLt; rw [Nat.pow_succ]; omega
          have : (k : Rat) * (2 : Rat) ^ ey ≤ (k : Rat) * (2 : Rat) ^ (e - 1) :=
            Rat.mul_le_mul_of_nonneg_left (zpow2_le (by omega)) (by exact_mod_cast Nat.zero_le k)
          have : (k : Rat) * (2 : Rat) ^ (e - 1) <
              ((2 ^ (p + 1) : Nat) : Rat) * (2 : Rat) ^ (e - 1) :=
            (mul_lt_r (zpow2_pos (e - 1))).mpr (by exact_mod_cast hk)
          have : ((2 ^ (p + 1) : Nat) : Rat) * (2 : Rat) ^ (e - 1) =
              ((2 ^ p : Nat) : Rat) * (2 : Rat) ^ e := by
            rw [cast_pow2, cast_pow2, ← zpow2_add, ← zpow2_add]; congr 1; omega
          grind
        · right
          let d := (ey - e).toNat
          refine ⟨k * 2 ^ d, ?_⟩
          rw [show ey = (d : Int) + e by omega, zpow2_add, ← cast_pow2, ← Rat.mul_assoc,
            ← Rat.natCast_mul]

private theorem upper_gap_abs {f : Format} {m : Nat} {e : Int}
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit ≤ m) (heLo : f.minExponent ≤ e)
    {y : Rat} (hy : Representable f y) (hgt : (m : Rat) * (2 : Rat) ^ e < y.abs) :
    (m : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ e ≤ y.abs := by
  have hpe := zpow2_pos e
  rcases repr_grid_or_lt heLo hy with hlt | ⟨n, hn⟩
  · have : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ e ≤
        (m : Rat) * (2 : Rat) ^ e := (mul_le_r hpe).mpr (by exact_mod_cast hmLo)
    grind
  · rw [hn] at hgt ⊢
    have hlt_nat : m < n := by exact_mod_cast (mul_lt_r hpe).mp hgt
    have hle : ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e ≤ (n : Rat) * (2 : Rat) ^ e :=
      (mul_le_r hpe).mpr (by exact_mod_cast hlt_nat)
    rw [Rat.natCast_add] at hle; change ((m : Rat) + 1) * _ ≤ _ at hle
    rw [Rat.add_mul, Rat.one_mul] at hle; exact hle

private theorem upper_gap {f : Format} {m : Nat} {e : Int}
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit ≤ m) (heLo : f.minExponent ≤ e)
    {y : Rat} (hy : Representable f y) (hgt : (m : Rat) * (2 : Rat) ^ e < y) :
    (m : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ e ≤ y := by
  have : 0 ≤ (m : Rat) * (2 : Rat) ^ e :=
    Rat.mul_nonneg (by exact_mod_cast Nat.zero_le m) (Rat.le_of_lt (zpow2_pos e))
  have hy0 : 0 ≤ y := by grind
  rw [← abs_nn hy0] at hgt ⊢; exact upper_gap_abs hmLo heLo hy hgt

private theorem lower_gap {f : Format} {m : Nat} {e : Int}
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit < m) (heLo : f.minExponent ≤ e)
    {y : Rat} (hy : Representable f y) (hlt : y < (m : Rat) * (2 : Rat) ^ e) :
    y ≤ (m : Rat) * (2 : Rat) ^ e - (2 : Rat) ^ e := by
  have hpe := zpow2_pos e
  have hm1 : 1 ≤ m := by have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit); omega
  have hsub : (m : Rat) * (2 : Rat) ^ e - (2 : Rat) ^ e =
      ((m - 1 : Nat) : Rat) * (2 : Rat) ^ e := by
    rw [show (m : Rat) = ((m - 1 : Nat) : Rat) + ((1 : Nat) : Rat) by
      rw [← Rat.natCast_add]; congr 1; omega]
    change (((m - 1 : Nat) : Rat) + 1) * _ - _ = _
    rw [Rat.add_mul, Rat.one_mul]
    grind
  rw [hsub]
  by_cases hy0 : y ≤ 0
  · have := Rat.mul_nonneg (a := ((m - 1 : Nat) : Rat)) (by exact_mod_cast Nat.zero_le _)
      (Rat.le_of_lt hpe)
    grind
  · rw [← abs_nn (q := y) (by grind)] at hlt ⊢
    rcases repr_grid_or_lt heLo hy with hlt' | ⟨n, hn⟩
    · have : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ e ≤
          ((m - 1 : Nat) : Rat) * (2 : Rat) ^ e :=
        (mul_le_r hpe).mpr
          (by exact_mod_cast (show 2 ^ f.mantissaBitsWithoutImplicit ≤ m - 1 by omega))
      grind
    · rw [hn] at hlt ⊢
      have hlt_nat : n < m := by exact_mod_cast (mul_lt_r hpe).mp hlt
      exact (mul_le_r hpe).mpr (by exact_mod_cast (show n ≤ m - 1 by omega))

private theorem half_ulp_le {f : Format} {e : Int}
    (heHi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int)) :
    (2 : Rat) ^ e / 2 ≤ RNEPortaFloat.halfMaxUlp f := by
  unfold RNEPortaFloat.halfMaxUlp
  rw [show (2 : Rat) ^ e / 2 = (2 : Rat) ^ (e - 1) by
    rw [show (2 : Rat) ^ e = (2 : Rat) ^ (e - 1) * (2 : Rat) ^ (1 : Int) by
      rw [← zpow2_add]; congr 1; omega,
      show (2 : Rat) ^ (1 : Int) = 2 by decide, Rat.mul_div_cancel (by decide)]]
  exact zpow2_le (by omega)

private theorem le_maxFinite {f : Format} {m : Nat} {e : Int}
    (hmHi : m < 2 ^ f.mantissaBits)
    (heHi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int)) :
    (m : Rat) * (2 : Rat) ^ e ≤ maxFinite f :=
  Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ 2 ^ f.mantissaBits - 1 by omega))
      (Rat.le_of_lt (zpow2_pos e)))
    (Rat.mul_le_mul_of_nonneg_left (zpow2_le heHi) (by exact_mod_cast Nat.zero_le _))

private theorem rne_of_strict {f : Format} {y_h : Bits f} {yh fx : Rat}
    (hval : y_h.val = .fin false yh) (hpos : 0 < fx)
    (hno : fx < maxFinite f + RNEPortaFloat.halfMaxUlp f)
    (hnear : ∀ y, Representable f y → yh ≠ y → (yh - fx).abs < (y - fx).abs) :
    Rounds f fx (some false) y_h := by
  unfold Rounds; rw [hval]
  refine ⟨by simp [RNEPortaFloat.signRNE, Rat.not_lt.mpr (Rat.le_of_lt hpos), hpos],
    by simp [RNEPortaFloat.Overflows, abs_nn (Rat.le_of_lt hpos)]; grind, fun y hy => ?_⟩
  by_cases heq : yh = y
  · subst heq; exact ⟨Rat.le_refl, fun _ hne => absurd rfl hne⟩
  · have h := hnear y hy heq; exact ⟨Rat.le_of_lt h, fun ht _ => absurd ht (Rat.ne_of_gt h)⟩

/-- **Double-Word Fast-Path Guard (`RNE`, universal including binade boundaries):**
Given a positive normal float `y_h` with value `m * 2^e` (`2^(p-1) ≤ m < 2^p`,
`f.minExponent ≤ e ≤ emax - (p - 1)`), `ulp = 2^e`, and a double-word approximation `y_h + y_l`
of `fx` with `|(y_h + y_l) - fx| ≤ ε`: if `0 ≤ y_l - ε` and `y_l + ε < ulp / 2`, then `fx` rounds
to `y_h` under `RNEPortaFloat.Rounds`. -/
theorem ziv_fastpath_rne_interior (f : Format) (y_h : Bits f) (m : Nat) (e : Int)
    (yh y_l ε fx : Rat)
    (hval : y_h.val = .fin false yh)
    (hyh : yh = (m : Rat) * (2 : Rat) ^ e)
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit ≤ m)
    (hmHi : m < 2 ^ f.mantissaBits)
    (heLo : f.minExponent ≤ e)
    (heHi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (happrox : (yh + y_l - fx).abs ≤ ε)
    (hlo : 0 ≤ y_l - ε)
    (hhi : y_l + ε < (2 : Rat) ^ e / 2) :
    Rounds f fx (some false) y_h := by
  have := abs_le.mp happrox
  have : 0 < yh := by
    rw [hyh]; exact Rat.mul_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_le_two_pow hmLo)
      (zpow2_pos e)
  have : yh ≤ maxFinite f := by rw [hyh]; exact le_maxFinite hmHi heHi
  have := half_ulp_le heHi
  refine rne_of_strict hval (by grind) (by grind) fun y hy hne => ?_
  have : y < yh ∨ yh + (2 : Rat) ^ e ≤ y :=
    if h : y < yh then .inl h else .inr (by rw [hyh]; exact upper_gap hmLo heLo hy (by grind))
  unfold Rat.abs; split <;> split <;> grind

/-- **Double-Word Fast-Path Guard (`RNE`, symmetric interior away from binade boundaries):**
When `m > 2^(p-1)` and `|y_l| + ε < ulp / 2`, `fx` rounds to `y_h` under `RNEPortaFloat.Rounds`
regardless of the sign of `y_l`. -/
theorem ziv_fastpath_rne_symmetric (f : Format) (y_h : Bits f) (m : Nat) (e : Int)
    (yh y_l ε fx : Rat)
    (hval : y_h.val = .fin false yh)
    (hyh : yh = (m : Rat) * (2 : Rat) ^ e)
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit < m)
    (hmHi : m < 2 ^ f.mantissaBits)
    (heLo : f.minExponent ≤ e)
    (heHi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (happrox : (yh + y_l - fx).abs ≤ ε)
    (hball : y_l.abs + ε < (2 : Rat) ^ e / 2) :
    Rounds f fx (some false) y_h := by
  have := abs_le.mp happrox
  have := abs_le.mp (Rat.le_refl (a := y_l.abs))
  have : (2 : Rat) ^ e ≤ yh := by
    have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit)
    rw [hyh]; simpa using Rat.mul_le_mul_of_nonneg_right (a := ((1 : Nat) : Rat)) (b := (m : Rat))
      (by exact_mod_cast (show 1 ≤ m by omega)) (Rat.le_of_lt (zpow2_pos e))
  have : yh ≤ maxFinite f := by rw [hyh]; exact le_maxFinite hmHi heHi
  have := half_ulp_le heHi
  refine rne_of_strict hval (by grind) (by grind) fun y hy hne => ?_
  have : y ≤ yh - (2 : Rat) ^ e ∨ yh + (2 : Rat) ^ e ≤ y :=
    if h : y < yh then .inl (by rw [hyh] at h ⊢; exact lower_gap hmLo heLo hy h)
    else .inr (by rw [hyh]; exact upper_gap (Nat.le_of_lt hmLo) heLo hy (by grind))
  unfold Rat.abs; split <;> split <;> grind

/-- **Double-Word Fast-Path Guard (Directed Modes `RDN`, `RTZ`, `RUP`):**
When `0 < y_l - ε` and `y_l + ε < ulp` (strictly inside the open grid interval `(y_h, y_h + ulp)`),
`fx` rounds to `y_h` under `.rdn` and `.rtz`, and to `y_h_next` under `.rup`. -/
theorem ziv_fastpath_directed_interior (f : Format) (y_h y_h_next : Bits f) (m : Nat) (e : Int)
    (yh y_l ε fx : Rat)
    (hval : y_h.val = .fin false yh)
    (hvalNext : y_h_next.val = .fin false (yh + (2 : Rat) ^ e))
    (hyh : yh = (m : Rat) * (2 : Rat) ^ e)
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit ≤ m)
    (heLo : f.minExponent ≤ e)
    (hnextLe : yh + (2 : Rat) ^ e ≤ maxFinite f)
    (happrox : (yh + y_l - fx).abs ≤ ε)
    (hlo : 0 < y_l - ε)
    (hhi : y_l + ε < (2 : Rat) ^ e) :
    RoundsMode f .rdn fx (some false) y_h ∧
    RoundsMode f .rtz fx (some false) y_h ∧
    RoundsMode f .rup fx (some false) y_h_next := by
  have := abs_le.mp happrox
  have hyh_pos : 0 < yh := by
    rw [hyh]; exact Rat.mul_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_le_two_pow hmLo)
      (zpow2_pos e)
  have hfx : 0 < fx := by grind
  have : 0 ≤ maxFinite f :=
    Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (zpow2_pos _))
  refine ⟨?_, ?_, ?_⟩
  · unfold RoundsMode; rw [hval]
    refine ⟨(sign_pos hfx).mpr rfl, by simp only [OverflowsToInf]; grind, by grind,
      fun y hy _ => if h : y ≤ yh then h else by have := upper_gap hmLo heLo hy (by grind); grind⟩
  · unfold RoundsMode; rw [hval]
    have hya := abs_nn (Rat.le_of_lt hyh_pos); have hfa := abs_nn (Rat.le_of_lt hfx)
    refine ⟨(sign_pos hfx).mpr rfl, by simp [OverflowsToInf], by rw [hya, hfa]; grind,
      fun y hy h => by
        rw [hya]
        rw [hfa] at h
        exact if h' : y.abs ≤ yh then h'
          else by have := upper_gap_abs hmLo heLo hy (by grind); grind⟩
  · unfold RoundsMode; rw [hvalNext]
    refine ⟨(sign_pos hfx).mpr rfl, by simp only [OverflowsToInf]; grind, by grind,
      fun y hy _ => by rw [hyh]; exact upper_gap hmLo heLo hy (by grind)⟩

/-! ## 3. Danger-Zone Separation (`binary32`: RNE vs Directed Modes) -/

/-- `binary32` encoding of `1.0f`. -/
def f32One : F32 := ⟨0x3f800000#32⟩
/-- `binary32` encoding of `1.0f + 2^(-23)` (next representable float above `1.0f`). -/
def f32OneNext : F32 := ⟨0x3f800001#32⟩
/-- `binary32` encoding of `1.0f - 2^(-24)` (previous representable float below `1.0f`). -/
def f32OnePrev : F32 := ⟨0x3f7fffff#32⟩

private theorem pow2_23_mul : ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) = 1 := by
  rw [cast_pow2, ← zpow2_add]; rfl

private theorem pow2_24m1_mul :
    ((2 ^ 24 - 1 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) = 1 - (2 : Rat) ^ (-24 : Int) := by
  have h : (((2 ^ 24 - 1 : Nat) : Rat) + ((1 : Nat) : Rat)) * (2 : Rat) ^ (-24 : Int) = 1 := by
    rw [← Rat.natCast_add]; change ((2 ^ 24 : Nat) : Rat) * _ = _
    rw [cast_pow2, ← zpow2_add]; rfl
  rw [Rat.add_mul] at h; change _ + 1 * _ = 1 at h; rw [Rat.one_mul] at h; grind

private theorem pow2_23p1_mul :
    ((2 ^ 23 + 1 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) = 1 + (2 : Rat) ^ (-23 : Int) := by
  rw [Rat.natCast_add]; change (((2 ^ 23 : Nat) : Rat) + 1) * _ = _
  rw [Rat.add_mul, Rat.one_mul, pow2_23_mul]

private theorem zpow_scale (k : Int) : (2 : Rat) ^ (k + 1) = 2 * (2 : Rat) ^ k := by
  rw [zpow2_add, Rat.mul_comm]; rfl

private theorem f32_zpow_facts :
    (0 : Rat) < (2 : Rat) ^ (-26 : Int) ∧
    (2 : Rat) ^ (-25 : Int) = 2 * (2 : Rat) ^ (-26 : Int) ∧
    (2 : Rat) ^ (-24 : Int) = 2 * (2 : Rat) ^ (-25 : Int) ∧
    (2 : Rat) ^ (-23 : Int) = 2 * (2 : Rat) ^ (-24 : Int) :=
  ⟨zpow2_pos (-26), by simpa using zpow_scale (-26),
   by simpa using zpow_scale (-25), by simpa using zpow_scale (-24)⟩

private theorem f32_val_eq {x : F32} (e m : Nat) {v : Rat}
    (hv : ((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 127 - 23) = v)
    (hs : x.sign = false := by decide) (he1 : (x.exp == -1#8) = false := by decide)
    (he0 : (x.exp == 0#8) = false := by decide) (he : x.exp.toNat = e := by decide)
    (hm : x.mant.toNat = m := by decide) : x.val = .fin false v := by
  unfold Bits.val
  have hb : binary32.exponentBias = 127 := by decide
  rw [hs, he1, he0, he, hm, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact congrArg (Val.fin false) hv

private theorem f32One_val : f32One.val = .fin false 1 := f32_val_eq 127 0 pow2_23_mul

private theorem f32OneNext_val : f32OneNext.val = .fin false (1 + (2 : Rat) ^ (-23 : Int)) :=
  f32_val_eq 127 1 pow2_23p1_mul

private theorem f32OnePrev_val : f32OnePrev.val = .fin false (1 - (2 : Rat) ^ (-24 : Int)) :=
  f32_val_eq 126 8388607 (by
    rw [show (2 ^ 23 + 8388607 : Nat) = 2 ^ 24 - 1 by decide]
    exact pow2_24m1_mul)

private theorem f32_oneNext_le_max : 1 + (2 : Rat) ^ (-23 : Int) ≤ maxFinite binary32 := by
  rw [← pow2_23p1_mul]; exact le_maxFinite (f := binary32) (by decide) (by decide)

private theorem f32_dir_one {q : Rat} (hlo : 1 < q) (hhi : q < 1 + (2 : Rat) ^ (-23 : Int)) :
    RoundsMode binary32 .rdn q (some false) f32One ∧
    RoundsMode binary32 .rtz q (some false) f32One ∧
    RoundsMode binary32 .rup q (some false) f32OneNext :=
  ziv_fastpath_directed_interior binary32 f32One f32OneNext (2 ^ 23) (-23) 1 (q - 1) 0 q
    f32One_val f32OneNext_val pow2_23_mul.symm (by decide) (by decide) f32_oneNext_le_max
    (by unfold Rat.abs; split <;> grind) (by grind) (by grind)

private theorem f32One_rne_ball {q : Rat}
    (hlo : 1 - (2 : Rat) ^ (-25 : Int) < q) (hhi : q < 1 + (2 : Rat) ^ (-24 : Int)) :
    Rounds binary32 q (some false) f32One := by
  have ⟨_, _, _, _⟩ := f32_zpow_facts
  have := pow2_23_mul
  have := f32_oneNext_le_max
  have := half_ulp_le (f := binary32) (e := -23) (by decide)
  refine rne_of_strict f32One_val (by grind) (by grind) fun y hy hne => ?_
  have : y ≤ 1 - (2 : Rat) ^ (-24 : Int) ∨ 1 + (2 : Rat) ^ (-23 : Int) ≤ y := by
    by_cases h : y < 1
    · left; exact if h' : y ≤ 1 - (2 : Rat) ^ (-24 : Int) then h' else by
        have hup := upper_gap (f := binary32) (m := 2 ^ 24 - 1) (e := -24)
          (by decide) (by decide) hy (by rw [pow2_24m1_mul]; grind)
        rw [pow2_24m1_mul] at hup; grind
    · right
      have hup := upper_gap (f := binary32) (m := 2 ^ 23) (e := -23)
        (by decide) (by decide) hy (by rw [pow2_23_mul]; grind)
      rw [pow2_23_mul] at hup; grind
  unfold Rat.abs; split <;> split <;> grind

/-- **Danger-Zone Separation (Exact Grid Point `y_l = 0`):**
At `y_h = 1.0f` with `ε = 2^(-26)`, the RNE Ziv test **PASSES** (both `1 - ε` and `1 + ε` round
to `1.0f`), whereas under `.rup` and `.rdn` the exact same ball `[1 - ε, 1 + ε]` **SPLITS** across
two distinct floats (`1.0f` vs `1.0f + 2^(-23)` under `.rup`, and `1.0f - 2^(-24)` vs `1.0f`
under `.rdn`). -/
theorem ziv_rne_passes_directed_fails :
    let ε : Rat := (2 : Rat) ^ (-26 : Int)
    (Rounds binary32 (1 - ε) (some false) f32One ∧
     Rounds binary32 (1 + ε) (some false) f32One) ∧
    (RoundsMode binary32 .rup (1 - ε) (some false) f32One ∧
     RoundsMode binary32 .rup (1 + ε) (some false) f32OneNext ∧
     f32One ≠ f32OneNext) ∧
    (RoundsMode binary32 .rdn (1 - ε) (some false) f32OnePrev ∧
     RoundsMode binary32 .rdn (1 + ε) (some false) f32One ∧
     f32OnePrev ≠ f32One) := by
  intro ε
  have ⟨_, _, _, _⟩ := f32_zpow_facts
  have := f32_oneNext_le_max
  have hPrev := ziv_fastpath_directed_interior binary32 f32OnePrev f32One (2 ^ 24 - 1) (-24)
    (1 - (2 : Rat) ^ (-24 : Int)) ((2 : Rat) ^ (-24 : Int) - ε) 0 (1 - ε)
    f32OnePrev_val (by rw [f32One_val]; congr 1; grind) pow2_24m1_mul.symm (by decide) (by decide)
    (by grind) (by unfold Rat.abs; split <;> grind) (by grind) (by grind)
  have hNext := f32_dir_one (q := 1 + ε) (by grind) (by grind)
  exact ⟨⟨f32One_rne_ball (by grind) (by grind), f32One_rne_ball (by grind) (by grind)⟩,
    ⟨hPrev.2.2, hNext.2.2, by decide⟩, ⟨hPrev.1, hNext.1, by decide⟩⟩

/-- **Danger-Zone Separation (Half-ULP Midpoint `y_l = ulp / 2`):**
At `y_h = 1.0f`, `y_l = 2^(-24)`, `ε = 2^(-26)`, both `.rup` and `.rdn` Ziv tests **PASS**
(every point in `[1 + 2^(-24) - ε, 1 + 2^(-24) + ε]` rounds to `1.0f + 2^(-23)` under `.rup`
and to `1.0f` under `.rdn`), whereas `RNEPortaFloat` **SPLITS** across `1.0f` and
`1.0f + 2^(-23)`. -/
theorem ziv_directed_passes_rne_fails :
    let mid : Rat := 1 + (2 : Rat) ^ (-24 : Int)
    let ε : Rat := (2 : Rat) ^ (-26 : Int)
    (RoundsMode binary32 .rup (mid - ε) (some false) f32OneNext ∧
     RoundsMode binary32 .rup (mid + ε) (some false) f32OneNext) ∧
    (RoundsMode binary32 .rdn (mid - ε) (some false) f32One ∧
     RoundsMode binary32 .rdn (mid + ε) (some false) f32One) ∧
    (Rounds binary32 (mid - ε) (some false) f32One ∧
     Rounds binary32 (mid + ε) (some false) f32OneNext ∧
     f32One ≠ f32OneNext) := by
  intro mid ε
  have ⟨_, _, _, _⟩ := f32_zpow_facts
  have hLo := f32_dir_one (q := mid - ε) (by grind) (by grind)
  have hHi := f32_dir_one (q := mid + ε) (by grind) (by grind)
  have hRneHi := ziv_fastpath_rne_symmetric binary32 f32OneNext (2 ^ 23 + 1) (-23)
    (1 + (2 : Rat) ^ (-23 : Int)) (-(2 : Rat) ^ (-24 : Int) + ε) 0 (mid + ε)
    f32OneNext_val pow2_23p1_mul.symm (by decide) (by decide) (by decide) (by decide)
    (by unfold Rat.abs; split <;> grind) (by unfold Rat.abs; split <;> grind)
  exact ⟨⟨hLo.2.2, hHi.2.2⟩, ⟨hLo.1, hHi.1⟩,
    ⟨f32One_rne_ball (by grind) (by grind), hRneHi, by decide⟩⟩

end ZivRoundingTest

end
