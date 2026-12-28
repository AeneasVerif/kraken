module

public import Kraken.Float.NondetExactNormalFloat
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Curve25519.CarryExtract: Isolated Carry-Extraction Spec & Disproof of Exactness

Proves in isolation for DJB's floating-point carry-extraction kernel
`closest = (h + alpha_k) - alpha_k` where `alpha_k = 3 * 2^(k + p - 2)`:
1. **Soundness on `NondetNormalFloat` (`carryExtract_correct`):** for any format `f` (`2 ≤ f.mantissaBits`)
   and scaled integer `h = m * 2^e` in range, `carryExtract` produces `closest = q * 2^(e + d)`
   with `|m - q * 2^d| < 2^d` across all 6 IEEE 754 rounding modes and DAZ/FTZ settings.
2. **Disproof of exactness on `NondetExactNormalFloat` (`carryExtractExact_not_defined`):**
   for any format `f` (`2 ≤ f.mantissaBits`), any carry shift `k ≥ 1`, and input `h = 1`,
   the identical kernel on `NondetExactNormalFloat` is **undefined** (`¬ (carryExtractExact f k h).Defined`),
   because `1 + 3 * 2^(k + p - 2)` lies strictly between two consecutive normal floats
   `3 * 2^(p - 2) * 2^k` and `(3 * 2^(p - 2) + 1) * 2^k` and is therefore not representable.
-/

namespace Curve25519.CarryExtract

open NondetFloatCore WPTactic

/-- Isolated carry-extraction kernel `closest = (h + α_k) - α_k` on `NondetNormalFloat`. -/
def carryExtract (f : Format) (k : Int) (h : Bits f) : WP (Bits f) := fun Q =>
  fpConst f 3 (k + f.mantissaBits - 2) fun alpha =>
  NondetNormalFloat.add h alpha fun s =>
  NondetNormalFloat.sub s alpha Q

/-- Identical carry-extraction kernel on `NondetExactNormalFloat` (fails if any step rounds). -/
def carryExtractExact (f : Format) (k : Int) (h : Bits f) : WP (Bits f) := fun Q =>
  NondetExactNormalFloat.ofRat ((3 : Rat) * (2 : Rat) ^ (k + f.mantissaBits - 2)) fun alpha =>
  NondetExactNormalFloat.add h alpha fun s =>
  NondetExactNormalFloat.sub s alpha Q

/-- Positive spec: `carryExtract` extracts an adjacent multiple `q * 2^(e + d)` of `h = m * 2^e`
with remainder strictly below `2^d`, simultaneously across all 6 rounding modes and DAZ/FTZ. -/
theorem carryExtract_correct {f : Format} (hp : 2 ≤ f.mantissaBits)
    {e m : Int} {d : Nat} {h : Bits f}
    (hh : Rep f e m h)
    (hm : Bnd ((2 : Int) ^ (d + f.mantissaBits - 2) - 1) m)
    (he1 : emin f ≤ e + d) (he2 : e + d + f.mantissaBits ≤ emax f)
    (hα2 : e + d + f.mantissaBits - 2 + f.mantissaBits ≤ emax f) :
    carryExtract f (e + d) h fun closest =>
      ∃ q : Int, Rep f (e + d) q closest ∧ Bnd ((2 : Int) ^ d - 1) (m - q * (2 : Int) ^ d) := by
  refine wp_ofRat (e + d + f.mantissaBits - 2) 3 (by
      have : (4 : Int) ≤ (2 : Int) ^ f.mantissaBits := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
        have : ((2 ^ f.mantissaBits : Nat) : Int) = (2 : Int) ^ f.mantissaBits := by simp
        omega
      grind)
    (by omega) hα2 fun alpha hα => ?_
  refine wp_round_alpha hp hh hα hm he1 he2 fun q s hrem hs => ?_
  have hq : Bnd ((2 : Int) ^ f.mantissaBits) q := by
    have hq0 := bnd_carry_q hm hrem
    have hd_pos : (0 : Int) < (2 : Int) ^ d := Int.pow_pos (by decide)
    have hsplit : (2 : Int) ^ (d + f.mantissaBits - 2) = (2 : Int) ^ d * (2 : Int) ^ (f.mantissaBits - 2) :=
      (by omega : d + f.mantissaBits - 2 = d + (f.mantissaBits - 2)) ▸ Int.pow_add ..
    have hp2_pos : (0 : Int) < (2 : Int) ^ (f.mantissaBits - 2) := Int.pow_pos (by decide)
    have hp4 : (2 : Int) ^ f.mantissaBits = 4 * (2 : Int) ^ (f.mantissaBits - 2) := by
      have h := (by omega : f.mantissaBits = 2 + (f.mantissaBits - 2)) ▸ Int.pow_add (2 : Int) 2 (f.mantissaBits - 2)
      grind
    have hdiv : ((2 : Int) ^ (d + f.mantissaBits - 2) - 1 + (2 : Int) ^ d - 1) / (2 : Int) ^ d ≤
        (2 : Int) ^ f.mantissaBits := by
      rw [Int.ediv_le_iff_le_mul hd_pos]
      have hnn : (0 : Int) ≤ (2 : Int) ^ d * (2 : Int) ^ (f.mantissaBits - 2) :=
        Int.mul_nonneg (by omega) (by omega)
      have : (2 : Int) ^ f.mantissaBits * (2 : Int) ^ d =
          4 * ((2 : Int) ^ d * (2 : Int) ^ (f.mantissaBits - 2)) := by grind
      omega
    exact bnd_mono hq0 hdiv
  exact wp_sub_alpha_cancel hp hs hα hq he1 he2 fun closest hcl => ⟨q, hcl, hrem⟩

/-- Disproof of exactness: `1 + 3 * 2^(k + p - 2)` is never `NormalRep f` when `k ≥ 1`, because it
lies strictly between consecutive normal grid points `3 * 2^(p - 2) * 2^k` and
`(3 * 2^(p - 2) + 1) * 2^k`. -/
theorem not_normalRep_one_add_alpha (f : Format) (hp : 2 ≤ f.mantissaBits)
    (k : Int) (hk : 1 ≤ k) :
    ¬ NormalRep f (1 + (3 : Rat) * (2 : Rat) ^ (k + f.mantissaBits - 2)) := by
  rintro ⟨a, ha⟩
  let p0 := f.mantissaBitsWithoutImplicit
  let p2 := f.mantissaBits - 2
  have hmb : f.mantissaBits = p0 + 1 := Nat.add_comm ..
  have hp0 : (2 : Int) ^ p0 = 2 * (2 : Int) ^ p2 :=
    (by omega : p0 = 1 + p2) ▸ Int.pow_add ..
  have h2p : (2 : Int) ^ f.mantissaBits = 4 * (2 : Int) ^ p2 :=
    (by omega : f.mantissaBits = 2 + p2) ▸ Int.pow_add ..
  have h2pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
  have hzadd (x y : Int) : (2 : Rat) ^ (x + y) = (2 : Rat) ^ x * (2 : Rat) ^ y :=
    Rat.zpow_add (by decide) x y
  have hcast2 (n : Nat) : (((2 : Int) ^ n : Int) : Rat) = (2 : Rat) ^ (n : Int) := by
    simp [Rat.zpow_natCast]
  have hα : (3 : Rat) * (2 : Rat) ^ (k + f.mantissaBits - 2) =
      ((3 * (2 : Int) ^ p2 : Int) : Rat) * (2 : Rat) ^ k := by
    rw [show k + f.mantissaBits - 2 = (p2 : Int) + k by omega, hzadd, ← hcast2,
        Rat.intCast_mul, Rat.mul_assoc]; rfl
  have h1_lt_2k : (1 : Rat) < (2 : Rat) ^ k := by
    have hk_nat : (2 : Rat) ^ k = ((2 ^ k.toNat : Nat) : Rat) := by
      have hk_eq : k = (k.toNat : Int) := by omega
      calc (2 : Rat) ^ k = (2 : Rat) ^ (k.toNat : Int) := congrArg (fun x : Int => (2 : Rat) ^ x) hk_eq
        _ = (((2 : Int) ^ k.toNat : Int) : Rat) := (hcast2 _).symm
        _ = ((2 ^ k.toNat : Nat) : Rat) := by simp
    rw [hk_nat]
    exact Rat.natCast_lt_natCast.mpr (Nat.one_lt_two_pow (by omega))
  -- Bounds on `q := 1 + α`: `2^(k + p0) < 3 * 2^(p2) * 2^k < q < (3 * 2^p2 + 1) * 2^k ≤ 2^(k + p)`
  have hp2_pos : (1 : Int) ≤ (2 : Int) ^ p2 := Int.pow_pos (by decide)
  let q : Rat := 1 + (3 : Rat) * (2 : Rat) ^ (k + f.mantissaBits - 2)
  have hlo : ((3 * (2 : Int) ^ p2 : Int) : Rat) * (2 : Rat) ^ k < q := by
    dsimp only [q]; rw [hα]; grind
  have hhi : q < ((3 * (2 : Int) ^ p2 + 1 : Int) : Rat) * (2 : Rat) ^ k := by
    dsimp only [q]; rw [hα, Rat.intCast_add]; simp only [Rat.intCast_ofNat]; grind
  have h2lo : (2 : Rat) ^ (k + p0) < q := by
    have hle : (2 : Rat) ^ (k + p0) ≤ ((3 * (2 : Int) ^ p2 : Int) : Rat) * (2 : Rat) ^ k := by
      rw [show k + (p0 : Int) = (p0 : Int) + k by omega, hzadd, ← hcast2]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt (h2pos k))
    grind
  have h2hi : q < (2 : Rat) ^ (k + f.mantissaBits) := by
    have hle : ((3 * (2 : Int) ^ p2 + 1 : Int) : Rat) * (2 : Rat) ^ k ≤ (2 : Rat) ^ (k + f.mantissaBits) := by
      rw [show k + (f.mantissaBits : Int) = (f.mantissaBits : Int) + k by omega, hzadd, ← hcast2]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt (h2pos k))
    grind
  -- Decode `a.toNormalRat? = some q`: must be a positive normal with exponent `E = k + p0`
  have hq_pos : (0 : Rat) < q := by have := h2pos (k + p0); grind
  let E : Int := a.exp.toNat - f.exponentBias
  let mag : Rat := ((2 ^ p0 + a.mant.toNat : Nat) : Rat) * (2 : Rat) ^ (E - p0)
  have hmag_pos : (0 : Rat) < mag :=
    Rat.mul_pos (Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le Nat.one_le_two_pow (Nat.le_add_right _ _))) (h2pos _)
  have hq_eq : mag = q := by
    have hnorm : a.exp ≠ -1#_ ∧ a.exp ≠ 0#_ ∧ a.sign = false ∧ mag = q := by
      grind [Bits.toNormalRat?, Bits.normVal?]
    exact hnorm.2.2.2
  have hmag_ge : (2 : Rat) ^ E ≤ mag := by
    rw [show E = (p0 : Int) + (E - p0) by omega, hzadd, ← hcast2]
    have h1 : (((2 : Int) ^ p0 : Int) : Rat) ≤ ((2 ^ p0 + a.mant.toNat : Nat) : Rat) := by
      rw [show ((2 : Int) ^ p0 : Int) = ((2 ^ p0 : Nat) : Int) by simp, Rat.intCast_natCast]
      exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    exact Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (h2pos _))
  have hmag_lt : mag < (2 : Rat) ^ (E + 1) := by
    rw [show E + 1 = (f.mantissaBits : Int) + (E - p0) by omega, hzadd, ← hcast2]
    have hmt : a.mant.toNat < 2 ^ p0 := a.mant.isLt
    have h1 : ((2 ^ p0 + a.mant.toNat : Nat) : Rat) < (((2 : Int) ^ f.mantissaBits : Int) : Rat) := by
      rw [show ((2 : Int) ^ f.mantissaBits : Int) = ((2 ^ f.mantissaBits : Nat) : Int) by simp, Rat.intCast_natCast]
      have : 2 ^ f.mantissaBits = 2 * 2 ^ p0 := by
        rw [hmb, Nat.pow_succ]; omega
      exact Rat.natCast_lt_natCast.mpr (by omega)
    exact Rat.mul_lt_mul_of_pos_right h1 (h2pos _)
  have hmono (x y : Int) (hxy : x ≤ y) : (2 : Rat) ^ x ≤ (2 : Rat) ^ y := by
    rw [show y = x + (y - x).toNat by omega, hzadd]
    have : (1 : Rat) ≤ (2 : Rat) ^ ((y - x).toNat : Int) := by
      rw [Rat.zpow_natCast, ← Rat.natCast_ofNat (a := 2), ← Rat.natCast_pow]
      exact Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
    simpa using Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt (h2pos x))
  have hE : E = k + p0 := by
    have hge : k + p0 ≤ E := by
      apply Classical.byContradiction; intro hlt
      have := hmono (E + 1) (k + p0) (by omega); grind
    have hle : E ≤ k + p0 := by
      apply Classical.byContradiction; intro hgt
      have := hmono (k + f.mantissaBits) E (by omega); grind
    omega
  -- Now `q = (2^p0 + a.mant.toNat) * 2^k`, contradicting `3*2^p2 * 2^k < q < (3*2^p2 + 1) * 2^k`!
  have hq_k : q = (((2 ^ p0 + a.mant.toNat : Nat) : Int) : Rat) * (2 : Rat) ^ k := by
    rw [← hq_eq]; dsimp only [mag]; rw [show E - p0 = k by omega, Rat.intCast_natCast]
  rw [hq_k] at hlo hhi
  have hlt_cancel {x y : Int} (h : (x : Rat) * (2 : Rat) ^ k < (y : Rat) * (2 : Rat) ^ k) : x < y := by
    apply Classical.byContradiction; intro hge
    have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : y ≤ x)) (Rat.le_of_lt (h2pos k))
    grind
  have := hlt_cancel hlo
  have := hlt_cancel hhi
  omega

/-- Disproof of exactness on `NondetExactNormalFloat`: even for `h = 1` and any `k ≥ 1`,
`carryExtractExact f k h` is **not defined** (fails even for `Q := fun _ => True`). -/
theorem carryExtractExact_not_defined (f : Format) (hp : 2 ≤ f.mantissaBits)
    (k : Int) (hk : 1 ≤ k) (h : Bits f) (hh : h.toNormalRat? = some 1) :
    ¬ (carryExtractExact f k h).Defined := by
  rintro ⟨⟨α, hα⟩, hstep⟩
  rcases hstep α hα with ⟨qh, qα, hqh, hqα, hrep, _⟩
  rw [hh] at hqh; cases hqh
  rw [hα] at hqα; cases hqα
  exact not_normalRep_one_add_alpha f hp k hk hrep

/-- Concrete Curve25519 `fp64` corollary (`k = 22`, first carry `h0 → h22`): exact model fails on `h = 1`. -/
theorem carryExtractExact_fp64_not_defined (h : Bits fp64) (hh : h.toNormalRat? = some 1) :
    ¬ (carryExtractExact fp64 22 h).Defined :=
  carryExtractExact_not_defined fp64 (by decide) 22 (by decide) h hh

/-- Concrete Curve25519 `fp80` corollary (`k = 26`, first carry `h0 → h26`): exact model fails on `h = 1`. -/
theorem carryExtractExact_fp80_not_defined (h : Bits fp80) (hh : h.toNormalRat? = some 1) :
    ¬ (carryExtractExact fp80 26 h).Defined :=
  carryExtractExact_not_defined fp80 (by decide) 26 (by decide) h hh

end Curve25519.CarryExtract
