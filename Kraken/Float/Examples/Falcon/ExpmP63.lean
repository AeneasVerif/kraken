/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetNormalFloat.Lemmas
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Formal Verification of Falcon `fpr_expm_p63` (Horner & AVX2+FMA)

Machine-checked native-CPS verification of both `fpr_expm_p63_horner` (`fpr.h:907–922`) and
`fpr_expm_p63_avx2` (`fpr.h:872–896`) against `NondetNormalFloat` (`Format.binary64`).
-/

namespace Falcon.ExpmP63

open NondetFloatCore
open NondetNormalFloat

/-! ## Section 0: Small `Rat` Arithmetic Helpers -/

private abbrev p2 (e : Int) : Rat := (2 : Rat) ^ e
private theorem p2_pos (e : Int) : 0 < p2 e := Rat.zpow_pos (by decide)
private theorem p2_add (a b : Int) : p2 (a + b) = p2 a * p2 b := Rat.zpow_add (by decide) a b
private theorem p2_nat (n : Nat) : ((2 ^ n : Nat) : Rat) = p2 n := by simp [p2, Rat.zpow_natCast]
private theorem p2_neg (k : Nat) : p2 (-(k : Int)) = ((2 ^ k : Nat) : Rat)⁻¹ := by
  rw [p2, Rat.zpow_neg, Rat.zpow_natCast, Rat.natCast_pow]; rfl
private theorem p2_mono {a b : Int} (h : a ≤ b) : p2 a ≤ p2 b := by
  rw [show b = a + (b - a).toNat by omega, p2_add, ← p2_nat]
  simpa using Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := (b - a).toNat))) (Rat.le_of_lt (p2_pos a))

private theorem rinv_nn {b : Rat} (hb : 0 ≤ b) : 0 ≤ b⁻¹ :=
  if h : b = 0 then by simp [h] else Rat.le_of_lt (Rat.inv_pos.mpr (by grind))

private theorem rdiv_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  Rat.div_def .. ▸ Rat.mul_nonneg ha (rinv_nn hb)

private theorem rdiv_le {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right hab (rinv_nn hc)

private theorem mul_le_r {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right hab hc

private theorem mul_le_l {a b c : Rat} (hbc : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  Rat.mul_le_mul_of_nonneg_left hbc ha

private theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  rcases Rat.le_total (a := 0) (b := a) with ha | ha <;>
  rcases Rat.le_total (a := 0) (b := b) with hb | hb
  · have := Rat.mul_nonneg ha hb; grind [Rat.abs]
  · have := Rat.mul_nonneg ha (show 0 ≤ -b by grind); grind [Rat.abs]
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) hb; grind [Rat.abs]
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind); grind [Rat.abs]

private theorem rabs_mul_r {a b : Rat} (hb : 0 ≤ b) : (a * b).abs = a.abs * b := by
  rw [rat_abs_mul, Rat.abs_of_nonneg hb]

private theorem rabs_mul_l {a b : Rat} (ha : 0 ≤ a) : (a * b).abs = a * b.abs := by
  rw [rat_abs_mul, Rat.abs_of_nonneg ha]

private theorem rabs_div_pos {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  rw [Rat.div_def, Rat.div_def, rabs_mul_r (Rat.le_of_lt (Rat.inv_pos.mpr hb))]

private theorem rat_one_pow : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => rfl
  | k + 1 => by rw [Rat.pow_succ, rat_one_pow k, Rat.mul_one]

private theorem rat_pow_nn {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by grind
  | n + 1 => Rat.pow_succ .. ▸ Rat.mul_nonneg (rat_pow_nn hx n) hx

private theorem rat_pow_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_pow_mono hx hxy n) hx)
      (Rat.mul_le_mul_of_nonneg_left hxy (rat_pow_nn (Rat.le_trans hx hxy) n))

private theorem rat_pow_add (x : Rat) (a : Nat) : ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by simp
  | k + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, rat_pow_add x a k]; grind

/-! ## Section 1: Exact IEEE 754 `binary64` Constants (`fpr.h:854–865`, `570`) -/

def c0 : F64 := ⟨0x3fefffffffffffd2#64⟩
def c1 : F64 := ⟨0x3fe00000000000ad#64⟩
def c2 : F64 := ⟨0x3fc55555555581ff#64⟩
def c3 : F64 := ⟨0x3fa5555555541c3c#64⟩
def c4 : F64 := ⟨0x3f81111110e066fd#64⟩
def c5 : F64 := ⟨0x3f56c16c182d87f5#64⟩
def c6 : F64 := ⟨0x3f2a01a073de5b8f#64⟩
def c7 : F64 := ⟨0x3efa019eb1edf088#64⟩
def c8 : F64 := ⟨0x3ec71d939de045c4#64⟩
def c9 : F64 := ⟨0x3e927ee5f8a05035#64⟩
def c10 : F64 := ⟨0x3e5b2a467e033000#64⟩
def c11 : F64 := ⟨0x3e21d0460e8dcd27#64⟩
def fOne : F64 := ⟨0x3ff0000000000000#64⟩
def fPtwo63 : F64 := ⟨0x43e0000000000000#64⟩

def qc0 : Rat := (4503599627370473 : Rat) / 4503599627370496
def qc1 : Rat := (4503599627370669 : Rat) / 9007199254740992
def qc2 : Rat := (6004799503172095 : Rat) / 36028797018963968
def qc3 : Rat := (1501199875770127 : Rat) / 36028797018963968
def qc4 : Rat := (4803839599339261 : Rat) / 576460752303423488
def qc5 : Rat := (6405119493900277 : Rat) / 4611686018427387904
def qc6 : Rat := (7320138044824463 : Rat) / 36893488147419103232
def qc7 : Rat := (915016312012305 : Rat) / 36893488147419103232
def qc8 : Rat := (1626611077615985 : Rat) / 590295810358705651712
def qc9 : Rat := (5206075764658229 : Rat) / 18889465931478580854784
def qc10 : Rat := (1866774077491 : Rat) / 73786976294838206464
def qc11 : Rat := (5014073914543399 : Rat) / 2417851639229258349412352

local macro "rat_num" : tactic =>
  `(tactic| (
    try simp only [Int.reduceSub, Rat.zpow_neg, Rat.zpow_zero]
    grind [Rat.abs, qc0, qc1, qc2, qc3, qc4, qc5, qc6, qc7, qc8, qc9, qc10, qc11]))

private theorem f64_nv {a : F64} {num den : Nat}
    (hs : a.sign = false := by decide) (he1 : (a.exp == -1#_) = false := by decide)
    (he0 : (a.exp == 0#_) = false := by decide) (hden : 0 < den := by decide)
    (hle : a.exp.toNat ≤ 1075 := by decide)
    (heq : (2 ^ 52 + a.mant.toNat) * den = num * 2 ^ (1075 - a.exp.toNat) := by decide) :
    a.normVal? = some (.fin false ((num : Rat) / (den : Rat))) := by
  unfold Bits.normVal?; simp only [he1, he0, hs, Bool.false_eq_true, ↓reduceIte]; congr 2
  change ((2 ^ 52 + a.mant.toNat : Nat) : Rat) * p2 ((a.exp.toNat : Int) - 1023 - 52) = _
  rw [show (a.exp.toNat : Int) - 1023 - 52 = -((1075 - a.exp.toNat : Nat) : Int) by omega, p2_neg]
  have : (den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hden)
  have : ((2 ^ (1075 - a.exp.toNat) : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))
  have : ((2 ^ 52 + a.mant.toNat : Nat) : Rat) * (den : Rat) =
      (num : Rat) * ((2 ^ (1075 - a.exp.toNat) : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, heq]
  grind [Rat.div_def]

theorem c0_normVal : c0.normVal? = some (.fin false qc0) := f64_nv
theorem c1_normVal : c1.normVal? = some (.fin false qc1) := f64_nv
theorem c2_normVal : c2.normVal? = some (.fin false qc2) := f64_nv
theorem c3_normVal : c3.normVal? = some (.fin false qc3) := f64_nv
theorem c4_normVal : c4.normVal? = some (.fin false qc4) := f64_nv
theorem c5_normVal : c5.normVal? = some (.fin false qc5) := f64_nv
theorem c6_normVal : c6.normVal? = some (.fin false qc6) := f64_nv
theorem c7_normVal : c7.normVal? = some (.fin false qc7) := f64_nv
theorem c8_normVal : c8.normVal? = some (.fin false qc8) := f64_nv
theorem c9_normVal : c9.normVal? = some (.fin false qc9) := f64_nv
theorem c10_normVal : c10.normVal? = some (.fin false qc10) := f64_nv
theorem c11_normVal : c11.normVal? = some (.fin false qc11) := f64_nv

theorem fOne_normVal : fOne.normVal? = some (.fin false 1) := by
  have h := f64_nv (a := fOne) (num := 1) (den := 1)
  rwa [show ((1 : Nat) : Rat) / ((1 : Nat) : Rat) = 1 by grind] at h

theorem fPtwo63_normVal : fPtwo63.normVal? = some (.fin false ((2 : Rat) ^ (63 : Int))) := by
  unfold Bits.normVal?
  have h1 : (fPtwo63.exp == -1#_) = false := by decide
  have h2 : (fPtwo63.exp == 0#_) = false := by decide
  have h3 : fPtwo63.sign = false := by decide
  have h4 : fPtwo63.mant.toNat = 0 := by decide
  have h5 : (fPtwo63.exp.toNat : Int) - 1023 - 52 = 11 := by decide
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (fun q : Rat => some (Val.fin false q))
  change ((2 ^ 52 + fPtwo63.mant.toNat : Nat) : Rat) *
    (2 : Rat) ^ ((fPtwo63.exp.toNat : Int) - 1023 - 52) = (2 : Rat) ^ (63 : Int)
  rw [h4, h5, Nat.add_zero, Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast,
    ← Rat.zpow_add (by decide)]
  rfl

/-! ## Section 2: Pure Native-CPS Transcriptions of Both Implementations -/

/-- Scalar Horner implementation of `fpr_expm_p63` (`fpr.h:907–922`). -/
def fpr_expm_p63_horner (x ccs : F64) : WP (BitVec 64) := fun Q =>
  mul c11 x fun p11 => sub c10 p11 fun y10 =>
  mul y10 x fun p10 => sub c9  p10 fun y9  =>
  mul y9  x fun p9  => sub c8  p9  fun y8  =>
  mul y8  x fun p8  => sub c7  p8  fun y7  =>
  mul y7  x fun p7  => sub c6  p7  fun y6  =>
  mul y6  x fun p6  => sub c5  p6  fun y5  =>
  mul y5  x fun p5  => sub c4  p5  fun y4  =>
  mul y4  x fun p4  => sub c3  p4  fun y3  =>
  mul y3  x fun p3  => sub c2  p3  fun y2  =>
  mul y2  x fun p2  => sub c1  p2  fun y1  =>
  mul y1  x fun p1  => sub c0  p1  fun y0  =>
  mul y0  x fun p0  => sub fOne p0 fun y   =>
  mul y ccs fun yc  =>
  mul yc fPtwo63 fun z =>
  toIntTrunc true 64 z Q

/-- AVX2+FMA parallel tree implementation of `fpr_expm_p63` (`fpr.h:872–896`). -/
def fpr_expm_p63_avx2 (x ccs : F64) : WP (BitVec 64) := fun Q =>
  NondetNormalFloat.neg x fun d1 =>
  mul d1 d1 fun d2 =>
  mul d2 d2 fun d4 =>
  mul d4 d4 fun d8 =>
  mul d2 d1 fun d3 =>
  mul d1 d4 fun d5 =>
  mul d2 d4 fun d6 =>
  mul d3 d4 fun d7 =>
  mul d4 d4 fun d8b =>
  mul d1 d8 fun d9 =>
  mul d2 d8 fun d10 =>
  mul d3 d8 fun d11 =>
  mul d4 d8 fun d12 =>
  mul d1 c0 fun t0 =>
  mul d2 c1 fun t1 =>
  mul d3 c2 fun t2 =>
  mul d4 c3 fun t3 =>
  fma d5  c4 t0 fun s0 =>
  fma d6  c5 t1 fun s1 =>
  fma d7  c6 t2 fun s2 =>
  fma d8b c7 t3 fun s3 =>
  fma d9  c8  s0 fun r0 =>
  fma d10 c9  s1 fun r1 =>
  fma d11 c10 s2 fun r2 =>
  fma d12 c11 s3 fun r3 =>
  add r0 r1 fun h0 =>
  add r2 r3 fun h1 =>
  add fOne h0 fun y1 =>
  add y1 h1 fun y =>
  mul y ccs fun yc =>
  mul yc fPtwo63 fun z =>
  toIntTrunc true 64 z Q

/-! ## Section 3: Pure-`Rat` Reference Polynomials & Exact `exp(-x)` Brackets -/

def facctPoly (x : Rat) : Rat :=
  let y := qc11
  let y := qc10 - y * x
  let y := qc9  - y * x
  let y := qc8  - y * x
  let y := qc7  - y * x
  let y := qc6  - y * x
  let y := qc5  - y * x
  let y := qc4  - y * x
  let y := qc3  - y * x
  let y := qc2  - y * x
  let y := qc1  - y * x
  let y := qc0  - y * x
  1 - y * x

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def taylorSum : Nat → Rat → Rat
  | 0, _ => 1
  | n + 1, x => taylorSum n x + (-x) ^ (n + 1) / (factNat (n + 1) : Rat)

/-- Upper bracket for `exp(-x)` on `x ≥ 0`: `∑_{k=0}^{18} (-x)^k / k!`. -/
def taylorExpHi (x : Rat) : Rat := taylorSum 18 x

/-- Lower bracket for `exp(-x)` on `x ≥ 0`: `∑_{k=0}^{19} (-x)^k / k!`. -/
def taylorExpLo (x : Rat) : Rat := taylorSum 19 x

private theorem rat_neg_pow (x : Rat) :
    ∀ n : Nat, (-x) ^ n = (if n % 2 == 0 then 1 else -1) * x ^ n
  | 0 => by simp
  | k + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, rat_neg_pow x k]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 = 1 := by omega
      simp [h, h1]; grind
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1]; grind

/-- Exact alternating-series bracket gap: `0 ≤ taylorExpHi x - taylorExpLo x ≤ 2^(-66)` on
`[0, 69315/100000]`. -/
theorem taylorExp_bracket {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 69315 / 100000) :
    0 ≤ taylorExpHi x - taylorExpLo x ∧
    taylorExpHi x - taylorExpLo x ≤ (2 : Rat) ^ (-66 : Int) := by
  have hdiff : taylorExpHi x - taylorExpLo x = x ^ 19 / (factNat 19 : Rat) := by
    change taylorExpHi x - (taylorExpHi x + (-x) ^ 19 / (factNat 19 : Rat)) = _
    rw [rat_neg_pow]; simp; grind
  have hf : (0 : Rat) ≤ (factNat 19 : Rat) := Rat.natCast_nonneg
  have hpow : x ^ 19 ≤ ((7 : Rat) / 10) ^ 19 := rat_pow_mono hx0 (by grind) 19
  have hc : ((7 : Rat) / 10) ^ 19 / (factNat 19 : Rat) ≤ (2 : Rat) ^ (-66 : Int) := by
    simp only [factNat]; rat_num
  rw [hdiff]
  exact ⟨rdiv_nn (rat_pow_nn hx0 19) hf, Rat.le_trans (rdiv_le hpow hf) hc⟩

/-! ## Section 4: Pure-`Int` Bernstein Enclosure for `facctPoly x - taylorExpHi x` -/

private theorem factNat_pos : ∀ m, 0 < factNat m
  | 0 => by decide
  | k + 1 => by simp only [factNat]; exact Nat.mul_pos (Nat.succ_pos k) (factNat_pos k)

private theorem chooseNat_eq_zero_of_lt : ∀ a b, a < b → chooseNat a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [chooseNat, chooseNat_eq_zero_of_lt a b (by omega),
      chooseNat_eq_zero_of_lt a (b + 1) (by omega)]

private theorem chooseNat_self : ∀ n, chooseNat n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [chooseNat, chooseNat_self n, chooseNat_eq_zero_of_lt n (n + 1) (by omega)]

private theorem choose_mul_fact :
    ∀ d j, j ≤ d → chooseNat d j * (factNat j * factNat (d - j)) = factNat d
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [chooseNat, factNat]
  | n + 1, k + 1, h => by
    by_cases hkn : k = n
    · subst hkn; simp [chooseNat_self, factNat]
    · have h1 := choose_mul_fact n k (by omega)
      have h2 := choose_mul_fact n (k + 1) (by omega)
      have hfnk : factNat (n - k) = (n - k) * factNat (n - (k + 1)) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega]; rfl
      have hfk : factNat (k + 1) = (k + 1) * factNat k := rfl
      rw [chooseNat, show n + 1 - (k + 1) = n - k by omega, Nat.add_mul]
      have t1 : chooseNat n k * (factNat (k + 1) * factNat (n - k)) = (k + 1) * factNat n := by
        rw [hfk, ← h1]; grind
      have t2 : chooseNat n (k + 1) * (factNat (k + 1) * factNat (n - k)) =
          (n - k) * factNat n := by
        rw [hfnk, ← h2]; grind
      rw [t1, t2, ← Nat.add_mul, show (k + 1) + (n - k) = n + 1 by omega]; rfl

private theorem choose_subset (d i j : Nat) (hji : j ≤ i) (hid : i ≤ d) :
    chooseNat i j * chooseNat d i = chooseNat d j * chooseNat (d - j) (i - j) := by
  have h1 := choose_mul_fact i j hji
  have h2 := choose_mul_fact d i hid
  have h3 := choose_mul_fact d j (by omega)
  have h4 := choose_mul_fact (d - j) (i - j) (by omega)
  rw [show d - j - (i - j) = d - i by omega] at h4
  have hl := Nat.eq_of_mul_eq_mul_right (factNat_pos i) (show
    chooseNat i j * chooseNat d i * (factNat j * factNat (i - j) * factNat (d - i)) * factNat i =
      factNat d * factNat i by grind)
  have hr := Nat.eq_of_mul_eq_mul_right (factNat_pos (d - j)) (show
    chooseNat d j * chooseNat (d - j) (i - j) * (factNat j * factNat (i - j) * factNat (d - i)) *
      factNat (d - j) = factNat d * factNat (d - j) by grind)
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.mul_pos (factNat_pos j) (factNat_pos (i - j))) (factNat_pos (d - i)))
    (hl.trans hr.symm)

/-- Finite sum `∑_{k=0}^{n} f k` in `Rat`. -/
def sumFin : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | n + 1, f => sumFin n f + f (n + 1)

private theorem sumFin_congr :
    ∀ {n : Nat} {f g : Nat → Rat}, (∀ k ≤ n, f k = g k) → sumFin n f = sumFin n g
  | 0, _, _, h => h 0 (Nat.le_refl 0)
  | m + 1, _, _, h => by
    simp only [sumFin, sumFin_congr (n := m) (fun k hk => h k (by omega)),
      h (m + 1) (Nat.le_refl _)]

private theorem sumFin_add (f g : Nat → Rat) :
    ∀ n, sumFin n (fun k => f k + g k) = sumFin n f + sumFin n g
  | 0 => rfl
  | m + 1 => by simp only [sumFin, sumFin_add f g m]; grind

private theorem sumFin_mul_left (c : Rat) (f : Nat → Rat) :
    ∀ n, sumFin n (fun k => c * f k) = c * sumFin n f
  | 0 => rfl
  | m + 1 => by simp only [sumFin, sumFin_mul_left c f m]; grind

private theorem sumFin_mul_right (f : Nat → Rat) (c : Rat) :
    ∀ n, sumFin n (fun k => f k * c) = sumFin n f * c
  | 0 => rfl
  | m + 1 => by simp only [sumFin, sumFin_mul_right f c m]; grind

private theorem sumFin_shift (g : Nat → Rat) :
    ∀ r, sumFin (r + 1) g = g 0 + sumFin r (fun k => g (k + 1))
  | 0 => rfl
  | t + 1 => by
    change sumFin (t + 1) g + g (t + 2) = g 0 + (sumFin t (fun k => g (k + 1)) + g (t + 2))
    rw [sumFin_shift g t]; grind

private theorem sumFin_swap (f : Nat → Nat → Rat) :
    ∀ d, sumFin d (fun i => sumFin i (fun j => f i j)) =
      sumFin d (fun j => sumFin (d - j) (fun k => f (j + k) j))
  | 0 => rfl
  | n + 1 => by
    change sumFin n (fun i => sumFin i (fun j => f i j)) + sumFin (n + 1) (fun j => f (n + 1) j) = _
    rw [sumFin_swap f n]
    have hsplit : sumFin (n + 1) (fun j => sumFin (n + 1 - j) (fun k => f (j + k) j)) =
        sumFin n (fun j => sumFin (n - j) (fun k => f (j + k) j) + f (n + 1) j) +
          f (n + 1) (n + 1) := by
      change sumFin n (fun j => sumFin (n + 1 - j) (fun k => f (j + k) j)) +
          sumFin (n + 1 - (n + 1)) (fun k => f (n + 1 + k) (n + 1)) = _
      simp only [Nat.sub_self, sumFin, Nat.add_zero]
      congr 1; apply sumFin_congr; intro j hj
      rw [show n + 1 - j = (n - j) + 1 by omega]
      change sumFin (n - j) (fun k => f (j + k) j) + f (j + (n - j + 1)) j = _
      rw [show j + (n - j + 1) = n + 1 by omega]
    rw [hsplit, sumFin_add]
    change _ + (sumFin n (fun j => f (n + 1) j) + f (n + 1) (n + 1)) = _; grind

private theorem rat_binomial (a b : Rat) :
    ∀ n, (a + b) ^ n = sumFin n (fun k => (chooseNat n k : Rat) * a ^ k * b ^ (n - k))
  | 0 => by simp [sumFin, chooseNat]
  | m + 1 => by
    rw [Rat.pow_succ, rat_binomial a b m, Rat.mul_add, ← sumFin_mul_right, ← sumFin_mul_right,
        sumFin_shift _ m]
    have h1 : sumFin m (fun k => (chooseNat m k : Rat) * a ^ k * b ^ (m - k) * a) =
        sumFin m (fun k => (chooseNat m k : Rat) * a ^ (k + 1) * b ^ (m - k)) :=
      sumFin_congr fun k _ => by rw [Rat.pow_succ]; grind
    have h2 : sumFin m (fun k => (chooseNat m k : Rat) * a ^ k * b ^ (m - k) * b) =
        b ^ (m + 1) +
          sumFin m (fun k => (chooseNat m (k + 1) : Rat) * a ^ (k + 1) * b ^ (m - k)) := by
      cases m with
      | zero => simp [sumFin, chooseNat]; grind
      | succ m' =>
        rw [sumFin_shift _ m']
        have h0 : (chooseNat (m' + 1) 0 : Rat) * a ^ 0 * b ^ (m' + 1 - 0) * b = b ^ (m' + 2) := by
          simp [chooseNat, Rat.pow_succ]
        rw [h0]; congr 1
        change sumFin m' _ = sumFin m' _ + (chooseNat (m' + 1) (m' + 2) : Rat) * _ * _
        rw [chooseNat_eq_zero_of_lt (m' + 1) (m' + 2) (by omega),
          show ((0 : Nat) : Rat) * a ^ (m' + 2) * b ^ (m' + 1 - (m' + 1)) = 0 by grind,
          Rat.add_zero]
        exact sumFin_congr fun k hk => by
          rw [show m' + 1 - (k + 1) = m' - k by omega, show m' + 1 - k = (m' - k) + 1 by omega,
            Rat.pow_succ]; grind
    have h3 : sumFin m (fun k =>
          (chooseNat (m + 1) (k + 1) : Rat) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) =
        sumFin m (fun k => (chooseNat m k : Rat) * a ^ (k + 1) * b ^ (m - k)) +
        sumFin m (fun k => (chooseNat m (k + 1) : Rat) * a ^ (k + 1) * b ^ (m - k)) := by
      rw [← sumFin_add]; exact sumFin_congr fun k _ => by
        simp only [chooseNat, Rat.natCast_add, show m + 1 - (k + 1) = m - k by omega]; grind
    rw [h1, h2, h3]; simp [chooseNat]; grind

private theorem sumFin_abs_le : ∀ (n : Nat) (f g : Nat → Rat),
    (∀ k ≤ n, (f k).abs ≤ g k) → (sumFin n f).abs ≤ sumFin n g
  | 0, _, _, h => h 0 (Nat.le_refl 0)
  | m + 1, f, g, h => by
    simp only [sumFin]
    have := sumFin_abs_le m f g fun k hk => h k (by omega)
    have := h (m + 1) (Nat.le_refl _)
    grind [Rat.abs]

/-- Integer-scaled polynomial evaluation `∑_{k=0}^{d} cs[k] * x^k`. -/
def evalPolyInt (d : Nat) (cs : Nat → Int) (x : Rat) : Rat :=
  sumFin d (fun k => (cs k : Rat) * x ^ k)

/-- Integer sum `∑_{k=0}^{n} f k`. -/
def sumFinInt : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => sumFinInt n f + f (n + 1)

private theorem sumFinInt_cast (f : Nat → Int) :
    ∀ n, (sumFinInt n f : Rat) = sumFin n (fun k => (f k : Rat))
  | 0 => rfl
  | m + 1 => by simp only [sumFinInt, sumFin, Rat.intCast_add, sumFinInt_cast f m]

/-- Scaled Bernstein coefficients `d! * B_i = ∑_{j=0}^{i} q_j * C(i, j) * j! * (d - j)!`. -/
def bernsteinCoeffInt (d : Nat) (q : Nat → Int) (i : Nat) : Int :=
  sumFinInt i (fun j => q j * ((chooseNat i j * (factNat j * factNat (d - j)) : Nat) : Int))

/-- Master Bernstein enclosure theorem (pure `Int`/`Rat`, zero `Real`, zero `Nat.gcd`):
if `∀ i ≤ d, |bernsteinCoeffInt d q i| * Mden ≤ Mnum * d!`, then for all `t ∈ [0, 1]`,
`|evalPolyInt d q t| ≤ Mnum / Mden`. -/
theorem evalPolyInt_abs_le_of_bernstein (d : Nat) (q : Nat → Int) (Mnum Mden : Nat)
    (hMden : 0 < Mden)
    (hb : ∀ i ≤ d, (bernsteinCoeffInt d q i).natAbs * Mden ≤ Mnum * factNat d)
    {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (evalPolyInt d q t).abs ≤ (Mnum : Rat) / (Mden : Rat) := by
  have hfpos : (0 : Rat) < (factNat d : Rat) := Rat.natCast_pos.mpr (factNat_pos d)
  have hMpos : (0 : Rat) < (Mden : Rat) := Rat.natCast_pos.mpr hMden
  have hid : (factNat d : Rat) * evalPolyInt d q t =
      sumFin d (fun i => (bernsteinCoeffInt d q i : Rat) *
        ((chooseNat d i : Rat) * t ^ i * (1 - t) ^ (d - i))) := by
    have hrhs : sumFin d (fun i => (bernsteinCoeffInt d q i : Rat) *
        ((chooseNat d i : Rat) * t ^ i * (1 - t) ^ (d - i))) =
        sumFin d (fun i => sumFin i (fun j =>
          (q j : Rat) * ((chooseNat i j * (factNat j * factNat (d - j)) : Nat) : Rat) *
          ((chooseNat d i : Rat) * t ^ i * (1 - t) ^ (d - i)))) :=
      sumFin_congr fun i _ => by
        rw [bernsteinCoeffInt, sumFinInt_cast, ← sumFin_mul_right]
        exact sumFin_congr fun j _ => by simp [Rat.intCast_mul, Rat.intCast_natCast]
    rw [hrhs, sumFin_swap, evalPolyInt, ← sumFin_mul_left]
    refine sumFin_congr fun j hj => ?_
    have hinner : sumFin (d - j) (fun k =>
        (q j : Rat) * ((chooseNat (j + k) j * (factNat j * factNat (d - j)) : Nat) : Rat) *
        ((chooseNat d (j + k) : Rat) * t ^ (j + k) * (1 - t) ^ (d - (j + k)))) =
        (factNat d : Rat) * ((q j : Rat) * t ^ j) *
        sumFin (d - j) (fun k => (chooseNat (d - j) k : Rat) * t ^ k * (1 - t) ^ (d - j - k)) := by
      rw [← sumFin_mul_left]
      refine sumFin_congr fun k hk => ?_
      have hsub := choose_subset d (j + k) j (by omega) (by omega)
      have hfact := choose_mul_fact d j hj
      have hcomb : ((chooseNat (j + k) j * (factNat j * factNat (d - j)) : Nat) : Rat) *
          (chooseNat d (j + k) : Rat) = (factNat d : Rat) * (chooseNat (d - j) k : Rat) := by
        rw [← Rat.natCast_mul, ← Rat.natCast_mul]; congr 1
        rw [show j + k - j = k by omega] at hsub; grind
      rw [rat_pow_add t j k, show d - (j + k) = d - j - k by omega]
      have := hcomb; grind
    rw [hinner, ← rat_binomial t (1 - t) (d - j), show t + (1 - t) = 1 by grind, rat_one_pow]; grind
  have hbound : ((factNat d : Rat) * evalPolyInt d q t).abs ≤
      ((Mnum : Rat) / (Mden : Rat)) * (factNat d : Rat) := by
    rw [hid]
    have hsum := sumFin_abs_le d _ _ fun i hi => by
      have hrat : ((bernsteinCoeffInt d q i).natAbs : Rat) * (Mden : Rat) ≤
          (Mnum : Rat) * (factNat d : Rat) := by
        rw [← Rat.natCast_mul, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr (hb i hi)
      have habs : (bernsteinCoeffInt d q i : Rat).abs =
          ((bernsteinCoeffInt d q i).natAbs : Rat) := by
        cases bernsteinCoeffInt d q i with
        | ofNat n => have : (0 : Rat) ≤ n := Rat.natCast_nonneg; grind [Rat.abs]
        | negSucc n =>
          have : (Int.negSucc n : Rat) < 0 := Rat.intCast_lt_intCast.mpr (Int.negSucc_lt_zero n)
          rw [← Rat.intCast_natCast,
            show ((Int.negSucc n).natAbs : Int) = -(Int.negSucc n) by omega,
            Rat.intCast_neg]; grind [Rat.abs]
      have := rdiv_le hrat (Rat.le_of_lt hMpos); have : (Mden : Rat) ≠ 0 := Rat.ne_of_gt hMpos
      have hbi : (bernsteinCoeffInt d q i : Rat).abs ≤
          (Mnum : Rat) / (Mden : Rat) * (factNat d : Rat) := by
        rw [habs]; grind
      have hbn : 0 ≤ (chooseNat d i : Rat) * t ^ i * (1 - t) ^ (d - i) :=
        Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (rat_pow_nn ht0 i))
          (rat_pow_nn (by grind) (d - i))
      rw [rabs_mul_r hbn]; exact mul_le_r hbi hbn
    rw [sumFin_mul_left, ← rat_binomial t (1 - t) d, show t + (1 - t) = 1 by grind,
      rat_one_pow] at hsum
    simpa using hsum
  rw [rabs_mul_l (Rat.le_of_lt hfpos)] at hbound
  have := rdiv_le hbound (Rat.le_of_lt hfpos)
  have : (factNat d : Rat) ≠ 0 := Rat.ne_of_gt hfpos; grind

/-- Shift and scale an integer polynomial `P(x)` of degree `d` to `(den^d) * P((p + w * t) / den)`:
`q_j = ∑_{k=j}^{d} cs_k * C(k, j) * p^(k-j) * w^j * den^(d-k)`. -/
def shiftScaleCoeffInt (d : Nat) (cs : Nat → Int) (p w den : Int) (j : Nat) : Int :=
  sumFinInt (d - j) (fun m =>
    let k := j + m
    cs k * ((chooseNat k j : Int) * p ^ m * w ^ j * den ^ (d - k)))

private theorem rat_div_pow (a b : Rat) : ∀ n : Nat, (a / b) ^ n = a ^ n / b ^ n
  | 0 => by grind
  | k + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_div_pow a b k]; grind

private theorem rat_mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | k + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b k]; grind

private theorem rat_pow_ne_zero {a : Rat} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by simp
  | k + 1 => fun h => (Rat.mul_eq_zero.mp (Rat.pow_succ .. ▸ h)).elim (rat_pow_ne_zero ha k) ha

theorem evalPolyInt_shiftScale (d : Nat) (cs : Nat → Int) (p w den : Int)
    (hden : den ≠ 0) (t : Rat) :
    evalPolyInt d (shiftScaleCoeffInt d cs p w den) t =
    (den : Rat) ^ d * evalPolyInt d cs (((p : Rat) + (w : Rat) * t) / (den : Rat)) := by
  have hden_r : (den : Rat) ≠ 0 := fun h => hden (Rat.intCast_inj.mp h)
  have hrhs : (den : Rat) ^ d * evalPolyInt d cs (((p : Rat) + (w : Rat) * t) / (den : Rat)) =
      sumFin d (fun k => sumFin k (fun j =>
        (cs k : Rat) * (chooseNat k j : Rat) * (p : Rat) ^ (k - j) * (w : Rat) ^ j *
        (den : Rat) ^ (d - k) * t ^ j)) := by
    rw [evalPolyInt, ← sumFin_mul_left]
    refine sumFin_congr fun k hk => ?_
    have hsplit : (den : Rat) ^ d = (den : Rat) ^ (d - k) * (den : Rat) ^ k := by
      rw [← rat_pow_add, show (d - k) + k = d by omega]
    have hne := rat_pow_ne_zero hden_r k
    rw [rat_div_pow, hsplit]
    have hcancel : (den : Rat) ^ (d - k) * (den : Rat) ^ k *
        ((cs k : Rat) * (((p : Rat) + (w : Rat) * t) ^ k / (den : Rat) ^ k)) =
        (cs k : Rat) * (den : Rat) ^ (d - k) * ((w : Rat) * t + (p : Rat)) ^ k := by
      have h1 : (den : Rat) ^ k * (((p : Rat) + (w : Rat) * t) ^ k / (den : Rat) ^ k) =
          ((p : Rat) + (w : Rat) * t) ^ k := by grind
      rw [show (den : Rat) ^ (d - k) * (den : Rat) ^ k *
        ((cs k : Rat) * (((p : Rat) + (w : Rat) * t) ^ k / (den : Rat) ^ k)) =
        (cs k : Rat) * (den : Rat) ^ (d - k) *
          ((den : Rat) ^ k * (((p : Rat) + (w : Rat) * t) ^ k / (den : Rat) ^ k)) by grind,
        h1, Rat.add_comm]
    rw [hcancel, rat_binomial ((w : Rat) * t) (p : Rat) k, ← sumFin_mul_left]
    exact sumFin_congr fun j _ => by rw [rat_mul_pow]; grind
  rw [hrhs, sumFin_swap, evalPolyInt]
  refine sumFin_congr fun j _ => ?_
  rw [shiftScaleCoeffInt, sumFinInt_cast, ← sumFin_mul_right]
  exact sumFin_congr fun m _ => by
    simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_pow, show j + m - j = m by omega]
    grind

/-! ### Exact Integer Numerators of `errPoly(x) = facctPoly(x) - taylorExpHi(x)` -/

/-- Common denominator `D = 18! * 2^81` for all coefficients of `facctPoly x - taylorExpHi x`. -/
def errDenom : Nat := factNat 18 * 2 ^ 81

/-- Exact integer scaled numerator `qc_i * 2^81` for `i = 0..11`. -/
def facctNum81 : Nat → Int
  | 0  => 4503599627370473 * 2 ^ 29
  | 1  => 4503599627370669 * 2 ^ 28
  | 2  => 6004799503172095 * 2 ^ 26
  | 3  => 1501199875770127 * 2 ^ 26
  | 4  => 4803839599339261 * 2 ^ 22
  | 5  => 6405119493900277 * 2 ^ 19
  | 6  => 7320138044824463 * 2 ^ 16
  | 7  => 915016312012305 * 2 ^ 16
  | 8  => 1626611077615985 * 2 ^ 12
  | 9  => 5206075764658229 * 2 ^ 7
  | 10 => 1866774077491 * 2 ^ 15
  | 11 => 5014073914543399
  | _  => 0

/-- Exact integer coefficients of `errDenom * (facctPoly x - taylorExpHi x)`. -/
def errPolyCoeffs (k : Nat) : Int :=
  if k == 0 then 0
  else if k ≤ 12 then
    let sign : Int := if k % 2 == 0 then 1 else -1
    sign * (facctNum81 (k - 1) * (factNat 18 : Int) -
      ((factNat 18 / factNat k * 2 ^ 81 : Nat) : Int))
  else if k ≤ 18 then
    let sign : Int := if k % 2 == 0 then -1 else 1
    sign * ((factNat 18 / factNat k * 2 ^ 81 : Nat) : Int)
  else 0

private theorem facctPoly_expand (x : Rat) :
    facctPoly x =
      1 - qc0 * x + qc1 * x ^ 2 - qc2 * x ^ 3 + qc3 * x ^ 4 - qc4 * x ^ 5 +
      qc5 * x ^ 6 - qc6 * x ^ 7 + qc7 * x ^ 8 - qc8 * x ^ 9 + qc9 * x ^ 10 -
      qc10 * x ^ 11 + qc11 * x ^ 12 := by
  unfold facctPoly
  simp only [Rat.pow_succ, Rat.pow_zero]
  grind

private theorem errPoly_coeff (k : Nat) (q : Rat) {num den : Nat}
    (hq : q = (num : Rat) / (den : Rat) := by rfl) (hden : 0 < den := by decide)
    (hdiv : errDenom / factNat k * factNat k = errDenom := by decide)
    (heq : (if k % 2 == 0 then 1 else -1 : Int) *
      ((num : Int) * (errDenom : Int) - (den : Int) * ((errDenom / factNat k : Nat) : Int)) =
      (errPolyCoeffs k : Int) * (den : Int) := by decide) :
    (if k % 2 == 0 then 1 else -1 : Rat) * (q - 1 / (factNat k : Rat)) * (errDenom : Rat) =
      (errPolyCoeffs k : Rat) := by
  have : (den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hden)
  have : (factNat k : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (factNat_pos k))
  have : ((errDenom / factNat k : Nat) : Rat) * (factNat k : Rat) = (errDenom : Rat) := by
    rw [← Rat.natCast_mul, hdiv]
  have h0 := congrArg (fun z : Int => (z : Rat)) heq
  rw [hq]
  by_cases h : (k % 2 == 0) = true <;>
    (simp only [h, ↓reduceIte, Bool.false_eq_true, Rat.intCast_mul, Rat.intCast_sub,
      Rat.intCast_natCast, Rat.intCast_neg, Rat.intCast_ofNat] at h0
     simp only [h, ↓reduceIte, Bool.false_eq_true]; grind)

theorem errPoly_eq (x : Rat) :
    facctPoly x - taylorExpHi x = evalPolyInt 18 errPolyCoeffs x / (errDenom : Rat) := by
  have hden : (errDenom : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))
  have hm0 : (errPolyCoeffs 0 : Rat) = 0 := by simp [errPolyCoeffs]
  have hm1  := errPoly_coeff 1  qc0;  have hm2  := errPoly_coeff 2  qc1
  have hm3  := errPoly_coeff 3  qc2;  have hm4  := errPoly_coeff 4  qc3
  have hm5  := errPoly_coeff 5  qc4;  have hm6  := errPoly_coeff 6  qc5
  have hm7  := errPoly_coeff 7  qc6;  have hm8  := errPoly_coeff 8  qc7
  have hm9  := errPoly_coeff 9  qc8;  have hm10 := errPoly_coeff 10 qc9
  have hm11 := errPoly_coeff 11 qc10; have hm12 := errPoly_coeff 12 qc11
  have hm13 := errPoly_coeff 13 (0 / 1); have hm14 := errPoly_coeff 14 (0 / 1)
  have hm15 := errPoly_coeff 15 (0 / 1); have hm16 := errPoly_coeff 16 (0 / 1)
  have hm17 := errPoly_coeff 17 (0 / 1); have hm18 := errPoly_coeff 18 (0 / 1)
  have hmul : (facctPoly x - taylorExpHi x) * (errDenom : Rat) =
      evalPolyInt 18 errPolyCoeffs x := by
    rw [facctPoly_expand]
    simp only [taylorExpHi, taylorSum, evalPolyInt, sumFin, rat_neg_pow]
    rw [hm0, ← hm1, ← hm2, ← hm3, ← hm4, ← hm5, ← hm6, ← hm7, ← hm8, ← hm9,
        ← hm10, ← hm11, ← hm12, ← hm13, ← hm14, ← hm15, ← hm16, ← hm17, ← hm18]
    simp only [Nat.reduceMod, beq_self_eq_true, ↓reduceIte,
      show (1 == 0) = false by decide, Bool.false_eq_true]
    grind
  grind

/-- Check Bernstein bound on `[p/den, (p+w)/den]` by pure `Int`/`Nat` computation. -/
def checkBernsteinInterval (p w den Mnum Mden : Nat) : Bool :=
  let qs := shiftScaleCoeffInt 18 errPolyCoeffs p w den
  let totalDen := errDenom * den ^ 18 * factNat 18
  (List.range 19).all fun i =>
    decide ((bernsteinCoeffInt 18 qs i).natAbs * Mden ≤ Mnum * totalDen)

theorem facctPoly_sub_taylorExpHi_of_check {p w den Mnum Mden : Nat}
    (hden : 0 < den) (hw : 0 < w) (hMden : 0 < Mden)
    (hchk : checkBernsteinInterval p w den Mnum Mden = true)
    {x : Rat} (hlo : (p : Rat) / (den : Rat) ≤ x)
    (hhi : x ≤ ((p : Rat) + (w : Rat)) / (den : Rat)) :
    (facctPoly x - taylorExpHi x).abs ≤ (Mnum : Rat) / (Mden : Rat) := by
  have hd_pos : (0 : Rat) < den := Rat.natCast_pos.mpr hden
  have hw_pos : (0 : Rat) < w := Rat.natCast_pos.mpr hw
  have hd_ne : (den : Rat) ≠ 0 := Rat.ne_of_gt hd_pos
  have hw_ne : (w : Rat) ≠ 0 := Rat.ne_of_gt hw_pos
  let t : Rat := (x * den - p) / w
  have hm1 := Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hd_pos)
  have hm2 := Rat.mul_le_mul_of_nonneg_right hhi (Rat.le_of_lt hd_pos)
  rw [show ((p : Rat) + w) / den * den = p + w by grind] at hm2
  have ht0 : 0 ≤ t := rdiv_nn (by grind) (Rat.le_of_lt hw_pos)
  have ht1 : t ≤ 1 := by
    have := rdiv_le (show x * den - p ≤ w by grind) (Rat.le_of_lt hw_pos); dsimp only [t]; grind
  have hx_eq : (((p : Int) : Rat) + ((w : Int) : Rat) * t) / ((den : Int) : Rat) = x := by
    simp only [Rat.intCast_natCast, t]; grind
  have hev := evalPolyInt_abs_le_of_bernstein 18 (shiftScaleCoeffInt 18 errPolyCoeffs p w den)
    (Mnum * (errDenom * den ^ 18)) Mden hMden (fun i hi => by
      simpa [Nat.mul_assoc] using
        of_decide_eq_true (List.all_eq_true.mp hchk i (List.mem_range.mpr (by omega))))
    ht0 ht1
  rw [evalPolyInt_shiftScale 18 errPolyCoeffs p w den (by omega) t, hx_eq] at hev
  have hd18 : ((den : Int) : Rat) ^ 18 = ((den ^ 18 : Nat) : Rat) := by
    simp only [Rat.intCast_natCast]; exact (Rat.natCast_pow ..).symm
  have hd18_pos : (0 : Rat) < ((den : Int) : Rat) ^ 18 :=
    hd18 ▸ Rat.natCast_pos.mpr (Nat.pow_pos hden)
  have he_pos : (0 : Rat) < errDenom := Rat.natCast_pos.mpr (by decide)
  have hp_pos := Rat.mul_pos he_pos hd18_pos
  rw [rabs_mul_l (Rat.le_of_lt hd18_pos), Rat.natCast_mul, Rat.natCast_mul, ← hd18] at hev
  have := rdiv_le hev (Rat.le_of_lt hp_pos)
  have : ((den : Int) : Rat) ^ 18 ≠ 0 := Rat.ne_of_gt hd18_pos
  have : (errDenom : Rat) ≠ 0 := Rat.ne_of_gt he_pos
  have : (Mden : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hMden)
  rw [errPoly_eq x, rabs_div_pos he_pos]; grind

private theorem facctPoly_err_pow2 {p w den Mnum sh : Nat} {x : Rat}
    (hlo : (p : Rat) / (den : Rat) ≤ x) (hhi : x ≤ ((p : Rat) + (w : Rat)) / (den : Rat))
    (hd : 0 < den := by decide) (hw : 0 < w := by decide)
    (hc : checkBernsteinInterval p w den Mnum (2 ^ sh) = true := by decide) :
    (facctPoly x - taylorExpHi x).abs ≤ (Mnum : Rat) * p2 (-(sh : Int)) := by
  have h := facctPoly_sub_taylorExpHi_of_check hd hw (Nat.two_pow_pos sh) hc hlo hhi
  rwa [p2_neg, ← Rat.div_def]

/-- Polynomial error on `[0, 1/4]`: `|facctPoly x - taylorExpHi x| ≤ 4 * 2^(-53) = 2^(-51)`. -/
theorem facctPoly_err_I1 {x : Rat} (hlo : 0 ≤ x) (hhi : x ≤ 1 / 4) :
    (facctPoly x - taylorExpHi x).abs ≤ (4 : Rat) * (2 : Rat) ^ (-53 : Int) :=
  facctPoly_err_pow2 (p := 0) (w := 1) (den := 4) (Mnum := 4) (sh := 53) (by grind) (by grind)

/-- Polynomial error on `[1/4, 1/2]`: `|facctPoly x - taylorExpHi x| ≤ 3 * 2^(-53)`. -/
theorem facctPoly_err_I2 {x : Rat} (hlo : 1 / 4 ≤ x) (hhi : x ≤ 1 / 2) :
    (facctPoly x - taylorExpHi x).abs ≤ (3 : Rat) * (2 : Rat) ^ (-53 : Int) :=
  facctPoly_err_pow2 (p := 1) (w := 1) (den := 4) (Mnum := 3) (sh := 53) (by grind) (by grind)

/-- Polynomial error on `[1/2, 89/128]`: `|facctPoly x - taylorExpHi x| ≤ 7 * 2^(-54)`. -/
theorem facctPoly_err_I3 {x : Rat} (hlo : 1 / 2 ≤ x) (hhi : x ≤ 89 / 128) :
    (facctPoly x - taylorExpHi x).abs ≤ (7 : Rat) * (2 : Rat) ^ (-54 : Int) :=
  facctPoly_err_pow2 (p := 64) (w := 25) (den := 128) (Mnum := 7) (sh := 54) (by grind) (by grind)

/-- Global polynomial error on `[0, 69315/100000]`: `|facctPoly x - taylorExpHi x| ≤ 2^(-51)`. -/
theorem facctPoly_err_global {x : Rat} (hlo : 0 ≤ x) (hhi : x ≤ 69315 / 100000) :
    (facctPoly x - taylorExpHi x).abs ≤ (2 : Rat) ^ (-51 : Int) := by
  by_cases h1 : x ≤ 1 / 4
  · exact Rat.le_trans (facctPoly_err_I1 hlo h1) (by rat_num)
  · by_cases h2 : x ≤ 1 / 2
    · exact Rat.le_trans (facctPoly_err_I2 (by grind) h2) (by rat_num)
    · exact Rat.le_trans (facctPoly_err_I3 (by grind) (by grind)) (by rat_num)


/-! ## Section 5: Uniform `NondetNormalFloat` Rounding & `Approx` Combinators (`binary64`) -/

abbrev B64 : Format := Float.Model.Format.binary64

private theorem b64_minNormal_eq : minNormal B64 = p2 (-1022) := by
  unfold minNormal emin B64 Float.Model.Format.binary64 Float.Model.Format.exponentBias
  exact congrArg p2 (by decide)

private theorem b64_minNormal_pos : (0 : Rat) < minNormal B64 := p2_pos _

private theorem b64_maxFinite_lt : maxFinite B64 < p2 1024 := by
  unfold maxFinite B64 Float.Model.Format.binary64 emax Float.Model.Format.mantissaBits
    Float.Model.Format.exponentBias
  have h2 : ((2 ^ 53 : Nat) : Rat) * p2 ((2 ^ (11 - 1) - 1 : Nat) - (52 : Int)) = p2 1024 := by
    rw [p2_nat 53, ← p2_add]; exact congrArg p2 (by decide)
  rw [← h2]
  exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by decide)) (p2_pos _)

private theorem bits_neg_exp_mant {f : Format} (a : Bits f) :
    a.neg.exp = a.exp ∧ a.neg.mant = a.mant ∧ a.neg.sign = !a.sign := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have hex {s l : Nat} (hl : s + l < f.numBits) :
      a.neg.raw.extractLsb' s l = a.raw.extractLsb' s l := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Bits.neg, Bits.signMask, BitVec.getLsbD_intMin, hi, show s + i + 1 ≠ f.numBits by omega]
  refine ⟨hex (by omega), hex (by omega), ?_⟩
  simp [Bits.sign, Bits.neg, Bits.signMask, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_intMin,
    show f.numBits - 1 + 1 = f.numBits by omega]

theorem bits_neg_normVal? {f : Format} (a : Bits f) :
    a.neg.normVal? = a.normVal?.map fun
      | .nan => .nan
      | .inf s => .inf (!s)
      | .fin s q => .fin (!s) (-q) := by
  have ⟨he, hm, hs⟩ := bits_neg_exp_mant a
  unfold Bits.normVal?; rw [he, hm, hs]
  split
  · split <;> rfl
  · split
    · split <;> simp
    · cases a.sign <;> simp

theorem inVal_neg_iff {f : Format} {a : Bits f} {s : Bool} {q : Rat} :
    InVal a.neg (.fin s q) ↔ InVal a (.fin (!s) (-q)) := by
  have ⟨_, _, hs⟩ := bits_neg_exp_mant a
  unfold InVal; rw [bits_neg_normVal?, hs]
  cases hn : a.normVal? with
  | none =>
    simp only [Option.map_none]
    constructor
    · rintro ⟨q', hq', hb⟩; obtain ⟨h1, rfl⟩ := Val.fin.inj hq'
      exact ⟨-q, by cases hs' : a.sign <;> simp [h1, hs'],
        by cases hs' : a.sign <;> simp [hs'] at hb ⊢ <;> grind⟩
    · rintro ⟨q', hq', hb⟩; obtain ⟨h1, h2⟩ := Val.fin.inj hq'
      exact ⟨q, by cases hs' : a.sign <;> cases s <;> simp_all,
        by cases hs' : a.sign <;> simp [hs'] at hb ⊢ <;> grind⟩
  | some u =>
    cases u with
    | nan | inf _ => simp
    | fin su qu => cases su <;> cases s <;> simp <;> grind

theorem inVal_neg_elim {f : Format} {a : Bits f} {v : Val} (h : InVal a.neg v) :
    match v with
    | .fin s q => InVal a (.fin (!s) (-q))
    | .inf s => InVal a (.inf (!s))
    | .nan => InVal a .nan := by
  cases v with
  | fin s q => exact inVal_neg_iff.mp h
  | inf s =>
    unfold InVal at h ⊢; rw [bits_neg_normVal?] at h
    cases hn : a.normVal? with
    | none => rw [hn] at h; simp at h
    | some u => rw [hn] at h; cases u <;> simp at h ⊢; cases s <;> simp_all
  | nan =>
    unfold InVal at h ⊢; rw [bits_neg_normVal?] at h
    cases hn : a.normVal? with
    | none => rw [hn] at h; simp at h
    | some u => rw [hn] at h; cases u <;> simp at h ⊢

theorem normalRep_neg {f : Format} {q : Rat} (h : NormalRep f q) : NormalRep f (-q) :=
  let ⟨a, ha⟩ := h; ⟨a.neg, WPTactic.bits_neg_toNormalRat? ha⟩

theorem normalRep_zero_b64 : NormalRep B64 0 := by
  simpa using WPTactic.normalRep_int_zpow B64 0 0 ⟨by decide, by decide⟩ (by decide) (by decide)

theorem normalRep_one_b64 : NormalRep B64 1 :=
  ⟨fOne, by simp [Bits.toNormalRat?, fOne_normVal]⟩

theorem normalRep_dyadic_b64 {e : Int} {m : Nat}
    (he1 : -1022 ≤ e) (he2 : e ≤ 1023)
    (hm1 : 2 ^ 52 ≤ m) (hm2 : m < 2 ^ 53) :
    NormalRep B64 ((m : Rat) * (2 : Rat) ^ (e - 52)) := by
  open Float.Model.UnpackedFloat in
  let eb : Nat := (e + 1023).toNat; let mb : Nat := m - 2 ^ 52
  let b : F64 := ⟨packComponents B64 .positive (.ofNat 11 eb) (.ofNat 52 mb)⟩
  have hmsb : b.sign = false := by
    simp only [b, Bits.sign, packComponents, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    simp [Float.Model.Format.numBits]
    decide
  refine ⟨b, ?_⟩
  simp only [Bits.toNormalRat?, Bits.normVal?, Bits.exp, Bits.mant, b,
    unpackExponent_packComponents, unpackMantissa_packComponents, hmsb,
    BitVec.neg_one_eq_allOnes, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_allOnes, Nat.mod_eq_of_lt (show eb < 2 ^ 11 by omega),
    Nat.mod_eq_of_lt (show mb < 2 ^ 52 by omega),
    show eb ≠ 2 ^ 11 - 1 by omega, show eb ≠ 0 by omega,
    ↓reduceIte, Bool.false_eq_true, Option.some.injEq]
  show ((2 ^ 52 + mb : Nat) : Rat) * (2 : Rat) ^ ((eb : Int) - 1023 - 52) = _
  rw [show 2 ^ 52 + mb = m by omega, show (eb : Int) - 1023 - 52 = e - 52 by omega]

theorem normalRep_pow2_b64 {e : Int} (he1 : -1022 ≤ e) (he2 : e ≤ 1023) :
    NormalRep B64 ((2 : Rat) ^ e) := by
  have h := normalRep_dyadic_b64 he1 he2 (m := 2 ^ 52) (Nat.le_refl _) (by decide)
  rwa [p2_nat 52, ← p2_add, show ((52 : Nat) : Int) + (e - 52) = e by omega] at h

private theorem exists_binade_aux (q : Rat) (e0 : Int) :
    ∀ n : Nat, p2 e0 ≤ q → q < p2 (e0 + n) →
    ∃ e : Int, e0 ≤ e ∧ e < e0 + n ∧ p2 e ≤ q ∧ q < p2 (e + 1)
  | 0, hlo, hhi => by simp at hhi; grind
  | k + 1, hlo, hhi => by
    by_cases hlt : q < p2 (e0 + k)
    · obtain ⟨e, h1, h2, h3, h4⟩ := exists_binade_aux q e0 k hlo hlt
      exact ⟨e, h1, by omega, h3, h4⟩
    · exact ⟨e0 + k, by omega, by omega, by grind,
        by rwa [show e0 + (k : Int) + 1 = e0 + ((k + 1 : Nat) : Int) by omega]⟩

private theorem rounds_b64_pos_binade {q : Rat} {zs : Option Bool} {r : F64}
    (hlo : minNormal B64 ≤ q) (hhi : q ≤ maxFinite B64) (hr : Rounds B64 q zs r) :
    ∃ e : Int, -1022 ≤ e ∧ e ≤ 1023 ∧ p2 e ≤ q ∧ q < p2 (e + 1) ∧
      ∀ v, InVal r v → ∃ rv : Rat, v = .fin r.sign rv ∧ (rv - q).abs ≤ p2 (e - 52) := by
  have hlo' : p2 (-1022) ≤ q := by rwa [b64_minNormal_eq] at hlo
  have hlt : q < p2 ((-1022 : Int) + (2046 : Nat)) := by
    rw [show (-1022 : Int) + ((2046 : Nat) : Int) = 1024 by omega]; have := b64_maxFinite_lt; grind
  obtain ⟨e, he1, he2, hq1, hq2⟩ := exists_binade_aux q (-1022) 2046 hlo' hlt
  have he2' : e ≤ 1023 := by omega
  refine ⟨e, he1, he2', hq1, hq2, ?_⟩
  let step := p2 (e - 52)
  have hsp : 0 < step := p2_pos _
  have hsne : step ≠ 0 := Rat.ne_of_gt hsp
  have h252 : ((2 ^ 52 : Nat) : Rat) * step = p2 e := by
    dsimp only [step]; rw [p2_nat 52, ← p2_add]; congr 1; omega
  have h253 : ((2 ^ 53 : Nat) : Rat) * step = p2 (e + 1) := by
    dsimp only [step]; rw [p2_nat 53, ← p2_add]; congr 1; omega
  let mInt := (q / step).floor
  have hm_le := Rat.floor_le (q / step)
  have hlt_m1 : q / step < ((mInt + 1 : Int) : Rat) := by
    simpa [Rat.intCast_add] using Rat.lt_floor_add_one (q / step)
  have hq_ge : ((2 ^ 52 : Nat) : Rat) ≤ q / step := by
    have := rdiv_le (h252 ▸ hq1) (Rat.le_of_lt hsp); grind
  have hq_lt : q / step < ((2 ^ 53 : Nat) : Rat) := by
    by_cases hlt : q / step < ((2 ^ 53 : Nat) : Rat)
    · exact hlt
    · have h1 := mul_le_r (show ((2 ^ 53 : Nat) : Rat) ≤ q / step by grind) (Rat.le_of_lt hsp)
      rw [h253, show q / step * step = q by grind] at h1; grind
  have hm_ge : ((2 ^ 52 : Nat) : Int) ≤ mInt :=
    Rat.le_floor_iff.mpr (by simpa [Rat.intCast_natCast] using hq_ge)
  have hm_lt : mInt < ((2 ^ 53 : Nat) : Int) :=
    Rat.intCast_lt_intCast.mp (by
      simpa [Rat.intCast_natCast] using (show (mInt : Rat) < ((2 ^ 53 : Nat) : Rat) by grind))
  let m := mInt.toNat
  have hmc : (m : Int) = mInt := by omega
  have hlo_q : (m : Rat) * step ≤ q := by
    have := mul_le_r (by simpa [← hmc] using hm_le) (Rat.le_of_lt hsp); grind
  have hhi_q : q ≤ ((m + 1 : Nat) : Rat) * step := by
    have h1 : q / step ≤ ((m + 1 : Nat) : Rat) := by
      have : (((mInt + 1 : Int) : Rat)) = ((m + 1 : Nat) : Rat) := by
        rw [← hmc, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]; rfl
      grind
    have := mul_le_r h1 (Rat.le_of_lt hsp); grind
  have hrep_lo : NormalRep B64 ((m : Rat) * step) :=
    normalRep_dyadic_b64 he1 he2' (by omega) (by omega)
  by_cases htop : e = 1023 ∧ m = 2 ^ 53 - 1
  · have hmf : maxFinite B64 = (m : Rat) * step := by
      rcases htop with ⟨rfl, hm_eq⟩; rw [hm_eq]
      unfold maxFinite B64 Float.Model.Format.binary64 emax Float.Model.Format.mantissaBits
        Float.Model.Format.exponentBias
      dsimp only [step]; congr 1
    have hex := Rounds.exact_normal
      (show NormalRep B64 q from (show q = (m : Rat) * step by grind) ▸ hrep_lo) hr
    intro v hv; rw [(inVal_of_toNormalRat? hex).mp hv]
    exact ⟨q, rfl, by simp [Rat.sub_self]; exact Rat.le_of_lt hsp⟩
  · have hrep_hi : NormalRep B64 (((m + 1 : Nat) : Rat) * step) := by
      by_cases hm_eq : m + 1 < 2 ^ 53
      · exact normalRep_dyadic_b64 he1 he2' (by omega) hm_eq
      · rw [show m + 1 = 2 ^ 53 by omega, h253]; exact normalRep_pow2_b64 (by omega) (by omega)
    intro v hv
    obtain ⟨rv, hrv, h1, h2⟩ := Rounds.mem_Icc hrep_lo hrep_hi hlo_q hhi_q hr v hv
    have : ((m + 1 : Nat) : Rat) * step - (m : Rat) * step = step := by rw [Rat.natCast_add]; grind
    exact ⟨rv, hrv, by grind [Rat.abs]⟩

private theorem rounds_neg {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : Rounds f q zs r) : Rounds f (-q) (zs.map (!·)) r.neg := by
  have ⟨_, _, hs⟩ := bits_neg_exp_mant r
  have hsign : ∀ {s : Bool}, SignOk q zs s → SignOk (-q) (zs.map (!·)) (!s) := by
    intro s ⟨a, b, c⟩
    refine ⟨fun h => by simp [b (by grind)], fun h => by simp [a (by grind)], fun h z hz => ?_⟩
    cases zs with
    | none => simp at hz
    | some z0 => simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hz
                 subst hz; simp [c (by grind) z0 (by simp)]
  unfold Rounds at hr ⊢; rw [bits_neg_normVal?, hs]
  cases hn : r.normVal? <;> rw [hn] at hr
  · cases h : r.sign <;> simp [h] at hr ⊢ <;> grind
  · rename_i u; cases u with
    | nan => exact hr
    | inf _ => exact ⟨hsign hr.1, by grind [hr.2]⟩
    | fin _ _ =>
      refine ⟨hsign hr.1, fun y hy => ?_⟩
      have ⟨b1, b2⟩ := hr.2 (-y) (normalRep_neg hy)
      exact ⟨fun h => by have := b2 (by grind); grind, fun h => by have := b1 (by grind); grind⟩

private theorem rounds_b64_abs_binade {q : Rat} {zs : Option Bool} {r : F64}
    (hlo : minNormal B64 ≤ q.abs) (hhi : q.abs ≤ maxFinite B64) (hr : Rounds B64 q zs r) :
    ∃ e : Int, -1022 ≤ e ∧ e ≤ 1023 ∧ (2 : Rat) ^ e ≤ q.abs ∧ q.abs < (2 : Rat) ^ (e + 1) ∧
      ∀ v, InVal r v → ∃ rv : Rat, v = .fin r.sign rv ∧ (rv - q).abs ≤ (2 : Rat) ^ (e - 52) := by
  by_cases hpos : 0 ≤ q
  · have hq : q.abs = q := Rat.abs_of_nonneg hpos
    simpa [hq] using rounds_b64_pos_binade (hq ▸ hlo) (hq ▸ hhi) hr
  · have hq : q.abs = -q := by rw [← Rat.abs_neg, Rat.abs_of_nonneg (by grind)]
    obtain ⟨e, he1, he2, h1, h2, hrr⟩ := rounds_b64_pos_binade (hq ▸ hlo) (hq ▸ hhi) (rounds_neg hr)
    refine ⟨e, he1, he2, hq.symm ▸ h1, hq.symm ▸ h2, fun v hv => ?_⟩
    have hfin : ∃ s rv, v = .fin s rv := by
      unfold InVal at hv; cases hn : r.normVal? <;> rw [hn] at hv
      · obtain ⟨rv, rfl, _⟩ := hv; exact ⟨_, rv, rfl⟩
      · subst hv; unfold Rounds at hr; rw [hn] at hr
        cases v with
        | nan => exact hr.elim
        | inf _ => grind [Rat.abs, hr.2]
        | fin s rv => exact ⟨s, rv, rfl⟩
    obtain ⟨s, rv, rfl⟩ := hfin
    obtain ⟨rv', hrv', herr⟩ := hrr (.fin (!s) (-rv)) (inVal_neg_iff.mpr (by simpa using hv))
    obtain ⟨h1', hrv_eq⟩ := Val.fin.inj hrv'
    have ⟨_, _, hs⟩ := bits_neg_exp_mant r
    have hsr : s = r.sign := by
      rw [hs] at h1'; revert h1'; generalize r.sign = b; cases s <;> cases b <;> decide
    subst hrv_eq
    exact ⟨rv, by rw [hsr], by rwa [show -rv - -q = -(rv - q) by grind, Rat.abs_neg] at herr⟩

/-- Uniform relative+subnormal error bound for `NondetNormalFloat` (`binary64`). -/
theorem rounds_b64_err_rel {q : Rat} {zs : Option Bool} {r : F64}
    (hq : q.abs ≤ maxFinite B64) (hr : Rounds B64 q zs r) :
    ∀ v, InVal r v → ∃ rv : Rat, v = .fin r.sign rv ∧
      (rv - q).abs ≤ (2 : Rat) ^ (-52 : Int) * q.abs + minNormal B64 := by
  by_cases hsub : q.abs < minNormal B64
  · intro v hv; obtain ⟨rv, hrv, herr⟩ := Rounds.subnormal_width hsub hr v hv
    have := Rat.mul_nonneg (Rat.le_of_lt (p2_pos (-52))) (show 0 ≤ q.abs by grind [Rat.abs])
    exact ⟨rv, hrv, by grind⟩
  · obtain ⟨e, _, _, hq1, _, hrr⟩ := rounds_b64_abs_binade (by grind) hq hr
    intro v hv; obtain ⟨rv, hrv, herr⟩ := hrr v hv
    have hstep : p2 (e - 52) = p2 (-52) * p2 e := by rw [← p2_add]; congr 1; omega
    have := mul_le_l hq1 (Rat.le_of_lt (p2_pos (-52)))
    have := b64_minNormal_pos
    exact ⟨rv, hrv, by grind⟩

/-- Binade-cap error bound for `binary64`: `|q| ≤ 2^k` → error `≤ 2^(k-53)`. -/
theorem rounds_b64_err_pow {q : Rat} {zs : Option Bool} {r : F64} {k : Int}
    (hk1 : -969 ≤ k) (hk2 : k ≤ 1023)
    (hq : q.abs ≤ (2 : Rat) ^ k) (hr : Rounds B64 q zs r) :
    ∀ v, InVal r v → ∃ rv : Rat, v = .fin r.sign rv ∧
      (rv - q).abs ≤ (2 : Rat) ^ (k - 53) := by
  have hpow_ge_mn : minNormal B64 ≤ p2 (k - 53) := by
    rw [b64_minNormal_eq]; exact p2_mono (by omega)
  have hpow_le_mf : p2 k ≤ maxFinite B64 := by
    have h := (NormalRep.bounds (normalRep_pow2_b64 (by omega) hk2)).2
    rwa [Rat.abs_of_nonneg (Rat.le_of_lt (p2_pos k))] at h
  by_cases hsub : q.abs < minNormal B64
  · intro v hv; obtain ⟨rv, hrv, herr⟩ := Rounds.subnormal_width hsub hr v hv
    exact ⟨rv, hrv, Rat.le_trans herr hpow_ge_mn⟩
  · by_cases heq : q.abs = p2 k
    · have hrep : NormalRep B64 q := by
        by_cases h0 : 0 ≤ q
        · rw [Rat.abs_of_nonneg h0] at heq; exact heq ▸ normalRep_pow2_b64 (by omega) hk2
        · have h1 := normalRep_neg (normalRep_pow2_b64 (e := k) (by omega) hk2)
          have : -q = (2 : Rat) ^ k := by
            rw [← Rat.abs_neg, Rat.abs_of_nonneg (by grind)] at heq; exact heq
          rwa [← this, Rat.neg_neg] at h1
      intro v hv; rw [(inVal_of_toNormalRat? (Rounds.exact_normal hrep hr)).mp hv]
      exact ⟨q, rfl, by simp [Rat.sub_self]; exact Rat.le_of_lt (p2_pos _)⟩
    · obtain ⟨e, _, _, hq1, _, hrr⟩ :=
        rounds_b64_abs_binade (by grind) (Rat.le_trans hq hpow_le_mf) hr
      have he_le : e ≤ k - 1 := by
        by_cases h : e ≤ k - 1; · exact h
        · have := Rat.le_trans (p2_mono (show k ≤ e by omega)) hq1; grind
      intro v hv; obtain ⟨rv, hrv, herr⟩ := hrr v hv
      exact ⟨rv, hrv, Rat.le_trans herr (p2_mono (by omega))⟩

/-- Exactness of multiplying a normal `binary64` in `[-2, 2]` by `2^63`. -/
theorem normalRep_mul_ptwo63 {a : F64} {s : Bool} {qa : Rat}
    (ha : a.normVal? = some (.fin s qa)) (hq : qa.abs ≤ 2) :
    NormalRep B64 (qa * (2 : Rat) ^ (63 : Int)) := by
  by_cases h0 : qa = 0
  · rw [h0, Rat.zero_mul]; exact normalRep_zero_b64
  · unfold Bits.normVal? at ha
    split at ha
    · split at ha <;> cases ha
    · split at ha
      · split at ha
        · simp only [Option.some.injEq, Val.fin.injEq] at ha; exact (h0 ha.2.symm).elim
        · cases ha
      · rename_i he1 he0
        obtain ⟨rfl, rfl⟩ := Val.fin.inj (Option.some.inj ha)
        let m := 2 ^ 52 + a.mant.toNat
        let val := (m : Rat) * p2 ((a.exp.toNat : Int) - 1023 - 52)
        have hm1 : 2 ^ 52 ≤ m := Nat.le_add_right _ _
        have hm2 : m < 2 ^ 53 := by have : a.mant.toNat < 2 ^ 52 := a.mant.isLt; omega
        have he_ge1 : 1 ≤ a.exp.toNat := by
          have : a.exp.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using he0
          omega
        have hpos : 0 ≤ val := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (p2_pos _))
        have hmag_le2 : val ≤ 2 := by
          change (if a.sign = true then -val else val).abs ≤ 2 at hq
          cases hs : a.sign <;> simp [hs, Rat.abs_of_nonneg hpos] at hq <;> exact hq
        have he_le1024 : a.exp.toNat ≤ 1024 := by
          by_cases h : a.exp.toNat ≤ 1024; · exact h
          · have h4 : (4 : Rat) = ((2 ^ 52 : Nat) : Rat) * p2 (-50) := by
              rw [p2_nat 52, ← p2_add]; rfl
            have := Rat.le_trans
              (mul_le_r (Rat.natCast_le_natCast.mpr hm1) (Rat.le_of_lt (p2_pos (-50))))
              (mul_le_l (p2_mono (show (-50 : Int) ≤ (a.exp.toNat : Int) - 1023 - 52 by omega))
                Rat.natCast_nonneg)
            grind
        have hrep : NormalRep B64 (val * p2 63) := by
          dsimp only [val]
          rw [Rat.mul_assoc, ← p2_add,
            show ((a.exp.toNat : Int) - 1023 - 52) + 63 = ((a.exp.toNat : Int) - 1023 + 63) - 52
              by omega]
          exact normalRep_dyadic_b64 (by omega) (by omega) hm1 hm2
        change NormalRep B64 ((if a.sign = true then -val else val) * p2 63)
        cases a.sign
        · simpa using hrep
        · simpa [Rat.neg_mul] using normalRep_neg hrep

/-! ### High-Level `Approx` Predicate & CPS Step Combinators -/

/-- `Approx a q e` states that every value denoted by `a` under `InVal` is finite and lies within
`e` of `q`. Simultaneously tracks normals and subnormals (zero FTZ/DAZ case splits). -/
def Approx (a : F64) (q e : Rat) : Prop :=
  ∀ v, InVal a v → ∃ qa : Rat, v = .fin a.sign qa ∧ (qa - q).abs ≤ e

private theorem normVal?_sign {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (ha : a.normVal? = some (.fin s q)) : a.sign = s := by
  have := Bits.toNormalRat?_eq_some_iff.mp
    (show a.toNormalRat? = some q by simp [Bits.toNormalRat?, ha])
  rw [ha] at this; cases this; rfl

theorem approx_of_normVal {a : F64} {s : Bool} {q : Rat}
    (ha : a.normVal? = some (.fin s q)) : Approx a q 0 := fun v hv => by
  rw [(WPTactic.Normal.inVal_iff_of_normVal? ha).mp hv]
  exact ⟨q, by rw [normVal?_sign ha], by simp [Rat.sub_self]⟩

theorem approx_of_inVal {a : F64} {s : Bool} {q : Rat}
    (ha : InVal a (.fin s q)) : Approx a q (minNormal B64) := fun v hv => by
  unfold InVal at ha hv
  cases hn : a.normVal? with
  | none =>
    rw [hn] at ha hv
    obtain ⟨q1, hq1, hb1⟩ := ha; obtain ⟨q2, hq2, hb2⟩ := hv
    cases hq1
    exact ⟨q2, hq2, by cases hs : a.sign <;> simp [hs] at hb1 hb2 <;> grind [Rat.abs]⟩
  | some u =>
    rw [hn] at ha hv; subst ha; subst hv
    exact ⟨q, by rw [normVal?_sign hn],
      by simp [Rat.sub_self]; exact Rat.le_of_lt b64_minNormal_pos⟩

theorem approx_neg {a : F64} {q e : Rat} (ha : Approx a q e) : Approx a.neg (-q) e := fun v hv => by
  have h1 := inVal_neg_elim hv
  cases v with
  | fin s qa =>
    obtain ⟨qa', hqa', herr⟩ := ha (.fin (!s) (-qa)) h1
    obtain ⟨h2, rfl⟩ := Val.fin.inj hqa'
    have ⟨_, _, hs⟩ := bits_neg_exp_mant a
    have hsr : s = a.neg.sign := by
      rw [hs]; revert h2; generalize a.sign = b; cases s <;> cases b <;> decide
    exact ⟨qa, by rw [hsr], by rwa [show -qa - q = -(qa - -q) by grind, Rat.abs_neg] at herr⟩
  | inf _ | nan => obtain ⟨_, h, _⟩ := ha _ h1; cases h

theorem approx_weaken {a : F64} {q e1 e2 : Rat} (ha : Approx a q e1) (hle : e1 ≤ e2) :
    Approx a q e2 := fun v hv =>
  let ⟨qa, h1, h2⟩ := ha v hv; ⟨qa, h1, Rat.le_trans h2 hle⟩

private theorem rat_mul_err {xa xb qa qb ea eb : Rat}
    (hxa : (xa - qa).abs ≤ ea) (hxb : (xb - qb).abs ≤ eb) :
    (xa * xb - qa * qb).abs ≤ qa.abs * eb + qb.abs * ea + ea * eb := by
  rw [show xa * xb - qa * qb = qa * (xb - qb) + qb * (xa - qa) + (xa - qa) * (xb - qb) by grind]
  have t1 : (qa * (xb - qb)).abs ≤ qa.abs * eb :=
    rat_abs_mul .. ▸ mul_le_l hxb (by grind [Rat.abs])
  have t2 : (qb * (xa - qa)).abs ≤ qb.abs * ea :=
    rat_abs_mul .. ▸ mul_le_l hxa (by grind [Rat.abs])
  have t3 : ((xa - qa) * (xb - qb)).abs ≤ ea * eb :=
    rat_abs_mul .. ▸ Rat.le_trans (mul_le_r hxa (by grind [Rat.abs]))
      (mul_le_l hxb (by grind [Rat.abs]))
  grind [Rat.abs]

private theorem approx_of_rounds_rel {x q ep B e' : Rat} {zs : Option Bool} {r : F64}
    (hprop : (x - q).abs ≤ ep) (hB : ep + q.abs ≤ B) (hB_mf : B ≤ maxFinite B64)
    (he' : ep + p2 (-52) * B + minNormal B64 ≤ e') (hr : Rounds B64 x zs r) :
    Approx r q e' := fun vr hvr => by
  have hxB : x.abs ≤ B := by grind [Rat.abs]
  obtain ⟨xr, hxr, herr⟩ := rounds_b64_err_rel (Rat.le_trans hxB hB_mf) hr vr hvr
  have := mul_le_l hxB (Rat.le_of_lt (p2_pos (-52)))
  exact ⟨xr, hxr, by grind [Rat.abs]⟩

private theorem approx_of_rounds_pow {x q ep e' : Rat} {k_exp : Int} {zs : Option Bool} {r : F64}
    (hprop : (x - q).abs ≤ ep) (hk1 : -969 ≤ k_exp) (hk2 : k_exp ≤ 1023)
    (hpow : ep + q.abs ≤ (2 : Rat) ^ k_exp) (he' : ep + (2 : Rat) ^ (k_exp - 53) ≤ e')
    (hr : Rounds B64 x zs r) : Approx r q e' := fun vr hvr => by
  obtain ⟨xr, hxr, herr⟩ := rounds_b64_err_pow hk1 hk2 (by grind [Rat.abs]) hr vr hvr
  exact ⟨xr, hxr, by grind [Rat.abs]⟩

theorem mul_approx_rel {a b : F64} {qa qb ea eb B e' : Rat} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb)
    (hB : qa.abs * eb + qb.abs * ea + ea * eb + (qa * qb).abs ≤ B)
    (hB_mf : B ≤ maxFinite B64)
    (he' : qa.abs * eb + qb.abs * ea + ea * eb + (2 : Rat) ^ (-52 : Int) * B + minNormal B64 ≤ e')
    (k : ∀ r, Approx r (qa * qb) e' → Q r) : mul a b Q := fun va vb hva hvb => by
  obtain ⟨xa, rfl, hxa⟩ := ha va hva; obtain ⟨xb, rfl, hxb⟩ := hb vb hvb
  exact fun r hr => k r (approx_of_rounds_rel (rat_mul_err hxa hxb) hB hB_mf he' hr)

theorem mul_approx_pow {a b : F64} {qa qb ea eb e' : Rat} {k_exp : Int} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb)
    (hk1 : -969 ≤ k_exp) (hk2 : k_exp ≤ 1023)
    (hpow : qa.abs * eb + qb.abs * ea + ea * eb + (qa * qb).abs ≤ (2 : Rat) ^ k_exp)
    (he' : qa.abs * eb + qb.abs * ea + ea * eb + (2 : Rat) ^ (k_exp - 53) ≤ e')
    (k : ∀ r, Approx r (qa * qb) e' → Q r) : mul a b Q := fun va vb hva hvb => by
  obtain ⟨xa, rfl, hxa⟩ := ha va hva; obtain ⟨xb, rfl, hxb⟩ := hb vb hvb
  exact fun r hr => k r (approx_of_rounds_pow (rat_mul_err hxa hxb) hk1 hk2 hpow he' hr)

theorem add_approx_rel {a b : F64} {qa qb ea eb B e' : Rat} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb)
    (hB : (qa + qb).abs + ea + eb ≤ B) (hB_mf : B ≤ maxFinite B64)
    (he' : ea + eb + (2 : Rat) ^ (-52 : Int) * B + minNormal B64 ≤ e')
    (k : ∀ r, Approx r (qa + qb) e' → Q r) : add a b Q := fun va vb hva hvb => by
  obtain ⟨xa, rfl, hxa⟩ := ha va hva; obtain ⟨xb, rfl, hxb⟩ := hb vb hvb
  exact fun r hr =>
    k r (approx_of_rounds_rel (ep := ea + eb) (by grind [Rat.abs]) (by grind) hB_mf he' hr)

theorem add_approx_pow {a b : F64} {qa qb ea eb e' : Rat} {k_exp : Int} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb)
    (hk1 : -969 ≤ k_exp) (hk2 : k_exp ≤ 1023)
    (hpow : (qa + qb).abs + ea + eb ≤ (2 : Rat) ^ k_exp)
    (he' : ea + eb + (2 : Rat) ^ (k_exp - 53) ≤ e')
    (k : ∀ r, Approx r (qa + qb) e' → Q r) : add a b Q := fun va vb hva hvb => by
  obtain ⟨xa, rfl, hxa⟩ := ha va hva; obtain ⟨xb, rfl, hxb⟩ := hb vb hvb
  exact fun r hr =>
    k r (approx_of_rounds_pow (ep := ea + eb) (by grind [Rat.abs]) hk1 hk2 (by grind) he' hr)

theorem sub_approx_rel {a b : F64} {qa qb ea eb B e' : Rat} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb)
    (hB : (qa - qb).abs + ea + eb ≤ B) (hB_mf : B ≤ maxFinite B64)
    (he' : ea + eb + (2 : Rat) ^ (-52 : Int) * B + minNormal B64 ≤ e')
    (k : ∀ r, Approx r (qa - qb) e' → Q r) : sub a b Q :=
  add_approx_rel ha (approx_neg hb) (by simpa [Rat.sub_eq_add_neg] using hB) hB_mf he'
    fun r hr => k r (by simpa [Rat.sub_eq_add_neg] using hr)

theorem sub_approx_pow {a b : F64} {qa qb ea eb e' : Rat} {k_exp : Int} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb)
    (hk1 : -969 ≤ k_exp) (hk2 : k_exp ≤ 1023)
    (hpow : (qa - qb).abs + ea + eb ≤ (2 : Rat) ^ k_exp)
    (he' : ea + eb + (2 : Rat) ^ (k_exp - 53) ≤ e')
    (k : ∀ r, Approx r (qa - qb) e' → Q r) : sub a b Q :=
  add_approx_pow ha (approx_neg hb) hk1 hk2 (by simpa [Rat.sub_eq_add_neg] using hpow) he'
    fun r hr => k r (by simpa [Rat.sub_eq_add_neg] using hr)

theorem fma_approx_rel {a b c : F64} {qa qb qc ea eb ec B e' : Rat} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb) (hc : Approx c qc ec)
    (hB : qa.abs * eb + qb.abs * ea + ea * eb + ec + (qa * qb + qc).abs ≤ B)
    (hB_mf : B ≤ maxFinite B64)
    (he' : qa.abs * eb + qb.abs * ea + ea * eb + ec +
      (2 : Rat) ^ (-52 : Int) * B + minNormal B64 ≤ e')
    (k : ∀ r, Approx r (qa * qb + qc) e' → Q r) : fma a b c Q := fun va vb vc hva hvb hvc => by
  obtain ⟨xa, rfl, hxa⟩ := ha va hva; obtain ⟨xb, rfl, hxb⟩ := hb vb hvb
  obtain ⟨xc, rfl, hxc⟩ := hc vc hvc
  have hm := rat_mul_err hxa hxb
  exact fun r hr => k r (approx_of_rounds_rel (by grind [Rat.abs]) hB hB_mf he' hr)

theorem fma_approx_pow {a b c : F64} {qa qb qc ea eb ec e' : Rat} {k_exp : Int} {Q : F64 → Prop}
    (ha : Approx a qa ea) (hb : Approx b qb eb) (hc : Approx c qc ec)
    (hk1 : -969 ≤ k_exp) (hk2 : k_exp ≤ 1023)
    (hpow : qa.abs * eb + qb.abs * ea + ea * eb + ec + (qa * qb + qc).abs ≤ (2 : Rat) ^ k_exp)
    (he' : qa.abs * eb + qb.abs * ea + ea * eb + ec + (2 : Rat) ^ (k_exp - 53) ≤ e')
    (k : ∀ r, Approx r (qa * qb + qc) e' → Q r) : fma a b c Q := fun va vb vc hva hvb hvc => by
  obtain ⟨xa, rfl, hxa⟩ := ha va hva; obtain ⟨xb, rfl, hxb⟩ := hb vb hvb
  obtain ⟨xc, rfl, hxc⟩ := hc vc hvc
  have hm := rat_mul_err hxa hxb
  exact fun r hr => k r (approx_of_rounds_pow (by grind [Rat.abs]) hk1 hk2 hpow he' hr)

private theorem finish_p63_core {yc : F64} {qyc eyc : Rat} {Q : BitVec 64 → Prop}
    (hyc : ∀ vyc, InVal yc vyc → ∃ xyc, vyc = .fin yc.sign xyc ∧
      -(p2 (-1021)) ≤ xyc ∧ xyc < 1 ∧ (xyc - qyc).abs ≤ eyc)
    (k : ∀ r : BitVec 64, r.toNat < 2 ^ 63 →
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - qyc).abs ≤ eyc + p2 (-63) + p2 (-950) → Q r) :
    mul yc fPtwo63 fun z => toIntTrunc true 64 z Q := by
  let p63 : Rat := ((2 ^ 63 : Nat) : Rat)
  have h263 : p2 63 = p63 := (p2_nat 63).symm
  have hp63 : 0 < p63 := Rat.natCast_pos.mpr (by decide)
  have hp63_ne : p63 ≠ 0 := Rat.ne_of_gt hp63
  have hlo263 : p2 (-1021) * p63 < 1 := by
    rw [← h263, ← p2_add]
    have := p2_mono (a := -1021 + 63) (b := -1) (by omega)
    have : p2 (-1) < 1 := by rat_num
    grind
  intro vyc vp hvyc hvp
  rw [(WPTactic.Normal.inVal_iff_of_normVal? fPtwo63_normVal).mp hvp]
  obtain ⟨xyc, rfl, hxyc_lo, hxyc_hi, hxyc_err⟩ := hyc vyc hvyc
  have hxyc_abs2 : xyc.abs ≤ 2 := by
    have := p2_mono (a := -1021) (b := 0) (by omega); grind [Rat.abs]
  intro z hz
  have hz_bound : ∀ vz, InVal z vz → ∃ qz : Rat, vz = .fin z.sign qz ∧
      -1 < qz ∧ qz < p63 ∧ (qz - xyc * p63).abs ≤ p2 (-950) * p63 := by
    cases hyn : yc.normVal? with
    | some u =>
      have hu : u = .fin yc.sign xyc := ((WPTactic.Normal.inVal_iff_of_normVal? hyn).mp hvyc).symm
      subst hu
      have hex := Rounds.exact_normal (normalRep_mul_ptwo63 hyn hxyc_abs2) hz
      intro vz hvz; rw [(inVal_of_toNormalRat? hex).mp hvz]
      refine ⟨xyc * p2 63, rfl, ?_, ?_, ?_⟩
      · rw [h263]; have := mul_le_r hxyc_lo (Rat.le_of_lt hp63); grind
      · rw [h263]; simpa using Rat.mul_lt_mul_of_pos_right hxyc_hi hp63
      · rw [h263, Rat.sub_self, show (0 : Rat).abs = 0 by decide]
        exact Rat.mul_nonneg (Rat.le_of_lt (p2_pos _)) (Rat.le_of_lt hp63)
    | none =>
      have hsub : xyc.abs < minNormal B64 := by
        unfold InVal at hvyc; rw [hyn] at hvyc
        obtain ⟨q', hq', hb⟩ := hvyc; cases hq'
        cases hs : yc.sign <;> simp [hs] at hb <;> grind [Rat.abs]
      have hprod : (xyc * p2 63).abs ≤ p2 (-959) := by
        rw [rabs_mul_r (Rat.le_of_lt (p2_pos _))]
        have h1 := mul_le_r (Rat.le_of_lt hsub) (Rat.le_of_lt (p2_pos 63))
        rwa [b64_minNormal_eq, ← p2_add] at h1
      intro vz hvz
      obtain ⟨qz, rfl, herr⟩ := rounds_b64_err_pow (k := -959) (by omega) (by omega) hprod hz vz hvz
      have := p2_mono (a := -959) (b := -2) (by omega)
      have := p2_mono (a := -959 - 53) (b := -2) (by omega)
      have : p2 (-2) = 1 / 4 := by rat_num
      have : (1 : Rat) < p63 := Rat.natCast_lt_natCast.mpr (by decide)
      have hle : p2 (-959 - 53) ≤ p2 (-950) * p63 := by
        rw [← h263, ← p2_add]; exact p2_mono (by omega)
      exact ⟨qz, rfl, by grind [Rat.abs], by grind [Rat.abs], h263 ▸ Rat.le_trans herr hle⟩
  intro vz hvz
  obtain ⟨qz, rfl, hqz_lo, hqz_hi, hqz_err⟩ := hz_bound vz hvz
  intro t ht; rw [IntRnd.trunc] at ht; subst ht
  have htr : 0 ≤ ratTrunc qz ∧ ratTrunc qz < (2 ^ 63 : Int) ∧
      ((ratTrunc qz : Rat) - qz).abs ≤ 1 := by
    unfold ratTrunc; split
    · rename_i h0
      have := Rat.floor_le qz; have := Rat.lt_floor_add_one qz
      exact ⟨Rat.le_floor_iff.mpr (by simpa using h0),
        Rat.intCast_lt_intCast.mp (show (qz.floor : Rat) < (((2 ^ 63 : Nat) : Int) : Rat) by
          change _ < p63; grind), by grind [Rat.abs]⟩
    · have : qz.ceil ≤ 0 := Rat.ceil_le_iff.mpr (by grind)
      have : (-1 : Int) < qz.ceil := Rat.lt_ceil_iff.mpr (by simpa using hqz_lo)
      rw [show qz.ceil = 0 by omega]; exact ⟨by omega, by decide, by grind [Rat.abs]⟩
  have hin : InRange true 64 (ratTrunc qz) := by
    unfold InRange; simp only [↓reduceIte, ne_eq, Nat.reduceEqDiff, not_false_eq_true, true_and]
    exact ⟨by omega, htr.2.1⟩
  simp only [hin, ↓reduceIte]
  let bv := BitVec.ofInt 64 (ratTrunc qz)
  have htoNat : bv.toNat = (ratTrunc qz).toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt htr.1
      (by have : (2 ^ 63 : Int) < ((2 ^ 64 : Nat) : Int) := (by decide); omega)]
  have hcast : (bv.toNat : Rat) = (ratTrunc qz : Rat) := by
    rw [htoNat, ← Rat.intCast_natCast, show ((ratTrunc qz).toNat : Int) = ratTrunc qz by omega]
  apply k bv (by rw [htoNat]; omega)
  have hdiv1 : ((bv.toNat : Rat) / p63 - qz / p63).abs ≤ p2 (-63) := by
    rw [show (bv.toNat : Rat) / p63 - qz / p63 = ((bv.toNat : Rat) - qz) / p63 by grind,
      rabs_div_pos hp63, show (-63 : Int) = -((63 : Nat) : Int) from rfl, p2_neg 63, hcast]
    have := rdiv_le htr.2.2 (Rat.le_of_lt hp63)
    rwa [show (1 : Rat) / p63 = p63⁻¹ by rw [Rat.div_def, Rat.one_mul]] at this
  have hdiv2 : (qz / p63 - xyc).abs ≤ p2 (-950) := by
    rw [show qz / p63 - xyc = (qz - xyc * p63) / p63 by grind, rabs_div_pos hp63]
    have := rdiv_le hqz_err (Rat.le_of_lt hp63); grind
  grind [Rat.abs]

/-- Final `y * 2^63` and `toIntTrunc true 64 z` step. -/
theorem finish_p63_step {yc : F64} {qyc eyc : Rat} {Q : BitVec 64 → Prop}
    (hyc : Approx yc qyc eyc)
    (hlo : -(minNormal B64) ≤ qyc - eyc)
    (hhi : qyc + eyc ≤ 1 - (2 : Rat) ^ (-50 : Int))
    (k : ∀ r : BitVec 64,
      r.toNat < 2 ^ 63 →
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - qyc).abs ≤
        eyc + (2 : Rat) ^ (-63 : Int) + (2 : Rat) ^ (-950 : Int) →
      Q r) :
    mul yc fPtwo63 fun z => toIntTrunc true 64 z Q :=
  finish_p63_core (fun vyc hvyc => by
    obtain ⟨xyc, rfl, hxyc⟩ := hyc vyc hvyc
    have : minNormal B64 ≤ p2 (-1021) := by rw [b64_minNormal_eq]; exact p2_mono (by omega)
    have := p2_pos (-50)
    exact ⟨xyc, rfl, by grind [Rat.abs], by grind [Rat.abs], hxyc⟩) k

/-! ## Section 6: End-to-End Proofs for Scalar Horner and AVX2+FMA `fpr_expm_p63` -/

private theorem minNormal_le_p2 {e : Int} (he : -1022 ≤ e) : minNormal B64 ≤ p2 e :=
  b64_minNormal_eq ▸ p2_mono he

private theorem normalRep_one_sub_2m53 : NormalRep B64 (1 - p2 (-53)) := by
  have h := normalRep_dyadic_b64 (e := -1) (m := 2 ^ 53 - 1)
    (by omega) (by omega) (by decide) (by decide)
  rwa [show ((2 ^ 53 - 1 : Nat) : Rat) * p2 ((-1 : Int) - 52) = 1 - p2 (-53) by rat_num] at h

/-- Combined `mul y ccs`, `mul yc fPtwo63`, and `toIntTrunc true 64 z` tail step. -/
theorem mul_ccs_finish_p63_step {y ccs : F64} {qy ey qccs : Rat} {sc : Bool} {Q : BitVec 64 → Prop}
    (hy : Approx y qy ey)
    (hqy_lo : ey ≤ qy)
    (hqy_hi : qy ≤ 1)
    (hey_le : ey ≤ (6 : Rat) * (2 : Rat) ^ (-52 : Int))
    (hccs : InVal ccs (.fin sc qccs))
    (hccs_lo : 0 ≤ qccs)
    (hccs_hi : qccs ≤ 1 - (2 : Rat) ^ (-49 : Int))
    (k : ∀ r : BitVec 64,
      r.toNat < 2 ^ 63 →
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - qy * qccs).abs ≤
        ey + (2 : Rat) ^ (-53 : Int) + (2 : Rat) ^ (-63 : Int) + (2 : Rat) ^ (-949 : Int) →
      Q r) :
    mul y ccs fun yc => mul yc fPtwo63 fun z => toIntTrunc true 64 z Q := by
  have hmn100 : minNormal B64 ≤ p2 (-100) := minNormal_le_p2 (by omega)
  have hmn_pos := b64_minNormal_pos
  have h2m (e : Int) : (2 : Rat) * p2 e = p2 (e + 1) := by
    have h := (p2_add 1 e).symm
    rwa [show p2 1 = 2 from rfl, show (1 : Int) + e = e + 1 by omega] at h
  have h2m1021 : (2 : Rat) * minNormal B64 = p2 (-1021) := by rw [b64_minNormal_eq, h2m]; rfl
  have h2m950 : (2 : Rat) * p2 (-950) = p2 (-949) := h2m (-950)
  have h1021_950 : p2 (-1021) ≤ p2 (-950) := p2_mono (by omega)
  have hrep_lo : NormalRep B64 (-(p2 (-1021))) :=
    normalRep_neg (normalRep_pow2_b64 (by omega) (by omega))
  intro vy vc hvy hvc
  obtain ⟨xy, rfl, hxy⟩ := hy vy hvy
  obtain ⟨xc, rfl, hxc⟩ := approx_of_inVal hccs vc hvc
  have hxy_lo : 0 ≤ xy := by grind [Rat.abs]
  have hxy_hi : xy ≤ 1 + (6 : Rat) * p2 (-52) := by grind [Rat.abs]
  have hxy_le2 : xy ≤ 2 := by have : (1 : Rat) + (6 : Rat) * p2 (-52) ≤ 2 := (by rat_num); grind
  have hxc_hi : xc ≤ 1 - p2 (-49) + p2 (-100) := by grind [Rat.abs]
  have hprod_lo : -(p2 (-1021)) ≤ xy * xc := by
    rw [← h2m1021]
    by_cases hxc0 : 0 ≤ xc
    · have := Rat.mul_nonneg hxy_lo hxc0; grind
    · have := mul_le_r hxy_le2 (show 0 ≤ -xc by grind)
      have := mul_le_l (show -xc ≤ minNormal B64 by grind [Rat.abs]) (by decide : (0 : Rat) ≤ 2)
      grind
  have hprod_hi : xy * xc ≤ 1 - p2 (-53) := by
    by_cases hxc0 : 0 ≤ xc
    · have := mul_le_r hxy_hi hxc0
      have := mul_le_l hxc_hi (by rat_num : (0 : Rat) ≤ 1 + (6 : Rat) * p2 (-52))
      have : (1 + (6 : Rat) * p2 (-52)) * (1 - p2 (-49) + p2 (-100)) ≤ 1 - p2 (-53) := by rat_num
      grind
    · have := Rat.mul_nonneg hxy_lo (show 0 ≤ -xc by grind)
      have : (0 : Rat) ≤ 1 - p2 (-53) := by rat_num
      grind
  have hprod_abs1 : (xy * xc).abs ≤ p2 0 := by
    have := p2_mono (a := -1021) (b := 0) (by omega)
    have : (0 : Rat) ≤ p2 (-53) := by rat_num
    change _ ≤ (1 : Rat); grind [Rat.abs]
  have hprod_err : (xy * xc - qy * qccs).abs ≤ ey + (2 : Rat) * minNormal B64 := by
    have := rat_mul_err hxy hxc
    have : (0 : Rat) ≤ p2 (-49) := by rat_num
    have : (6 : Rat) * p2 (-52) ≤ 1 := by rat_num
    have := mul_le_r (show qy.abs ≤ 1 by grind [Rat.abs]) (Rat.le_of_lt hmn_pos)
    have := mul_le_r (show qccs.abs ≤ 1 by grind [Rat.abs]) (show 0 ≤ ey by grind [Rat.abs])
    have := mul_le_r (show ey ≤ 1 by grind) (Rat.le_of_lt hmn_pos)
    grind
  intro yc hyc
  have hyc_rnd := rounds_b64_err_pow (k := 0) (by omega) (by omega) hprod_abs1 hyc
  wp_step using finish_p63_core (qyc := qy * qccs) (eyc := ey + p2 (-53) + p2 (-1021))
  · intro vyc hvyc
    obtain ⟨xyc, rfl, hxyc_r⟩ := hyc_rnd vyc hvyc
    obtain ⟨xyc', hxyc', hlo, hhi⟩ :=
      Rounds.mem_Icc hrep_lo normalRep_one_sub_2m53 hprod_lo hprod_hi hyc _ hvyc
    cases hxyc'; have : (0 : Rat) < p2 (-53) := by rat_num
    exact ⟨xyc, rfl, hlo, by grind, by grind [Rat.abs]⟩
  · intro r hlt herr; exact k r hlt (by grind)

/-! ### Bounded `Approx` Step Combinators & `WPTactic` Proof Drivers -/

private abbrev BApprox (a : F64) (q m e : Rat) : Prop := Approx a q e ∧ q.abs ≤ m

private theorem bmul_step {a b : F64} {qa qb ma mb ea eb e' : Rat} {k_exp : Int} {Q : F64 → Prop}
    (ha : BApprox a qa ma ea) (hb : BApprox b qb mb eb)
    (hea : 0 ≤ ea := by rat_num) (heb : 0 ≤ eb := by rat_num)
    (hk1 : -969 ≤ k_exp := by omega) (hk2 : k_exp ≤ 1023 := by omega)
    (hpow : ma * eb + mb * ea + ea * eb + ma * mb ≤ p2 k_exp := by rat_num)
    (he' : ma * eb + mb * ea + ea * eb + p2 (k_exp - 53) ≤ e' := by rat_num)
    (k : ∀ r, BApprox r (qa * qb) (ma * mb) e' → Q r) : mul a b Q := by
  have := mul_le_r ha.2 heb; have := mul_le_r hb.2 hea
  have h3 : (qa * qb).abs ≤ ma * mb := rat_abs_mul .. ▸ Rat.le_trans
    (mul_le_r ha.2 (by grind [Rat.abs])) (mul_le_l hb.2 (by grind [Rat.abs]))
  exact mul_approx_pow ha.1 hb.1 hk1 hk2 (by grind) (by grind) fun r hr => k r ⟨hr, h3⟩

private theorem bfma_step {a c d : F64} {qa qc qd ma mb md ea ed e' : Rat} {k_exp : Int}
    {Q : F64 → Prop}
    (ha : BApprox a qa ma ea) (hc : c.normVal? = some (.fin false qc)) (hd : BApprox d qd md ed)
    (hmb : qc.abs ≤ mb := by rat_num) (hea : 0 ≤ ea := by rat_num)
    (hk1 : -969 ≤ k_exp := by omega) (hk2 : k_exp ≤ 1023 := by omega)
    (hpow : ma * 0 + mb * ea + ea * 0 + ed + (ma * mb + md) ≤ p2 k_exp := by rat_num)
    (he' : ma * 0 + mb * ea + ea * 0 + ed + p2 (k_exp - 53) ≤ e' := by rat_num)
    (k : ∀ r, BApprox r (qa * qc + qd) (ma * mb + md) e' → Q r) : fma a c d Q := by
  have := mul_le_r hmb hea
  have hp : (qa * qc).abs ≤ ma * mb := rat_abs_mul .. ▸ Rat.le_trans
    (mul_le_r ha.2 (by grind [Rat.abs])) (mul_le_l hmb (by grind [Rat.abs]))
  have hs : (qa * qc + qd).abs ≤ ma * mb + md := by have := hd.2; grind [Rat.abs]
  exact fma_approx_pow ha.1 (approx_of_normVal hc) hd.1 hk1 hk2 (by grind) (by grind)
    fun r hr => k r ⟨hr, hs⟩

private theorem badd_step {a b : F64} {qa qb ma mb ea eb e' : Rat} {k_exp : Int} {Q : F64 → Prop}
    (ha : BApprox a qa ma ea) (hb : BApprox b qb mb eb)
    (hk1 : -969 ≤ k_exp := by omega) (hk2 : k_exp ≤ 1023 := by omega)
    (hpow : (ma + mb) + ea + eb ≤ p2 k_exp := by rat_num)
    (he' : ea + eb + p2 (k_exp - 53) ≤ e' := by rat_num)
    (k : ∀ r, BApprox r (qa + qb) (ma + mb) e' → Q r) : add a b Q :=
  have hm : (qa + qb).abs ≤ ma + mb := by have := ha.2; have := hb.2; grind [Rat.abs]
  add_approx_pow ha.1 hb.1 hk1 hk2 (by grind) he' fun r hr => k r ⟨hr, hm⟩

private theorem horner_step {y x c : F64} {qy qx qc my mx mc ey ex ep ey' : Rat} {kp ky : Int}
    {Q : F64 → Prop}
    (hy : Approx y qy ey) (hx : Approx x qx ex) (hc : c.normVal? = some (.fin false qc))
    (hqy0 : 0 ≤ qy) (hqy_hi : qy ≤ my) (hqx0 : 0 ≤ qx) (hqx_hi : qx ≤ mx)
    (hqc_hi : qc ≤ mc := by rat_num) (hsub : my * mx ≤ qc := by rat_num)
    (hey0 : 0 ≤ ey := by rat_num) (hex0 : 0 ≤ ex := by rat_num)
    (hkp1 : -969 ≤ kp := by omega) (hkp2 : kp ≤ 1023 := by omega)
    (hky1 : -969 ≤ ky := by omega) (hky2 : ky ≤ 1023 := by omega)
    (hpow_p : my * ex + mx * ey + ey * ex + my * mx ≤ p2 kp := by rat_num)
    (hep : my * ex + mx * ey + ey * ex + p2 (kp - 53) ≤ ep := by rat_num)
    (hpow_y : mc + ep ≤ p2 ky := by rat_num)
    (hey' : ep + p2 (ky - 53) ≤ ey' := by rat_num)
    (k : ∀ y', Approx y' (qc - qy * qx) ey' → 0 ≤ qc - qy * qx → qc - qy * qx ≤ mc → Q y') :
    mul y x fun p => sub c p Q := by
  have hp0 : 0 ≤ qy * qx := Rat.mul_nonneg hqy0 hqx0
  exact bmul_step ⟨hy, (Rat.abs_of_nonneg hqy0).symm ▸ hqy_hi⟩
    ⟨hx, (Rat.abs_of_nonneg hqx0).symm ▸ hqx_hi⟩
    hey0 hex0 hkp1 hkp2 hpow_p hep fun p ⟨hp, hp_abs⟩ =>
    have hp_le : qy * qx ≤ my * mx := Rat.abs_of_nonneg hp0 ▸ hp_abs
    have hy'0 : 0 ≤ qc - qy * qx := by grind
    have hy'hi : qc - qy * qx ≤ mc := by grind
    sub_approx_pow (approx_of_normVal hc) hp hky1 hky2
      (by rw [Rat.abs_of_nonneg hy'0]; grind) (by grind) fun y' hy' => k y' hy' hy'0 hy'hi

/-- Exact range of `facctPoly` on `[0, 7/10]`: `3/10 ≤ facctPoly x ≤ 1`. -/
theorem facctPoly_bounds {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 7 / 10) :
    3 / 10 ≤ facctPoly x ∧ facctPoly x ≤ 1 := by
  have step : ∀ {y qc my mc : Rat}, (0 ≤ y ∧ y ≤ my) → qc ≤ mc → my * (7 / 10) ≤ qc →
      0 ≤ qc - y * x ∧ qc - y * x ≤ mc := fun {y qc my mc} ⟨hy0, hy_le⟩ hqc hsub => by
    have := Rat.mul_nonneg hy0 hx0
    have := Rat.le_trans (mul_le_r hy_le hx0) (mul_le_l hx1 (by grind))
    exact ⟨by grind, by grind⟩
  have h11 : 0 ≤ qc11 ∧ qc11 ≤ (9 : Rat) / 4294967296 := ⟨by rat_num, by rat_num⟩
  have h10 := step h11 (qc := qc10) (mc := (7 : Rat) / 268435456) (by rat_num) (by rat_num)
  have h9  := step h10 (qc := qc9)  (mc := (5 : Rat) / 16777216) (by rat_num) (by rat_num)
  have h8  := step h9  (qc := qc8)  (mc := (3 : Rat) / 1048576) (by rat_num) (by rat_num)
  have h7  := step h8  (qc := qc7)  (mc := (7 : Rat) / 262144) (by rat_num) (by rat_num)
  have h6  := step h7  (qc := qc6)  (mc := (7 : Rat) / 32768) (by rat_num) (by rat_num)
  have h5  := step h6  (qc := qc5)  (mc := (3 : Rat) / 2048) (by rat_num) (by rat_num)
  have h4  := step h5  (qc := qc4)  (mc := (9 : Rat) / 1024) (by rat_num) (by rat_num)
  have h3  := step h4  (qc := qc3)  (mc := (11 : Rat) / 256) (by rat_num) (by rat_num)
  have h2  := step h3  (qc := qc2)  (mc := (11 : Rat) / 64) (by rat_num) (by rat_num)
  have h1  := step h2  (qc := qc1)  (mc := (9 : Rat) / 16) (by rat_num) (by rat_num)
  have h0  := step h1  (qc := qc0)  (mc := 1) (by rat_num) (by rat_num)
  have := Rat.mul_nonneg h0.1 hx0
  have := Rat.le_trans (mul_le_r h0.2 hx0) (mul_le_l hx1 (by decide : (0 : Rat) ≤ 1))
  unfold facctPoly; dsimp only; exact ⟨by grind, by grind⟩

private theorem avx2_poly_eq (x : Rat) :
    let d1 := -x; let d2 := d1 * d1; let d4 := d2 * d2; let d8 := d4 * d4
    let d3 := d2 * d1; let d5 := d1 * d4; let d6 := d2 * d4; let d7 := d3 * d4
    let d8b := d4 * d4; let d9 := d1 * d8; let d10 := d2 * d8; let d11 := d3 * d8
    let d12 := d4 * d8; let t0 := d1 * qc0; let t1 := d2 * qc1; let t2 := d3 * qc2
    let t3 := d4 * qc3; let s0 := d5 * qc4 + t0; let s1 := d6 * qc5 + t1
    let s2 := d7 * qc6 + t2; let s3 := d8b * qc7 + t3; let r0 := d9 * qc8 + s0
    let r1 := d10 * qc9 + s1; let r2 := d11 * qc10 + s2; let r3 := d12 * qc11 + s3
    (1 + (r0 + r1)) + (r2 + r3) = facctPoly x := by
  dsimp only [facctPoly]; grind

private theorem expm_p63_tail {y ccs : F64} {ey qx qccs err : Rat} {sc : Bool}
    (hx0 : 0 ≤ qx) (hx1 : qx ≤ 69315 / 100000)
    (hy : Approx y (facctPoly qx) ey)
    (hccs : InVal ccs (.fin sc qccs)) (hccs0 : 0 ≤ qccs) (hccs1 : qccs ≤ 1 - p2 (-49))
    (hey : ey ≤ (6 : Rat) * p2 (-52) := by rat_num) (hey3 : ey ≤ 3 / 10 := by rat_num)
    (hbud : ey + p2 (-53) + p2 (-63) + p2 (-66) + p2 (-51) + p2 (-66) ≤ err := by rat_num) :
    mul y ccs fun yc => mul yc fPtwo63 fun z => toIntTrunc true 64 z fun r =>
      r.toNat < 2 ^ 63 ∧
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - taylorExpHi qx * qccs).abs ≤ err ∧
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - taylorExpLo qx * qccs).abs ≤ err ∧
      taylorExpLo qx * qccs - err ≤ (r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) ∧
      (r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) ≤ taylorExpHi qx * qccs + err := by
  have hmono : ∀ Q Q', (∀ r, Q r → Q' r) →
      (mul y ccs fun yc => mul yc fPtwo63 fun z => toIntTrunc true 64 z Q) →
      (mul y ccs fun yc => mul yc fPtwo63 fun z => toIntTrunc true 64 z Q') := by wp_mono
  have hfp := facctPoly_bounds hx0 (by grind)
  refine hmono _ _ (fun r ⟨hlt, herr⟩ => ?_)
    (mul_ccs_finish_p63_step hy (by grind) hfp.2 hey hccs hccs0 hccs1 fun _ => And.intro)
  have hpoly := facctPoly_err_global hx0 hx1
  have htb := taylorExp_bracket hx0 hx1
  have hccs1' : qccs ≤ 1 := by have : (0 : Rat) ≤ p2 (-49) := (by rat_num); grind
  have mul01 {a b : Rat} (hab : a ≤ b) (hb : 0 ≤ b) : a * qccs ≤ b := by
    have := mul_le_r hab hccs0; have := mul_le_l hccs1' hb; grind
  have hpoly_ccs : (facctPoly qx * qccs - taylorExpHi qx * qccs).abs ≤ p2 (-51) := by
    rw [show facctPoly qx * qccs - taylorExpHi qx * qccs =
      (facctPoly qx - taylorExpHi qx) * qccs by grind, rabs_mul_r hccs0]
    exact mul01 hpoly (by rat_num)
  have htb_eq : taylorExpHi qx * qccs - taylorExpLo qx * qccs =
      (taylorExpHi qx - taylorExpLo qx) * qccs := by grind
  have htb_lo : 0 ≤ taylorExpHi qx * qccs - taylorExpLo qx * qccs :=
    htb_eq ▸ Rat.mul_nonneg htb.1 hccs0
  have htb_hi : taylorExpHi qx * qccs - taylorExpLo qx * qccs ≤ p2 (-66) :=
    htb_eq ▸ mul01 htb.2 (by rat_num)
  have := p2_mono (a := -949) (b := -66) (by omega)
  have : (0 : Rat) ≤ p2 (-66) := by rat_num
  exact ⟨hlt, by grind [Rat.abs], by grind [Rat.abs], by grind [Rat.abs], by grind [Rat.abs]⟩

set_option hygiene false in
local macro "hstep" c:term:max mc:term:max epn:term:max epe:term:max
    eyn:term:max eye:term:max kp:term:max ky:term:max : tactic =>
  `(tactic| (
    wp_step using horner_step hy hx_approx $c h0 h1 hx0 hx_710
      (mc := ($mc : Rat)) (ep := ($epn : Rat) * p2 $epe)
      (ey' := ($eyn : Rat) * p2 $eye) (kp := $kp) (ky := $ky)
    intro y hy h0 h1))

/-- End-to-end verification of scalar Horner `fpr_expm_p63` (`fpr.h:907–922`). -/
theorem fpr_expm_p63_horner_spec {x ccs : F64} {sx sc : Bool} {qx qccs : Rat}
    (hx : InVal x (.fin sx qx))
    (hx0 : 0 ≤ qx) (hx1 : qx ≤ 69315 / 100000)
    (hccs : InVal ccs (.fin sc qccs))
    (hccs0 : 0 ≤ qccs) (hccs1 : qccs ≤ 1 - (2 : Rat) ^ (-49 : Int)) :
    fpr_expm_p63_horner x ccs fun r =>
      r.toNat < 2 ^ 63 ∧
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - taylorExpHi qx * qccs).abs ≤
        (3 : Rat) * (2 : Rat) ^ (-51 : Int) ∧
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - taylorExpLo qx * qccs).abs ≤
        (3 : Rat) * (2 : Rat) ^ (-51 : Int) ∧
      taylorExpLo qx * qccs - (3 : Rat) * (2 : Rat) ^ (-51 : Int) ≤
        (r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) ∧
      (r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) ≤
        taylorExpHi qx * qccs + (3 : Rat) * (2 : Rat) ^ (-51 : Int) := by
  have hx_710 : qx ≤ 7 / 10 := by grind
  have hx_approx : Approx x qx (p2 (-100)) :=
    approx_weaken (approx_of_inVal hx) (minNormal_le_p2 (by omega))
  have hy : Approx c11 qc11 0 := approx_of_normVal c11_normVal
  have h0 : 0 ≤ qc11 := by rat_num
  have h1 : qc11 ≤ (9 : Rat) / 4294967296 := by rat_num
  unfold fpr_expm_p63_horner
  hstep c10_normVal  (7 / 268435456) 9  (-85) 9  (-81) (-29) (-25)
  hstep c9_normVal   (5 / 16777216)  15 (-81) 9  (-77) (-25) (-21)
  hstep c8_normVal   (3 / 1048576)   21 (-78) 10 (-74) (-22) (-18)
  hstep c7_normVal   (7 / 262144)    16 (-74) 10 (-71) (-18) (-15)
  hstep c6_normVal   (7 / 32768)     16 (-71) 10 (-68) (-15) (-12)
  hstep c5_normVal   (3 / 2048)      16 (-68) 10 (-65) (-12) (-9)
  hstep c4_normVal   (9 / 1024)      16 (-65) 10 (-62) (-9)  (-6)
  hstep c3_normVal   (11 / 256)      23 (-63) 11 (-60) (-7)  (-4)
  hstep c2_normVal   (11 / 64)       24 (-61) 11 (-58) (-5)  (-2)
  hstep c1_normVal   (9 / 16)        24 (-59) 11 (-56) (-3)  0
  hstep c0_normVal   1               24 (-57) 14 (-55) (-1)  1
  hstep fOne_normVal 1               28 (-56) 22 (-55) 0     1
  exact expm_p63_tail hx0 hx1 hy hccs hccs0 hccs1

local macro "mstep" hr:ident ha:term:max hb:term:max k:term:max cn:term:max ce:term:max : tactic =>
  `(tactic| (wp_step using bmul_step $ha $hb (k_exp := $k) (e' := ($cn : Rat) * p2 $ce)
             intro _ $hr))

local macro "mcstep" hr:ident ha:term:max hc:term:max mb:term:max
    k:term:max cn:term:max ce:term:max : tactic =>
  `(tactic| (
    wp_step using bmul_step $ha (⟨approx_of_normVal $hc, by rat_num⟩ : BApprox _ _ ($mb : Rat) 0)
      (k_exp := $k) (e' := ($cn : Rat) * p2 $ce)
    intro _ $hr))

local macro "fstep" hr:ident ha:term:max hc:term:max hd:term:max mb:term:max
    k:term:max cn:term:max ce:term:max : tactic =>
  `(tactic| (
    wp_step using bfma_step $ha $hc $hd (mb := ($mb : Rat))
      (k_exp := $k) (e' := ($cn : Rat) * p2 $ce)
    intro _ $hr))

local macro "astep" hr:ident ha:term:max hb:term:max k:term:max cn:term:max ce:term:max : tactic =>
  `(tactic| (wp_step using badd_step $ha $hb (k_exp := $k) (e' := ($cn : Rat) * p2 $ce)
             intro _ $hr))

/-- End-to-end verification of AVX2+FMA `fpr_expm_p63` (`fpr.h:872–896`). -/
theorem fpr_expm_p63_avx2_spec {x ccs : F64} {sx sc : Bool} {qx qccs : Rat}
    (hx : InVal x (.fin sx qx))
    (hx0 : 0 ≤ qx) (hx1 : qx ≤ 69315 / 100000)
    (hccs : InVal ccs (.fin sc qccs))
    (hccs0 : 0 ≤ qccs) (hccs1 : qccs ≤ 1 - (2 : Rat) ^ (-49 : Int)) :
    fpr_expm_p63_avx2 x ccs fun r =>
      r.toNat < 2 ^ 63 ∧
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - taylorExpHi qx * qccs).abs ≤
        (2 : Rat) ^ (-49 : Int) ∧
      ((r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) - taylorExpLo qx * qccs).abs ≤
        (2 : Rat) ^ (-49 : Int) ∧
      taylorExpLo qx * qccs - (2 : Rat) ^ (-49 : Int) ≤
        (r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) ∧
      (r.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) ≤
        taylorExpHi qx * qccs + (2 : Rat) ^ (-49 : Int) := by
  have hd1 : BApprox x.neg (-qx) (7 / 10) (p2 (-100)) :=
    ⟨approx_neg (approx_weaken (approx_of_inVal hx) (minNormal_le_p2 (by omega))),
     by rw [Rat.abs_neg, Rat.abs_of_nonneg hx0]; grind⟩
  unfold fpr_expm_p63_avx2 NondetNormalFloat.neg
  wp_steps
  mstep  hd2  hd1 hd1 (-1) 17  (-58)
  mstep  hd4  hd2 hd2 (-2) 50  (-59)
  mstep  hd8  hd4 hd4 (-4) 113 (-61)
  mstep  hd3  hd2 hd1 (-1) 28  (-58)
  mstep  hd5  hd1 hd4 (-2) 52  (-59)
  mstep  hd6  hd2 hd4 (-3) 82  (-60)
  mstep  hd7  hd3 hd4 (-3) 78  (-60)
  mstep  hd8b hd4 hd4 (-4) 113 (-61)
  mstep  hd9  hd1 hd8 (-4) 96  (-61)
  mstep  hd10 hd2 hd8 (-5) 143 (-62)
  mstep  hd11 hd3 hd8 (-5) 120 (-62)
  mstep  hd12 hd4 hd8 (-6) 171 (-63)
  mcstep ht0  hd1 c0_normVal 1         0    17 (-57)
  mcstep ht1  hd2 c1_normVal (9 / 16)  (-1) 26 (-58)
  mcstep ht2  hd3 c2_normVal (11 / 64) (-4) 55 (-61)
  mcstep ht3  hd4 c3_normVal (11 / 256) (-6) 51 (-63)
  fstep  hs0  hd5  c4_normVal  ht0 (9 / 1024)       0    34 (-57)
  fstep  hs1  hd6  c5_normVal  ht1 (3 / 2048)       (-1) 43 (-58)
  fstep  hs2  hd7  c6_normVal  ht2 (7 / 32768)      (-4) 72 (-61)
  fstep  hs3  hd8b c7_normVal  ht3 (7 / 262144)     (-6) 68 (-63)
  fstep  hr0  hd9  c8_normVal  hs0 (3 / 1048576)    0    51 (-57)
  fstep  hr1  hd10 c9_normVal  hs1 (5 / 16777216)   (-1) 60 (-58)
  fstep  hr2  hd11 c10_normVal hs2 (7 / 268435456)  (-4) 89 (-61)
  fstep  hr3  hd12 c11_normVal hs3 (9 / 4294967296) (-6) 85 (-63)
  astep  hh0  hr0 hr1 0    97 (-57)
  astep  hh1  hr2 hr3 (-3) 72 (-60)
  astep  hy1  (⟨approx_of_normVal fOne_normVal, by rat_num⟩ : BApprox fOne 1 1 0) hh0 1 65 (-56)
  have hpeq := avx2_poly_eq qx
  have hfp := facctPoly_bounds hx0 (by grind)
  wp_step using add_approx_pow hy1.1 hh1.1 (k_exp := 1) (e' := (86 : Rat) * p2 (-56))
    (by omega) (by omega)
    (by rw [hpeq, Rat.abs_of_nonneg (by grind)]; have := hfp.2; rat_num) (by rat_num)
  intro y hy
  exact expm_p63_tail hx0 hx1 (hpeq ▸ hy) hccs hccs0 hccs1

/-- Cross-implementation agreement between scalar Horner and AVX2+FMA `fpr_expm_p63`. -/
theorem fpr_expm_p63_horner_avx2_agreement {x ccs : F64} {sx sc : Bool} {qx qccs : Rat}
    (hx : InVal x (.fin sx qx))
    (hx0 : 0 ≤ qx) (hx1 : qx ≤ 69315 / 100000)
    (hccs : InVal ccs (.fin sc qccs))
    (hccs0 : 0 ≤ qccs) (hccs1 : qccs ≤ 1 - (2 : Rat) ^ (-49 : Int))
    {r1 r2 : BitVec 64}
    (hr1 : (fpr_expm_p63_horner x ccs).Allows r1)
    (hr2 : (fpr_expm_p63_avx2 x ccs).Allows r2) :
    r1.toNat < 2 ^ 63 ∧ r2.toNat < 2 ^ 63 ∧
    ((r1.toNat : Rat) / ((2 ^ 63 : Nat) : Rat) -
      (r2.toNat : Rat) / ((2 ^ 63 : Nat) : Rat)).abs ≤ (7 : Rat) * (2 : Rat) ^ (-51 : Int) := by
  have h1 := hr1 _ (fpr_expm_p63_horner_spec hx hx0 hx1 hccs hccs0 hccs1)
  have h2 := hr2 _ (fpr_expm_p63_avx2_spec hx hx0 hx1 hccs hccs0 hccs1)
  have : (3 : Rat) * p2 (-51) + p2 (-49) = (7 : Rat) * p2 (-51) := by rat_num
  exact ⟨h1.1, h2.1, by have := h1.2.1; have := h2.2.1; grind [Rat.abs]⟩

end Falcon.ExpmP63
