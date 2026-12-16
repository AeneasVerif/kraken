/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Ops
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact IEEE-754 Range Constants & `Float.Model` Exactness (`LeanQbe.T.Native.Qbe3WpDetFloatRange`)

Pure, arch-free (`0` Amd64/Arm64 imports, `0` `Examples.*` imports, `0` `@[extern]`, `<= std3`)
IEEE-754 boundary constants and exact range theorems for all four `Fmt`s (`.h`, `.s`, `.d`, `.q`)
and all integer bit-widths `n : Nat` supporting `LeanQbe.T.Native.Qbe3WpDetFloatMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T
open Float.Model (UnpackedFloat)

-- Strict architecture- and example-isolation guard: 0 ISA / 0 Examples imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples"
  if !bad.isEmpty then
    throwError "Qbe3WpDetFloatRange leaked forbidden imports: {bad.toList}"

/-! ## 1. Exact IEEE-754 Range Constants & `Float.Model` Exactness Lemmas -/

/-- Packed `-1.0` in IEEE format `f`. -/
@[expose] public def floatNegOne (f : Fmt) : BitVec f.width :=
  (UnpackedFloat.packComponents f.format .negative
    (BitVec.ofNat f.format.exponentBits f.format.exponentBias) 0).cast (Fmt.format_numBits f)

/-- Packed `+∞` in IEEE format `f`. -/
@[expose] public def floatPosInf (f : Fmt) : BitVec f.width :=
  (UnpackedFloat.packedInfinity f.format .positive).cast (Fmt.format_numBits f)

/-- Packed `-∞` in IEEE format `f`. -/
@[expose] public def floatNegInf (f : Fmt) : BitVec f.width :=
  (UnpackedFloat.packedInfinity f.format .negative).cast (Fmt.format_numBits f)

/-- Packed `+2^k` in IEEE format `f` (exact for `k ≤ f.format.exponentBias`). -/
@[expose] public def floatPow2 (f : Fmt) (k : Nat) : BitVec f.width :=
  (UnpackedFloat.packComponents f.format .positive
    (BitVec.ofNat f.format.exponentBits (k + f.format.exponentBias)) 0).cast (Fmt.format_numBits f)

/-- Packed `-2^k` in IEEE format `f` (exact for `k ≤ f.format.exponentBias`). -/
@[expose] public def floatNegPow2 (f : Fmt) (k : Nat) : BitVec f.width :=
  (UnpackedFloat.packComponents f.format .negative
    (BitVec.ofNat f.format.exponentBits (k + f.format.exponentBias)) 0).cast (Fmt.format_numBits f)

/-- Packed `-(2^k + 1)` in IEEE format `f` (exact for `k < f.format.mantissaBitsWithoutImplicit`).
-/
@[expose] public def floatNegPow2Plus1 (f : Fmt) (k : Nat) : BitVec f.width :=
  if k = 0 then
    (UnpackedFloat.packComponents f.format .negative
      (BitVec.ofNat f.format.exponentBits (1 + f.format.exponentBias)) 0).cast
      (Fmt.format_numBits f)
  else
    (UnpackedFloat.packComponents f.format .negative
      (BitVec.ofNat f.format.exponentBits (k + f.format.exponentBias))
      (BitVec.ofNat f.format.mantissaBitsWithoutImplicit
        (2 ^ (f.format.mantissaBitsWithoutImplicit - k)))).cast (Fmt.format_numBits f)

/-- Upper exclusive bound for `fptoui f n` (and `fptosi f (n + 1)`): `2^n` if representable, else
`+∞`. -/
@[expose] public def fptouiHiBound (f : Fmt) (n : Nat) : BitVec f.width :=
  if n ≤ f.format.exponentBias then floatPow2 f n else floatPosInf f

/-- Lower comparison operator for `fptosi f (k + 1)`: `.ge` when `ulp(2^k) ≥ 1`, else `.gt`. -/
@[expose] public def fptosiLoCmp (f : Fmt) (k : Nat) : FCmpOp :=
  if f.format.mantissaBitsWithoutImplicit ≤ k ∧ k ≤ f.format.exponentBias then .ge else .gt

/-- Lower bound for `fptosi f (k + 1)`: `-(2^k + 1)` for `k < M`, `-2^k` for `M ≤ k ≤ bias`,
`-∞` for `k > bias`. -/
@[expose] public def fptosiLoBound (f : Fmt) (k : Nat) : BitVec f.width :=
  if k < f.format.mantissaBitsWithoutImplicit then floatNegPow2Plus1 f k
  else if k ≤ f.format.exponentBias then floatNegPow2 f k
  else floatNegInf f

private theorem fmt_mant_lt_bias (f : Fmt) :
    f.format.mantissaBitsWithoutImplicit < f.format.exponentBias := by
  cases f <;> decide

private theorem fmt_bias_double (f : Fmt) :
    2 * f.format.exponentBias + 2 = 2 ^ f.format.exponentBits := by
  cases f <;> decide

private theorem fmt_exp_neg_one_toNat (f : Fmt) :
    (-1#f.format.exponentBits : BitVec f.format.exponentBits).toNat =
      2 ^ f.format.exponentBits - 1 := by
  cases f <;> decide

private theorem sign_ofBitVec_toBitVec (s : UnpackedFloat.Sign) :
    UnpackedFloat.Sign.ofBitVec s.toBitVec = s := by
  cases s <;> decide

private theorem unpackSign_packComponents {spec : Float.Model.Format} {s : UnpackedFloat.Sign}
    {e : BitVec spec.exponentBits} {m : BitVec spec.mantissaBitsWithoutImplicit} :
    UnpackedFloat.unpackSign (UnpackedFloat.packComponents spec s e m) = s.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [UnpackedFloat.unpackSign, UnpackedFloat.packComponents, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, Nat.add_zero]
  have h1 : 0 < 1 := by decide
  have h2 : ¬(spec.mantissaBitsWithoutImplicit + spec.exponentBits <
      spec.mantissaBitsWithoutImplicit) := by omega
  have h3 : ¬(spec.mantissaBitsWithoutImplicit + spec.exponentBits -
      spec.mantissaBitsWithoutImplicit < spec.exponentBits) := by omega
  have hsub : spec.mantissaBitsWithoutImplicit + spec.exponentBits -
      spec.mantissaBitsWithoutImplicit - spec.exponentBits = 0 := by omega
  simp only [h1, h2, h3, decide_true, Bool.true_and, ↓reduceIte, hsub]

private theorem bv_ofNat_ne_neg_one {w : Nat} {k : Nat} (hk : k + 1 < 2 ^ w) :
    BitVec.ofNat w k ≠ (-1#w : BitVec w) := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.neg_one_eq_allOnes,
    BitVec.toNat_allOnes] at hn
  omega

private theorem bv_ofNat_ne_zero {w : Nat} {k : Nat} (hpos : 0 < k) (hlt : k < 2 ^ w) :
    BitVec.ofNat w k ≠ 0#w := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_zero] at hn
  omega

private theorem bv_zero_ne_neg_one {w : Nat} (hw : 2 ≤ w) : (0#w : BitVec w) ≠ -1#w := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_zero, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at hn
  have h2 : 4 ≤ 2 ^ w := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  omega

private theorem unpack_not_isNaN_of_exp_ne {spec : Float.Model.Format} {b : BitVec spec.numBits}
    (h : UnpackedFloat.unpackExponent b ≠ -1#spec.exponentBits) :
    (UnpackedFloat.unpack spec b).isNaN = false := by
  dsimp only [UnpackedFloat.unpack]
  simp only [h, ↓reduceIte]
  split
  · split <;> rfl
  · rfl

/-- Packing any `UnpackedFloat` into any `Fmt` preserves `.isNaN` identically. -/
public theorem isFloatNaN_packFloat (f : Fmt) (u : UnpackedFloat) :
    isFloatNaN f (packFloat f u) = u.isNaN := by
  dsimp only [isFloatNaN, unpackFloat, packFloat]
  rw [BitVec.cast_cast, BitVec.cast_eq]
  cases u with
  | notANumber => cases f <;> decide
  | infinity s => cases f <;> cases s <;> decide
  | zero s => cases f <;> cases s <;> decide
  | finite s m e hm =>
    dsimp only [UnpackedFloat.pack, UnpackedFloat.isNaN]
    by_cases hinf : 2 ^ f.format.exponentBits ≤
        (e + ↑f.format.exponentBias + ↑f.format.mantissaBitsWithoutImplicit).toNat + 1
    · simp only [eq_true hinf, ↓reduceIte]; cases f <;> cases s <;> decide
    · simp only [eq_false hinf, ↓reduceIte]
      by_cases hm53 : m.log2 + 1 = f.format.mantissaBits
      · simp only [eq_true hm53, ↓reduceIte]
        refine unpack_not_isNaN_of_exp_ne ?_
        rw [UnpackedFloat.unpackExponent_packComponents]
        exact bv_ofNat_ne_neg_one (by omega)
      · simp only [eq_false hm53, ↓reduceIte]
        refine unpack_not_isNaN_of_exp_ne ?_
        rw [UnpackedFloat.unpackExponent_packComponents]
        exact bv_zero_ne_neg_one f.format.he

public theorem round_isNaN_false (spec : Float.Model.Format) (s : UnpackedFloat.Sign)
    (m : Nat) (e : Int) : (UnpackedFloat.round spec s m e).isNaN = false := by
  dsimp only [UnpackedFloat.round, UnpackedFloat.roundWithAccuracy]; split <;> rfl

/-- Ordered self-comparison `.fcmp .ord f a a` is exact `!(isFloatNaN f a)` across all `Fmt`s. -/
public theorem fcmpLeaf_ord_self (f : Fmt) (a : BitVec f.width) :
    fcmpLeaf .ord f a a = !(isFloatNaN f a) := by
  dsimp only [fcmpLeaf, isFloatNaN]
  cases unpackFloat f a with
  | notANumber | infinity _ | zero _ => rfl
  | finite s _ _ _ => cases s <;> rfl

private theorem bv_one_append_toNat {M : Nat} (m : BitVec M) :
    (1#1 ++ m).toNat = 2 ^ M + m.toNat := by
  have heq : (1#1 ++ m : BitVec (1 + M)) = BitVec.ofNat (1 + M) (2 ^ M + m.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, show i < 1 + M from hi, decide_true,
      Bool.true_and]
    by_cases hlt : i < M
    · simp only [hlt, ↓reduceIte]
      have hdiv : (2 ^ M + m.toNat) / 2 ^ i = 2 ^ (M - i) + m.toNat / 2 ^ i := by
        have hp : 2 ^ M = 2 ^ i * 2 ^ (M - i) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp, Nat.mul_add_div (Nat.two_pow_pos i)]
      have heven : 2 ^ (M - i) % 2 = 0 := by
        cases hk : M - i with
        | zero => omega
        | succ k => rw [Nat.pow_succ, Nat.mul_mod_left]
      rw [BitVec.getLsbD, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1, Nat.and_comm 1,
        Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
    · have hiM : i = M := by omega
      rw [hiM]
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
      have hdiv : (2 ^ M + m.toNat) / 2 ^ M = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos M), Nat.div_eq_of_lt m.isLt]
      have htb : (2 ^ M + m.toNat).testBit M = true := by
        unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, hdiv]; decide
      rw [htb]; decide
  rw [heq, BitVec.toNat_ofNat]
  have hlt2 : 2 ^ M + m.toNat < 2 ^ (1 + M) := by
    rw [Nat.pow_add, Nat.pow_one, Nat.two_mul]; have := m.isLt; omega
  exact Nat.mod_eq_of_lt hlt2

private theorem unpack_packComponents_normal (f : Fmt) (s : UnpackedFloat.Sign)
    (eNat : Nat) (he1 : 0 < eNat) (he2 : eNat + 1 < 2 ^ f.format.exponentBits)
    (m : BitVec f.format.mantissaBitsWithoutImplicit) :
    unpackFloat f ((UnpackedFloat.packComponents f.format s
      (BitVec.ofNat f.format.exponentBits eNat) m).cast (Fmt.format_numBits f)) =
    .finite s (2 ^ f.format.mantissaBitsWithoutImplicit + m.toNat)
      ((eNat : Int) - (f.format.exponentBias + f.format.mantissaBitsWithoutImplicit))
      (by have := Nat.two_pow_pos f.format.mantissaBitsWithoutImplicit; omega) := by
  dsimp only [unpackFloat]
  rw [BitVec.cast_cast, BitVec.cast_eq]
  unfold UnpackedFloat.unpack
  have hne1 : BitVec.ofNat f.format.exponentBits eNat ≠ -1#_ := bv_ofNat_ne_neg_one he2
  have hne0 : BitVec.ofNat f.format.exponentBits eNat ≠ 0#_ := bv_ofNat_ne_zero he1 (by omega)
  simp only [UnpackedFloat.unpackExponent_packComponents,
    UnpackedFloat.unpackMantissa_packComponents, unpackSign_packComponents,
    sign_ofBitVec_toBitVec, hne1, hne0, ↓reduceIte, UnpackedFloat.finite.injEq, true_and]
  refine ⟨bv_one_append_toNat m, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv_zero_toNat_eq (w : Nat) : (0 : BitVec w).toNat = 0 := by
  change (BitVec.ofNat w 0).toNat = 0; simp

private theorem unpack_floatNegOne (f : Fmt) :
    unpackFloat f (floatNegOne f) =
      .finite .negative (2 ^ f.format.mantissaBitsWithoutImplicit)
        (-(f.format.mantissaBitsWithoutImplicit : Int)) (Nat.two_pow_pos _) := by
  have hb := fmt_bias_double f; have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  dsimp only [floatNegOne]
  rw [unpack_packComponents_normal f .negative f.format.exponentBias (by omega) (by omega) 0]
  simp only [UnpackedFloat.finite.injEq, bv_zero_toNat_eq, Nat.add_zero, true_and]; omega

private theorem unpack_floatPow2 (f : Fmt) (k : Nat) (hk : k ≤ f.format.exponentBias) :
    unpackFloat f (floatPow2 f k) =
      .finite .positive (2 ^ f.format.mantissaBitsWithoutImplicit)
        ((k : Int) - f.format.mantissaBitsWithoutImplicit) (Nat.two_pow_pos _) := by
  have hb := fmt_bias_double f; have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  dsimp only [floatPow2]
  rw [unpack_packComponents_normal f .positive (k + f.format.exponentBias) (by omega) (by omega) 0]
  simp only [UnpackedFloat.finite.injEq, bv_zero_toNat_eq, Nat.add_zero, true_and]; omega

private theorem unpack_floatNegPow2 (f : Fmt) (k : Nat) (hk : k ≤ f.format.exponentBias) :
    unpackFloat f (floatNegPow2 f k) =
      .finite .negative (2 ^ f.format.mantissaBitsWithoutImplicit)
        ((k : Int) - f.format.mantissaBitsWithoutImplicit) (Nat.two_pow_pos _) := by
  have hb := fmt_bias_double f; have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  dsimp only [floatNegPow2]
  rw [unpack_packComponents_normal f .negative (k + f.format.exponentBias) (by omega) (by omega) 0]
  simp only [UnpackedFloat.finite.injEq, bv_zero_toNat_eq, Nat.add_zero, true_and]; omega

private theorem unpack_floatNegPow2Plus1_zero (f : Fmt) :
    unpackFloat f (floatNegPow2Plus1 f 0) =
      .finite .negative (2 ^ f.format.mantissaBitsWithoutImplicit)
        (1 - (f.format.mantissaBitsWithoutImplicit : Int)) (Nat.two_pow_pos _) := by
  have hb := fmt_bias_double f; have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  dsimp only [floatNegPow2Plus1]; simp only [↓reduceIte]
  rw [unpack_packComponents_normal f .negative (1 + f.format.exponentBias) (by omega) (by omega) 0]
  simp only [UnpackedFloat.finite.injEq, bv_zero_toNat_eq, Nat.add_zero, true_and]; omega

private theorem unpack_floatNegPow2Plus1_pos (f : Fmt) (k : Nat) (hk0 : 0 < k)
    (hk : k < f.format.mantissaBitsWithoutImplicit) :
    unpackFloat f (floatNegPow2Plus1 f k) =
      .finite .negative
        (2 ^ f.format.mantissaBitsWithoutImplicit +
          2 ^ (f.format.mantissaBitsWithoutImplicit - k))
        ((k : Int) - f.format.mantissaBitsWithoutImplicit)
        (Nat.add_pos_left (Nat.two_pow_pos _) _) := by
  have hb := fmt_bias_double f; have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  have hne : k ≠ 0 := by omega
  dsimp only [floatNegPow2Plus1]; simp only [hne, ↓reduceIte]
  rw [unpack_packComponents_normal f .negative (k + f.format.exponentBias) (by omega) (by omega)]
  have hlt : 2 ^ (f.format.mantissaBitsWithoutImplicit - k) <
      2 ^ f.format.mantissaBitsWithoutImplicit := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [UnpackedFloat.finite.injEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, true_and]; omega

private theorem unpack_floatPosInf (f : Fmt) :
    unpackFloat f (floatPosInf f) = .infinity .positive := by cases f <;> rfl

private theorem unpack_floatNegInf (f : Fmt) :
    unpackFloat f (floatNegInf f) = .infinity .negative := by cases f <;> rfl

private def finiteAbs (m : Nat) (e : Int) : Nat :=
  if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat

private def FiniteBounds (f : Fmt) (m : Nat) (e : Int) : Prop :=
  (e = 1 - (f.format.exponentBias : Int) - (f.format.mantissaBitsWithoutImplicit : Int) ∧
    m < 2 ^ f.format.mantissaBitsWithoutImplicit) ∨
  (2 ^ f.format.mantissaBitsWithoutImplicit ≤ m ∧
    m < 2 ^ (f.format.mantissaBitsWithoutImplicit + 1) ∧
    1 - (f.format.exponentBias : Int) - (f.format.mantissaBitsWithoutImplicit : Int) ≤ e ∧
    e ≤ (f.format.exponentBias : Int) - (f.format.mantissaBitsWithoutImplicit : Int))

private theorem unpackFloat_finite_bounds (f : Fmt) (a : BitVec f.width)
    (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hu : unpackFloat f a = .finite s m e hm) : FiniteBounds f m e := by
  dsimp only [unpackFloat, UnpackedFloat.unpack] at hu
  by_cases h1 : UnpackedFloat.unpackExponent (a.cast (Fmt.format_numBits f).symm) = -1#_
  · simp only [h1, ↓reduceIte] at hu; split at hu <;> cases hu
  · simp only [h1, ↓reduceIte] at hu
    by_cases h0 : UnpackedFloat.unpackExponent (a.cast (Fmt.format_numBits f).symm) = 0#_
    · simp only [h0, ↓reduceIte] at hu
      split at hu
      · cases hu
      · simp only [UnpackedFloat.finite.injEq] at hu
        obtain ⟨_, rfl, rfl⟩ := hu
        left
        refine ⟨?_, (UnpackedFloat.unpackMantissa (a.cast (Fmt.format_numBits f).symm)).isLt⟩
        rw [BitVec.toNat_zero]; omega
    · simp only [h0, ↓reduceIte, UnpackedFloat.finite.injEq] at hu
      obtain ⟨_, rfl, rfl⟩ := hu
      right
      have hb := fmt_bias_double f
      have he_lt : (UnpackedFloat.unpackExponent (a.cast (Fmt.format_numBits f).symm)).toNat <
          2 ^ f.format.exponentBits - 1 := by
        have hlt := (UnpackedFloat.unpackExponent (a.cast (Fmt.format_numBits f).symm)).isLt
        have hne : (UnpackedFloat.unpackExponent (a.cast (Fmt.format_numBits f).symm)).toNat ≠
            2 ^ f.format.exponentBits - 1 := by
          intro heq; apply h1; apply BitVec.eq_of_toNat_eq; rw [heq, fmt_exp_neg_one_toNat]
        omega
      have he_pos : 1 ≤
          (UnpackedFloat.unpackExponent (a.cast (Fmt.format_numBits f).symm)).toNat := by
        have hne : (UnpackedFloat.unpackExponent (a.cast (Fmt.format_numBits f).symm)).toNat ≠ 0 :=
          fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      have hm_eq := bv_one_append_toNat
        (UnpackedFloat.unpackMantissa (a.cast (Fmt.format_numBits f).symm))
      have hm_lt := (UnpackedFloat.unpackMantissa (a.cast (Fmt.format_numBits f).symm)).isLt
      have hpow : 2 ^ (f.format.mantissaBitsWithoutImplicit + 1) =
          2 ^ f.format.mantissaBitsWithoutImplicit + 2 ^ f.format.mantissaBitsWithoutImplicit := by
        rw [Nat.pow_succ, Nat.mul_two]
      refine ⟨by omega, by omega, by omega, by omega⟩

private theorem finiteAbs_subnormal_zero {f : Fmt} {m : Nat}
    (hm : m < 2 ^ f.format.mantissaBitsWithoutImplicit) :
    finiteAbs m (1 - (f.format.exponentBias : Int) - (f.format.mantissaBitsWithoutImplicit : Int)) =
      0 := by
  have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  have hneg : ¬ (0 : Int) ≤ 1 - ↑f.format.exponentBias -
      ↑f.format.mantissaBitsWithoutImplicit := by omega
  dsimp only [finiteAbs]; simp only [hneg, ↓reduceIte]
  have hp : 2 ^ f.format.mantissaBitsWithoutImplicit ≤
      2 ^ (-(1 - ↑f.format.exponentBias - ↑f.format.mantissaBitsWithoutImplicit : Int)).toNat :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm hp)

private theorem finite_absVal_lt_pow2_of_gt_bias {f : Fmt} {m : Nat} {e : Int}
    (hbd : FiniteBounds f m e) {k : Nat} (hk : f.format.exponentBias < k) :
    finiteAbs m e < 2 ^ k := by
  have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  have hpk : 2 ^ (f.format.exponentBias + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rcases hbd with ⟨rfl, hmlt⟩ | ⟨_, hmlt, _, hele⟩
  · rw [finiteAbs_subnormal_zero hmlt]; exact Nat.two_pow_pos k
  · dsimp only [finiteAbs]
    by_cases he0 : 0 ≤ e
    · simp only [he0, ↓reduceIte]
      have hmul := Nat.mul_lt_mul_of_pos_right hmlt (Nat.two_pow_pos e.toNat)
      rw [← Nat.pow_add] at hmul
      have hle2 : 2 ^ (f.format.mantissaBitsWithoutImplicit + 1 + e.toNat) ≤
          2 ^ (f.format.exponentBias + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · simp only [he0, ↓reduceIte]
      have h1 : m / 2 ^ (-e).toNat ≤ m := Nat.div_le_self _ _
      have h2 : 2 ^ (f.format.mantissaBitsWithoutImplicit + 1) ≤ 2 ^ (f.format.exponentBias + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega

private theorem finite_pos_lt_pow2_iff {f : Fmt} {m : Nat} {e : Int}
    (hbd : FiniteBounds f m e) (k : Nat) :
    finiteAbs m e < 2 ^ k ↔ e < (k : Int) - f.format.mantissaBitsWithoutImplicit := by
  have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  rcases hbd with ⟨rfl, hmlt⟩ | ⟨hmge, hmlt, _, _⟩
  · rw [finiteAbs_subnormal_zero hmlt]
    have hlt_e : (1 - ↑f.format.exponentBias - ↑f.format.mantissaBitsWithoutImplicit : Int) <
        ↑k - ↑f.format.mantissaBitsWithoutImplicit := by omega
    simp [Nat.two_pow_pos k, hlt_e]
  · dsimp only [finiteAbs]
    constructor
    · intro hlt
      by_cases he : e < (k : Int) - f.format.mantissaBitsWithoutImplicit
      · exact he
      · exfalso
        by_cases he0 : 0 ≤ e
        · simp only [he0, ↓reduceIte] at hlt
          have h1 := Nat.mul_le_mul_right (2 ^ e.toNat) hmge
          rw [← Nat.pow_add] at h1
          have h2 : 2 ^ k ≤ 2 ^ (f.format.mantissaBitsWithoutImplicit + e.toNat) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · simp only [he0, ↓reduceIte] at hlt
          have h1 : 2 ^ k * 2 ^ (-e).toNat ≤ m := by
            rw [← Nat.pow_add]
            exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hmge
          have h2 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (-e).toNat)).mpr h1
          omega
    · intro he
      by_cases he0 : 0 ≤ e
      · simp only [he0, ↓reduceIte]
        have h1 := Nat.mul_lt_mul_of_pos_right hmlt (Nat.two_pow_pos e.toNat)
        rw [← Nat.pow_add] at h1
        have h2 : 2 ^ (f.format.mantissaBitsWithoutImplicit + 1 + e.toNat) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · simp only [he0, ↓reduceIte]
        have h1 : m < 2 ^ k * 2 ^ (-e).toNat := by
          rw [← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h1

private theorem int_compare_eq_lt {a b : Int} : compare a b = .lt ↔ a < b := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem int_compare_eq_eq {a b : Int} : compare a b = .eq ↔ a = b := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1, show a ≠ b by omega]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem nat_compare_eq_lt {a b : Nat} : compare a b = .lt ↔ a < b := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem nat_compare_eq_eq {a b : Nat} : compare a b = .eq ↔ a = b := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1, show a ≠ b by omega]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem ordering_then_eq_lt (x y : Ordering) :
    x.then y = .lt ↔ x = .lt ∨ (x = .eq ∧ y = .lt) := by cases x <;> cases y <;> decide

private theorem ordering_then_swap_eq_gt (x y : Ordering) :
    (x.then y).swap = .gt ↔ x = .lt ∨ (x = .eq ∧ y = .lt) := by cases x <;> cases y <;> decide

private theorem ordering_then_swap_isGE (x y : Ordering) :
    ((x.then y).swap = .eq ∨ (x.then y).swap = .gt) ↔
      x = .lt ∨ (x = .eq ∧ (y = .lt ∨ y = .eq)) := by cases x <;> cases y <;> decide

private theorem cmp_mant_pow2_lt_iff {f : Fmt} {m : Nat} {e target : Int}
    (hbd : FiniteBounds f m e)
    (hsub : 1 - (f.format.exponentBias : Int) - (f.format.mantissaBitsWithoutImplicit : Int) <
      target) :
    (e < target ∨ (e = target ∧ m < 2 ^ f.format.mantissaBitsWithoutImplicit)) ↔ e < target := by
  rcases hbd with ⟨rfl, _⟩ | ⟨hmge, _, _, _⟩
  · simp [hsub]
  · constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · omega
    · exact Or.inl

private theorem fcmp_lt_hiBound_finite (f : Fmt) (n : Nat) (a : BitVec f.width)
    (m : Nat) (e : Int) (hm : 0 < m)
    (hu : unpackFloat f a = .finite .positive m e hm) :
    fcmpLeaf .lt f a (fptouiHiBound f n) = decide (finiteAbs m e < 2 ^ n) := by
  have hbd := unpackFloat_finite_bounds f a .positive m e hm hu
  have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  dsimp only [fptouiHiBound]
  by_cases hn : n ≤ f.format.exponentBias
  · simp only [hn, ↓reduceIte, fcmpLeaf, hu, unpack_floatPow2 f n hn, UnpackedFloat.compare]
    have hiff := finite_pos_lt_pow2_iff hbd n
    have hcmp : ((compare e ((n : Int) - f.format.mantissaBitsWithoutImplicit)).then
        (compare m (2 ^ f.format.mantissaBitsWithoutImplicit)) = .lt) ↔
        e < (n : Int) - f.format.mantissaBitsWithoutImplicit := by
      rw [ordering_then_eq_lt, int_compare_eq_lt, int_compare_eq_eq, nat_compare_eq_lt]
      exact cmp_mant_pow2_lt_iff hbd (by omega)
    cases hc : (compare e ((n : Int) - f.format.mantissaBitsWithoutImplicit)).then
        (compare m (2 ^ f.format.mantissaBitsWithoutImplicit)) with
    | lt => exact (decide_eq_true (hiff.mpr (hcmp.mp hc))).symm
    | eq | gt =>
      exact (decide_eq_false fun h => by
        have := hcmp.mpr (hiff.mp h); rw [hc] at this; cases this).symm
  · simp only [hn, ↓reduceIte, fcmpLeaf, hu, unpack_floatPosInf f, UnpackedFloat.compare]
    exact (decide_eq_true (finite_absVal_lt_pow2_of_gt_bias hbd (by omega))).symm

private theorem fcmp_lt_hiBound_nonpos (f : Fmt) (n : Nat) (a : BitVec f.width)
    (h : (∃ s, unpackFloat f a = .zero s) ∨
      (∃ m e hm, unpackFloat f a = .finite .negative m e hm)) :
    fcmpLeaf .lt f a (fptouiHiBound f n) = true := by
  dsimp only [fptouiHiBound]
  by_cases hn : n ≤ f.format.exponentBias
  · simp only [hn, ↓reduceIte, fcmpLeaf, unpack_floatPow2 f n hn]
    rcases h with ⟨s, hu⟩ | ⟨m, e, hm, hu⟩ <;> simp [hu, UnpackedFloat.compare]
  · simp only [hn, ↓reduceIte, fcmpLeaf, unpack_floatPosInf f]
    rcases h with ⟨s, hu⟩ | ⟨m, e, hm, hu⟩ <;> simp [hu, UnpackedFloat.compare]

private theorem fcmp_lo_fptosi_simple (f : Fmt) (k : Nat) (a : BitVec f.width) :
    (unpackFloat f a = .infinity .negative →
      fcmpLeaf (fptosiLoCmp f k) f a (fptosiLoBound f k) = false) ∧
    ((∃ s, unpackFloat f a = .zero s) ∨
      (∃ m e hm, unpackFloat f a = .finite .positive m e hm) →
      fcmpLeaf (fptosiLoCmp f k) f a (fptosiLoBound f k) = true) := by
  dsimp only [fptosiLoCmp, fptosiLoBound]
  by_cases hkM : k < f.format.mantissaBitsWithoutImplicit
  · have hnot : ¬ (f.format.mantissaBitsWithoutImplicit ≤ k ∧ k ≤ f.format.exponentBias) := by
      omega
    simp only [hnot, hkM, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun hu => by
          simp [fcmpLeaf, hu, unpack_floatNegPow2Plus1_zero, UnpackedFloat.compare],
        fun h => by rcases h with ⟨s, hu⟩ | ⟨m, e, hm, hu⟩ <;>
          simp [fcmpLeaf, hu, unpack_floatNegPow2Plus1_zero, UnpackedFloat.compare]⟩
    · have hu2 := unpack_floatNegPow2Plus1_pos f k (by omega) hkM
      refine ⟨fun hu => by simp [fcmpLeaf, hu, hu2, UnpackedFloat.compare],
        fun h => by rcases h with ⟨s, hu⟩ | ⟨m, e, hm, hu⟩ <;>
          simp [fcmpLeaf, hu, hu2, UnpackedFloat.compare]⟩
  · by_cases hkb : k ≤ f.format.exponentBias
    · have hge : f.format.mantissaBitsWithoutImplicit ≤ k ∧ k ≤ f.format.exponentBias :=
        ⟨by omega, hkb⟩
      simp only [hge, hkM, ↓reduceIte]
      have hu2 := unpack_floatNegPow2 f k hkb
      refine ⟨fun hu => by simp [fcmpLeaf, hu, hu2, UnpackedFloat.compare],
        fun h => by rcases h with ⟨s, hu⟩ | ⟨m, e, hm, hu⟩ <;>
          simp [fcmpLeaf, hu, hu2, UnpackedFloat.compare]⟩
    · simp only [hkM, hkb, and_false, ↓reduceIte]
      refine ⟨fun hu => by simp [fcmpLeaf, hu, unpack_floatNegInf, UnpackedFloat.compare]; rfl,
        fun h => by rcases h with ⟨s, hu⟩ | ⟨m, e, hm, hu⟩ <;>
          simp [fcmpLeaf, hu, unpack_floatNegInf, UnpackedFloat.compare]⟩

/-- **Exact `fptoui` range theorem** for ALL formats `f : Fmt`, ALL widths `n : Nat`, and ALL
inputs `a : BitVec f.width` (including `-0.5`, `-1.0`, `±0.0`, subnormals, `±∞`, `NaN`). -/
public theorem fptoui_range_exact (f : Fmt) (n : Nat) (a : BitVec f.width) :
    (fcmpLeaf .gt f a (floatNegOne f) && fcmpLeaf .lt f a (fptouiHiBound f n)) =
      match truncToInt (unpackFloat f a) with
      | some z => decide (0 ≤ z ∧ z < (2 ^ n : Int))
      | none => false := by
  have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  cases hu : unpackFloat f a with
  | notANumber => simp [fcmpLeaf, hu, UnpackedFloat.compare, truncToInt]
  | infinity s =>
    cases s with
    | negative => simp [fcmpLeaf, hu, unpack_floatNegOne, UnpackedFloat.compare, truncToInt]
    | positive =>
      have hhi : fcmpLeaf .lt f a (fptouiHiBound f n) = false := by
        dsimp only [fptouiHiBound]
        by_cases hn : n ≤ f.format.exponentBias
        · simp [hn, fcmpLeaf, hu, unpack_floatPow2 f n hn, UnpackedFloat.compare]
        · simp [hn, fcmpLeaf, hu, unpack_floatPosInf, UnpackedFloat.compare]; rfl
      simp [hhi, truncToInt]
  | zero s =>
    have hgt : fcmpLeaf .gt f a (floatNegOne f) = true := by
      simp [fcmpLeaf, hu, unpack_floatNegOne, UnpackedFloat.compare]
    have hpow : (0 : Int) < (2 ^ n : Int) := by exact_mod_cast Nat.two_pow_pos n
    simp [hgt, fcmp_lt_hiBound_nonpos f n a (Or.inl ⟨s, hu⟩), truncToInt, hpow]
  | finite s m e hm =>
    have hbd := unpackFloat_finite_bounds f a s m e hm hu
    cases s with
    | positive =>
      have hgt : fcmpLeaf .gt f a (floatNegOne f) = true := by
        simp [fcmpLeaf, hu, unpack_floatNegOne, UnpackedFloat.compare]
      rw [hgt, Bool.true_and, fcmp_lt_hiBound_finite f n a m e hm hu]
      change decide (finiteAbs m e < 2 ^ n) =
        decide ((0 : Int) ≤ ↑(finiteAbs m e) ∧ (↑(finiteAbs m e) : Int) < 2 ^ n)
      have h0 : (0 : Int) ≤ ↑(finiteAbs m e) := Int.natCast_nonneg _
      have hlt_iff : ((↑(finiteAbs m e) : Int) < (2 ^ n : Int)) ↔ finiteAbs m e < 2 ^ n := by
        exact_mod_cast Iff.rfl
      by_cases h : finiteAbs m e < 2 ^ n
      · simp [h, h0, hlt_iff.mpr h]
      · simp [h, show ¬ ((↑(finiteAbs m e) : Int) < (2 ^ n : Int)) from fun hc => h (hlt_iff.mp hc)]
    | negative =>
      rw [fcmp_lt_hiBound_nonpos f n a (Or.inr ⟨m, e, hm, hu⟩), Bool.and_true]
      change fcmpLeaf .gt f a (floatNegOne f) =
        decide ((0 : Int) ≤ -(↑(finiteAbs m e) : Int) ∧ -(↑(finiteAbs m e) : Int) < 2 ^ n)
      have hav0 : finiteAbs m e = 0 ↔ e < -(f.format.mantissaBitsWithoutImplicit : Int) := by
        have h := finite_pos_lt_pow2_iff hbd 0
        have h0 : (finiteAbs m e < 2 ^ 0) ↔ finiteAbs m e = 0 := by omega
        have he0 : ((0 : Nat) : Int) - f.format.mantissaBitsWithoutImplicit =
            -(f.format.mantissaBitsWithoutImplicit : Int) := by omega
        rw [← h0, h, he0]
      have hcmp : (((compare e (-(f.format.mantissaBitsWithoutImplicit : Int))).then
          (compare m (2 ^ f.format.mantissaBitsWithoutImplicit))).swap = .gt) ↔
          e < -(f.format.mantissaBitsWithoutImplicit : Int) := by
        rw [ordering_then_swap_eq_gt, int_compare_eq_lt, int_compare_eq_eq, nat_compare_eq_lt]
        exact cmp_mant_pow2_lt_iff hbd (by omega)
      have hpow : (0 : Int) < (2 ^ n : Int) := by exact_mod_cast Nat.two_pow_pos n
      dsimp only [fcmpLeaf]; rw [hu, unpack_floatNegOne]; dsimp only [UnpackedFloat.compare]
      cases hc : ((compare e (-(f.format.mantissaBitsWithoutImplicit : Int))).then
          (compare m (2 ^ f.format.mantissaBitsWithoutImplicit))).swap with
      | gt => simp [hav0.mpr (hcmp.mp hc), hpow]
      | lt | eq =>
        have hne : finiteAbs m e ≠ 0 := fun h0 => by
          have := hcmp.mpr (hav0.mp h0); rw [hc] at this; cases this
        have hneg : ¬ ((0 : Int) ≤ -(↑(finiteAbs m e) : Int)) := by omega
        exact (decide_eq_false fun h => hneg h.1).symm

private theorem fcmp_lo_fptosi_neg_finite (f : Fmt) (k : Nat) (a : BitVec f.width)
    (m : Nat) (e : Int) (hm : 0 < m)
    (hu : unpackFloat f a = .finite .negative m e hm) :
    fcmpLeaf (fptosiLoCmp f k) f a (fptosiLoBound f k) = decide (finiteAbs m e ≤ 2 ^ k) := by
  have hbd := unpackFloat_finite_bounds f a .negative m e hm hu
  have hmb := fmt_mant_lt_bias f; have hmp := f.format.hm
  by_cases hkM : k < f.format.mantissaBitsWithoutImplicit
  · have hcmp_op : fptosiLoCmp f k = .gt := by
      dsimp only [fptosiLoCmp]; exact ite_eq_right (by omega)
    have hbd_val : fptosiLoBound f k = floatNegPow2Plus1 f k := by
      dsimp only [fptosiLoBound]; exact ite_eq_left hkM
    rw [hcmp_op, hbd_val]
    by_cases hk0 : k = 0
    · subst hk0
      dsimp only [fcmpLeaf]; rw [hu, unpack_floatNegPow2Plus1_zero]
      dsimp only [UnpackedFloat.compare]
      have h1 : finiteAbs m e ≤ 1 ↔ e < 1 - (f.format.mantissaBitsWithoutImplicit : Int) := by
        have hlt2 := finite_pos_lt_pow2_iff hbd 1
        have hle1 : finiteAbs m e ≤ 1 ↔ finiteAbs m e < 2 ^ 1 := by omega
        rw [hle1, hlt2]; rfl
      have hc_iff : (((compare e (1 - (f.format.mantissaBitsWithoutImplicit : Int))).then
          (compare m (2 ^ f.format.mantissaBitsWithoutImplicit))).swap = .gt) ↔
          e < 1 - (f.format.mantissaBitsWithoutImplicit : Int) := by
        rw [ordering_then_swap_eq_gt, int_compare_eq_lt, int_compare_eq_eq, nat_compare_eq_lt]
        exact cmp_mant_pow2_lt_iff hbd (by omega)
      cases hc : ((compare e (1 - (f.format.mantissaBitsWithoutImplicit : Int))).then
          (compare m (2 ^ f.format.mantissaBitsWithoutImplicit))).swap with
      | gt => exact (decide_eq_true (h1.mpr (hc_iff.mp hc))).symm
      | lt | eq =>
        exact (decide_eq_false fun h => by
          have := hc_iff.mpr (h1.mp h); rw [hc] at this; cases this).symm
    · dsimp only [fcmpLeaf]
      rw [hu, unpack_floatNegPow2Plus1_pos f k (by omega) hkM]
      dsimp only [UnpackedFloat.compare]
      have hle_iff : finiteAbs m e ≤ 2 ^ k ↔
          e < (k : Int) - f.format.mantissaBitsWithoutImplicit ∨
          (e = (k : Int) - f.format.mantissaBitsWithoutImplicit ∧
            m < 2 ^ f.format.mantissaBitsWithoutImplicit +
              2 ^ (f.format.mantissaBitsWithoutImplicit - k)) := by
        rcases hbd with ⟨rfl, hmlt⟩ | ⟨hmge, hmlt, he_lo, he_hi⟩
        · rw [finiteAbs_subnormal_zero hmlt]
          have he_lt : (1 - ↑f.format.exponentBias - ↑f.format.mantissaBitsWithoutImplicit : Int) <
              ↑k - ↑f.format.mantissaBitsWithoutImplicit := by omega
          simp [he_lt]
        · constructor
          · intro hle
            rcases Int.lt_trichotomy e ((k : Int) - f.format.mantissaBitsWithoutImplicit) with
              hlt | heq | hgt
            · exact Or.inl hlt
            · right; refine ⟨heq, ?_⟩
              have heneg : ¬ (0 : Int) ≤ e := by omega
              have hne : (-e).toNat = f.format.mantissaBitsWithoutImplicit - k := by omega
              dsimp only [finiteAbs] at hle; simp only [heneg, ↓reduceIte, hne] at hle
              have hlt1 : m / 2 ^ (f.format.mantissaBitsWithoutImplicit - k) < 2 ^ k + 1 := by
                omega
              have hmul := (Nat.div_lt_iff_lt_mul
                (Nat.two_pow_pos (f.format.mantissaBitsWithoutImplicit - k))).mp hlt1
              rw [Nat.add_mul, ← Nat.pow_add,
                show k + (f.format.mantissaBitsWithoutImplicit - k) =
                  f.format.mantissaBitsWithoutImplicit by omega, Nat.one_mul] at hmul
              exact hmul
            · exfalso
              dsimp only [finiteAbs] at hle
              by_cases he0 : 0 ≤ e
              · simp only [he0, ↓reduceIte] at hle
                have h1 := Nat.le_trans hmge (Nat.le_mul_of_pos_right m (Nat.two_pow_pos e.toNat))
                have h2 : 2 ^ k < 2 ^ f.format.mantissaBitsWithoutImplicit :=
                  Nat.pow_lt_pow_right (by decide) hkM
                omega
              · simp only [he0, ↓reduceIte] at hle
                have h1 : (2 ^ k + 1) * 2 ^ (-e).toNat ≤ m := by
                  have h2 : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
                    rw [Nat.pow_succ, Nat.mul_two]; have := Nat.two_pow_pos k; omega
                  have h3 := Nat.mul_le_mul_right (2 ^ (-e).toNat) h2
                  rw [← Nat.pow_add] at h3
                  exact Nat.le_trans h3
                    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hmge)
                have h4 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (-e).toNat)).mpr h1
                omega
          · rintro (hlt | ⟨rfl, hml⟩)
            · exact Nat.le_of_lt
                ((finite_pos_lt_pow2_iff (Or.inr ⟨hmge, hmlt, he_lo, he_hi⟩) k).mpr hlt)
            · have heneg : ¬ (0 : Int) ≤ (k : Int) - f.format.mantissaBitsWithoutImplicit := by
                omega
              have hne : (-((k : Int) - f.format.mantissaBitsWithoutImplicit)).toNat =
                  f.format.mantissaBitsWithoutImplicit - k := by omega
              dsimp only [finiteAbs]; simp only [heneg, ↓reduceIte, hne]
              have hmul : m < (2 ^ k + 1) * 2 ^ (f.format.mantissaBitsWithoutImplicit - k) := by
                rw [Nat.add_mul, ← Nat.pow_add,
                  show k + (f.format.mantissaBitsWithoutImplicit - k) =
                    f.format.mantissaBitsWithoutImplicit by omega, Nat.one_mul]
                exact hml
              have hdiv := (Nat.div_lt_iff_lt_mul
                (Nat.two_pow_pos (f.format.mantissaBitsWithoutImplicit - k))).mpr hmul
              omega
      have hc_iff : (((compare e ((k : Int) - f.format.mantissaBitsWithoutImplicit)).then
          (compare m (2 ^ f.format.mantissaBitsWithoutImplicit +
            2 ^ (f.format.mantissaBitsWithoutImplicit - k)))).swap = .gt) ↔
          e < (k : Int) - f.format.mantissaBitsWithoutImplicit ∨
          (e = (k : Int) - f.format.mantissaBitsWithoutImplicit ∧
            m < 2 ^ f.format.mantissaBitsWithoutImplicit +
              2 ^ (f.format.mantissaBitsWithoutImplicit - k)) := by
        rw [ordering_then_swap_eq_gt, int_compare_eq_lt, int_compare_eq_eq, nat_compare_eq_lt]
      cases hc : ((compare e ((k : Int) - f.format.mantissaBitsWithoutImplicit)).then
          (compare m (2 ^ f.format.mantissaBitsWithoutImplicit +
            2 ^ (f.format.mantissaBitsWithoutImplicit - k)))).swap with
      | gt => exact (decide_eq_true (hle_iff.mpr (hc_iff.mp hc))).symm
      | lt | eq =>
        exact (decide_eq_false fun h => by
          have := hc_iff.mpr (hle_iff.mp h); rw [hc] at this; cases this).symm
  · by_cases hkb : k ≤ f.format.exponentBias
    · have hcmp_op : fptosiLoCmp f k = .ge := by
        dsimp only [fptosiLoCmp]; exact ite_eq_left ⟨by omega, hkb⟩
      have hbd_val : fptosiLoBound f k = floatNegPow2 f k := by
        dsimp only [fptosiLoBound]; rw [ite_eq_right hkM, ite_eq_left hkb]
      rw [hcmp_op, hbd_val]
      dsimp only [fcmpLeaf]; rw [hu, unpack_floatNegPow2 f k hkb]
      dsimp only [UnpackedFloat.compare]
      have hle_iff : finiteAbs m e ≤ 2 ^ k ↔
          e < (k : Int) - f.format.mantissaBitsWithoutImplicit ∨
          (e = (k : Int) - f.format.mantissaBitsWithoutImplicit ∧
            m ≤ 2 ^ f.format.mantissaBitsWithoutImplicit) := by
        rcases hbd with ⟨rfl, hmlt⟩ | ⟨hmge, hmlt, he_lo, he_hi⟩
        · rw [finiteAbs_subnormal_zero hmlt]
          have he_lt : (1 - ↑f.format.exponentBias - ↑f.format.mantissaBitsWithoutImplicit : Int) <
              ↑k - ↑f.format.mantissaBitsWithoutImplicit := by omega
          simp [he_lt]
        · constructor
          · intro hle
            rcases Int.lt_trichotomy e ((k : Int) - f.format.mantissaBitsWithoutImplicit) with
              hlt | heq | hgt
            · exact Or.inl hlt
            · right; refine ⟨heq, ?_⟩
              have he0 : 0 ≤ e := by omega
              have het : e.toNat = k - f.format.mantissaBitsWithoutImplicit := by omega
              dsimp only [finiteAbs] at hle; simp only [he0, ↓reduceIte, het] at hle
              have hpow : 2 ^ k = 2 ^ f.format.mantissaBitsWithoutImplicit *
                  2 ^ (k - f.format.mantissaBitsWithoutImplicit) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [hpow] at hle
              exact Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos _)
            · exfalso
              have he0 : 0 ≤ e := by omega
              dsimp only [finiteAbs] at hle; simp only [he0, ↓reduceIte] at hle
              have h1 := Nat.mul_le_mul_right (2 ^ e.toNat) hmge
              rw [← Nat.pow_add] at h1
              have h2 : 2 ^ k < 2 ^ (f.format.mantissaBitsWithoutImplicit + e.toNat) :=
                Nat.pow_lt_pow_right (by decide) (by omega)
              omega
          · rintro (hlt | ⟨rfl, hmle⟩)
            · exact Nat.le_of_lt
                ((finite_pos_lt_pow2_iff (Or.inr ⟨hmge, hmlt, he_lo, he_hi⟩) k).mpr hlt)
            · have he0 : 0 ≤ (k : Int) - f.format.mantissaBitsWithoutImplicit := by omega
              have het : ((k : Int) - f.format.mantissaBitsWithoutImplicit).toNat =
                  k - f.format.mantissaBitsWithoutImplicit := by omega
              dsimp only [finiteAbs]; simp only [he0, ↓reduceIte, het]
              have h1 := Nat.mul_le_mul_right (2 ^ (k - f.format.mantissaBitsWithoutImplicit)) hmle
              rw [← Nat.pow_add, show f.format.mantissaBitsWithoutImplicit +
                (k - f.format.mantissaBitsWithoutImplicit) = k by omega] at h1
              exact h1
      have hc_iff : ((((compare e ((k : Int) - f.format.mantissaBitsWithoutImplicit)).then
            (compare m (2 ^ f.format.mantissaBitsWithoutImplicit))).swap = .eq) ∨
          (((compare e ((k : Int) - f.format.mantissaBitsWithoutImplicit)).then
            (compare m (2 ^ f.format.mantissaBitsWithoutImplicit))).swap = .gt)) ↔
          e < (k : Int) - f.format.mantissaBitsWithoutImplicit ∨
          (e = (k : Int) - f.format.mantissaBitsWithoutImplicit ∧
            m ≤ 2 ^ f.format.mantissaBitsWithoutImplicit) := by
        rw [ordering_then_swap_isGE, int_compare_eq_lt, int_compare_eq_eq,
          nat_compare_eq_lt, nat_compare_eq_eq]
        constructor
        · rintro (h | ⟨heq, h1 | h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨heq, by omega⟩
          · exact Or.inr ⟨heq, by omega⟩
        · rintro (h | ⟨heq, hle⟩)
          · exact Or.inl h
          · exact Or.inr ⟨heq, by omega⟩
      cases hc : ((compare e ((k : Int) - f.format.mantissaBitsWithoutImplicit)).then
          (compare m (2 ^ f.format.mantissaBitsWithoutImplicit))).swap with
      | eq => exact (decide_eq_true (hle_iff.mpr (hc_iff.mp (Or.inl hc)))).symm
      | gt => exact (decide_eq_true (hle_iff.mpr (hc_iff.mp (Or.inr hc)))).symm
      | lt =>
        exact (decide_eq_false fun h => by
          rcases hc_iff.mpr (hle_iff.mp h) with h1 | h2
          · rw [hc] at h1; cases h1
          · rw [hc] at h2; cases h2).symm
    · have hcmp_op : fptosiLoCmp f k = .gt := by
        dsimp only [fptosiLoCmp]; exact ite_eq_right (by omega)
      have hbd_val : fptosiLoBound f k = floatNegInf f := by
        dsimp only [fptosiLoBound]; rw [ite_eq_right hkM, ite_eq_right hkb]
      rw [hcmp_op, hbd_val]
      simp only [fcmpLeaf, hu, unpack_floatNegInf, UnpackedFloat.compare]
      exact (decide_eq_true (Nat.le_of_lt (finite_absVal_lt_pow2_of_gt_bias hbd (by omega)))).symm

/-- **Exact `fptosi` range theorem** for ALL formats `f : Fmt`, ALL `k : Nat` (`n = k + 1`), and
ALL inputs `a : BitVec f.width`. -/
public theorem fptosi_range_exact (f : Fmt) (k : Nat) (a : BitVec f.width) :
    (fcmpLeaf (fptosiLoCmp f k) f a (fptosiLoBound f k) &&
        fcmpLeaf .lt f a (fptouiHiBound f k)) =
      match truncToInt (unpackFloat f a) with
      | some z => decide (-(2 ^ k : Int) ≤ z ∧ z < (2 ^ k : Int))
      | none => false := by
  have hlo := fcmp_lo_fptosi_simple f k a
  cases hu : unpackFloat f a with
  | notANumber =>
    have hcm : fptosiLoCmp f k = .ge ∨ fptosiLoCmp f k = .gt := by
      dsimp only [fptosiLoCmp]; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcm with h | h <;> simp [h, fcmpLeaf, hu, UnpackedFloat.compare, truncToInt]
  | infinity s =>
    cases s with
    | negative => simp [hlo.1 hu, truncToInt]
    | positive =>
      have hhi : fcmpLeaf .lt f a (fptouiHiBound f k) = false := by
        dsimp only [fptouiHiBound]
        by_cases hk : k ≤ f.format.exponentBias
        · simp [hk, fcmpLeaf, hu, unpack_floatPow2 f k hk, UnpackedFloat.compare]
        · simp [hk, fcmpLeaf, hu, unpack_floatPosInf, UnpackedFloat.compare]; rfl
      simp [hhi, truncToInt]
  | zero s =>
    have hp : (0 : Int) < (2 ^ k : Int) := by exact_mod_cast Nat.two_pow_pos k
    simp [hlo.2 (Or.inl ⟨s, hu⟩), fcmp_lt_hiBound_nonpos f k a (Or.inl ⟨s, hu⟩), truncToInt,
      show -(2 ^ k : Int) ≤ 0 ∧ (0 : Int) < 2 ^ k by omega]
  | finite s m e hm =>
    cases s with
    | positive =>
      rw [hlo.2 (Or.inr ⟨m, e, hm, hu⟩), Bool.true_and, fcmp_lt_hiBound_finite f k a m e hm hu]
      change decide (finiteAbs m e < 2 ^ k) =
        decide (-(2 ^ k : Int) ≤ ↑(finiteAbs m e) ∧ (↑(finiteAbs m e) : Int) < 2 ^ k)
      have hp : (0 : Int) ≤ (2 ^ k : Int) := by exact_mod_cast Nat.zero_le (2 ^ k)
      have hlo0 : -(2 ^ k : Int) ≤ ↑(finiteAbs m e) := by omega
      have hlt_iff : ((↑(finiteAbs m e) : Int) < (2 ^ k : Int)) ↔ finiteAbs m e < 2 ^ k := by
        exact_mod_cast Iff.rfl
      by_cases h : finiteAbs m e < 2 ^ k
      · simp [h, hlo0, hlt_iff.mpr h]
      · simp [h, show ¬ ((↑(finiteAbs m e) : Int) < (2 ^ k : Int)) from fun hc => h (hlt_iff.mp hc)]
    | negative =>
      rw [fcmp_lt_hiBound_nonpos f k a (Or.inr ⟨m, e, hm, hu⟩), Bool.and_true,
        fcmp_lo_fptosi_neg_finite f k a m e hm hu]
      change decide (finiteAbs m e ≤ 2 ^ k) =
        decide (-(2 ^ k : Int) ≤ -(↑(finiteAbs m e) : Int) ∧ -(↑(finiteAbs m e) : Int) < 2 ^ k)
      have hp : (0 : Int) < (2 ^ k : Int) := by exact_mod_cast Nat.two_pow_pos k
      have hhi0 : -(↑(finiteAbs m e) : Int) < (2 ^ k : Int) := by omega
      have hle_iff : (-(2 ^ k : Int) ≤ -(↑(finiteAbs m e) : Int)) ↔ finiteAbs m e ≤ 2 ^ k := by
        have : ((↑(finiteAbs m e) : Int) ≤ (2 ^ k : Int)) ↔ finiteAbs m e ≤ 2 ^ k := by
          exact_mod_cast Iff.rfl
        omega
      by_cases h : finiteAbs m e ≤ 2 ^ k
      · simp [h, hhi0, hle_iff.mpr h]
      · simp [h, show ¬ (-(2 ^ k : Int) ≤ -(↑(finiteAbs m e) : Int)) from
          fun hc => h (hle_iff.mp hc)]


#assert_std3 floatNegOne
#assert_std3 floatPosInf
#assert_std3 floatNegInf
#assert_std3 floatPow2
#assert_std3 floatNegPow2
#assert_std3 floatNegPow2Plus1
#assert_std3 fptouiHiBound
#assert_std3 fptosiLoCmp
#assert_std3 fptosiLoBound
#assert_std3 isFloatNaN_packFloat
#assert_std3 round_isNaN_false
#assert_std3 fcmpLeaf_ord_self
#assert_std3 fptoui_range_exact
#assert_std3 fptosi_range_exact

end LeanQbe.T.Native
