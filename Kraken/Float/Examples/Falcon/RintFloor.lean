module

public import Kraken.Float.NondetNormalFloat.Lemmas
public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetFlushFloat
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Falcon `fpr_rint` & `fpr_floor` (`fpr.h:572–649`)

Machine-checked proofs of Thomas Pornin's constant-time branchless `fpr_rint` and `fpr_floor`
from the official Falcon NIST reference implementation (`Falcon-impl-20211101/fpr.h`, lines
572–649), verified against `NondetNormalFloat` (simultaneously across all 6 IEEE 754 rounding
modes and all 65,536 x86-64 MXCSR × 2,048 `AHP=0` AArch64 FPCR states, plus `FALCON_FPEMU` FTZ):

- `fpr_rint_faithful`: For every finite `x : F64` (including subnormals) with
  `-(2^63) ≤ qx ≤ 2^63 - 2^12`, `fpr_rint x` returns a signed 64-bit integer `r` satisfying
  faithful integer rounding (`r.toInt = qx.floor ∨ r.toInt = qx.ceil`) AND exactness on every
  integer input (`qx = (k : Rat) → r.toInt = k`), with zero UB / non-trapping mask isolation.
- `fpr_rint_half_nondet`: On `x = 0.5`, directed rounding (`RUP`/`RDN`) allows both `0` and `1`
  (`WP.Allows (fpr_rint f64Half) 0#64 ∧ WP.Allows (fpr_rint f64Half) 1#64`), demonstrating why
  RNE is still needed for Falcon KAT reproducibility.
- `fpr_floor_exact_normal`: For every normal-or-zero `x : F64` with `|qx| ≤ 2^53`, `fpr_floor x`
  returns exact `qx.floor` across all 6 rounding modes and all DAZ/FTZ states.
- `fpr_floor_subnormal_daz_hazard`: On `negMinSub = -2^(-1074)`, `NondetFlushFloat` (`DAZ = 1`)
  returns `0 ≠ (-2^(-1074)).floor = -1`, whereas `NondetFloat` (`DAZ = 0`) returns exact `-1`.
-/

namespace Falcon.RintFloor

open NondetFloatCore hiding Format
open NondetNormalFloat
open WPTactic

/-! ## IEEE 754 `binary64` Constants -/

def f64One : F64 := ⟨0x3ff0000000000000#64⟩
def f64Half : F64 := ⟨0x3fe0000000000000#64⟩
def f64Two52 : F64 := ⟨0x4330000000000000#64⟩
def negMinSub : F64 := ⟨0x8000000000000001#64⟩

private theorem rat_two_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)

private theorem rat_two_zpow_lt_of_lt {e1 e2 : Int} (h : e1 < e2) :
    (2 : Rat) ^ e1 < (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  rw [show e2 = e1 + (k : Int) by omega, Rat.zpow_add (by decide)]
  have h1 : (1 : Rat) < (2 : Rat) ^ (k : Int) := by
    rw [Rat.zpow_natCast]
    simpa [Rat.natCast_pow] using Rat.natCast_lt_natCast.mpr (Nat.one_lt_two_pow (by omega : k ≠ 0))
  simpa using Rat.mul_lt_mul_of_pos_left h1 (rat_two_zpow_pos e1)

private theorem rat_two_zpow_le_of_le {e1 e2 : Int} (h : e1 ≤ e2) :
    (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 :=
  if heq : e1 = e2 then heq ▸ Rat.le_refl else Rat.le_of_lt (rat_two_zpow_lt_of_lt (by omega))

private theorem f64_normVal_eval (w : BitVec 64) (s : Bool) (e m : Nat)
    (hs : (Bits.mk (f := Float.Model.Format.binary64) w).sign = s)
    (he : (Bits.mk (f := Float.Model.Format.binary64) w).exp.toNat = e)
    (hm : (Bits.mk (f := Float.Model.Format.binary64) w).mant.toNat = m)
    (he0 : e ≠ 0) (he1 : e ≠ 2047) :
    (Bits.mk (f := Float.Model.Format.binary64) w).normVal? =
      some (.fin s (let mag := ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 1075)
                    if s then -mag else mag)) := by
  have hne1 : ((Bits.mk (f := Float.Model.Format.binary64) w).exp == -1#_) = false := by
    simp [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, he,
      Float.Model.Format.binary64]; omega
  have hne0 : ((Bits.mk (f := Float.Model.Format.binary64) w).exp == 0#_) = false := by
    simp [beq_eq_false_iff_ne, ← BitVec.toNat_inj, he]; omega
  have hbias : ((e : Int) - (Float.Model.Format.binary64.exponentBias : Int) -
      (Float.Model.Format.binary64.mantissaBitsWithoutImplicit : Int)) = (e : Int) - 1075 := by
    change (e : Int) - 1023 - 52 = (e : Int) - 1075; omega
  simp only [Bits.normVal?, hne1, hne0, Bool.false_eq_true, ↓reduceIte, hs, he, hm, hbias]

private theorem f64_normVal_pow2 (w : BitVec 64) (s : Bool) (e : Nat)
    (hs : (Bits.mk (f := Float.Model.Format.binary64) w).sign = s)
    (he : (Bits.mk (f := Float.Model.Format.binary64) w).exp.toNat = e)
    (hm : (Bits.mk (f := Float.Model.Format.binary64) w).mant.toNat = 0)
    (he0 : e ≠ 0) (he1 : e ≠ 2047) :
    (Bits.mk (f := Float.Model.Format.binary64) w).normVal? =
      some (.fin s (if s then -((2 : Rat) ^ ((e : Int) - 1023)) else (2 : Rat) ^ ((e : Int) - 1023))) := by
  rw [f64_normVal_eval w s e 0 hs he hm he0 he1]
  have hmag : ((2 ^ 52 + 0 : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 1075) = (2 : Rat) ^ ((e : Int) - 1023) := by
    rw [Nat.add_zero, Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]
    congr 1; omega
  simp only [hmag]

theorem f64One_normVal? : f64One.normVal? = some (.fin false 1) := by
  rw [f64One, f64_normVal_pow2 _ false 1023 (by decide) (by decide) (by decide) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, show ((1023 : Nat) : Int) - 1023 = 0 by omega, Rat.zpow_zero]

theorem f64One_toNormalRat? : f64One.toNormalRat? = some 1 := by
  simp [Bits.toNormalRat?, f64One_normVal?]

theorem f64Half_normVal? : f64Half.normVal? = some (.fin false (1 / 2)) := by
  rw [f64Half, f64_normVal_pow2 _ false 1022 (by decide) (by decide) (by decide) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, show ((1022 : Nat) : Int) - 1023 = -1 by omega,
    Rat.zpow_neg, Rat.zpow_one, Option.some.injEq, Val.fin.injEq, true_and]; grind

theorem f64Half_toNormalRat? : f64Half.toNormalRat? = some (1 / 2) := by
  simp [Bits.toNormalRat?, f64Half_normVal?]

theorem f64Two52_normVal? : f64Two52.normVal? = some (.fin false (2 ^ 52 : Rat)) := by
  rw [f64Two52, f64_normVal_pow2 _ false 1075 (by decide) (by decide) (by decide) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, show ((1075 : Nat) : Int) - 1023 = ((52 : Nat) : Int) by omega,
    Rat.zpow_natCast]

theorem f64Two52_toNormalRat? : f64Two52.toNormalRat? = some (2 ^ 52 : Rat) := by
  simp [Bits.toNormalRat?, f64Two52_normVal?]

theorem negMinSub_sign : negMinSub.sign = true := by decide
theorem negMinSub_mant : negMinSub.mant.toNat = 1 := by decide

theorem negMinSub_normVal? : negMinSub.normVal? = none := by
  have h1 : (negMinSub.exp == -1#_) = false := by decide
  have h2 : (negMinSub.exp == 0#_) = true := by decide
  have h3 : (negMinSub.mant == 0#_) = false := by decide
  simp only [Bits.normVal?, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

theorem negMinSub_val : negMinSub.val = .fin true (-(2 : Rat) ^ (-1074 : Int)) := by
  have h1 : (negMinSub.exp == -1#_) = false := by decide
  have h2 : (negMinSub.exp == 0#_) = true := by decide
  have hexp : Float.Model.Format.binary64.minExponent = (-1074 : Int) := by decide
  have h1eq : ((1 : Nat) : Rat) = 1 := rfl
  simp only [Bits.val, h1, h2, Bool.false_eq_true, ↓reduceIte, negMinSub_sign, negMinSub_mant,
    hexp, h1eq, Rat.one_mul]

theorem negMinSub_toRat? : negMinSub.toRat? = some (-(2 : Rat) ^ (-1074 : Int)) := by
  rw [Bits.toRat?, negMinSub_val]

/-! ## Pure Native-CPS Transcriptions (`fpr.h:592–649`) -/

/-- Constant-time branchless `fpr_rint(x)` (`fpr.h:592–629`) in `NondetNormalFloat`. -/
def fpr_rint (x : F64) : WP (BitVec 64) := fun Q =>
  sub x f64One fun x_m1 =>
  toIntTrunc true 64 x_m1 fun sx =>
  toIntTrunc true 64 x fun tx =>
  add x f64Two52 fun x_p52 =>
  toIntTrunc true 64 x_p52 fun rp0 =>
  let rp : BitVec 64 := rp0 - BitVec.ofInt 64 (2 ^ 52)
  sub x f64Two52 fun x_m52 =>
  toIntTrunc true 64 x_m52 fun rn0 =>
  let rn : BitVec 64 := rn0 + BitVec.ofInt 64 (2 ^ 52)
  let m1 : BitVec 64 := BitVec.sshiftRight sx 63
  let rn1 : BitVec 64 := rn &&& m1
  let rp1 : BitVec 64 := rp &&& ~~~m1
  let ub : BitVec 32 := (tx >>> 52).truncate 32
  let cond : BitVec 32 := (((ub + 1#32) &&& 0xFFF#32) - 2#32) >>> 31
  let m2 : BitVec 64 := -(cond.zeroExtend 64)
  let rp2 : BitVec 64 := rp1 &&& m2
  let rn2 : BitVec 64 := rn1 &&& m2
  let tx2 : BitVec 64 := tx &&& ~~~m2
  Q (tx2 ||| rn2 ||| rp2)

/-- Constant-time `fpr_floor(x)` (`fpr.h:633–649`) in `NondetNormalFloat`. -/
def fpr_floor (x : F64) : WP (BitVec 64) := fun Q =>
  toIntTrunc true 64 x fun r =>
  ofInt (f := Float.Model.Format.binary64) r.toInt fun rf =>
  cmpPred .lt x rf fun lt =>
  Q (r - if lt then 1#64 else 0#64)

/-- `fpr_floor(x)` in `NondetFlushFloat` (`DAZ = FTZ = 1`). -/
def fpr_floorFlush (x : F64) : WP (BitVec 64) := fun Q =>
  NondetFlushFloat.toIntTrunc true 64 x fun r =>
  NondetFlushFloat.ofInt (f := Float.Model.Format.binary64) r.toInt fun rf =>
  NondetFlushFloat.cmpPred .lt x rf fun lt =>
  Q (r - if lt then 1#64 else 0#64)

/-- `fpr_floor(x)` in `NondetFloat` (`DAZ = FTZ = 0`, gradual underflow). -/
def fpr_floorFloat (x : F64) : WP (BitVec 64) := fun Q =>
  NondetFloat.toIntTrunc true 64 x fun r =>
  NondetFloat.ofInt (f := Float.Model.Format.binary64) r.toInt fun rf =>
  NondetFloat.cmpPred .lt x rf fun lt =>
  Q (r - if lt then 1#64 else 0#64)

theorem fpr_rint_mono (x : F64) {Q Q' : BitVec 64 → Prop} (h : ∀ r, Q r → Q' r) :
    fpr_rint x Q → fpr_rint x Q' := by
  wp_mono

theorem fpr_floor_mono (x : F64) {Q Q' : BitVec 64 → Prop} (h : ∀ r, Q r → Q' r) :
    fpr_floor x Q → fpr_floor x Q' := by
  wp_mono

/-! ## Helper Lemmas for `binary64` `NormalRep`, `Rat.floor`/`ceil`, `WP`, and `BitVec 64` Masks -/

private theorem f64One_neg_normVal? : f64One.neg.normVal? = some (.fin true (-1)) := by
  have h := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp (WPTactic.bits_neg_toNormalRat? f64One_toNormalRat?)
  rwa [show f64One.neg.sign = true by decide] at h

private theorem f64Two52_neg_normVal? : f64Two52.neg.normVal? = some (.fin true (-(2 ^ 52 : Rat))) := by
  have h := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp (WPTactic.bits_neg_toNormalRat? f64Two52_toNormalRat?)
  rwa [show f64Two52.neg.sign = true by decide] at h

private theorem two52_cast : ((2 ^ 52 : Int) : Rat) = (2 ^ 52 : Rat) := by
  rw [Rat.intCast_pow, Rat.intCast_ofNat]

private theorem wp_realize_const {f : Float.Model.Format} {id : Ideal} {Q : Bits f → Prop}
    (h : ∀ r, Q r) : realize f id Q := by
  cases id with | nan | fin _ _ | sqrt _ => exact fun r _ => h r | inf _ => exact h _

private theorem wp_add_const {x y : F64} {Q : F64 → Prop} (h : ∀ r, Q r) : add x y Q :=
  fun _ _ _ _ => wp_realize_const h

private theorem wp_sub_const {x y : F64} {Q : F64 → Prop} (h : ∀ r, Q r) : sub x y Q :=
  fun _ _ _ _ => wp_realize_const h

private theorem wp_toIntTrunc_const {x : F64} {Q : BitVec 64 → Prop} (h : ∀ r, Q r) :
    toIntTrunc true 64 x Q := fun v _ => by
  cases v with
  | nan | inf _ => exact h
  | fin _ _ => intro _ _; split; exact h _; exact h

private theorem inRange64 {t : Int} (h1 : -(2 ^ 63 : Int) ≤ t) (h2 : t < 2 ^ 63) :
    InRange true 64 t := by simp [InRange]; omega

private theorem normalRep_int64 (m : Int) (hm : -(2 ^ 53 : Int) ≤ m ∧ m ≤ (2 ^ 53 : Int)) :
    NormalRep Float.Model.Format.binary64 (m : Rat) := by
  simpa using WPTactic.normalRep_int_zpow Float.Model.Format.binary64 m 0
    (by simp [WPTactic.Bnd, Float.Model.Format.mantissaBits]; omega) (by decide) (by decide)

private theorem normalRep_half_int (m : Int) (hm : -(2 ^ 53 : Int) ≤ m ∧ m ≤ (2 ^ 53 : Int)) :
    NormalRep Float.Model.Format.binary64 ((m : Rat) * (2 : Rat) ^ (-1 : Int)) :=
  WPTactic.normalRep_int_zpow Float.Model.Format.binary64 m (-1)
    (by simp [WPTactic.Bnd, Float.Model.Format.mantissaBits]; omega) (by decide) (by decide)

private theorem normalRep_negOne_plus_eps :
    NormalRep Float.Model.Format.binary64 (-1 + (2 : Rat) ^ (-53 : Int)) := by
  have h := WPTactic.normalRep_int_zpow Float.Model.Format.binary64 (-(2 ^ 53 : Int) + 1) (-53)
    (by simp [WPTactic.Bnd, Float.Model.Format.mantissaBits]) (by decide) (by decide)
  rwa [show (((-(2 ^ 53 : Int) + 1 : Int) : Rat) * (2 : Rat) ^ (-53 : Int)) = -1 + (2 : Rat) ^ (-53 : Int) by
    rw [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_one,
      Rat.add_mul, Rat.neg_mul, Rat.one_mul, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]; simp] at h

private theorem rat_floor_eq {q : Rat} {k : Int} (h1 : (k : Rat) ≤ q) (h2 : q < ((k + 1 : Int) : Rat)) :
    q.floor = k := by
  have := Rat.le_floor_iff.mpr h1; have := Rat.floor_lt_iff.mpr h2; omega

private theorem rat_ceil_eq {q : Rat} {k : Int} (h1 : ((k - 1 : Int) : Rat) < q) (h2 : q ≤ (k : Rat)) :
    q.ceil = k := by
  have := Rat.lt_ceil_iff.mpr h1; have := Rat.ceil_le_iff.mpr h2; omega

private theorem rat_ne_int_of_Ioo {q : Rat} {k m : Int}
    (h1 : (k : Rat) < q) (h2 : q < ((k + 1 : Int) : Rat)) (hm : q = (m : Rat)) : False := by
  have := Rat.intCast_lt_intCast.mp (hm ▸ h1)
  have := Rat.intCast_lt_intCast.mp (hm ▸ h2); omega

private theorem rat_ceil_eq_floor_or_succ (q : Rat) :
    q.ceil = q.floor ∨ q.ceil = q.floor + 1 := by
  have := Rat.floor_le q; have := Rat.lt_floor_add_one q
  have : q ≤ (q.ceil : Rat) := Rat.le_ceil; have : (q.ceil : Rat) < q + 1 := Rat.ceil_lt
  have := Rat.intCast_le_intCast.mp (show (q.floor : Rat) ≤ q.ceil by grind)
  have := Rat.intCast_lt_intCast.mp (show (q.ceil : Rat) < ((q.floor + 2 : Int) : Rat) by rw [Rat.intCast_add]; grind)
  omega

private theorem rat_trunc_of_int (k : Int) : ratTrunc (k : Rat) = k := by
  unfold ratTrunc; split <;> simp

private theorem rat_trunc_mono {a b : Rat} (h : a ≤ b) : ratTrunc a ≤ ratTrunc b := by
  unfold ratTrunc; split <;> split
  · exact Rat.floor_monotone h
  · grind
  · have := Rat.ceil_le_iff.mpr (show a ≤ (0 : Int) by grind)
    have := Rat.le_floor_iff.mpr (show (0 : Int) ≤ b by grind); omega
  · exact Rat.ceil_le_iff.mpr (by have : b ≤ (b.ceil : Rat) := Rat.le_ceil; grind)

private theorem rat_trunc_eq_of_Ioo_neg {q : Rat} {k : Int} (hk : k < 0)
    (h1 : (k : Rat) < q) (h2 : q ≤ ((k + 1 : Int) : Rat)) : ratTrunc q = k + 1 := by
  by_cases hq : 0 ≤ q
  · have : ((k + 1 : Int) : Rat) ≤ (0 : Int) := Rat.intCast_le_intCast.mpr (by omega)
    have hq0 : q = 0 := by grind
    have hk0 : k + 1 = 0 := Rat.intCast_inj.mp (by grind : ((k + 1 : Int) : Rat) = ((0 : Int) : Rat))
    rw [hq0, show (0 : Rat) = ((0 : Int) : Rat) from rfl, rat_trunc_of_int]; omega
  · unfold ratTrunc; simp only [hq, ↓reduceIte]
    exact rat_ceil_eq (by rw [Int.add_sub_cancel]; exact h1) h2

/-- Unified interval-bracketing step rule for `toIntTrunc true 64` after a `Rounds` step. -/
private theorem toIntTrunc_of_rounds_Icc {q lo hi : Rat} {loI hiI : Int}
    {x : F64} {zs : Option Bool} {Q : BitVec 64 → Prop}
    (hlo_rep : NormalRep Float.Model.Format.binary64 lo)
    (hhi_rep : NormalRep Float.Model.Format.binary64 hi)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hloI : (loI : Rat) ≤ lo) (hhiI : hi ≤ (hiI : Rat))
    (hlo_rng : -(2 ^ 63 : Int) ≤ loI) (hhi_rng : hiI < 2 ^ 63)
    (hr : Rounds Float.Model.Format.binary64 q zs x)
    (hQ : ∀ qv : Rat, InVal x (.fin x.sign qv) → lo ≤ qv → qv ≤ hi →
      loI ≤ ratTrunc qv → ratTrunc qv ≤ hiI → Q (BitVec.ofInt 64 (ratTrunc qv))) :
    toIntTrunc true 64 x Q := by
  intro v hv
  obtain ⟨qv, rfl, hqv1, hqv2⟩ := Rounds.mem_Icc hlo_rep hhi_rep hqlo hqhi hr v hv
  intro t ht; rw [IntRnd.trunc] at ht; subst ht
  have ht1 : loI ≤ ratTrunc qv := rat_trunc_of_int loI ▸ rat_trunc_mono (Rat.le_trans hloI hqv1)
  have ht2 : ratTrunc qv ≤ hiI := rat_trunc_of_int hiI ▸ rat_trunc_mono (Rat.le_trans hqv2 hhiI)
  have hin : InRange true 64 (ratTrunc qv) := inRange64 (by omega) (by omega)
  simp only [hin, ↓reduceIte]
  exact hQ qv hv hqv1 hqv2 ht1 ht2

/-- Every `binary64` float with `|q| ≥ 2^52` is an exact integer. -/
private theorem binary64_large_is_int {x : F64} {q : Rat}
    (hx : x.toNormalRat? = some q) (hge : (2 ^ 52 : Rat) ≤ q.abs) :
    ∃ k : Int, q = (k : Rat) := by
  have hv := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp hx
  unfold Bits.normVal? at hv
  split at hv
  · split at hv <;> cases hv
  · split at hv
    · split at hv
      · simp only [Option.some.injEq, Val.fin.injEq, true_and] at hv; subst hv
        have : (0 : Rat) < (2 ^ 52 : Rat) := by rw [← Rat.zpow_natCast]; exact rat_two_zpow_pos _
        grind [Rat.abs]
      · cases hv
    · simp only [Option.some.injEq, Val.fin.injEq, true_and] at hv; subst hv
      have hm_lt : x.mant.toNat < 2 ^ 52 := x.mant.isLt
      have hbias : ((x.exp.toNat : Int) - (Float.Model.Format.binary64.exponentBias : Int) -
          (Float.Model.Format.binary64.mantissaBitsWithoutImplicit : Int)) = (x.exp.toNat : Int) - 1075 := by
        change (x.exp.toNat : Int) - 1023 - 52 = (x.exp.toNat : Int) - 1075; omega
      rw [hbias] at hge ⊢
      have hexp_ge : 1075 ≤ x.exp.toNat := by
        by_cases h : 1075 ≤ x.exp.toNat
        · exact h
        · have hpos := rat_two_zpow_pos ((x.exp.toNat : Int) - 1075)
          have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (show 2 ^ 52 + x.mant.toNat < 2 ^ 53 by omega)) hpos
          have := Rat.mul_le_mul_of_nonneg_left (rat_two_zpow_le_of_le (show (x.exp.toNat : Int) - 1075 ≤ -1 by omega)) (Rat.natCast_nonneg (a := 2 ^ 53))
          have : ((2 ^ 53 : Nat) : Rat) * (2 : Rat) ^ (-1 : Int) = (2 ^ 52 : Rat) := by
            rw [Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide),
              show ((53 : Nat) : Int) + -1 = ((52 : Nat) : Int) by omega, Rat.zpow_natCast]
          have := Rat.mul_nonneg (a := ((2 ^ 52 + x.mant.toNat : Nat) : Rat)) Rat.natCast_nonneg (Rat.le_of_lt hpos)
          cases x.sign <;> grind [Rat.abs]
      let n : Int := ((2 ^ 52 + x.mant.toNat) * 2 ^ (x.exp.toNat - 1075) : Nat)
      refine ⟨if x.sign then -n else n, ?_⟩
      have hn : ((2 ^ 52 + x.mant.toNat : Nat) : Rat) * (2 : Rat) ^ ((x.exp.toNat : Int) - 1075) = (n : Rat) := by
        rw [show (x.exp.toNat : Int) - 1075 = ((x.exp.toNat - 1075 : Nat) : Int) by omega, Rat.zpow_natCast]
        simp [n, Rat.intCast_natCast]
      rw [hn]; cases x.sign <;> simp

private theorem sshiftRight63_eq (sx : BitVec 64) :
    BitVec.sshiftRight sx 63 = if sx.toInt < 0 then -1#64 else 0#64 := by
  have hlt : sx.toInt < 0 ↔ sx.msb = true := by rw [BitVec.msb_eq_toInt]; simp
  simp only [hlt]; apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_sshiftRight]
  cases hmsb : sx.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getElem_zero]
    split
    · have hi0 : i = 0 := by omega
      subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hmsb
    · rfl
  · simp only [↓reduceIte, show (-1#64) = BitVec.allOnes 64 by decide, BitVec.getElem_allOnes]
    split
    · have hi0 : i = 0 := by omega
      subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hmsb
    · rfl

private theorem rint_range_mask (tx : BitVec 64) :
    let ub : BitVec 32 := (tx >>> 52).truncate 32
    let cond : BitVec 32 := (((ub + 1#32) &&& 0xFFF#32) - 2#32) >>> 31
    let m2 : BitVec 64 := -(cond.zeroExtend 64)
    m2 = if -(2 ^ 52 : Int) ≤ tx.toInt ∧ tx.toInt < (2 ^ 52 : Int) then -1#64 else 0#64 := by
  dsimp only
  have htx_lt : tx.toNat < 2 ^ 64 := tx.isLt
  have hub_nat : ((tx >>> 52).truncate 32).toNat = tx.toNat / 2 ^ 52 := by
    simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have h1 : (((((tx >>> 52).truncate 32) + 1#32) &&& 0xFFF#32)).toNat = (tx.toNat / 2 ^ 52 + 1) % 4096 := by
    rw [BitVec.toNat_and, BitVec.toNat_add, hub_nat,
      show (tx.toNat / 2 ^ 52 + (1#32).toNat) % 2 ^ 32 = tx.toNat / 2 ^ 52 + 1 by rw [BitVec.toNat_ofNat]; omega,
      show (0xFFF#32).toNat = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hcond : (((((tx >>> 52).truncate 32 + 1#32) &&& 0xFFF#32) - 2#32) >>> 31) =
      if tx.toNat / 2 ^ 52 = 0 ∨ tx.toNat / 2 ^ 52 = 4095 then 1#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, h1]
    split <;> (simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega)
  have hiff : (-(2 ^ 52 : Int) ≤ tx.toInt ∧ tx.toInt < (2 ^ 52 : Int)) ↔
      (tx.toNat / 2 ^ 52 = 0 ∨ tx.toNat / 2 ^ 52 = 4095) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  simp only [hcond, hiff]; split <;> decide

private theorem rint_mask_eval (tx sx rp0 rn0 : BitVec 64) :
    let rp : BitVec 64 := rp0 - BitVec.ofInt 64 (2 ^ 52)
    let rn : BitVec 64 := rn0 + BitVec.ofInt 64 (2 ^ 52)
    let m1 : BitVec 64 := BitVec.sshiftRight sx 63
    let rn1 : BitVec 64 := rn &&& m1
    let rp1 : BitVec 64 := rp &&& ~~~m1
    let ub : BitVec 32 := (tx >>> 52).truncate 32
    let cond : BitVec 32 := (((ub + 1#32) &&& 0xFFF#32) - 2#32) >>> 31
    let m2 : BitVec 64 := -(cond.zeroExtend 64)
    let rp2 : BitVec 64 := rp1 &&& m2
    let rn2 : BitVec 64 := rn1 &&& m2
    let tx2 : BitVec 64 := tx &&& ~~~m2
    (tx2 ||| rn2 ||| rp2) =
      if -(2 ^ 52 : Int) ≤ tx.toInt ∧ tx.toInt < (2 ^ 52 : Int) then
        if sx.toInt < 0 then rn0 + BitVec.ofInt 64 (2 ^ 52)
        else rp0 - BitVec.ofInt 64 (2 ^ 52)
      else tx := by
  dsimp only; rw [rint_range_mask tx, sshiftRight63_eq sx]
  split
  · split <;> simp only [show (-1#64) = BitVec.allOnes 64 by decide, show ~~~(0#64) = BitVec.allOnes 64 by decide,
      show ~~~(BitVec.allOnes 64) = 0#64 by decide, BitVec.and_zero, BitVec.and_allOnes, BitVec.or_zero, BitVec.zero_or]
  · simp only [show ~~~(0#64) = BitVec.allOnes 64 by decide, BitVec.and_zero, BitVec.and_allOnes, BitVec.or_zero]

private theorem bv64_toInt_ofInt {t : Int} (h : InRange true 64 t) : (BitVec.ofInt 64 t).toInt = t := by
  simp only [InRange, ↓reduceIte] at h
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_ofInt_sub_toInt {a b : Int}
    (ha : InRange true 64 a) (hb : InRange true 64 b) (hab : InRange true 64 (a - b)) :
    (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt = a - b := by
  rw [BitVec.toInt_sub, bv64_toInt_ofInt ha, bv64_toInt_ofInt hb]
  simp only [InRange, ↓reduceIte] at hab; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_ofInt_add_toInt {a b : Int}
    (ha : InRange true 64 a) (hb : InRange true 64 b) (hab : InRange true 64 (a + b)) :
    (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt = a + b := by
  rw [BitVec.toInt_add, bv64_toInt_ofInt ha, bv64_toInt_ofInt hb]
  simp only [InRange, ↓reduceIte] at hab; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem finite_val_inVal {a : F64} {qx : Rat} (h : a.toRat? = some qx) :
    (a.toNormalRat? = some qx ∧ ∀ v, InVal a v ↔ v = .fin a.sign qx) ∨
    (a.isSubnormal = true ∧
      ((a.sign = false ∧ 0 < qx ∧ qx < minNormal Float.Model.Format.binary64 ∧
        ∀ v, InVal a v → ∃ q, v = .fin false q ∧ 0 ≤ q ∧ q < minNormal Float.Model.Format.binary64) ∨
       (a.sign = true ∧ -minNormal Float.Model.Format.binary64 < qx ∧ qx < 0 ∧
        ∀ v, InVal a v → ∃ q, v = .fin true q ∧ -minNormal Float.Model.Format.binary64 < q ∧ q ≤ 0))) := by
  have hval : a.val = .fin a.sign qx := by grind [Bits.toRat?, Bits.val]
  unfold Bits.val at hval
  by_cases he1 : (a.exp == -1#_) = true
  · simp only [he1, ↓reduceIte] at hval; split at hval <;> cases hval
  · simp only [he1, Bool.false_eq_true, ↓reduceIte] at hval
    by_cases he0 : (a.exp == 0#_) = true
    · simp only [he0, ↓reduceIte] at hval
      by_cases hm0 : (a.mant == 0#_) = true
      · left
        have hm0_nat : a.mant.toNat = 0 := by rw [beq_iff_eq.mp hm0]; rfl
        have hq0 : qx = 0 := by cases hval; cases a.sign <;> simp [hm0_nat]
        have hnv : a.normVal? = some (.fin a.sign qx) := by
          simp only [Bits.normVal?, he1, he0, hm0, Bool.false_eq_true, ↓reduceIte, hq0]
        exact ⟨by simp [Bits.toNormalRat?, hnv], fun _ => inVal_of_normVal? hnv⟩
      · right
        have hnv : a.normVal? = none := by
          simp only [Bits.normVal?, he1, he0, hm0, Bool.false_eq_true, ↓reduceIte]
        have hm_pos : 0 < a.mant.toNat := by
          have : a.mant.toNat ≠ 0 := fun hz => hm0 (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using hz)))
          omega
        have hmag_pos : (0 : Rat) < (a.mant.toNat : Rat) * (2 : Rat) ^ Float.Model.Format.binary64.minExponent :=
          Rat.mul_pos (Rat.natCast_pos.mpr hm_pos) (rat_two_zpow_pos _)
        have hmag_lt : (a.mant.toNat : Rat) * (2 : Rat) ^ Float.Model.Format.binary64.minExponent <
            minNormal Float.Model.Format.binary64 := by
          have h2 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr a.mant.isLt)
            (rat_two_zpow_pos Float.Model.Format.binary64.minExponent)
          rwa [show ((2 ^ 52 : Nat) : Rat) * (2 : Rat) ^ Float.Model.Format.binary64.minExponent =
            minNormal Float.Model.Format.binary64 by
              rw [Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]; rfl] at h2
        refine ⟨by simp [Bits.isSubnormal, he0, bne, hm0], ?_⟩
        cases hs : a.sign
        · left; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hval; cases hval
          exact ⟨rfl, hmag_pos, hmag_lt, fun v hv => by rw [InVal, hnv, hs] at hv; simpa using hv⟩
        · right; simp only [hs, ↓reduceIte] at hval; cases hval
          exact ⟨rfl, by grind, by grind, fun v hv => by rw [InVal, hnv, hs] at hv; simpa using hv⟩
    · left
      have hnv : a.normVal? = some (.fin a.sign qx) := by
        simp only [Bits.normVal?, he1, he0, Bool.false_eq_true, ↓reduceIte] at hval ⊢
        exact congrArg some hval
      exact ⟨by simp [Bits.toNormalRat?, hnv], fun _ => inVal_of_normVal? hnv⟩

private theorem rp_pos_step {q : Rat} (hq0 : 0 ≤ q) (hqhi : q < (2 ^ 52 : Rat))
    {x_p52 : F64} {zs : Option Bool} (hr : Rounds Float.Model.Format.binary64 (q + (2 ^ 52 : Rat)) zs x_p52)
    {Q : BitVec 64 → Prop}
    (hQ : ∀ rp0 : BitVec 64,
      ((rp0 - BitVec.ofInt 64 (2 ^ 52)).toInt = q.floor ∨
        (rp0 - BitVec.ofInt 64 (2 ^ 52)).toInt = q.ceil) ∧
      (∀ k : Int, q = (k : Rat) → (rp0 - BitVec.ofInt 64 (2 ^ 52)).toInt = k) → Q rp0) :
    toIntTrunc true 64 x_p52 Q := by
  have hfl0 : 0 ≤ q.floor := Rat.le_floor_iff.mpr (by simpa using hq0)
  have hcl_le : q.ceil ≤ 2 ^ 52 := Rat.ceil_le_iff.mpr (two52_cast ▸ Rat.le_of_lt hqhi)
  have hfl_le : q.floor ≤ q.ceil :=
    Rat.intCast_le_intCast.mp (by have := Rat.floor_le q; have : q ≤ (q.ceil : Rat) := Rat.le_ceil; grind)
  refine toIntTrunc_of_rounds_Icc (normalRep_int64 (q.floor + 2 ^ 52) (by omega))
    (normalRep_int64 (q.ceil + 2 ^ 52) (by omega))
    (by have := Rat.floor_le q; rw [Rat.intCast_add, two52_cast]; grind)
    (by have : q ≤ (q.ceil : Rat) := Rat.le_ceil; rw [Rat.intCast_add, two52_cast]; grind)
    Rat.le_refl Rat.le_refl (by omega) (by omega) hr fun qv _ _ _ ht1 ht2 => hQ _ ?_
  rw [bv64_ofInt_sub_toInt (inRange64 (by omega) (by omega)) (by decide) (inRange64 (by omega) (by omega))]
  have := rat_ceil_eq_floor_or_succ q
  exact ⟨by omega, fun k hk => by rw [hk, Rat.floor_intCast] at ht1; rw [hk, Rat.ceil_intCast] at ht2; omega⟩

private theorem rn_neg_step {q : Rat} (hqlo : -(2 ^ 52 : Rat) ≤ q) (hq0 : q ≤ 0)
    {x_m52 : F64} {zs : Option Bool} (hr : Rounds Float.Model.Format.binary64 (q + -(2 ^ 52 : Rat)) zs x_m52)
    {Q : BitVec 64 → Prop}
    (hQ : ∀ rn0 : BitVec 64,
      ((rn0 + BitVec.ofInt 64 (2 ^ 52)).toInt = q.floor ∨
        (rn0 + BitVec.ofInt 64 (2 ^ 52)).toInt = q.ceil) ∧
      (∀ k : Int, q = (k : Rat) → (rn0 + BitVec.ofInt 64 (2 ^ 52)).toInt = k) → Q rn0) :
    toIntTrunc true 64 x_m52 Q := by
  have hfl_ge : -(2 ^ 52 : Int) ≤ q.floor :=
    Rat.le_floor_iff.mpr (by rw [Rat.intCast_neg, two52_cast]; exact hqlo)
  have hcl_le : q.ceil ≤ 0 := Rat.ceil_le_iff.mpr (by simpa using hq0)
  have hfl_le : q.floor ≤ q.ceil :=
    Rat.intCast_le_intCast.mp (by have := Rat.floor_le q; have : q ≤ (q.ceil : Rat) := Rat.le_ceil; grind)
  refine toIntTrunc_of_rounds_Icc (normalRep_int64 (q.floor - 2 ^ 52) (by omega))
    (normalRep_int64 (q.ceil - 2 ^ 52) (by omega))
    (by have := Rat.floor_le q; rw [Rat.intCast_sub, two52_cast]; grind)
    (by have : q ≤ (q.ceil : Rat) := Rat.le_ceil; rw [Rat.intCast_sub, two52_cast]; grind)
    Rat.le_refl Rat.le_refl (by omega) (by omega) hr fun qv _ _ _ ht1 ht2 => hQ _ ?_
  rw [bv64_ofInt_add_toInt (inRange64 (by omega) (by omega)) (by decide) (inRange64 (by omega) (by omega))]
  have := rat_ceil_eq_floor_or_succ q
  exact ⟨by omega, fun k hk => by rw [hk, Rat.floor_intCast] at ht1; rw [hk, Rat.ceil_intCast] at ht2; omega⟩

private theorem rn_tiny_pos_step {q : Rat} (hq0 : 0 ≤ q) (hqtiny : q < (2 : Rat) ^ (-53 : Int))
    {x_m52 : F64} {zs : Option Bool} (hr : Rounds Float.Model.Format.binary64 (q + -(2 ^ 52 : Rat)) zs x_m52)
    {Q : BitVec 64 → Prop}
    (hQ : ∀ rn0 : BitVec 64,
      ((rn0 + BitVec.ofInt 64 (2 ^ 52)).toInt = 0 ∨ (rn0 + BitVec.ofInt 64 (2 ^ 52)).toInt = 1) ∧
      (q = 0 → (rn0 + BitVec.ofInt 64 (2 ^ 52)).toInt = 0) → Q rn0) :
    toIntTrunc true 64 x_m52 Q := by
  have heps : (2 : Rat) ^ (-53 : Int) < (2 : Rat) ^ (-1 : Int) := rat_two_zpow_lt_of_lt (by decide)
  have hhalf_lt1 : (2 : Rat) ^ (-1 : Int) < 1 := by simpa using rat_two_zpow_lt_of_lt (e1 := -1) (e2 := 0) (by decide)
  have hhalf_eq : ((-(2 ^ 53 : Int) + 1 : Int) : Rat) * (2 : Rat) ^ (-1 : Int) =
      -(2 ^ 52 : Rat) + (2 : Rat) ^ (-1 : Int) := by
    rw [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_one,
      Rat.add_mul, Rat.neg_mul, Rat.one_mul, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide),
      show ((53 : Nat) : Int) + -1 = ((52 : Nat) : Int) by omega, Rat.zpow_natCast]
  have hlo_rep := normalRep_int64 (-(2 ^ 52 : Int)) (by omega)
  refine toIntTrunc_of_rounds_Icc (hiI := -(2 ^ 52 : Int) + 1) hlo_rep
    (normalRep_half_int (-(2 ^ 53 : Int) + 1) (by omega))
    (by rw [Rat.intCast_neg, two52_cast]; grind) (by rw [hhalf_eq]; grind) Rat.le_refl
    (by rw [hhalf_eq, Rat.intCast_add, Rat.intCast_neg, two52_cast, Rat.intCast_one]; grind)
    (by omega) (by omega) hr fun qv hvn _ _ ht1 ht2 => hQ _ ?_
  rw [bv64_ofInt_add_toInt (inRange64 (by omega) (by omega)) (by decide) (inRange64 (by omega) (by omega))]
  refine ⟨by omega, fun hqzero => ?_⟩
  rw [hqzero, Rat.zero_add] at hr
  have hex := Rounds.exact_normal hlo_rep ((show (Int.cast (-(2 ^ 52 : Int)) : Rat) = -(2 ^ 52 : Rat) by
    rw [Rat.intCast_neg, two52_cast]) ▸ hr)
  have hqv : qv = (Int.cast (-(2 ^ 52 : Int)) : Rat) := by cases (inVal_of_toNormalRat? hex).mp hvn; rfl
  rw [hqv, rat_trunc_of_int]; omega

/-! ## Core `fpr_rint` Theorem (`NondetNormalFloat`) -/

/-- Under `NondetNormalFloat` (all 6 IEEE 754 rounding modes × all MXCSR/FPCR DAZ/FTZ states),
`fpr_rint x` is faithfully rounded (`r.toInt = qx.floor ∨ r.toInt = qx.ceil`) and exact on every
integer input for all finite `x : F64` (including subnormals!) with `-(2^63) ≤ qx ≤ 2^63 - 2^12`. -/
theorem fpr_rint_faithful (x : F64) (qx : Rat) (hx : x.toRat? = some qx)
    (hlo : -(2 ^ 63 : Rat) ≤ qx) (hhi : qx ≤ (2 ^ 63 - 2 ^ 12 : Rat)) :
    fpr_rint x (fun r =>
      (r.toInt = qx.floor ∨ r.toInt = qx.ceil) ∧
      (∀ k : Int, qx = (k : Rat) → r.toInt = k)) := by
  have hmn_lt_eps : minNormal Float.Model.Format.binary64 < (2 : Rat) ^ (-53 : Int) :=
    rat_two_zpow_lt_of_lt (by decide)
  have heps_lt_one : (2 : Rat) ^ (-53 : Int) < 1 := by
    simpa using rat_two_zpow_lt_of_lt (e1 := -53) (e2 := 0) (by decide)
  have h1_lt52 : (1 : Rat) < (2 ^ 52 : Rat) := by
    have := rat_two_zpow_lt_of_lt (e1 := 0) (e2 := ((52 : Nat) : Int)) (by decide)
    rwa [Rat.zpow_zero, Rat.zpow_natCast] at this
  have h1n := f64One_neg_normVal?
  have h52 := f64Two52_normVal?
  have h52n := f64Two52_neg_normVal?
  rcases finite_val_inVal hx with ⟨hnorm, hinVal⟩ | ⟨_, hsub_cases⟩
  · -- Case 1: x is normal or zero
    have hnvx := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp hnorm
    by_cases hbig : (2 ^ 52 : Rat) ≤ qx.abs
    · -- Subcase 1a: |qx| ≥ 2^52 (exact integer)
      obtain ⟨k, rfl⟩ := binary64_large_is_int hnorm hbig
      have hk_lo : -(2 ^ 63 : Int) ≤ k :=
        Rat.intCast_le_intCast.mp (by rw [Rat.intCast_neg, Rat.intCast_pow, Rat.intCast_ofNat]; exact hlo)
      have hk_hi : k ≤ 2 ^ 63 - 2 ^ 12 :=
        Rat.intCast_le_intCast.mp (by rw [Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_pow, Rat.intCast_ofNat]; exact hhi)
      have hk_abs : 2 ^ 52 ≤ k.natAbs := by
        have h1 : ((2 ^ 52 : Int) : Rat) ≤ (k : Rat).abs := two52_cast ▸ hbig
        have habs : (k : Rat).abs = ((k.natAbs : Int) : Rat) := by
          by_cases hk : 0 ≤ k
          · rw [Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr hk)]; congr 1; omega
          · have : (k : Rat) < 0 := by simpa using Rat.intCast_lt_intCast.mpr (show k < 0 by omega)
            rw [show (k : Rat).abs = -(k : Rat) by grind [Rat.abs], ← Rat.intCast_neg]; congr 1; omega
        have := Rat.intCast_le_intCast.mp (habs ▸ h1); omega
      unfold fpr_rint
      by_cases hk_m52 : k = -(2 ^ 52 : Int)
      · subst hk_m52
        have h253 : (2 : Rat) ^ 53 = 2 * (2 : Rat) ^ 52 := by
          rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, show ((53 : Nat) : Int) = 1 + ((52 : Nat) : Int) by omega,
            Rat.zpow_add (by decide), Rat.zpow_one]
        dsimp only [sub]; wp_step
        have hm1 := Rounds.exact_normal (normalRep_int64 (-(2 ^ 52) - 1) (by omega))
          ((show (Int.cast (-(2 ^ 52 : Int)) : Rat) + -1 = (Int.cast (-(2 ^ 52 : Int) - 1) : Rat) by
            rw [Rat.intCast_sub, Rat.intCast_one]; grind) ▸ hx_m1)
        wp_step using toIntTrunc_exact hm1 (inRange64 (by omega) (by omega))
        wp_step using toIntTrunc_exact hnorm (inRange64 (by omega) (by omega))
        wp_step
        have hp52 := Rounds.exact_normal (normalRep_int64 0 (by omega))
          ((show (Int.cast (-(2 ^ 52 : Int)) : Rat) + (2 ^ 52 : Rat) = (Int.cast 0 : Rat) by
            rw [Rat.intCast_neg, two52_cast]; grind) ▸ hx_p52)
        wp_step using toIntTrunc_exact hp52 (inRange64 (by omega) (by omega))
        wp_step using WPTactic.Normal.add_of_normVal? hnvx h52n; intro x_m52 hx_m52
        have hm52 := Rounds.exact_normal (normalRep_int64 (-(2 ^ 53)) (by omega))
          ((show (Int.cast (-(2 ^ 52 : Int)) : Rat) + -(2 ^ 52 : Rat) = (Int.cast (-(2 ^ 53 : Int)) : Rat) by
            rw [Rat.intCast_neg, Rat.intCast_neg, two52_cast, Rat.intCast_pow, Rat.intCast_ofNat, h253]; grind) ▸ hx_m52)
        wp_step using toIntTrunc_exact hm52 (inRange64 (by omega) (by omega))
        rw [rint_mask_eval]
        have : (BitVec.ofInt 64 (-(2 ^ 52))).toInt = -(2 ^ 52) := by decide
        have : (BitVec.ofInt 64 (-(2 ^ 52) - 1)).toInt = -(2 ^ 52) - 1 := by decide
        have : (BitVec.ofInt 64 (-(2 ^ 53)) + BitVec.ofInt 64 (2 ^ 52)).toInt = -(2 ^ 52) := by decide
        simp only [*, show -(2 ^ 52 : Int) ≤ -(2 ^ 52) ∧ -(2 ^ 52 : Int) < 2 ^ 52 by omega,
          and_self, show -(2 ^ 52 : Int) - 1 < 0 by omega, ↓reduceIte, Rat.floor_intCast, Rat.ceil_intCast]
        exact ⟨Or.inl trivial, fun k' hk' => by have := Rat.intCast_inj.mp hk'; omega⟩
      · -- k ≥ 2^52 or k < -2^52: m2 = 0, result is ALWAYS tx = k
        wp_step using wp_sub_const; intro _
        wp_step using wp_toIntTrunc_const; intro sx
        wp_step using toIntTrunc_exact hnorm (inRange64 (by omega) (by omega))
        wp_step using wp_add_const; intro _
        wp_step using wp_toIntTrunc_const; intro rp0
        dsimp only
        wp_step using wp_sub_const; intro _
        wp_step using wp_toIntTrunc_const; intro rn0
        rw [rint_mask_eval]
        have htx : (BitVec.ofInt 64 k).toInt = k := bv64_toInt_ofInt (inRange64 (by omega) (by omega))
        simp only [htx, show ¬ (-(2 ^ 52 : Int) ≤ k ∧ k < 2 ^ 52) by omega, ↓reduceIte,
          Rat.floor_intCast, Rat.ceil_intCast]
        exact ⟨Or.inl trivial, fun k' hk' => Rat.intCast_inj.mp hk'⟩
    · -- Subcase 1b: |qx| < 2^52
      have hq_lo : -(2 ^ 52 : Rat) < qx := by grind [Rat.abs]
      have hq_hi : qx < (2 ^ 52 : Rat) := by grind [Rat.abs]
      have htx_lo : -(2 ^ 52 : Int) ≤ ratTrunc qx :=
        rat_trunc_of_int (-(2 ^ 52)) ▸ rat_trunc_mono (by rw [Rat.intCast_neg, two52_cast]; exact Rat.le_of_lt hq_lo)
      have htx_hi : ratTrunc qx < 2 ^ 52 := by
        have hfl := Rat.floor_lt_iff.mpr (two52_cast.symm ▸ hq_hi)
        unfold ratTrunc; split
        · exact hfl
        · have := Rat.ceil_le_iff.mpr (show qx ≤ (0 : Int) by grind); omega
      have htx_in := inRange64 (t := ratTrunc qx) (by omega) (by omega)
      have htx_toInt : (BitVec.ofInt 64 (ratTrunc qx)).toInt = ratTrunc qx := bv64_toInt_ofInt htx_in
      unfold fpr_rint
      dsimp only [sub]; wp_step
      have hlo_rep := normalRep_int64 (-(2 ^ 52 : Int) - 1) (by omega)
      have hhi_rep := normalRep_int64 (2 ^ 52 : Int) (by omega)
      have h1_ge : ((-(2 ^ 52 : Int) - 1 : Int) : Rat) ≤ qx + -1 := by
        rw [Rat.intCast_sub, Rat.intCast_neg, two52_cast, Rat.intCast_one]; grind
      have h1_le : qx + -1 ≤ ((2 ^ 52 : Int) : Rat) := by rw [two52_cast]; grind
      refine toIntTrunc_of_rounds_Icc hlo_rep hhi_rep h1_ge h1_le Rat.le_refl Rat.le_refl
        (by omega) (by omega) hx_m1 fun qv hqv_in _ _ hqt1 hqt2 => ?_
      have hsx_toInt : (BitVec.ofInt 64 (ratTrunc qv)).toInt = ratTrunc qv :=
        bv64_toInt_ofInt (inRange64 (by omega) (by omega))
      have hsx_neg (hq0 : qx ≤ 0) : (BitVec.ofInt 64 (ratTrunc qv)).toInt < 0 := by
        obtain ⟨qv', hv', _, hle⟩ := Rounds.mem_Icc hlo_rep (normalRep_int64 (-1) (by omega)) h1_ge
          (by rw [Rat.intCast_neg, Rat.intCast_one]; grind) hx_m1 _ hqv_in
        cases hv'; have := rat_trunc_mono hle; rw [rat_trunc_of_int] at this; omega
      have hsx_pos (hq_eps : (2 : Rat) ^ (-53 : Int) ≤ qx) : 0 ≤ (BitVec.ofInt 64 (ratTrunc qv)).toInt := by
        obtain ⟨qv', hv', hge, _⟩ := Rounds.mem_Icc normalRep_negOne_plus_eps hhi_rep
          (by grind) h1_le hx_m1 _ hqv_in
        cases hv'
        have hgt_m1 : ((-1 : Int) : Rat) < qv := by
          have := rat_two_zpow_pos (-53); rw [Rat.intCast_neg, Rat.intCast_one]; grind
        by_cases hqv0 : 0 ≤ qv
        · rw [hsx_toInt]; unfold ratTrunc; simp only [hqv0, ↓reduceIte]
          exact Rat.le_floor_iff.mpr (by simpa using hqv0)
        · have := rat_trunc_eq_of_Ioo_neg (k := -1) (by omega) hgt_m1 (by grind); omega
      intro vx2 hvx2; rw [(hinVal vx2).mp hvx2]
      intro t ht; rw [IntRnd.trunc] at ht; subst ht; simp only [htx_in, ↓reduceIte]
      rcases Rat.le_total (a := qx) (b := 0) with hq0 | hq0
      · -- qx ≤ 0: sx.toInt < 0, selects rn
        have hsx_lt := hsx_neg hq0
        wp_step using wp_add_const; intro _
        wp_step using wp_toIntTrunc_const; intro rp0
        wp_step using WPTactic.Normal.add_of_normVal? hnvx h52n; intro x_m52 hx_m52
        refine rn_neg_step (Rat.le_of_lt hq_lo) hq0 hx_m52 fun rn0 hrn0 => ?_
        rw [rint_mask_eval]; simp only [htx_toInt, htx_lo, htx_hi, and_self, hsx_lt, ↓reduceIte]; exact hrn0
      · rcases Rat.le_total (a := (2 : Rat) ^ (-53 : Int)) (b := qx) with hq_eps | hq_tiny
        · -- 2^(-53) ≤ qx < 2^52: sx.toInt ≥ 0, selects rp
          have hsx_ge : ¬ ((BitVec.ofInt 64 (ratTrunc qv)).toInt < 0) := by have := hsx_pos hq_eps; omega
          wp_step
          refine rp_pos_step hq0 hq_hi hx_p52 fun rp0 hrp0 => ?_
          wp_step using wp_sub_const; intro _
          wp_step using wp_toIntTrunc_const; intro rn0
          rw [rint_mask_eval]; simp only [htx_toInt, htx_lo, htx_hi, and_self, hsx_ge, ↓reduceIte]; exact hrp0
        · -- 0 ≤ qx ≤ 2^(-53)
          have hq_lt1 : qx < 1 := by grind
          have hfl0 : qx.floor = 0 := rat_floor_eq (k := 0) (by simpa using hq0) (by simpa using hq_lt1)
          wp_step
          refine rp_pos_step hq0 hq_hi hx_p52 fun rp0 hrp0 => ?_
          wp_step using WPTactic.Normal.add_of_normVal? hnvx h52n; intro x_m52 hx_m52
          by_cases hq_eq_eps : qx = (2 : Rat) ^ (-53 : Int)
          · have hsx_ge : ¬ ((BitVec.ofInt 64 (ratTrunc qv)).toInt < 0) := by
              have := hsx_pos (hq_eq_eps ▸ Rat.le_refl); omega
            wp_step using wp_toIntTrunc_const; intro rn0
            rw [rint_mask_eval]; simp only [htx_toInt, htx_lo, htx_hi, and_self, hsx_ge, ↓reduceIte]; exact hrp0
          · refine rn_tiny_pos_step hq0 (by grind) hx_m52 fun rn0 hrn0 => ?_
            rw [rint_mask_eval]; simp only [htx_toInt, htx_lo, htx_hi, and_self, ↓reduceIte]
            split
            · by_cases hq_zero : qx = 0
              · rw [hq_zero, show (0 : Rat) = ((0 : Int) : Rat) from rfl, Rat.floor_intCast, Rat.ceil_intCast]
                exact ⟨Or.inl (hrn0.2 hq_zero), fun k hk => by have := Rat.intCast_inj.mp hk; rw [hrn0.2 hq_zero]; omega⟩
              · have hcl1 : qx.ceil = 1 := rat_ceil_eq (k := 1) (by grind) (by simpa using Rat.le_of_lt hq_lt1)
                exact ⟨by rw [hfl0, hcl1]; exact hrn0.1, fun k hk => False.elim (rat_ne_int_of_Ioo (k := 0) (by grind) (by simpa using hq_lt1) hk)⟩
            · exact hrp0
  · -- Case 2: x is subnormal!
    rcases hsub_cases with ⟨_, hqx_pos, hqx_lt, hinVal⟩ | ⟨_, hqx_gt, hqx_neg, hinVal⟩
    · -- Positive subnormal: 0 < qx < minNormal, so qx.floor = 0, qx.ceil = 1
      have hqx_lt1 : qx < 1 := by grind
      have hfl0 : qx.floor = 0 := rat_floor_eq (k := 0) (by simpa using Rat.le_of_lt hqx_pos) (by simpa using hqx_lt1)
      have hcl1 : qx.ceil = 1 := rat_ceil_eq (k := 1) (by simpa using hqx_pos) (by simpa using Rat.le_of_lt hqx_lt1)
      unfold fpr_rint
      dsimp only [sub]; wp_step using wp_sub_const; intro _
      wp_step using wp_toIntTrunc_const; intro sx
      intro vx2 hvx2; obtain ⟨q2, rfl, hq2_lo, hq2_hi⟩ := hinVal vx2 hvx2
      intro t ht; rw [IntRnd.trunc] at ht; subst ht
      have ht0 : ratTrunc q2 = 0 := by
        unfold ratTrunc; simp only [hq2_lo, ↓reduceIte]; exact rat_floor_eq (k := 0) (by simpa using hq2_lo) (by grind)
      rw [ht0]; simp only [show InRange true 64 0 by decide, ↓reduceIte]
      intro vx3 vp hvx3 hvp; obtain ⟨q3, rfl, hq3_lo, hq3_hi⟩ := hinVal vx3 hvx3
      rw [(inVal_of_normVal? h52).mp hvp]; intro x_p52 hx_p52
      refine rp_pos_step hq3_lo (by grind) hx_p52 fun rp0 hrp0 => ?_
      intro vx4 vm hvx4 hvm; obtain ⟨q4, rfl, hq4_lo, hq4_hi⟩ := hinVal vx4 hvx4
      rw [(inVal_of_normVal? h52n).mp hvm]; intro x_m52 hx_m52
      refine rn_tiny_pos_step hq4_lo (by grind) hx_m52 fun rn0 hrn0 => ?_
      rw [rint_mask_eval, hfl0, hcl1]
      simp only [show -(2 ^ 52 : Int) ≤ (BitVec.ofInt 64 0).toInt ∧ (BitVec.ofInt 64 0).toInt < 2 ^ 52 by decide,
        and_self, ↓reduceIte]
      refine ⟨?_, fun k hk => False.elim (rat_ne_int_of_Ioo (k := 0) (by simpa using hqx_pos) (by simpa using hqx_lt1) hk)⟩
      split
      · exact hrn0.1
      · have hq3_fl : q3.floor = 0 := rat_floor_eq (k := 0) (by simpa using hq3_lo) (by grind)
        have := rat_ceil_eq_floor_or_succ q3; rcases hrp0.1 with h | h <;> omega
    · -- Negative subnormal: -minNormal < qx < 0, so qx.floor = -1, qx.ceil = 0
      have hqx_gt_m1 : (-1 : Rat) < qx := by grind
      have hfl_m1 : qx.floor = -1 := rat_floor_eq (k := -1) (by simpa using Rat.le_of_lt hqx_gt_m1) (by simpa using hqx_neg)
      have hcl0 : qx.ceil = 0 := rat_ceil_eq (k := 0) (by simpa using hqx_gt_m1) (by simpa using Rat.le_of_lt hqx_neg)
      unfold fpr_rint
      intro vx v1 hvx hv1; obtain ⟨q1, rfl, hq1_lo, hq1_hi⟩ := hinVal vx hvx
      rw [(inVal_of_normVal? h1n).mp hv1]; intro x_m1 hx_m1
      refine toIntTrunc_of_rounds_Icc (normalRep_int64 (-2) (by omega)) (normalRep_int64 (-1) (by omega))
        (by rw [Rat.intCast_neg, Rat.intCast_ofNat]; grind) (by rw [Rat.intCast_neg, Rat.intCast_one]; grind)
        Rat.le_refl Rat.le_refl (by omega) (by omega) hx_m1 fun qv _ _ _ ht1 ht2 => ?_
      have hsx_lt : (BitVec.ofInt 64 (ratTrunc qv)).toInt < 0 := by
        rw [bv64_toInt_ofInt (inRange64 (by omega) (by omega))]; omega
      intro vx2 hvx2; obtain ⟨q2, rfl, hq2_lo, hq2_hi⟩ := hinVal vx2 hvx2
      intro t2 ht2'; rw [IntRnd.trunc] at ht2'; subst ht2'
      rw [rat_trunc_eq_of_Ioo_neg (k := -1) (by omega) (by rw [Rat.intCast_neg, Rat.intCast_one]; grind) (by grind),
        show (-1 : Int) + 1 = 0 by omega]
      simp only [show InRange true 64 0 by decide, ↓reduceIte]
      wp_step using wp_add_const; intro _
      wp_step using wp_toIntTrunc_const; intro rp0
      intro vx4 vm hvx4 hvm; obtain ⟨q4, rfl, hq4_lo, hq4_hi⟩ := hinVal vx4 hvx4
      rw [(inVal_of_normVal? h52n).mp hvm]; intro x_m52 hx_m52
      refine rn_neg_step (by grind) hq4_hi hx_m52 fun rn0 hrn0 => ?_
      rw [rint_mask_eval, hfl_m1, hcl0]
      simp only [show -(2 ^ 52 : Int) ≤ (BitVec.ofInt 64 0).toInt ∧ (BitVec.ofInt 64 0).toInt < 2 ^ 52 by decide,
        and_self, hsx_lt, ↓reduceIte]
      have hq4_gt_m1 : ((-1 : Int) : Rat) < q4 := by rw [Rat.intCast_neg, Rat.intCast_one]; grind
      have hq4_fl : q4.floor = -1 ∨ q4.floor = 0 := by
        have := Rat.le_floor_iff.mpr (Rat.le_of_lt hq4_gt_m1)
        have := Rat.floor_monotone hq4_hi
        have : (0 : Rat).floor = 0 := by decide
        omega
      have hq4_cl : q4.ceil = 0 := rat_ceil_eq (k := 0) (by simpa using hq4_gt_m1) (by simpa using hq4_hi)
      exact ⟨by rcases hrn0.1 with h | h <;> omega,
        fun k hk => False.elim (rat_ne_int_of_Ioo (k := -1) (by simpa using hqx_gt_m1) (by simpa using hqx_neg) hk)⟩

/-! ## KAT Reproducibility Note: `fpr_rint(0.5)` Allows Both `0` and `1` Across Directed Modes -/

private theorem rounds_two52_half (r : F64)
    (hr : r.normVal? = some (.fin false (2 ^ 52 : Rat)) ∨ r.normVal? = some (.fin false (2 ^ 52 + 1 : Rat))) :
    Rounds Float.Model.Format.binary64 ((1 / 2 : Rat) + (2 ^ 52 : Rat)) (some false) r := by
  have hpos52 : (0 : Rat) < (2 ^ 52 : Rat) := by rw [← Rat.zpow_natCast]; exact rat_two_zpow_pos _
  have hgap {y : Rat} (hy : NormalRep Float.Model.Format.binary64 y) (hgt : (2 ^ 52 : Rat) < y) :
      (2 ^ 52 + 1 : Rat) ≤ y := by
    obtain ⟨b, hb⟩ := hy
    obtain ⟨k, rfl⟩ := binary64_large_is_int hb (by grind [Rat.abs])
    have := Rat.intCast_lt_intCast.mp (show ((2 ^ 52 : Int) : Rat) < k by rw [two52_cast]; exact hgt)
    have h2 := Rat.intCast_le_intCast.mpr (show (2 ^ 52 + 1 : Int) ≤ k by omega)
    rwa [Rat.intCast_add, two52_cast, Rat.intCast_one] at h2
  rcases hr with hr0 | hr1
  · unfold Rounds; rw [hr0]
    refine ⟨by unfold SignOk; grind, fun y hy => ⟨fun hle => ?_, fun hge => ?_⟩⟩
    · by_cases h : y ≤ (2 ^ 52 : Rat); · exact h
      · have := hgap hy (by grind); grind
    · have := hgap hy (by grind); grind
  · unfold Rounds; rw [hr1]
    refine ⟨by unfold SignOk; grind, fun y hy => ⟨fun hle => ?_, fun hge => hgap hy (by grind)⟩⟩
    · by_cases h : y ≤ (2 ^ 52 : Rat); · grind
      · have := hgap hy (by grind); grind

/-- Under `NondetNormalFloat` (covering directed rounding `RUP`/`RDN` as well as `RNE`),
`fpr_rint(0.5)` allows BOTH `0` (chosen by `RNE`/`RDN`/`RTZ`) and `1` (chosen by `RUP`/`RNA`),
showing why Falcon's KAT determinism still relies on RNE (even though faithful rounding holds
across all 6 rounding modes). -/
theorem fpr_rint_half_nondet :
    WP.Allows (fpr_rint f64Half) 0#64 ∧ WP.Allows (fpr_rint f64Half) 1#64 := by
  let f252p1 : F64 := ⟨0x4330000000000001#64⟩
  let fmHalf : F64 := ⟨0xbfe0000000000000#64⟩
  let fm252pHalf : F64 := ⟨0xc32fffffffffffff#64⟩
  have hf252p1 : f252p1.normVal? = some (.fin false (2 ^ 52 + 1 : Rat)) := by
    rw [show f252p1 = ⟨0x4330000000000001#64⟩ from rfl,
      f64_normVal_eval _ false 1075 1 (by decide) (by decide) (by decide) (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Val.fin.injEq, true_and]
    rw [show ((1075 : Nat) : Int) - 1075 = 0 by omega, Rat.zpow_zero, Rat.mul_one,
      Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat]; rfl
  have hfmHalf : fmHalf.normVal? = some (.fin true (-(1 / 2 : Rat))) := by
    rw [show fmHalf = ⟨0xbfe0000000000000#64⟩ from rfl,
      f64_normVal_pow2 _ true 1022 (by decide) (by decide) (by decide) (by omega) (by omega)]
    simp only [↓reduceIte, show ((1022 : Nat) : Int) - 1023 = -1 by omega,
      Rat.zpow_neg, Rat.zpow_one, Option.some.injEq, Val.fin.injEq, true_and]; grind
  have hfm252pHalf : fm252pHalf.normVal? = some (.fin true ((1 / 2 : Rat) + -(2 ^ 52 : Rat))) := by
    rw [show fm252pHalf = ⟨0xc32fffffffffffff#64⟩ from rfl,
      f64_normVal_eval _ true 1074 (2 ^ 52 - 1) (by decide) (by decide) (by decide) (by omega) (by omega)]
    simp only [↓reduceIte, Option.some.injEq, Val.fin.injEq, true_and]
    rw [show 2 ^ 52 + (2 ^ 52 - 1) = 2 ^ 53 - 1 by omega, show ((1074 : Nat) : Int) - 1075 = -1 by omega,
      Rat.zpow_neg, Rat.zpow_one]
    have hcast : ((2 ^ 53 - 1 : Nat) : Rat) = (2 ^ 53 : Rat) - 1 := by
      have h := congrArg (Nat.cast : Nat → Rat) (show (2 ^ 53 - 1 : Nat) + 1 = 2 ^ 53 by omega)
      simp only [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat] at h; grind
    have h253 : (2 ^ 53 : Rat) = 2 * (2 ^ 52 : Rat) := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, show ((53 : Nat) : Int) = 1 + ((52 : Nat) : Int) by omega,
        Rat.zpow_add (by decide), Rat.zpow_one]
    rw [hcast, h253]; grind
  have hr_mHalf : Rounds Float.Model.Format.binary64 ((1 / 2 : Rat) + -1) none fmHalf := by
    unfold Rounds; rw [hfmHalf]; exact ⟨by unfold SignOk; grind, fun _ _ => ⟨by grind, by grind⟩⟩
  have hr_m252 : Rounds Float.Model.Format.binary64 ((1 / 2 : Rat) + -(2 ^ 52 : Rat)) none fm252pHalf := by
    have : (1 : Rat) < (2 ^ 52 : Rat) := by
      have := rat_two_zpow_lt_of_lt (e1 := 0) (e2 := ((52 : Nat) : Int)) (by decide)
      rwa [Rat.zpow_zero, Rat.zpow_natCast] at this
    unfold Rounds; rw [hfm252pHalf]; exact ⟨by unfold SignOk; grind, fun _ _ => ⟨by grind, by grind⟩⟩
  have htrunc_mHalf : ratTrunc (-(1 / 2 : Rat)) = 0 :=
    rat_trunc_eq_of_Ioo_neg (k := -1) (by omega) (by rw [Rat.intCast_neg, Rat.intCast_one]; grind) (by grind)
  have htrunc_half : ratTrunc (1 / 2 : Rat) = 0 := by
    unfold ratTrunc; simp only [show (0 : Rat) ≤ 1 / 2 by grind, ↓reduceIte]
    exact rat_floor_eq (k := 0) (by grind) (by grind)
  have htrunc_m252pHalf : ratTrunc ((1 / 2 : Rat) + -(2 ^ 52 : Rat)) = -(2 ^ 52 : Int) + 1 :=
    rat_trunc_eq_of_Ioo_neg (k := -(2 ^ 52)) (by omega)
      (by rw [Rat.intCast_neg, two52_cast]; grind)
      (by rw [Rat.intCast_add, Rat.intCast_neg, two52_cast, Rat.intCast_one]; grind)
  have hstep (r_p52 : F64) (rp_val : Int) (hrp_norm : r_p52.normVal? = some (.fin false (rp_val : Rat)))
      (hrp_rnd : Rounds Float.Model.Format.binary64 ((1 / 2 : Rat) + (2 ^ 52 : Rat)) (some false) r_p52)
      (hrp_in : InRange true 64 rp_val) :
      WP.Allows (fpr_rint f64Half) (BitVec.ofInt 64 rp_val - BitVec.ofInt 64 (2 ^ 52)) := by
    intro Q hQ
    have h1 := hQ (.fin false (1 / 2)) (.fin true (-1))
      ((inVal_of_normVal? f64Half_normVal?).mpr rfl) ((inVal_of_normVal? f64One_neg_normVal?).mpr rfl) fmHalf hr_mHalf
    have h2 := h1 (.fin true (-(1 / 2))) ((inVal_of_normVal? hfmHalf).mpr rfl) 0 (by simp [IntRnd.trunc, htrunc_mHalf])
    simp only [show InRange true 64 0 by decide, ↓reduceIte] at h2
    have h3 := h2 (.fin false (1 / 2)) ((inVal_of_normVal? f64Half_normVal?).mpr rfl) 0 (by simp [IntRnd.trunc, htrunc_half])
    simp only [show InRange true 64 0 by decide, ↓reduceIte] at h3
    have h4 := h3 (.fin false (1 / 2)) (.fin false (2 ^ 52 : Rat))
      ((inVal_of_normVal? f64Half_normVal?).mpr rfl) ((inVal_of_normVal? f64Two52_normVal?).mpr rfl) r_p52 hrp_rnd
    have h5 := h4 (.fin false (rp_val : Rat)) ((inVal_of_normVal? hrp_norm).mpr rfl) rp_val
      (by simp [IntRnd.trunc, rat_trunc_of_int])
    simp only [hrp_in, ↓reduceIte] at h5
    have h6 := h5 (.fin false (1 / 2)) (.fin true (-(2 ^ 52 : Rat)))
      ((inVal_of_normVal? f64Half_normVal?).mpr rfl) ((inVal_of_normVal? f64Two52_neg_normVal?).mpr rfl) fm252pHalf hr_m252
    have h7 := h6 (.fin true ((1 / 2 : Rat) + -(2 ^ 52 : Rat))) ((inVal_of_normVal? hfm252pHalf).mpr rfl)
      (-(2 ^ 52 : Int) + 1) (by simp [IntRnd.trunc, htrunc_m252pHalf])
    simp only [show InRange true 64 (-(2 ^ 52 : Int) + 1) by decide, ↓reduceIte] at h7
    rw [rint_mask_eval] at h7
    simpa [show -(2 ^ 52 : Int) ≤ (BitVec.ofInt 64 0).toInt ∧ (BitVec.ofInt 64 0).toInt < 2 ^ 52 by decide,
      show ¬ ((BitVec.ofInt 64 0).toInt < 0) by decide] using h7
  constructor
  · have h0 := hstep f64Two52 (2 ^ 52) (by rw [two52_cast]; exact f64Two52_normVal?)
      (rounds_two52_half f64Two52 (Or.inl f64Two52_normVal?)) (by decide)
    rwa [show BitVec.ofInt 64 (2 ^ 52) - BitVec.ofInt 64 (2 ^ 52) = 0#64 by decide] at h0
  · have h1 := hstep f252p1 (2 ^ 52 + 1) (by rw [Rat.intCast_add, two52_cast, Rat.intCast_one]; exact hf252p1)
      (rounds_two52_half f252p1 (Or.inr hf252p1)) (by decide)
    rwa [show BitVec.ofInt 64 (2 ^ 52 + 1) - BitVec.ofInt 64 (2 ^ 52) = 1#64 by decide] at h1

/-! ## Exact `fpr_floor` (`NondetNormalFloat`) & `DAZ = 1` Subnormal Hazard -/

/-- Under `NondetNormalFloat` (all 6 IEEE 754 rounding modes × all MXCSR/FPCR DAZ/FTZ states),
`fpr_floor x` is **100% exact** (`res.toInt = qx.floor`) for every normal-or-zero `x : F64`
with `|qx| ≤ 2^53`. -/
theorem fpr_floor_exact_normal (x : F64) (qx : Rat)
    (hx : x.toNormalRat? = some qx) (hbnd : qx.abs ≤ (2 ^ 53 : Rat)) :
    fpr_floor x (fun res => res.toInt = qx.floor) := by
  have h53 : ((2 ^ 53 : Int) : Rat) = (2 ^ 53 : Rat) := by rw [Rat.intCast_pow, Rat.intCast_ofNat]
  have ht_lo : -(2 ^ 53 : Int) ≤ ratTrunc qx :=
    rat_trunc_of_int (-(2 ^ 53)) ▸ rat_trunc_mono (by rw [Rat.intCast_neg, h53]; grind [Rat.abs])
  have ht_hi : ratTrunc qx ≤ 2 ^ 53 :=
    rat_trunc_of_int (2 ^ 53) ▸ rat_trunc_mono (by rw [h53]; grind [Rat.abs])
  have hin := inRange64 (t := ratTrunc qx) (by omega) (by omega)
  have hr_toInt : (BitVec.ofInt 64 (ratTrunc qx)).toInt = ratTrunc qx := bv64_toInt_ofInt hin
  unfold fpr_floor
  intro vx hvx; rw [(inVal_of_toNormalRat? hx).mp hvx]
  intro t ht; rw [IntRnd.trunc] at ht; subst ht; simp only [hin, ↓reduceIte, hr_toInt]
  refine ofRat_exact (normalRep_int64 (ratTrunc qx) (by omega)) fun rf hrf => ?_
  wp_step using WPTactic.Normal.cmpPred_of_normVal? (NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp hx)
    (NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp hrf)
  dsimp only [Val.cmp, CmpPred.holds, CmpPred.lt]
  by_cases hlt : qx < (ratTrunc qx : Rat)
  · simp only [hlt, ↓reduceIte]
    rw [show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
      bv64_ofInt_sub_toInt hin (by decide) (inRange64 (by omega) (by omega))]
    unfold ratTrunc at hlt ⊢; split at hlt
    · have := Rat.floor_le qx; grind
    · rename_i hneg; simp only [hneg, ↓reduceIte]
      have := rat_ceil_eq_floor_or_succ qx
      have : qx.ceil ≠ qx.floor := fun heq => by have := Rat.floor_le qx; rw [← heq] at this; grind
      omega
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : (ratTrunc qx : Rat) < qx
    · simp only [hgt, ↓reduceIte, Bool.false_eq_true, BitVec.sub_zero, hr_toInt]
      unfold ratTrunc at hgt ⊢; split at hgt
      · rename_i hpos; simp only [hpos, ↓reduceIte]
      · have : qx ≤ (qx.ceil : Rat) := Rat.le_ceil; grind
    · simp only [hgt, ↓reduceIte, Bool.false_eq_true, BitVec.sub_zero, hr_toInt]
      have heq : qx = (ratTrunc qx : Rat) := by grind
      conv => rhs; rw [heq, Rat.floor_intCast]

/-- Hardware `DAZ = 1` subnormal hazard contrast on `fpr_floor`:
On `negMinSub = -2^(-1074)` (whose true mathematical floor is `-1`),
- Under `NondetFlushFloat` (`DAZ = 1`), `negMinSub` flushes to `-0.0`, `-0.0 < 0.0` is false,
  and `fpr_floorFlush negMinSub` returns `0 ≠ -1`!
- Under `NondetFloat` (`DAZ = 0`, gradual underflow), `fpr_floorFloat negMinSub` returns exact `-1`. -/
theorem fpr_floor_subnormal_daz_hazard :
    negMinSub.toRat? = some (-(2 : Rat) ^ (-1074 : Int)) ∧
    (-(2 : Rat) ^ (-1074 : Int)).floor = -1 ∧
    fpr_floorFlush negMinSub (fun res => res.toInt = 0) ∧
    fpr_floorFloat negMinSub (fun res => res.toInt = -1) := by
  have hsub_pos : (0 : Rat) < (2 : Rat) ^ (-1074 : Int) := rat_two_zpow_pos _
  have hsub_lt1 : (2 : Rat) ^ (-1074 : Int) < 1 := by
    have := rat_two_zpow_lt_of_lt (e1 := -1074) (e2 := 0) (by decide)
    rw [Rat.zpow_zero] at this; exact this
  have hsub_floor : (-(2 : Rat) ^ (-1074 : Int)).floor = -1 :=
    rat_floor_eq (k := -1) (by rw [Rat.intCast_neg, Rat.intCast_one]; grind) (by rw [show ((-1 : Int) + 1 : Int) = 0 by omega, Rat.intCast_zero]; grind)
  have hmax_pos : (0 : Rat) < maxFinite Float.Model.Format.binary64 :=
    Rat.mul_pos (Rat.natCast_pos.mpr (by decide)) (rat_two_zpow_pos _)
  refine ⟨negMinSub_toRat?, hsub_floor, ?_, ?_⟩
  · -- NondetFlushFloat (DAZ = 1) returns 0!
    have hfl : NondetFlushFloat.flushVal negMinSub = .fin true 0 := by
      simp [NondetFlushFloat.flushVal, negMinSub_normVal?, negMinSub_sign]
    unfold fpr_floorFlush NondetFlushFloat.toIntTrunc NondetFlushFloat.toIntBy; rw [hfl]
    intro t ht; rw [IntRnd.trunc] at ht; subst ht
    rw [show ratTrunc 0 = 0 from rat_trunc_of_int 0]
    simp only [show InRange true 64 0 by decide, ↓reduceIte, show (BitVec.ofInt 64 0).toInt = 0 by decide]
    intro rf hrf
    have hrf0 : rf.normVal? = some (.fin false 0) := by
      unfold NondetFlushFloat.Rounds at hrf
      cases hn : rf.normVal? <;> rw [hn] at hrf
      · exact hrf.elim
      · rename_i v; cases v with
        | nan => exact hrf.elim
        | inf _ => simp only [Rat.intCast_zero] at hrf; grind
        | fin s rv =>
          simp only [Rat.intCast_zero] at hrf
          have hrv0 : rv = 0 := by
            rcases hrf.2 with ⟨_, hbr⟩ | ⟨rfl, _⟩
            · have ⟨h1, h2⟩ := hbr 0 (normalRep_int64 0 (by omega)); grind [h1 Rat.le_refl, h2 Rat.le_refl]
            · rfl
          have hs : s = false := hrf.1.2.2 rfl false rfl
          subst hrv0; subst hs; rfl
    unfold NondetFlushFloat.cmpPred NondetFlushFloat.compare
    rw [hfl, WPTactic.Flush.flushVal_of_normVal? hrf0]
    simp only [Val.cmp, CmpPred.holds, CmpPred.lt, Rat.lt_irrefl, ↓reduceIte]; decide
  · -- NondetFloat (DAZ = 0) returns exact -1!
    unfold fpr_floorFloat NondetFloat.toIntTrunc NondetFloat.toIntBy; rw [negMinSub_toRat?]
    intro t ht; rw [IntRnd.trunc] at ht; subst ht
    rw [rat_trunc_eq_of_Ioo_neg (k := -1) (by omega) (by rw [Rat.intCast_neg, Rat.intCast_one]; grind) (by grind),
      show (-1 : Int) + 1 = 0 by omega]
    simp only [show InRange true 64 0 by decide, ↓reduceIte, show (BitVec.ofInt 64 0).toInt = 0 by decide]
    intro rf hrf
    have hrf0 : rf.val = .fin false 0 := by
      cases hv : rf.val with
      | nan => rw [NondetFloat.Rounds, hv] at hrf; exact hrf.elim
      | inf _ =>
        rw [NondetFloat.Rounds, hv] at hrf
        have h2 := hrf.2; simp only [Rat.intCast_zero] at h2; grind
      | fin s rv =>
        rw [NondetFloat.Rounds, hv] at hrf
        have h0rep : Representable Float.Model.Format.binary64 0 := ⟨⟨0#64⟩, by
          have h1 : ((Bits.mk (f := Float.Model.Format.binary64) 0#64).exp == -1#_) = false := by decide
          have h2 : ((Bits.mk (f := Float.Model.Format.binary64) 0#64).exp == 0#_) = true := by decide
          have h3 : (Bits.mk (f := Float.Model.Format.binary64) 0#64).mant.toNat = 0 := by decide
          have h4 : (Bits.mk (f := Float.Model.Format.binary64) 0#64).sign = false := by decide
          have h0c : ((0 : Nat) : Rat) = 0 := rfl
          simp only [Bits.toRat?, Bits.val, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
            h0c, Rat.zero_mul]⟩
        have h12 := hrf.2 0 h0rep; simp only [Rat.intCast_zero] at h12
        have hrv0 : rv = 0 := by grind [h12.1 Rat.le_refl, h12.2 Rat.le_refl]
        have hs : s = false := by have hsg := hrf.1; simp only [Rat.intCast_zero] at hsg; exact hsg.2.2 rfl false rfl
        subst hrv0; subst hs; rfl
    unfold NondetFloat.cmpPred NondetFloat.compare; rw [negMinSub_val, hrf0]
    simp only [Val.cmp, CmpPred.holds, CmpPred.lt, show -(2 : Rat) ^ (-1074 : Int) < 0 by grind, ↓reduceIte]; decide

end Falcon.RintFloor
