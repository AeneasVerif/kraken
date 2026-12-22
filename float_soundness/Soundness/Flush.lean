/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFlushFloat
public import Soundness.Bridge
public import IEEEFloat.Spec.Generic
public import IEEEFloat.CmpPred
public import X86Float.Env
public import X86Float.API.Basic
public import X86Float.APIEnv.Basic
public import AArch64Float.Policy
public import AArch64Float.Spec.Ops
public import AArch64Float.EnvOps
import Soundness.Round
import Soundness.Policy
import Soundness.X86
import Soundness.AArch64
import IEEEFloat.Theory.Characterisation
import IEEEFloat.Theory.RoundInterval
import X86Float.Theory.Representable

public section

/-!
# Complete Hardware Soundness of `NondetFlushFloat` (`DAZ = FTZ = 1`)

Machine-verified soundness of `NondetFlushFloat` against `lean-hardware-float`:
sharp `afterTinyBound` tininess & wide-format equivalence, generic always-flushing
`IEEEFloat.Policy`, x86-64 `X86Float.EnvOps` (`DAZ = FTZ = 1`), and AArch64
`AArch64Float.Spec` / `EnvOps` (`FZ = 1`, `AHP = 0`, all `TrapImpl`).
-/

namespace Soundness
namespace Flush

open IEEEFloat IEEEFloat.Grid IEEEFloat.RatPow Soundness.Bridge
open Lean (mkIdent mkNullNode)
open NondetFloatCore (Ideal Val WP SignOk BracketsOn NormalRep IntRnd
  afterTinyBound minNormal maxFinite qnan minMaxCore minMaxNumCore minMaxSSECore)

local notation "CBits" => NondetFloatCore.Bits

/-! ## Section 1: Sharp `afterTinyBound` Tininess & Rounding Lemmas -/

section TininessAndRounding

variable {f : Format} [hf : f.IsWF]

omit hf in
private theorem bits_sign_encode {v : Value f} (hv : v.Valid) : (encode v).sign = v.sign := by
  have := Ref.decode_sign (encode v); rw [decode_encode hv] at this; exact this.symm

private theorem abs_eq_ite_lt (q : Rat) : (if q < 0 then -q else q) = q.abs := by
  unfold Rat.abs; split <;> grind

theorem zero_valid (s : Bool) : (Value.zero s : Value f).Valid := Round.zero_valid s

theorem isZero_iff_toRat?_eq_zero (r : Bits f) : r.isZero = true ↔ r.toRat? = some 0 :=
  Round.isZero_iff_toRat?_eq_zero r

theorem afterTinyBound_eq_mul :
    afterTinyBound f.toCore = ((2 ^ f.p - 1 : Nat) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits - 1) :=
  Round.afterTinyBound_eq_mul

theorem afterTinyBound_pos : (0 : Rat) < afterTinyBound f.toCore := Round.afterTinyBound_pos

theorem afterTinyBound_lt_minNormal : afterTinyBound f.toCore < minNormal f.toCore :=
  Round.afterTinyBound_bounds.2

omit hf in
theorem roundToInt_le_of_le_nat (rm : RoundingMode) (neg : Bool) {x : Rat} {k : Nat}
    (hx : 0 ≤ x) (hle : x ≤ (k : Rat)) : roundToInt rm neg x ≤ k := by
  have hfl0 : 0 ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
  have hfl_lt : x.floor < (k : Int) + 1 := Rat.floor_lt_iff.mpr (by
    rw [Rat.intCast_add, Rat.intCast_natCast]; exact Std.lt_of_le_of_lt hle (by grind))
  have ht_le : x.floor.toNat ≤ k := by lia
  have hcast : ((x.floor.toNat : Nat) : Rat) = (x.floor : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hfl0]
  rcases Nat.lt_or_eq_of_le ht_le with hlt | heq
  · have := roundToInt_cases rm neg x; lia
  · have hx_eq : x = (k : Rat) := Rat.le_antisymm hle
      (by have := Rat.floor_le x; rwa [← hcast, heq] at this)
    unfold roundToInt; dsimp only; rw [heq, hx_eq, Rat.sub_self]
    have h0h : (0 : Rat) < 1 / 2 := by grind
    cases rm <;> simp [h0h]

theorem isTinyWith_of_abs_le_afterTinyBound (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (hle : q.abs ≤ afterTinyBound f.toCore) :
    isTinyWith t f rm q = true :=
  Round.isTinyWith_of_abs_le_afterTinyBound t rm hq hle

theorem isTinyBefore_of_abs_le_afterTinyBound (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (hle : q.abs ≤ afterTinyBound f.toCore) :
    isTinyWith .beforeRounding f rm q = true :=
  Round.isTinyWith_of_abs_le_afterTinyBound .beforeRounding rm hq hle

theorem isTinyAfter_of_abs_le_afterTinyBound (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (hle : q.abs ≤ afterTinyBound f.toCore) :
    isTinyWith .afterRounding f rm q = true :=
  Round.isTinyWith_of_abs_le_afterTinyBound .afterRounding rm hq hle

omit hf in
theorem isTinyWith_abs_lt_emin (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (h : isTinyWith t f rm q = true) : q.abs < (2 : Rat) ^ f.emin :=
  Round.isTinyWith_abs_lt_emin t rm hq h

/-- The bit encoding of `±minNormal` (`±2^emin`, biased exponent 1, fraction 0). -/
def minNormalBits (f : Format) (s : Bool) : Bits f := encode (Value.finite s 1 0)

theorem minNormalBits_valid (s : Bool) : (Value.finite s 1 0 : Value f).Valid := by
  have := bias_eq hf.wf; have := maxBExp_eq hf.wf
  have : 4 ≤ 2 ^ f.e := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hf.wf.1
  exact ⟨by lia, Nat.two_pow_pos _⟩

theorem minNormalBits_decode (s : Bool) : decode (minNormalBits f s) = .finite s 1 0 :=
  decode_encode (minNormalBits_valid s)

theorem minNormalBits_not_subnormal (s : Bool) : (minNormalBits f s).isSubnormal = false := by
  unfold Bits.isSubnormal; rw [minNormalBits_decode]; rfl

theorem minNormalBits_normVal? (s : Bool) :
    (ofIEEE (minNormalBits f s)).normVal? =
      some (.fin s (if s then -minNormal f.toCore else minNormal f.toCore)) := by
  rw [normVal?_of_not_subnormal (minNormalBits_not_subnormal s),
      val_toCore_finite _ (minNormalBits_decode s)]
  congr 1
  simp only [Value.rat, Value.toRat?_finite, Option.getD_some,
    Value.sig_finite_pos (be := 1) s 0 (by decide), Value.qexp_finite_pos (be := 1) s 0 (by decide),
    Nat.add_zero, toCore_minNormal]
  have hp : ((2 ^ f.fracBits : Nat) : Rat) * (2 : Rat) ^ ((1 : Nat) - (f.bias : Int) - f.fracBits) =
      (2 : Rat) ^ f.emin := by rw [← pow_add_nat]; congr 1; unfold Format.emin; lia
  cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, Rat.mul_assoc,
      hp]
  · grind

theorem rounds_zero_in_gap {q : Rat} (zs : Option Bool)
    (hlo : afterTinyBound f.toCore < q.abs) (hhi : q.abs < minNormal f.toCore) :
    NondetFlushFloat.Rounds f.toCore q zs (NondetFloatCore.Bits.zero f.toCore (decide (q < 0))) :=
        by
  have hq0 : q ≠ 0 := fun h0 => by
    subst h0; rw [Rat.abs_zero] at hlo; have := afterTinyBound_pos (f := f); grind
  rw [zero_toCore]; exact Round.flushRounds_flush_zero hq0 zs hhi

theorem rounds_minNormal_in_gap {q : Rat} (zs : Option Bool)
    (hlo : afterTinyBound f.toCore < q.abs) (hhi : q.abs < minNormal f.toCore) :
    NondetFlushFloat.Rounds f.toCore q zs (ofIEEE (minNormalBits f (decide (q < 0)))) := by
  have hq0 : q ≠ 0 := fun h0 => by
    subst h0; rw [Rat.abs_zero] at hlo; have := afterTinyBound_pos (f := f); grind
  unfold NondetFlushFloat.Rounds; rw [minNormalBits_normVal?]
  refine ⟨⟨fun h => by simp [h], fun h => by simp [show ¬ q < 0 by grind], fun h0 => absurd h0 hq0⟩,
    Or.inl ⟨hlo, fun y hy => ?_⟩⟩
  rw [toCore_minNormal] at hhi ⊢
  rcases normalRep_zero_or_abs_ge_minNormal (f := f) hy with rfl | hy_ge <;>
    (cases hs : decide (q < 0) <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hs <;>
      unfold Rat.abs at * <;> split at hhi <;> first | grind | (split at hy_ge <;> grind))

theorem rounds_admits_zero_and_minNormal {q : Rat} (zs : Option Bool)
    (hlo : afterTinyBound f.toCore < q.abs) (hhi : q.abs < minNormal f.toCore) :
    NondetFlushFloat.Rounds f.toCore q zs (NondetFloatCore.Bits.zero f.toCore (decide (q < 0))) ∧
    NondetFlushFloat.Rounds f.toCore q zs (ofIEEE (minNormalBits f (decide (q < 0)))) :=
  ⟨rounds_zero_in_gap zs hlo hhi, rounds_minNormal_in_gap zs hlo hhi⟩

theorem afterTinyBound_sharp :
    let q : Rat := minNormal f.toCore - (2 : Rat) ^ (f.toCore.minExponent - 2)
    afterTinyBound f.toCore < q.abs ∧ q.abs < minNormal f.toCore ∧
    isTinyWith .beforeRounding f .up q = true ∧
    isTinyWith .afterRounding f .up q = false := by
  intro q
  have h2m : (2 : Rat) ^ (f.toCore.minExponent - 2) < (2 : Rat) ^ (f.toCore.minExponent - 1) :=
    two_zpow_lt_iff.mpr (by lia)
  have hqp : 0 < q := by have := afterTinyBound_pos (f := f); unfold q afterTinyBound at *; grind
  have hqa : q.abs = q := abs_of_pos hqp
  have hlo : afterTinyBound f.toCore < q.abs := by rw [hqa]; unfold q afterTinyBound; grind
  have hhi : q.abs < minNormal f.toCore := by
    rw [hqa]; unfold q; have := two_zpow_pos (f.toCore.minExponent - 2); grind
  have htb : isTinyWith .beforeRounding f .up q = true := by
    unfold isTinyWith isTinyBefore; rw [decide_eq_true_eq, abs_eq_ite_lt]
    simpa [toCore_minNormal] using hhi
  refine ⟨hlo, hhi, htb, ?_⟩
  unfold isTinyWith isTiny; dsimp only; rw [abs_eq_ite, decide_eq_false_iff_not, hqa]
  have hneg : decide (q < 0) = false := by simp; grind
  have hE : floorLog2 q = f.emin - 1 := (floorLog2_eq_iff hqp _).mpr
    ⟨by have := Round.afterTinyBound_bounds (f :=
        f).1; grind, by rw [show f.emin - 1 + 1 = f.emin by lia]; exact hqa ▸ hhi⟩
  rw [hneg, hE]
  let Qu : Int := f.emin - 1 - f.fracBits
  have hdiv : q / (2 : Rat) ^ Qu = ((2 ^ f.p - 1 : Nat) : Rat) + 1 / 2 := by
    have h2m2 : (2 : Rat) ^ (f.toCore.minExponent - 2) = (1 / 2 : Rat) * (2 : Rat) ^ Qu := by
      have hexp : f.toCore.minExponent - 2 = Qu + (-1 : Int) := by
        rw [toCore_minExponent]; unfold Format.minQuantumExp Qu; lia
      rw [hexp, two_zpow_add, Rat.zpow_neg, Rat.zpow_one]; grind
    have h2e : (2 : Rat) ^ f.emin = ((2 ^ f.p : Nat) : Rat) * (2 : Rat) ^ Qu := by
      rw [← pow_add_nat]; congr 1; unfold Qu; have := fracBits_add_one hf.wf; lia
    have h2p1 : ((2 ^ f.p - 1 : Nat) : Rat) + 1 = ((2 ^ f.p : Nat) : Rat) := by
      have : ((2 ^ f.p - 1 + 1 : Nat) : Rat) = ((2 ^ f.p - 1 : Nat) : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [Nat.sub_add_cancel Nat.one_le_two_pow] at this; exact this.symm
    have hq_eq : q = (((2 ^ f.p - 1 : Nat) : Rat) + 1 / 2) * (2 : Rat) ^ Qu := by
      unfold q; rw [toCore_minNormal, h2e, h2m2, ← h2p1]; grind
    rw [hq_eq, Rat.mul_div_cancel (Rat.ne_of_gt (two_zpow_pos Qu))]
  have hfl : (q / (2 : Rat) ^ Qu).floor = (2 ^ f.p - 1 : Nat) := by
    rw [hdiv]
    have := @Rat.le_floor_iff (2 ^ f.p - 1 : Nat) (((2 ^ f.p - 1 : Nat) : Rat) + 1 / 2)
    have := @Rat.floor_lt_iff (((2 ^ f.p - 1 : Nat) : Rat) + 1 / 2) ((2 ^ f.p - 1 : Nat) + 1)
    grind [Rat.intCast_add, Rat.intCast_natCast]
  have hmu : roundToInt .up false (q / (2 : Rat) ^ Qu) = 2 ^ f.p := by
    unfold roundToInt; dsimp only; rw [hfl, Int.toNat_natCast, hdiv]
    have hne : ((2 ^ f.p - 1 : Nat) : Rat) + 1 / 2 - ((2 ^ f.p - 1 : Nat) : Rat) ≠ 0 := by grind
    simp only [hne, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; have :=
        Nat.two_pow_pos f.p; lia
  change ¬ ((roundToInt .up false (q / (2 : Rat) ^ Qu) : Rat) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin)
  have hq_em : Qu + (f.p : Nat) = f.emin := by unfold Qu; have := fracBits_add_one hf.wf; lia
  rw [hmu, ← pow_add_nat, hq_em]
  exact Rat.not_lt.mpr Rat.le_refl

theorem roundBits_not_subnormal_of_not_tiny (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (hnt : isTinyWith t f rm q = false) : (roundBits f rm q).1.isSubnormal =
        false :=
  congrArg Prod.fst (roundBitsWith_eq t f rm q) ▸ Round.roundWith_not_tiny_not_subnormal t rm hq hnt

theorem roundBits_full_rounds (rm : RoundingMode) (q : Rat) (hq : q ≠ 0) (zs : Option Bool) :
    match (ofIEEE (roundBits f rm q).1).val with
    | .nan => False
    | .inf t => SignOk q zs t ∧ (q < -maxFinite f.toCore ∨ maxFinite f.toCore < q)
    | .fin t rv => SignOk q zs t ∧
        BracketsOn (NondetFloatCore.Representable f.toCore) (· ≤ q) (q ≤ ·) rv :=
  Round.round_rounds_gradual rm q hq zs

theorem roundBits_flush_rounds (t : Tininess) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (zs : Option Bool) (hnt : isTinyWith t f rm q = false) :
    NondetFlushFloat.Rounds f.toCore q zs (ofIEEE (roundBits f rm q).1) :=
  congrArg Prod.fst (roundBitsWith_eq t f rm q) ▸ Round.roundWith_not_tiny_flushRounds t rm hq zs
      hnt

theorem roundWith_flush_rounds (t : Tininess) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (zs : Option Bool) (hnt : isTinyWith t f rm q = false) :
    NondetFlushFloat.Rounds f.toCore q zs (ofIEEE (roundBitsWith t f rm q).1) :=
  Round.roundWith_not_tiny_flushRounds t rm hq zs hnt

theorem rounds_flush_zero {q : Rat} (hq : q ≠ 0) (zs : Option Bool) (htiny : q.abs < (2 : Rat) ^
    f.emin) :
    NondetFlushFloat.Rounds f.toCore q zs (ofIEEE (Spec.zero f (decide (q < 0)))) :=
  Round.flushRounds_flush_zero hq zs htiny

theorem rounds_zero_of_sign (zs : Option Bool) (s : Bool) (hs : ∀ t ∈ zs, s = t) :
    NondetFlushFloat.Rounds f.toCore 0 zs (ofIEEE (Spec.zero f s)) :=
  Round.flushRounds_zero_of_sign zs s hs

/-! ### Square-Root & Float-to-Integer Soundness -/

omit hf in
theorem sqrtTiny_lt_two_emin (t : Tininess) (rm : RoundingMode)
    {x : Rat} (hx : 0 < x) (h : Spec.sqrtTiny t f rm x = true) : x < (2 : Rat) ^ (2 * f.emin) :=
  Round.sqrtTiny_lt_two_emin t rm hx h

theorem sqrtPosWith_full_spec (t : Tininess) (rm : RoundingMode) {a : Bits f} (hpos : 0 < (decode
    a).rat) :
    ∃ rv : Rat, (ofIEEE (Spec.sqrtPosWith t f rm (decode a).rat).1).val = .fin false rv ∧
      BracketsOn (NondetFloatCore.Representable f.toCore)
        (fun y => y ≤ 0 ∨ y * y ≤ (decode a).rat) (fun y => 0 ≤ y ∧ (decode a).rat ≤ y * y) rv :=
  Round.sqrtPosWith_sqrtRounds_gradual t rm hpos

theorem sqrtPosWith_flush_sqrtRounds (t : Tininess) (rm : RoundingMode)
    {a : Bits f} (hns : a.isSubnormal = false) (hpos : 0 < (decode a).rat) :
    Spec.sqrtTiny t f rm (decode a).rat = false ∧
    NondetFlushFloat.SqrtRounds f.toCore (decode a).rat (ofIEEE (Spec.sqrtPosWith t f rm (decode
        a).rat).1) := by
  have htr : (ofIEEE a).toRat? = some (decode a).rat := by
    rw [toRat?_toCore]; unfold Bits.toRat?
    cases hd : decode a <;> rw [hd] at hpos <;> simp_all [Value.rat, Value.toRat?]
  have hge : (2 : Rat) ^ (2 * f.emin) ≤ (decode a).rat :=
    Rat.le_trans (two_zpow_le (a := 2 * f.emin) (b := f.emin)
        (by have := emin_nonpos (f := f); lia))
      (by
        have := normal_abs_ge_minNormal hns htr (Rat.ne_of_gt hpos); rwa [abs_of_pos hpos] at this)
  have hnt : Spec.sqrtTiny t f rm (decode a).rat = false := by
    cases h : Spec.sqrtTiny t f rm (decode a).rat
    · rfl
    · have := Round.sqrtTiny_lt_two_emin t rm hpos h; grind
  exact ⟨hnt, Round.sqrtPosWith_not_tiny_flushSqrtRounds t rm hpos hnt⟩

omit hf in
theorem ratTrunc_eq_truncate (v : Value f) : NondetFloatCore.ratTrunc v.rat = Spec.truncate f v :=
  Round.ratTrunc_eq_truncate v

omit hf in
theorem intRnd_trunc_iff_truncate (v : Value f) (t : Int) : IntRnd.trunc v.rat t ↔
    Spec.truncate f v = t :=
  Round.intRnd_trunc_iff_truncate v t

omit hf in
theorem roundInt_intRnd_dyn (rm : RoundingMode) (v : Value f) : IntRnd.dyn v.rat (Spec.roundInt f
    rm v) :=
  Round.roundInt_intRnd_dyn rm v

/-! ### Wide-Format Tininess Equivalence (`X86Float.EnvOps.tinyWide = isTiny`) -/

theorem tinyWide_roundBits_eq_isTiny {w : Format} [hw : w.IsWF]
    (hwp : w.p = f.p) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) (hge_w : (2 : Rat) ^ w.emin ≤
        q.abs) :
    X86Float.EnvOps.tinyWide f (roundBits w rm q).1 = isTiny f rm q := by
  have hwfb : w.fracBits = f.fracBits := by unfold Format.fracBits; lia
  have ha := abs_pos_of_ne hq
  have hE_ge := le_floorLog2_of_pow_le ha hge_w
  let Qu := floorLog2 q.abs - (f.fracBits : Int)
  let mu := roundToInt rm (decide (q < 0)) (q.abs / (2 : Rat) ^ Qu)
  have hwQ : w.quantumExp (floorLog2 q.abs) = Qu := by rw [quantumExp_of_le hE_ge, hwfb]
  have hmu_ge : 2 ^ w.fracBits ≤ mu := by
    have hfl : 2 ^ w.fracBits ≤ (q.abs / (2 : Rat) ^ Qu).floor.toNat := by
      rw [← hwQ]; exact cellT_ge ha hE_ge
    have := roundToInt_cases rm (decide (q < 0)) (q.abs / (2 : Rat) ^ Qu); lia
  have hf_le_we : f.emin ≤ w.emax := by
    have := emin_nonpos (f := f); have :=
        emin_le_emax hw.wf; unfold Format.emin Format.emax at *; lia
  unfold X86Float.EnvOps.tinyWide isTiny; dsimp only
  rw [roundBits_def, decode_encode (round_valid hw.wf rm q), abs_eq_ite]
  have hov_tiny : ∀ s : Bool, (match (overflowValue w rm s).toRat? with
      | some r => decide (r ≠ 0 ∧ (if r < 0 then -r else r) < (2 : Rat) ^ f.emin)
      | none => false) = false := fun s => by
    have hmg : (2 : Rat) ^ f.emin ≤ w.maxFiniteRat :=
      Rat.le_trans (two_zpow_le hf_le_we) (pow_emax_le_maxFiniteRat hw.wf)
    have hmf : ∀ t : Bool, decide (Value.signRat t * w.maxFiniteRat ≠ 0 ∧
        (if Value.signRat t * w.maxFiniteRat < 0 then -(Value.signRat t * w.maxFiniteRat)
         else Value.signRat t * w.maxFiniteRat) < (2 : Rat) ^ f.emin) = false := fun t => by
      rw [decide_eq_false_iff_not]; intro ⟨_, hlt⟩; cases t <;> simp [Value.signRat] at hlt <;>
          grind
    cases rm <;> cases s <;>
      simp only [overflowValue, Bool.false_eq_true, ↓reduceIte, maxFinite_toRat? hw.wf, hmf] <;> rfl
  have hfin_eq : ∀ {s : Bool} {r : Rat}, 0 < r →
      decide (Value.signRat s * r ≠ 0 ∧
        (if Value.signRat s * r < 0 then -(Value.signRat s * r) else Value.signRat s * r) < (2 :
            Rat) ^ f.emin) =
      decide (r < (2 : Rat) ^ f.emin) := fun {s r} hr => by
    cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul,
        decide_eq_decide] <;>
      exact ⟨fun h => by grind, fun h => by grind⟩
  have hnorm : ∀ {s : Bool} {Q' : Int} {m : Nat}, w.emin - w.fracBits ≤ Q' → 2 ^ w.fracBits ≤ m →
      (Value.finite s (Q' - (w.emin - (w.fracBits : Int)) + 1).toNat (m - 2 ^ w.fracBits) : Value
          w).toRat? =
      some (Value.signRat s * ((m : Rat) * (2 : Rat) ^ Q')) := fun {s Q' m} hQ' hm => by
    have hbe : (Q' - (w.emin - (w.fracBits : Int)) + 1).toNat ≠ 0 := by lia
    rw [Value.toRat?_finite, Value.sig_finite_pos _ _ hbe, Value.qexp_finite_pos _ _ hbe,
        Nat.add_sub_cancel' hm,
      Rat.mul_assoc,
      show ((Q' - (w.emin - (w.fracBits : Int)) + 1).toNat : Int) - w.bias - w.fracBits = Q'
          by unfold Format.emin at *; lia]
  unfold round roundWith; rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]; dsimp only
  rw [abs_eq_ite, hwQ]
  have hmu_def : roundToInt rm (decide (q < 0)) (q.abs / (2 : Rat) ^ Qu) = mu := rfl
  have hQu_def : floorLog2 q.abs - (f.fracBits : Int) = Qu := rfl
  rw [hQu_def, hmu_def]
  by_cases hcarry : mu = 2 ^ w.p
  · simp only [hcarry, ↓reduceIte]
    by_cases hov : w.maxQuantumExp < Qu + 1
    · simp only [hov, ↓reduceIte]; refine Eq.trans (hov_tiny (decide (q < 0))) (Eq.symm ?_)
      rw [decide_eq_false_iff_not, Rat.not_lt]
      have hge1 : (2 : Rat) ^ f.emin ≤ (2 : Rat) ^ (Qu + (w.p : Nat)) :=
        two_zpow_le (by unfold Format.maxQuantumExp at hov; have := fracBits_add_one hw.wf; lia)
      rwa [pow_add_nat] at hge1
    · simp only [hov, ↓reduceIte, Nat.lt_irrefl]
      rw [hnorm (Q' := Qu + 1) (m := 2 ^ w.fracBits)
          (by unfold Qu; rw [← hwfb]; lia) (Nat.le_refl _),
        show ((2 ^ w.fracBits : Nat) : Rat) * (2 : Rat) ^ (Qu + 1) = ((2 ^ w.p : Nat) : Rat) * (2 :
            Rat) ^ Qu by
          rw [← pow_add_nat, ← pow_add_nat]; congr 1; have := fracBits_add_one hw.wf; lia]
      exact hfin_eq (natMul_pow_pos (Nat.two_pow_pos _) Qu)
  · simp only [hcarry, ↓reduceIte]
    by_cases hov : w.maxQuantumExp < Qu
    · simp only [hov, ↓reduceIte]; refine Eq.trans (hov_tiny (decide (q < 0))) (Eq.symm ?_)
      rw [decide_eq_false_iff_not, Rat.not_lt]
      exact Rat.le_trans (two_zpow_le
          (by unfold Format.maxQuantumExp at hov; lia)) ((pow_le_natMul Qu).mpr hmu_ge)
    · simp only [hov, ↓reduceIte, show ¬ mu < 2 ^ w.fracBits by lia]
      rw [hnorm (by unfold Qu; rw [← hwfb]; lia) hmu_ge]
      exact hfin_eq (natMul_pow_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hmu_ge) Qu)

end TininessAndRounding

/-! ## Section 2: Generic Always-Flushing `IEEEFloat.Policy` Soundness -/

/-- Minimal admissibility requirements on an `IEEEFloat.Policy` for value-level soundness:
every NaN-producing rule returns a quiet NaN. -/
structure PolicyAdmissible (P : Policy) (f : Format) : Prop where
  lawful : P.nan.Lawful
  nan1_isQNaN : ∀ a : Bits f, a.isNaN = true → ∃ r fl, P.nan.nan1 a = some (r, fl) ∧ r.isQNaN = true
  nan2_isQNaN : ∀ a b : Bits f, (a.isNaN || b.isNaN) = true →
      ∃ r fl, P.nan.nan2 a b = some (r, fl) ∧ r.isQNaN = true
  nan3_isQNaN : ∀ x y z : Bits f, (x.isNaN || y.isNaN || z.isNaN) = true →
      ∃ r fl, P.nan.nan3 x y z = some (r, fl) ∧ r.isQNaN = true
  defaultNaN_isQNaN : (P.nan.defaultNaN f).isQNaN = true

section GenericPolicy

open NondetFlushFloat

variable {P : Policy} {f : Format} [hf : f.IsWF]

omit hf in
private theorem PolicyAdmissible.toGen (hP : PolicyAdmissible P f) : Soundness.PolicyAdmissible P
    f :=
  ⟨hP.lawful, hP.nan1_isQNaN, hP.nan2_isQNaN, hP.nan3_isQNaN, hP.defaultNaN_isQNaN⟩

omit hf in
private theorem PolicyAdmissible.ofGen (hP : Soundness.PolicyAdmissible P f) : PolicyAdmissible P
    f :=
  ⟨hP.lawful, hP.nan1_isQNaN, hP.nan2_isQNaN, hP.nan3_isQNaN, hP.defaultNaN_isQNaN⟩

theorem flushIn_not_subnormal (fl : Flags) (a : Bits f) : (flushIn fl a).1.isSubnormal = false := by
  unfold flushIn; cases h : a.isSubnormal
  · simp [h]
  · simp only [↓reduceIte, Bits.isSubnormal, decode_encode (zero_valid a.sign)]; rfl

theorem flushVal_eq_val_flushIn (fl : Flags) (a : Bits f) :
    flushVal (ofIEEE a) = (ofIEEE (flushIn fl a).1).val := by
  unfold flushVal; rw [normVal?_getD_eq_val_flush_true, flush_true_eq_flushIn fl a]

theorem flushVal_of_not_subnormal {a : Bits f} (hns : a.isSubnormal = false) :
    flushVal (ofIEEE a) = (ofIEEE a).val := by
  unfold flushVal; rw [normVal?_of_not_subnormal hns]; rfl

theorem policy_finite_flush_rounds {flO : Flags} (hfo : P.flushOutput f = some flO)
    (rm : RoundingMode) (q : Rat) (zs : Bool) {ozs : Option Bool} (hz : q = 0 → ∀ s ∈ ozs, zs = s) :
    Rounds f.toCore q ozs (ofIEEE (P.finite f rm q zs).1) := by
  unfold Policy.finite Policy.roundBits Policy.round
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte]; exact rounds_zero_of_sign ozs zs (hz rfl)
  · simp only [hq, ↓reduceIte, hfo]
    cases ht : isTinyWith P.tininess f rm q
    · simp only [hq, ne_eq, not_false_eq_true, Bool.false_eq_true, and_false, ↓reduceIte]
      exact roundWith_flush_rounds P.tininess rm hq ozs ht
    · simp only [hq, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact rounds_flush_zero hq ozs (isTinyWith_abs_lt_emin P.tininess rm hq ht)

theorem policy_finite_noFlush_rounds (hfo : P.flushOutput f = none)
    (rm : RoundingMode) (q : Rat) (zs : Bool) {ozs : Option Bool} (hz : q = 0 → ∀ s ∈ ozs, zs = s) :
    match (ofIEEE (P.finite f rm q zs).1).val with
    | .nan => False
    | .inf t => SignOk q ozs t ∧ (q < -maxFinite f.toCore ∨ maxFinite f.toCore < q)
    | .fin t rv => SignOk q ozs t ∧
        BracketsOn (NondetFloatCore.Representable f.toCore) (· ≤ q) (q ≤ ·) rv :=
  Soundness.policy_finite_rounds_gradual hfo rm q zs hz

private theorem realizeSound_flush {flO : Flags} (hfo : P.flushOutput f = some flO) (rm :
    RoundingMode) :
    Soundness.RealizeSound P f rm (realize f.toCore) where
  nan_ok r hq _ hQ := hQ _ ((isQNaN_toCore r).trans hq)
  inf_ok _ _ hQ := by rw [← inf_toCore]; exact hQ
  fin_ok q zs ozs hz _ hQ := hQ _ (policy_finite_flush_rounds hfo rm q zs hz)
  zero_ok s ozs hs _ hQ := hQ _ (rounds_zero_of_sign ozs s hs)
  sqrt_ok a hpos _ hQ := by
    unfold Spec.sqrtPosP; rw [hfo]
    cases ht : Spec.sqrtTiny P.tininess f rm (decode a).rat
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hQ _ (Round.sqrtPosWith_not_tiny_flushSqrtRounds P.tininess rm hpos ht)
    · simp only [↓reduceIte]
      exact hQ _ (Round.flushSqrtRounds_flush_zero (Round.sqrtTiny_lt_two_emin P.tininess rm hpos
          ht))

private def negVal : Val → Val
  | .nan => .nan | .inf s => .inf (!s) | .fin s q => .fin (!s) (-q)

omit P in
private theorem val_neg (x : CBits f.toCore) : x.neg.val = negVal x.val := by
  rcases x with ⟨b⟩; let a : Bits f := b
  change (ofIEEE a).neg.val = negVal (ofIEEE a).val; rw [neg_toCore]
  cases hd : decode a with
  | nan _ _ =>
    rw [val_nan
        (by simp [Bits.isNaN, IEEEFloat.RoundInterval.decode_neg, hd, Value.isNaN, Value.negate]),
      val_nan (by simp [Bits.isNaN, hd, Value.isNaN])]; rfl
  | inf s => rw [val_inf hd, val_inf (by rw [IEEEFloat.RoundInterval.decode_neg, hd]; rfl)]; rfl
  | finite s _ _ =>
    rw [val_toCore_finite a hd, val_toCore_finite _
        (by rw [IEEEFloat.RoundInterval.decode_neg, hd]; rfl)]
    simp only [negVal, Val.fin.injEq, true_and, Value.rat, Value.toRat?_finite, Option.getD_some,
        Value.sig, Value.qexp]
    cases s <;> simp [Value.signRat] <;> grind

omit P in
private theorem flush_neg_eq (d : Bool) (c : Bits f) : (ofIEEE c).neg.flush d = ((ofIEEE c).flush
    d).neg := by
  unfold NondetFloatCore.Bits.flush
  rw [neg_toCore, isSubnormal_toCore, isSubnormal_toCore, Spec.isSubnormal_neg, sign_toCore,
      sign_toCore, Spec.sign_neg]
  cases d <;> cases c.isSubnormal <;> simp [zero_toCore, neg_toCore]
  congr 1; apply decode_injective
  rw [IEEEFloat.RoundInterval.decode_neg, Spec.zero, Spec.zero, decode_encode (zero_valid _),
      decode_encode (zero_valid _)]; rfl

omit P in
private theorem flushVal_neg (a : Bits f) : flushVal (ofIEEE a).neg = negVal (flushVal (ofIEEE
    a)) := by
  unfold flushVal
  rw [neg_toCore, normVal?_getD_eq_val_flush_true, normVal?_getD_eq_val_flush_true, ← neg_toCore,
      flush_neg_eq, val_neg]

private theorem mul_negVal (x y : Val) : (negVal x).mul y = negVal (x.mul y) := by
  cases x <;> cases y <;> try rfl
  · rename_i sx sy; cases sx <;> cases sy <;> rfl
  · rename_i sx sy qy; by_cases h : qy = 0 <;> (cases sx <;> cases sy <;> simp [negVal, Val.mul, h])
  · rename_i sx qx sy
    have h0 : (-qx = 0) ↔ qx = 0 := by grind
    by_cases h : qx = 0 <;> (cases sx <;> cases sy <;> simp [negVal, Val.mul, h, h0])
  · rename_i sx qx sy qy
    simp only [negVal, Val.mul, Val.fin.injEq]; exact ⟨by cases sx <;> cases sy <;>
        decide, by grind⟩

omit P in
private theorem normalRep_neg {q : Rat} (h : NormalRep f.toCore q) : NormalRep f.toCore (-q) := by
  obtain ⟨⟨a⟩, ha⟩ := h; let b : Bits f := a
  change (ofIEEE b).toNormalRat? = some q at ha; refine ⟨(ofIEEE b).neg, ?_⟩
  cases hs : b.isSubnormal
  · rw [bits_toNormalRat?_eq_toRat? ((isSubnormal_toCore b).trans hs)] at ha
    rw [neg_toCore, bits_toNormalRat?_eq_toRat? ((isSubnormal_toCore _).trans
        (by rw [Spec.isSubnormal_neg, hs]))]
    have hvn := val_neg (ofIEEE b); rw [bits_toRat?_eq_some_iff.mp ha, neg_toCore] at hvn
    unfold NondetFloatCore.Bits.toRat?; rw [hvn]; rfl
  · unfold NondetFloatCore.Bits.toNormalRat? at ha; rw [(normVal?_none_iff b).mpr hs] at ha;
      cases ha

omit P in
private theorem rounds_neg {q : Rat} {zs : Option Bool} {r : CBits f.toCore}
    (hr : Rounds f.toCore q zs r) : Rounds f.toCore (-q) (zs.map (!·)) r.neg := by
  rcases r with ⟨rb⟩; let b : Bits f := rb
  change Rounds f.toCore q zs (ofIEEE b) at hr;
      change Rounds f.toCore (-q) (zs.map (!·)) (ofIEEE b).neg
  have hok : ∀ {s : Bool}, SignOk q zs s → SignOk (-q) (zs.map (!·)) (!s) :=
    fun h => ⟨fun hlt => by rw [h.2.1 (by grind)]; rfl, fun hgt => by rw [h.1 (by grind)]; rfl,
      fun h0 _ ht => by
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht; rw [h.2.2 (by grind) u hu]⟩
  unfold Rounds at hr ⊢; cases hs : b.isSubnormal
  · rw [normVal?_of_not_subnormal hs] at hr
    rw [neg_toCore, normVal?_of_not_subnormal
        (by rw [Spec.isSubnormal_neg, hs]), ← neg_toCore, val_neg]
    cases hv : (ofIEEE b).val with
    | nan => rw [hv] at hr; exact hr.elim
    | inf _ => rw [hv] at hr; exact ⟨hok hr.1, by have := hr.2; grind⟩
    | fin _ _ =>
      rw [hv] at hr; refine ⟨hok hr.1, ?_⟩
      rcases hr.2 with ⟨hgt, hbr⟩ | ⟨_, hlt⟩
      · left; refine ⟨by rwa [Rat.abs_neg], fun y hy => ?_⟩
        have ⟨h1, h2⟩ := hbr (-y) (normalRep_neg hy)
        exact ⟨fun h => by have := h2 (by grind); grind, fun h => by have := h1 (by grind); grind⟩
      · right; rw [Rat.abs_neg]; exact ⟨by grind, hlt⟩
  · rw [(normVal?_none_iff b).mpr hs] at hr; exact hr.elim

omit P in
private theorem realize_negVal {v : Val} {Q : CBits f.toCore → Prop}
    (h : realize f.toCore (negVal v).exact Q) : realize f.toCore v.exact (fun r => Q r.neg) := by
  cases v with
  | nan =>
    intro r hr; rcases r with ⟨rb⟩; let rbb : Bits f := rb; apply h (ofIEEE rbb).neg
    change (ofIEEE rbb).isQNaN = true at hr; change (ofIEEE rbb).neg.isQNaN = true
    rw [neg_toCore, isQNaN_toCore]; rw [isQNaN_toCore] at hr
    unfold Bits.isQNaN at hr ⊢; rw [IEEEFloat.RoundInterval.decode_neg]
    cases hd : decode rbb <;> rw [hd] at hr <;> simp_all [Value.isQNaN, Value.cls, Value.negate]
  | inf s =>
    have hinf : (NondetFloatCore.Bits.inf f.toCore s).neg = NondetFloatCore.Bits.inf f.toCore
        (!s) := by
      rw [inf_toCore, inf_toCore, neg_toCore]; congr 1; apply decode_injective
      rw [IEEEFloat.RoundInterval.decode_neg, Spec.inf, Spec.inf,
        decode_encode (v := Value.inf _) trivial, decode_encode (v := Value.inf _) trivial]; rfl
    simpa [negVal, realize, hinf] using h
  | fin _ _ => exact fun _ hr => h _ (rounds_neg hr)

/-! ### Arithmetic Soundness (`add`, `sub`, `mul`, `nmul`, `div`, `sqrt`, `fma`) -/

local macro "mkPolicyBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString
    let thm := mkIdent <| .mkSimple ("spec_" ++ s ++ "_sound")
    let fOp := mkIdent <| `NondetFlushFloat ++ op.getId
    let sOp := mkIdent <| `IEEEFloat.Spec ++ op.getId
    let gThm := mkIdent <| `Soundness ++ .mkSimple ("spec_" ++ s ++ "_noFlush_gen")
    `(theorem $thm (hP : PolicyAdmissible P f) {flI flO : Flags}
          (hfi : P.flushInput f = some flI) (hfo : P.flushOutput f = some flO)
          (rm : RoundingMode) (a b : Bits f) :
          ($fOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($sOp P f rm a b).1) := by
        unfold $fOp; rw [flushVal_eq_val_flushIn flI a, flushVal_eq_val_flushIn flI b]
        have h := $gThm hP.toGen.noFlush rfl rm
          (realizeSound_flush (P := { P with flushInput := fun _ =>
              none }) hfo rm) (flushIn flI a).1 (flushIn flI b).1
        unfold $sOp Policy.unpack2 at h ⊢; rw [hfi]; exact h)
  return ⟨mkNullNode cmds⟩

mkPolicyBinOps add mul div

section PolicyArith

variable (hP : PolicyAdmissible P f) {flI flO : Flags}
  (hfi : P.flushInput f = some flI) (hfo : P.flushOutput f = some flO) (rm : RoundingMode)
include hP hfi hfo

theorem spec_sub_sound (a b : Bits f) :
    (sub (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.sub P f rm a b).1) := by
  unfold sub add; rw [flushVal_eq_val_flushIn flI a, flushVal_neg, flushVal_eq_val_flushIn flI b,
      ← val_neg]
  have h := Soundness.spec_sub_noFlush_gen hP.toGen.noFlush rfl rm
    (realizeSound_flush (P := { P with flushInput := fun _ =>
        none }) hfo rm) (flushIn flI a).1 (flushIn flI b).1
  unfold Spec.sub Policy.unpack2 at h ⊢; rw [hfi]; exact h

theorem spec_nmul_sound (a b : Bits f) :
    (nmul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.neg f (Spec.mul P f rm a b).1)) :=
        fun Q hQ => by
  rw [← neg_toCore]; apply spec_mul_sound hP hfi hfo rm a b (fun r => Q r.neg)
  unfold nmul at hQ; unfold mul at hQ ⊢; rw [flushVal_neg, mul_negVal] at hQ;
      exact realize_negVal hQ

theorem spec_sqrt_sound (a : Bits f) :
    (sqrt (ofIEEE a)).Allows (ofIEEE (Spec.sqrt P f rm a).1) := by
  unfold sqrt; rw [flushVal_eq_val_flushIn flI a]
  have h := Soundness.spec_sqrt_noFlush_gen hP.toGen.noFlush rfl rm
    (realizeSound_flush (P := { P with flushInput := fun _ => none }) hfo rm) (flushIn flI a).1
  unfold Spec.sqrt Policy.unpack1 at h ⊢; rw [hfi]; exact h

theorem spec_fma_sound (x y z : Bits f) :
    (fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE (Spec.fma P f rm x y z).1) := by
  unfold fma; rw [flushVal_eq_val_flushIn flI x, flushVal_eq_val_flushIn flI y,
      flushVal_eq_val_flushIn flI z]
  have h := Soundness.spec_fma_noFlush_gen hP.toGen.noFlush rfl rm
    (realizeSound_flush (P := { P with flushInput := fun _ => none }) hfo rm)
    (flushIn flI x).1 (flushIn flI y).1 (flushIn flI z).1
  unfold Spec.fma Policy.unpack3 at h ⊢; rw [hfi]; exact h

end PolicyArith

/-! ### Conversions (`convertWith`, `ofInt`, `toInt`, `toIntTrunc`) -/

theorem spec_convertWith_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (hnc : ∀ a : Bits src, a.isNaN = true → (P.nan.convert src dst a).1.isQNaN = true)
    (rm : RoundingMode) (a : Bits src) (hhook : P.convertHook rm src dst a = none) :
    (convertWith (P.flushInput src).isSome (P.flushOutput dst).isSome
      (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE (Spec.convert P rm src dst
          a).1) := fun Q hQ => by
  let P' : Policy := { P with flushInput := fun _ => none, convertHook := fun _ _ _ _ => none }
  have hbody : ∀ x : Bits src,
      (match (ofIEEE x).val with
        | .nan => qnan Q | .inf s => Q (NondetFloatCore.Bits.inf dst.toCore s)
        | .fin s q => if (P.flushOutput dst).isSome = true
          then ∀ r, Rounds dst.toCore q (some s) r → Q r
          else ∀ r, NondetFloatCore.RoundsFullVal dst.toCore q (some s) r.val → Q r) →
      Q (ofIEEE (Spec.convert P' rm src dst x).1) := fun x hx => by
    cases hfo : P.flushOutput dst with
    | none =>
      exact Soundness.spec_convert_noFlush_gen (P :=
          P') rfl rm (Soundness.realizeSound_gradual (P := P') hfo rm)
        hnc x rfl Q
            (by
              cases hv : (ofIEEE x).val <;>
                (rw [hfo, hv] at hx
                 simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hx; exact hx))
    | some flO =>
      exact Soundness.spec_convert_noFlush_gen (P := P') rfl rm (realizeSound_flush (P :=
          P') hfo rm)
        hnc x rfl Q
            (by
              cases hv : (ofIEEE x).val <;>
                (rw [hfo, hv] at hx
                 simp only [Option.isSome_some, ↓reduceIte] at hx; exact hx))
  unfold convertWith at hQ; unfold Spec.convert Policy.unpack1; rw [hhook]; dsimp only
  cases hfi : P.flushInput src with
  | none =>
    rw [hfi] at hQ
    exact hbody a
      (by simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ)
  | some flI =>
    rw [hfi] at hQ
    exact hbody (flushIn flI a).1
      (by simp only [Option.isSome_some, ↓reduceIte, flushVal_eq_val_flushIn flI] at hQ; exact hQ)

theorem spec_ofInt_sound {flO : Flags} (hfo : P.flushOutput f = some flO) (rm : RoundingMode) (n :
    Int) :
    (ofInt (f := f.toCore) n).Allows (ofIEEE (Spec.ofInt P f rm n).1) :=
  fun _ hQ => hQ _ (policy_finite_flush_rounds hfo rm n false fun _ _ hs => by simpa using hs)

omit P in
private theorem flush_idemp_of_not_subnormal {a : Bits f} (hns : a.isSubnormal = false) (d : Bool) :
    (ofIEEE a).flush d = ofIEEE a :=
        bits_flush_of_not_subnormal ((isSubnormal_toCore a).trans hns) d

section PolicyFlushIn

variable {flI : Flags} (hfi : P.flushInput f = some flI)
include hfi

theorem spec_toInt_sound (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    (toInt signed w (ofIEEE a)).Allows (Spec.toInt P f rm signed w a).1 := fun Q hQ => by
  have h := Soundness.gradual_toInt_sound (P := { P with flushInput := fun _ =>
      none }) rfl rm signed w (flushIn flI a).1 Q
  simp only [Spec.toInt, Policy.unpack1, hfi] at h ⊢; apply h
  unfold toInt toIntBy at hQ; rw [flushVal_eq_val_flushIn flI a] at hQ
  unfold NondetFloat.toInt NondetFloat.toIntBy NondetFloatCore.Bits.toRat?
  cases hv : (ofIEEE (flushIn flI a).1).val <;> rwa [hv] at hQ

theorem spec_toIntTrunc_sound (signed : Bool) (w : Nat) (a : Bits f) :
    (toIntTrunc signed w (ofIEEE a)).Allows (Spec.toInt P f .towardZero signed w a).1 :=
        fun Q hQ => by
  have h := Soundness.gradual_toInt_trunc_sound (P := { P with flushInput := fun _ =>
      none }) rfl signed w (flushIn flI a).1 Q
  simp only [Spec.toInt, Policy.unpack1, hfi] at h ⊢; apply h
  unfold toIntTrunc toIntBy at hQ; rw [flushVal_eq_val_flushIn flI a] at hQ
  unfold NondetFloat.toIntTrunc NondetFloat.toIntBy NondetFloatCore.Bits.toRat?
  cases hv : (ofIEEE (flushIn flI a).1).val <;> rwa [hv] at hQ

/-! ### Comparisons & Min/Max (`compare`, `cmpPred`, `minMax`, `minMaxNum`) -/

theorem spec_compare_sound (signaling : Bool) (a b : Bits f) :
    (NondetFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows (Spec.compare P f signaling a
        b).1.toOrdering := fun Q hQ => by
  unfold NondetFlushFloat.compare at hQ; unfold Spec.compare Policy.unpack2; rw [hfi]; dsimp only
  rwa [flushVal_eq_val_flushIn flI a, flushVal_eq_val_flushIn flI b, val_cmp_eq_cmp] at hQ

theorem spec_cmpPred_sound (p : CmpPred) (a b : Bits f) :
    (cmpPred (cmpPredToCore p) (ofIEEE a) (ofIEEE b)).Allows (CmpPred.spec P f p a b) :=
        fun Q hQ => by
  rw [CmpPred.spec_eq_holds, ← cmpPred_holds_eq, ← CmpPred.compare_fst]
  exact spec_compare_sound hfi false a b (fun c => Q ((cmpPredToCore p).holds c)) hQ

end PolicyFlushIn

theorem spec_minMax_sound (hP : PolicyAdmissible P f) {flI : Flags} (hfi : P.flushInput f = some
    flI)
    (max : Bool) (a b : Bits f) :
    (minMax max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.minMax754 P f max a b).1) :=
        fun Q hQ => by
  have h := Soundness.gradual_minMax754_sound hP.toGen.noFlush rfl max (flushIn flI a).1 (flushIn
      flI b).1 Q
  unfold Spec.minMax754 Policy.unpack2 at h ⊢; rw [hfi]; apply h
  unfold minMax daz2 minMaxCore at hQ; unfold NondetFloat.minMax minMaxCore NondetFloat.compare
  rwa [flush_true_eq_flushIn flI a, flush_true_eq_flushIn flI b] at hQ

theorem spec_minMaxNum_sound (hP : PolicyAdmissible P f) {flI : Flags} (hfi : P.flushInput f = some
    flI)
    (max : Bool) (a b : Bits f) :
    (minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.minMaxNumber754 P f max a
        b).1) := fun Q hQ => by
  have h := Soundness.gradual_minMaxNumber754_sound hP.toGen.noFlush rfl max (flushIn flI a).1
      (flushIn flI b).1 Q
  unfold Spec.minMaxNumber754 Policy.unpack2 at h ⊢; rw [hfi]; apply h
  unfold minMaxNum daz2 minMaxNumCore at hQ;
      unfold NondetFloat.minMaxNum minMaxNumCore NondetFloat.compare
  rwa [flush_true_eq_flushIn flI a, flush_true_eq_flushIn flI b] at hQ

end GenericPolicy

/-! ## Section 3: Concrete x86-64 `X86Float.EnvOps` Soundness (`DAZ = FTZ = 1`) -/

section X86Soundness

open X86Float NondetFlushFloat

theorem x86Policy_admissible {f : Format} [hf : f.IsWF] : PolicyAdmissible x86Policy f :=
  PolicyAdmissible.ofGen X86.x86Policy_admissible

theorem x86_convert_qnan (src dst : Format) [hdst : dst.IsWF] (a : Bits src)
    (ha : a.isNaN = true) : (x86Policy.nan.convert src dst a).1.isQNaN = true :=
  X86.x86_convert_qnan src dst a ha

theorem format_wide_isWF (f : Format) [hf : f.IsWF] : f.wide.IsWF := X86.format_wide_isWF f

theorem format_convWide_isWF (src dst : Format) [hdst : dst.IsWF] : (Format.convWide src
    dst).IsWF :=
  X86.format_convWide_isWF src dst

theorem format_intWide_isWF (f : Format) [hf : f.IsWF] (n : Int) : (f.intWide n).IsWF :=
  X86.format_intWide_isWF f n

private theorem wide_e_le (f : Format) : f.e ≤ f.wide.e := by unfold Format.wide; lia

private theorem daz_not_subnormal {f : Format} [f.IsWF] {env : Env} (hdaz : env.daz = true) (a :
    Bits f) :
    (EnvOps.daz env a).isSubnormal = false := by
  unfold EnvOps.daz; rw [hdaz, Bool.true_and]; cases h : a.isSubnormal
  · simp [h]
  · simp only [↓reduceIte, Bits.isSubnormal, decode_encode (zero_valid a.sign)]; rfl

private theorem flushVal_eq_val_daz {f : Format} [f.IsWF] {env : Env} (hdaz : env.daz = true) (a :
    Bits f) :
    flushVal (ofIEEE a) = (ofIEEE (EnvOps.daz env a)).val := by
  unfold flushVal; rw [normVal?_getD_eq_val_flush_true, ← hdaz, ← X86.daz_eq_flush env a]

private theorem wide_bias_facts (f : Format) [hf : f.IsWF] :
    2 ≤ 2 ^ (f.e - 1) ∧ 2 ≤ 2 ^ Nat.log2 f.p ∧ f.p < 2 * 2 ^ Nat.log2 f.p ∧
    f.wide.bias + 1 = 4 * 2 ^ (f.e - 1) * 2 ^ Nat.log2 f.p ∧ f.bias + 1 = 2 ^ (f.e - 1) := by
  have he2 := hf.wf.1; have hp2 := hf.wf.2
  have hlog1 : 1 ≤ Nat.log2 f.p := by rw [Nat.le_log2 (by lia)]; lia
  refine ⟨by simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ f.e - 1 by lia),
    by simpa using Nat.pow_le_pow_right (n := 2)
        (by decide) hlog1, ?_, ?_, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  · have hlt := (Nat.log2_lt (by lia : f.p ≠ 0)).mp (Nat.lt_succ_self _); rw [Nat.pow_succ] at hlt;
      lia
  · unfold Format.bias Format.wide
    rw [Nat.sub_add_cancel Nat.one_le_two_pow,
      show f.e + 2 + Nat.log2 f.p - 1 = (f.e - 1) + 2 + Nat.log2 f.p by lia, Nat.pow_add,
          Nat.pow_add]; lia

private theorem wide_emin_le_two_minQuantumExp (f : Format) [hf : f.IsWF] :
    f.wide.emin ≤ 2 * (f.emin - f.fracBits) := by
  obtain ⟨hB, hL, hp, hwb, hfb⟩ := wide_bias_facts f
  have := Nat.mul_le_mul_left (2 * 2 ^ (f.e - 1)) (show 1 ≤ 2 ^ Nat.log2 f.p by lia)
  have := Nat.mul_le_mul_right (2 ^ Nat.log2 f.p) (show 4 ≤ 2 * 2 ^ (f.e - 1) by lia)
  unfold Format.emin Format.fracBits; lia

private theorem wide_emin_le_minQuantumExp (f : Format) [hf : f.IsWF] :
    f.wide.emin ≤ f.emin - f.fracBits := by
  have := wide_emin_le_two_minQuantumExp f; have := emin_nonpos (f := f); lia

private theorem wide_emin_le_div_bound (f : Format) [hf : f.IsWF] :
    f.wide.emin ≤ f.emin - f.emax - 1 := by
  obtain ⟨_, hL, _, hwb, hfb⟩ := wide_bias_facts f
  have := Nat.mul_le_mul_left (4 * 2 ^ (f.e - 1)) (show 1 ≤ 2 ^ Nat.log2 f.p by lia)
  unfold Format.emin Format.emax; lia

private theorem convWide_emin_le_src_minQuantumExp (src dst : Format) [src.IsWF] [dst.IsWF] :
    (Format.convWide src dst).emin ≤ src.emin - src.fracBits := by
  have := wide_emin_le_minQuantumExp src
  have hle : src.wide.e ≤ (Format.convWide src dst).e := by unfold Format.convWide; lia
  have : src.wide.bias ≤ (Format.convWide src dst).bias := by
    unfold Format.bias
    have := Nat.pow_le_pow_right (n := 2)
        (by decide) (show src.wide.e - 1 ≤ (Format.convWide src dst).e - 1 by lia); lia
  unfold Format.emin at *; lia

private theorem val_fin_grid {f : Format} [hf : f.IsWF] {a : Bits f} {s : Bool} {q : Rat}
    (hv : (ofIEEE a).val = .fin s q) : ∃ k : Int,
        q = (k : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) := by
  cases hd : decode a with
  | nan _ _ => rw [val_nan (by simp [Bits.isNaN, hd, Value.isNaN])] at hv; cases hv
  | inf _ => rw [val_inf hd] at hv; cases hv
  | finite sa be m =>
    rw [val_toCore_finite a hd] at hv; injection hv with _ hq; subst hq
    have hle : f.emin - f.fracBits ≤ (Value.finite sa be m : Value f).qexp := by
      unfold Value.qexp Format.emin; lia
    let sig : Int := ((Value.finite sa be m : Value f).sig * 2 ^ ((Value.finite sa be m : Value
        f).qexp - (f.emin - f.fracBits)).toNat : Nat)
    refine ⟨if sa then -sig else sig, ?_⟩
    simp only [Value.rat, Value.toRat?_finite, Option.getD_some];
        rw [pow_shift (f.emin - f.fracBits) _ hle]
    cases sa <;> simp [Value.signRat, sig, Rat.intCast_natCast] <;> grind

private theorem int_mul_two_zpow_abs_ge {k : Int} {E : Int} (hne : (k : Rat) * (2 : Rat) ^ E ≠ 0) :
    (2 : Rat) ^ E ≤ ((k : Rat) * (2 : Rat) ^ E).abs := by
  have hk : k ≠ 0 := fun h0 => by subst h0; simp at hne
  have h1 : (1 : Rat) ≤ (k.natAbs : Rat) := Rat.natCast_le_natCast.mpr (by lia : 1 ≤ k.natAbs)
  have hpos := two_zpow_pos E
  have habs : ((k : Rat) * (2 : Rat) ^ E).abs = (k.natAbs : Rat) * (2 : Rat) ^ E := by
    rcases Int.le_total 0 k with h | h
    · rw [show (k : Rat) = (k.natAbs : Rat) by rw [← Rat.intCast_natCast, Int.natAbs_of_nonneg h],
        Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hpos))]
    · rw [show (k : Rat) = -(k.natAbs : Rat) by rw [← Rat.intCast_natCast]; exact_mod_cast
        (by lia : k = -(k.natAbs : Int)),
        show -((k.natAbs : Rat)) * (2 : Rat) ^ E = -((k.natAbs : Rat) * (2 : Rat) ^ E) by grind,
        Rat.abs_neg, Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hpos))]
  rw [habs]; simpa using Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hpos)

private theorem rep_two_emin {f : Format} (hf : f.WF) : Representable f ((2 : Rat) ^ f.emin) :=
  representable_of_onGrid_nonneg hf (pow_onGrid hf (Int.le_refl _)) (Rat.le_of_lt (two_zpow_pos _))
    (Rat.le_trans (two_zpow_le_iff.mpr (emin_le_emax hf)) (pow_emax_le_maxFiniteRat hf))

/-- Exact `x86Policy` output specification parameterized by format `g` and rounding mode `rm`. -/
private def X86ExactSpec (g : Format) [g.IsWF] (rm : RoundingMode) (ideal : Ideal) : WP (CBits
    g.toCore) := fun Q =>
  match ideal with
  | .nan => ∀ r : Bits g, r.isQNaN = true → Q (ofIEEE r)
  | .inf s => Q (ofIEEE (Spec.inf g s))
  | .fin q ozs => if q = 0 then ∀ s, (∀ t ∈ ozs, s = t) →
      Q (ofIEEE (Spec.zero g s)) else Q (ofIEEE (roundBits g rm q).1)
  | .sqrt x => Q (ofIEEE (Spec.sqrtPosWith .afterRounding g rm x).1)

private theorem realizeSound_x86Exact (g : Format) [g.IsWF] (rm : RoundingMode) :
    Soundness.RealizeSound x86Policy g rm (X86ExactSpec g rm) where
  nan_ok r hq _ hQ := hQ r hq
  inf_ok _ _ hQ := hQ
  fin_ok q zs _ hz _ hQ := by
    unfold X86ExactSpec at hQ; unfold Policy.finite Policy.roundBits Policy.round
    by_cases hq : q = 0
    · subst hq; simp only [↓reduceIte] at hQ ⊢; exact hQ zs (hz rfl)
    · simp only [hq, ↓reduceIte, x86Policy, roundBits_def, roundWith_afterRounding] at hQ ⊢;
        exact hQ
  zero_ok s _ hs _ hQ := hQ s hs
  sqrt_ok _ _ _ hQ := by unfold X86ExactSpec at hQ; simpa [Spec.sqrtPosP, x86Policy] using hQ

private theorem ofIEEE_eq {g : Format} [g.IsWF] {a b : Bits g} (h : ofIEEE a = ofIEEE b) : a = b :=
  congrArg NondetFloatCore.Bits.raw h

private def X86Bound (f w : Format) : Ideal → Prop
  | .fin q _ => q ≠ 0 → (2 : Rat) ^ w.emin ≤ q.abs
  | .sqrt x => (2 : Rat) ^ (2 * f.emin) ≤ x ∧
      (∃ a : Bits f, a.isSubnormal = false ∧ (decode a).rat = x) ∧
          (∃ aw : Bits w, (decode aw).rat = x)
  | _ => True

private theorem x86_rounded_flush_allows {f w : Format} [hf : f.IsWF] [hw : w.IsWF]
    (hwp : w.p = f.p) (he : f.e ≤ w.e) {env : Env} (hftz : env.ftz = true)
    {ideal : Ideal} {narrow : Bits f × Flags} {wide : Bits w × Flags} {res : Bits f} {fl : Flags}
    (hok : EnvOps.rounded env narrow wide = .ok res fl)
    (hN : (X86ExactSpec f env.mode ideal).Allows (ofIEEE narrow.1))
    (hW : (X86ExactSpec w env.mode ideal).Allows (ofIEEE wide.1))
    (hbound : X86Bound f w ideal) :
    (realize f.toCore ideal).Allows (ofIEEE res) := by
  rcases narrow with ⟨r0, fl0⟩
  unfold EnvOps.rounded at hok; dsimp only at hok hN
  repeat (split at hok; · cases hok)
  have hnt_ok : EnvOps.tinyWide f wide.1 = false → res = r0 := fun h => by
    simp only [hftz, h, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hok; split at hok;
        · cases hok
    cases hok; rfl
  have ht_ok : EnvOps.tinyWide f wide.1 = true → res = Spec.zero f r0.sign := fun h => by
    simp only [hftz, h, Bool.and_self, ↓reduceIte] at hok; split at hok; · cases hok
    cases hok; rfl
  cases ideal with
  | nan =>
    have hqN : r0.isQNaN = true := by
      have := hN (fun r => r.isQNaN = true) (fun r h =>
          (isQNaN_toCore r).trans h); rwa [isQNaN_toCore] at this
    have hqW : wide.1.isQNaN = true := by
      have := hW (fun r => r.isQNaN = true) (fun r h =>
          (isQNaN_toCore r).trans h); rwa [isQNaN_toCore] at this
    have hnt : EnvOps.tinyWide f wide.1 = false := by
      unfold EnvOps.tinyWide; unfold Bits.isQNaN at hqW
      cases hd : decode wide.1 <;> rw [hd] at hqW <;>
          simp_all [Value.isQNaN, Value.cls, Value.toRat?]
      split at hqW <;> (try split at hqW) <;> cases hqW
    rw [hnt_ok hnt]; exact fun _ hQ => hQ _ ((isQNaN_toCore r0).trans hqN)
  | inf s =>
    have hnt : EnvOps.tinyWide f wide.1 = false := by
      unfold EnvOps.tinyWide; rw [ofIEEE_eq (hW (· = ofIEEE (Spec.inf w s)) rfl), Spec.inf,
        decode_encode (v := Value.inf s) trivial]; rfl
    rw [hnt_ok hnt, ofIEEE_eq (hN (· = ofIEEE (Spec.inf f s)) rfl)]; exact fun _ hQ => by
      rw [← inf_toCore]; exact hQ
  | fin q zs =>
    by_cases hq : q = 0
    · subst hq
      obtain ⟨sN, hsN, heqN⟩ := hN (fun r => ∃ s, (∀ t ∈ zs, s = t) ∧ r = ofIEEE (Spec.zero f s))
        (by simp only [X86ExactSpec, ↓reduceIte]; exact fun s hs => ⟨s, hs, rfl⟩)
      obtain ⟨sW, heqW⟩ := hW (fun r => ∃ s, r = ofIEEE (Spec.zero w s))
        (by simp only [X86ExactSpec, ↓reduceIte]; exact fun s _ => ⟨s, rfl⟩)
      have hnt : EnvOps.tinyWide f wide.1 = false := by
        unfold EnvOps.tinyWide; rw [ofIEEE_eq heqW, Spec.zero, decode_encode (zero_valid sW)]
        simp [Value.zero, Value.toRat?_finite, Value.sig]
      rw [hnt_ok hnt, ofIEEE_eq heqN]; exact fun _ hQ => hQ _ (rounds_zero_of_sign zs sN hsN)
    · have heqN := ofIEEE_eq (hN (· = ofIEEE (roundBits f env.mode q).1)
        (by simp [X86ExactSpec, hq]))
      have ht_eq : EnvOps.tinyWide f wide.1 = isTiny f env.mode q := by
        rw [ofIEEE_eq (hW (· = ofIEEE (roundBits w env.mode q).1) (by simp [X86ExactSpec, hq]))]
        exact tinyWide_roundBits_eq_isTiny hwp env.mode hq (hbound hq)
      cases ht : isTiny f env.mode q
      · rw [hnt_ok (ht_eq.trans ht), heqN]
        exact fun _ hQ => hQ _ (roundBits_flush_rounds .afterRounding env.mode hq zs ht)
      · rw [ht_ok (ht_eq.trans ht), heqN, roundBits_def,
          bits_sign_encode (round_valid hf.wf env.mode q),
          round_sign hf.wf env.mode hq]
        exact fun _ hQ => hQ _ (rounds_flush_zero hq zs (isTinyWith_abs_lt_emin .afterRounding
            env.mode hq ht))
  | sqrt x =>
    obtain ⟨hx_ge, ⟨a, hans, ha_eq⟩, ⟨aw, haw_eq⟩⟩ := hbound
    have hx_pos := Std.lt_of_lt_of_le (two_zpow_pos _) hx_ge
    obtain ⟨rvW, hvalW, hbrW⟩ := sqrtPosWith_full_spec (f :=
        w) .afterRounding env.mode (haw_eq ▸ hx_pos)
    rw [haw_eq] at hvalW hbrW
    rw [← ofIEEE_eq (hW (· = ofIEEE (Spec.sqrtPosWith .afterRounding w env.mode x).1) rfl)] at hvalW
    have hrvW_ge : (2 : Rat) ^ f.emin ≤ rvW :=
      (hbrW _ ((representable_toCore _).mpr ((rep_two_emin hf.wf).widen hf.wf hw.wf
          (by lia) he))).1 <|
        Or.inr (by rw [← two_zpow_add, show f.emin + f.emin = 2 * f.emin by lia]; exact hx_ge)
    have htrW : (decode wide.1).toRat? = some rvW := by
      have h1 : (ofIEEE wide.1).toRat? = some rvW := by
        unfold NondetFloatCore.Bits.toRat?; rw [hvalW]
      rwa [toRat?_toCore] at h1
    have hnt : EnvOps.tinyWide f wide.1 = false := by
      unfold EnvOps.tinyWide; rw [htrW, decide_eq_false_iff_not]; intro ⟨_, hlt⟩; have :=
          two_zpow_pos f.emin; grind
    rw [hnt_ok hnt, ofIEEE_eq (hN (· = ofIEEE (Spec.sqrtPosWith .afterRounding f env.mode x).1)
        rfl)]
    obtain ⟨_, hsr⟩ := sqrtPosWith_flush_sqrtRounds .afterRounding env.mode hans (ha_eq ▸ hx_pos)
    rw [ha_eq] at hsr; exact fun _ hQ => hQ _ hsr

section X86Ops

variable {f : Format} [hf : f.IsWF]

section X86Rounded

variable {env : Env} (hdaz : env.daz = true) (hftz : env.ftz = true)
include hdaz hftz

theorem x86_envOps_add_sound (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.add f env a b =
    .ok r fl) :
    (add (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := by
  letI : f.wide.IsWF := format_wide_isWF f
  unfold EnvOps.add at hok; dsimp only at hok
  unfold add; rw [flushVal_eq_val_daz hdaz a, flushVal_eq_val_daz hdaz b]
  generalize EnvOps.daz env a = x at hok ⊢; generalize EnvOps.daz env b = y at hok ⊢
  have hN := Soundness.spec_add_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f env.mode) x y
  have hW := Soundness.spec_add_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f.wide env.mode)
    (EnvOps.widen x) (EnvOps.widen y)
  rw [X86.val_widen, X86.val_widen] at hW
  refine x86_rounded_flush_allows (f := f) (w := f.wide) rfl (wide_e_le f) hftz hok hN hW ?_
  clear hok hN hW
  cases hvx : (ofIEEE x).val <;> cases hvy : (ofIEEE y).val <;> dsimp only [Val.add, X86Bound] <;>
      try trivial
  · rename_i sx sy; by_cases h : sx = sy <;> simp [h]
  · intro h0; obtain ⟨kx, rfl⟩ := val_fin_grid hvx; obtain ⟨ky, rfl⟩ := val_fin_grid hvy
    have hs : (kx : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) + (ky : Rat) * (2 : Rat) ^ (f.emin -
        f.fracBits) =
        ((kx + ky : Int) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) := by
          rw [Rat.intCast_add]; grind
    exact Rat.le_trans (two_zpow_le (wide_emin_le_minQuantumExp f))
        (by rw [hs]; exact int_mul_two_zpow_abs_ge (hs ▸ h0))

theorem x86_envOps_sub_sound (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.sub f env a b =
    .ok r fl) :
    (sub (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := by
  letI : f.wide.IsWF := format_wide_isWF f
  unfold EnvOps.sub at hok; dsimp only at hok
  unfold sub add; rw [flushVal_eq_val_daz hdaz a, flushVal_neg, flushVal_eq_val_daz hdaz b,
      ← val_neg]
  generalize EnvOps.daz env a = x at hok ⊢; generalize EnvOps.daz env b = y at hok ⊢
  have hN := Soundness.spec_sub_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f env.mode) x y
  have hW := Soundness.spec_sub_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f.wide env.mode)
    (EnvOps.widen x) (EnvOps.widen y)
  rw [val_neg, X86.val_widen, X86.val_widen] at hW; rw [val_neg]
  refine x86_rounded_flush_allows (f := f) (w := f.wide) rfl (wide_e_le f) hftz hok
      (by rwa [val_neg] at hN) hW ?_
  clear hok hN hW
  cases hvx : (ofIEEE x).val <;> cases hvy : (ofIEEE y).val <;>
      dsimp only [Val.add, negVal, X86Bound] <;> try trivial
  · rename_i sx sy; by_cases h : sx = !sy <;> simp [h]
  · intro h0; obtain ⟨kx, rfl⟩ := val_fin_grid hvx; obtain ⟨ky, rfl⟩ := val_fin_grid hvy
    have hs : (kx : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) + -((ky : Rat) * (2 : Rat) ^ (f.emin -
        f.fracBits)) =
        ((kx - ky : Int) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) := by
          rw [Rat.intCast_sub]; grind
    exact Rat.le_trans (two_zpow_le (wide_emin_le_minQuantumExp f))
        (by rw [hs]; exact int_mul_two_zpow_abs_ge (hs ▸ h0))

theorem x86_envOps_mul_sound (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.mul f env a b =
    .ok r fl) :
    (mul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := by
  letI : f.wide.IsWF := format_wide_isWF f
  unfold EnvOps.mul at hok; dsimp only at hok
  unfold mul; rw [flushVal_eq_val_daz hdaz a, flushVal_eq_val_daz hdaz b]
  generalize EnvOps.daz env a = x at hok ⊢; generalize EnvOps.daz env b = y at hok ⊢
  have hN := Soundness.spec_mul_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f env.mode) x y
  have hW := Soundness.spec_mul_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f.wide env.mode)
    (EnvOps.widen x) (EnvOps.widen y)
  rw [X86.val_widen, X86.val_widen] at hW
  refine x86_rounded_flush_allows (f := f) (w := f.wide) rfl (wide_e_le f) hftz hok hN hW ?_
  clear hok hN hW
  cases hvx : (ofIEEE x).val <;> cases hvy : (ofIEEE y).val <;> dsimp only [Val.mul, X86Bound] <;>
      try trivial
  · rename_i _ _ qy; by_cases h : qy = 0 <;> simp [h]
  · rename_i _ qx _; by_cases h : qx = 0 <;> simp [h]
  · intro h0; obtain ⟨kx, rfl⟩ := val_fin_grid hvx; obtain ⟨ky, rfl⟩ := val_fin_grid hvy
    have hp : (kx : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) * ((ky : Rat) * (2 : Rat) ^ (f.emin -
        f.fracBits)) =
        ((kx * ky : Int) : Rat) * (2 : Rat) ^ (2 * (f.emin - f.fracBits)) := by
      rw [Rat.intCast_mul, show 2 * (f.emin - (f.fracBits : Int)) = (f.emin - f.fracBits) +
          (f.emin - f.fracBits) by lia,
        two_zpow_add]; grind
    exact Rat.le_trans (two_zpow_le (wide_emin_le_two_minQuantumExp f))
        (by rw [hp]; exact int_mul_two_zpow_abs_ge (hp ▸ h0))

omit env hdaz hftz in
private theorem rat_div_abs (u v : Rat) (hv : v ≠ 0) : (u / v).abs = u.abs / v.abs := by
  have hm : ∀ x y : Rat, (x * y).abs = x.abs * y.abs := fun x y => by
    rcases Rat.le_total (a := 0) (b := x) with hx | hx <;> rcases Rat.le_total (a := 0) (b :=
        y) with hy | hy
    · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy, Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
    · have := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
      rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy, Rat.abs_of_nonpos (by grind)]; grind
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
      rw [Rat.abs_of_nonpos hx, Rat.abs_of_nonneg hy, Rat.abs_of_nonpos (by grind)]; grind
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
      rw [Rat.abs_of_nonpos hx, Rat.abs_of_nonpos hy, Rat.abs_of_nonneg (by grind)]; grind
  rw [← (show (u / v).abs * v.abs = u.abs by rw [← hm, Rat.div_mul_cancel hv]),
    Rat.mul_div_cancel (Rat.ne_of_gt (abs_pos_of_ne hv))]

theorem x86_envOps_div_sound (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.div f env a b =
    .ok r fl) :
    (div (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := by
  letI : f.wide.IsWF := format_wide_isWF f
  unfold EnvOps.div at hok; dsimp only at hok
  unfold div; rw [flushVal_eq_val_daz hdaz a, flushVal_eq_val_daz hdaz b]
  have hnsx := daz_not_subnormal hdaz a
  generalize EnvOps.daz env a = x at hok hnsx ⊢; generalize EnvOps.daz env b = y at hok ⊢
  have hN := Soundness.spec_div_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f env.mode) x y
  have hW := Soundness.spec_div_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f.wide env.mode)
    (EnvOps.widen x) (EnvOps.widen y)
  rw [X86.val_widen, X86.val_widen] at hW
  refine x86_rounded_flush_allows (f := f) (w := f.wide) rfl (wide_e_le f) hftz hok hN hW ?_
  clear hok hN hW
  cases hvx : (ofIEEE x).val <;> cases hvy : (ofIEEE y).val <;> dsimp only [Val.div, X86Bound] <;>
      try trivial
  · simp
  · rename_i _ qx _ qy
    by_cases hqy : qy = 0
    · by_cases hqx : qx = 0 <;> simp [hqy, hqx]
    · simp only [hqy, ↓reduceIte, val_exact_fin]; intro h0
      have hx_ge : (2 : Rat) ^ f.emin ≤ qx.abs := normal_abs_ge_minNormal hnsx
        (by unfold NondetFloatCore.Bits.toRat?; rw [hvx]) (fun h => h0
            (by rw [h, Rat.div_def, Rat.zero_mul]))
      have hy_rep : NondetFloatCore.Representable f.toCore qy :=
        ⟨ofIEEE y, by unfold NondetFloatCore.Bits.toRat?; rw [hvy]⟩
      have hy_lt : qy.abs < (2 : Rat) ^ (f.emax + 1) :=
        Std.lt_of_le_of_lt (toCore_maxFinite (f := f) ▸ representable_abs_le_maxFinite hy_rep)
          (maxFiniteRat_lt hf.wf)
      have hy_pos := abs_pos_of_ne hqy
      refine Rat.le_trans (two_zpow_le (wide_emin_le_div_bound f)) ?_
      rw [rat_div_abs qx qy hqy]
      have h1 : (2 : Rat) ^ (f.emin - f.emax - 1) * qy.abs ≤ (2 : Rat) ^ f.emin := by
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hy_lt) (Rat.le_of_lt (two_zpow_pos
            (f.emin - f.emax - 1)))
        rwa [← two_zpow_add, show f.emin - f.emax - 1 + (f.emax + 1) = f.emin by lia] at this
      have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 hx_ge) (Rat.le_of_lt
          (Rat.inv_pos.mpr hy_pos))
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hy_pos), Rat.mul_one,
          ← Rat.div_def] at h3

theorem x86_envOps_sqrt_sound (a : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.sqrt f env a =
    .ok r fl) :
    (sqrt (ofIEEE a)).Allows (ofIEEE r) := by
  letI : f.wide.IsWF := format_wide_isWF f
  unfold EnvOps.sqrt at hok; dsimp only at hok
  unfold sqrt; rw [flushVal_eq_val_daz hdaz a]
  have hnsx := daz_not_subnormal hdaz a
  generalize EnvOps.daz env a = x at hok hnsx ⊢
  have hN := Soundness.spec_sqrt_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f env.mode) x
  have hW := Soundness.spec_sqrt_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f.wide env.mode) (EnvOps.widen x)
  rw [X86.val_widen] at hW
  refine x86_rounded_flush_allows (f := f) (w := f.wide) rfl (wide_e_le f) hftz hok hN hW ?_
  clear hok hN hW
  cases hvx : (ofIEEE x).val with
  | nan => trivial
  | inf s => cases s <;> trivial
  | fin s q =>
    by_cases hq : q = 0
    · simp [Val.sqrt, hq, X86Bound]
    · cases s
      · simp only [Val.sqrt, hq, ↓reduceIte, X86Bound]
        have htr : (ofIEEE x).toRat? = some q := by unfold NondetFloatCore.Bits.toRat?; rw [hvx]
        have hpos : 0 < q := by
          cases hd : decode x with
          | nan _ _ => rw [val_nan (by simp [Bits.isNaN, hd, Value.isNaN])] at hvx; cases hvx
          | inf _ => rw [val_inf hd] at hvx; cases hvx
          | finite sx be m =>
            rw [val_toCore_finite x hd] at hvx; injection hvx with hs hqe; subst hs hqe
            have := natMul_pow_nonneg (Value.finite false be m : Value f).sig (Value.finite false
                be m : Value f).qexp
            simp only [Value.rat, Value.toRat?_finite, Option.getD_some, Value.signRat,
                Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at *; grind
        have hge : (2 : Rat) ^ f.emin ≤ q := by
          have := normal_abs_ge_minNormal hnsx htr hq; rwa [abs_of_pos hpos] at this
        have hdx : (decode x).rat = q := by
          rw [val_decode] at hvx; cases hd : decode x <;> rw [hd] at hvx <;> cases hvx; rfl
        have hdw : (decode (EnvOps.widen x)).rat = q := by
          have hw := X86.val_widen x; rw [hvx, val_decode] at hw;
              cases hd : decode (EnvOps.widen x) <;> rw [hd] at hw <;> cases hw; rfl
        exact ⟨Rat.le_trans (two_zpow_le
            (by have := emin_nonpos (f := f); lia)) hge, ⟨x, hnsx, hdx⟩, ⟨EnvOps.widen x, hdw⟩⟩
      · simp [Val.sqrt, hq, X86Bound]

theorem x86_envOps_fma_sound (x y z : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.fma f env x y
    z = .ok r fl) :
    (fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE r) := by
  letI : f.wide.IsWF := format_wide_isWF f
  unfold EnvOps.fma at hok; dsimp only at hok
  unfold fma; rw [flushVal_eq_val_daz hdaz x, flushVal_eq_val_daz hdaz y,
      flushVal_eq_val_daz hdaz z]
  generalize EnvOps.daz env x = a at hok ⊢; generalize EnvOps.daz env y = b at hok ⊢;
      generalize EnvOps.daz env z = c at hok ⊢
  have hN := Soundness.spec_fma_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f env.mode) a b c
  have hW := Soundness.spec_fma_noFlush_gen X86.x86Policy_admissible rfl env.mode
      (realizeSound_x86Exact f.wide env.mode)
    (EnvOps.widen a) (EnvOps.widen b) (EnvOps.widen c)
  rw [X86.val_widen, X86.val_widen, X86.val_widen] at hW
  refine x86_rounded_flush_allows (f := f) (w := f.wide) rfl (wide_e_le f) hftz hok hN hW ?_
  clear hok hN hW
  cases hm : (ofIEEE a).val.mul (ofIEEE b).val <;> cases hvc : (ofIEEE c).val <;>
    dsimp only [Val.add, X86Bound] <;> try trivial
  · rename_i s1 s2; by_cases h : s1 = s2 <;> simp [h]
  · rename_i _ _ _ qc; intro h0
    cases hva : (ofIEEE a).val <;> cases hvb : (ofIEEE b).val <;>
      rw [hva, hvb] at hm <;> dsimp only [Val.mul] at hm
    all_goals try cases hm
    all_goals try (split at hm <;> cases hm)
    rename_i _ qa _ qb
    obtain ⟨ka, hka⟩ := val_fin_grid hva; obtain ⟨kb, hkb⟩ := val_fin_grid hvb; obtain ⟨kc, hkc⟩ :=
        val_fin_grid hvc
    let d : Nat := (-(f.emin - (f.fracBits : Int))).toNat
    have h2e : (2 : Rat) ^ (2 * (f.emin - f.fracBits)) = (2 : Rat) ^ (f.emin - f.fracBits) * (2 :
        Rat) ^ (f.emin - f.fracBits) := by
      rw [show 2 * (f.emin - (f.fracBits : Int)) = (f.emin - f.fracBits) + (f.emin - f.fracBits)
          by lia, two_zpow_add]
    have hpow_d : (2 : Rat) ^ (f.emin - f.fracBits) = ((2 ^ d : Nat) : Rat) * (2 : Rat) ^ (2 *
        (f.emin - f.fracBits)) := by
      rw [← pow_add_nat]; congr 1; have := emin_nonpos (f := f); unfold d; lia
    have hfma : qa * qb + qc = ((ka * kb + kc * (2 ^ d : Nat) : Int) : Rat) * (2 : Rat) ^ (2 *
        (f.emin - f.fracBits)) := by
      rw [h2e] at hpow_d ⊢; rw [hpow_d] at hkc
      rw [hka, hkb, hkc, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      generalize (2 : Rat) ^ (f.emin - f.fracBits) = P; grind
    exact Rat.le_trans (two_zpow_le (wide_emin_le_two_minQuantumExp f))
        (by rw [hfma]; exact int_mul_two_zpow_abs_ge (hfma ▸ h0))

end X86Rounded

theorem x86_envOps_convert_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    {env : Env} (hdaz : env.daz = true) (hftz : env.ftz = true)
    (a : Bits src) {r : Bits dst} {fl : Flags} (hok : EnvOps.convert src dst env a = .ok r fl) :
    (convertWith true true (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
        by
  letI : (Format.convWide src dst).IsWF := format_convWide_isWF src dst
  unfold EnvOps.convert at hok; dsimp only at hok
  have hwp : convertWith true true (src := src.toCore) (dst := dst.toCore) (ofIEEE a) =
      realize dst.toCore (flushVal (ofIEEE a)).exact := by
    funext Q; unfold convertWith; cases flushVal (ofIEEE a) <;> rfl
  rw [hwp, flushVal_eq_val_daz hdaz a]; generalize EnvOps.daz env a = x at hok ⊢
  have hN := Soundness.spec_convert_noFlush_gen (P :=
      x86Policy) rfl env.mode (realizeSound_x86Exact dst env.mode)
    (x86_convert_qnan src dst) x rfl
  have hW := Soundness.spec_convert_noFlush_gen (P := x86Policy) rfl env.mode
    (realizeSound_x86Exact (Format.convWide src dst) env.mode) (x86_convert_qnan src
        (Format.convWide src dst)) x rfl
  refine x86_rounded_flush_allows (f := dst) (w := Format.convWide src dst) rfl
    (by unfold Format.convWide Format.wide; lia) hftz hok hN hW ?_
  clear hok hN hW
  cases hvx : (ofIEEE x).val with
  | nan | inf _ => trivial
  | fin _ _ =>
    intro h0; obtain ⟨_, rfl⟩ := val_fin_grid hvx
    exact Rat.le_trans (two_zpow_le (convWide_emin_le_src_minQuantumExp src dst))
        (int_mul_two_zpow_abs_ge h0)

theorem x86_envOps_ofInt_sound {env : Env} (hftz : env.ftz = true) (n : Int) {r : Bits f} {fl :
    Flags}
    (hok : EnvOps.ofInt f env n = .ok r fl) : (ofInt (f := f.toCore) n).Allows (ofIEEE r) := by
  letI : (f.intWide n).IsWF := format_intWide_isWF f n
  unfold EnvOps.ofInt at hok; unfold ofInt ofRat
  refine x86_rounded_flush_allows (f := f) (w := f.intWide n) rfl
    (by unfold Format.intWide Format.wide; lia) hftz hok
    ((realizeSound_x86Exact f env.mode).fin_ok (n : Rat) false (some false) fun _ _ h => by
      simpa using h)
    ((realizeSound_x86Exact (f.intWide n) env.mode).fin_ok (n : Rat) false (some false) fun _ _
        h => by simpa using h) ?_
  intro h0
  exact Rat.le_trans (two_zpow_le (emin_nonpos (f := f.intWide n)))
    (by simpa [Rat.zpow_zero] using int_mul_two_zpow_abs_ge (k := n) (E := 0) (by simpa using h0))

section X86Unrounded

variable {env : Env} (hdaz : env.daz = true)
include hdaz

private theorem sse_minMax_flush_allows (max : Bool) (a b : Bits f) :
    (minMaxSSE max (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (if Spec.cmp f (EnvOps.daz env a) (EnvOps.daz env b) == (if max then .gt else .lt)
        then EnvOps.daz env a else EnvOps.daz env b)) := fun Q hQ => by
  have hda : (ofIEEE a).flush true = ofIEEE (EnvOps.daz env a) := by rw [← hdaz, X86.daz_eq_flush]
  have hdb : (ofIEEE b).flush true = ofIEEE (EnvOps.daz env b) := by rw [← hdaz, X86.daz_eq_flush]
  unfold minMaxSSE daz2 minMaxSSECore NondetFlushFloat.compare at hQ
  rw [hda, hdb, flushVal_of_not_subnormal (daz_not_subnormal hdaz a),
    flushVal_of_not_subnormal (daz_not_subnormal hdaz b), val_cmp_eq_cmp] at hQ
  cases hcmp : Spec.cmp f (EnvOps.daz env a) (EnvOps.daz env b) <;> cases max <;>
    simpa [hcmp, Spec.Cmp.toOrdering] using hQ

theorem x86_envOps_min_sound (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.min f env a b =
    .ok r fl) :
    (minMaxSSE false (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  X86.unrounded_ok_eq hok ▸ sse_minMax_flush_allows hdaz false a b

theorem x86_envOps_max_sound (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.max f env a b =
    .ok r fl) :
    (minMaxSSE true (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  X86.unrounded_ok_eq hok ▸ sse_minMax_flush_allows hdaz true a b

private theorem x86_envOps_cmp_sound (sig : Bool) (a b : Bits f) {c : Spec.Cmp} {fl : Flags}
    (hok : EnvOps.unrounded env (Spec.compare x86Policy f sig (EnvOps.daz env a) (EnvOps.daz env
        b)) = .ok c fl) :
    (NondetFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering := fun Q hQ => by
  rw [X86.unrounded_ok_eq hok]; unfold NondetFlushFloat.compare at hQ
  rwa [flushVal_eq_val_daz hdaz a, flushVal_eq_val_daz hdaz b, val_cmp_eq_cmp] at hQ

theorem x86_envOps_ucomi_sound (a b : Bits f) {c : Spec.Cmp} {fl : Flags} (hok : EnvOps.ucomi f env
    a b = .ok c fl) :
    (NondetFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering :=
  x86_envOps_cmp_sound hdaz false a b hok

theorem x86_envOps_comi_sound (a b : Bits f) {c : Spec.Cmp} {fl : Flags} (hok : EnvOps.comi f env a
    b = .ok c fl) :
    (NondetFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering :=
  x86_envOps_cmp_sound hdaz true a b hok

theorem x86_envOps_cvtt_sound (w : Nat) (a : Bits f) {r : BitVec w} {fl : Flags}
    (hok : EnvOps.cvtt f env w a = .ok r fl) : (toIntTrunc true w (ofIEEE a)).Allows r :=
        fun Q hQ => by
  rw [X86.unrounded_ok_eq hok]
  apply Soundness.gradual_toInt_trunc_sound (P := x86Policy) rfl true w (EnvOps.daz env a) Q
  unfold toIntTrunc toIntBy at hQ; rw [flushVal_eq_val_daz hdaz a] at hQ
  unfold NondetFloat.toIntTrunc NondetFloat.toIntBy NondetFloatCore.Bits.toRat?
  cases hv : (ofIEEE (EnvOps.daz env a)).val <;> rwa [hv] at hQ

end X86Unrounded

end X86Ops

end X86Soundness

/-! ## Section 4: Concrete AArch64 `AArch64Float.Spec` & `EnvOps` Soundness -/

section AArch64Soundness

open AArch64Float NondetFlushFloat

theorem a64_nanConvert_qnan (dn : Bool) (src dst : Format) [hdst : dst.IsWF] (a : Bits src)
    (ha : a.isNaN = true) : (convertNaN dn src dst a).1.isQNaN = true :=
  AArch64.a64_nanConvert_qnan dn src dst a ha

theorem aarch64Policy_admissible {f : Format} [hf : f.IsWF] (env : Env) :
    PolicyAdmissible (aarch64Policy env) f :=
  PolicyAdmissible.ofGen (AArch64.aarch64Policy_admissible env)

theorem aarch64_flushInput_some {f : Format} {env : Env}
    (hfz : env.fz = true) (hf16 : f ≠ Format.binary16 ∨ env.fz16 = true) :
    ∃ fl, (aarch64Policy env).flushInput f = some fl := by
  change ∃ fl, AArch64Float.flushInput env f = some fl; unfold AArch64Float.flushInput
  by_cases h16 : f = Format.binary16
  · exact ⟨{}, by simp [h16, hf16.resolve_left (fun h => h h16)]⟩
  · exact ⟨{ denormal := true }, by simp [h16, hfz]⟩

theorem aarch64_flushOutput_some {f : Format} {env : Env}
    (hfz : env.fz = true) (hf16 : f ≠ Format.binary16 ∨ env.fz16 = true) :
    ∃ fl, (aarch64Policy env).flushOutput f = some fl := by
  change ∃ fl, AArch64Float.flushOutput env f = some fl; unfold AArch64Float.flushOutput
  by_cases h16 : f = Format.binary16
  · exact ⟨{ underflow := true }, by simp [h16, hf16.resolve_left (fun h => h h16)]⟩
  · exact ⟨{ underflow := true }, by simp [h16, hfz]⟩

theorem fcvtPolicy_flushInput_isSome (env : Env) (src : Format) :
    ((fcvtPolicy env).flushInput src).isSome = (decide (src ≠ Format.binary16) && env.fz) := by
  change (AArch64Float.flushInput { env with fz16 := false } src).isSome = _
  unfold AArch64Float.flushInput; by_cases h16 : src = Format.binary16
  · simp [h16]
  · cases env.fz <;> simp [h16]

theorem fcvtPolicy_flushOutput_isSome (env : Env) (dst : Format) :
    ((fcvtPolicy env).flushOutput dst).isSome = (decide (dst ≠ Format.binary16) && env.fz) := by
  change (AArch64Float.flushOutput { env with fz16 := false } dst).isSome = _
  unfold AArch64Float.flushOutput; by_cases h16 : dst = Format.binary16
  · simp [h16]
  · cases env.fz <;> simp [h16]

theorem a64_ok_of_permitted {α β : Type} {env : Env} {flushed : Bool}
    {r : α × Flags} {x : α} {fl : Flags} {W : WP β} {g : α → β}
    (hperm : (Outcome.ok x fl).Permitted env flushed r) (hallow : W.Allows (g r.1)) : W.Allows (g
        x) :=
  AArch64.ok_of_permitted hperm hallow

theorem a64_ok_of_finish {α β : Type} {impl : TrapImpl} {env : Env} {flushed : Bool}
    {r : α × Flags} {x : α} {fl : Flags} {W : WP β} {g : α → β}
    (hok : finish impl env flushed r = .ok x fl) (hallow : W.Allows (g r.1)) : W.Allows (g x) :=
  AArch64.ok_of_finish hok hallow

section A64SpecOps

variable {f : Format} [hf : f.IsWF]

omit hf in
private theorem flushIn_idemp (fl : Flags) {a : Bits f} (hns : a.isSubnormal = false) :
    (flushIn fl a).1 = a := by unfold flushIn; simp [hns]

private theorem flushIn_isQNaN (fl : Flags) (a : Bits f) : (flushIn fl a).1.isQNaN = a.isQNaN := by
  unfold flushIn; cases hs : a.isSubnormal
  · simp
  · simp only [↓reduceIte, Bits.isQNaN]; rw [decode_encode (zero_valid a.sign)]
    unfold Bits.isSubnormal at hs
    cases hd : decode a <;> rw [hd] at hs <;>
        simp_all [Value.isSubnormal, Value.isQNaN, Value.zero, Value.cls] <;> decide

local macro "mkA64SpecBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString; let fs := "f" ++ s
    let thm := mkIdent <| .mkSimple ("a64_" ++ fs ++ "_sound")
    let fOp := mkIdent <| `NondetFlushFloat ++ op.getId
    let aOp := mkIdent <| `AArch64Float.Spec ++ .mkSimple fs
    let sThm := mkIdent <| .mkSimple ("spec_" ++ s ++ "_sound")
    `(theorem $thm {env : Env} (hfz : env.fz = true) (hf16 : f ≠ Format.binary16 ∨ env.fz16 = true)
          (a b : Bits f) : ($fOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($aOp f env a b).1) := by
        obtain ⟨_, hfi⟩ := aarch64_flushInput_some hfz hf16
        obtain ⟨_, hfo⟩ := aarch64_flushOutput_some hfz hf16
        exact $sThm (aarch64Policy_admissible env) hfi hfo env.mode a b)
  return ⟨mkNullNode cmds⟩

mkA64SpecBinOps add sub mul nmul div

section A64Spec

variable {env : Env} (hfz : env.fz = true) (hf16 : f ≠ Format.binary16 ∨ env.fz16 = true)
include hfz hf16

theorem a64_fsqrt_sound (a : Bits f) :
    (sqrt (ofIEEE a)).Allows (ofIEEE (AArch64Float.Spec.fsqrt f env a).1) := by
  obtain ⟨_, hfi⟩ := aarch64_flushInput_some hfz hf16
  obtain ⟨_, hfo⟩ := aarch64_flushOutput_some hfz hf16
  exact spec_sqrt_sound (aarch64Policy_admissible env) hfi hfo env.mode a

theorem a64_fmadd_sound (n m a : Bits f) :
    (fma (ofIEEE n) (ofIEEE m) (ofIEEE a)).Allows (ofIEEE (AArch64Float.Spec.fmadd f env n m
        a).1) := by
  obtain ⟨_, hfi⟩ := aarch64_flushInput_some hfz hf16
  obtain ⟨_, hfo⟩ := aarch64_flushOutput_some hfz hf16
  exact spec_fma_sound (aarch64Policy_admissible env) hfi hfo env.mode n m a

theorem a64_fmsub_sound (n m a : Bits f) :
    (fma (ofIEEE n).neg (ofIEEE m) (ofIEEE a)).Allows (ofIEEE (AArch64Float.Spec.fmsub f env n m
        a).1) :=
  neg_toCore n ▸ a64_fmadd_sound hfz hf16 (AArch64Float.Spec.fneg f n) m a

theorem a64_fnmadd_sound (n m a : Bits f) :
    (fma (ofIEEE n).neg (ofIEEE m) (ofIEEE a).neg).Allows (ofIEEE (AArch64Float.Spec.fnmadd f env n
        m a).1) :=
  neg_toCore n ▸ neg_toCore a ▸ a64_fmadd_sound hfz hf16 (AArch64Float.Spec.fneg f n) m
      (AArch64Float.Spec.fneg f a)

theorem a64_fnmsub_sound (n m a : Bits f) :
    (fma (ofIEEE n) (ofIEEE m) (ofIEEE a).neg).Allows (ofIEEE (AArch64Float.Spec.fnmsub f env n m
        a).1) :=
  neg_toCore a ▸ a64_fmadd_sound hfz hf16 n m (AArch64Float.Spec.fneg f a)

/-! ### AArch64 `fmin`, `fmax`, `fminnm`, `fmaxnm` -/

theorem a64_minMax_sound (max : Bool) (a b : Bits f) :
    (minMax max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (AArch64Float.Spec.minMax f env max a
        b).1) := fun Q hQ => by
  obtain ⟨flI, hfi⟩ := aarch64_flushInput_some hfz hf16
  have h1 : (AArch64Float.Spec.minMax f env max a b).1 =
      (AArch64Float.Spec.minMax f env max (flushIn flI a).1 (flushIn flI b).1).1 := by
    unfold AArch64Float.Spec.minMax Policy.unpack2; dsimp only; rw [hfi]; dsimp only
    rw [flushIn_idemp flI (flushIn_not_subnormal flI a),
        flushIn_idemp flI (flushIn_not_subnormal flI b)]
  rw [h1]; apply AArch64.minMax_sound env max (flushIn flI a).1 (flushIn flI b).1 Q; intro d
  rwa [flush_idemp_of_not_subnormal (flushIn_not_subnormal flI a) d,
    flush_idemp_of_not_subnormal (flushIn_not_subnormal flI b) d,
    ← flush_true_eq_flushIn flI a, ← flush_true_eq_flushIn flI b]

theorem a64_fmin_sound (a b : Bits f) :
    (minMax false id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (AArch64Float.Spec.fmin f env a b).1) :=
  a64_minMax_sound hfz hf16 false a b

theorem a64_fmax_sound (a b : Bits f) :
    (minMax true id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (AArch64Float.Spec.fmax f env a b).1) :=
  a64_minMax_sound hfz hf16 true a b

theorem a64_minMaxNum_sound (max : Bool) (a b : Bits f) :
    (minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (AArch64Float.Spec.minMaxNum f env max
        a b).1) := fun Q hQ => by
  obtain ⟨flI, hfi⟩ := aarch64_flushInput_some hfz hf16
  have hmm_eq : ∀ u v : Bits f, (AArch64Float.Spec.minMax f env max u v).1 =
      (AArch64Float.Spec.minMax f env max (flushIn flI u).1 (flushIn flI v).1).1 := fun u v => by
    unfold AArch64Float.Spec.minMax Policy.unpack2; dsimp only; rw [hfi]; dsimp only
    rw [flushIn_idemp flI (flushIn_not_subnormal flI u),
        flushIn_idemp flI (flushIn_not_subnormal flI v)]
  have hinf_fl : (flushIn flI (Spec.inf f max)).1 = Spec.inf f max := by
    apply flushIn_idemp; unfold Bits.isSubnormal Spec.inf; rw [decode_encode (v :=
        Value.inf max) trivial]; rfl
  have h1 : (AArch64Float.Spec.minMaxNum f env max a b).1 =
      (AArch64Float.Spec.minMaxNum f env max (flushIn flI a).1 (flushIn flI b).1).1 := by
    unfold AArch64Float.Spec.minMaxNum; rw [flushIn_isQNaN flI a, flushIn_isQNaN flI b]
    by_cases hq1 : (a.isQNaN && !b.isQNaN) = true <;>
        by_cases hq2 : (!a.isQNaN && b.isQNaN) = true <;>
      simp only [hq1, hq2, Bool.false_eq_true, ↓reduceIte] <;> rw [hmm_eq] <;> try rw [hinf_fl]
  rw [h1]; apply AArch64.minMaxNum_sound env max (flushIn flI a).1 (flushIn flI b).1 Q; intro d
  rwa [flush_idemp_of_not_subnormal (flushIn_not_subnormal flI a) d,
    flush_idemp_of_not_subnormal (flushIn_not_subnormal flI b) d,
    ← flush_true_eq_flushIn flI a, ← flush_true_eq_flushIn flI b]

theorem a64_fminnm_sound (a b : Bits f) :
    (minMaxNum false id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (AArch64Float.Spec.fminnm f env a
        b).1) :=
  a64_minMaxNum_sound hfz hf16 false a b

theorem a64_fmaxnm_sound (a b : Bits f) :
    (minMaxNum true id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (AArch64Float.Spec.fmaxnm f env a
        b).1) :=
  a64_minMaxNum_sound hfz hf16 true a b

/-! ### AArch64 `fcmp`, `fcmpe`, `toFixed`, `scvtf`, `ucvtf`, & `fcvt` -/

private theorem a64_fpCompare_sound (sig : Bool) (a b : Bits f) :
    WP.Allows (fun Q => NondetFlushFloat.compare (ofIEEE a) (ofIEEE b) fun o => Q (match o with
        | some .lt => 0b1000#4 | some .eq => 0b0110#4 | some .gt => 0b0010#4 | none => 0b0011#4))
      (AArch64Float.Spec.fpCompare f env sig a b).1 := fun Q hQ => by
  obtain ⟨_, hfi⟩ := aarch64_flushInput_some hfz hf16
  have h := spec_compare_sound hfi sig a b (fun o => Q (match o with
      | some .lt => 0b1000#4 | some .eq => 0b0110#4 | some .gt => 0b0010#4 | none => 0b0011#4)) hQ
  unfold AArch64Float.Spec.fpCompare AArch64Float.Spec.nzcv; dsimp only
  cases hc : (Spec.compare (aarch64Policy env) f sig a b).1 <;>
      simpa [hc, Spec.Cmp.toOrdering] using h

theorem a64_fcmp_sound (a b : Bits f) :
    WP.Allows (fun Q => NondetFlushFloat.compare (ofIEEE a) (ofIEEE b) fun o => Q (match o with
        | some .lt => 0b1000#4 | some .eq => 0b0110#4 | some .gt => 0b0010#4 | none => 0b0011#4))
      (AArch64Float.Spec.fcmp f env a b).1 := a64_fpCompare_sound hfz hf16 false a b

theorem a64_fcmpe_sound (a b : Bits f) :
    WP.Allows (fun Q => NondetFlushFloat.compare (ofIEEE a) (ofIEEE b) fun o => Q (match o with
        | some .lt => 0b1000#4 | some .eq => 0b0110#4 | some .gt => 0b0010#4 | none => 0b0011#4))
      (AArch64Float.Spec.fcmpe f env a b).1 := a64_fpCompare_sound hfz hf16 true a b

theorem a64_toFixed_sound (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    (toInt signed w (ofIEEE a)).Allows (AArch64Float.Spec.toFixed f env rm signed w a).1 := by
  obtain ⟨_, hfi⟩ := aarch64_flushInput_some hfz hf16; exact spec_toInt_sound hfi rm signed w a

theorem a64_fcvtzs_sound (w : Nat) (a : Bits f) :
    (toIntTrunc true w (ofIEEE a)).Allows (AArch64Float.Spec.fcvtzs f env w a).1 := by
  obtain ⟨_, hfi⟩ := aarch64_flushInput_some hfz hf16; exact spec_toIntTrunc_sound hfi true w a

theorem a64_fcvtzu_sound (w : Nat) (a : Bits f) :
    (toIntTrunc false w (ofIEEE a)).Allows (AArch64Float.Spec.fcvtzu f env w a).1 := by
  obtain ⟨_, hfi⟩ := aarch64_flushInput_some hfz hf16; exact spec_toIntTrunc_sound hfi false w a

theorem a64_scvtf_sound {w : Nat} (x : BitVec w) :
    (ofInt (f := f.toCore) x.toInt).Allows (ofIEEE (AArch64Float.Spec.scvtf f env x).1) := by
  obtain ⟨_, hfo⟩ := aarch64_flushOutput_some hfz hf16; exact spec_ofInt_sound hfo env.mode x.toInt

theorem a64_ucvtf_sound {w : Nat} (x : BitVec w) :
    (ofInt (f := f.toCore) (x.toNat : Int)).Allows (ofIEEE (AArch64Float.Spec.ucvtf f env x).1) :=
        by
  obtain ⟨_, hfo⟩ := aarch64_flushOutput_some hfz hf16;
      exact spec_ofInt_sound hfo env.mode (x.toNat : Int)

end A64Spec

theorem a64_fcvt_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (hahp : env.ahp = false) (a : Bits src) :
    (convertWith (decide (src ≠ Format.binary16) && env.fz) (decide (dst ≠ Format.binary16) &&
        env.fz)
      (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE (AArch64Float.Spec.fcvt
          env src dst a).1) := by
  rw [← fcvtPolicy_flushInput_isSome env src, ← fcvtPolicy_flushOutput_isSome env dst]
  exact spec_convertWith_sound (P := fcvtPolicy env) (a64_nanConvert_qnan env.dn src dst)
    env.mode a (by simp [fcvtPolicy, aarch64Policy, hahp])

/-! ### AArch64 `EnvOps` Soundness (All `TrapImpl` / Non-Trapping `.ok`) -/

local macro "mkA64EnvBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString; let fs := "f" ++ s
    let thm := mkIdent <| .mkSimple ("a64_envOps_" ++ fs ++ "_sound")
    let eOp := mkIdent <| `AArch64Float.EnvOps ++ .mkSimple fs
    let fOp := mkIdent <| `NondetFlushFloat ++ op.getId
    let sThm := mkIdent <| .mkSimple ("a64_" ++ fs ++ "_sound")
    `(theorem $thm (impl : TrapImpl) {env : Env} (hfz : env.fz = true)
          (hf16 : f ≠ Format.binary16 ∨ env.fz16 = true)
          (a b : Bits f) {r : Bits f} {fl : Flags} (hok : $eOp impl f env a b = .ok r fl) :
          ($fOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
        a64_ok_of_finish hok ($sThm hfz hf16 a b))
  return ⟨mkNullNode cmds⟩

mkA64EnvBinOps add sub mul nmul div

local macro "mkA64EnvMinMax " envOp:ident fOp:ident isMax:term : command => do
  let es := envOp.getId.toString
  let thm := mkIdent <| .mkSimple ("a64_envOps_" ++ es ++ "_sound")
  let eOp := mkIdent <| `AArch64Float.EnvOps ++ envOp.getId
  let nOp := mkIdent <| `NondetFlushFloat ++ fOp.getId
  let sThm := mkIdent <| .mkSimple ("a64_" ++ es ++ "_sound")
  `(theorem $thm (impl : TrapImpl) {env : Env} (hfz : env.fz = true)
        (hf16 : f ≠ Format.binary16 ∨ env.fz16 = true)
        (a b : Bits f) {r : Bits f} {fl : Flags} (hok : $eOp impl f env a b = .ok r fl) :
        ($nOp $isMax id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
      a64_ok_of_finish hok ($sThm hfz hf16 a b))

mkA64EnvMinMax fmin minMax false
mkA64EnvMinMax fmax minMax true
mkA64EnvMinMax fminnm minMaxNum false
mkA64EnvMinMax fmaxnm minMaxNum true

local macro "mkA64EnvCmps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString
    let thm := mkIdent <| .mkSimple ("a64_envOps_" ++ s ++ "_sound")
    let eOp := mkIdent <| `AArch64Float.EnvOps ++ op.getId
    let sThm := mkIdent <| .mkSimple ("a64_" ++ s ++ "_sound")
    `(theorem $thm (impl : TrapImpl) {env : Env} (hfz : env.fz = true)
          (hf16 : f ≠ Format.binary16 ∨ env.fz16 = true)
          (a b : Bits f) {r : BitVec 4} {fl : Flags} (hok : $eOp impl f env a b = .ok r fl) :
          WP.Allows (fun Q => NondetFlushFloat.compare (ofIEEE a) (ofIEEE b) fun o =>
              Q (match o with
              | some .lt => 0b1000#4 | some .eq => 0b0110#4 | some .gt => 0b0010#4 | none =>
                  0b0011#4)) r :=
        a64_ok_of_finish (g := id) hok ($sThm hfz hf16 a b))
  return ⟨mkNullNode cmds⟩

mkA64EnvCmps fcmp fcmpe

section A64Env

variable (impl : TrapImpl) {env : Env} (hfz : env.fz = true) (hf16 : f ≠ Format.binary16 ∨
    env.fz16 = true)
include hfz hf16

theorem a64_envOps_fsqrt_sound (a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fsqrt impl f env a = .ok r fl) : (sqrt (ofIEEE a)).Allows (ofIEEE r) :=
  a64_ok_of_finish hok (a64_fsqrt_sound hfz hf16 a)

theorem a64_envOps_fmadd_sound (n m a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fmadd impl f env n m a = .ok r fl) :
    (fma (ofIEEE n) (ofIEEE m) (ofIEEE a)).Allows (ofIEEE r) :=
  a64_ok_of_finish hok (a64_fmadd_sound hfz hf16 n m a)

theorem a64_envOps_toFixed_sound (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f)
    {r : BitVec w} {fl : Flags} (hok : EnvOps.toFixed impl f env rm signed w a = .ok r fl) :
    (toInt signed w (ofIEEE a)).Allows r :=
  a64_ok_of_finish (g := id) hok (a64_toFixed_sound hfz hf16 rm signed w a)

end A64Env

theorem a64_envOps_fcvt_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (impl : TrapImpl) (env : Env) (hahp : env.ahp = false) (a : Bits src) {r : Bits dst} {fl :
        Flags}
    (hok : EnvOps.fcvt impl env src dst a = .ok r fl) :
    (convertWith (decide (src ≠ Format.binary16) && env.fz) (decide (dst ≠ Format.binary16) &&
        env.fz)
      (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  a64_ok_of_finish hok (a64_fcvt_sound env hahp a)

end A64SpecOps

end AArch64Soundness

end Flush
end Soundness
