/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloatStandalone
public import Kraken.Float.RNEPortaFloat

/-!
# RNEPortaFloatStandaloneEquiv: Exact Bidirectional Equivalence with `RNEPortaFloat`

Proves that the zero-dependency single-file specification `RNEPortaFloatStandalone` is 100%
bidirectionally equivalent (`=` on pure functions, `↔` in both directions on every predicate
and `WP` operation) to `RNEPortaFloat` + `NondetFloatCore`.
-/

namespace RNEPortaFloatStandaloneEquiv

@[expose] public section
open Float.Model

/-! ## Carrier Bijections (`rfl` Round-Trips) -/
abbrev toCoreBits {f : Format} (a : RNEPortaFloatStandalone.Bits f) : NondetFloatCore.Bits f := ⟨a.raw⟩
abbrev ofCoreBits {f : Format} (a : NondetFloatCore.Bits f) : RNEPortaFloatStandalone.Bits f := ⟨a.raw⟩

def toCoreVal : RNEPortaFloatStandalone.Val → NondetFloatCore.Val
  | .nan => .nan | .inf s => .inf s | .fin s q => .fin s q
def ofCoreVal : NondetFloatCore.Val → RNEPortaFloatStandalone.Val
  | .nan => .nan | .inf s => .inf s | .fin s q => .fin s q

def toCoreIdeal : RNEPortaFloatStandalone.Ideal → NondetFloatCore.Ideal
  | .nan => .nan | .inf s => .inf s | .fin q zs => .fin q zs | .sqrt x => .sqrt x
def ofCoreIdeal : NondetFloatCore.Ideal → RNEPortaFloatStandalone.Ideal
  | .nan => .nan | .inf s => .inf s | .fin q zs => .fin q zs | .sqrt x => .sqrt x
end

public section
open Float.Model

theorem ofCoreBits_toCoreBits {f : Format} (a : RNEPortaFloatStandalone.Bits f) :
    ofCoreBits (toCoreBits a) = a := rfl
theorem toCoreBits_ofCoreBits {f : Format} (a : NondetFloatCore.Bits f) :
    toCoreBits (ofCoreBits a) = a := rfl
theorem ofCoreVal_toCoreVal : ∀ v, ofCoreVal (toCoreVal v) = v | .nan | .inf _ | .fin _ _ => rfl
theorem toCoreVal_ofCoreVal : ∀ v, toCoreVal (ofCoreVal v) = v | .nan | .inf _ | .fin _ _ => rfl
theorem ofCoreIdeal_toCoreIdeal : ∀ i, ofCoreIdeal (toCoreIdeal i) = i
  | .nan | .inf _ | .fin _ _ | .sqrt _ => rfl
theorem toCoreIdeal_ofCoreIdeal : ∀ i, toCoreIdeal (ofCoreIdeal i) = i
  | .nan | .inf _ | .fin _ _ | .sqrt _ => rfl

/-! ## Overflow Threshold & Bit-Level Equalities -/
theorem overflowBound_eq (f : Format) :
    RNEPortaFloatStandalone.overflowBound f =
      NondetFloatCore.maxFinite f + RNEPortaFloat.halfMaxUlp f := by
  have h2 : (2 : Rat) ≠ 0 := by decide
  have hm : (f.mantissaBits : Int) = 1 + f.mantissaBitsWithoutImplicit := by
    simp [Format.mantissaBits]
  have hsub : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) = (2 : Rat) ^ f.mantissaBits - 1 := by
    have h1 : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) + 1 = (2 : Rat) ^ f.mantissaBits := by
      rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add,
        Nat.sub_add_cancel Nat.one_le_two_pow, Rat.natCast_pow]; rfl
    rw [← h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  have htop : (2 : Rat) ^ ((f.exponentBias : Int) + 1) =
      (2 : Rat) ^ f.mantissaBits *
        (2 : Rat) ^ ((f.exponentBias : Int) - f.mantissaBitsWithoutImplicit) := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add h2]; congr 1; omega
  have hhalf : (2 : Rat) ^ ((f.exponentBias : Int) - f.mantissaBits) +
      (2 : Rat) ^ ((f.exponentBias : Int) - f.mantissaBits) =
      (2 : Rat) ^ ((f.exponentBias : Int) - f.mantissaBitsWithoutImplicit) := by
    have hmul : (2 : Rat) * (2 : Rat) ^ ((f.exponentBias : Int) - f.mantissaBits) =
        (2 : Rat) ^ ((f.exponentBias : Int) - f.mantissaBitsWithoutImplicit) := by
      conv => lhs; arg 1; rw [← Rat.zpow_one (2 : Rat)]
      rw [← Rat.zpow_add h2]; congr 1; omega
    rw [← hmul, show (2 : Rat) = ((1 + 1 : Nat) : Rat) from rfl, Rat.natCast_add,
      show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
  have hexp : (f.exponentBias : Int) - f.mantissaBitsWithoutImplicit - 1 =
      (f.exponentBias : Int) - f.mantissaBits := by omega
  simp only [RNEPortaFloatStandalone.overflowBound, NondetFloatCore.maxFinite,
    RNEPortaFloat.halfMaxUlp, NondetFloatCore.emax]
  rw [hexp, hsub]
  conv => rhs; arg 1; arg 1; rw [Rat.sub_eq_add_neg]
  rw [Rat.add_mul, Rat.neg_mul, Rat.one_mul, ← htop, ← hhalf, Rat.sub_eq_add_neg, Rat.neg_add,
    Rat.add_assoc, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

section BitsEq
variable {f : Format} (a b : RNEPortaFloatStandalone.Bits f)

theorem sign_eq : a.sign = (toCoreBits a).sign := rfl
theorem exp_eq : a.exp = (toCoreBits a).exp := rfl
theorem mant_eq : a.mant = (toCoreBits a).mant := rfl
theorem isNaN_eq : a.isNaN = (toCoreBits a).isNaN := rfl
theorem neg_eq : toCoreBits (RNEPortaFloatStandalone.neg a) = RNEPortaFloat.neg (toCoreBits a) := rfl

theorem abs_eq : toCoreBits (RNEPortaFloatStandalone.abs a) = RNEPortaFloat.abs (toCoreBits a) := by
  have hpos : 0 < f.numBits := by simp [Format.numBits]; omega
  cases a with | mk raw =>
  apply congrArg NondetFloatCore.Bits.mk; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [RNEPortaFloatStandalone.Bits.abs, RNEPortaFloatStandalone.Bits.sign,
    RNEPortaFloatStandalone.Bits.neg, NondetFloatCore.Bits.signMask, BitVec.msb_eq_getLsbD_last]
  by_cases hmsb : raw.getLsbD (f.numBits - 1) = true <;>
    simp only [hmsb, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_intMin, hi, decide_true, Bool.true_and] <;>
    (by_cases hlast : i + 1 = f.numBits
     · have : i = f.numBits - 1 := by omega
       subst this; simp [hmsb, hlast]
     · simp [hlast])

theorem copysign_eq :
    toCoreBits (RNEPortaFloatStandalone.copysign a b) =
      RNEPortaFloat.copysign (toCoreBits a) (toCoreBits b) := by
  have hpos : 0 < f.numBits := by simp [Format.numBits]; omega
  cases a with | mk x =>
  cases b with | mk y =>
  apply congrArg NondetFloatCore.Bits.mk; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [RNEPortaFloatStandalone.Bits.copysign, RNEPortaFloatStandalone.Bits.sign,
    RNEPortaFloatStandalone.Bits.neg, NondetFloatCore.Bits.abs, NondetFloatCore.Bits.signMask,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : x.getLsbD (f.numBits - 1) = y.getLsbD (f.numBits - 1) <;>
    simp only [h, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_xor, BitVec.getLsbD_intMin, hi, decide_true, Bool.true_and] <;>
    (by_cases hlast : i + 1 = f.numBits
     · have : i = f.numBits - 1 := by omega
       subst this
       cases hx : x.getLsbD (f.numBits - 1) <;> cases hy : y.getLsbD (f.numBits - 1) <;> simp_all
     · simp [hlast])

theorem val_eq : toCoreVal a.val = (toCoreBits a).val := by
  simp only [RNEPortaFloatStandalone.Bits.val, NondetFloatCore.Bits.val,
    RNEPortaFloatStandalone.Bits.isNaN, RNEPortaFloatStandalone.Bits.sign,
    RNEPortaFloatStandalone.Bits.exp, RNEPortaFloatStandalone.Bits.mant,
    NondetFloatCore.Bits.sign, NondetFloatCore.Bits.exp, NondetFloatCore.Bits.mant]
  have heb : f.exponentBits ≠ 0 := by have := f.he; omega
  by_cases he1 : UnpackedFloat.unpackExponent a.raw = -1#_
  · by_cases hm0 : UnpackedFloat.unpackMantissa a.raw = 0#_ <;> simp [he1, hm0, toCoreVal]
  · by_cases he0 : UnpackedFloat.unpackExponent a.raw = 0#_
    · simp [he0, heb, toCoreVal]
    · have hne0 : 1 ≤ (UnpackedFloat.unpackExponent a.raw).toNat := by
        have h0 : (UnpackedFloat.unpackExponent a.raw).toNat ≠ 0 :=
          fun h => he0 (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have hm1 : f.mantissaBits - 1 = f.mantissaBitsWithoutImplicit := by simp [Format.mantissaBits]
      have hexp : f.minExponent + (((UnpackedFloat.unpackExponent a.raw).toNat - 1 : Nat) : Int) =
          ((UnpackedFloat.unpackExponent a.raw).toNat : Int) - f.exponentBias -
            f.mantissaBitsWithoutImplicit := by
        simp [Format.minExponent, Format.exponentBias, Format.mantissaBits,
          Int.natCast_sub hne0, Int.natCast_sub Nat.one_le_two_pow]; omega
      simp [he1, he0, hm1, hexp, toCoreVal]

theorem toRat?_eq : a.toRat? = (toCoreBits a).toRat? := by
  simp only [RNEPortaFloatStandalone.Bits.toRat?, NondetFloatCore.Bits.toRat?, ← val_eq]
  cases a.val <;> rfl
end BitsEq

/-! ## Exact Algebra & Rounding Pure Equalities -/
theorem val_exact_eq (v : RNEPortaFloatStandalone.Val) :
    toCoreIdeal v.exact = (toCoreVal v).exact := by cases v <;> rfl

theorem val_mul_eq (x y : RNEPortaFloatStandalone.Val) :
    toCoreVal (x.mul y) = (toCoreVal x).mul (toCoreVal y) := by
  cases x with
  | nan => cases y <;> rfl
  | inf s =>
      cases y with
      | nan | inf _ => rfl
      | fin t q =>
          simp only [RNEPortaFloatStandalone.Val.mul, NondetFloatCore.Val.mul, toCoreVal]
          by_cases h : q = 0 <;> simp [h]
  | fin s q =>
      cases y with
      | nan | fin _ _ => rfl
      | inf t =>
          simp only [RNEPortaFloatStandalone.Val.mul, NondetFloatCore.Val.mul, toCoreVal]
          by_cases h : q = 0 <;> simp [h]

theorem val_add_eq (x y : RNEPortaFloatStandalone.Val) :
    toCoreIdeal (x.add y) = (toCoreVal x).add (toCoreVal y) := by
  cases x with
  | nan | fin _ _ => cases y <;> rfl
  | inf s =>
      cases y with
      | nan | fin _ _ => rfl
      | inf t =>
          simp only [RNEPortaFloatStandalone.Val.add, NondetFloatCore.Val.add, toCoreVal]
          by_cases h : s = t <;> simp [h, toCoreIdeal]

theorem val_div_eq (x y : RNEPortaFloatStandalone.Val) :
    toCoreVal (x.div y) = (toCoreVal x).div (toCoreVal y) := by
  cases x with
  | nan | inf _ => cases y <;> rfl
  | fin s q =>
      cases y with
      | nan | inf _ => rfl
      | fin t r =>
          simp only [RNEPortaFloatStandalone.Val.div, NondetFloatCore.Val.div, toCoreVal]
          by_cases hr : r = 0
          · by_cases hq : q = 0 <;> simp [hr, hq]
          · simp [hr]

theorem val_sqrt_eq (x : RNEPortaFloatStandalone.Val) :
    toCoreIdeal x.sqrt = (toCoreVal x).sqrt := by
  cases x with
  | nan => rfl
  | inf s => cases s <;> rfl
  | fin s q =>
      simp only [RNEPortaFloatStandalone.Val.sqrt, NondetFloatCore.Val.sqrt, toCoreVal, toCoreIdeal]
      by_cases h0 : q = 0
      · simp [h0]
      · cases s <;> simp [h0]

theorem val_cmp_eq (x y : RNEPortaFloatStandalone.Val) :
    x.cmp y = (toCoreVal x).cmp (toCoreVal y) := by cases x <;> cases y <;> rfl

theorem signRNE_eq (q : Rat) (zs : Option Bool) :
    RNEPortaFloatStandalone.signRNE q zs = RNEPortaFloat.signRNE q zs := by
  simp only [RNEPortaFloatStandalone.signRNE, RNEPortaFloat.signRNE]
  by_cases h0 : q = 0
  · subst h0; simp [Rat.lt_irrefl]
  · simp only [h0, ↓reduceIte]
    by_cases hlt : q < 0
    · simp [hlt]
    · have hgt : 0 < q := Rat.not_le.mp fun h => h0 (Rat.le_antisymm h (Rat.not_lt.mp hlt))
      simp [hlt, hgt]

theorem intRoundRNE_eq (q : Rat) :
    RNEPortaFloatStandalone.intRoundRNE q = RNEPortaFloat.intRoundRNE q := by
  simp only [RNEPortaFloatStandalone.intRoundRNE, RNEPortaFloat.intRoundRNE]
  generalize q - (q.floor : Rat) = r
  by_cases hlt : r < 1 / 2
  · simp [hlt]
  · by_cases hgt : 1 / 2 < r
    · have hne : r ≠ 1 / 2 := fun h => Rat.lt_irrefl (h ▸ hgt)
      simp [hlt, hgt, hne]
    · have heq : r = 1 / 2 := Rat.le_antisymm (Rat.not_lt.mp hgt) (Rat.not_lt.mp hlt)
      simp [heq]

theorem compare_eq {f : Format} (a b : RNEPortaFloatStandalone.Bits f) :
    RNEPortaFloatStandalone.compare a b = RNEPortaFloat.compare (toCoreBits a) (toCoreBits b) := by
  simp only [RNEPortaFloatStandalone.compare, RNEPortaFloat.compare, ← val_eq, val_cmp_eq]

theorem inRange_iff (signed : Bool) (w : Nat) (t : Int) :
    RNEPortaFloatStandalone.InRange signed w t ↔ NondetFloatCore.InRange signed w t := Iff.rfl

theorem toIntBy?_eq {f : Format} (rnd : Rat → Int) (signed : Bool) (w : Nat)
    (a : RNEPortaFloatStandalone.Bits f) :
    RNEPortaFloatStandalone.toIntBy? rnd signed w a =
      RNEPortaFloat.toIntBy? rnd signed w (toCoreBits a) := by
  simp only [RNEPortaFloatStandalone.toIntBy?, RNEPortaFloat.toIntBy?, toRat?_eq]
  cases (toCoreBits a).toRat? with
  | none => rfl
  | some q =>
      simp only [Option.map_some, Option.filter_some, Option.bind_some]
      by_cases h : NondetFloatCore.InRange signed w (rnd q)
      · have h' : RNEPortaFloatStandalone.InRange signed w (rnd q) := h; simp [h, h']
      · have h' : ¬RNEPortaFloatStandalone.InRange signed w (rnd q) := h; simp [h, h']

theorem toInt?_eq {f : Format} (signed : Bool) (w : Nat) (a : RNEPortaFloatStandalone.Bits f) :
    RNEPortaFloatStandalone.toInt? signed w a = RNEPortaFloat.toInt? signed w (toCoreBits a) := by
  simp only [RNEPortaFloatStandalone.toInt?, RNEPortaFloat.toInt?]
  rw [show RNEPortaFloatStandalone.intRoundRNE = RNEPortaFloat.intRoundRNE from
    funext intRoundRNE_eq]
  exact toIntBy?_eq RNEPortaFloat.intRoundRNE signed w a

theorem toIntTrunc?_eq {f : Format} (signed : Bool) (w : Nat) (a : RNEPortaFloatStandalone.Bits f) :
    RNEPortaFloatStandalone.toIntTrunc? signed w a =
      RNEPortaFloat.toIntTrunc? signed w (toCoreBits a) :=
  toIntBy?_eq NondetFloatCore.ratTrunc signed w a

/-! ## Bidirectional Predicate & `WP` Equivalences (`Standalone ↔ Core` and `Core ↔ Standalone`) -/
theorem representable_iff (f : Format) (q : Rat) :
    RNEPortaFloatStandalone.Representable f q ↔ NondetFloatCore.Representable f q :=
  ⟨fun ⟨a, h⟩ => ⟨toCoreBits a, by rwa [← toRat?_eq]⟩,
   fun ⟨a, h⟩ => ⟨ofCoreBits a, by rwa [toRat?_eq]⟩⟩

theorem qnan_iff {f : Format} (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.qnan Q ↔ NondetFloatCore.qnan (fun r => Q (ofCoreBits r)) :=
  ⟨fun h r hr => by
      simp only [NondetFloatCore.Bits.isQNaN, Bool.and_eq_true] at hr
      exact h (ofCoreBits r) hr.1 hr.2,
   fun h r hnan hmsb => by
      apply h (toCoreBits r)
      simp [NondetFloatCore.Bits.isQNaN, ← isNaN_eq, hnan, ← mant_eq, hmsb]⟩

theorem qnan_core_iff {f : Format} (Q : NondetFloatCore.Bits f → Prop) :
    NondetFloatCore.qnan Q ↔ RNEPortaFloatStandalone.qnan (fun r => Q (toCoreBits r)) :=
  (qnan_iff (fun r => Q (toCoreBits r))).symm

theorem rounds_iff (f : Format) (q : Rat) (zs : Option Bool) (r : RNEPortaFloatStandalone.Bits f) :
    RNEPortaFloatStandalone.Rounds f q zs r ↔ RNEPortaFloat.Rounds f q zs (toCoreBits r) := by
  simp only [RNEPortaFloatStandalone.Rounds, RNEPortaFloat.Rounds, RNEPortaFloat.Overflows,
    ← val_eq, signRNE_eq, overflowBound_eq, mant_eq, Rat.not_le]
  cases r.val with
  | nan | inf _ => exact Iff.rfl
  | fin s rv =>
      simp only [toCoreVal]
      exact ⟨fun ⟨hs, ho, h⟩ => ⟨hs, ho, fun y hy => h y ((representable_iff f y).mpr hy)⟩,
        fun ⟨hs, ho, h⟩ => ⟨hs, ho, fun y hy => h y ((representable_iff f y).mp hy)⟩⟩

theorem rounds_core_iff (f : Format) (q : Rat) (zs : Option Bool) (r : NondetFloatCore.Bits f) :
    RNEPortaFloat.Rounds f q zs r ↔ RNEPortaFloatStandalone.Rounds f q zs (ofCoreBits r) :=
  (rounds_iff f q zs (ofCoreBits r)).symm

theorem sqrtRounds_iff (f : Format) (x : Rat) (r : RNEPortaFloatStandalone.Bits f) :
    RNEPortaFloatStandalone.SqrtRounds f x r ↔ RNEPortaFloat.SqrtRounds f x (toCoreBits r) := by
  have hsq (z : Rat) : z ^ 2 = z * z := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  simp only [RNEPortaFloatStandalone.SqrtRounds, RNEPortaFloat.SqrtRounds, ← val_eq, mant_eq]
  cases r.val with
  | nan | inf _ => exact Iff.rfl
  | fin s rv =>
      cases s with
      | true => exact Iff.rfl
      | false =>
          simp only [toCoreVal, hsq]
          exact ⟨fun ⟨h0, h⟩ => ⟨h0, fun y hy => h y ((representable_iff f y).mpr hy)⟩,
            fun ⟨h0, h⟩ => ⟨h0, fun y hy => h y ((representable_iff f y).mp hy)⟩⟩

theorem sqrtRounds_core_iff (f : Format) (x : Rat) (r : NondetFloatCore.Bits f) :
    RNEPortaFloat.SqrtRounds f x r ↔ RNEPortaFloatStandalone.SqrtRounds f x (ofCoreBits r) :=
  (sqrtRounds_iff f x (ofCoreBits r)).symm

theorem realize_iff (f : Format) (i : RNEPortaFloatStandalone.Ideal)
    (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.realize f i Q ↔
      RNEPortaFloat.realize f (toCoreIdeal i) (fun r => Q (ofCoreBits r)) := by
  cases i with
  | nan => exact qnan_iff Q
  | inf _ => exact Iff.rfl
  | fin q zs =>
      exact ⟨fun h r hr => h (ofCoreBits r) ((rounds_core_iff f q zs r).mp hr),
        fun h r hr => h (toCoreBits r) ((rounds_iff f q zs r).mp hr)⟩
  | sqrt x =>
      exact ⟨fun h r hr => h (ofCoreBits r) ((sqrtRounds_core_iff f x r).mp hr),
        fun h r hr => h (toCoreBits r) ((sqrtRounds_iff f x r).mp hr)⟩

theorem realize_core_iff (f : Format) (i : NondetFloatCore.Ideal)
    (Q : NondetFloatCore.Bits f → Prop) :
    RNEPortaFloat.realize f i Q ↔
      RNEPortaFloatStandalone.realize f (ofCoreIdeal i) (fun r => Q (toCoreBits r)) := by
  have h := (realize_iff f (ofCoreIdeal i) (fun r => Q (toCoreBits r))).symm
  rwa [toCoreIdeal_ofCoreIdeal] at h

theorem allows_iff {f : Format} (ws : RNEPortaFloatStandalone.WP (RNEPortaFloatStandalone.Bits f))
    (wc : NondetFloatCore.WP (NondetFloatCore.Bits f))
    (h : ∀ Q, ws Q ↔ wc (fun r => Q (ofCoreBits r))) (r : RNEPortaFloatStandalone.Bits f) :
    ws.Allows r ↔ wc.Allows (toCoreBits r) :=
  ⟨fun ha Q hwc => ha (fun x => Q (toCoreBits x)) ((h _).mpr hwc),
   fun ha Q hws => ha (fun x => Q (ofCoreBits x)) ((h Q).mp hws)⟩

section OpsEquiv
variable {f : Format}

section
variable (a b : RNEPortaFloatStandalone.Bits f) (Q : RNEPortaFloatStandalone.Bits f → Prop)
theorem add_iff : RNEPortaFloatStandalone.add a b Q ↔
    RNEPortaFloat.add (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) := by
  simp only [RNEPortaFloatStandalone.add, RNEPortaFloat.add, realize_iff, val_add_eq, val_eq]
theorem sub_iff : RNEPortaFloatStandalone.sub a b Q ↔
    RNEPortaFloat.sub (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) := add_iff a b.neg Q
theorem mul_iff : RNEPortaFloatStandalone.mul a b Q ↔
    RNEPortaFloat.mul (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) := by
  simp only [RNEPortaFloatStandalone.mul, RNEPortaFloat.mul, realize_iff, val_exact_eq,
    val_mul_eq, val_eq]
theorem nmul_iff : RNEPortaFloatStandalone.nmul a b Q ↔
    RNEPortaFloat.nmul (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) := mul_iff a.neg b Q
theorem div_iff : RNEPortaFloatStandalone.div a b Q ↔
    RNEPortaFloat.div (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) := by
  simp only [RNEPortaFloatStandalone.div, RNEPortaFloat.div, realize_iff, val_exact_eq,
    val_div_eq, val_eq]
theorem sqrt_iff : RNEPortaFloatStandalone.sqrt a Q ↔
    RNEPortaFloat.sqrt (toCoreBits a) (fun r => Q (ofCoreBits r)) := by
  simp only [RNEPortaFloatStandalone.sqrt, RNEPortaFloat.sqrt, realize_iff, val_sqrt_eq, val_eq]
end

theorem fma_iff (x y z : RNEPortaFloatStandalone.Bits f)
    (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.fma x y z Q ↔
      RNEPortaFloat.fma (toCoreBits x) (toCoreBits y) (toCoreBits z) (fun r => Q (ofCoreBits r)) := by
  simp only [RNEPortaFloatStandalone.fma, RNEPortaFloat.fma, realize_iff, val_add_eq, val_mul_eq,
    val_eq]
theorem convert_iff {src dst : Format} (a : RNEPortaFloatStandalone.Bits src)
    (Q : RNEPortaFloatStandalone.Bits dst → Prop) :
    RNEPortaFloatStandalone.convert a Q ↔
      RNEPortaFloat.convert (toCoreBits a) (fun r => Q (ofCoreBits r)) := by
  simp only [RNEPortaFloatStandalone.convert, RNEPortaFloat.convert, realize_iff, val_exact_eq,
    val_eq]
theorem ofRat_iff (q : Rat) (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.ofRat q Q ↔ RNEPortaFloat.ofRat q (fun r => Q (ofCoreBits r)) :=
  realize_iff f (.fin q (some false)) Q
theorem ofInt_iff (n : Int) (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.ofInt n Q ↔ RNEPortaFloat.ofInt n (fun r => Q (ofCoreBits r)) :=
  ofRat_iff n Q
theorem toInt_iff (signed : Bool) (w : Nat) (a : RNEPortaFloatStandalone.Bits f)
    (Q : BitVec w → Prop) :
    RNEPortaFloatStandalone.toInt signed w a Q ↔
      RNEPortaFloat.toInt signed w (toCoreBits a) Q := by
  simp only [RNEPortaFloatStandalone.toInt, RNEPortaFloat.toInt, toInt?_eq]
theorem toIntTrunc_iff (signed : Bool) (w : Nat) (a : RNEPortaFloatStandalone.Bits f)
    (Q : BitVec w → Prop) :
    RNEPortaFloatStandalone.toIntTrunc signed w a Q ↔
      RNEPortaFloat.toIntTrunc signed w (toCoreBits a) Q := by
  simp only [RNEPortaFloatStandalone.toIntTrunc, RNEPortaFloat.toIntTrunc, toIntTrunc?_eq]
theorem minMax_iff (isMax : Bool) (a b : RNEPortaFloatStandalone.Bits f)
    (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.minMax isMax a b Q ↔
      RNEPortaFloat.minMax isMax (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) := by
  simp only [RNEPortaFloatStandalone.minMax, RNEPortaFloat.minMax, isNaN_eq, compare_eq]
  split
  · simp only [qnan_iff, ofCoreBits_toCoreBits]
  · cases RNEPortaFloat.compare (toCoreBits a) (toCoreBits b) with
    | none => exact Iff.rfl
    | some o => cases o <;> simp [ofCoreBits_toCoreBits] <;> split <;> exact Iff.rfl
theorem min_iff (a b : RNEPortaFloatStandalone.Bits f)
    (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.min a b Q ↔
      RNEPortaFloat.min (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) :=
  minMax_iff false a b Q
theorem max_iff (a b : RNEPortaFloatStandalone.Bits f)
    (Q : RNEPortaFloatStandalone.Bits f → Prop) :
    RNEPortaFloatStandalone.max a b Q ↔
      RNEPortaFloat.max (toCoreBits a) (toCoreBits b) (fun r => Q (ofCoreBits r)) :=
  minMax_iff true a b Q

section
variable (a b : NondetFloatCore.Bits f) (Q : NondetFloatCore.Bits f → Prop)
theorem add_core_iff : RNEPortaFloat.add a b Q ↔
    RNEPortaFloatStandalone.add (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r)) :=
  (add_iff (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm
theorem sub_core_iff : RNEPortaFloat.sub a b Q ↔
    RNEPortaFloatStandalone.sub (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r)) :=
  (sub_iff (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm
theorem mul_core_iff : RNEPortaFloat.mul a b Q ↔
    RNEPortaFloatStandalone.mul (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r)) :=
  (mul_iff (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm
theorem nmul_core_iff : RNEPortaFloat.nmul a b Q ↔
    RNEPortaFloatStandalone.nmul (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r)) :=
  (nmul_iff (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm
theorem div_core_iff : RNEPortaFloat.div a b Q ↔
    RNEPortaFloatStandalone.div (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r)) :=
  (div_iff (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm
theorem sqrt_core_iff : RNEPortaFloat.sqrt a Q ↔
    RNEPortaFloatStandalone.sqrt (ofCoreBits a) (fun r => Q (toCoreBits r)) :=
  (sqrt_iff (ofCoreBits a) (fun r => Q (toCoreBits r))).symm
theorem min_core_iff : RNEPortaFloat.min a b Q ↔
    RNEPortaFloatStandalone.min (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r)) :=
  (min_iff (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm
theorem max_core_iff : RNEPortaFloat.max a b Q ↔
    RNEPortaFloatStandalone.max (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r)) :=
  (max_iff (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm
end

theorem fma_core_iff (x y z : NondetFloatCore.Bits f) (Q : NondetFloatCore.Bits f → Prop) :
    RNEPortaFloat.fma x y z Q ↔
      RNEPortaFloatStandalone.fma (ofCoreBits x) (ofCoreBits y) (ofCoreBits z)
        (fun r => Q (toCoreBits r)) :=
  (fma_iff (ofCoreBits x) (ofCoreBits y) (ofCoreBits z) (fun r => Q (toCoreBits r))).symm
theorem convert_core_iff {src dst : Format} (a : NondetFloatCore.Bits src)
    (Q : NondetFloatCore.Bits dst → Prop) :
    RNEPortaFloat.convert a Q ↔
      RNEPortaFloatStandalone.convert (ofCoreBits a) (fun r => Q (toCoreBits r)) :=
  (convert_iff (ofCoreBits a) (fun r => Q (toCoreBits r))).symm
theorem ofRat_core_iff (q : Rat) (Q : NondetFloatCore.Bits f → Prop) :
    RNEPortaFloat.ofRat q Q ↔ RNEPortaFloatStandalone.ofRat q (fun r => Q (toCoreBits r)) :=
  (ofRat_iff q (fun r => Q (toCoreBits r))).symm
theorem ofInt_core_iff (n : Int) (Q : NondetFloatCore.Bits f → Prop) :
    RNEPortaFloat.ofInt n Q ↔ RNEPortaFloatStandalone.ofInt n (fun r => Q (toCoreBits r)) :=
  (ofInt_iff n (fun r => Q (toCoreBits r))).symm
theorem toInt_core_iff (signed : Bool) (w : Nat) (a : NondetFloatCore.Bits f)
    (Q : BitVec w → Prop) :
    RNEPortaFloat.toInt signed w a Q ↔ RNEPortaFloatStandalone.toInt signed w (ofCoreBits a) Q :=
  (toInt_iff signed w (ofCoreBits a) Q).symm
theorem toIntTrunc_core_iff (signed : Bool) (w : Nat) (a : NondetFloatCore.Bits f)
    (Q : BitVec w → Prop) :
    RNEPortaFloat.toIntTrunc signed w a Q ↔
      RNEPortaFloatStandalone.toIntTrunc signed w (ofCoreBits a) Q :=
  (toIntTrunc_iff signed w (ofCoreBits a) Q).symm
theorem minMax_core_iff (isMax : Bool) (a b : NondetFloatCore.Bits f)
    (Q : NondetFloatCore.Bits f → Prop) :
    RNEPortaFloat.minMax isMax a b Q ↔
      RNEPortaFloatStandalone.minMax isMax (ofCoreBits a) (ofCoreBits b)
        (fun r => Q (toCoreBits r)) :=
  (minMax_iff isMax (ofCoreBits a) (ofCoreBits b) (fun r => Q (toCoreBits r))).symm

end OpsEquiv
end
end RNEPortaFloatStandaloneEquiv
