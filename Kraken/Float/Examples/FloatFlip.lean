/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NextFloat

/-!
# FloatFlip: Exact Bit-Level Order Isomorphism with IEEE 754-2019 §5.10 `totalOrder`

Formally verifies Michael Herf's `FloatFlip` bijection on `Bits f` across all IEEE 754 `Format`s
(`F16`, `BF16`, `F32`, `F64`, `F128`, and arbitrary `f : Format`), establishing an exact order
isomorphism between IEEE 754-2019 §5.10 `totalOrder` and unsigned integer order on
`BitVec f.numBits`, as well as its exact interaction with IEEE 754 `nextUpIEEE`.
-/

@[expose] public section

namespace FloatFlip

open NondetFloatCore NextFloat NondetExactBridge

variable {f : Format}

private theorem numBits_sub_one (f : Format) :
    f.numBits - 1 = f.exponentBits + f.mantissaBitsWithoutImplicit := by
  rw [numBits_eq]
  omega

private theorem numBits_pos (f : Format) : 0 < f.numBits := by
  rw [numBits_eq]
  omega

private theorem signMask_msb (f : Format) : (Bits.signMask f).raw.msb = true := by
  simpa [Bits.neg, Bits.sign] using (bits_neg_fields (⟨0⟩ : Bits f)).1

private theorem bits_isNaN_iff_infMag_lt (a : Bits f) :
    a.isNaN = true ↔ infMag f < magNat a := by
  have ⟨his, hie, him⟩ := bits_inf_fields f a.sign
  have hlt := bits_magNat_lt_infMag_iff a
  have heq := bits_magNat_eq_infMag_iff a
  simp only [Bits.isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨fun ⟨he, hm⟩ => ?_, fun hgt => ?_⟩
  · have : magNat a ≠ infMag f := fun h => hm (by rw [heq.mp h, him])
    grind
  · have he : a.exp = -1#_ := by grind
    refine ⟨he, fun hm => ?_⟩
    have := heq.mpr (bits_ext_fields his.symm (he.trans hie.symm) (hm.trans him.symm))
    omega

/-! ## Section 1: `floatFlip` / `invFloatFlip` Bijection -/

/-- Michael Herf's `FloatFlip`: maps IEEE 754 `Bits f` to an unsigned `BitVec f.numBits`
preserving IEEE 754-2019 §5.10 `totalOrder`. -/
def floatFlip (a : Bits f) : BitVec f.numBits :=
  if a.sign then ~~~a.raw else a.raw ^^^ (Bits.signMask f).raw

/-- Inverse of `floatFlip`. -/
def invFloatFlip (u : BitVec f.numBits) : Bits f :=
  if u.msb then ⟨u ^^^ (Bits.signMask f).raw⟩ else ⟨~~~u⟩

/-- Closed-form unsigned integer value of `floatFlip a` in terms of `a.sign` and `magNat a`. -/
theorem floatFlip_toNat_eq (a : Bits f) :
    (floatFlip a).toNat =
      if a.sign then 2 ^ (f.numBits - 1) - 1 - magNat a
      else 2 ^ (f.numBits - 1) + magNat a := by
  have hraw := raw_toNat_eq a
  have hsub := numBits_sub_one f
  have h2 := two_pow_numBits f
  have hlt := magNat_lt_half a
  rw [← hsub] at hraw hlt h2
  unfold floatFlip
  cases hs : a.sign
  · have hneg := raw_toNat_eq a.neg
    rw [← hsub, (bits_neg_fields a).1, hs, bits_neg_magNat] at hneg
    simpa [Bits.neg] using hneg
  · simp [hs] at hraw ⊢
    omega

theorem invFloatFlip_floatFlip (a : Bits f) :
    invFloatFlip (floatFlip a) = a := by
  cases a with | mk u =>
  unfold invFloatFlip floatFlip
  cases hs : u.msb <;>
    simp [Bits.sign, BitVec.msb_not, numBits_pos, signMask_msb, hs, BitVec.xor_assoc]

theorem floatFlip_invFloatFlip (u : BitVec f.numBits) :
    floatFlip (invFloatFlip u) = u := by
  unfold floatFlip invFloatFlip
  cases hmsb : u.msb <;>
    simp [Bits.sign, BitVec.msb_not, numBits_pos, signMask_msb, hmsb, BitVec.xor_assoc]

theorem floatFlip_injective {a b : Bits f}
    (h : floatFlip a = floatFlip b) : a = b := by
  simpa [invFloatFlip_floatFlip] using congrArg invFloatFlip h

/-! ## Section 2: IEEE 754-2019 §5.10 `totalOrder` Specification -/

/-- Strict IEEE 754-2019 §5.10 `totalOrder` on all `Bits f` (`-NaN`, `±∞`, `±0`, `+NaN`). -/
def totalOrderLt (a b : Bits f) : Prop :=
  match a.sign, b.sign with
  | true, false => True
  | false, true => False
  | false, false => magNat a < magNat b
  | true, true => magNat b < magNat a

/-- Reflexive IEEE 754-2019 §5.10 `totalOrder` on all `Bits f`. -/
def totalOrderLe (a b : Bits f) : Prop :=
  totalOrderLt a b ∨ a = b

theorem totalOrderLt_strict_total :
    (∀ a : Bits f, ¬totalOrderLt a a) ∧
    (∀ a b c : Bits f, totalOrderLt a b → totalOrderLt b c → totalOrderLt a c) ∧
    (∀ a b : Bits f, totalOrderLt a b ∨ a = b ∨ totalOrderLt b a) := by
  refine ⟨fun a => by unfold totalOrderLt; cases a.sign <;> simp,
    fun a b c => by
      unfold totalOrderLt
      cases a.sign <;> cases b.sign <;> cases c.sign <;> simp <;> omega,
    fun a b => by
      unfold totalOrderLt
      cases ha : a.sign <;> cases hb : b.sign <;> simp <;>
        (by_cases h : magNat a = magNat b
         · exact .inr (.inl (bits_ext_sign_magNat (ha.trans hb.symm) h))
         · omega)⟩

theorem totalOrderLt_agrees_with_rat {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) :
    (qa < qb → totalOrderLt a b) ∧
    (qa = qb → (totalOrderLt a b ↔ a.sign = true ∧ b.sign = false)) := by
  have hq {x : Bits f} {q} (hx : x.toRat? = some q) :=
    Option.some.inj
      (hx ▸ bits_toRat?_of_magNat_lt ((bits_toRat?_isSome_iff_magNat_lt x).mp ⟨q, hx⟩))
  have := magVal_nonneg f (magNat a)
  have := magVal_nonneg f (magNat b)
  have := @magVal_strictMono f (magNat a) (magNat b)
  have := @magVal_strictMono f (magNat b) (magNat a)
  have := hq ha
  have := hq hb
  unfold totalOrderLt
  cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at * <;> grind

theorem totalOrderLt_infinities_and_nans {nNeg fin nPos : Bits f}
    (hnNeg : nNeg.isNaN = true) (hsNeg : nNeg.sign = true)
    (hfin : ∃ q, fin.toRat? = some q)
    (hnPos : nPos.isNaN = true) (hsPos : nPos.sign = false) :
    totalOrderLt nNeg (Bits.inf f true) ∧
    totalOrderLt (Bits.inf f true) fin ∧
    totalOrderLt fin (Bits.inf f false) ∧
    totalOrderLt (Bits.inf f false) nPos := by
  have hltFin := (bits_toRat?_isSome_iff_magNat_lt fin).mp hfin
  have hinfT := (bits_inf_fields f true).1
  have hinfF := (bits_inf_fields f false).1
  unfold totalOrderLt
  refine ⟨by simpa [hsNeg, hinfT, bits_inf_magNat] using (bits_isNaN_iff_infMag_lt nNeg).mp hnNeg,
    ?_, ?_,
    by simpa [hinfF, hsPos, bits_inf_magNat] using (bits_isNaN_iff_infMag_lt nPos).mp hnPos⟩ <;>
    (cases fin.sign <;> simp [hinfT, hinfF, bits_inf_magNat, hltFin])

/-! ## Section 3: Main Order-Isomorphism & `nextUpIEEE` Step Theorems -/

/-- Exact bit-level order isomorphism: IEEE 754-2019 §5.10 `totalOrder` on `Bits f` coincides
with unsigned integer comparison on `floatFlip`. -/
theorem floatFlip_order_iso (a b : Bits f) :
    totalOrderLt a b ↔ (floatFlip a).toNat < (floatFlip b).toNat := by
  rw [floatFlip_toNat_eq a, floatFlip_toNat_eq b]
  have ha := magNat_lt_half a
  have hb := magNat_lt_half b
  rw [← numBits_sub_one f] at ha hb
  unfold totalOrderLt
  cases a.sign <;> cases b.sign <;> simp <;> omega

theorem floatFlip_le_iso (a b : Bits f) :
    totalOrderLe a b ↔ (floatFlip a).toNat ≤ (floatFlip b).toNat := by
  rw [totalOrderLe, floatFlip_order_iso, Nat.le_iff_lt_or_eq, BitVec.toNat_inj]
  exact ⟨Or.imp_right (congrArg _), Or.imp_right floatFlip_injective⟩

/-- For every non-NaN `a` other than `+∞` and `-0.0`, `nextUpIEEE` advances `floatFlip` by `+1`. -/
theorem floatFlip_nextUpIEEE {a : Bits f}
    (hnan : a.isNaN = false) (hinf : a ≠ Bits.inf f false) (hnz : a ≠ Bits.zero f true) :
    (floatFlip (Bits.nextUpIEEE a)).toNat = (floatFlip a).toNat + 1 := by
  unfold Bits.nextUpIEEE
  simp only [beq_eq_false_iff_ne.mpr hinf, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hz
    have hm0 := (bits_magNat_eq_zero_iff a).mpr (by simpa using hz)
    have hsa : a.sign = false := by
      cases hs : a.sign
      · rfl
      · exact absurd (bits_ext_sign_magNat (by simp [hs, (bits_zero_fields f true).1])
          (by simp [hm0, bits_zero_magNat])) hnz
    simp [floatFlip_toNat_eq, (bits_minSubnormal_fields f).1, bits_minSubnormal_magNat, hsa, hm0]
  · rename_i hz
    cases hsa : a.sign
    · have ⟨hs', hm'⟩ := bits_raw_add_one_eq (a := a) (by
        have := (bits_isNaN_iff_infMag_lt a).mpr
        have := (bits_magNat_eq_infMag_iff a).mp
        have := infMag_lt_half f
        grind)
      simp [floatFlip_toNat_eq, hs', hsa, hm', Nat.add_assoc]
    · have hmPos : 0 < magNat a := by
        have := (bits_magNat_eq_zero_iff a).mp
        grind
      have ⟨hs', hm'⟩ := bits_raw_sub_one_eq (a := a) hmPos
      have haLt := magNat_lt_half a
      rw [← numBits_sub_one f] at haLt
      simp [floatFlip_toNat_eq, hs', hsa, hm']
      omega

/-- At `-0.0`, `nextUpIEEE` returns `+minSubnormal`, skipping `+0.0` (`floatFlip` jumps by `+2`). -/
theorem floatFlip_nextUpIEEE_negZero (f : Format) :
    Bits.nextUpIEEE (Bits.zero f true) = Bits.minSubnormal f ∧
    (floatFlip (Bits.nextUpIEEE (Bits.zero f true))).toNat =
      (floatFlip (Bits.zero f true)).toNat + 2 := by
  have ⟨hs0, he0, hm0⟩ := bits_zero_fields f true
  have hne : Bits.zero f true ≠ Bits.inf f false := fun h => by
    have := congrArg Bits.sign h
    simp [hs0, (bits_inf_fields f false).1] at this
  have hnext : Bits.nextUpIEEE (Bits.zero f true) = Bits.minSubnormal f := by
    simp [Bits.nextUpIEEE, hne, he0, hm0]
  refine ⟨hnext, ?_⟩
  have := Nat.two_pow_pos (f.numBits - 1)
  simp [hnext, floatFlip_toNat_eq, (bits_minSubnormal_fields f).1,
    bits_minSubnormal_magNat, hs0, bits_zero_magNat]
  omega

end FloatFlip
