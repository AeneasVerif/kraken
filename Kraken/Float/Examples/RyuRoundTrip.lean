/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice
public import Kraken.Float.NextFloat
public import Kraken.Float.SpecEval

/-!
# Ryū / Dragonbox Shortest Binary ↔ Decimal Round-Trip Acceptance Interval Theorem

Format-generic verification of the Ryū (PLDI 2018) / Dragonbox (2020) acceptance interval
theorem under `RNEPortaFloat`, plus `F32` counterexamples showing directed rounding
(`rup`/`rdn`) breaks midpoint round-trip.
-/

@[expose] public section

namespace RyuRoundTrip

open Float.Model UnpackedFloat
open Format (binary32)
open NondetFloatCore (Bits Val Representable emax maxFinite F32)
open ArchFloatCore (Mode RoundsMode SignExact OverflowsToInf)
open RNEPortaFloat (halfMaxUlp)
open SpecEval (magBits magVal maxFinMag magBits_fields magBits_val magBits_of_fin
  magVal_maxFin magVal_nonneg magVal_inj representable_abs_le_maxFinite
  rat_zpow_pos rat_zpow_mono one_lt_maxFinite bits_val_zero bits_val_inf)
open NextFloat (nextUpIEEE_spec nextDownIEEE_spec nextUpIEEE_maxFinite nextDownIEEE_negMaxFinite)

/-! ## Section 1: Acceptance Interval Definitions -/

/-- Lower midpoint `(pred(x) + x) / 2` (or `-(maxFinite f + halfMaxUlp f)` at `-maxFinite`). -/
def ryuLoMid (f : Format) (x : Bits f) : Rat :=
  match x.toRat?, x.nextDownIEEE.toRat? with
  | some xv, some pv => (pv + xv) / 2
  | some _, none => -(maxFinite f + halfMaxUlp f)
  | none, _ => 0

/-- Upper midpoint `(x + succ(x)) / 2` (or `maxFinite f + halfMaxUlp f` at `+maxFinite`). -/
def ryuHiMid (f : Format) (x : Bits f) : Rat :=
  match x.toRat?, x.nextUpIEEE.toRat? with
  | some xv, some sv => (xv + sv) / 2
  | some _, none => maxFinite f + halfMaxUlp f
  | none, _ => 0

/-- Ryū/Dragonbox acceptance interval of `x`: closed when `x.mant` is even, open when odd. -/
def InRyuInterval (f : Format) (x : Bits f) (q : Rat) : Prop :=
  if x.mant.toNat % 2 = 0 then ryuLoMid f x ≤ q ∧ q ≤ ryuHiMid f x
  else ryuLoMid f x < q ∧ q < ryuHiMid f x

/-- Exact rational value `d * 10^k` of a decimal literal. -/
def decVal (d : Int) (k : Int) : Rat := (d : Rat) * (10 : Rat) ^ k

/-! ## Section 2: Midpoint & Boundary Helpers -/

private theorem maxFinite_pos (f : Format) : (0 : Rat) < maxFinite f := by
  have := one_lt_maxFinite f
  grind

private theorem rep_zero (f : Format) : Representable f 0 :=
  ⟨Bits.zero f false, by simp [Bits.toRat?, bits_val_zero]⟩

private theorem sign_of_fin {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) : (s = false ∧ 0 ≤ xv) ∨ (s = true ∧ xv ≤ 0) := by
  obtain ⟨k, _, _, hkq⟩ := magBits_of_fin hx
  have := magVal_nonneg f k
  cases s <;> simp at hkq
  · exact Or.inl ⟨rfl, by grind⟩
  · exact Or.inr ⟨rfl, by grind⟩

private theorem mant_odd_of_maxFin {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) (habs : xv.abs = maxFinite f) : x.mant.toNat % 2 = 1 := by
  obtain ⟨k, hkLe, rfl, hxv⟩ := magBits_of_fin hx
  have := magVal_nonneg f k
  obtain rfl : k = maxFinMag f :=
    magVal_inj ((by cases s <;> simp at hxv <;> grind [Rat.abs] :
      magVal f k = maxFinite f).trans (magVal_maxFin f).symm)
  obtain ⟨_, _, hm⟩ := magBits_fields s hkLe
  have hdvd : 2 ∣ 2 ^ f.mantissaBitsWithoutImplicit :=
    ⟨2 ^ (f.mantissaBitsWithoutImplicit - 1), by
      rw [← Nat.pow_succ']
      congr 1
      have := f.hm
      omega⟩
  rw [hm, Nat.mod_mod_of_dvd _ hdvd]
  unfold maxFinMag SpecEval.infMag
  have : 4 ≤ 2 ^ f.exponentBits := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  have hPos := Nat.mul_pos (by omega : 0 < 2 ^ f.exponentBits - 1)
    (Nat.two_pow_pos f.mantissaBitsWithoutImplicit)
  have : (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit % 2 = 0 := by
    rcases hdvd with ⟨c, hc⟩
    rw [hc, Nat.mul_left_comm]
    omega
  have := Nat.sub_add_cancel hPos
  omega

private theorem bits_eq_maxFinite_of_val {f : Format} {x : Bits f} {s : Bool}
    (hx : x.val = .fin s (if s then -maxFinite f else maxFinite f)) : x = Bits.maxFinite f s := by
  have hmax := SpecEval.bits_toRat?_eq_some_iff.mp (NextFloat.bits_maxFinite_toRat? f s)
  rw [(NextFloat.bits_maxFinite_sign_magNat f s).1] at hmax
  exact SpecEval.bits_val_inj_nonNaN (hx.trans hmax.symm) (by rw [hx]; simp)

theorem ryuLoMid_of_gt_negMaxFinite {f : Format} {x : Bits f} {xv : Rat}
    (hx : x.toRat? = some xv) (hgt : -maxFinite f < xv) :
    ∃ pv, x.nextDownIEEE.toRat? = some pv ∧ pv < xv ∧
      (∀ y, Representable f y → y < xv → y ≤ pv) ∧ ryuLoMid f x = (pv + xv) / 2 := by
  obtain ⟨pv, hpv, hlt, hmax⟩ := nextDownIEEE_spec hx hgt
  exact ⟨pv, hpv, hlt, hmax, by simp [ryuLoMid, hx, hpv]⟩

theorem ryuLoMid_at_negMaxFinite {f : Format} {x : Bits f}
    (hx : x.val = .fin true (-maxFinite f)) :
    ryuLoMid f x = -(maxFinite f + halfMaxUlp f) := by
  have hdn : x.nextDownIEEE.toRat? = none := by
    rw [bits_eq_maxFinite_of_val (s := true) hx, nextDownIEEE_negMaxFinite]
    simp [Bits.toRat?, bits_val_inf]
  have htr : x.toRat? = some (-maxFinite f) := by simp [Bits.toRat?, hx]
  simp [ryuLoMid, htr, hdn]

theorem ryuHiMid_of_lt_maxFinite {f : Format} {x : Bits f} {xv : Rat}
    (hx : x.toRat? = some xv) (hlt : xv < maxFinite f) :
    ∃ sv, x.nextUpIEEE.toRat? = some sv ∧ xv < sv ∧
      (∀ y, Representable f y → xv < y → sv ≤ y) ∧ ryuHiMid f x = (xv + sv) / 2 := by
  obtain ⟨sv, hsv, hgt, hmin⟩ := nextUpIEEE_spec hx hlt
  exact ⟨sv, hsv, hgt, hmin, by simp [ryuHiMid, hx, hsv]⟩

theorem ryuHiMid_at_maxFinite {f : Format} {x : Bits f}
    (hx : x.val = .fin false (maxFinite f)) :
    ryuHiMid f x = maxFinite f + halfMaxUlp f := by
  have hup : x.nextUpIEEE.toRat? = none := by
    rw [bits_eq_maxFinite_of_val (s := false) hx, nextUpIEEE_maxFinite]
    simp [Bits.toRat?, bits_val_inf]
  have htr : x.toRat? = some (maxFinite f) := by simp [Bits.toRat?, hx]
  simp [ryuHiMid, htr, hup]

private theorem loMid_cases {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) :
    (∃ pv, x.nextDownIEEE.toRat? = some pv ∧ pv < xv ∧
      (∀ y, Representable f y → y < xv → y ≤ pv) ∧ ryuLoMid f x = (pv + xv) / 2) ∨
    (xv = -maxFinite f ∧ x.mant.toNat % 2 = 1 ∧
      ryuLoMid f x = -(maxFinite f + halfMaxUlp f)) := by
  have htr : x.toRat? = some xv := by simp [Bits.toRat?, hx]
  by_cases hgt : -maxFinite f < xv
  · exact Or.inl (ryuLoMid_of_gt_negMaxFinite htr hgt)
  · have := representable_abs_le_maxFinite ⟨x, htr⟩
    have := maxFinite_pos f
    have hxv : xv = -maxFinite f := by grind [Rat.abs]
    obtain rfl : s = true := by rcases sign_of_fin hx with ⟨_, _⟩ | ⟨hs, _⟩ <;> grind
    exact Or.inr ⟨hxv, mant_odd_of_maxFin hx (by rw [hxv]; grind [Rat.abs]),
      ryuLoMid_at_negMaxFinite (hxv ▸ hx)⟩

private theorem hiMid_cases {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) :
    (∃ sv, x.nextUpIEEE.toRat? = some sv ∧ xv < sv ∧
      (∀ y, Representable f y → xv < y → sv ≤ y) ∧ ryuHiMid f x = (xv + sv) / 2) ∨
    (xv = maxFinite f ∧ x.mant.toNat % 2 = 1 ∧
      ryuHiMid f x = maxFinite f + halfMaxUlp f) := by
  have htr : x.toRat? = some xv := by simp [Bits.toRat?, hx]
  by_cases hlt : xv < maxFinite f
  · exact Or.inl (ryuHiMid_of_lt_maxFinite htr hlt)
  · have := representable_abs_le_maxFinite ⟨x, htr⟩
    have := maxFinite_pos f
    have hxv : xv = maxFinite f := by grind [Rat.abs]
    obtain rfl : s = false := by rcases sign_of_fin hx with ⟨hs, _⟩ | ⟨_, _⟩ <;> grind
    exact Or.inr ⟨hxv, mant_odd_of_maxFin hx (by rw [hxv]; grind [Rat.abs]),
      ryuHiMid_at_maxFinite (hxv ▸ hx)⟩

theorem ryuLoMid_pos_of_pos {f : Format} {x : Bits f} {xv : Rat}
    (hx : x.val = .fin false xv) (hpos : 0 < xv) : 0 < ryuLoMid f x := by
  have := maxFinite_pos f
  obtain ⟨_, _, _, hmax, hmid⟩ :=
    ryuLoMid_of_gt_negMaxFinite (x := x) (xv := xv) (by simp [Bits.toRat?, hx]) (by grind)
  have := hmax 0 (rep_zero f) hpos
  rw [hmid]
  grind

theorem ryuHiMid_neg_of_neg {f : Format} {x : Bits f} {xv : Rat}
    (hx : x.val = .fin true xv) (hneg : xv < 0) : ryuHiMid f x < 0 := by
  have := maxFinite_pos f
  obtain ⟨_, _, _, hmin, hmid⟩ :=
    ryuHiMid_of_lt_maxFinite (x := x) (xv := xv) (by simp [Bits.toRat?, hx]) (by grind)
  have := hmin 0 (rep_zero f) hneg
  rw [hmid]
  grind

/-- Every finite float lies inside its own acceptance interval `InRyuInterval f x xv`. -/
theorem inRyuInterval_self {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) : InRyuInterval f x xv := by
  have : (0 : Rat) < halfMaxUlp f := rat_zpow_pos _
  have hlo : ryuLoMid f x < xv := by
    rcases loMid_cases hx with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> grind
  have hhi : xv < ryuHiMid f x := by
    rcases hiMid_cases hx with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> grind
  unfold InRyuInterval
  split <;> exact ⟨by grind, by grind⟩

/-! ## Section 3: Exact Characterization of RNE Rounding via `InRyuInterval` -/

/-- Exact RNE characterization for any nonzero finite `x`, rational `q`, and zero-sign `zs`. -/
theorem rounds_iff_inRyuInterval_nonzero {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) (hne : xv ≠ 0) (q : Rat) (zs : Option Bool) :
    RNEPortaFloat.Rounds f q zs x ↔ InRyuInterval f x q := by
  have hhu : (0 : Rat) < halfMaxUlp f := rat_zpow_pos _
  constructor
  · intro hR
    unfold RNEPortaFloat.Rounds at hR
    rw [hx] at hR
    obtain ⟨_, hNotOvf, hNearest⟩ := hR
    unfold RNEPortaFloat.Overflows at hNotOvf
    have hLo : (x.mant.toNat % 2 = 0 → ryuLoMid f x ≤ q) ∧
        (x.mant.toNat % 2 ≠ 0 → ryuLoMid f x < q) := by
      rcases loMid_cases hx with ⟨pv, hpv, _, _, hmid⟩ | ⟨_, _, hmid⟩
      · have ⟨_, htie⟩ := hNearest pv ⟨_, hpv⟩
        rw [hmid]
        exact ⟨fun _ => by grind [Rat.abs], fun hodd =>
          Classical.byContradiction fun _ => hodd (htie (by grind [Rat.abs]) (by grind))⟩
      · rw [hmid]
        exact ⟨fun _ => by grind [Rat.abs], fun _ => by grind [Rat.abs]⟩
    have hHi : (x.mant.toNat % 2 = 0 → q ≤ ryuHiMid f x) ∧
        (x.mant.toNat % 2 ≠ 0 → q < ryuHiMid f x) := by
      rcases hiMid_cases hx with ⟨sv, hsv, _, _, hmid⟩ | ⟨_, _, hmid⟩
      · have ⟨_, htie⟩ := hNearest sv ⟨_, hsv⟩
        rw [hmid]
        exact ⟨fun _ => by grind [Rat.abs], fun hodd =>
          Classical.byContradiction fun _ => hodd (htie (by grind [Rat.abs]) (by grind))⟩
      · rw [hmid]
        exact ⟨fun _ => by grind [Rat.abs], fun _ => by grind [Rat.abs]⟩
    unfold InRyuInterval
    split
    · exact ⟨hLo.1 ‹_›, hHi.1 ‹_›⟩
    · exact ⟨hLo.2 ‹_›, hHi.2 ‹_›⟩
  · intro hIn
    have hB : ryuLoMid f x ≤ q ∧ q ≤ ryuHiMid f x ∧
        (x.mant.toNat % 2 ≠ 0 → ryuLoMid f x < q ∧ q < ryuHiMid f x) := by
      unfold InRyuInterval at hIn
      split at hIn
      · exact ⟨hIn.1, hIn.2, fun h => absurd ‹_› h⟩
      · exact ⟨Rat.le_of_lt hIn.1, Rat.le_of_lt hIn.2, fun _ => hIn⟩
    have hSign : s = RNEPortaFloat.signRNE q zs := by
      unfold RNEPortaFloat.signRNE
      rcases sign_of_fin hx with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have := ryuLoMid_pos_of_pos hx (by grind)
        simp [show ¬ (q < 0) by grind, show 0 < q by grind]
      · have := ryuHiMid_neg_of_neg hx (by grind)
        simp [show q < 0 by grind]
    have hNotOvf : ¬ RNEPortaFloat.Overflows f q := by
      unfold RNEPortaFloat.Overflows
      have hUp : q < maxFinite f + halfMaxUlp f := by
        rcases hiMid_cases hx with ⟨_, hsv, _, _, hmid⟩ | ⟨_, hodd, hmid⟩
        · have := representable_abs_le_maxFinite ⟨_, hsv⟩
          rw [hmid] at hB
          grind [Rat.abs]
        · have := (hB.2.2 (by omega)).2
          rwa [hmid] at this
      have hDn : -(maxFinite f + halfMaxUlp f) < q := by
        rcases loMid_cases hx with ⟨_, hpv, _, _, hmid⟩ | ⟨_, hodd, hmid⟩
        · have := representable_abs_le_maxFinite ⟨_, hpv⟩
          rw [hmid] at hB
          grind [Rat.abs]
        · have := (hB.2.2 (by omega)).1
          rwa [hmid] at this
      grind [Rat.abs]
    unfold RNEPortaFloat.Rounds
    rw [hx]
    refine ⟨hSign, hNotOvf, fun y hy => ?_⟩
    by_cases hyEq : y = xv
    · subst hyEq
      exact ⟨Rat.le_refl, fun _ h => absurd rfl h⟩
    · have := representable_abs_le_maxFinite hy
      by_cases hyLt : y < xv
      · rcases loMid_cases hx with ⟨_, _, _, hmax, hmid⟩ | ⟨_, _, _⟩
        · have := hmax y hy hyLt
          rw [hmid] at hB
          exact ⟨by grind [Rat.abs], fun _ _ => Classical.byContradiction fun hodd => by
            have := (hB.2.2 hodd).1
            grind [Rat.abs]⟩
        · grind [Rat.abs]
      · rcases hiMid_cases hx with ⟨_, _, _, hmin, hmid⟩ | ⟨_, _, _⟩
        · have := hmin y hy (by grind)
          rw [hmid] at hB
          exact ⟨by grind [Rat.abs], fun _ _ => Classical.byContradiction fun hodd => by
            have := (hB.2.2 hodd).2
            grind [Rat.abs]⟩
        · grind [Rat.abs]

/-- Exact RNE characterization for positive finite `x` and `q > 0`. -/
theorem rounds_iff_inRyuInterval {f : Format} {x : Bits f} {xv : Rat}
    (hx : x.val = .fin false xv) (hpos : 0 < xv) (q : Rat) (_hq : 0 < q) :
    RNEPortaFloat.Rounds f q none x ↔ InRyuInterval f x q :=
  rounds_iff_inRyuInterval_nonzero hx (by grind) q none

/-- Boundary case at `+0` for `q > 0`: `q` rounds to `+0` iff `q ∈ InRyuInterval f (+0)`. -/
theorem rounds_zero_iff_inRyuInterval_pos {f : Format} {q : Rat} (hq : 0 < q) :
    RNEPortaFloat.Rounds f q none (Bits.zero f false) ↔ InRyuInterval f (Bits.zero f false) q := by
  have hval := bits_val_zero f false
  have htr : (Bits.zero f false).toRat? = some 0 := by simp [Bits.toRat?, hval]
  have hmp := maxFinite_pos f
  have : (0 : Rat) < halfMaxUlp f := rat_zpow_pos _
  have hmant : (Bits.zero f false).mant.toNat % 2 = 0 := by
    have ⟨_, _, hm⟩ := SpecEval.bits_zero_fields f false
    simp [hm]
  obtain ⟨_, _, _, _, hloMid⟩ := ryuLoMid_of_gt_negMaxFinite htr (by grind)
  obtain ⟨sv, hsv, _, hminS, hhiMid⟩ := ryuHiMid_of_lt_maxFinite htr hmp
  have := representable_abs_le_maxFinite ⟨_, hsv⟩
  unfold InRyuInterval RNEPortaFloat.Rounds
  simp only [hmant, ↓reduceIte, hloMid, hhiMid, hval]
  refine ⟨fun ⟨_, _, hN⟩ => by
      have := (hN sv ⟨_, hsv⟩).1
      exact ⟨by grind, by grind [Rat.abs]⟩,
    fun ⟨_, _⟩ => ⟨by simp [RNEPortaFloat.signRNE, show ¬ (q < 0) by grind, hq],
      by unfold RNEPortaFloat.Overflows; grind [Rat.abs], fun y hy => ?_⟩⟩
  by_cases hy0 : y ≤ 0
  · exact ⟨by grind [Rat.abs], fun _ _ => trivial⟩
  · have := hminS y hy (by grind)
    exact ⟨by grind [Rat.abs], fun _ _ => trivial⟩

/-! ## Section 4: Decimal Round-Trip Soundness under `RNEPortaFloat.ofRat` -/

/-- Any rational `q` in `InRyuInterval f x` parses uniquely to `x` via `RNEPortaFloat.ofRat`. -/
theorem ryu_ofRat_roundTrip {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) (hne : xv ≠ 0) {q : Rat} (hq : InRyuInterval f x q) :
    RNEPortaFloat.ofRat q (· = x) := fun r hr =>
  ((RNEPortaFloatLattice.rounds_iff_eval f q (some false) r).mp hr).trans
    ((RNEPortaFloatLattice.rounds_iff_eval f q (some false) x).mp
      ((rounds_iff_inRyuInterval_nonzero hx hne q (some false)).mpr hq)).symm

/-- **Ryū / Dragonbox Decimal Round-Trip Soundness**: any `d * 10^k` in `InRyuInterval f x`
parses uniquely back to `x` via `RNEPortaFloat.ofRat`. -/
theorem ryu_decimal_roundTrip {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) (hne : xv ≠ 0) (d k : Int) (hIn : InRyuInterval f x (decVal d k)) :
    RNEPortaFloat.ofRat (decVal d k) (· = x) :=
  ryu_ofRat_roundTrip hx hne hIn

/-- Exact equivalence: `decVal d k` parses uniquely to nonzero finite `x` iff it lies in
`InRyuInterval f x`. -/
theorem ryu_decimal_roundTrip_iff {f : Format} {x : Bits f} {s : Bool} {xv : Rat}
    (hx : x.val = .fin s xv) (hne : xv ≠ 0) (d k : Int) :
    RNEPortaFloat.ofRat (decVal d k) (· = x) ↔ InRyuInterval f x (decVal d k) :=
  ⟨fun hOf => by
    have hR := (RNEPortaFloatLattice.rounds_iff_eval f (decVal d k) (some false) _).mpr rfl
    rw [hOf _ hR] at hR
    exact (rounds_iff_inRyuInterval_nonzero hx hne _ _).mp hR,
   ryu_decimal_roundTrip hx hne d k⟩

/-! ## Section 5: Concrete `F32` Midpoint Witness & Necessity of RNE -/

/-- `1.0` in `binary32` (`0x3f800000`, even significand). -/
def f32One : F32 := ⟨0x3f800000#32⟩

/-- `nextUp(1.0) = 1 + 2^(-23)` in `binary32` (`0x3f800001`). -/
def f32OneSucc : F32 := ⟨0x3f800001#32⟩

/-- `nextDown(1.0) = 1 - 2^(-24)` in `binary32` (`0x3f7fffff`). -/
def f32OnePred : F32 := ⟨0x3f7fffff#32⟩

private theorem nat_zpow (a n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat) ^ (n : Int) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]

private theorem two_mul_zpow (e : Int) : (2 : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ (e + 1) := by
  rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_one]
  grind

private theorem two_zpow_neg_lt_one {e : Int} (he : e < 0) : (2 : Rat) ^ e < 1 := by
  have : (2 : Rat) * (2 : Rat) ^ e ≤ 1 := by
    rw [two_mul_zpow, ← Rat.zpow_zero (2 : Rat)]
    exact rat_zpow_mono (by omega)
  have := rat_zpow_pos e
  grind

private theorem two_pow_mul_zpow_neg (n : Nat) :
    ((2 ^ n : Nat) : Rat) * (2 : Rat) ^ (-(n : Int)) = 1 := by
  rw [nat_zpow 2, show ((2 : Nat) : Rat) = 2 from rfl,
      ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), show (n : Int) + -(n : Int) = 0 by omega,
      Rat.zpow_zero]

private theorem f32_two_le_maxFinite : (2 : Rat) ≤ maxFinite binary32 := by
  unfold maxFinite emax binary32 Format.mantissaBits Format.exponentBias
  dsimp only
  have hpow : (1 : Rat) ≤ (2 : Rat) ^ ((127 : Int) - 23) :=
    Rat.zpow_zero 2 ▸ rat_zpow_mono (by omega)
  have : (2 : Rat) ≤ ((2 ^ 24 - 1 : Nat) : Rat) := by decide
  have := Rat.mul_le_mul_of_nonneg_left hpow
    (show (0 : Rat) ≤ ((2 ^ 24 - 1 : Nat) : Rat) by decide)
  grind

private theorem f32_normal_val {b : F32} (e m : Nat) (he : (e == 0) = false := by decide)
    (hb : b = magBits binary32 false (e * 2 ^ 23 + m) := by decide)
    (hk : e * 2 ^ 23 + m ≤ maxFinMag binary32 := by decide)
    (hd : (e * 2 ^ 23 + m) / 2 ^ 23 = e := by decide)
    (hm : (e * 2 ^ 23 + m) % 2 ^ 23 = m := by decide) :
    b.val = .fin false (((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 127 - 23)) := by
  rw [hb, magBits_val false hk]
  simp only [Bool.false_eq_true, ↓reduceIte, Val.fin.injEq, true_and]
  unfold magVal binary32 Format.exponentBias
  dsimp only
  rw [hd, hm, show (2 ^ (8 - 1) - 1 : Nat) = 127 by decide]
  simp [he]

private theorem f32One_val : f32One.val = .fin false 1 := by
  rw [f32_normal_val 127 0]
  congr 1
  simp only [Nat.add_zero]
  rw [show ((127 : Nat) : Int) - 127 - 23 = -((23 : Nat) : Int) by omega]
  exact two_pow_mul_zpow_neg 23

private theorem f32OneSucc_val : f32OneSucc.val = .fin false (1 + (2 : Rat) ^ (-23 : Int)) := by
  rw [f32_normal_val 127 1]
  congr 1
  rw [show ((127 : Nat) : Int) - 127 - 23 = -((23 : Nat) : Int) by omega,
      Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
      two_pow_mul_zpow_neg 23]
  rfl

private theorem f32OnePred_val : f32OnePred.val = .fin false (1 - (2 : Rat) ^ (-24 : Int)) := by
  rw [f32_normal_val 126 (2 ^ 23 - 1)]
  congr 1
  have hcast : ((2 ^ 23 + (2 ^ 23 - 1) : Nat) : Rat) = ((2 ^ 24 : Nat) : Rat) - 1 := by
    have := congrArg (fun n : Nat => (n : Rat))
      (show (2 ^ 23 + (2 ^ 23 - 1) : Nat) + 1 = 2 ^ 24 by decide)
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at this
    grind
  rw [show ((126 : Nat) : Int) - 127 - 23 = -((24 : Nat) : Int) by omega, hcast]
  have := two_pow_mul_zpow_neg 24
  grind

private theorem f32One_toRat : f32One.toRat? = some 1 := by simp [Bits.toRat?, f32One_val]
private theorem f32One_nextUp : f32One.nextUpIEEE = f32OneSucc := by decide
private theorem f32One_nextDown : f32One.nextDownIEEE = f32OnePred := by decide
private theorem f32One_mant_even : f32One.mant.toNat % 2 = 0 := by decide

private theorem pos_signExact (rm : Mode) {q : Rat} (hq : 0 < q) :
    SignExact rm q (some false) false := by
  unfold SignExact
  simp [show ¬ (q < 0) by grind, hq]

/-- The upper midpoint of `1.0 : F32` is `1 + 2^(-24)`. -/
theorem f32One_hiMid_eq : ryuHiMid binary32 f32One = 1 + (2 : Rat) ^ (-24 : Int) := by
  have h2 : f32One.nextUpIEEE.toRat? = some (1 + (2 : Rat) ^ (-23 : Int)) := by
    rw [f32One_nextUp]
    simp [Bits.toRat?, f32OneSucc_val]
  simp only [ryuHiMid, f32One_toRat, h2]
  have := two_mul_zpow (-24)
  grind

/-- The lower midpoint of `1.0 : F32` is `1 - 2^(-25)`. -/
theorem f32One_loMid_eq : ryuLoMid binary32 f32One = 1 - (2 : Rat) ^ (-25 : Int) := by
  have h2 : f32One.nextDownIEEE.toRat? = some (1 - (2 : Rat) ^ (-24 : Int)) := by
    rw [f32One_nextDown]
    simp [Bits.toRat?, f32OnePred_val]
  simp only [ryuLoMid, f32One_toRat, h2]
  have := two_mul_zpow (-25)
  grind

/-- Exact decimal representation `(10^24 + 5^24) * 10^(-24)` of `1 + 2^(-24)`. -/
theorem f32One_hiMid_eq_decVal :
    ryuHiMid binary32 f32One = decVal (10 ^ 24 + 5 ^ 24) (-24) := by
  rw [f32One_hiMid_eq]
  unfold decVal
  have h10 : (10 : Rat) ^ (24 : Int) * (10 : Rat) ^ (-24 : Int) = 1 := by
    rw [← Rat.zpow_add (by decide : (10 : Rat) ≠ 0)]
    simp
  have h2 : (2 : Rat) ^ (24 : Int) * (2 : Rat) ^ (-24 : Int) = 1 := by
    rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
    simp
  have hsplit : (10 : Rat) ^ (24 : Int) = (2 : Rat) ^ (24 : Int) * (5 : Rat) ^ (24 : Int) := by
    rw [show (10 : Rat) = ((10 : Nat) : Rat) from rfl, show (2 : Rat) = ((2 : Nat) : Rat) from rfl,
        show (5 : Rat) = ((5 : Nat) : Rat) from rfl,
        show (24 : Int) = ((24 : Nat) : Int) from rfl,
        ← nat_zpow 10, ← nat_zpow 2, ← nat_zpow 5, ← Rat.natCast_mul]
  have hcast : ((10 ^ 24 + 5 ^ 24 : Int) : Rat) =
      (10 : Rat) ^ (24 : Int) + (5 : Rat) ^ (24 : Int) := by
    rw [Rat.intCast_add, Rat.intCast_pow, Rat.intCast_pow,
        show (24 : Int) = ((24 : Nat) : Int) from rfl, Rat.zpow_natCast, Rat.zpow_natCast]
    rfl
  rw [hcast]
  grind

/-- The exact decimal upper midpoint lies in `InRyuInterval` of `1.0 : F32`. -/
theorem f32One_hiMid_inRyuInterval :
    InRyuInterval binary32 f32One (decVal (10 ^ 24 + 5 ^ 24) (-24)) := by
  rw [← f32One_hiMid_eq_decVal]
  unfold InRyuInterval
  simp only [f32One_mant_even, ↓reduceIte, Rat.le_refl, and_true]
  rw [f32One_loMid_eq, f32One_hiMid_eq]
  have := rat_zpow_pos (-24)
  have := rat_zpow_pos (-25)
  grind

/-- Concrete `F32` witness: `(10^24 + 5^24) * 10^(-24)` parses uniquely back to `1.0 : F32`. -/
theorem f32One_midpoint_decimal_roundTrip :
    RNEPortaFloat.ofRat (decVal (10 ^ 24 + 5 ^ 24) (-24)) (· = f32One) :=
  ryu_decimal_roundTrip f32One_val (by decide) (10 ^ 24 + 5 ^ 24) (-24) f32One_hiMid_inRyuInterval

/-- **Necessity of RNE (RUP separation)**: `hiMid = 1 + 2^(-24)` rounds to `1.0` under RNE
but to `1 + 2^(-23) ≠ 1.0` under `RoundsMode binary32 .rup`. -/
theorem f32One_hiMid_rne_vs_rup :
    let q := ryuHiMid binary32 f32One
    InRyuInterval binary32 f32One q ∧ RNEPortaFloat.ofRat q (· = f32One) ∧
    RoundsMode binary32 .rup q (some false) f32OneSucc ∧
    ¬ RoundsMode binary32 .rup q (some false) f32One ∧ f32OneSucc ≠ f32One := by
  dsimp only
  have hIn : InRyuInterval binary32 f32One (ryuHiMid binary32 f32One) :=
    f32One_hiMid_eq_decVal ▸ f32One_hiMid_inRyuInterval
  obtain ⟨sv, hsv, _, hmin⟩ := nextUpIEEE_spec f32One_toRat (one_lt_maxFinite _)
  rw [f32One_nextUp, Bits.toRat?, f32OneSucc_val] at hsv
  cases hsv
  have := f32_two_le_maxFinite
  have := rat_zpow_pos (-24)
  have := two_zpow_neg_lt_one (e := -24) (by omega)
  have := rat_zpow_mono (e1 := -24) (e2 := -23) (by omega)
  refine ⟨hIn, ryu_ofRat_roundTrip f32One_val (by decide) hIn, ?_, ?_, by decide⟩
  · unfold RoundsMode
    rw [f32OneSucc_val, f32One_hiMid_eq]
    exact ⟨pos_signExact .rup (by grind), by dsimp only [OverflowsToInf]; grind, by grind,
      fun y hy _ => hmin y hy (by grind)⟩
  · unfold RoundsMode
    rw [f32One_val, f32One_hiMid_eq]
    rintro ⟨_, _, _, _⟩
    grind

/-- **Necessity of RNE (RDN separation)**: `loMid = 1 - 2^(-25)` rounds to `1.0` under RNE
but to `1 - 2^(-24) ≠ 1.0` under `RoundsMode binary32 .rdn`. -/
theorem f32One_loMid_rne_vs_rdn :
    let q := ryuLoMid binary32 f32One
    InRyuInterval binary32 f32One q ∧ RNEPortaFloat.ofRat q (· = f32One) ∧
    RoundsMode binary32 .rdn q (some false) f32OnePred ∧
    ¬ RoundsMode binary32 .rdn q (some false) f32One ∧ f32OnePred ≠ f32One := by
  dsimp only
  have := f32_two_le_maxFinite
  have := rat_zpow_pos (-24)
  have := rat_zpow_pos (-25)
  have := two_zpow_neg_lt_one (e := -25) (by omega)
  have := rat_zpow_mono (e1 := -25) (e2 := -24) (by omega)
  have hIn : InRyuInterval binary32 f32One (ryuLoMid binary32 f32One) := by
    unfold InRyuInterval
    simp only [f32One_mant_even, ↓reduceIte]
    exact ⟨Rat.le_refl, by rw [f32One_loMid_eq, f32One_hiMid_eq]; grind⟩
  obtain ⟨pv, hpv, _, hmax⟩ :=
    nextDownIEEE_spec f32One_toRat (by have := one_lt_maxFinite binary32; grind)
  rw [f32One_nextDown, Bits.toRat?, f32OnePred_val] at hpv
  cases hpv
  refine ⟨hIn, ryu_ofRat_roundTrip f32One_val (by decide) hIn, ?_, ?_, by decide⟩
  · unfold RoundsMode
    rw [f32OnePred_val, f32One_loMid_eq]
    exact ⟨pos_signExact .rdn (by grind), by dsimp only [OverflowsToInf]; grind, by grind,
      fun y hy _ => hmax y hy (by grind)⟩
  · unfold RoundsMode
    rw [f32One_val, f32One_loMid_eq]
    rintro ⟨_, _, _, _⟩
    grind

end RyuRoundTrip

end
