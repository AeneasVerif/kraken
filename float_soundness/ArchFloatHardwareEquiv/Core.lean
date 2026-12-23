/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.SpecEval
public import Soundness.Bridge
public import Soundness.Flush
public import IEEEFloat.Theory.Characterisation
public import IEEEFloat.Theory.Tininess
public import IEEEFloat.Theory.SqrtNoTie
public import IEEEFloat.Theory.ToInt
public import X86Float.Env
public import AArch64Float.Policy

@[expose] public section

/-!
# ArchFloatHardwareEquiv.Core

Bit-for-bit functional equalities between `ArchFloatCore`/`SpecEval` and `lean-hardware-float`.
-/

namespace ArchFloatHardwareEquiv

open IEEEFloat IEEEFloat.Format IEEEFloat.RatPow IEEEFloat.Grid
open NondetFloatCore ArchFloatCore SpecEval Soundness.Bridge

private theorem rmul_lt {a b c : Rat} (hc : 0 < c) : a * c < b * c ↔ a < b :=
  ⟨fun h => by
    false_or_by_contra; rename_i hle; have :=
      Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.mp hle) (Rat.le_of_lt hc); grind,
   fun h => Rat.mul_lt_mul_of_pos_right h hc⟩

private theorem rmul_le {a b c : Rat} (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b := by
  rw [← Rat.not_lt, ← Rat.not_lt, rmul_lt hc]

private theorem rdiv_lt {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  rw [← rmul_lt hc, Rat.div_mul_cancel (by grind)]

private theorem rdiv_le {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  rw [← rmul_le hc, Rat.div_mul_cancel (by grind)]

private theorem rle_div {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← rmul_le hc, Rat.div_mul_cancel (by grind)]

private theorem rdiv_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Rat.not_le.mp fun h => by have := (rdiv_le hb).mp h; grind

private theorem le_nat_sqrt {a b : Nat} (h : a * a ≤ b) : a ≤ Nat.sqrt b := by
  false_or_by_contra; rename_i hlt
  have hge : Nat.sqrt b + 1 ≤ a := by lia
  have := Nat.mul_le_mul hge hge; have := Nat.lt_succ_sqrt b; lia

private theorem sq_le {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h ha) (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans
      ha h))

private theorem sq_lt {a b : Rat} (ha : 0 ≤ a) (h : a < b) : a * a < b * b :=
  Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) ha)
      (Rat.mul_lt_mul_of_pos_right h (by grind))

private theorem pml {a b : Nat} {q : Int} (h : 2 ^ b ≤ a) : (2 : Rat) ^ (q + b) ≤ (a : Rat) * (2 :
    Rat) ^ q := by
  rw [show q + (b : Int) = b + q by lia, two_zpow_add, two_zpow_natCast]
  exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Rat.le_of_lt (two_zpow_pos _))

private theorem pmu {a b : Nat} {q : Int} (h : a ≤ 2 ^ b) : (a : Rat) * (2 : Rat) ^ q ≤ (2 : Rat) ^
    (q + b) := by
  rw [show q + (b : Int) = b + q by lia, two_zpow_add, two_zpow_natCast]
  exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Rat.le_of_lt (two_zpow_pos _))

private theorem pmlt {a b : Nat} {q : Int} (h : a < 2 ^ b) : (a : Rat) * (2 : Rat) ^ q < (2 : Rat)
    ^ (q + b) := by
  rw [show q + (b : Int) = b + q by lia, two_zpow_add, two_zpow_natCast]
  exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_zpow_pos _)

private theorem bif_fst_uf {α : Type} (b : Bool) (p : α × Flags) :
    (bif b then (p.1, { p.2 with underflow := true }) else p).1 = p.1 := by cases b <;> rfl

/-- Translate `IEEEFloat.RoundingMode` to `ArchFloatCore.Mode`. -/
def toMode : RoundingMode → Mode
  | .nearestEven => .rne | .nearestAway => .rna | .up => .rup
  | .down => .rdn | .towardZero => .rtz | .odd => .rto

/-- Inverse translation from `ArchFloatCore.Mode` to `IEEEFloat.RoundingMode`. -/
def ofMode : Mode → RoundingMode
  | .rne => .nearestEven | .rna => .nearestAway | .rup => .up
  | .rdn => .down | .rtz => .towardZero | .rto => .odd

@[simp] theorem ofMode_toMode (rm : RoundingMode) : ofMode (toMode rm) = rm := by cases rm <;> rfl
@[simp] theorem toMode_ofMode (rm : Mode) : toMode (ofMode rm) = rm := by cases rm <;> rfl
theorem toMode_injective : Function.Injective toMode := fun _ _ h => by
  have := congrArg ofMode h; simpa using this
theorem toMode_eq_rdn_iff (rm : RoundingMode) : (toMode rm == .rdn) = (rm == .down) := by
  cases rm <;> rfl

section CoreRounding

variable {f : IEEEFloat.Format} [hf : f.IsWF]

theorem toCore_halfMaxUlp : halfMaxUlp f.toCore = (2 : Rat) ^ (f.maxQuantumExp - 1) := by
  unfold halfMaxUlp maxQuantumExp; rw [toCore_emax]; rfl

theorem toCore_overflowThreshold :
    maxFinite f.toCore + halfMaxUlp f.toCore = f.overflowThreshold := by
  rw [toCore_maxFinite, toCore_halfMaxUlp]; rfl

theorem toCore_halfTinyBound :
    halfTinyBound f.toCore = (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 2) := by
  unfold halfTinyBound; rw [toCore_minNormal, toCore_minExponent]; rfl

theorem mant_toNat_eq_frac (a : IEEEFloat.Bits f) : (ofIEEE a).mant.toNat = a.frac := by
  simp [NondetFloatCore.Bits.mant, Core.toNat_unpackMantissa]

theorem mant_toNat_mod2_encode {v : Value f} (hv : v.Valid) (s : Bool) (be m : Nat) (hvf : v =
    .finite s be m) :
    (ofIEEE (encode v)).mant.toNat % 2 = v.sig % 2 := by
  subst hvf
  have hd : decodeFields (encode (Value.finite s be m : Value f)) = .finite s be m := by
    rw [← decode_eq_decodeFields]; exact decode_encode hv
  have hfrac : (encode (Value.finite s be m : Value f)).frac = m := by
    unfold decodeFields at hd; split at hd
    · split at hd <;> cases hd
    · exact (Value.finite.inj hd).2.2
  rw [mant_toNat_eq_frac, hfrac]; dsimp only [Value.sig]; split
  · rfl
  · have := hf.wf.2
    have hfb : f.fracBits = f.fracBits - 1 + 1 := by unfold fracBits; lia
    rw [hfb, Nat.pow_succ]; lia

private theorem mant_mod2_toRat? {v : Value f} (hv : v.Valid) {r : Rat} (ht : v.toRat? = some r) :
    (ofIEEE (encode v)).mant.toNat % 2 = v.sig % 2 := by
  cases v with
  | nan _ _ | inf _ => simp [Value.toRat?] at ht
  | finite s be m => exact mant_toNat_mod2_encode hv s be m rfl

theorem zero_val_eq (s : Bool) : (ofIEEE (Spec.zero f s)).val = .fin s 0 :=
  zero_toCore (f := f) s ▸ bits_val_zero f.toCore s

private theorem signExact_ne (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) (zs : Option Bool) :
    SignExact (toMode rm) q zs (decide (q < 0)) := by
  unfold SignExact; by_cases h : q < 0 <;> simp [h] <;> grind

private theorem ov_iff (rm : RoundingMode) (q : Rat) :
    OverflowsToInf f.toCore (toMode rm) q ↔ match rm with
      | .nearestEven | .nearestAway => f.overflowThreshold ≤ q.abs
      | .up => f.maxFiniteRat < q | .down => q < -f.maxFiniteRat | .towardZero | .odd => False := by
  cases rm <;> simp [OverflowsToInf, toMode, toCore_maxFinite, toCore_halfMaxUlp, overflowThreshold]

private theorem enc_val {v : Value f} (hv : v.Valid) {r : Rat} (ht : v.toRat? = some r) :
    (ofIEEE (encode v)).val = .fin v.sign r := by
  have h1 : (ofIEEE (encode v)).toRat? = some r := by
    rw [toRat?_toCore]; unfold IEEEFloat.Bits.toRat?; rw [decode_encode hv, ht]
  have h := SpecEval.bits_toRat?_eq_some_iff.mp h1
  rwa [sign_toCore, ← Ref.decode_sign, decode_encode hv] at h

private theorem enc_inf (s : Bool) : (ofIEEE (encode (Value.inf s : Value f))).val = .inf s :=
  val_inf (decode_encode (v := Value.inf s) trivial)

theorem roundBits_roundsMode (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) (zs : Option Bool) :
    RoundsMode f.toCore (toMode rm) q zs (ofIEEE (roundBits f rm q).1) := by
  change RoundsMode f.toCore (toMode rm) q zs (ofIEEE (encode (round f rm q).1))
  have hv := round_valid hf.wf rm q
  have hse := signExact_ne rm hq zs
  have hfin := fun {rv} (htr : (round f rm q).1.toRat? = some rv) =>
      round_sign hf.wf rm hq ▸ enc_val hv htr
  cases rm with
  | nearestEven =>
    have S := round_nearestEven_spec hf.wf
    by_cases hov : f.overflowThreshold ≤ q.abs
    · unfold RoundsMode; rw [S.overflow q hov, enc_inf];
        exact ⟨hse, (ov_iff .nearestEven q).mpr hov⟩
    · obtain ⟨rv, htr, hn, he⟩ := S.finite q (Rat.not_le.mp hov)
      unfold RoundsMode; rw [hfin htr]
      refine ⟨hse, by rw [ov_iff]; exact hov, fun y yv hy => ?_⟩
      have hyr := (representable_toCore yv).mp ⟨y, hy⟩
      exact ⟨hn.2 yv hyr, fun hd hne => by
        rw [mant_mod2_toRat? hv htr]; exact he yv ⟨hyr, fun z hz => hd ▸ hn.2 z hz⟩ hne.symm⟩
  | nearestAway =>
    have S := round_nearestAway_spec hf.wf
    by_cases hov : f.overflowThreshold ≤ q.abs
    · unfold RoundsMode; rw [S.overflow q hov, enc_inf];
        exact ⟨hse, (ov_iff .nearestAway q).mpr hov⟩
    · obtain ⟨rv, htr, hn, ha⟩ := S.finite q (Rat.not_le.mp hov)
      unfold RoundsMode; rw [hfin htr]
      refine ⟨hse, by rw [ov_iff]; exact hov, fun y yv hy => ?_⟩
      have hyr := (representable_toCore yv).mp ⟨y, hy⟩
      exact ⟨hn.2 yv hyr, fun hd _ => ha yv ⟨hyr, fun z hz => hd ▸ hn.2 z hz⟩⟩
  | up =>
    have S := round_up_spec hf.wf
    by_cases hov : f.maxFiniteRat < q
    · have := maxFiniteRat_pos hf.wf; unfold RoundsMode; rw [S.overflow q hov, enc_inf]
      exact ⟨by rwa [show decide (q < 0) = false by simp; grind] at hse, (ov_iff .up q).mpr hov⟩
    · obtain ⟨rv, htr, hu⟩ := S.finite q (Rat.not_lt.mp hov)
      unfold RoundsMode; rw [hfin htr]
      exact ⟨hse, by rw [ov_iff]; exact hov, hu.2.1, fun y hy =>
          hu.2.2 y ((representable_toCore y).mp hy)⟩
  | down =>
    have S := round_down_spec hf.wf
    by_cases hov : q < -f.maxFiniteRat
    · have := maxFiniteRat_pos hf.wf; unfold RoundsMode; rw [S.overflow q hov, enc_inf]
      exact ⟨by rwa [show decide (q < 0) = true by simp; grind] at hse, (ov_iff .down q).mpr hov⟩
    · obtain ⟨rv, htr, hd⟩ := S.finite q (Rat.not_lt.mp hov)
      unfold RoundsMode; rw [hfin htr]
      exact ⟨hse, by rw [ov_iff]; exact hov, hd.2.1, fun y hy =>
          hd.2.2 y ((representable_toCore y).mp hy)⟩
  | towardZero =>
    obtain ⟨rv, htr, hpos, hneg⟩ := (round_towardZero_spec hf.wf).finite q
    unfold RoundsMode; rw [hfin htr]
    rcases rat_lt_or_le 0 q with hp | hn
    · have hle := Rat.le_of_lt hp; have hd := hpos hle
      have h0 : 0 ≤ rv := hd.2.2 0 (representable_zero hf.wf) hle
      have habs : rv.abs ≤ q.abs := by
        rw [Rat.abs_of_nonneg h0, Rat.abs_of_nonneg hle]; exact hd.2.1
      refine ⟨hse, by simp [OverflowsToInf, toMode], habs, fun y hy ha => ?_⟩
      rw [Rat.abs_of_nonneg h0]; rw [Rat.abs_of_nonneg hle] at ha
      exact hd.2.2 y.abs ((representable_abs hf.wf).mpr ((representable_toCore y).mp hy)) ha
    · have hu := hneg hn; have h0 : rv ≤ 0 := hu.2.2 0 (representable_zero hf.wf) hn; have := hu.2.1
      have habs : rv.abs ≤ q.abs := by rw [Rat.abs_of_nonpos h0, Rat.abs_of_nonpos hn]; grind
      refine ⟨hse, by simp [OverflowsToInf, toMode], habs, fun y hy ha => ?_⟩
      rw [Rat.abs_of_nonpos h0]; rw [Rat.abs_of_nonpos hn] at ha
      have := hu.2.2 (-y.abs) (representable_neg.mpr ((representable_abs hf.wf).mpr
          ((representable_toCore y).mp hy))) (by grind)
      grind
  | odd =>
    obtain ⟨rv, htr, hreq, hnr⟩ := (round_odd_spec hf.wf).finite q
    unfold RoundsMode; rw [hfin htr]
    refine ⟨hse, by simp [OverflowsToInf, toMode], ?_, fun h => by
      rw [mant_mod2_toRat? hv htr]; exact (hnr fun hr => h ((representable_toCore q).mpr hr)).2⟩
    by_cases hrep : IEEEFloat.Representable f q
    · rw [hreq hrep]; exact fun _ _ => ⟨id, id⟩
    · intro y hy; have hyr := (representable_toCore y).mp hy
      rcases (hnr hrep).1 with hd | hu
      · exact ⟨hd.2.2 y hyr, Rat.le_trans hd.2.1⟩
      · exact ⟨(Rat.le_trans · hu.2.1), hu.2.2 y hyr⟩

theorem roundBits_eq_roundsModeEval (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) (zs : Option Bool) :
    ofIEEE (roundBits f rm q).1 = roundsModeEval f.toCore (toMode rm) q zs :=
  (roundsMode_iff_eq f.toCore (toMode rm) q zs _).mp (roundBits_roundsMode rm hq zs)

theorem roundBitsWith_eq_roundsModeEval (t : Tininess) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (zs : Option Bool) :
    ofIEEE (roundBitsWith t f rm q).1 = roundsModeEval f.toCore (toMode rm) q zs :=
  roundBitsWith_eq t f rm q ▸ roundBits_eq_roundsModeEval rm hq zs

theorem zero_eq_roundsModeEval (rm : RoundingMode) (zs : Option Bool) :
    ofIEEE (Spec.zero f (zeroSign (toMode rm) zs)) = roundsModeEval f.toCore (toMode rm) 0 zs := by
  apply (roundsMode_iff_eq f.toCore (toMode rm) 0 zs _).mp
  unfold RoundsMode; rw [zero_val_eq]
  refine ⟨by simp [SignExact], ?_, ?_⟩
  · cases rm <;> simp [OverflowsToInf, toMode, toCore_maxFinite, toCore_halfMaxUlp] <;>
      (have := maxFiniteRat_pos hf.wf; have := two_zpow_pos (f.maxQuantumExp - 1); grind)
  · cases rm with
    | nearestEven | nearestAway =>
      intro _ _ _; have h0 : (0 - 0 : Rat).abs = 0 := by unfold Rat.abs; split <;> grind
      refine ⟨by rw [h0]; exact Rat.abs_nonneg, fun hd hne => absurd ?_ hne⟩
      rw [h0] at hd; unfold Rat.abs at hd; split at hd <;> grind
    | up | down => exact ⟨Rat.le_refl, fun _ _ h => h⟩
    | towardZero => exact ⟨Rat.le_refl, fun _ _ _ => by grind⟩
    | odd => exact ⟨fun _ _ => ⟨id, id⟩, fun h =>
        absurd ((representable_toCore 0).mpr (representable_zero hf.wf)) h⟩

private theorem tiny_bounds :
    (2 : Rat) ^ (f.emin - 1) < (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 1) ∧
    (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 1) < (2 : Rat) ^ f.emin - (2 : Rat) ^
        (f.emin - f.fracBits - 2) ∧
    (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 2) < (2 : Rat) ^ f.emin := by
  have hfb : 1 ≤ f.fracBits := by unfold fracBits; have := hf.wf.2; lia
  have h1 : (2 : Rat) ^ f.emin = 2 * (2 : Rat) ^ (f.emin - 1) := by
    have : (2 : Rat) ^ f.emin = (2 : Rat) ^ (1 : Int) * (2 : Rat) ^ (f.emin - 1) := by
      rw [← two_zpow_add]; congr 1; lia
    rwa [show (2 : Rat) ^ (1 : Int) = 2 by decide] at this
  have := two_zpow_le (a := f.emin - f.fracBits - 1) (b := f.emin - 2) (by lia)
  have := two_zpow_lt (a := f.emin - 2) (b := f.emin - 1) (by lia)
  have := two_zpow_lt (a := f.emin - f.fracBits - 2) (b := f.emin - f.fracBits - 1) (by lia)
  have := two_zpow_pos (f.emin - f.fracBits - 2); grind

private theorem tiny_crit {Qu : Int} (hQu : Qu = f.emin - f.fracBits - 1) :
    (2 : Rat) ^ f.emin = ((2 ^ f.p : Nat) : Rat) * (2 : Rat) ^ Qu ∧
    ((2 ^ f.p - 1 : Nat) : Rat) = ((2 ^ f.p : Nat) : Rat) - 1 ∧
    (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 1) = ((2 ^ f.p - 1 : Nat) : Rat) * (2 :
        Rat) ^ Qu ∧
    (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 2) = (((2 ^ f.p - 1 : Nat) : Rat) + 1 /
        2) * (2 : Rat) ^ Qu := by
  have h2emin : (2 : Rat) ^ f.emin = ((2 ^ f.p : Nat) : Rat) * (2 : Rat) ^ Qu := by
    rw [← two_zpow_natCast, ← two_zpow_add]; congr 1; have := fracBits_add_one hf.wf; lia
  have h2p1 : ((2 ^ f.p - 1 : Nat) : Rat) = ((2 ^ f.p : Nat) : Rat) - 1 := by
    have : ((2 ^ f.p - 1 + 1 : Nat) : Rat) = ((2 ^ f.p - 1 : Nat) : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at this; grind
  have hq2 : (2 : Rat) ^ (f.emin - f.fracBits - 2) = (1 / 2) * (2 : Rat) ^ Qu := by
    have : (2 : Rat) ^ Qu = (2 : Rat) ^ (1 : Int) * (2 : Rat) ^ (f.emin - f.fracBits - 2) := by
      rw [← two_zpow_add]; congr 1; lia
    rw [show (2 : Rat) ^ (1 : Int) = 2 by decide] at this; grind
  exact ⟨h2emin, h2p1, by rw [h2emin, ← hQu, h2p1]; grind, by rw [h2emin, hq2, h2p1]; grind⟩

private theorem sc_sq {x : Rat} (hx : 0 < x) (Q : Int) :
    let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat
    ((m : Rat) * (2 : Rat) ^ Q) * ((m : Rat) * (2 : Rat) ^ Q) ≤ x ∧
    x < (((m : Rat) + 1) * (2 : Rat) ^ Q) * (((m : Rat) + 1) * (2 : Rat) ^ Q) := by
  dsimp only; let y := x / (2 : Rat) ^ (2 * Q); let m := Nat.sqrt y.floor.toNat
  have h2Qp := two_zpow_pos (2 * Q)
  have hfl : 0 ≤ y.floor := Rat.le_floor_iff.mpr (by simpa using Rat.le_of_lt (rdiv_pos hx h2Qp))
  have h2Q : (2 : Rat) ^ (2 * Q) = (2 : Rat) ^ Q * (2 : Rat) ^ Q := by
    rw [← two_zpow_add]; congr 1; lia
  have hle : ((m * m : Nat) : Rat) ≤ y := by
    have h1 : ((m * m : Nat) : Rat) ≤ (y.floor.toNat : Rat) := by exact_mod_cast Nat.sqrt_le _
    exact Rat.le_trans h1
        (by rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hfl]; exact Rat.floor_le _)
  have hlt : y < (((m + 1) * (m + 1) : Nat) : Rat) := by
    have := Nat.lt_succ_sqrt y.floor.toNat
    have : y < (y.floor : Rat) + 1 := by simpa [Rat.intCast_add] using Rat.lt_floor_add_one y
    have : (y.floor : Rat) + 1 ≤ (((m + 1) * (m + 1) : Nat) : Rat) := by
      exact_mod_cast (by lia : y.floor + 1 ≤ (((m + 1) * (m + 1) : Nat) : Int))
    grind
  constructor
  · have := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt h2Qp)
    rw [Rat.div_mul_cancel (two_zpow_ne_zero _), h2Q, Rat.natCast_mul] at this; grind
  · have := Rat.mul_lt_mul_of_pos_right hlt h2Qp
    rw [Rat.div_mul_cancel (two_zpow_ne_zero _), h2Q, Rat.natCast_mul, Rat.natCast_add] at this
    grind

omit hf in
private theorem sc_m_ge {x : Rat} (hx : 0 < x) {Q : Int} (hQ : Q = Int.fdiv (floorLog2 x) 2 -
    f.fracBits) :
    2 ^ f.fracBits ≤ Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat := by
  have h1 : (((2 ^ f.fracBits * 2 ^ f.fracBits) : Nat) : Rat) ≤ x / (2 : Rat) ^ (2 * Q) := by
    rw [rle_div (two_zpow_pos _), Rat.natCast_mul, ← two_zpow_natCast, ← two_zpow_add,
        ← two_zpow_add,
      show (f.fracBits : Int) + f.fracBits + 2 * Q = 2 * Int.fdiv (floorLog2 x) 2 by lia]
    exact (Spec.sqrtNoTie_E_bounds hx).1
  have := Rat.le_floor_iff.mpr (by
    simpa using h1 : (((2 ^ f.fracBits * 2 ^ f.fracBits : Nat) : Int) : Rat) ≤ _)
  exact le_nat_sqrt (by lia)

omit hf in
private theorem sc_m_lt {x : Rat} (hx : 0 < x) {Q : Int} (hQ : Int.fdiv (floorLog2 x) 2 + 1 ≤
    (f.p : Int) + Q) :
    Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat < 2 ^ f.p := by
  have h2 : (Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat : Rat) * (2 : Rat) ^ Q < ((2 ^ f.p :
      Nat) : Rat) * (2 : Rat) ^ Q :=
    Std.lt_of_lt_of_le (Spec.sqrt_nearest_lo_lt hx Q)
        (by rw [← two_zpow_natCast, ← two_zpow_add]; exact two_zpow_le hQ)
  exact_mod_cast (rmul_lt (two_zpow_pos Q)).mp h2

private theorem sc_rep {x : Rat} (hx : 0 < x) (hx_le : x ≤ f.maxFiniteRat) :
    let Q := f.quantumExp (Int.fdiv (floorLog2 x) 2)
    let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat
    m < 2 ^ f.p ∧ ((m : Rat) + 1) * (2 : Rat) ^ Q ≤ f.maxFiniteRat ∧
    IEEEFloat.Representable f ((m : Rat) * (2 : Rat) ^ Q) ∧
    IEEEFloat.Representable f (((m : Rat) + 1) * (2 : Rat) ^ Q) := by
  dsimp only; let E := Int.fdiv (floorLog2 x) 2; let Q := f.quantumExp E
  let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat
  have hQp := two_zpow_pos Q; have hQ_min := minQuantumExp_le (f := f) E; have hfp :=
      fracBits_add_one hf.wf
  have hm_lt : m < 2 ^ f.p := sc_m_lt hx (by unfold Q quantumExp; lia)
  have hhi_le : ((m : Rat) + 1) * (2 : Rat) ^ Q ≤ f.maxFiniteRat := by
    have := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt (Spec.sqrtNoTie_E_bounds hx).1
        (Std.lt_of_le_of_lt hx_le (maxFiniteRat_lt hf.wf)))
    have := emin_le_emax hf.wf
    have hQp_le : Q + f.p ≤ f.emax := by
      unfold Q quantumExp IEEEFloat.Format.emin IEEEFloat.Format.emax at *; lia
    have h1 : ((m + 1 : Nat) : Rat) * (2 : Rat) ^ Q ≤ (2 : Rat) ^ (Q + f.p) := pmu (by lia)
    exact Rat.le_trans (by simpa [Rat.natCast_add] using h1) (Rat.le_trans (two_zpow_le hQp_le)
        (pow_emax_le_maxFiniteRat hf.wf))
  have hhc : ((m : Rat) + 1) * (2 : Rat) ^ Q = ((m + 1 : Nat) : Rat) * (2 : Rat) ^ Q := by
    simp [Rat.natCast_add]
  exact ⟨hm_lt, hhi_le,
    representable_of_onGrid_nonneg hf.wf (onGrid_natMul hf.wf (Nat.le_of_lt hm_lt) hQ_min)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hQp))
      (Rat.le_trans ((rmul_le hQp).mpr (by grind)) hhi_le),
    (by rw [hhc]
        exact representable_of_onGrid_nonneg hf.wf (onGrid_natMul hf.wf (by lia) hQ_min)
          (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hQp)) (hhc ▸ hhi_le))⟩

omit hf in
private theorem pos_props {a : IEEEFloat.Bits f} (hpos : 0 < (decode a).rat) :
    a.isFinite = true ∧ a.sign = false ∧ a.isZero = false ∧
    IEEEFloat.Representable f (decode a).rat ∧
        (2 : Rat) ^ (f.emin - f.fracBits) ≤ (decode a).rat := by
  cases hd : decode a with
  | nan _ _ | inf _ => simp [hd, Value.rat, Value.toRat?] at hpos
  | finite s be m =>
    cases s with
    | true => have : (Value.finite true be m : Value f).rat ≤ 0 :=
        Spec.rat_nonpos_of_sign_true rfl; rw [hd] at hpos; grind
    | false =>
      have hs : 1 ≤ (Value.finite false be m : Value f).sig := by
        false_or_by_contra; rename_i h0
        have h0' : (Value.finite false be m : Value f).sig = 0 := by lia
        rw [hd] at hpos; simp [Value.rat, Value.toRat?_finite, h0'] at hpos
      have hsg : a.sign = false := by rw [← Ref.decode_sign, hd]; rfl
      refine ⟨by simp [IEEEFloat.Bits.isFinite, hd, Value.isFinite], hsg, ?_,
        ⟨decode a, decode_valid a, by simp [hd, Value.rat, Value.toRat?_finite]⟩, ?_⟩
      · unfold IEEEFloat.Bits.isZero; rw [hd]; unfold Value.isZero Value.cls
        by_cases hbe : be = 0 <;> simp [hbe, Value.sig] at hs ⊢; lia
      · simp only [Value.rat, Value.toRat?_finite, Option.getD_some, Value.signRat,
          Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
        have hq : f.emin - f.fracBits ≤ (Value.finite false be m : Value f).qexp := by
          unfold Value.qexp IEEEFloat.Format.emin; lia
        simpa using Rat.le_trans ((rmul_le (two_zpow_pos _)).mpr
            (by exact_mod_cast hs : (1 : Rat) ≤ _))
          (Rat.mul_le_mul_of_nonneg_left (two_zpow_le hq) Rat.natCast_nonneg)

private theorem abs_ite (q : Rat) : (if q < 0 then -q else q) = q.abs := by
  unfold Rat.abs; split <;> grind
private theorem abs_dite (q : Rat) : (if decide (q < 0) = true then -q else q) = q.abs := by
  simp only [decide_eq_true_eq]; exact abs_ite q

theorem isTinyBefore_eq (q : Rat) :
    ArchFloatCore.isTinyBefore f.toCore q = (decide (q ≠ 0) && IEEEFloat.isTinyBefore f q) := by
  unfold ArchFloatCore.isTinyBefore IEEEFloat.isTinyBefore; rw [toCore_minNormal, abs_ite]
  by_cases hq : q = 0
  · subst hq; simp
  · simp [hq, abs_pos_of_ne hq]

theorem isTinyBefore_eq_of_ne {q : Rat} (hq : q ≠ 0) :
    ArchFloatCore.isTinyBefore f.toCore q = IEEEFloat.isTinyBefore f q := by
      rw [isTinyBefore_eq]; simp [hq]

theorem isTinyAfter_eq_of_ne (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    isTinyAfter f.toCore (toMode rm) q = isTiny f rm q := by
  have ha := abs_pos_of_ne hq; let neg := decide (q < 0)
  let E := floorLog2 q.abs; let Qu := E - (f.fracBits : Int); let y := q.abs / (2 : Rat) ^ Qu
  have hE := floorLog2_spec ha; have hQp := two_zpow_pos Qu
  have ⟨_, _, _⟩ := tiny_bounds (f := f)
  unfold isTinyAfter isTiny
  simp only [ha, decide_true, Bool.true_and, abs_dite, toCore_minNormal, toCore_afterTinyBound,
      toCore_halfTinyBound]
  by_cases hE_ge : f.emin ≤ E
  · have : (2 : Rat) ^ f.emin ≤ q.abs := Rat.le_trans (two_zpow_le hE_ge) hE.1
    have hsc : ((2 ^ f.fracBits : Nat) : Rat) ≤ y := by
      rw [rle_div hQp, ← two_zpow_natCast, ← two_zpow_add,
          show (f.fracBits : Int) + Qu = E by unfold Qu; lia]; exact hE.1
    have := Rat.le_floor_iff.mpr (by simpa using hsc : ((2 ^ f.fracBits : Int) : Rat) ≤ _)
    have hmu : 2 ^ f.fracBits ≤ roundToInt rm neg y := by have := roundToInt_cases rm neg y; lia
    have : (2 : Rat) ^ f.emin ≤ (roundToInt rm neg y : Rat) * (2 : Rat) ^ Qu :=
      Rat.le_trans (two_zpow_le (by unfold Qu; lia)) (pml hmu)
    rw [Bool.eq_iff_iff]; cases rm <;> simp only [toMode] <;> try split
    all_goals (simp only [decide_eq_true_iff]; exact ⟨fun _ => by grind, fun _ => by grind⟩)
  · by_cases hE_le : E ≤ f.emin - 2
    · have : q.abs < (2 : Rat) ^ (f.emin - 1) := Std.lt_of_lt_of_le hE.2 (two_zpow_le (by lia))
      have hsc : y < ((2 ^ f.p : Nat) : Rat) := by
        rw [rdiv_lt hQp, ← two_zpow_natCast, ← two_zpow_add,
            show (f.p : Int) + Qu = E + 1 by unfold Qu fracBits; have := hf.wf.2; lia]
        exact hE.2
      have ht_nn : 0 ≤ y.floor := Rat.le_floor_iff.mpr
          (by simpa using Rat.le_of_lt (rdiv_pos ha hQp))
      have := Rat.floor_lt_iff.mpr (by simpa using hsc : _ < ((2 ^ f.p : Int) : Rat))
      have hmu : roundToInt rm neg y ≤ 2 ^ f.p := by have := roundToInt_cases rm neg y; lia
      have hrhs : (roundToInt rm neg y : Rat) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin :=
        Std.lt_of_le_of_lt (pmu hmu) (two_zpow_lt (by unfold Qu fracBits; have := hf.wf.2; lia))
      rw [decide_eq_true hrhs]; cases rm <;> simp only [toMode] <;> try split
      all_goals exact decide_eq_true (by grind)
    · have ⟨h2emin, _, haft, hhlf⟩ := tiny_crit (f :=
        f) (show Qu = f.emin - f.fracBits - 1 by unfold Qu; lia)
      have hamin : q.abs < (2 : Rat) ^ f.emin := by
        have := hE.2; rwa [show E + 1 = f.emin by lia] at this
      let t := y.floor.toNat
      have hdiv : y < ((2 ^ f.p : Nat) : Rat) := by rw [rdiv_lt hQp, ← h2emin]; exact hamin
      have ht_nn : 0 ≤ y.floor := Rat.le_floor_iff.mpr
          (by simpa using Rat.le_of_lt (rdiv_pos ha hQp))
      have htc : (t : Rat) = (y.floor : Rat) := by
        rw [← Rat.intCast_natCast, Int.toNat_of_nonneg ht_nn]
      have htle : (t : Rat) ≤ y := htc ▸ Rat.floor_le y
      have hys : y < (t : Rat) + 1 := by
        rw [htc]; simpa [Rat.intCast_add] using Rat.lt_floor_add_one y
      have ht_lt : t < 2 ^ f.p := by
        have := Rat.floor_lt_iff.mpr (by simpa using hdiv : _ < ((2 ^ f.p : Int) : Rat)); lia
      have hrhs : (roundToInt rm neg y : Rat) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin ↔
          roundToInt rm neg y < 2 ^ f.p := by
        rw [h2emin, rmul_lt hQp]; exact_mod_cast Iff.rfl
      by_cases htop : t = 2 ^ f.p - 1
      · have hodd := two_pow_sub_one_odd hf.wf
        let r := y - ((2 ^ f.p - 1 : Nat) : Rat)
        have hla : q.abs ≤ (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 1) ↔ r = 0 := by
          rw [haft, ← rdiv_le hQp]; change y ≤ _ ↔ _; rw [htop] at htle; grind
        have hlh : q.abs < (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 2) ↔
            r < 1 / 2 := by
          rw [hhlf, ← rdiv_lt hQp]; change y < _ ↔ _; grind
        rw [Bool.eq_iff_iff, decide_eq_true_iff, hrhs]; unfold roundToInt; dsimp only
        have htop' : y.floor.toNat = 2 ^ f.p - 1 := htop
        cases rm with
        | nearestEven =>
          simp only [toMode, decide_eq_true_iff, hlh, htop', hodd];
              change r < 1 / 2 ↔ (if r < 1 / 2 then _ else if 1 / 2 < r then _ else _) < _
          by_cases h1 : r < 1 / 2
          · simp [h1]; lia
          · by_cases h2 : 1 / 2 < r <;> simp [h1, h2] <;> lia
        | nearestAway =>
          simp only [toMode, decide_eq_true_iff, hlh, htop'];
              change r < 1 / 2 ↔ (if r < 1 / 2 then _ else _) < _
          by_cases h1 : r < 1 / 2 <;> simp [h1] <;> lia
        | towardZero => simp only [toMode]; exact ⟨fun _ => ht_lt, fun _ => hamin⟩
        | odd =>
          simp only [toMode, htop', hodd, decide_true, Bool.or_true, ↓reduceIte]
          exact ⟨fun _ => by lia, fun _ => hamin⟩
        | up =>
          simp only [toMode]; by_cases hqp : 0 < q
          · simp only [hqp, ↓reduceIte, decide_eq_true_iff, hla,
              show neg = false from decide_eq_false (by grind), Bool.or_false, htop']
            change r = 0 ↔ (if r = 0 then _ else _) < _; by_cases h0 : r = 0 <;> simp [h0] <;> lia
          · simp only [hqp, ↓reduceIte, show neg = true from decide_eq_true
              (by grind), Bool.or_true]
            exact ⟨fun _ => ht_lt, fun _ => hamin⟩
        | down =>
          simp only [toMode]; by_cases hqn : q < 0
          · simp only [hqn, ↓reduceIte, decide_eq_true_iff, hla,
              show neg = true from decide_eq_true hqn, Bool.not_true, Bool.or_false, htop']
            change r = 0 ↔ (if r = 0 then _ else _) < _; by_cases h0 : r = 0 <;> simp [h0] <;> lia
          · simp only [hqn, ↓reduceIte, show neg = false from decide_eq_false hqn, Bool.not_false,
              Bool.or_true]
            exact ⟨fun _ => ht_lt, fun _ => hamin⟩
      · have : q.abs < (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 1) := by
          rw [haft, ← rdiv_lt hQp]
          have : (t : Rat) + 1 ≤ ((2 ^ f.p - 1 : Nat) : Rat) := by
            exact_mod_cast (by lia : t + 1 ≤ 2 ^ f.p - 1)
          change y < _; grind
        have hmu : roundToInt rm neg y < 2 ^ f.p := by
          have := roundToInt_cases rm neg y; change _ = t ∨ _ = t + 1 at this; lia
        rw [decide_eq_true (hrhs.mpr hmu)]; cases rm <;> simp only [toMode] <;> try split
        all_goals exact decide_eq_true (by grind)

theorem isTinyAfter_eq (rm : RoundingMode) (q : Rat) :
    isTinyAfter f.toCore (toMode rm) q = (decide (q ≠ 0) && isTiny f rm q) := by
  by_cases hq : q = 0
  · subst hq; simp [isTinyAfter]
  · simp only [hq, ne_eq, not_false_eq_true, decide_true, Bool.true_and];
      exact isTinyAfter_eq_of_ne rm hq

theorem isTinyWith_eq (t : Tininess) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    (if (t == .beforeRounding) then ArchFloatCore.isTinyBefore f.toCore q
      else isTinyAfter f.toCore (toMode rm) q) = isTinyWith t f rm q := by
  cases t <;> simp [isTinyWith, isTinyBefore_eq_of_ne hq, isTinyAfter_eq_of_ne rm hq]

theorem isSqrtTinyBefore_eq (rm : RoundingMode) {x : Rat} (hx : 0 < x) :
    isSqrtTinyBefore f.toCore x = Spec.sqrtTiny .beforeRounding f rm x := by
  unfold isSqrtTinyBefore Spec.sqrtTiny
  rw [toCore_minNormal, ← two_zpow_add, show f.emin + f.emin = 2 * f.emin by lia]; simp [hx]

theorem isSqrtTinyAfter_eq (rm : RoundingMode) {x : Rat} (hx : 0 < x) :
    isSqrtTinyAfter f.toCore (toMode rm) x = Spec.sqrtTiny .afterRounding f rm x := by
  let E := Int.fdiv (floorLog2 x) 2; let Qu := E - (f.fracBits : Int)
  let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Qu)).floor.toNat
  have hE := Spec.sqrtNoTie_E_bounds hx; have hQp := two_zpow_pos Qu
  have ⟨hlo_sq, hhi_sq⟩ := sc_sq hx Qu
  have hm_ge : 2 ^ f.fracBits ≤ m := sc_m_ge hx rfl
  have hm_lt : m < 2 ^ f.p := sc_m_lt hx (by unfold Qu fracBits; have := hf.wf.2; lia)
  have ⟨hb1, hb2, hb3⟩ := tiny_bounds (f := f)
  have := sq_lt (Rat.le_of_lt (two_zpow_pos (f.emin - 1))) hb1
  have := sq_lt (by have := two_zpow_pos (f.emin - 1); grind) hb2
  have := sq_lt (by have := two_zpow_pos (f.emin - 1); grind) hb3
  unfold isSqrtTinyAfter Spec.sqrtTiny
  simp only [hx, decide_true, Bool.true_and, toCore_minNormal, toCore_afterTinyBound,
      toCore_halfTinyBound]
  by_cases hE_ge : f.emin ≤ E
  · have : (2 : Rat) ^ f.emin * (2 : Rat) ^ f.emin ≤ x := by
      rw [← two_zpow_add]; exact Rat.le_trans (two_zpow_le (by lia)) hE.1
    have hlo : (2 : Rat) ^ f.emin ≤ (m : Rat) * (2 : Rat) ^ Qu := Rat.le_trans (two_zpow_le
        (by unfold Qu; lia)) (pml hm_ge)
    have : (2 : Rat) ^ f.emin ≤ (Spec.sqrtChoose rm x Qu).1 := by
      rcases Spec.sqrt_nearest_choose_cases rm x Qu with hc | hc <;> rw [hc]
      · exact hlo
      · change (2 : Rat) ^ f.emin ≤ ((m : Rat) + 1) * (2 : Rat) ^ Qu; grind
    rw [Bool.eq_iff_iff]; cases rm <;> simp only [toMode, decide_eq_true_iff] <;>
        exact ⟨fun _ => by grind, fun _ => by grind⟩
  · by_cases hE_le : E ≤ f.emin - 2
    · have : x < (2 : Rat) ^ (f.emin - 1) * (2 : Rat) ^ (f.emin - 1) := by
        rw [← two_zpow_add]; exact Std.lt_of_lt_of_le hE.2 (two_zpow_le (by lia))
      have hle_m : ((m : Rat) + 1) * (2 : Rat) ^ Qu ≤ (2 : Rat) ^ (Qu + f.p) := by
        simpa [Rat.natCast_add] using pmu (q := Qu) (by lia : m + 1 ≤ 2 ^ f.p)
      have hhi : ((m : Rat) + 1) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin :=
        Std.lt_of_le_of_lt hle_m (two_zpow_lt (by unfold Qu fracBits; have := hf.wf.2; lia))
      have hrhs : (Spec.sqrtChoose rm x Qu).1 < (2 : Rat) ^ f.emin := by
        rcases Spec.sqrt_nearest_choose_cases rm x Qu with hc | hc <;> rw [hc]
        · change (m : Rat) * (2 : Rat) ^ Qu < _; grind
        · exact hhi
      rw [decide_eq_true hrhs]; cases rm <;> simp only [toMode] <;> exact decide_eq_true (by grind)
    · have ⟨h2emin, h2p1, haft, hhlf⟩ := tiny_crit (f :=
        f) (show Qu = f.emin - f.fracBits - 1 by unfold Qu; lia)
      have hxmin : x < (2 : Rat) ^ f.emin * (2 : Rat) ^ f.emin := by
        rw [← two_zpow_add, show f.emin + f.emin = 2 * E + 2 by lia]; exact hE.2
      by_cases htop : m = 2 ^ f.p - 1
      · have hodd := two_pow_sub_one_odd hf.wf
        have hlo : (m : Rat) * (2 : Rat) ^ Qu = (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin -
            f.fracBits - 1) := by rw [htop, haft]
        have hhi : ((m : Rat) + 1) * (2 : Rat) ^ Qu = (2 : Rat) ^ f.emin := by
          rw [htop, h2p1, h2emin]; grind
        have hmid : ((2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 1) + (2 : Rat) ^
            f.emin) / 2 =
            (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 2) := by
              rw [haft, hhlf, h2emin, h2p1]; grind
        rw [hlo] at hlo_sq
        rw [Bool.eq_iff_iff]; unfold Spec.sqrtChoose Spec.sqrtCandidates
        rw [decide_eq_true_iff]; dsimp only
        rw [hlo, hhi]
        cases rm with
        | nearestEven | nearestAway =>
          simp only [toMode, decide_eq_true_iff, hmid]; split <;> try split
          all_goals exact ⟨fun _ => by grind, fun _ => by grind⟩
        | up => simp only [toMode, decide_eq_true_iff]; split <;> exact ⟨fun _ => by
            grind, fun _ => by grind⟩
        | down | towardZero | odd => simp only [toMode]; split <;> exact ⟨fun _ => by
            grind, fun _ => hxmin⟩
      · have hhi : ((m : Rat) + 1) * (2 : Rat) ^ Qu ≤ (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin -
          f.fracBits - 1) := by
          rw [haft]; exact (rmul_le hQp).mpr (by exact_mod_cast (by lia : m + 1 ≤ 2 ^ f.p - 1))
        have := Std.lt_of_lt_of_le hhi_sq (sq_le (Rat.mul_nonneg (by grind) (Rat.le_of_lt hQp)) hhi)
        have hrhs : (Spec.sqrtChoose rm x Qu).1 < (2 : Rat) ^ f.emin := by
          rcases Spec.sqrt_nearest_choose_cases rm x Qu with hc | hc <;> rw [hc]
          · change (m : Rat) * (2 : Rat) ^ Qu < _; grind
          · change ((m : Rat) + 1) * (2 : Rat) ^ Qu < _; grind
        rw [decide_eq_true hrhs]; cases rm <;> simp only [toMode] <;> exact decide_eq_true
            (by grind)

theorem isSqrtTinyWith_eq (t : Tininess) (rm : RoundingMode) {x : Rat} (hx : 0 < x) :
    (if (t == .beforeRounding) then isSqrtTinyBefore f.toCore x else isSqrtTinyAfter f.toCore
        (toMode rm) x) =
      Spec.sqrtTiny t f rm x := by
        cases t <;> simp [isSqrtTinyBefore_eq rm hx, isSqrtTinyAfter_eq rm hx]

theorem tinyWide_roundBits_eq_isTinyAfter {w : IEEEFloat.Format} [hw : w.IsWF]
    (hwp : w.p = f.p) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) (hge_w : (2 : Rat) ^ w.emin ≤
        q.abs) :
    X86Float.EnvOps.tinyWide f (roundBits w rm q).1 = isTinyAfter f.toCore (toMode rm) q := by
  rw [Soundness.Flush.tinyWide_roundBits_eq_isTiny hwp rm hq hge_w, isTinyAfter_eq_of_ne rm hq]

theorem tinyWide_sqrtPosWith_eq_isSqrtTinyAfter {w : IEEEFloat.Format} [hw : w.IsWF]
    (hwp : w.p = f.p) (he_le : w.emin ≤ f.emin - f.fracBits) (rm : RoundingMode)
    {a : IEEEFloat.Bits f} {aw : IEEEFloat.Bits w}
    (hpos : 0 < (decode a).rat) (haw : (decode aw).rat = (decode a).rat) :
    X86Float.EnvOps.tinyWide f (Spec.sqrtPosWith .afterRounding w rm (decode a).rat).1 =
      isSqrtTinyAfter f.toCore (toMode rm) (decode a).rat := by
  rw [isSqrtTinyAfter_eq rm hpos]
  let x := (decode a).rat; let E := Int.fdiv (floorLog2 x) 2; let Qu := E - (f.fracBits : Int)
  have hwfb : w.fracBits = f.fracBits := by unfold fracBits; lia
  have hE_ge : w.emin ≤ E := by
    have : f.emin - f.fracBits ≤ floorLog2 x := le_floorLog2_of_pow_le hpos (pos_props hpos).2.2.2.2
    unfold E; rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    have := emin_nonpos (f := f); lia
  have hwQ : w.quantumExp E = Qu := by rw [quantumExp_of_le hE_ge, hwfb]
  have ⟨_, _, hlo, hhi⟩ := sc_rep (f :=
      w) hpos (haw ▸ (pos_props (haw ▸ hpos)).2.2.2.1.le_maxFiniteRat hw.wf)
  have hrep : IEEEFloat.Representable w (Spec.sqrtChoose rm x Qu).1 := by
    rw [← hwQ]; exact (Spec.sqrt_nearest_choose_cases rm x (w.quantumExp E)).elim (· ▸ hlo) (· ▸
        hhi)
  have htr : (decode (Spec.sqrtPosWith .afterRounding w rm x).1).toRat? = some (Spec.sqrtChoose rm
      x Qu).1 := by
    unfold Spec.sqrtPosWith; dsimp only;
        rw [hwQ, roundBits_def, decode_encode (round_valid hw.wf rm _)]
    exact round_toRat?_of_representable hw.wf rm hrep
  have hrv : 0 < (Spec.sqrtChoose rm x Qu).1 := by
    have hm_pos : 0 < Nat.sqrt (x / (2 : Rat) ^ (2 * Qu)).floor.toNat :=
      Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (sc_m_ge hpos rfl)
    rcases Spec.sqrt_nearest_choose_cases rm x Qu with hc | hc <;> rw [hc]
    · exact Rat.mul_pos (by exact_mod_cast hm_pos) (two_zpow_pos Qu)
    · exact Rat.mul_pos (by grind) (two_zpow_pos Qu)
  unfold X86Float.EnvOps.tinyWide Spec.sqrtTiny; rw [htr]
  generalize (Spec.sqrtChoose rm x Qu).1 = r at hrv ⊢
  simp [show r ≠ 0 by grind, show ¬ r < 0 by grind]

theorem policy_roundBits_eq_roundsWithFlushEval (P : Policy) (rm : RoundingMode) {q : Rat} (hq : q
    ≠ 0) (zs : Option Bool) :
    ofIEEE (P.roundBits f rm q).1 =
      roundsWithFlushEval f.toCore (toMode rm) (P.flushOutput f).isSome (P.tininess ==
          .beforeRounding) q zs := by
  unfold Policy.roundBits Policy.round roundsWithFlushEval
  cases P.flushOutput f with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [bif_fst_uf]; exact roundBitsWith_eq_roundsModeEval P.tininess rm hq zs
  | some _ =>
    simp only [Option.isSome_some, Bool.true_and, isTinyWith_eq P.tininess rm hq]
    by_cases ht : isTinyWith P.tininess f rm q = true
    · simp only [hq, ne_eq, not_false_eq_true, ht, and_self, ↓reduceIte]; exact (zero_toCore (f :=
        f) _).symm
    · simp only [ht, and_false, Bool.false_eq_true, ↓reduceIte];
        exact roundBitsWith_eq_roundsModeEval P.tininess rm hq zs

theorem policy_finite_eq_roundsWithFlushEval (P : Policy) (rm : RoundingMode) (q : Rat) (zs :
    Option Bool) :
    ofIEEE (P.finite f rm q (zeroSign (toMode rm) zs)).1 =
      roundsWithFlushEval f.toCore (toMode rm) (P.flushOutput f).isSome (P.tininess ==
          .beforeRounding) q zs := by
  by_cases hq : q = 0
  · subst hq; unfold Policy.finite roundsWithFlushEval
    simp only [↓reduceIte, show ArchFloatCore.isTinyBefore f.toCore 0 = false
        by simp [ArchFloatCore.isTinyBefore],
      show isTinyAfter f.toCore (toMode rm) 0 = false by simp [isTinyAfter], ite_self,
          Bool.and_false, Bool.false_eq_true]
    exact zero_eq_roundsModeEval rm zs
  · unfold Policy.finite; simp only [hq, ↓reduceIte];
      exact policy_roundBits_eq_roundsWithFlushEval P rm hq zs

theorem sqrtPosWith_sqrtRoundsMode (t : Tininess) (rm : RoundingMode)
    {a : IEEEFloat.Bits f} (hpos : 0 < (decode a).rat) :
    SqrtRoundsMode f.toCore (toMode rm) (decode a).rat
      (ofIEEE (Spec.sqrtPosWith t f rm (decode a).rat).1) := by
  let x := (decode a).rat; let E := Int.fdiv (floorLog2 x) 2; let Q := f.quantumExp E
  let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat
  let lo : Rat := (m : Rat) * (2 : Rat) ^ Q; let hi : Rat := ((m : Rat) + 1) * (2 : Rat) ^ Q
  have hQp := two_zpow_pos Q; have hfp := fracBits_add_one hf.wf
  have ⟨hfin, hsg, hnz, hxr, _⟩ := pos_props hpos
  have hnotie := Spec.sqrtNoTie a hfin hsg hnz Q (Or.inl rfl)
  have ⟨hlo_sq, hhi_sq⟩ := sc_sq hpos Q
  have ⟨hm_lt, _, hlo_rep, hhi_rep⟩ := sc_rep hpos (hxr.le_maxFiniteRat hf.wf)
  have hm_ge : f.emin ≤ E → 2 ^ f.fracBits ≤ m := fun h => sc_m_ge hpos (quantumExp_of_le h)
  have hlo_nn : 0 ≤ lo := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hQp)
  have hhi_nn : 0 ≤ hi := Rat.mul_nonneg (by grind) (Rat.le_of_lt hQp)
  have hlo_lt : lo < hi := Rat.mul_lt_mul_of_pos_right (by grind) hQp
  have hgrid : ∀ y : Rat, NondetFloatCore.Representable f.toCore y → 0 ≤ y → y ≤ lo ∨ hi ≤ y := by
    intro y hy hy0
    rcases rat_lt_or_le lo y with hgt | hle
    · right
      have hQ_le : Q ≤ f.quantumExp (floorLog2 y) := by
        by_cases hEm : f.emin ≤ E
        · have h2E : (2 : Rat) ^ E ≤ lo := by
            have := pml (q := Q) (hm_ge hEm)
            have hqE : Q + (f.fracBits : Int) = E := by unfold Q; rw [quantumExp_of_le hEm]; lia
            rwa [hqE] at this
          exact quantumExp_mono (le_floorLog2_of_pow_le
              (by grind) (Rat.le_trans h2E (Rat.le_of_lt hgt)))
        · unfold Q; rw [quantumExp_of_lt (by lia)]; exact minQuantumExp_le _
      obtain ⟨k, hk⟩ := ((representable_toCore y).mp hy).onGrid_pos hf.wf
      rw [Rat.abs_of_nonneg hy0] at hk
      obtain ⟨k', hk'⟩ : ∃ k' : Int, y = (k' : Rat) * (2 : Rat) ^ Q :=
        ⟨k * ((2 ^ (f.quantumExp (floorLog2 y) - Q).toNat : Nat) : Int), by
          conv => lhs; rw [hk]
          rw [pow_shift Q _ hQ_le, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc]⟩
      have : (m : Int) < k' := by rw [hk'] at hgt; exact_mod_cast (rmul_lt hQp).mp hgt
      rw [hk']; exact (rmul_le hQp).mpr (by exact_mod_cast (show (m : Int) + 1 ≤ k' by lia))
    · exact Or.inl hle
  let r := (Spec.sqrtChoose rm x Q).1
  have hrc : r = lo ∨ r = hi := Spec.sqrt_nearest_choose_cases rm x Q
  have hr_nn : 0 ≤ r := hrc.elim (· ▸ hlo_nn) (· ▸ hhi_nn)
  have hv := round_valid hf.wf rm r
  have htr : (round f rm r).1.toRat? = some r :=
      round_toRat?_of_representable hf.wf rm (hrc.elim (· ▸ hlo_rep) (· ▸ hhi_rep))
  have hsign : (round f rm r).1.sign = false := by
    by_cases hr0 : r = 0
    · rw [hr0, round_zero]; rfl
    · rw [round_sign hf.wf rm hr0]; simp [show ¬ r < 0 by grind]
  have hval : (ofIEEE (Spec.sqrtPosWith t f rm (decode a).rat).1).val = .fin false r :=
      hsign ▸ enc_val hv htr
  unfold SqrtRoundsMode; rw [hval]; refine ⟨hr_nn, ?_⟩
  have hnt : 4 * x ≠ (lo + hi) * (lo + hi) := by
    change x ≠ ((lo + hi) / 2) * ((lo + hi) / 2) at hnotie; intro h; exact hnotie (by grind)
  have hlo_ex (h : lo * lo = x) : r = lo := by
    simp [r, Spec.sqrtChoose, Spec.sqrtCandidates, lo, m, h]
  cases rm with
  | nearestEven | nearestAway =>
    intro y yv hy hy0
    have hs : (yv < r → (r + yv) * (r + yv) < 4 * x) ∧ (r < yv → 4 * x < (r + yv) * (r + yv)) := by
      by_cases hrl : r = lo
      · have h4 : 4 * x < (lo + hi) * (lo + hi) := by
          by_cases hex : lo * lo = x
          · have := sq_lt (by grind) (show lo + lo < lo + hi by grind); grind
          · by_cases hm : x < ((lo + hi) / 2) * ((lo + hi) / 2)
            · grind
            · have : r = hi := by simp [r, Spec.sqrtChoose, Spec.sqrtCandidates, lo, hi, m, hex, hm]
              grind
        rw [hrl]
        exact ⟨fun h => by have := sq_lt (by grind) (show lo + yv < lo + lo by grind); grind,
          fun h => by have : hi ≤ yv := (hgrid yv ⟨y, hy⟩ hy0).elim (by grind) id
                      have := sq_le (by grind) (show lo + hi ≤ lo + yv by grind); grind⟩
      · have hr_hi : r = hi := hrc.elim (absurd · hrl) id
        have hex : lo * lo ≠ x := fun h => hrl (hlo_ex h)
        have h4 : (lo + hi) * (lo + hi) < 4 * x := by
          by_cases hm : x < ((lo + hi) / 2) * ((lo + hi) / 2)
          · exact absurd (by simp [r, Spec.sqrtChoose, Spec.sqrtCandidates, lo, hi, m, hex, hm]) hrl
          · grind
        rw [hr_hi]
        exact ⟨fun h => by have : yv ≤ lo := (hgrid yv ⟨y, hy⟩ hy0).elim id (by grind)
                           have := sq_le (by grind) (show hi + yv ≤ lo + hi by grind); grind,
          fun h => by have := sq_lt (by grind) (show hi + hi < hi + yv by grind); grind⟩
    exact ⟨fun h => by have := hs.1 h; grind, fun h => by have := hs.2 h; grind⟩
  | up =>
    by_cases hex : lo * lo = x
    · rw [hlo_ex hex]; refine ⟨by grind, fun y _ hy0 hxy => ?_⟩
      false_or_by_contra; rename_i hlt; have := sq_lt hy0 (Rat.not_le.mp hlt); grind
    · rw [show r = hi by simp [r, Spec.sqrtChoose, Spec.sqrtCandidates, lo, hi, m, hex]]
      exact ⟨Rat.le_of_lt hhi_sq, fun y hy hy0 hxy => (hgrid y hy hy0).elim (fun h => by
        have := sq_le hy0 h; grind) id⟩
  | down | towardZero =>
    rw [show r = lo by unfold r Spec.sqrtChoose Spec.sqrtCandidates; dsimp only; split <;> rfl]
    exact ⟨hlo_sq, fun y hy hy0 hxy => (hgrid y hy hy0).elim id (fun h => by
      have := sq_le hhi_nn h; grind)⟩
  | odd =>
    refine ⟨fun y hy => ⟨?_, ?_⟩, fun hne => ?_⟩
    · rintro (hy0 | hysq)
      · grind
      · rcases rat_lt_or_le y 0 with _ | hy0
        · grind
        · exact (hgrid y hy hy0).elim (by grind) (fun h => by have := sq_le hhi_nn h; grind)
    · rintro ⟨hy0, hysq⟩
      rcases hrc with hr | hr <;> rw [hr]
      · false_or_by_contra; rename_i hlt; have := sq_lt hy0 (Rat.not_le.mp hlt); grind
      · have : lo * lo ≠ x := fun h => by have := hlo_ex h; grind
        exact (hgrid y hy hy0).elim (fun h => by have := sq_le hy0 h; grind) id
    · have hex : lo * lo ≠ x := fun h => hne (hlo_ex h ▸ h)
      let k := if m % 2 = 1 then m else m + 1
      have hk_odd : k % 2 = 1 := by unfold k; split <;> lia
      have hk_lt : k < 2 ^ f.p := by
        unfold k; split
        · exact hm_lt
        · have := two_pow_sub_one_odd hf.wf; lia
      have hrk : r = (k : Rat) * (2 : Rat) ^ Q := by
        have hc : Spec.sqrtCandidates x Q = (lo, hi, m) := rfl
        unfold r k Spec.sqrtChoose; rw [hc]; dsimp only; simp only [hex, ↓reduceIte]; split <;>
            simp [lo, hi, Rat.natCast_add]
      change (ofIEEE (encode (round f .odd r).1)).mant.toNat % 2 = 1
      cases hrv : (round f .odd r).1 with
      | nan _ _ | inf _ => rw [hrv] at htr; simp [Value.toRat?] at htr
      | finite s be frac =>
        have hsF : s = false := by rw [hrv] at hsign; exact hsign
        subst hsF; let v : Value f := .finite false be frac
        have hv' : v.Valid := by rwa [hrv] at hv
        rw [mant_toNat_mod2_encode hv' false be frac rfl]
        have hrat : (v.sig : Rat) * (2 : Rat) ^ v.qexp = (k : Rat) * (2 : Rat) ^ Q := by
          rw [hrv, Value.toRat?_finite] at htr
          have h' := Option.some.inj htr;
              simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at h'
          exact h'.trans hrk
        have hmin : f.minQuantumExp + (f.fracBits : Int) = f.emin := by unfold minQuantumExp; lia
        have hQ_min : f.minQuantumExp ≤ Q := minQuantumExp_le E
        have hqe : v.qexp = Q := by
          by_cases hk_sub : k < 2 ^ f.fracBits
          · have hEm : ¬ (f.emin ≤ E) := fun h => by
              have := hm_ge h; unfold k at hk_sub; split at hk_sub <;> lia
            have hQm : Q = f.minQuantumExp := by unfold Q quantumExp minQuantumExp; lia
            have : (k : Rat) * (2 : Rat) ^ Q < (2 : Rat) ^ f.emin := by
              rw [hQm, ← hmin]; exact pmlt hk_sub
            have hbe0 : be = 0 := by
              false_or_by_contra; rename_i hne'
              have : f.minQuantumExp ≤ v.qexp := by
                unfold v Value.qexp minQuantumExp IEEEFloat.Format.emin; lia
              have := pml (q := v.qexp) (show 2 ^ f.fracBits ≤ v.sig by simp [v, Value.sig, hne'])
              have := two_zpow_le (show f.emin ≤ v.qexp + f.fracBits by lia); grind
            rw [hQm]; simp [v, Value.qexp, hbe0, minQuantumExp, IEEEFloat.Format.emin]
          · have hbe_ne : be ≠ 0 := fun h0 => by
              have : (v.sig : Rat) * (2 : Rat) ^ v.qexp < (2 : Rat) ^ f.emin := by
                simp only [v, Value.sig, Value.qexp, h0, ↓reduceIte]
                have := pmlt (q :=
                    f.minQuantumExp) hv'.2; rwa [hmin, minQuantumExp, IEEEFloat.Format.emin] at this
              have := Rat.le_trans (two_zpow_le (show f.emin ≤ Q + f.fracBits by lia)) (pml (q :=
                  Q) (show 2 ^ f.fracBits ≤ k by lia)); grind
            have hsg : 2 ^ f.fracBits ≤ v.sig := by simp [v, Value.sig, hbe_ne]
            have hsl : v.sig < 2 ^ f.p := by
              have := hv'.2; simp [v, Value.sig, hbe_ne];
                rw [show f.p = f.fracBits + 1 by lia, Nat.pow_succ]; lia
            have := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt (pml (q :=
                v.qexp) hsg) (hrat ▸ pmlt (q := Q) hk_lt))
            have := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt (pml (q := Q)
                (by lia : 2 ^ f.fracBits ≤ k)) (hrat.symm ▸ pmlt (q := v.qexp) hsl))
            lia
        rw [hqe] at hrat
        have hsig : v.sig = k := by
          have h1 := congrArg (· / (2 : Rat) ^ Q) hrat
          rw [Rat.mul_div_cancel (two_zpow_ne_zero _),
              Rat.mul_div_cancel (two_zpow_ne_zero _)] at h1; exact_mod_cast h1
        rw [hsig]; exact hk_odd

theorem sqrtPosWith_eq_sqrtRoundsModeEval (t : Tininess) (rm : RoundingMode)
    {a : IEEEFloat.Bits f} (hpos : 0 < (decode a).rat) :
    ofIEEE (Spec.sqrtPosWith t f rm (decode a).rat).1 = sqrtRoundsModeEval f.toCore (toMode rm)
        (decode a).rat := by
  have hxMax : (decode a).rat ≤ maxFinite f.toCore * maxFinite f.toCore := by
    have hle := (pos_props hpos).2.2.2.1.le_maxFiniteRat hf.wf; rw [toCore_maxFinite]
    have h1 : (1 : Rat) < f.maxFiniteRat := toCore_maxFinite (f := f) ▸ one_lt_maxFinite f.toCore
    have := Rat.mul_le_mul_of_nonneg_right hle (by grind : (0 : Rat) ≤ f.maxFiniteRat)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h1) (Rat.le_of_lt hpos); grind
  exact (sqrtRoundsMode_iff_eq f.toCore (toMode rm) hpos hxMax _).mp (sqrtPosWith_sqrtRoundsMode t
      rm hpos)

theorem sqrtPosP_eq_sqrtRoundsWithFlushEval (P : Policy) (rm : RoundingMode)
    {a : IEEEFloat.Bits f} (hpos : 0 < (decode a).rat) :
    ofIEEE (Spec.sqrtPosP P f rm (decode a).rat).1 =
      sqrtRoundsWithFlushEval f.toCore (toMode rm) (P.flushOutput f).isSome (P.tininess ==
          .beforeRounding) (decode a).rat := by
  unfold Spec.sqrtPosP sqrtRoundsWithFlushEval
  cases P.flushOutput f with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [bif_fst_uf]; exact sqrtPosWith_eq_sqrtRoundsModeEval P.tininess rm hpos
  | some _ =>
    simp only [Option.isSome_some, Bool.true_and, isSqrtTinyWith_eq P.tininess rm hpos]
    cases Spec.sqrtTiny P.tininess f rm (decode a).rat
    · simp only [Bool.false_eq_true, ↓reduceIte];
        exact sqrtPosWith_eq_sqrtRoundsModeEval P.tininess rm hpos
    · simp only [↓reduceIte]; exact (zero_toCore (f := f) false).symm

private theorem ceil_of_bounds {q : Rat} {z : Int} (h1 : (z : Rat) - 1 < q) (h2 : q ≤ (z : Rat)) :
    q.ceil = z := by
  have := Rat.ceil_le_iff.mpr h2
  have : z ≤ q.ceil := by
    false_or_by_contra; rename_i hlt
    have hq := Rat.ceil_le_iff.mp (by omega : q.ceil ≤ z - 1)
    rw [Rat.intCast_sub, show ((1 : Int) : Rat) = 1 from rfl] at hq; grind
  omega

private theorem ceil_neg_floor (q : Rat) : q.ceil = -((-q).floor) :=
  ceil_of_bounds
    (by
      rw [Rat.intCast_neg]; have :=
        Rat.lt_floor_add_one (-q);
        rw [Rat.intCast_add, show ((1 : Int) : Rat) = 1 from rfl] at this; grind)
    (by rw [Rat.intCast_neg]; have := Rat.floor_le (-q); grind)

private def flipRm : RoundingMode → RoundingMode | .up => .down | .down => .up | rm => rm
private theorem rti_true (rm : RoundingMode) (x : Rat) : roundToInt rm true x = roundToInt (flipRm
    rm) false x := by cases rm <;> rfl

private theorem irm_neg (rm : RoundingMode) (hnt : rm ≠ .towardZero) {q : Rat} {z : Int}
    (h : IntRoundMode (toMode (flipRm rm)) (-q) z) : IntRoundMode (toMode rm) q (-z) := by
  have habs : ∀ a : Int, (((-a : Int) : Rat) - q).abs = ((a : Rat) - (-q)).abs := fun a => by
    rw [Rat.intCast_neg]; unfold Rat.abs; split <;> split <;> grind
  have hfl : (-q).ceil = -q.floor := by rw [ceil_neg_floor, Rat.neg_neg]
  cases rm with
  | towardZero => exact absurd rfl hnt
  | up => simp only [IntRoundMode, toMode, flipRm] at h ⊢; rw [ceil_neg_floor, h]
  | down => simp only [IntRoundMode, toMode, flipRm] at h ⊢; omega
  | odd =>
    simp only [IntRoundMode, toMode, flipRm] at h ⊢
    refine ⟨?_, fun hne => by have := h.2 (by rw [Rat.intCast_neg] at hne; grind); omega⟩
    rw [ceil_neg_floor]; rcases h.1 with h1 | h1
    · right; omega
    · left; omega
  | nearestEven | nearestAway =>
    simp only [IntRoundMode, toMode, flipRm] at h ⊢
    refine ⟨fun k => by rw [habs z]; have := h.1 (-k); rwa [← habs (-k), Int.neg_neg] at this,
      fun k hd hne => by
        rw [habs z] at hd; have := h.2 (-k) (by rwa [← habs (-k), Int.neg_neg]) (by omega); omega⟩

private theorem rti_nonneg_irm (rm : RoundingMode) (hnt : rm ≠ .towardZero) {q : Rat} (hq : 0 ≤ q) :
    IntRoundMode (toMode rm) q (roundToInt rm false q : Int) := by
  let t := q.floor.toNat; let r := q - (t : Rat)
  have ht_eq : (t : Int) = q.floor := Int.toNat_of_nonneg (Rat.le_floor_iff.mpr (by simpa using hq))
  have htc : (t : Rat) = (q.floor : Rat) := by rw [← Rat.intCast_natCast, ht_eq]
  have htle : (t : Rat) ≤ q := htc ▸ Rat.floor_le q
  have hqlt : q < (t : Rat) + 1 := by rw [htc]; simpa [Rat.intCast_add] using Rat.lt_floor_add_one q
  have hc1 : (((t : Int) + 1 : Int) : Rat) = (t : Rat) + 1 := by
    simp [Rat.intCast_add, Rat.intCast_natCast]
  have hcl : q.ceil = if r = 0 then (t : Int) else (t : Int) + 1 := by
    split
    · exact ceil_of_bounds (by grind) (by grind)
    · exact ceil_of_bounds (by rw [hc1]; grind) (by rw [hc1]; grind)
  have hkd : ∀ k : Int,
      (k ≤ (t : Int) ∧ r ≤ ((k : Rat) - q).abs ∧ (((k : Rat) - q).abs = r → k = t)) ∨
      ((t : Int) + 1 ≤ k ∧ 1 - r ≤ ((k : Rat) - q).abs ∧ (((k : Rat) - q).abs = 1 - r →
          k = (t : Int) + 1)) := by
    intro k; by_cases hkt : k ≤ (t : Int)
    · left; have : (k : Rat) ≤ (t : Rat) := by exact_mod_cast hkt
      exact ⟨hkt, by unfold Rat.abs; split <;> grind, fun heq => by
        exact_mod_cast (show (k : Rat) = t by unfold Rat.abs at heq; split at heq <;> grind)⟩
    · right; have hkt' : (t : Int) + 1 ≤ k := by omega
      have : (t : Rat) + 1 ≤ (k : Rat) := hc1 ▸
          (by exact_mod_cast hkt' : (((t : Int) + 1 : Int) : Rat) ≤ k)
      exact ⟨hkt', by unfold Rat.abs; split <;> grind, fun heq => by
        have hk_eq : (k : Rat) = (((t : Int) + 1 : Int) : Rat) := by
          rw [hc1]; unfold Rat.abs at heq; split at heq <;> grind
        exact_mod_cast hk_eq⟩
  have hmin : ∀ {d : Rat}, d ≤ r → d ≤ 1 - r → ∀ k : Int, d ≤ ((k : Rat) - q).abs :=
    fun _ _ k => by rcases hkd k with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> grind
  have hat : (((t : Int) : Rat) - q).abs = r := by
    rw [Rat.intCast_natCast]; unfold Rat.abs; split <;> grind
  have hat1 : ((((t + 1 : Nat) : Int) : Rat) - q).abs = 1 - r := by
    rw [Rat.intCast_natCast, Rat.natCast_add]; unfold Rat.abs; split <;> grind
  have hv : roundToInt rm false q = match rm with
    | .nearestEven => if r < 1 / 2 then t else if 1 / 2 < r then t + 1 else if t % 2 = 0 then t
        else t + 1
    | .nearestAway => if r < 1 / 2 then t else t + 1 | .towardZero | .down => t
    | .up => if r = 0 then t else t + 1 | .odd => if r = 0 ∨ t % 2 = 1 then t else t + 1 := by
    cases rm <;> simp [roundToInt, t, r]
  rw [hv]; unfold IntRoundMode; dsimp only
  cases rm with
  | towardZero => exact absurd rfl hnt
  | down => exact ht_eq
  | up => simp only [toMode]; rw [hcl]; by_cases h : r = 0 <;> simp [h]
  | odd =>
    simp only [toMode]; rw [← ht_eq, hcl]
    by_cases h : r = 0; · simp [h, Rat.intCast_natCast]; grind
    · by_cases ho : t % 2 = 1 <;> simp [h, ho] <;> omega
  | nearestEven =>
    simp only [toMode]; by_cases h1 : r < 1 / 2
    · simp only [h1, ↓reduceIte, hat]
      exact ⟨hmin (by grind) (by grind), fun k hd hne => by
        rcases hkd k with ⟨_, _, he⟩ | ⟨_, _, _⟩; exact absurd (he hd) hne; grind⟩
    · by_cases h2 : 1 / 2 < r
      · simp only [h1, h2, ↓reduceIte, hat1]
        exact ⟨hmin (by grind) (by grind), fun k hd hne => by
          rcases hkd k with ⟨_, _, _⟩ | ⟨_, _, he⟩; grind; have := he hd; omega⟩
      · simp only [h1, h2, ↓reduceIte]; split
        · simp only [hat]; exact ⟨hmin (by grind) (by grind), fun _ _ _ => by omega⟩
        · simp only [hat1]; exact ⟨hmin (by grind) (by grind), fun _ _ _ => by omega⟩
  | nearestAway =>
    simp only [toMode]; by_cases h1 : r < 1 / 2
    · simp only [h1, ↓reduceIte, hat]
      exact ⟨hmin (by grind) (by grind), fun k hd hne => by
        rcases hkd k with ⟨_, _, he⟩ | ⟨_, _, _⟩; exact absurd (he hd) hne; grind⟩
    · simp only [h1, ↓reduceIte, hat1]
      exact ⟨hmin (by grind) (by grind), fun k hd hne => by
        rcases hkd k with ⟨_, _, he⟩ | ⟨_, _, he⟩
        · have h12 : r = 1 / 2 := by grind
          have := he (by grind); omega
        · have := he hd; omega⟩

omit hf in
theorem roundInt_intRoundMode (rm : RoundingMode) (v : Value f) :
    IntRoundMode (toMode rm) v.rat (Spec.roundInt f rm v) := by
  cases rm with
  | towardZero =>
    unfold Spec.roundInt IntRoundMode toMode ratTrunc
    by_cases h0 : 0 ≤ v.rat
    · simp only [h0, ↓reduceIte]; exact Spec.truncate_of_nonneg h0
    · simp only [h0, ↓reduceIte]; rw [Spec.truncate_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h0)),
        ceil_neg_floor]
  | nearestEven | nearestAway | up | down | odd =>
    unfold Spec.roundInt; cases hs : v.sign
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact rti_nonneg_irm _
        (by decide) (Spec.rat_nonneg_of_sign_false hs)
    · simp only [↓reduceIte, rti_true]
      exact irm_neg _ (by decide) (rti_nonneg_irm _ (by decide)
          (by have := Spec.rat_nonpos_of_sign_true hs; grind))

omit hf in
theorem roundInt_eq_intRoundModeEval (rm : RoundingMode) (v : Value f) :
    Spec.roundInt f rm v = intRoundModeEval (toMode rm) v.rat :=
  (intRoundMode_iff_eq (toMode rm) v.rat _).mp (roundInt_intRoundMode rm v)

theorem flush_true_toCore (fl : Flags) (a : IEEEFloat.Bits f) :
    (ofIEEE a).flush true = ofIEEE (flushIn fl a).1 := by
  unfold NondetFloatCore.Bits.flush flushIn; rw [Bool.true_and, isSubnormal_toCore, sign_toCore]
  cases a.isSubnormal
  · rfl
  · exact zero_toCore (f := f) a.sign

theorem toInt_eq_toIntCoreEval (P : Policy) (rm : RoundingMode) (signed : Bool)
    {w : Nat} (hw : signed = true → w ≠ 0) (a : IEEEFloat.Bits f) :
    (Spec.toInt P f rm signed w a).1 =
      toIntCoreEval (toMode rm) signed w
        (fun b : NondetFloatCore.Bits f.toCore => (P.intInvalid (f := f) signed w b.raw).1)
        ((ofIEEE a).flush (P.flushInput f).isSome) := by
  unfold Spec.toInt Policy.unpack1
  cases P.flushInput f
  all_goals try
    (simp only [Option.isSome_some]; rw [flush_true_toCore]; generalize (flushIn _ a).1 = a)
  all_goals try simp only [Option.isSome_none, NondetFloatCore.Bits.flush, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  all_goals
    unfold Spec.toIntRound? toIntCoreEval; rw [val_decode a]
    cases hd : decode a with
    | nan _ _ | inf _ => rfl
    | finite s be m =>
      dsimp only; rw [← hd, roundInt_eq_intRoundModeEval rm (decode a)]
      let t := intRoundModeEval (toMode rm) (decode a).rat
      have hrange : ((bif signed then -(2 ^ (w - 1) : Int) else 0) ≤ t ∧
          t ≤ (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1)) ↔
          InRange signed w t := by
        cases signed
        · simp [InRange]; lia
        · simp [InRange, hw rfl]; lia
      by_cases hr : InRange signed w t
      · simp only [t, hr, hrange.mpr hr, and_self, ↓reduceIte]
      · simp only [t, hr, show ¬ ((bif signed then -(2 ^ (w - 1) : Int) else 0) ≤ t ∧
          t ≤ _) from fun h => hr (hrange.mp h), ↓reduceIte]

theorem quietMask_toCore : ArchFloatCore.Bits.quietMask f.toCore = IEEEFloat.Bits.quietMask f := by
  unfold ArchFloatCore.Bits.quietMask IEEEFloat.Bits.quietMask Value.quietBit
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, toCore_mantissaBitsWithoutImplicit,
      Nat.shiftLeft_eq]; rfl

theorem quiet_toCore (a : IEEEFloat.Bits f) : ArchFloatCore.Bits.quiet (ofIEEE a) = ofIEEE
    (IEEEFloat.Bits.quiet a) := by
  unfold ArchFloatCore.Bits.quiet IEEEFloat.Bits.quiet ofIEEE; rw [quietMask_toCore]; rfl

private theorem qbit_lt : Value.quietBit f < 2 ^ f.fracBits := by
  have hfb : f.fracBits = f.fracBits - 1 + 1 := by unfold fracBits; have := hf.wf.2; lia
  unfold Value.quietBit; conv => rhs; rw [hfb, Nat.pow_succ]
  have := Nat.two_pow_pos (f.fracBits - 1); lia

omit hf in
private theorem ofF_max_toNat (s : Bool) {p : Nat} (hp : p < 2 ^ f.fracBits) :
    (IEEEFloat.Bits.ofFields (f :=
        f) s f.maxBExp p).toNat = ((if s then 1 else 0) * 2 ^ f.e + f.maxBExp) * 2 ^ f.fracBits +
        p := by
  unfold IEEEFloat.Bits.ofFields
  have hsh : (if s then 2 ^ (f.e + f.fracBits) else 0) + f.maxBExp * 2 ^ f.fracBits + p =
      ((if s then 1 else 0) * 2 ^ f.e + f.maxBExp) * 2 ^ f.fracBits + p := by
        cases s <;> simp [Nat.add_mul, Nat.pow_add]
  have hlt : ((if s then 1 else 0) * 2 ^ f.e + f.maxBExp) * 2 ^ f.fracBits + p < 2 ^ f.width := by
    unfold width maxBExp
    have h1 : (if s then 1 else 0) * 2 ^ f.e + (2 ^ f.e - 1) + 1 ≤ 2 ^ (1 + f.e) := by
      have := Nat.two_pow_pos f.e; cases s <;> simp [Nat.pow_add] <;> lia
    have h2 := Nat.mul_le_mul_right (2 ^ f.fracBits) h1;
        rw [← Nat.pow_add, Nat.add_mul _ 1, Nat.one_mul] at h2; lia
  rw [BitVec.toNat_ofNat, hsh, Nat.mod_eq_of_lt hlt]

omit hf in
private theorem inf_or_nan (s : Bool) {p : Nat} (hp : p < 2 ^ f.fracBits) :
    Spec.inf f s ||| BitVec.ofNat f.width p = encode (Value.nan s p) := by
  apply BitVec.eq_of_toNat_eq
  have hpw : p < 2 ^ f.width := Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide)
      (by unfold width; lia))
  have hinf : (Spec.inf f s).toNat = ((if s then 1 else 0) * 2 ^ f.e + f.maxBExp) * 2 ^
      f.fracBits := by
    unfold Spec.inf; rw [encode_eq_encodeFields]; unfold encodeFields;
        simpa using ofF_max_toNat s (Nat.two_pow_pos f.fracBits)
  have hnan : (encode (Value.nan s p : Value f)).toNat = ((if s then 1 else 0) * 2 ^ f.e +
      f.maxBExp) * 2 ^ f.fracBits + p := by
    rw [encode_eq_encodeFields]; exact ofF_max_toNat s hp
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpw, hinf, hnan]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.mul_comm _ (2 ^ f.fracBits), Nat.testBit_two_pow_mul_add _ hp]
  by_cases hi : i < f.fracBits
  · simp [hi, show ¬ f.fracBits ≤ i by lia, Nat.testBit_two_pow_mul]
  · have hge : f.fracBits ≤ i := by lia
    simp [hi, hge, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right
        (by decide) hge)), Nat.testBit_two_pow_mul]

theorem defaultNaN_toCore (s : Bool) :
    ArchFloatCore.Bits.defaultNaN f.toCore s = ofIEEE (encode (Value.nan s (Value.quietBit f))) :=
        by
  unfold ArchFloatCore.Bits.defaultNaN; rw [inf_toCore, quietMask_toCore]
  exact congrArg ofIEEE (inf_or_nan s qbit_lt)

theorem x86DefaultNaN_toCore : ArchFloatCore.Bits.defaultNaN f.toCore true = ofIEEE
    (X86Float.NaN.default f) := defaultNaN_toCore true
theorem a64DefaultNaN_toCore : ArchFloatCore.Bits.defaultNaN f.toCore false = ofIEEE
    (AArch64Float.defaultNaN f) := defaultNaN_toCore false

theorem convertNaN_toCore {src dst : IEEEFloat.Format} [hsrc : src.IsWF] [hdst : dst.IsWF] (a :
    IEEEFloat.Bits src) :
    ArchFloatCore.Bits.convertNaN src.toCore dst.toCore (ofIEEE a) = ofIEEE (X86Float.NaN.convert
        src dst a).1 := by
  unfold ArchFloatCore.Bits.convertNaN X86Float.NaN.convert
  rw [mant_toNat_eq_frac, sign_toCore, inf_toCore]; simp only [toCore_mantissaBitsWithoutImplicit]
  have hfl : a.frac < 2 ^ src.fracBits := Core.toNat_unpackMantissa a ▸ (ofIEEE a).mant.isLt
  have hm' : (if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
      else a.frac / 2 ^ (src.fracBits - dst.fracBits)) < 2 ^ dst.fracBits := by
    split
    · rename_i hle; exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hfl (Nat.two_pow_pos _))
        (by rw [← Nat.pow_add, Nat.add_sub_cancel' hle])
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel'
        (by lia)]; exact hfl
  exact congrArg ofIEEE (inf_or_nan a.sign (Nat.or_lt_two_pow hm' qbit_lt))

theorem a64ConvertNaN_toCore {src dst : IEEEFloat.Format} [hsrc : src.IsWF] [hdst : dst.IsWF] (dn :
    Bool) (a : IEEEFloat.Bits src) :
    (if dn then ArchFloatCore.Bits.defaultNaN dst.toCore false else ArchFloatCore.Bits.convertNaN
        src.toCore dst.toCore (ofIEEE a)) =
      ofIEEE (AArch64Float.convertNaN dn src dst a).1 := by
  cases dn
  · simpa [AArch64Float.convertNaN, X86Float.NaN.convert] using convertNaN_toCore a
  · simp [AArch64Float.convertNaN, a64DefaultNaN_toCore]

end CoreRounding

end ArchFloatHardwareEquiv

end
