/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice
public import Kraken.Float.ArchFloatCore
public import Kraken.Float.NondetExactBridge

/-!
# Magic-Constant Fast Rounding (`(x + M) - M`) & `libm` Argument Reduction

Formal verification of `(x + M) - M` under `RNEPortaFloat`, its `libm` half-period
argument reduction corollary, and a separation counterexample under `RTZ`/`RDN`.
-/

@[expose] public section

namespace MagicRound

open Float.Model
open NondetFloatCore (Bits F32 F64 Val Ideal WP Representable emin emax minNormal maxFinite)
open NondetExactBridge (packBits packBits_fields packBits_ofNat_toRat? bias_pos two_pow_expBits
  bits_val_zero bits_toRat?_zero bits_neg_fields bits_neg_toRat? bits_val_sign_eq
  bits_toRat?_eq_some_iff bits_toRat?_sign_bound minExponent_eq rat_zpow_pos rat_zpow_mono
  rat_pow2_mul)
open RNEPortaFloat (intRoundRNE Rounds Overflows signRNE)
open ArchFloatCore (Mode RoundsMode OverflowsToInf SignExact realizeMode)

/-! ## Definitions -/

/-- Magic rounding constant `3 * 2^(p - 2)` (`1.5 * 2^52` for `F64`, `1.5 * 2^23` for `F32`). -/
def magicConst (f : Format) : Rat :=
  3 * (2 : Rat) ^ (f.mantissaBits - 2)

/-- Two-operation magic-constant fast rounding `(x + m) - m` in `RNEPortaFloat`. -/
def magicRoundProg {f : Format} (x m : Bits f) (Q : Bits f → Prop) : Prop :=
  RNEPortaFloat.add x m fun s => RNEPortaFloat.sub s m Q

/-- Two-operation `(x + m) - m` under an arbitrary `ArchFloatCore.Mode` (no flushing). -/
def magicRoundModeProg (rm : Mode) {f : Format} (x m : Bits f) (Q : Bits f → Prop) : Prop :=
  realizeMode f rm false false (ArchFloatCore.Bits.defaultNaN f false) (x.val.add m.val) fun s =>
  realizeMode f rm false false (ArchFloatCore.Bits.defaultNaN f false) (s.val.add m.neg.val) Q

/-! ## Private Helpers -/

section Helpers

private theorem rat_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by
  rw [Rat.natCast_pow]; rfl

private theorem rat_natCast_sub {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - b := by
  have := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel h)
  rw [Rat.natCast_add] at this; grind

private theorem two_pow_pred_mul (n : Nat) (h : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  match n, h with
  | k + 1, _ => rw [Nat.pow_succ, Nat.mul_comm]; rfl

private theorem mantBits_sub_two (f : Format) :
    f.mantissaBits - 2 = f.mantissaBitsWithoutImplicit - 1 := by unfold Format.mantissaBits; omega

private theorem mantBits_eq_succ (f : Format) :
    f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by unfold Format.mantissaBits; omega

private theorem rat_two_pow_double {p : Nat} (h : 1 ≤ p) :
    (2 : Rat) ^ p = 2 * (2 : Rat) ^ (p - 1) := by
  rw [← rat_two_pow, ← rat_two_pow, two_pow_pred_mul p h, Rat.natCast_mul]; rfl

private theorem rat_two_pow_quad {p : Nat} (h : 1 ≤ p) :
    (2 : Rat) ^ (p + 1) = 4 * (2 : Rat) ^ (p - 1) := by
  rw [← rat_two_pow, ← rat_two_pow, show 2 ^ (p + 1) = 4 * 2 ^ (p - 1) by
    rw [Nat.pow_succ, two_pow_pred_mul p h]; omega, Rat.natCast_mul]; rfl

private theorem magicConst_eq (f : Format) :
    magicConst f = 3 * (2 : Rat) ^ (f.mantissaBitsWithoutImplicit - 1) := by
  unfold magicConst; rw [mantBits_sub_two]

private abbrev packNorm (f : Format) (s : Bool) (e m : Nat) : Bits f :=
  packBits f s (BitVec.ofNat f.exponentBits e) (BitVec.ofNat f.mantissaBitsWithoutImplicit m)

private theorem packNorm_val {f : Format} (s : Bool) {e m : Nat}
    (he0 : e ≠ 0) (he : e < 2 ^ f.exponentBits - 1)
    (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    (packNorm f s e m).val = .fin s (let mag : Rat :=
      ((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
        (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)
      if s then -mag else mag) := by
  have htr := packBits_ofNat_toRat? f s he hm; simp only [he0, ↓reduceIte] at htr
  have hv := bits_toRat?_eq_some_iff.mp htr; rwa [(packBits_fields f s _ _).1] at hv

private theorem packUnitBinade_val {f : Format}
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias)
    {m : Nat} (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    (packNorm f false (f.exponentBias + f.mantissaBitsWithoutImplicit) m).val =
      .fin false ((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) := by
  have := bias_pos f; have := two_pow_expBits f
  have hv := packNorm_val false (e := f.exponentBias + f.mantissaBitsWithoutImplicit)
    (by omega) (by omega) hm
  simp only [Bool.false_eq_true, ↓reduceIte,
    show ((f.exponentBias + f.mantissaBitsWithoutImplicit : Nat) : Int) -
      f.exponentBias - f.mantissaBitsWithoutImplicit = 0 by omega,
    Rat.zpow_zero, Rat.mul_one] at hv
  exact hv

private theorem bits_val_neg_fin {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) : a.neg.val = .fin (!s) (-q) := by
  have hv := bits_toRat?_eq_some_iff.mp
    (bits_neg_toRat? (show a.toRat? = some q by simp [Bits.toRat?, h]))
  rwa [(bits_neg_fields a).1, bits_val_sign_eq h] at hv

private theorem maxFinite_ge_two_pow_succ {f : Format}
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias) :
    (2 : Rat) ^ f.mantissaBits - 1 ≤ maxFinite f := by
  unfold maxFinite emax
  have hm := Rat.mul_le_mul_of_nonneg_left
    (show (1 : Rat) ≤ (2 : Rat) ^ ((f.exponentBias : Int) - f.mantissaBitsWithoutImplicit) by
      simpa using rat_zpow_mono (e1 := 0) (by omega))
    (Rat.natCast_nonneg (a := 2 ^ f.mantissaBits - 1))
  rw [Rat.mul_one] at hm
  rwa [← show ((2 ^ f.mantissaBits - 1 : Nat) : Rat) = (2 : Rat) ^ f.mantissaBits - 1 by
    rw [rat_natCast_sub Nat.one_le_two_pow, rat_two_pow]; rfl]

private theorem not_overflows_of_le_maxFinite {f : Format} {q : Rat}
    (h : q.abs ≤ maxFinite f) : ¬ Overflows f q := by
  unfold Overflows RNEPortaFloat.halfMaxUlp
  have := rat_zpow_pos (emax f - f.mantissaBitsWithoutImplicit - 1); grind

private theorem not_overflowsToInf_rtz_rdn {f : Format}
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias)
    {rm : Mode} (hrm : rm = .rtz ∨ rm = .rdn) {q : Rat} (hq : 0 ≤ q) :
    ¬ OverflowsToInf f rm q := by
  rcases hrm with rfl | rfl
  · simp [OverflowsToInf]
  · simp only [OverflowsToInf]
    have := maxFinite_ge_two_pow_succ hbias
    have : (2 : Rat) ≤ (2 : Rat) ^ f.mantissaBits := by
      rw [← rat_two_pow]
      exact Rat.natCast_le_natCast.mpr (by
        have := f.hm; rw [mantBits_eq_succ]
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega : 1 ≤ f.mantissaBitsWithoutImplicit + 1))
    grind

private theorem representable_in_unit_binade_is_int {f : Format} {y : Rat}
    (hrep : Representable f y)
    (hlo : (2 : Rat) ^ f.mantissaBitsWithoutImplicit < y)
    (hhi : y < (2 : Rat) ^ (f.mantissaBitsWithoutImplicit + 1)) :
    ∃ n : Nat, y = n := by
  let p := f.mantissaBitsWithoutImplicit
  obtain ⟨b, hb⟩ := hrep
  have hval := bits_toRat?_eq_some_iff.mp hb
  have : (0 : Rat) < (2 : Rat) ^ p := by rw [← Rat.zpow_natCast]; exact rat_zpow_pos _
  have hsign : b.sign = false := by
    have := bits_toRat?_sign_bound hb; cases hs : b.sign <;> simp_all <;> grind
  unfold Bits.val at hval
  split at hval
  · split at hval <;> simp at hval
  · rw [hsign] at hval; simp only [Bool.false_eq_true, ↓reduceIte] at hval
    have hy : y = if b.exp == 0#_ then (b.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
      else ((2 ^ p + b.mant.toNat : Nat) : Rat) *
        (2 : Rat) ^ ((b.exp.toNat : Int) - f.exponentBias - p) := by cases hval; rfl
    by_cases h0 : (b.exp == 0#_) = true
    · simp only [h0, ↓reduceIte] at hy
      have hsub : y < minNormal f := by
        rw [hy]
        have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr b.mant.isLt)
          (rat_zpow_pos f.minExponent)
        rwa [rat_pow2_mul,
          show (p : Int) + f.minExponent = emin f by rw [minExponent_eq]; omega] at this
      have : minNormal f ≤ 1 := by
        unfold minNormal emin; have := bias_pos f
        simpa using rat_zpow_mono (e1 := 1 - f.exponentBias) (e2 := 0) (by omega)
      have : (1 : Rat) ≤ (2 : Rat) ^ p := by
        rw [← rat_two_pow]; exact Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
      grind
    · simp only [h0] at hy
      let e : Int := (b.exp.toNat : Int) - f.exponentBias
      have he_lo : (2 : Rat) ^ e ≤ y := by
        rw [hy]
        have := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (Nat.le_add_right (2 ^ p) b.mant.toNat))
          (Rat.le_of_lt (rat_zpow_pos (e - p)))
        rwa [rat_pow2_mul, show (p : Int) + (e - p) = e by omega] at this
      have he_hi : y < (2 : Rat) ^ (e + 1) := by
        rw [hy]
        have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by
          rw [Nat.pow_succ, Nat.mul_two]; have := b.mant.isLt; dsimp [p] at *; omega :
          2 ^ p + b.mant.toNat < 2 ^ (p + 1))) (rat_zpow_pos (e - p))
        rwa [rat_pow2_mul, show ((p + 1 : Nat) : Int) + (e - p) = e + 1 by omega] at this
      have hep : e = p := by
        by_cases hlt : e < p
        · have := rat_zpow_mono (show e + 1 ≤ p by omega); rw [Rat.zpow_natCast] at this; grind
        · by_cases hgt : (p : Int) < e
          · have := rat_zpow_mono (show ((p + 1 : Nat) : Int) ≤ e by omega)
            rw [Rat.zpow_natCast] at this; grind
          · omega
      exact ⟨2 ^ p + b.mant.toNat, by
        rw [hy, show (b.exp.toNat : Int) - f.exponentBias - p = 0 by omega]; simp⟩

private theorem int_representable_exact {f : Format}
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias)
    {k : Int} (hk : k.natAbs < 2 ^ f.mantissaBits) :
    ∃ r : Bits f, r.val = .fin (decide (k < 0)) k := by
  let p := f.mantissaBitsWithoutImplicit
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨Bits.zero f false, by simpa using bits_val_zero f false⟩
  · let n := k.natAbs
    have hn_pos : 0 < n := Int.natAbs_pos.mpr hk0
    have hn_lt : n < 2 ^ (p + 1) := by rw [← mantBits_eq_succ]; exact hk
    let e0 := Nat.log2 n
    have he0_lo : 2 ^ e0 ≤ n := Nat.log2_self_le (by omega)
    have he0_hi : n < 2 ^ (e0 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self e0)
    have he0_le : e0 ≤ p := by
      by_cases h : e0 ≤ p
      · exact h
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show p + 1 ≤ e0 by omega); omega
    let sh := p - e0; let sig := n * 2 ^ sh
    have hsig_lo : 2 ^ p ≤ sig := by
      have := Nat.mul_le_mul_right (2 ^ sh) he0_lo
      rwa [← Nat.pow_add, show e0 + sh = p by omega] at this
    have hsig_hi : sig < 2 ^ (p + 1) := by
      have := Nat.mul_lt_mul_of_pos_right he0_hi (Nat.two_pow_pos sh)
      rwa [← Nat.pow_add, show e0 + 1 + sh = p + 1 by omega] at this
    have hm_lt : sig - 2 ^ p < 2 ^ p := by rw [Nat.pow_succ, Nat.mul_two] at hsig_hi; omega
    have := two_pow_expBits f; have := bias_pos f
    refine ⟨packNorm f (decide (k < 0)) (f.exponentBias + e0) (sig - 2 ^ p), ?_⟩
    rw [packNorm_val (decide (k < 0)) (by omega) (by omega) hm_lt]
    have hmag : ((2 ^ p + (sig - 2 ^ p) : Nat) : Rat) *
        (2 : Rat) ^ (((f.exponentBias + e0 : Nat) : Int) - f.exponentBias - p) = n := by
      rw [show 2 ^ p + (sig - 2 ^ p) = sig by omega, show sig = n * 2 ^ sh from rfl,
        Rat.natCast_mul, Rat.mul_assoc, rat_pow2_mul,
        show (sh : Int) + (((f.exponentBias + e0 : Nat) : Int) - f.exponentBias - p) = 0 by omega]
      simp
    congr 1; dsimp only; rw [hmag]
    by_cases hneg : k < 0
    · simp only [hneg, decide_true, ↓reduceIte]
      rw [show k = -(n : Int) by omega, Rat.intCast_neg, Rat.intCast_natCast]
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show k = (n : Int) by omega, Rat.intCast_natCast]

private theorem intRoundRNE_abs_le {q : Rat} {N : Nat} (hq : q.abs ≤ N) :
    (intRoundRNE q).natAbs ≤ N := by
  unfold intRoundRNE
  have := Rat.le_floor_iff.mp (Int.le_refl q.floor)
  have : -(N : Int) ≤ q.floor :=
    Rat.le_floor_iff.mpr (by rw [Rat.intCast_neg, Rat.intCast_natCast]; grind [Rat.abs])
  have : q.floor ≤ N := Rat.intCast_le_intCast.mp (by rw [Rat.intCast_natCast]; grind [Rat.abs])
  have hlt : (0 : Rat) < q - q.floor → q.floor < N := fun hp => by
    by_cases h : q.floor < N
    · exact h
    · have heq : q.floor = N := by omega
      rw [heq, Rat.intCast_natCast] at hp; grind [Rat.abs]
  dsimp only
  split <;> (try split) <;> (try split) <;> first | omega | (have := hlt (by grind); omega)

private theorem rne_rounds_unique {f : Format} {q : Rat} {zs : Option Bool} {r1 r2 : Bits f}
    (h1 : Rounds f q zs r1) (h2 : Rounds f q zs r2) : r1 = r2 := by
  rw [RNEPortaFloatLattice.rounds_iff_eval] at h1 h2; exact h1.trans h2.symm

private theorem realize_mono {f : Format} {id : Ideal} {Q Q' : Bits f → Prop}
    (h : ∀ r, Q r → Q' r) : RNEPortaFloat.realize f id Q → RNEPortaFloat.realize f id Q' := by
  cases id <;> simp only [RNEPortaFloat.realize, NondetFloatCore.qnan]
  all_goals first | exact h _ | exact fun hQ r hr => h r (hQ r hr)

end Helpers

/-! ## Part 1: Magic-Constant Representability & Fast Rounding (`RNEPortaFloat`) -/

/-- `magicConst f = 3 * 2^(f.mantissaBits - 2)` is exactly representable as a positive
normal float whenever `3 ≤ f.mantissaBits` and `f.mantissaBitsWithoutImplicit ≤ f.exponentBias`. -/
theorem magicConst_representable {f : Format}
    (hmb : 3 ≤ f.mantissaBits)
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias) :
    ∃ m : Bits f, m.val = .fin false (magicConst f) := by
  let p := f.mantissaBitsWithoutImplicit
  have hp2 : 2 ≤ p := by unfold Format.mantissaBits at hmb; omega
  refine ⟨packNorm f false (f.exponentBias + p) (2 ^ (p - 1)), ?_⟩
  rw [packUnitBinade_val hbias (Nat.pow_lt_pow_right (by decide) (by omega)), magicConst_eq]
  have := two_pow_pred_mul p (by omega)
  rw [show 2 ^ p + 2 ^ (p - 1) = 3 * 2 ^ (p - 1) by omega, Rat.natCast_mul, rat_two_pow]; rfl

/-- RNE integer rounding error is at most `1 / 2`: `|q - intRoundRNE q| ≤ 1 / 2`. -/
theorem magicRound_error_half (q : Rat) :
    (q - (intRoundRNE q : Rat)).abs ≤ 1 / 2 := by
  unfold intRoundRNE
  have := Rat.le_floor_iff.mp (Int.le_refl q.floor)
  have : q < ((q.floor + 1 : Int) : Rat) := by simpa [Rat.intCast_add] using Rat.lt_floor_add_one q
  dsimp only
  split <;> (try split) <;> (try split) <;>
    (try rw [Rat.intCast_add, Rat.intCast_one]) <;> grind [Rat.abs]

/-- **Magic-Constant Fast Rounding Theorem (`RNEPortaFloat`)**:
for any finite `x : Bits f` with `|xv| ≤ 2^(f.mantissaBits - 2) - 1` and
`m : Bits f` encoding `magicConst f = 3 * 2^(f.mantissaBits - 2)`,
`(x + m) - m` under `RNEPortaFloat` produces a finite float whose rational value is
**exactly** `(RNEPortaFloat.intRoundRNE xv : Rat)`. -/
theorem magicRound_exact {f : Format}
    (hmb : 3 ≤ f.mantissaBits)
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias)
    {x m : Bits f} {sx : Bool} {xv : Rat}
    (hx : x.val = .fin sx xv)
    (hm : m.val = .fin false (magicConst f))
    (hbound : xv.abs ≤ (2 : Rat) ^ (f.mantissaBits - 2) - 1) :
    magicRoundProg x m
      (fun r => r.val = .fin (decide (intRoundRNE xv < 0)) (intRoundRNE xv : Rat)) := by
  let p := f.mantissaBitsWithoutImplicit
  have hp2 : 2 ≤ p := by unfold Format.mantissaBits at hmb; omega
  let k := intRoundRNE xv; let M := magicConst f
  have hM : M = 3 * (2 : Rat) ^ (p - 1) := magicConst_eq f
  have h2p := rat_two_pow_double (p := p) (by omega)
  have h2p1 := rat_two_pow_quad (p := p) (by omega)
  have hb' : xv.abs ≤ (2 : Rat) ^ (p - 1) - 1 := by rwa [mantBits_sub_two] at hbound
  have hk_b : k.natAbs ≤ 2 ^ (p - 1) - 1 :=
    intRoundRNE_abs_le (by rw [rat_natCast_sub Nat.one_le_two_pow, rat_two_pow]; exact hb')
  have h1p : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  let m0 := (((2 ^ (p - 1) : Nat) : Int) + k).toNat
  have hm0_eq : (m0 : Int) = ((2 ^ (p - 1) : Nat) : Int) + k := by omega
  have hm0_lt : m0 < 2 ^ p := by
    have : ((2 ^ p : Nat) : Int) = 2 * ((2 ^ (p - 1) : Nat) : Int) := by
      rw [two_pow_pred_mul p (by omega), Int.natCast_mul]; rfl
    have := Int.le_natAbs (a := k); exact Int.ofNat_lt.mp (by omega)
  let s0 := packNorm f false (f.exponentBias + p) m0
  have hs0_val : s0.val = .fin false (M + k) := by
    rw [packUnitBinade_val hbias hm0_lt, Rat.natCast_add, rat_two_pow]
    have h1 := congrArg (fun z : Int => (z : Rat)) hm0_eq
    rw [Rat.intCast_natCast, Rat.intCast_add, Rat.intCast_natCast, rat_two_pow] at h1
    rw [h1, hM, h2p]; congr 1; grind
  have hs0_mod : s0.mant.toNat % 2 = 0 ↔ k % 2 = 0 := by
    rw [(packBits_fields f false _ _).2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm0_lt]
    have : ((2 ^ (p - 1) : Nat) : Int) = 2 * ((2 ^ (p - 2) : Nat) : Int) := by
      rw [two_pow_pred_mul (p - 1) (by omega), Int.natCast_mul]; rfl
    omega
  have : (0 : Rat) < (2 : Rat) ^ p := by rw [← Rat.zpow_natCast]; exact rat_zpow_pos _
  have hlo : (2 : Rat) ^ p + 1 ≤ xv + M := by rw [hM, h2p]; grind [Rat.abs]
  have hhi : xv + M ≤ (2 : Rat) ^ (p + 1) - 1 := by rw [hM, h2p1]; grind [Rat.abs]
  have hs0_r : ∀ zs, Rounds f (xv + M) zs s0 := fun zs => by
    unfold Rounds; rw [hs0_val]
    refine ⟨by unfold signRNE; grind,
      not_overflows_of_le_maxFinite (by
        have := maxFinite_ge_two_pow_succ hbias; rw [mantBits_eq_succ] at this; grind [Rat.abs]),
      fun y hy => ?_⟩
    have hd : (M + (k : Rat) - (xv + M)).abs = ((k : Rat) - xv).abs := by congr 1; grind
    have := magicRound_error_half xv
    by_cases hin : (2 : Rat) ^ p < y ∧ y < (2 : Rat) ^ (p + 1)
    · obtain ⟨n, rfl⟩ := representable_in_unit_binade_is_int hy hin.1 hin.2
      let MInt : Int := ((3 * 2 ^ (p - 1) : Nat) : Int)
      have hMI : (MInt : Rat) = M := by simp [MInt, hM]
      let j : Int := (n : Int) - MInt
      have hj : (n : Rat) - (xv + M) = (j : Rat) - xv := by
        dsimp [j]; rw [Rat.intCast_sub, Rat.intCast_natCast, hMI]; grind
      have him := (RNEPortaFloatLattice.intRoundRNE_iff_intRoundMode_rne xv k).mp rfl
      unfold ArchFloatCore.IntRoundMode at him; dsimp only at him; rw [hd, hj]
      refine ⟨him.1 j, fun heq hne => hs0_mod.mpr (him.2 j heq fun h => hne ?_)⟩
      have : (n : Rat) = M + j := by
        dsimp [j]; rw [Rat.intCast_sub, Rat.intCast_natCast, hMI]; grind
      rw [this, h]
    · rw [hd]; grind [Rat.abs]
  unfold magicRoundProg RNEPortaFloat.sub; unfold RNEPortaFloat.add RNEPortaFloat.realize
  rw [hx, hm]; dsimp only [Val.add]; intro s hs
  rw [rne_rounds_unique hs (hs0_r _), hs0_val, bits_val_neg_fin hm]; dsimp only [Val.add]
  rw [show M + (k : Rat) + -M = k by grind]
  have hk_lt : k.natAbs < 2 ^ f.mantissaBits := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show p - 1 < f.mantissaBits by rw [mantBits_eq_succ]; omega)
    omega
  obtain ⟨r0, hr0⟩ := int_representable_exact hbias hk_lt
  have hsg : decide (k < 0) = signRNE k none := by
    unfold signRNE
    by_cases hn : k < 0
    · simp [hn, show (k : Rat) < 0 by simpa using Rat.intCast_lt_intCast.mpr hn]
    · have : (0 : Rat) ≤ k := by
        simpa using Rat.intCast_le_intCast.mpr (show (0 : Int) ≤ k by omega)
      by_cases hp : 0 < k
      · simp [hn, show ¬ ((k : Rat) < 0) by grind,
          show (0 : Rat) < k by simpa using Rat.intCast_lt_intCast.mpr hp]
      · rw [show k = 0 by omega]; simp
  have hno : ¬ Overflows f k := not_overflows_of_le_maxFinite (by
    have := maxFinite_ge_two_pow_succ hbias
    have hka : (k : Rat).abs = k.natAbs := by
      by_cases h : k < 0
      · rw [show k = -(k.natAbs : Int) by omega, Rat.intCast_neg, Rat.intCast_natCast]
        grind [Rat.abs]
      · rw [show k = (k.natAbs : Int) by omega, Rat.intCast_natCast]; grind [Rat.abs]
    have hle := Rat.natCast_le_natCast.mpr (show k.natAbs ≤ 2 ^ f.mantissaBits - 1 by omega)
    rw [rat_natCast_sub Nat.one_le_two_pow, rat_two_pow] at hle; grind)
  intro r hr
  refine (rne_rounds_unique hr ?_).symm ▸ hr0
  unfold Rounds; rw [hr0, hsg]
  refine ⟨rfl, hno, fun y _ => ?_⟩
  simp only [Rat.sub_self, show (0 : Rat).abs = 0 by decide]
  exact ⟨Rat.abs_nonneg, fun h0 hne => absurd (by grind [Rat.abs]) hne⟩

/-- Concrete `F64` instantiation of `magicRound_exact` (`|xv| ≤ 2^51 - 1`, `M = 1.5 * 2^52`). -/
theorem magicRound_exact_f64 {x m : F64} {sx : Bool} {xv : Rat}
    (hx : x.val = .fin sx xv)
    (hm : m.val = .fin false (magicConst Format.binary64))
    (hbound : xv.abs ≤ (2 : Rat) ^ 51 - 1) :
    magicRoundProg x m
      (fun r => r.val = .fin (decide (intRoundRNE xv < 0)) (intRoundRNE xv : Rat)) :=
  magicRound_exact (by decide) (by decide) hx hm hbound

/-- Concrete `F32` instantiation of `magicRound_exact` (`|xv| ≤ 2^22 - 1`, `M = 1.5 * 2^23`). -/
theorem magicRound_exact_f32 {x m : F32} {sx : Bool} {xv : Rat}
    (hx : x.val = .fin sx xv)
    (hm : m.val = .fin false (magicConst Format.binary32))
    (hbound : xv.abs ≤ (2 : Rat) ^ 22 - 1) :
    magicRoundProg x m
      (fun r => r.val = .fin (decide (intRoundRNE xv < 0)) (intRoundRNE xv : Rat)) :=
  magicRound_exact (by decide) (by decide) hx hm hbound

/-! ## Part 2: `libm` Argument Reduction Corollary -/

/-- **`libm` Argument Reduction Half-Period Bound**:
for any period `c > 0` and `k = RNEPortaFloat.intRoundRNE (x / c)`,
the reduced argument `x - k * c` lies in `[-c / 2, c / 2]`. -/
theorem argReduce_half_period {x c : Rat} (hc : 0 < c) :
    (x - (intRoundRNE (x / c) : Rat) * c).abs ≤ c / 2 := by
  let k : Rat := intRoundRNE (x / c)
  have := magicRound_error_half (x / c)
  have hfac : (x / c - k) * c = x - k * c := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.div_mul_cancel (by grind),
      ← Rat.sub_eq_add_neg]
  have hlo := Rat.mul_le_mul_of_nonneg_right
    (show -(1 / 2 : Rat) ≤ x / c - k by grind [Rat.abs]) (Rat.le_of_lt hc)
  have hhi := Rat.mul_le_mul_of_nonneg_right
    (show x / c - k ≤ 1 / 2 by grind [Rat.abs]) (Rat.le_of_lt hc)
  rw [hfac] at hlo hhi; grind [Rat.abs]

/-- End-to-end `libm` argument reduction via `magicRoundProg`. -/
theorem magicRound_argReduce_half_period {f : Format}
    (hmb : 3 ≤ f.mantissaBits)
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias)
    {q m : Bits f} {sq : Bool} {x c : Rat}
    (hc : 0 < c)
    (hq : q.val = .fin sq (x / c))
    (hm : m.val = .fin false (magicConst f))
    (hbound : (x / c).abs ≤ (2 : Rat) ^ (f.mantissaBits - 2) - 1) :
    magicRoundProg q m
      (fun r => ∃ (sr : Bool) (k : Int),
        r.val = .fin sr (k : Rat) ∧ (x - (k : Rat) * c).abs ≤ c / 2) := by
  have h := magicRound_exact hmb hbias hq hm hbound
  unfold magicRoundProg RNEPortaFloat.sub RNEPortaFloat.add at h ⊢
  exact realize_mono (fun _ => realize_mono fun _ hr => ⟨_, _, hr, argReduce_half_period hc⟩) h

/-! ## Part 3: Necessity of RNE (Separation Counterexample under `RTZ` and `RDN`) -/

/-- `3 / 4 = 0.75` is representable whenever `3 ≤ f.mantissaBits` and
`f.mantissaBitsWithoutImplicit ≤ f.exponentBias`. -/
theorem three_quarters_representable {f : Format}
    (hmb : 3 ≤ f.mantissaBits)
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias) :
    ∃ x : Bits f, x.val = .fin false (3 / 4) := by
  let p := f.mantissaBitsWithoutImplicit
  have hp2 : 2 ≤ p := by unfold Format.mantissaBits at hmb; omega
  have := two_pow_expBits f; have := bias_pos f
  refine ⟨packNorm f false (f.exponentBias - 1) (2 ^ (p - 1)), ?_⟩
  rw [packNorm_val false (by omega) (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have := two_pow_pred_mul p (by omega)
  rw [show 2 ^ p + 2 ^ (p - 1) = 3 * 2 ^ (p - 1) by omega, Rat.natCast_mul, Rat.mul_assoc,
    rat_pow2_mul,
    show ((p - 1 : Nat) : Int) +
      (((f.exponentBias - 1 : Nat) : Int) - f.exponentBias - p) = -2 by omega,
    show (2 : Rat) ^ (-2 : Int) = 1 / 4 by
      rw [show (-2 : Int) = -(2 : Nat) from rfl, Rat.zpow_neg, Rat.zpow_natCast]; grind,
    Rat.natCast_ofNat]
  grind

/-- Under `.rtz` or `.rdn`, rounding `3/4 + magicConst f` yields `magicConst f`. -/
theorem magicAdd_three_quarters_rtz_rdn {f : Format}
    (hmb : 3 ≤ f.mantissaBits)
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias)
    {rm : Mode} (hrm : rm = .rtz ∨ rm = .rdn)
    {zs : Option Bool} {s : Bits f}
    (hs : RoundsMode f rm ((3 / 4 : Rat) + magicConst f) zs s) :
    s.val = .fin false (magicConst f) := by
  let p := f.mantissaBitsWithoutImplicit
  have hp2 : 2 ≤ p := by unfold Format.mantissaBits at hmb; omega
  let M := magicConst f
  have hM : M = 3 * (2 : Rat) ^ (p - 1) := magicConst_eq f
  have h2p := rat_two_pow_double (p := p) (by omega)
  have h2p1 := rat_two_pow_quad (p := p) (by omega)
  have : (2 : Rat) ≤ (2 : Rat) ^ (p - 1) := by
    rw [← rat_two_pow]; exact Rat.natCast_le_natCast.mpr (by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p - 1))
  obtain ⟨m, hm⟩ := magicConst_representable hmb hbias
  have hM_rep : Representable f M := ⟨m, by simp [Bits.toRat?, hm, M]⟩
  unfold RoundsMode at hs
  cases hval : s.val with
  | nan => simp [hval] at hs
  | inf sg =>
    rw [hval] at hs
    exact absurd hs.2 (not_overflowsToInf_rtz_rdn hbias hrm (by rw [magicConst_eq]; grind))
  | fin sg sv =>
    rw [hval] at hs
    have hsg : sg = false := by have := hs.1; unfold SignExact at this; grind
    have htr : s.toRat? = some sv := by simp [Bits.toRat?, hval]
    have hb : M ≤ sv ∧ sv ≤ (3 / 4 : Rat) + M := by
      rcases hrm with rfl | rfl
      · have hnn : 0 ≤ sv := by
          have := bits_toRat?_sign_bound htr; rwa [bits_val_sign_eq hval, hsg] at this
        have := hs.2.2.2 M hM_rep (by grind [Rat.abs]); have := hs.2.2.1; grind [Rat.abs]
      · exact ⟨hs.2.2.2 M hM_rep (by grind), hs.2.2.1⟩
    obtain ⟨n, hn⟩ := representable_in_unit_binade_is_int (y := sv) ⟨s, htr⟩
      (by rw [h2p]; rw [hM] at hb; grind) (by rw [h2p1]; rw [hM] at hb; grind)
    let MNat := 3 * 2 ^ (p - 1)
    have hMN : (MNat : Rat) = M := by dsimp [MNat]; rw [hM, Rat.natCast_mul, rat_two_pow]; rfl
    have : MNat ≤ n := Rat.natCast_le_natCast.mp (by rw [hMN, ← hn]; exact hb.1)
    have : n < MNat + 1 := Rat.natCast_lt_natCast.mp
      (by rw [Rat.natCast_add, hMN, ← hn]; simp; grind)
    rw [hsg, hn, show n = MNat by omega, hMN]

private theorem intRoundRNE_three_quarters : intRoundRNE (3 / 4) = 1 := by
  have hfl : (3 / 4 : Rat).floor = 0 := by
    have : (0 : Int) ≤ (3 / 4 : Rat).floor := Rat.le_floor_iff.mpr (by grind)
    have := Rat.le_floor_iff.mp (Int.le_refl (3 / 4 : Rat).floor)
    by_cases h : (3 / 4 : Rat).floor < 1
    · omega
    · have : (1 : Rat) ≤ (3 / 4 : Rat).floor := by
        simpa using Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ (3 / 4 : Rat).floor by omega)
      grind
  unfold intRoundRNE; rw [hfl]; dsimp only
  rw [show (3 / 4 : Rat) - ((0 : Int) : Rat) = 3 / 4 by grind]
  simp [show ¬ ((3 / 4 : Rat) < 1 / 2) by grind, show (1 / 2 : Rat) < 3 / 4 by grind]

/-- **Necessity of RNE (Format-Generic Separation Counterexample)**:
under `.rtz` or `.rdn`, at `x = 3 / 4`, `(x + M) - M` rounds to `0` instead of `1`,
giving `|3 / 4 - 0| = 3 / 4 > 1 / 2`. -/
theorem magicRound_fails_rtz_rdn {f : Format}
    (hmb : 3 ≤ f.mantissaBits)
    (hbias : f.mantissaBitsWithoutImplicit ≤ f.exponentBias)
    {rm : Mode} (hrm : rm = .rtz ∨ rm = .rdn) :
    ∃ x m : Bits f,
      x.val = .fin false (3 / 4) ∧
      m.val = .fin false (magicConst f) ∧
      intRoundRNE (3 / 4) = 1 ∧
      magicRoundModeProg rm x m (fun r => r.toRat? = some 0 ∧ ((3 / 4 : Rat) - 0).abs > 1 / 2) := by
  obtain ⟨x, hx⟩ := three_quarters_representable hmb hbias
  obtain ⟨m, hm⟩ := magicConst_representable hmb hbias
  refine ⟨x, m, hx, hm, intRoundRNE_three_quarters, ?_⟩
  unfold magicRoundModeProg realizeMode; rw [hx, hm]; dsimp only [Val.add]
  intro s hs
  rw [magicAdd_three_quarters_rtz_rdn hmb hbias hrm
      (by simpa [ArchFloatCore.RoundsWithFlush] using hs),
    bits_val_neg_fin hm]; dsimp only [Val.add]
  intro r hr
  have hr_rm : RoundsMode f rm 0 none r := by
    rw [show magicConst f + -magicConst f = 0 by grind] at hr
    simpa [ArchFloatCore.RoundsWithFlush] using hr
  unfold RoundsMode at hr_rm
  cases hrval : r.val with
  | nan => simp [hrval] at hr_rm
  | inf sg =>
    rw [hrval] at hr_rm
    exact absurd hr_rm.2 (not_overflowsToInf_rtz_rdn hbias hrm (by decide))
  | fin sg rv =>
    rw [hrval] at hr_rm
    have hrv0 : rv = 0 := by
      rcases hrm with rfl | rfl
      · have := hr_rm.2.2.1; grind [Rat.abs]
      · have := hr_rm.2.2.1
        have := hr_rm.2.2.2 0 ⟨Bits.zero f false, bits_toRat?_zero f false⟩ Rat.le_refl; grind
    exact ⟨by simp [Bits.toRat?, hrval, hrv0], by grind [Rat.abs]⟩

/-- Concrete `F64` separation counterexample under `RTZ`. -/
theorem magicRound_fails_rtz_f64 :
    ∃ x m : F64,
      x.val = .fin false (3 / 4) ∧ m.val = .fin false (magicConst Format.binary64) ∧
      intRoundRNE (3 / 4) = 1 ∧
      magicRoundModeProg .rtz x m (fun r => r.toRat? = some 0 ∧ ((3 / 4 : Rat) - 0).abs > 1 / 2) :=
  magicRound_fails_rtz_rdn (by decide) (by decide) (.inl rfl)

/-- Concrete `F64` separation counterexample under `RDN`. -/
theorem magicRound_fails_rdn_f64 :
    ∃ x m : F64,
      x.val = .fin false (3 / 4) ∧ m.val = .fin false (magicConst Format.binary64) ∧
      intRoundRNE (3 / 4) = 1 ∧
      magicRoundModeProg .rdn x m (fun r => r.toRat? = some 0 ∧ ((3 / 4 : Rat) - 0).abs > 1 / 2) :=
  magicRound_fails_rtz_rdn (by decide) (by decide) (.inr rfl)

/-- Concrete `F32` separation counterexample under `RTZ`. -/
theorem magicRound_fails_rtz_f32 :
    ∃ x m : F32,
      x.val = .fin false (3 / 4) ∧ m.val = .fin false (magicConst Format.binary32) ∧
      intRoundRNE (3 / 4) = 1 ∧
      magicRoundModeProg .rtz x m (fun r => r.toRat? = some 0 ∧ ((3 / 4 : Rat) - 0).abs > 1 / 2) :=
  magicRound_fails_rtz_rdn (by decide) (by decide) (.inl rfl)

/-- Concrete `F32` separation counterexample under `RDN`. -/
theorem magicRound_fails_rdn_f32 :
    ∃ x m : F32,
      x.val = .fin false (3 / 4) ∧ m.val = .fin false (magicConst Format.binary32) ∧
      intRoundRNE (3 / 4) = 1 ∧
      magicRoundModeProg .rdn x m (fun r => r.toRat? = some 0 ∧ ((3 / 4 : Rat) - 0).abs > 1 / 2) :=
  magicRound_fails_rtz_rdn (by decide) (by decide) (.inr rfl)

end MagicRound

end
