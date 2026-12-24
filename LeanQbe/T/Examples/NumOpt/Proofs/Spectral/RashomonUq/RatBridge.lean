/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.RatBridge`: Pure-`Rat` → `[OrderedExpLogField R]` Lift

Decouples all FrameCalc V2 WP proofs (`IvLn`, `IvExpNeg`, `Dedup`, `Ebic`, `BoltzmannPips`,
`Entry`) from universe-polymorphic `[OrderedExpLogField R]` instances:
1. Pure-`Rat` interval predicates (`LnBracket`, `ExpNegBracket`, `LogBinomBracket`, `EbicBracket`,
   `TailStepRat`, `RuqRatCert`) live in `Prop` with zero universe parameters, so `SpecEntry`,
   `Env`, `QbeUnit`, and `NativeProc` stay completely monomorphic.
2. Universal sound lift theorems (`lnBracket_sound`, `expNegBracket_sound`, `logBinomBracket_sound`,
   `ebicBracket_sound`, `ruqRatCert_to_witness`) lift any `RuqRatCert P C O` into
   `RuqCheckWitness.{u} P C O` across **every** universe `u` and **every** `[OrderedExpLogField R]`
   (`<= std3`, `0` sorry)!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq

/-! ### Private `Rat` & `[ArchimedeanField R]` Micro-Kit -/

private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  fun h0 => Rat.not_le.mpr h (h0 ▸ Rat.le_refl)

private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1

private theorem r_sub_nonpos {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1

private theorem r_sub_pos {a b : Rat} (h : a < b) : 0 < b - a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := Rat.add_le_add_right (c := a).mpr hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)

private theorem r_add_pos_of_pos_nn {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have hle : a ≤ a + b := by
    have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h
  exact r_lt_of_lt_of_le ha hle

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_div_mul_assoc (a b c : Rat) : a / b * c = a * c / b := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ c, ← Rat.mul_assoc]

private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 :=
  rat_div_nonneg (by decide) (by decide)

private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)]

private theorem foldl_range_succ.{v} {α : Type v} (f : α → Nat → α) (init : α) (m : Nat) :
    (List.range (m + 1)).foldl f init = f ((List.range m).foldl f init) m := by
  rw [List.range_succ, List.foldl_append]; rfl

private theorem ratPow_mono_nonneg {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) :
    ratPow a k ≤ ratPow b k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratPow_succ, ratPow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ih ha)
      (Rat.mul_le_mul_of_nonneg_right hab (ratPow_nonneg (Rat.le_trans ha hab) k))

section ArchKit

variable {R : Type u} [ArchimedeanField R]

private theorem af_ne_of_pos {a : R} (h : 0 < a) : a ≠ 0 :=
  fun h0 => (lt_iff_le_not_le.mp h).2 (h0 ▸ le_refl (0 : R))

private theorem af_not_le_of_lt {a b : R} (h : a < b) : ¬(b ≤ a) :=
  (lt_iff_le_not_le.mp h).2

private theorem af_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩

private theorem af_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt h1) h2,
    fun hca => af_not_le_of_lt h1 (le_trans h2 hca)⟩

private theorem af_neg_zero : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])

private theorem af_neg_neg (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])

private theorem af_neg_add (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, add_assoc a b (-a + -b), ← add_assoc b (-a) (-b), add_comm b (-a),
      add_assoc (-a) b (-b), add_neg_cancel, add_zero, add_neg_cancel])

private theorem af_neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, af_neg_add, af_neg_neg, add_comm, ← sub_eq_add_neg]

private theorem af_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

private theorem af_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

private theorem af_add_nn {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := af_add_le ha hb; rwa [add_zero] at h

private theorem af_add_pos_of_pos_nn {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have hle : a ≤ a + b := by have h := add_le_add_left hb a; rwa [add_zero] at h
  exact af_lt_of_lt_of_le ha hle

private theorem af_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left (add_le_add_right h (-b)) (-a)
  rwa [add_neg_cancel, add_zero, ← add_assoc, neg_add_cancel, zero_add] at h1

private theorem af_le_of_neg_le_neg {a b : R} (h : -b ≤ -a) : a ≤ b := by
  have h1 := af_neg_le_neg h; rwa [af_neg_neg, af_neg_neg] at h1

private theorem af_sub_le {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact af_add_le h1 (af_neg_le_neg h2)

private theorem af_le_add_of_sub_le {a b c : R} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := add_le_add_right h b
  rwa [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm c b] at h1

private theorem af_le_of_neg_le_sub {a b c : R} (h : -c ≤ a - b) : b - c ≤ a := by
  have h1 := add_le_add_left h b
  rwa [add_comm b (a - b), sub_eq_add_neg a b, add_assoc, neg_add_cancel, add_zero,
    ← sub_eq_add_neg] at h1

private theorem af_neg_sub_add_neg (a b : R) : -(a - b) + -b = -a := by
  rw [af_neg_sub, sub_eq_add_neg, add_comm b (-a), add_assoc, add_neg_cancel, add_zero]

private theorem af_rearr1 (a b c d : R) : a + b + c - d = (a - d + b) + c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc (a + b) c (-d), add_comm c (-d),
    ← add_assoc (a + b) (-d) c, add_assoc a b (-d), add_comm b (-d), ← add_assoc a (-d) b]

private theorem af_rearr2 (L X Y : R) : L + -(X + Y) = -(X + (Y - L)) := by
  rw [af_neg_add, af_neg_add, af_neg_sub, sub_eq_add_neg,
    ← add_assoc, add_comm L (-X), add_assoc]

private theorem af_tail_arg_eq (gamma : Rat) (F K E L : R) :
    L + -(ofRat (1 / 2) * (F + K + ofRat (2 * gamma) * L - E)) =
      -(ofRat (1 / 2) * (F - E + K + ofRat (2 * (gamma - 1)) * L)) := by
  have hhalf2 : ofRat (R := R) (1 / 2) * ofRat (2 * (gamma - 1)) =
      ofRat (1 / 2) * ofRat (2 * gamma) - ofRat 1 := by
    rw [← ofRat_mul, ← ofRat_mul, ← ofRat_sub]
    refine congrArg ofRat ?_
    rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul, ← Rat.mul_assoc, r_half_mul_two, Rat.one_mul]
  rw [af_rearr1 F K (ofRat (2 * gamma) * L) E,
    left_distrib (ofRat (1 / 2)) (F - E + K), left_distrib (ofRat (1 / 2)) (F - E + K),
    ← mul_assoc (ofRat (1 / 2)) (ofRat (2 * (gamma - 1))) L, hhalf2, af_sub_mul, one_mul,
    mul_assoc]
  exact af_rearr2 L _ _

private theorem ofRat_ebic_rhs (a b c d e f g : Rat) :
    ofRat (R := R) (a * (b - c) + d * e + f * g) =
      ofRat a * (ofRat b - ofRat c) + ofRat d * ofRat e + ofRat f * ofRat g := by
  rw [ofRat_add, ofRat_add, ofRat_mul, ofRat_sub, ofRat_mul, ofRat_mul]

private theorem ofRat_tail_rhs (a b c d e f g : Rat) :
    ofRat (R := R) ((1 / 2) * (a * (b - c) - d + e * f + g)) =
      ofRat (1 / 2) *
        (ofRat a * (ofRat b - ofRat c) - ofRat d + ofRat e * ofRat f + ofRat g) := by
  rw [ofRat_mul, ofRat_add, ofRat_add, ofRat_sub, ofRat_mul, ofRat_sub, ofRat_mul]

private theorem range_foldl_ite_nonneg (kMin : Nat) (f : Nat → R)
    (hf : ∀ k, kMin ≤ k → 0 ≤ f k) (m : Nat) :
    (0 : R) ≤ (List.range m).foldl (fun acc k => if kMin ≤ k then acc + f k else acc) 0 := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih =>
    rw [foldl_range_succ]
    by_cases hkm : kMin ≤ m
    · rw [ite_eq_left hkm]; exact af_add_nn ih (hf m hkm)
    · rw [ite_eq_right hkm]; exact ih

private theorem range_foldl_ite_le_ofRat (kMin : Nat) (f : Nat → R) (g : Nat → Rat) (m : Nat)
    (hfg : ∀ k, kMin ≤ k → k < m → f k ≤ ofRat (g k)) :
    (List.range m).foldl (fun acc k => if kMin ≤ k then acc + f k else acc) 0 ≤
      ofRat ((List.range m).foldl (fun acc k => if kMin ≤ k then acc + g k else acc) 0) := by
  induction m with
  | zero => rw [List.range_zero, List.foldl_nil, List.foldl_nil, ofRat_zero]; exact le_refl 0
  | succ m ih =>
    rw [foldl_range_succ, foldl_range_succ]
    have ih' := ih fun k hk1 hk2 => hfg k hk1 (Nat.lt_succ_of_lt hk2)
    by_cases hkm : kMin ≤ m
    · rw [ite_eq_left hkm, ite_eq_left hkm, ofRat_add]
      exact af_add_le ih' (hfg m hkm (Nat.lt_succ_self m))
    · rw [ite_eq_right hkm, ite_eq_right hkm]; exact ih'

end ArchKit

/-! ## 1. Pure-`Rat` Taylor Polynomials & Interval Bracket Predicates -/

/-- Exact rational odd `2 * atanh` Taylor polynomial matching `atanhPolyR`. -/
@[expose] public def atanhPolyQ (deg : Nat) (u : Rat) : Rat :=
  2 * (List.range ((deg + 1) / 2)).foldl
    (fun acc j => acc + ratPow u (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) 0

/-- Exact rational alternating `exp(-r)` Taylor polynomial matching `altExpPolyR`. -/
@[expose] public def altExpPolyQ (deg : Nat) (r : Rat) : Rat :=
  (List.range (deg + 1)).foldl
    (fun acc i =>
      let term := ratPow r i / (natFact i : Rat)
      if i % 2 = 0 then acc + term else acc - term) 0

/-- Pure-`Rat` witness certifying `ofRat lo ≤ lnR (ofRat x) ≤ ofRat hi` in every
`[OrderedExpLogField R]` (`0` universe parameters!). -/
@[expose] public def LnBracket (x lo hi : Rat) : Prop :=
  0 < x ∧
  ∃ (e : Int) (m vLo vHi sLo sHi remHi : Rat),
    7 / 10 ≤ m ∧ m ≤ 15 / 10 ∧ x = m * pow2Z e ∧
    0 ≤ vLo ∧ vLo ≤ ((m - 1) / (m + 1)).abs ∧ ((m - 1) / (m + 1)).abs ≤ vHi ∧
    ratSq vHi < 1 ∧
    sLo ≤ atanhPolyQ 13 vLo ∧ atanhPolyQ 13 vHi ≤ sHi ∧
    2 * ratPow vHi 15 / (15 * (1 - ratSq vHi)) ≤ remHi ∧
    (let mlo := if m < 1 then -(sHi + remHi) else sLo - remHi
     let mhi := if m < 1 then -(sLo - remHi) else sHi + remHi
     let elnLo := if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2LoBits
                  else (e : Rat) * f64ValRat ruqLn2HiBits
     let elnHi := if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2HiBits
                  else (e : Rat) * f64ValRat ruqLn2LoBits
     lo ≤ mlo + elnLo ∧ mhi + elnHi ≤ hi)

/-- Pure-`Rat` witness certifying `∀ x ∈ [ofRat xLo, ofRat xHi], ofRat lo ≤ expR (-x) ≤ ofRat hi`
in every `[OrderedExpLogField R]` (`0` universe parameters!). -/
@[expose] public def ExpNegBracket (xLo xHi lo hi : Rat) : Prop :=
  0 ≤ xLo ∧ xLo ≤ xHi ∧ 0 ≤ lo ∧ hi ≤ 1 ∧
  ((709 ≤ xLo ∧ f64ValRat ruqMinNormBits ≤ hi) ∨
   ∃ (k1 : Nat) (rLo : Rat),
     0 ≤ rLo ∧ rLo ≤ 7 / 10 ∧ rLo ≤ xLo - (k1 : Rat) * f64ValRat ruqLn2HiBits ∧
     altExpPolyQ 14 rLo * pow2Z (-(k1 : Int)) ≤ hi) ∧
  (lo = 0 ∨
   ∃ (k2 : Nat) (rHi : Rat),
     0 ≤ rHi ∧ rHi ≤ 7 / 10 ∧ xHi - (k2 : Rat) * f64ValRat ruqLn2LoBits ≤ rHi ∧
     lo ≤ altExpPolyQ 15 rHi * pow2Z (-(k2 : Int)))

/-- Pure-`Rat` witness certifying `0 ≤ ofRat lo ≤ lnR (natChoose nComps k) ≤ ofRat hi` in every
`[OrderedExpLogField R]` (supports clamping `lo` at every step or only at the end). -/
@[expose] public def LogBinomBracket (nComps k : Nat) (lo hi : Rat) : Prop :=
  k ≤ nComps ∧ 0 ≤ lo ∧
  ∃ (loSeq hiSeq : Nat → Rat),
    loSeq 0 = 0 ∧ hiSeq 0 = 0 ∧
    (∀ t < k,
      ∃ (aLo aHi bLo bHi : Rat),
        LnBracket ((nComps - t : Nat) : Rat) aLo aHi ∧
        LnBracket ((t + 1 : Nat) : Rat) bLo bHi ∧
        0 ≤ loSeq (t + 1) ∧
        (loSeq (t + 1) = 0 ∨ loSeq (t + 1) ≤ loSeq t + (aLo - bHi)) ∧
        hiSeq t + (aHi - bLo) ≤ hiSeq (t + 1)) ∧
    lo ≤ loSeq k ∧ hiSeq k ≤ hi

/-- Pure-`Rat` witness certifying `ofRat lo ≤ ebicR ... ≤ ofRat hi` in every
`[OrderedExpLogField R]`. -/
@[expose] public def EbicBracket (nRaw : Nat) (nEff : Rat) (nComps : Nat) (gamma rss : Rat)
    (k : Nat) (lo hi : Rat) : Prop :=
  1 ≤ nRaw ∧ 2 ≤ nEff ∧ 0 ≤ gamma ∧ 0 < rss ∧ k ≤ nComps ∧
  ∃ (lnNrLo lnNrHi lnNeLo lnNeHi lnRLo lnRHi lbLo lbHi g2Lo g2Hi : Rat),
    LnBracket (nRaw : Rat) lnNrLo lnNrHi ∧
    LnBracket nEff lnNeLo lnNeHi ∧
    LnBracket rss lnRLo lnRHi ∧
    LogBinomBracket nComps k lbLo lbHi ∧
    0 ≤ g2Lo ∧ g2Lo ≤ 2 * gamma ∧ 2 * gamma ≤ g2Hi ∧
    lo ≤ nEff * (lnRLo - lnNrHi) + (k : Rat) * lnNeLo + g2Lo * lbLo ∧
    nEff * (lnRHi - lnNrLo) + (k : Rat) * lnNeHi + g2Hi * lbHi ≤ hi

/-- Pure-`Rat` tail-bound certificate established by `ruq_check_boltzmann_pips` Pass 4. -/
@[expose] public def TailStepRat (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C) :
    Prop :=
  0 < P.unseenRssLo ∧ P.kMinUnseen ≤ P.kCap ∧
  (O.tailHi = 1 ∨
    ∃ (lnUrLo lnUrHi lnNrLo lnNrHi lnNeLo lnNeHi g2Lo zUnHi : Rat)
      (lbLo lbHi hLo tLo tHi : Nat → Rat),
      LnBracket P.unseenRssLo lnUrLo lnUrHi ∧
      LnBracket (P.nRaw : Rat) lnNrLo lnNrHi ∧
      LnBracket P.nEff lnNeLo lnNeHi ∧
      g2Lo ≤ 2 * (P.gamma - 1) ∧
      0 ≤ zUnHi ∧
      (∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
        LogBinomBracket P.nComps k (lbLo k) (lbHi k) ∧
        0 ≤ hLo k ∧
        (let gtLo := if 0 ≤ g2Lo then g2Lo * lbLo k else g2Lo * lbHi k
         hLo k ≤ (1 / 2) * (P.nEff * (lnUrLo - lnNrHi) - O.eRef +
           (k : Rat) * lnNeLo + gtLo)) ∧
        ExpNegBracket (hLo k) (hLo k) (tLo k) (tHi k)) ∧
      (List.range (P.kCap + 1)).foldl
        (fun acc k => if P.kMinUnseen ≤ k then acc + tHi k else acc) 0 ≤ zUnHi ∧
      zUnHi / (O.zLo + zUnHi) ≤ O.tailHi)

/-- Complete monomorphic pure-`Rat` certificate proved by `bwen_ruq_check_bytes` (`rc = 1#64`). -/
@[expose] public def RuqRatCert (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C) :
    Prop :=
  1 ≤ P.nRaw ∧ 1 ≤ P.p ∧ 1 ≤ P.nComps ∧ 1 ≤ P.nPool ∧
  P.kCap ≤ P.nComps ∧ P.kCap ≤ P.p ∧
  2 ≤ P.nEff ∧ 0 ≤ P.gamma ∧ 0 ≤ C.tieTol ∧
  (∀ j : Fin P.p, P.compId j < P.nComps) ∧
  (∀ a : Fin P.nPool, 0 < P.rss a ∧ (P.supp a).length ≤ P.kCap) ∧
  (∀ m : Fin C.mDedup,
    0 < C.rss m ∧ (C.cset m).length ≤ P.kCap ∧
    StrictlySorted (C.cset m) ∧ (∀ c ∈ C.cset m, c < P.nComps)) ∧
  (∀ m : Nat, (hm : m + 1 < C.mDedup) →
    ShortlexLt (C.cset ⟨m, Nat.lt_of_succ_lt hm⟩) (C.cset ⟨m + 1, hm⟩)) ∧
  (∀ a : Fin P.nPool,
    csetOf P.nComps P.compId (P.supp a) = C.cset (C.mapIdx a) ∧
    C.rss (C.mapIdx a) ≤ P.rss a) ∧
  (∀ m : Fin C.mDedup,
    C.mapIdx (C.repIdx m) = m ∧ C.rss m = P.rss (C.repIdx m)) ∧
  0 < O.zLo ∧ O.zLo ≤ O.zHi ∧
  (∀ m : Fin C.mDedup,
    O.eRef ≤ O.ebicLo m ∧ O.ebicLo m ≤ O.ebicHi m ∧
    EbicBracket P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length
      (O.ebicLo m) (O.ebicHi m) ∧
    (m ≠ C.bestIdx → O.ebicHi C.bestIdx ≤ O.ebicLo m + C.tieTol) ∧
    0 ≤ O.wLo m ∧ O.wLo m ≤ 1 ∧ 0 ≤ O.wHi m ∧ O.wHi m ≤ 1) ∧
  (∃ uLo uHi : Fin C.mDedup → Rat,
    (∀ m : Fin C.mDedup,
      ExpNegBracket ((1 / 2) * (O.ebicLo m - O.eRef)) ((1 / 2) * (O.ebicHi m - O.eRef))
        (uLo m) (uHi m)) ∧
    O.zLo ≤ finSum uLo ∧ finSum uHi ≤ O.zHi ∧
    (∀ m : Fin C.mDedup,
      O.wLo m ≤ uLo m / O.zHi ∧ (O.wHi m = 1 ∨ uHi m / O.zLo ≤ O.wHi m))) ∧
  (∀ c : Fin P.nComps,
    0 ≤ O.pipLo c ∧ O.pipLo c ≤ 1 ∧ 0 ≤ O.pipHi c ∧ O.pipHi c ≤ 1 ∧
    O.pipLo c ≤ finSum (fun m : Fin C.mDedup => if c.val ∈ C.cset m then O.wLo m else 0) ∧
    (O.pipHi c = 1 ∨
      finSum (fun m : Fin C.mDedup => if c.val ∈ C.cset m then O.wHi m else 0) ≤ O.pipHi c)) ∧
  0 ≤ O.tailHi ∧ O.tailHi ≤ 1 ∧
  ((P.flags &&& 1#64) != 0#64 → TailStepRat P C O)

/-! ## 2. Universal Lift Lemmas Over Every `[OrderedExpLogField R]` (`<= std3`) -/

public section

variable {R : Type u} [OrderedExpLogField R]

theorem ofRat_ratPow (a : Rat) : ∀ k : Nat, ofRat (R := R) (ratPow a k) = powR (ofRat a) k
  | 0 => rfl
  | k + 1 => by
    rw [ratPow_succ, ofRat_mul, ofRat_ratPow a k, powR_succ, mul_comm]

theorem ofRat_atanhPolyQ (deg : Nat) (u : Rat) :
    ofRat (R := R) (atanhPolyQ deg u) = atanhPolyR deg (ofRat u) := by
  unfold atanhPolyQ atanhPolyR
  rw [ofRat_mul]
  congr 1
  induction (deg + 1) / 2 with
  | zero => exact ofRat_zero
  | succ m ih =>
    rw [foldl_range_succ, foldl_range_succ, ofRat_add, ih,
      ofRat_div _ _ (r_ne_of_pos (Rat.natCast_pos.mpr (Nat.succ_pos (2 * m)))), ofRat_ratPow]

theorem ofRat_altExpPolyQ (deg : Nat) (r : Rat) :
    ofRat (R := R) (altExpPolyQ deg r) = altExpPolyR deg (ofRat r) := by
  unfold altExpPolyQ altExpPolyR
  induction deg + 1 with
  | zero => exact ofRat_zero
  | succ m ih =>
    rw [foldl_range_succ, foldl_range_succ]
    have hne : (natFact m : Rat) ≠ 0 := r_ne_of_pos (Rat.natCast_pos.mpr (natFact_pos m))
    by_cases hev : m % 2 = 0
    · dsimp only
      rw [ite_eq_left hev, ite_eq_left hev, ofRat_add, ih, ofRat_div _ _ hne, ofRat_ratPow]
    · dsimp only
      rw [ite_eq_right hev, ite_eq_right hev, ofRat_sub, ih, ofRat_div _ _ hne, ofRat_ratPow]

private theorem atanhPolyR_mono_nonneg {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (deg : Nat) :
    atanhPolyR deg a ≤ atanhPolyR deg b := by
  unfold atanhPolyR
  apply mul_le_mul_of_nonneg_left _ (le_of_lt ofRat_two_pos)
  induction (deg + 1) / 2 with
  | zero => exact le_refl 0
  | succ m ih =>
    rw [foldl_range_succ, foldl_range_succ]
    have hden : (0 : R) < ofRat ((2 * m + 1 : Nat) : Rat) :=
      ofRat_pos (Rat.natCast_pos.mpr (Nat.succ_pos (2 * m)))
    have hterm : powR a (2 * m + 1) / ofRat ((2 * m + 1 : Nat) : Rat) ≤
        powR b (2 * m + 1) / ofRat ((2 * m + 1 : Nat) : Rat) := by
      rw [div_le_iff hden, div_mul_cancel (af_ne_of_pos hden)]
      exact powR_le_powR ha hab (2 * m + 1)
    exact af_add_le ih hterm

private theorem lnBracket_rem_q {uQ vHi remHi : Rat}
    (hvHi0 : 0 ≤ vHi) (hvLeHi : uQ.abs ≤ vHi) (hv2Lt1 : ratSq vHi < 1)
    (hrem : 2 * ratPow vHi 15 / (15 * (1 - ratSq vHi)) ≤ remHi) :
    0 < 15 * (1 - ratSq uQ) ∧ 2 * ratPow uQ.abs 15 / (15 * (1 - ratSq uQ)) ≤ remHi := by
  have hu2Le : ratSq uQ ≤ ratSq vHi := by
    have habsSq : ratSq uQ.abs = ratSq uQ := by
      rw [rat_abs_eq]; unfold ratSq; split
      · rfl
      · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← habsSq]; unfold ratSq
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hvLeHi (rat_abs_nonneg uQ))
      (Rat.mul_le_mul_of_nonneg_right hvLeHi hvHi0)
  have hdenPos : (0 : Rat) < 15 * (1 - ratSq vHi) := rat_mul_pos (by decide) (r_sub_pos hv2Lt1)
  have hdenPosU : (0 : Rat) < 15 * (1 - ratSq uQ) :=
    rat_mul_pos (by decide) (r_sub_pos (r_lt_of_le_of_lt hu2Le hv2Lt1))
  refine ⟨hdenPosU, Rat.le_trans ?_ hrem⟩
  rw [rat_div_le_iff hdenPosU, r_div_mul_assoc, rat_le_div_iff hdenPos]
  have hpow := ratPow_mono_nonneg (rat_abs_nonneg uQ) hvLeHi 15
  have h1 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left hpow (by decide : (0 : Rat) ≤ 2)) (Rat.le_of_lt hdenPos)
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left (r_sub_le (Rat.le_refl (a := 1)) hu2Le)
      (by decide : (0 : Rat) ≤ 15))
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratPow_nonneg hvHi0 15))
  exact Rat.le_trans h1 h2

private theorem lnBracket_poly_bd {m sLo sHi remHi : Rat} {uR : R}
    (huEq : ofRat (R := R) ((m - 1) / (m + 1)) = uR) (hm1Pos : (0 : Rat) < m + 1)
    (hsLoR : ofRat (R := R) sLo ≤ atanhPolyR 13 (absR uR))
    (hsHiR : atanhPolyR 13 (absR uR) ≤ ofRat (R := R) sHi)
    (hbrLo : atanhPolyR 13 uR - ofRat (R := R) remHi ≤ lnR (ofRat m))
    (hbrHi : lnR (ofRat (R := R) m) ≤ atanhPolyR 13 uR + ofRat remHi) :
    ofRat (R := R) (if m < 1 then -(sHi + remHi) else sLo - remHi) ≤ lnR (ofRat m) ∧
    lnR (ofRat (R := R) m) ≤ ofRat (if m < 1 then -(sLo - remHi) else sHi + remHi) := by
  by_cases hmlt : m < 1
  · rw [ite_eq_left hmlt, ite_eq_left hmlt, ofRat_neg, ofRat_add, ofRat_neg, ofRat_sub]
    have huNeg : uR ≤ 0 := by
      rw [← huEq, ← ofRat_zero]; apply ofRat_le
      rw [rat_div_le_iff hm1Pos, Rat.zero_mul]; exact r_sub_nonpos (Rat.le_of_lt hmlt)
    have hpolyNeg : atanhPolyR 13 uR = -atanhPolyR 13 (absR uR) := by
      rw [absR_of_nonpos huNeg, atanhPolyR_neg, af_neg_neg]
    constructor
    · rw [af_neg_add, ← sub_eq_add_neg]
      exact le_trans (af_sub_le (af_neg_le_neg hsHiR) (le_refl _)) (hpolyNeg ▸ hbrLo)
    · rw [af_neg_sub, sub_eq_add_neg, add_comm]
      exact le_trans (hpolyNeg ▸ hbrHi) (af_add_le (af_neg_le_neg hsLoR) (le_refl _))
  · rw [ite_eq_right hmlt, ite_eq_right hmlt, ofRat_sub, ofRat_add]
    have huNN : 0 ≤ uR := by
      rw [← huEq, ← ofRat_zero]; apply ofRat_le
      rw [rat_le_div_iff hm1Pos, Rat.zero_mul]; exact r_sub_nonneg (Rat.not_lt.mp hmlt)
    have habsPos : absR uR = uR := absR_of_nonneg huNN
    exact ⟨le_trans (af_sub_le (habsPos ▸ hsLoR) (le_refl _)) hbrLo,
      le_trans hbrHi (af_add_le (habsPos ▸ hsHiR) (le_refl _))⟩

private theorem lnBracket_eln_bd (e : Int) :
    ofRat (R := R) (if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2LoBits
                    else (e : Rat) * f64ValRat ruqLn2HiBits) ≤
      ofRat (e : Rat) * lnR (ofRat 2) ∧
    ofRat (R := R) (e : Rat) * lnR (ofRat 2) ≤
      ofRat (if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2HiBits
             else (e : Rat) * f64ValRat ruqLn2LoBits) := by
  by_cases he0 : 0 ≤ e
  · rw [ite_eq_left he0, ite_eq_left he0, ofRat_mul, ofRat_mul]
    have heR : (0 : R) ≤ ofRat (e : Rat) := ofRat_nonneg (Rat.intCast_le_intCast.mpr he0)
    exact ⟨mul_le_mul_of_nonneg_left ruqLn2Lo_le_lnR_two heR,
      mul_le_mul_of_nonneg_left lnR_two_le_ruqLn2Hi heR⟩
  · rw [ite_eq_right he0, ite_eq_right he0, ofRat_mul, ofRat_mul]
    have hne0 : (0 : Int) ≤ -e := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp he0))
    have hneR : (0 : R) ≤ -ofRat (R := R) (e : Rat) := by
      rw [← ofRat_neg, ← Rat.intCast_neg]
      exact ofRat_nonneg (Rat.intCast_le_intCast.mpr hne0)
    have h1 := mul_le_mul_of_nonneg_left (lnR_two_le_ruqLn2Hi (R := R)) hneR
    have h2 := mul_le_mul_of_nonneg_left (ruqLn2Lo_le_lnR_two (R := R)) hneR
    rw [neg_mul, neg_mul] at h1 h2
    exact ⟨af_le_of_neg_le_neg h1, af_le_of_neg_le_neg h2⟩

private theorem lnBracket_inner {x lo hi : Rat} {e : Int} {m vLo vHi sLo sHi remHi : Rat}
    (hmLo : 7 / 10 ≤ m) (hmHi : m ≤ 15 / 10) (hxEq : x = m * pow2Z e)
    (hvLo0 : 0 ≤ vLo) (hvLoLe : vLo ≤ ((m - 1) / (m + 1)).abs)
    (hvLeHi : ((m - 1) / (m + 1)).abs ≤ vHi) (hv2Lt1 : ratSq vHi < 1)
    (hsLo : sLo ≤ atanhPolyQ 13 vLo) (hsHi : atanhPolyQ 13 vHi ≤ sHi)
    (hrem : 2 * ratPow vHi 15 / (15 * (1 - ratSq vHi)) ≤ remHi)
    (hLoBd : lo ≤ (if m < 1 then -(sHi + remHi) else sLo - remHi) +
      (if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2LoBits
       else (e : Rat) * f64ValRat ruqLn2HiBits))
    (hHiBd : (if m < 1 then -(sLo - remHi) else sHi + remHi) +
      (if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2HiBits
       else (e : Rat) * f64ValRat ruqLn2LoBits) ≤ hi) :
    ofRat (R := R) lo ≤ lnR (ofRat x) ∧ lnR (ofRat (R := R) x) ≤ ofRat hi := by
  have hmPosQ : (0 : Rat) < m := r_lt_of_lt_of_le (rat_div_pos (by decide) (by decide)) hmLo
  have hm1Pos : (0 : Rat) < m + 1 := r_add_pos_of_pos_nn hmPosQ (by decide)
  have hlnSplit : lnR (ofRat (R := R) x) = lnR (ofRat m) + ofRat (e : Rat) * lnR (ofRat 2) := by
    rw [hxEq, ofRat_mul,
      OrderedExpLogField.lnR_mul (ofRat_pos hmPosQ) (ofRat_pos (pow2Z_pos e)), lnR_pow2Z]
  let uQ : Rat := (m - 1) / (m + 1)
  let uR : R := (ofRat m - ofRat 1) / (ofRat m + ofRat 1)
  have huEq : ofRat (R := R) uQ = uR := by
    rw [ofRat_div _ _ (r_ne_of_pos hm1Pos), ofRat_sub, ofRat_add]
  have hbr := OrderedExpLogField.lnR_atanh_bracket (R := R) (m := ofRat m) (u := uR)
    (ofRat_le hmLo) (ofRat_le hmHi) rfl
  have habsEq : absR uR = ofRat uQ.abs := by rw [← huEq, ofRat_abs]
  have hremQ := lnBracket_rem_q (Rat.le_trans hvLo0 (Rat.le_trans hvLoLe hvLeHi))
    hvLeHi hv2Lt1 hrem
  have hremR :
      ofRat (R := R) 2 * powR (absR uR) 15 / (ofRat 15 * (ofRat 1 - sqR uR)) ≤ ofRat remHi := by
    rw [habsEq, ← huEq, ← ofRat_sq, ← ofRat_ratPow, ← ofRat_sub, ← ofRat_mul, ← ofRat_mul,
      ← ofRat_div _ _ (r_ne_of_pos hremQ.1)]
    exact ofRat_le hremQ.2
  have hbr2 := absR_le_iff.mp (le_trans hbr hremR)
  have hsLoR : ofRat (R := R) sLo ≤ atanhPolyR 13 (absR uR) := by
    rw [habsEq]
    exact le_trans (ofRat_le hsLo) (by
      rw [ofRat_atanhPolyQ]
      exact atanhPolyR_mono_nonneg (ofRat_nonneg hvLo0) (ofRat_le hvLoLe) 13)
  have hsHiR : atanhPolyR 13 (absR uR) ≤ ofRat (R := R) sHi := by
    rw [habsEq]
    exact le_trans
      (atanhPolyR_mono_nonneg (ofRat_nonneg (rat_abs_nonneg uQ)) (ofRat_le hvLeHi) 13)
      (by rw [← ofRat_atanhPolyQ]; exact ofRat_le hsHi)
  have hpolyBd := lnBracket_poly_bd huEq hm1Pos hsLoR hsHiR
    (af_le_of_neg_le_sub hbr2.1) (af_le_add_of_sub_le hbr2.2)
  have helnBd := lnBracket_eln_bd (R := R) e
  have hloAll := ofRat_le (R := R) hLoBd
  have hhiAll := ofRat_le (R := R) hHiBd
  rw [ofRat_add] at hloAll hhiAll
  rw [hlnSplit]
  exact ⟨le_trans hloAll (af_add_le hpolyBd.1 helnBd.1),
    le_trans (af_add_le hpolyBd.2 helnBd.2) hhiAll⟩

/-- **Soundness of `LnBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem lnBracket_sound {x lo hi : Rat} (h : LnBracket x lo hi) :
    ofRat (R := R) lo ≤ lnR (ofRat x) ∧ lnR (ofRat (R := R) x) ≤ ofRat hi := by
  rcases h.2 with ⟨e, m, vLo, vHi, sLo, sHi, remHi, hb⟩
  exact lnBracket_inner hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1
    hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2

private theorem expNeg_lo_step {xHi lo rHi : Rat} {k2 : Nat}
    (hr0 : 0 ≤ rHi) (hr7 : rHi ≤ 7 / 10)
    (hsub : xHi - (k2 : Rat) * f64ValRat ruqLn2LoBits ≤ rHi)
    (hloLe : lo ≤ altExpPolyQ 15 rHi * pow2Z (-(k2 : Int))) :
    ofRat (R := R) lo ≤ expR (-ofRat (R := R) xHi) := by
  have hbr := (OrderedExpLogField.expR_neg_taylor_bracket (R := R) (ofRat_nonneg hr0)
    (ofRat_le hr7)).1
  have h1 := mul_le_mul_of_nonneg_left (ruqLn2Lo_le_lnR_two (R := R))
    (ofRat_nonneg (Rat.natCast_nonneg (a := k2)))
  have h2 := ofRat_le (R := R) hsub
  rw [ofRat_sub, ofRat_mul] at h2
  have hexpR := le_trans hbr (expR_neg_anti (le_trans (af_sub_le (le_refl _) h1) h2))
  have hmul := mul_le_mul_of_nonneg_right hexpR
    (ofRat_nonneg (Rat.le_of_lt (pow2Z_pos (-(k2 : Int)))))
  rw [← expR_neg_nat_mul_ln2 (R := R) k2, ← OrderedExpLogField.expR_add,
    af_neg_sub_add_neg, expR_neg_nat_mul_ln2 (R := R) k2] at hmul
  have hloR := ofRat_le (R := R) hloLe
  rw [ofRat_mul, ofRat_altExpPolyQ] at hloR
  exact le_trans hloR hmul

private theorem expNeg_hi_step {xLo hi rLo : Rat} {k1 : Nat}
    (hr0 : 0 ≤ rLo) (hr7 : rLo ≤ 7 / 10)
    (hsub : rLo ≤ xLo - (k1 : Rat) * f64ValRat ruqLn2HiBits)
    (hhiLe : altExpPolyQ 14 rLo * pow2Z (-(k1 : Int)) ≤ hi) :
    expR (-ofRat (R := R) xLo) ≤ ofRat hi := by
  have hbr := (OrderedExpLogField.expR_neg_taylor_bracket (R := R) (ofRat_nonneg hr0)
    (ofRat_le hr7)).2
  have h1 := mul_le_mul_of_nonneg_left (lnR_two_le_ruqLn2Hi (R := R))
    (ofRat_nonneg (Rat.natCast_nonneg (a := k1)))
  have h2 := ofRat_le (R := R) hsub
  rw [ofRat_sub, ofRat_mul] at h2
  have hexpR := le_trans (expR_neg_anti (le_trans h2 (af_sub_le (le_refl _) h1))) hbr
  have hmul := mul_le_mul_of_nonneg_right hexpR
    (ofRat_nonneg (Rat.le_of_lt (pow2Z_pos (-(k1 : Int)))))
  rw [← expR_neg_nat_mul_ln2 (R := R) k1, ← OrderedExpLogField.expR_add,
    af_neg_sub_add_neg, expR_neg_nat_mul_ln2 (R := R) k1] at hmul
  have hhiR := ofRat_le (R := R) hhiLe
  rw [ofRat_mul, ofRat_altExpPolyQ] at hhiR
  exact le_trans hmul hhiR

/-- **Soundness of `ExpNegBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem expNegBracket_sound {xLo xHi lo hi : Rat} (h : ExpNegBracket xLo xHi lo hi)
    {x : R} (hxLo : ofRat xLo ≤ x) (hxHi : x ≤ ofRat xHi) :
    ofRat (R := R) lo ≤ expR (-x) ∧ expR (-x) ≤ ofRat hi := by
  constructor
  · refine le_trans ?_ (expR_neg_anti hxHi)
    rcases h.2.2.2.2.2 with rfl | ⟨k2, rHi, hb⟩
    · rw [ofRat_zero (R := R)]; exact le_of_lt (OrderedExpLogField.expR_pos _)
    · exact expNeg_lo_step hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  · refine le_trans (expR_neg_anti hxLo) ?_
    rcases h.2.2.2.2.1 with hbig | ⟨k1, rLo, hb⟩
    · exact le_trans (expR_neg_709_le_minNorm (ofRat_le hbig.1)) (ofRat_le hbig.2)
    · exact expNeg_hi_step hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

private abbrev rChoose := Spec.Spectral.RashomonUq.natChoose

private theorem logBinom_step {nComps j : Nat} {loPrev loNext hiPrev hiNext aLo aHi bLo bHi : Rat}
    (hj1 : j + 1 ≤ nComps)
    (ihLo : ofRat (R := R) loPrev ≤ lnR (ofRat (rChoose nComps j : Rat)))
    (ihHi : lnR (ofRat (R := R) (rChoose nComps j : Rat)) ≤ ofRat hiPrev)
    (hA : LnBracket ((nComps - j : Nat) : Rat) aLo aHi)
    (hB : LnBracket ((j + 1 : Nat) : Rat) bLo bHi)
    (hLoStep : loNext = 0 ∨ loNext ≤ loPrev + (aLo - bHi))
    (hHiStep : hiPrev + (aHi - bLo) ≤ hiNext) :
    ofRat (R := R) loNext ≤ lnR (ofRat (rChoose nComps (j + 1) : Rat)) ∧
    lnR (ofRat (R := R) (rChoose nComps (j + 1) : Rat)) ≤ ofRat hiNext := by
  have hAs := lnBracket_sound (R := R) hA
  have hBs := lnBracket_sound (R := R) hB
  have hlnNext : lnR (ofRat (R := R) (rChoose nComps (j + 1) : Rat)) =
      lnR (ofRat (rChoose nComps j : Rat)) +
      (lnR (ofRat ((nComps - j : Nat) : Rat)) - lnR (ofRat ((j + 1 : Nat) : Rat))) := by
    rw [lnR_choose_eq_sum nComps (j + 1) hj1,
      lnR_choose_eq_sum nComps j (Nat.le_of_succ_le hj1), foldl_range_succ]
  constructor
  · rcases hLoStep with h0 | hle
    · rw [h0, ofRat_zero, ← lnR_one (R := R)]
      exact OrderedExpLogField.lnR_mono zero_lt_one
        (ofRat_le (Rat.natCast_le_natCast.mpr (natChoose_pos nComps (j + 1) hj1)))
    · have hleR := ofRat_le (R := R) hle
      rw [ofRat_add, ofRat_sub] at hleR
      rw [hlnNext]
      exact le_trans hleR (af_add_le ihLo (af_sub_le hAs.1 hBs.2))
  · have hhiR := ofRat_le (R := R) hHiStep
    rw [ofRat_add, ofRat_sub] at hhiR
    rw [hlnNext]
    exact le_trans (af_add_le ihHi (af_sub_le hAs.2 hBs.1)) hhiR

/-- **Soundness of `LogBinomBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem logBinomBracket_sound {nComps k : Nat} {lo hi : Rat}
    (h : LogBinomBracket nComps k lo hi) :
    ofRat (R := R) lo ≤ lnR (ofRat (Spec.Spectral.RashomonUq.natChoose nComps k : Rat)) ∧
    lnR (ofRat (R := R) (Spec.Spectral.RashomonUq.natChoose nComps k : Rat)) ≤ ofRat hi := by
  rcases h.2.2 with ⟨loSeq, hiSeq, hb⟩
  have hind : ∀ j : Nat, j ≤ k →
      ofRat (R := R) (loSeq j) ≤ lnR (ofRat (rChoose nComps j : Rat)) ∧
      lnR (ofRat (R := R) (rChoose nComps j : Rat)) ≤ ofRat (hiSeq j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hb.1, hb.2.1, show rChoose nComps 0 = 1 from natChoose_zero nComps,
        show ((1 : Nat) : Rat) = 1 from rfl, lnR_one, ofRat_zero]
      exact ⟨le_refl _, le_refl _⟩
    | succ j ih =>
      intro hj
      have ihJ := ih (Nat.le_of_succ_le hj)
      rcases hb.2.2.1 j hj with ⟨aLo, aHi, bLo, bHi, hs⟩
      exact logBinom_step (Nat.le_trans hj h.1) ihJ.1 ihJ.2 hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2
  have hk := hind k (Nat.le_refl k)
  exact ⟨le_trans (ofRat_le hb.2.2.2.1) hk.1, le_trans hk.2 (ofRat_le hb.2.2.2.2)⟩

private theorem ebicBracket_inner {nRaw : Nat} {nEff : Rat} {nComps : Nat} {gamma rss : Rat}
    {k : Nat} {lo hi lnNrLo lnNrHi lnNeLo lnNeHi lnRLo lnRHi lbLo lbHi g2Lo g2Hi : Rat}
    (hnRaw : 1 ≤ nRaw) (hnEff : 2 ≤ nEff) (hgam : 0 ≤ gamma) (hrss : 0 < rss)
    (hNr : LnBracket (nRaw : Rat) lnNrLo lnNrHi) (hNe : LnBracket nEff lnNeLo lnNeHi)
    (hR : LnBracket rss lnRLo lnRHi) (hLb : LogBinomBracket nComps k lbLo lbHi)
    (hg2LoLe : g2Lo ≤ 2 * gamma) (hg2HiGe : 2 * gamma ≤ g2Hi)
    (hloBd : lo ≤ nEff * (lnRLo - lnNrHi) + (k : Rat) * lnNeLo + g2Lo * lbLo)
    (hhiBd : nEff * (lnRHi - lnNrLo) + (k : Rat) * lnNeHi + g2Hi * lbHi ≤ hi) :
    ofRat (R := R) lo ≤ ebicR nRaw nEff nComps gamma rss k ∧
    ebicR (R := R) nRaw nEff nComps gamma rss k ≤ ofRat hi := by
  have sNr := lnBracket_sound (R := R) hNr
  have sNe := lnBracket_sound (R := R) hNe
  have sR := lnBracket_sound (R := R) hR
  have sLb := logBinomBracket_sound (R := R) hLb
  have hneNN : (0 : R) ≤ ofRat nEff := ofRat_nonneg (Rat.le_trans (by decide) hnEff)
  have hkNN : (0 : R) ≤ ofRat (k : Rat) := ofRat_nonneg Rat.natCast_nonneg
  have hlbNN : (0 : R) ≤ ofRat lbLo := ofRat_nonneg hLb.2.1
  have h2gNN : (0 : R) ≤ ofRat (2 * gamma) := ofRat_nonneg (Rat.mul_nonneg (by decide) hgam)
  have hfitLo := mul_le_mul_of_nonneg_left (af_sub_le sR.1 sNr.2) hneNN
  have hfitHi := mul_le_mul_of_nonneg_left (af_sub_le sR.2 sNr.1) hneNN
  have hpenLo := mul_le_mul_of_nonneg_left sNe.1 hkNN
  have hpenHi := mul_le_mul_of_nonneg_left sNe.2 hkNN
  have hgtLo := le_trans (mul_le_mul_of_nonneg_right (ofRat_le hg2LoLe) hlbNN)
    (mul_le_mul_of_nonneg_left sLb.1 h2gNN)
  have hgtHi := le_trans (mul_le_mul_of_nonneg_left sLb.2 h2gNN)
    (mul_le_mul_of_nonneg_right (ofRat_le hg2HiGe) (le_trans (le_trans hlbNN sLb.1) sLb.2))
  have hloR := ofRat_le (R := R) hloBd
  have hhiR := ofRat_le (R := R) hhiBd
  rw [ofRat_ebic_rhs] at hloR hhiR
  unfold ebicR
  rw [lnR_div (ofRat_pos hrss) (ofRat_pos (Rat.natCast_pos.mpr hnRaw))]
  exact ⟨le_trans hloR (af_add_le (af_add_le hfitLo hpenLo) hgtLo),
    le_trans (af_add_le (af_add_le hfitHi hpenHi) hgtHi) hhiR⟩

/-- **Soundness of `EbicBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem ebicBracket_sound {nRaw : Nat} {nEff : Rat} {nComps : Nat} {gamma rss : Rat}
    {k : Nat} {lo hi : Rat} (h : EbicBracket nRaw nEff nComps gamma rss k lo hi) :
    ofRat (R := R) lo ≤ ebicR nRaw nEff nComps gamma rss k ∧
    ebicR (R := R) nRaw nEff nComps gamma rss k ≤ ofRat hi := by
  rcases h.2.2.2.2.2 with ⟨lnNrLo, lnNrHi, lnNeLo, lnNeHi, lnRLo, lnRHi, lbLo, lbHi, g2Lo, g2Hi, hb⟩
  exact ebicBracket_inner h.1 h.2.1 h.2.2.1 h.2.2.2.1
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1
    hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2

private theorem ratio_le_one_of_pos {a Z : R} (ha : 0 ≤ a) (hZ : 0 < Z) :
    a / (Z + a) ≤ ofRat 1 := by
  have hZa : 0 < Z + a := af_add_pos_of_pos_nn hZ ha
  rw [div_le_iff hZa, one_mul]
  have h := add_le_add_right (le_of_lt hZ) a
  rwa [zero_add] at h

private theorem ratio_mono_both {a A Z zLo : R} (ha0 : 0 ≤ a) (haA : a ≤ A)
    (hzPos : 0 < zLo) (hzLe : zLo ≤ Z) :
    a / (Z + a) ≤ A / (zLo + A) := by
  have hZa : 0 < Z + a := af_add_pos_of_pos_nn (af_lt_of_lt_of_le hzPos hzLe) ha0
  have hZA : 0 < zLo + A := af_add_pos_of_pos_nn hzPos (le_trans ha0 haA)
  have hne : zLo + A ≠ 0 := af_ne_of_pos hZA
  rw [div_le_iff hZa]
  have h1 : a * zLo ≤ A * Z :=
    le_trans (mul_le_mul_of_nonneg_right haA (le_of_lt hzPos))
      (mul_le_mul_of_nonneg_left hzLe (le_trans ha0 haA))
  have h2 : a * (zLo + A) ≤ A * (Z + a) := by
    rw [left_distrib, left_distrib, mul_comm A a]
    exact add_le_add_right h1 (a * A)
  have h3 : A / (zLo + A) * (Z + a) * (zLo + A) = A * (Z + a) := by
    rw [mul_assoc, mul_comm (Z + a) (zLo + A), ← mul_assoc, div_mul_cancel hne]
  rw [← h3] at h2
  by_cases hres : a ≤ A / (zLo + A) * (Z + a)
  · exact hres
  · exfalso
    exact af_not_le_of_lt (mul_lt_mul_of_pos_right (af_lt_of_not_le hres) hZA) h2

private theorem ebic_tail_gt_le {g2Lo lbLo lbHi gamma : Rat} {L : R}
    (hg2Le : g2Lo ≤ 2 * (gamma - 1)) (hlb0 : 0 ≤ lbLo)
    (hLbLoR : ofRat (R := R) lbLo ≤ L) (hLbHiR : L ≤ ofRat (R := R) lbHi) :
    ofRat (R := R) (if 0 ≤ g2Lo then g2Lo * lbLo else g2Lo * lbHi) ≤
      ofRat (2 * (gamma - 1)) * L := by
  have hlnNN : (0 : R) ≤ L := le_trans (ofRat_nonneg hlb0) hLbLoR
  by_cases hg0 : 0 ≤ g2Lo
  · rw [ite_eq_left hg0, ofRat_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (ofRat_le hg2Le) (ofRat_nonneg hlb0))
      (mul_le_mul_of_nonneg_left hLbLoR (ofRat_nonneg (Rat.le_trans hg0 hg2Le)))
  · rw [ite_eq_right hg0, ofRat_mul]
    have hgNeg : g2Lo ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hg0)
    have hhiNN : (0 : R) ≤ ofRat lbHi := le_trans hlnNN hLbHiR
    by_cases hgm : 0 ≤ 2 * (gamma - 1)
    · have hm := mul_nonneg (ofRat_nonneg (r_neg_nonneg hgNeg)) hhiNN
      rw [ofRat_neg, neg_mul] at hm
      exact le_trans (af_le_of_neg_le_neg (by rw [af_neg_zero]; exact hm))
        (mul_nonneg (ofRat_nonneg hgm) hlnNN)
    · have h1 := mul_le_mul_of_nonneg_right (ofRat_le hg2Le) hhiNN
      have hm := mul_le_mul_of_nonneg_left hLbHiR
        (ofRat_nonneg (r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp hgm))))
      rw [ofRat_neg, neg_mul, neg_mul] at hm
      exact le_trans h1 (af_le_of_neg_le_neg hm)

private theorem ebic_tail_prod_eq {nRaw nComps k : Nat} {nEff gamma rss eRef : Rat}
    (hnRaw : 1 ≤ nRaw) (hrss : 0 < rss) (hkC : k ≤ nComps) :
    ofRat (R := R) (rChoose nComps k : Rat) *
      expR (-(ofRat (1 / 2) * (ebicR (R := R) nRaw nEff nComps gamma rss k - ofRat eRef))) =
    expR (-(ofRat (1 / 2) *
      (ofRat nEff * (lnR (ofRat rss) - lnR (ofRat (nRaw : Rat))) -
        ofRat eRef + ofRat (k : Rat) * lnR (ofRat nEff) +
        ofRat (2 * (gamma - 1)) * lnR (ofRat (rChoose nComps k : Rat))))) := by
  have hChPos : (0 : R) < ofRat (rChoose nComps k : Rat) :=
    ofRat_pos (Rat.natCast_pos.mpr (natChoose_pos nComps k hkC))
  have h1 : ofRat (R := R) (rChoose nComps k : Rat) *
      expR (-(ofRat (1 / 2) * (ebicR (R := R) nRaw nEff nComps gamma rss k - ofRat eRef))) =
      expR (lnR (ofRat (rChoose nComps k : Rat)) +
        -(ofRat (1 / 2) * (ebicR (R := R) nRaw nEff nComps gamma rss k - ofRat eRef))) := by
    rw [OrderedExpLogField.expR_add, OrderedExpLogField.expR_lnR hChPos]
  rw [h1]
  congr 1
  unfold ebicR
  rw [lnR_div (ofRat_pos hrss) (ofRat_pos (Rat.natCast_pos.mpr hnRaw))]
  exact af_tail_arg_eq (R := R) gamma _ _ _ _

private theorem tail_term_le {nRaw nComps k : Nat} {nEff gamma rss eRef : Rat}
    {lnUrLo lnNrHi lnNeLo g2Lo lbLo lbHi hLo tLo tHi : Rat}
    (hnRaw : 1 ≤ nRaw) (hnEff : 2 ≤ nEff) (hrss : 0 < rss) (hkC : k ≤ nComps)
    (hUrLo : ofRat (R := R) lnUrLo ≤ lnR (ofRat rss))
    (hNrHi : lnR (ofRat (R := R) (nRaw : Rat)) ≤ ofRat lnNrHi)
    (hNeLo : ofRat (R := R) lnNeLo ≤ lnR (ofRat nEff))
    (hg2Le : g2Lo ≤ 2 * (gamma - 1))
    (hLbK : LogBinomBracket nComps k lbLo lbHi)
    (hhLe : hLo ≤ (1 / 2) * (nEff * (lnUrLo - lnNrHi) - eRef + (k : Rat) * lnNeLo +
      (if 0 ≤ g2Lo then g2Lo * lbLo else g2Lo * lbHi)))
    (hExpK : ExpNegBracket hLo hLo tLo tHi) :
    ofRat (R := R) (rChoose nComps k : Rat) *
      expR (-(ofRat (1 / 2) * (ebicR (R := R) nRaw nEff nComps gamma rss k - ofRat eRef))) ≤
    ofRat tHi := by
  rw [ebic_tail_prod_eq hnRaw hrss hkC]
  have sLb := logBinomBracket_sound (R := R) hLbK
  have hGtLe := ebic_tail_gt_le hg2Le hLbK.2.1 sLb.1 sLb.2
  have h1 := ofRat_le (R := R) hhLe
  rw [ofRat_tail_rhs] at h1
  have hfit := mul_le_mul_of_nonneg_left (af_sub_le hUrLo hNrHi)
    (ofRat_nonneg (Rat.le_trans (by decide) hnEff))
  have hpen := mul_le_mul_of_nonneg_left hNeLo (ofRat_nonneg (Rat.natCast_nonneg (a := k)))
  have hsum := mul_le_mul_of_nonneg_left
    (af_add_le (af_add_le (af_sub_le hfit (le_refl (ofRat eRef))) hpen) hGtLe)
    (ofRat_nonneg r_half_nn)
  exact le_trans (expR_neg_anti (le_trans h1 hsum))
    (expNegBracket_sound (R := R) hExpK (le_refl _) (le_refl _)).2

private theorem tailStepRat_bound {P : RuqPoolSpec} {C : RuqCertSpec P} {O : RuqOutSpec P C}
    (hnRaw : 1 ≤ P.nRaw) (hkC : P.kCap ≤ P.nComps) (hnEff : 2 ≤ P.nEff)
    (hzLoPos : 0 < O.zLo) (hZLoR : ofRat (R := R) O.zLo ≤ boltzmannZR P C (ofRat O.eRef))
    (hUnPos : 0 < P.unseenRssLo)
    {lnUrLo lnUrHi lnNrLo lnNrHi lnNeLo lnNeHi g2Lo zUnHi : Rat}
    {lbLo lbHi hLo tLo tHi : Nat → Rat}
    (hUrLn : LnBracket P.unseenRssLo lnUrLo lnUrHi)
    (hNrLn : LnBracket (P.nRaw : Rat) lnNrLo lnNrHi)
    (hNeLn : LnBracket P.nEff lnNeLo lnNeHi)
    (hg2Le : g2Lo ≤ 2 * (P.gamma - 1)) (hzUnNN : 0 ≤ zUnHi)
    (hkStep : ∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
      LogBinomBracket P.nComps k (lbLo k) (lbHi k) ∧ 0 ≤ hLo k ∧
      (hLo k ≤ (1 / 2) * (P.nEff * (lnUrLo - lnNrHi) - O.eRef + (k : Rat) * lnNeLo +
        (if 0 ≤ g2Lo then g2Lo * lbLo k else g2Lo * lbHi k))) ∧
      ExpNegBracket (hLo k) (hLo k) (tLo k) (tHi k))
    (hSumLe : (List.range (P.kCap + 1)).foldl
      (fun acc k => if P.kMinUnseen ≤ k then acc + tHi k else acc) 0 ≤ zUnHi)
    (hDivLe : zUnHi / (O.zLo + zUnHi) ≤ O.tailHi) :
    let sumR := (List.range (P.kCap + 1)).foldl
      (fun acc k =>
        if P.kMinUnseen ≤ k then
          acc + ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
            expR (-(ofRat (1 / 2) *
              (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef)))
        else acc) 0
    sumR / (boltzmannZR P C (ofRat O.eRef) + sumR) ≤ ofRat O.tailHi := by
  have hUrLo := (lnBracket_sound (R := R) hUrLn).1
  have hNrHi := (lnBracket_sound (R := R) hNrLn).2
  have hNeLo := (lnBracket_sound (R := R) hNeLn).1
  have hnn := range_foldl_ite_nonneg (R := R) P.kMinUnseen
    (fun k => ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
      expR (-(ofRat (1 / 2) *
        (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef))))
    (fun _ _ => mul_nonneg (ofRat_nonneg Rat.natCast_nonneg)
      (le_of_lt (OrderedExpLogField.expR_pos _)))
    (P.kCap + 1)
  have hle := range_foldl_ite_le_ofRat (R := R) P.kMinUnseen
    (fun k => ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
      expR (-(ofRat (1 / 2) *
        (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef))))
    tHi (P.kCap + 1) fun k hk1 hk2 => by
      have hkLe : k ≤ P.kCap := Nat.le_of_lt_succ hk2
      have hk := hkStep k hk1 hkLe
      exact tail_term_le hnRaw hnEff hUnPos (Nat.le_trans hkLe hkC)
        hUrLo hNrHi hNeLo hg2Le hk.1 hk.2.2.1 hk.2.2.2
  refine le_trans (ratio_mono_both hnn (le_trans hle (ofRat_le hSumLe))
    (ofRat_pos hzLoPos) hZLoR) ?_
  rw [← ofRat_add, ← ofRat_div _ _ (r_ne_of_pos (r_add_pos_of_pos_nn hzLoPos hzUnNN))]
  exact ofRat_le hDivLe

private theorem tailStepRat_sound {P : RuqPoolSpec} {C : RuqCertSpec P} {O : RuqOutSpec P C}
    (hnRaw : 1 ≤ P.nRaw) (hkC : P.kCap ≤ P.nComps) (hnEff : 2 ≤ P.nEff)
    (hzLoPos : 0 < O.zLo) (hZLoR : ofRat (R := R) O.zLo ≤ boltzmannZR P C (ofRat O.eRef))
    (hZPosR : (0 : R) < boltzmannZR P C (ofRat O.eRef)) (hT : TailStepRat P C O) :
    0 < P.unseenRssLo ∧ P.kMinUnseen ≤ P.kCap ∧
    (let sumR := (List.range (P.kCap + 1)).foldl
      (fun acc k =>
        if P.kMinUnseen ≤ k then
          acc + ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
            expR (-(ofRat (1 / 2) *
              (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef)))
        else acc) 0
     sumR / (boltzmannZR P C (ofRat O.eRef) + sumR) ≤ ofRat O.tailHi) := by
  refine ⟨hT.1, hT.2.1, ?_⟩
  rcases hT.2.2 with hT1 | hTBound
  · rw [hT1]
    exact ratio_le_one_of_pos
      (range_foldl_ite_nonneg P.kMinUnseen _ (fun _ _ =>
        mul_nonneg (ofRat_nonneg Rat.natCast_nonneg) (le_of_lt (OrderedExpLogField.expR_pos _)))
        (P.kCap + 1)) hZPosR
  · rcases hTBound with ⟨lnUrLo, lnUrHi, lnNrLo, lnNrHi, lnNeLo, lnNeHi, g2Lo, zUnHi,
      lbLo, lbHi, hLo, tLo, tHi, hb⟩
    exact tailStepRat_bound hnRaw hkC hnEff hzLoPos hZLoR hT.1
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
      hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2

private theorem ruqWeights_sound {P : RuqPoolSpec} {C : RuqCertSpec P} {O : RuqOutSpec P C}
    (hzLoPos : 0 < O.zLo) (hzLoLeHi : O.zLo ≤ O.zHi)
    (hEbicR : ∀ m : Fin C.mDedup,
      ofRat (R := R) (O.ebicLo m) ≤
        ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ∧
      ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ≤
        ofRat (O.ebicHi m))
    {uLo uHi : Fin C.mDedup → Rat}
    (hExp : ∀ m : Fin C.mDedup,
      ExpNegBracket ((1 / 2) * (O.ebicLo m - O.eRef)) ((1 / 2) * (O.ebicHi m - O.eRef))
        (uLo m) (uHi m))
    (hzLoSum : O.zLo ≤ finSum uLo) (hzHiSum : finSum uHi ≤ O.zHi)
    (hWStep : ∀ m : Fin C.mDedup,
      O.wLo m ≤ uLo m / O.zHi ∧ (O.wHi m = 1 ∨ uHi m / O.zLo ≤ O.wHi m)) :
    ofRat (R := R) O.zLo ≤ boltzmannZR P C (ofRat O.eRef) ∧
    boltzmannZR (R := R) P C (ofRat O.eRef) ≤ ofRat O.zHi ∧
    (∀ m : Fin C.mDedup,
      ofRat (R := R) (O.wLo m) ≤ boltzmannWeightsR P C m ∧
      boltzmannWeightsR (R := R) P C m ≤ ofRat (O.wHi m)) := by
  have hUR : ∀ m : Fin C.mDedup,
      ofRat (R := R) (uLo m) ≤ boltzmannUnnormR P C (ofRat O.eRef) m ∧
      boltzmannUnnormR (R := R) P C (ofRat O.eRef) m ≤ ofRat (uHi m) := fun m => by
    unfold boltzmannUnnormR
    have hxLo : ofRat (R := R) ((1 / 2) * (O.ebicLo m - O.eRef)) ≤
        ofRat (1 / 2) * (ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length -
          ofRat O.eRef) := by
      rw [ofRat_mul, ofRat_sub]
      exact mul_le_mul_of_nonneg_left (af_sub_le (hEbicR m).1 (le_refl _))
        (ofRat_nonneg r_half_nn)
    have hxHi :
        ofRat (R := R) (1 / 2) *
          (ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length - ofRat O.eRef) ≤
        ofRat ((1 / 2) * (O.ebicHi m - O.eRef)) := by
      rw [ofRat_mul, ofRat_sub]
      exact mul_le_mul_of_nonneg_left (af_sub_le (hEbicR m).2 (le_refl _))
        (ofRat_nonneg r_half_nn)
    exact expNegBracket_sound (hExp m) hxLo hxHi
  have hZLoR : ofRat (R := R) O.zLo ≤ boltzmannZR P C (ofRat O.eRef) := by
    refine le_trans (ofRat_le hzLoSum) ?_
    rw [ofRat_finSum]; exact finSumR_le fun m => (hUR m).1
  have hZHiR : boltzmannZR (R := R) P C (ofRat O.eRef) ≤ ofRat O.zHi := by
    refine le_trans ?_ (ofRat_le hzHiSum)
    rw [ofRat_finSum]; exact finSumR_le fun m => (hUR m).2
  have hZPosR : (0 : R) < boltzmannZR P C (ofRat O.eRef) :=
    af_lt_of_lt_of_le (ofRat_pos hzLoPos) hZLoR
  have hzHiPosQ : (0 : Rat) < O.zHi := r_lt_of_lt_of_le hzLoPos hzLoLeHi
  refine ⟨hZLoR, hZHiR, fun m => ?_⟩
  rw [← boltzmannWeightsR_shift_eq P C (ofRat O.eRef) m]
  constructor
  · refine le_trans (ofRat_le (hWStep m).1) ?_
    rw [ofRat_div _ _ (r_ne_of_pos hzHiPosQ), div_le_iff (ofRat_pos hzHiPosQ)]
    have huPos : (0 : R) < boltzmannUnnormR P C (ofRat O.eRef) m :=
      OrderedExpLogField.expR_pos _
    have h2 := mul_le_mul_of_nonneg_left hZHiR (le_of_lt (div_pos huPos hZPosR))
    rw [div_mul_cancel (af_ne_of_pos hZPosR)] at h2
    exact le_trans (hUR m).1 h2
  · rcases (hWStep m).2 with h1 | hle
    · rw [h1, boltzmannWeightsR_shift_eq]; exact (boltzmannWeightsR_bounds P C m).2
    · refine le_trans ?_ (ofRat_le hle)
      rw [ofRat_div _ _ (r_ne_of_pos hzLoPos), div_le_iff hZPosR]
      have huNN : (0 : R) ≤ ofRat (uHi m) :=
        le_trans (le_of_lt (OrderedExpLogField.expR_pos _)) (hUR m).2
      have h2 := mul_le_mul_of_nonneg_left hZLoR (div_nonneg huNN (ofRat_pos hzLoPos))
      rw [div_mul_cancel (af_ne_of_pos (ofRat_pos hzLoPos))] at h2
      exact le_trans (hUR m).2 h2

private theorem ruqPip_sound {P : RuqPoolSpec} {C : RuqCertSpec P} {O : RuqOutSpec P C}
    (hWR : ∀ m : Fin C.mDedup,
      ofRat (R := R) (O.wLo m) ≤ boltzmannWeightsR P C m ∧
      boltzmannWeightsR (R := R) P C m ≤ ofRat (O.wHi m))
    (hPip : ∀ c : Fin P.nComps,
      0 ≤ O.pipLo c ∧ O.pipLo c ≤ 1 ∧ 0 ≤ O.pipHi c ∧ O.pipHi c ≤ 1 ∧
      O.pipLo c ≤ finSum (fun m : Fin C.mDedup => if c.val ∈ C.cset m then O.wLo m else 0) ∧
      (O.pipHi c = 1 ∨
        finSum (fun m : Fin C.mDedup => if c.val ∈ C.cset m then O.wHi m else 0) ≤ O.pipHi c)) :
    ∀ c : Fin P.nComps,
      ofRat (R := R) (O.pipLo c) ≤ compoundPipR P C c ∧
      compoundPipR (R := R) P C c ≤ ofRat (O.pipHi c) := fun c => by
  constructor
  · refine le_trans (ofRat_le (hPip c).2.2.2.2.1) ?_
    rw [ofRat_finSum]; unfold compoundPipR
    refine finSumR_le fun m => ?_
    split
    · exact (hWR m).1
    · rw [ofRat_zero]; exact le_refl 0
  · rcases (hPip c).2.2.2.2.2 with h1 | hle
    · rw [h1]; exact (compoundPipR_bounds P C c).2
    · refine le_trans ?_ (ofRat_le hle)
      rw [ofRat_finSum]; unfold compoundPipR
      refine finSumR_le fun m => ?_
      split
      · exact (hWR m).2
      · rw [ofRat_zero]; exact le_refl 0

/-- **Master Universal Lift (`ruqRatCert_to_witness`, `<= std3`):**
Lifts any monomorphic pure-`Rat` certificate `RuqRatCert P C O` into `RuqCheckWitness.{u} P C O`
over EVERY universe `u` and EVERY `[OrderedExpLogField R]`! -/
public theorem ruqRatCert_to_witness {P : RuqPoolSpec} {C : RuqCertSpec P} {O : RuqOutSpec P C}
    (h : RuqRatCert P C O) : RuqCheckWitness.{u} P C O := by
  let t := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.1, t.2.1,
    fun m => ⟨(t.2.2.1 m).1, (t.2.2.1 m).2.1, (t.2.2.1 m).2.2.2.1, (t.2.2.1 m).2.2.2.2⟩,
    fun c => ⟨(t.2.2.2.2.1 c).1, (t.2.2.2.2.1 c).2.1, (t.2.2.2.2.1 c).2.2.1,
      (t.2.2.2.2.1 c).2.2.2.1⟩,
    t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, ?_⟩
  intro R inst
  have hEbicR : ∀ m : Fin C.mDedup,
      ofRat (R := R) (O.ebicLo m) ≤
        ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ∧
      ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ≤
        ofRat (O.ebicHi m) := fun m => ebicBracket_sound (t.2.2.1 m).2.2.1
  rcases t.2.2.2.1 with ⟨uLo, uHi, hu⟩
  have hZW := ruqWeights_sound t.1 t.2.1 hEbicR hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  have hZPosR : (0 : R) < boltzmannZR P C (ofRat O.eRef) :=
    af_lt_of_lt_of_le (ofRat_pos t.1) hZW.1
  exact ⟨hEbicR, hZW.1, hZW.2.1, hZW.2.2, ruqPip_sound hZW.2.2 t.2.2.2.2.1, fun hflag =>
    tailStepRat_sound h.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 t.1 hZW.1 hZPosR
      (t.2.2.2.2.2.2.2 hflag)⟩

end

#assert_std3 lnBracket_sound
#assert_std3 expNegBracket_sound
#assert_std3 logBinomBracket_sound
#assert_std3 ebicBracket_sound
#assert_std3 ruqRatCert_to_witness

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
