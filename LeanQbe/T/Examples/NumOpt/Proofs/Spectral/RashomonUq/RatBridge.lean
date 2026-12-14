/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
import Init.Grind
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

/-! ### Private `Lean.Grind` Ordered-Ring Instances for `[ArchimedeanField R]` -/

private def powRB {R : Type u} [ArchimedeanField R] (a : R) : Nat → R
  | 0 => ofRat 1
  | n + 1 => powRB a n * a

private theorem archOfNatB_eq {R : Type u} [ArchimedeanField R] (n : Nat) :
    @OfNat.ofNat R n
      (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) =
      ofRat (n : Rat) := by
  cases n with
  | zero => exact ofRat_zero.symm
  | succ _ => rfl

private instance (priority := low) instGrindCommRingB {R : Type u} [ArchimedeanField R] :
    Lean.Grind.CommRing R where
  ofNat := fun | 0 => inferInstance | n + 1 => ⟨ofRat ((n + 1 : Nat) : Rat)⟩
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powRB⟩
  nsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  zsmul := ⟨fun z a => ofRat (z : Rat) * a⟩
  add_assoc := add_assoc; add_comm := add_comm; add_zero := add_zero
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc; mul_comm := mul_comm; mul_one := mul_one; one_mul := one_mul
  left_distrib := left_distrib; right_distrib := right_distrib
  zero_mul := zero_mul; mul_zero := mul_zero; pow_zero _ := rfl; pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofRat ((n + 1 : Nat) : Rat) =
      @OfNat.ofNat R n
        (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩)
        + ofRat ((1 : Nat) : Rat)
    rw [archOfNatB_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNatB_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNatB_eq n]; change ofRat ((n : Int) : Rat) = ofRat (n : Rat)
    rw [Rat.intCast_natCast]

private instance (priority := low) instStdLinearOrderB {R : Type u} [ArchimedeanField R] :
    Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total

private instance (priority := low) instStdLawfulLTB {R : Type u} [ArchimedeanField R] :
    Std.LawfulOrderLT R where
  lt_iff _ _ := lt_iff_le_not_le

private instance (priority := low) instGrindOrderedAddB {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

private instance (priority := low) instGrindOrderedRingB {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[local grind =] private theorem ofRat_zero_b {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[local grind =] private theorem ofRat_one_mul_b {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 1 * x = x := one_mul x
@[local grind =] private theorem mul_ofRat_one_b {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 1 = x := mul_one x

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
    ShortlexLt (C.cset ⟨m, by omega⟩) (C.cset ⟨m + 1, hm⟩)) ∧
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
  have aux : ∀ m : Nat,
      ofRat (R := R) ((List.range m).foldl
        (fun acc j => acc + ratPow u (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) 0) =
      (List.range m).foldl
        (fun acc j => acc + powR (ofRat u) (2 * j + 1) / ofRat ((2 * j + 1 : Nat) : Rat)) 0 := by
    intro m
    induction m with
    | zero => exact ofRat_zero
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ofRat_add, ih, ofRat_div _ _ (by
        have hpos : (0 : Rat) < ((2 * m + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
        grind), ofRat_ratPow]
  exact aux ((deg + 1) / 2)

theorem ofRat_altExpPolyQ (deg : Nat) (r : Rat) :
    ofRat (R := R) (altExpPolyQ deg r) = altExpPolyR deg (ofRat r) := by
  unfold altExpPolyQ altExpPolyR
  have aux : ∀ m : Nat,
      ofRat (R := R) ((List.range m).foldl
        (fun acc i =>
          let term := ratPow r i / (natFact i : Rat)
          if i % 2 = 0 then acc + term else acc - term) 0) =
      (List.range m).foldl
        (fun acc i =>
          let term := powR (ofRat r) i / ofRat (natFact i : Rat)
          if i % 2 = 0 then acc + term else acc - term) 0 := by
    intro m
    induction m with
    | zero => exact ofRat_zero
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hne : (natFact m : Rat) ≠ 0 := by
        have hp : (0 : Rat) < (natFact m : Rat) := Rat.natCast_pos.mpr (natFact_pos m)
        grind
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte]; rw [ofRat_add, ih, ofRat_div _ _ hne, ofRat_ratPow]
      · simp only [hev, ↓reduceIte]; rw [ofRat_sub, ih, ofRat_div _ _ hne, ofRat_ratPow]
  exact aux (deg + 1)

private theorem atanhPolyR_mono_nonneg {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (deg : Nat) :
    atanhPolyR deg a ≤ atanhPolyR deg b := by
  unfold atanhPolyR
  apply mul_le_mul_of_nonneg_left _ (le_of_lt ofRat_two_pos)
  have aux : ∀ m : Nat,
      (List.range m).foldl
        (fun acc j => acc + powR a (2 * j + 1) / ofRat ((2 * j + 1 : Nat) : Rat)) 0 ≤
      (List.range m).foldl
        (fun acc j => acc + powR b (2 * j + 1) / ofRat ((2 * j + 1 : Nat) : Rat)) 0 := by
    intro m
    induction m with
    | zero => exact le_refl 0
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hden : (0 : R) < ofRat ((2 * m + 1 : Nat) : Rat) :=
        ofRat_pos (Rat.natCast_pos.mpr (by omega))
      have hterm : powR a (2 * m + 1) / ofRat ((2 * m + 1 : Nat) : Rat) ≤
          powR b (2 * m + 1) / ofRat ((2 * m + 1 : Nat) : Rat) := by
        rw [div_le_iff hden]
        have hne : ofRat (R := R) ((2 * m + 1 : Nat) : Rat) ≠ 0 := by grind
        rw [div_mul_cancel hne]
        exact powR_le_powR ha hab (2 * m + 1)
      grind
  exact aux ((deg + 1) / 2)

/-- **Soundness of `LnBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem lnBracket_sound {x lo hi : Rat} (h : LnBracket x lo hi) :
    ofRat (R := R) lo ≤ lnR (ofRat x) ∧ lnR (ofRat (R := R) x) ≤ ofRat hi := by
  rcases h with ⟨hxPos, e, m, vLo, vHi, sLo, sHi, remHi, hmLo, hmHi, hxEq,
    hvLo0, hvLoLe, hvLeHi, hv2Lt1, hsLo, hsHi, hrem, hLoBd, hHiBd⟩
  have hmPos : (0 : R) < ofRat m := ofRat_pos (by grind)
  have hpowPos : (0 : R) < ofRat (pow2Z e) := ofRat_pos (pow2Z_pos e)
  have hlnSplit : lnR (ofRat (R := R) x) = lnR (ofRat m) + ofRat (e : Rat) * lnR (ofRat 2) := by
    rw [hxEq, ofRat_mul, OrderedExpLogField.lnR_mul hmPos hpowPos, lnR_pow2Z]
  let uQ : Rat := (m - 1) / (m + 1)
  let uR : R := (ofRat m - ofRat 1) / (ofRat m + ofRat 1)
  have huEq : ofRat (R := R) uQ = uR := by
    dsimp only [uQ, uR]
    rw [ofRat_div _ _ (by grind), ofRat_sub, ofRat_add]
  have hbr := OrderedExpLogField.lnR_atanh_bracket (R := R) (m := ofRat m) (u := uR)
    (ofRat_le hmLo) (ofRat_le hmHi) rfl
  have habsEq : absR uR = ofRat uQ.abs := by rw [← huEq, ofRat_abs]
  have hsqEq : sqR uR = ofRat (ratSq uQ) := by rw [← huEq, ofRat_sq]
  have hremR :
      ofRat (R := R) 2 * powR (absR uR) 15 / (ofRat 15 * (ofRat 1 - sqR uR)) ≤ ofRat remHi := by
    have hvHi0 : (0 : Rat) ≤ vHi := Rat.le_trans hvLo0 (Rat.le_trans hvLoLe hvLeHi)
    have hu2Le : ratSq uQ ≤ ratSq vHi := by
      have habsSq : ratSq uQ.abs = ratSq uQ := by
        rw [rat_abs_eq]; unfold ratSq; split <;> grind
      rw [← habsSq]; unfold ratSq
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hvLeHi (rat_abs_nonneg uQ))
        (Rat.mul_le_mul_of_nonneg_right hvLeHi hvHi0)
    have hdenPos : (0 : Rat) < 15 * (1 - ratSq vHi) := by grind
    have hdenPosU : (0 : Rat) < 15 * (1 - ratSq uQ) := by grind
    have hqLe : 2 * ratPow uQ.abs 15 / (15 * (1 - ratSq uQ)) ≤
        2 * ratPow vHi 15 / (15 * (1 - ratSq vHi)) := by
      rw [rat_div_le_iff hdenPosU,
        show 2 * ratPow vHi 15 / (15 * (1 - ratSq vHi)) * (15 * (1 - ratSq uQ)) =
          (2 * ratPow vHi 15 * (15 * (1 - ratSq uQ))) / (15 * (1 - ratSq vHi)) by grind,
        rat_le_div_iff hdenPos]
      have hpow : ratPow uQ.abs 15 ≤ ratPow vHi 15 := by
        have aux : ∀ k : Nat, ratPow uQ.abs k ≤ ratPow vHi k := fun k => by
          induction k with
          | zero => exact Rat.le_refl
          | succ k ih =>
            rw [ratPow_succ, ratPow_succ]
            exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ih (rat_abs_nonneg uQ))
              (Rat.mul_le_mul_of_nonneg_right hvLeHi (ratPow_nonneg hvHi0 k))
        exact aux 15
      have h1 : 2 * ratPow uQ.abs 15 * (15 * (1 - ratSq vHi)) ≤
          2 * ratPow vHi 15 * (15 * (1 - ratSq vHi)) :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hdenPos)
      have h2 : 2 * ratPow vHi 15 * (15 * (1 - ratSq vHi)) ≤
          2 * ratPow vHi 15 * (15 * (1 - ratSq uQ)) :=
        Rat.mul_le_mul_of_nonneg_left (by grind)
          (Rat.mul_nonneg (by decide) (ratPow_nonneg hvHi0 15))
      exact Rat.le_trans h1 h2
    have hlhs :
        ofRat (R := R) 2 * powR (absR uR) 15 / (ofRat 15 * (ofRat 1 - sqR uR)) =
        ofRat (2 * ratPow uQ.abs 15 / (15 * (1 - ratSq uQ))) := by
      rw [habsEq, hsqEq, ofRat_div _ _ (by grind), ofRat_mul, ofRat_mul, ofRat_sub, ofRat_ratPow]
    rw [hlhs]
    exact ofRat_le (Rat.le_trans hqLe hrem)
  have hbr2 : -(ofRat (R := R) remHi) ≤ lnR (ofRat m) - atanhPolyR 13 uR ∧
      lnR (ofRat m) - atanhPolyR 13 uR ≤ ofRat remHi :=
    absR_le_iff.mp (le_trans hbr hremR)
  have hpolyBd :
      ofRat (R := R) (if m < 1 then -(sHi + remHi) else sLo - remHi) ≤ lnR (ofRat m) ∧
      lnR (ofRat (R := R) m) ≤ ofRat (if m < 1 then -(sLo - remHi) else sHi + remHi) := by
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
    by_cases hmlt : m < 1
    · simp only [hmlt, ↓reduceIte]
      have huNeg : uR ≤ 0 := by
        rw [← huEq, ← ofRat_zero]; apply ofRat_le
        dsimp only [uQ]; rw [rat_div_le_iff (by grind)]; grind
      have habsNeg : absR uR = -uR := absR_of_nonpos huNeg
      have hpolyNeg : atanhPolyR 13 uR = -atanhPolyR 13 (absR uR) := by
        rw [habsNeg, atanhPolyR_neg]; grind
      rw [hpolyNeg] at hbr2
      rw [ofRat_neg, ofRat_add, ofRat_neg, ofRat_sub]
      grind
    · simp only [hmlt, ↓reduceIte]
      have huNN : 0 ≤ uR := by
        rw [← huEq, ← ofRat_zero]; apply ofRat_le
        dsimp only [uQ]; rw [rat_le_div_iff (by grind)]; grind
      have habsPos : absR uR = uR := absR_of_nonneg huNN
      rw [habsPos] at hsLoR hsHiR
      rw [ofRat_sub, ofRat_add]
      grind
  have helnBd :
      ofRat (R := R) (if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2LoBits
                      else (e : Rat) * f64ValRat ruqLn2HiBits) ≤
        ofRat (e : Rat) * lnR (ofRat 2) ∧
      ofRat (R := R) (e : Rat) * lnR (ofRat 2) ≤
        ofRat (if 0 ≤ e then (e : Rat) * f64ValRat ruqLn2HiBits
               else (e : Rat) * f64ValRat ruqLn2LoBits) := by
    have hlo2 := ruqLn2Lo_le_lnR_two (R := R)
    have hhi2 := lnR_two_le_ruqLn2Hi (R := R)
    by_cases he0 : 0 ≤ e
    · simp only [he0, ↓reduceIte, ofRat_mul]
      have heR : (0 : R) ≤ ofRat (e : Rat) :=
        ofRat_nonneg (Rat.intCast_le_intCast.mpr he0)
      exact ⟨mul_le_mul_of_nonneg_left hlo2 heR, mul_le_mul_of_nonneg_left hhi2 heR⟩
    · simp only [he0, ↓reduceIte, ofRat_mul]
      have hneR : (0 : R) ≤ -ofRat (R := R) (e : Rat) := by
        rw [← ofRat_neg, ← Rat.intCast_neg]
        exact ofRat_nonneg (Rat.intCast_le_intCast.mpr (show (0 : Int) ≤ -e by omega))
      have h1 := mul_le_mul_of_nonneg_left hhi2 hneR
      have h2 := mul_le_mul_of_nonneg_left hlo2 hneR
      grind
  rw [hlnSplit]
  have hloAll := ofRat_le (R := R) hLoBd
  have hhiAll := ofRat_le (R := R) hHiBd
  rw [ofRat_add] at hloAll hhiAll
  exact ⟨by grind, by grind⟩

/-- **Soundness of `ExpNegBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem expNegBracket_sound {xLo xHi lo hi : Rat} (h : ExpNegBracket xLo xHi lo hi)
    {x : R} (hxLo : ofRat xLo ≤ x) (hxHi : x ≤ ofRat xHi) :
    ofRat (R := R) lo ≤ expR (-x) ∧ expR (-x) ≤ ofRat hi := by
  rcases h with ⟨_, _, _, _, hHiCase, hLoCase⟩
  constructor
  · have hstep : expR (-ofRat (R := R) xHi) ≤ expR (-x) := expR_neg_anti hxHi
    refine le_trans ?_ hstep
    rcases hLoCase with rfl | ⟨k2, rHi, hr0, hr7, hsub, hloLe⟩
    · rw [ofRat_zero (R := R)]; exact le_of_lt (OrderedExpLogField.expR_pos (-ofRat (R := R) xHi))
    · have hbr := (OrderedExpLogField.expR_neg_taylor_bracket (R := R) (ofRat_nonneg hr0)
        (ofRat_le hr7)).1
      have hkLe : ofRat (R := R) xHi - ofRat (k2 : Rat) * lnR (ofRat 2) ≤ ofRat rHi := by
        have h1 := mul_le_mul_of_nonneg_left (ruqLn2Lo_le_lnR_two (R := R))
          (ofRat_nonneg (Rat.natCast_nonneg (a := k2)))
        have h2 := ofRat_le (R := R) hsub
        rw [ofRat_sub, ofRat_mul] at h2
        grind
      have hexpR : altExpPolyR 15 (ofRat rHi) ≤
          expR (-(ofRat (R := R) xHi - ofRat (k2 : Rat) * lnR (ofRat 2))) :=
        le_trans hbr (expR_neg_anti hkLe)
      have hmul := mul_le_mul_of_nonneg_right hexpR
        (ofRat_nonneg (Rat.le_of_lt (pow2Z_pos (-(k2 : Int)))))
      rw [← expR_neg_nat_mul_ln2 (R := R) k2, ← OrderedExpLogField.expR_add] at hmul
      have harg : -(ofRat (R := R) xHi - ofRat (k2 : Rat) * lnR (ofRat 2)) +
          -(ofRat (k2 : Rat) * lnR (ofRat 2)) = -ofRat xHi := by grind
      rw [harg, expR_neg_nat_mul_ln2 (R := R) k2] at hmul
      have hloR := ofRat_le (R := R) hloLe
      rw [ofRat_mul, ofRat_altExpPolyQ] at hloR
      exact le_trans hloR hmul
  · have hstep : expR (-x) ≤ expR (-ofRat (R := R) xLo) := expR_neg_anti hxLo
    refine le_trans hstep ?_
    rcases hHiCase with ⟨hx709, hminLe⟩ | ⟨k1, rLo, hr0, hr7, hsub, hhiLe⟩
    · exact le_trans (expR_neg_709_le_minNorm (ofRat_le hx709)) (ofRat_le hminLe)
    · have hbr := (OrderedExpLogField.expR_neg_taylor_bracket (R := R) (ofRat_nonneg hr0)
        (ofRat_le hr7)).2
      have hkLe : ofRat (R := R) rLo ≤ ofRat xLo - ofRat (k1 : Rat) * lnR (ofRat 2) := by
        have h1 := mul_le_mul_of_nonneg_left (lnR_two_le_ruqLn2Hi (R := R))
          (ofRat_nonneg (Rat.natCast_nonneg (a := k1)))
        have h2 := ofRat_le (R := R) hsub
        rw [ofRat_sub, ofRat_mul] at h2
        grind
      have hexpR : expR (-(ofRat (R := R) xLo - ofRat (k1 : Rat) * lnR (ofRat 2))) ≤
          altExpPolyR 14 (ofRat rLo) :=
        le_trans (expR_neg_anti hkLe) hbr
      have hmul := mul_le_mul_of_nonneg_right hexpR
        (ofRat_nonneg (Rat.le_of_lt (pow2Z_pos (-(k1 : Int)))))
      rw [← expR_neg_nat_mul_ln2 (R := R) k1, ← OrderedExpLogField.expR_add] at hmul
      have harg : -(ofRat (R := R) xLo - ofRat (k1 : Rat) * lnR (ofRat 2)) +
          -(ofRat (k1 : Rat) * lnR (ofRat 2)) = -ofRat xLo := by grind
      rw [harg, expR_neg_nat_mul_ln2 (R := R) k1] at hmul
      have hhiR := ofRat_le (R := R) hhiLe
      rw [ofRat_mul, ofRat_altExpPolyQ] at hhiR
      exact le_trans hmul hhiR

private abbrev rChoose := Spec.Spectral.RashomonUq.natChoose

/-- **Soundness of `LogBinomBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem logBinomBracket_sound {nComps k : Nat} {lo hi : Rat}
    (h : LogBinomBracket nComps k lo hi) :
    ofRat (R := R) lo ≤ lnR (ofRat (Spec.Spectral.RashomonUq.natChoose nComps k : Rat)) ∧
    lnR (ofRat (R := R) (Spec.Spectral.RashomonUq.natChoose nComps k : Rat)) ≤ ofRat hi := by
  rcases h with ⟨hkLe, _, loSeq, hiSeq, hlo0, hhi0, hstep, hloEnd, hhiEnd⟩
  have hind : ∀ j : Nat, j ≤ k →
      ofRat (R := R) (loSeq j) ≤ lnR (ofRat (rChoose nComps j : Rat)) ∧
      lnR (ofRat (R := R) (rChoose nComps j : Rat)) ≤ ofRat (hiSeq j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hlo0, hhi0, show rChoose nComps 0 = 1 from natChoose_zero nComps,
        show ((1 : Nat) : Rat) = 1 from rfl, lnR_one, ofRat_zero]
      exact ⟨le_refl _, le_refl _⟩
    | succ j ih =>
      intro hj
      obtain ⟨ihLo, ihHi⟩ := ih (by omega)
      obtain ⟨aLo, aHi, bLo, bHi, hA, hB, _, hLoStep, hHiStep⟩ := hstep j (by omega)
      obtain ⟨hALo, hAHi⟩ := lnBracket_sound (R := R) hA
      obtain ⟨hBLo, hBHi⟩ := lnBracket_sound (R := R) hB
      have hlnNext : lnR (ofRat (R := R) (rChoose nComps (j + 1) : Rat)) =
          lnR (ofRat (rChoose nComps j : Rat)) +
          (lnR (ofRat ((nComps - j : Nat) : Rat)) - lnR (ofRat ((j + 1 : Nat) : Rat))) := by
        rw [lnR_choose_eq_sum nComps (j + 1) (by omega),
          lnR_choose_eq_sum nComps j (by omega), List.range_succ, List.foldl_append]
        rfl
      have hchooseGe1 : (1 : Nat) ≤ rChoose nComps (j + 1) :=
        natChoose_pos nComps (j + 1) (by omega)
      have hlnNN : (0 : R) ≤ lnR (ofRat (rChoose nComps (j + 1) : Rat)) := by
        rw [← lnR_one (R := R)]
        exact OrderedExpLogField.lnR_mono zero_lt_one
          (ofRat_le (by
            have h1 : ((1 : Nat) : Rat) ≤ (rChoose nComps (j + 1) : Rat) :=
              Rat.natCast_le_natCast.mpr hchooseGe1
            exact h1))
      constructor
      · rcases hLoStep with h0 | hle
        · rw [h0, ofRat_zero]; exact hlnNN
        · have hleR := ofRat_le (R := R) hle
          rw [ofRat_add, ofRat_sub] at hleR
          rw [hlnNext]; grind
      · have hhiR := ofRat_le (R := R) hHiStep
        rw [ofRat_add, ofRat_sub] at hhiR
        rw [hlnNext]; grind
  obtain ⟨h1, h2⟩ := hind k (Nat.le_refl k)
  exact ⟨le_trans (ofRat_le hloEnd) h1, le_trans h2 (ofRat_le hhiEnd)⟩

/-- **Soundness of `EbicBracket` over EVERY `[OrderedExpLogField R]` (`<= std3`).** -/
public theorem ebicBracket_sound {nRaw : Nat} {nEff : Rat} {nComps : Nat} {gamma rss : Rat}
    {k : Nat} {lo hi : Rat} (h : EbicBracket nRaw nEff nComps gamma rss k lo hi) :
    ofRat (R := R) lo ≤ ebicR nRaw nEff nComps gamma rss k ∧
    ebicR (R := R) nRaw nEff nComps gamma rss k ≤ ofRat hi := by
  rcases h with ⟨hnRaw, hnEff, hgam, hrss, hkLe,
    lnNrLo, lnNrHi, lnNeLo, lnNeHi, lnRLo, lnRHi, lbLo, lbHi, g2Lo, g2Hi,
    hNr, hNe, hR, hLb, hg2Lo0, hg2LoLe, hg2HiGe, hloBd, hhiBd⟩
  obtain ⟨hNrLo, hNrHi⟩ := lnBracket_sound (R := R) hNr
  obtain ⟨hNeLo, hNeHi⟩ := lnBracket_sound (R := R) hNe
  obtain ⟨hRLo, hRHi⟩ := lnBracket_sound (R := R) hR
  obtain ⟨hLbLo, hLbHi⟩ := logBinomBracket_sound (R := R) hLb
  have hdiv : lnR (ofRat (R := R) rss / ofRat (nRaw : Rat)) =
      lnR (ofRat rss) - lnR (ofRat (nRaw : Rat)) :=
    lnR_div (ofRat_pos hrss) (ofRat_pos (Rat.natCast_pos.mpr hnRaw))
  have hneNN : (0 : R) ≤ ofRat nEff := ofRat_nonneg (by grind)
  have hkNN : (0 : R) ≤ ofRat (k : Rat) := ofRat_nonneg Rat.natCast_nonneg
  have hlbNN : (0 : R) ≤ ofRat lbLo := ofRat_nonneg hLb.2.1
  have hlnLbNN : (0 : R) ≤ lnR (ofRat (rChoose nComps k : Rat)) :=
    le_trans hlbNN hLbLo
  have hfitLo : ofRat (R := R) nEff * (ofRat lnRLo - ofRat lnNrHi) ≤
      ofRat nEff * (lnR (ofRat rss) - lnR (ofRat (nRaw : Rat))) :=
    mul_le_mul_of_nonneg_left (by grind) hneNN
  have hfitHi : ofRat (R := R) nEff * (lnR (ofRat rss) - lnR (ofRat (nRaw : Rat))) ≤
      ofRat nEff * (ofRat lnRHi - ofRat lnNrLo) :=
    mul_le_mul_of_nonneg_left (by grind) hneNN
  have hpenLo : ofRat (R := R) (k : Rat) * ofRat lnNeLo ≤ ofRat (k : Rat) * lnR (ofRat nEff) :=
    mul_le_mul_of_nonneg_left hNeLo hkNN
  have hpenHi : ofRat (R := R) (k : Rat) * lnR (ofRat nEff) ≤ ofRat (k : Rat) * ofRat lnNeHi :=
    mul_le_mul_of_nonneg_left hNeHi hkNN
  have hgtLo : ofRat (R := R) g2Lo * ofRat lbLo ≤
      ofRat (2 * gamma) * lnR (ofRat (rChoose nComps k : Rat)) :=
    le_trans (mul_le_mul_of_nonneg_right (ofRat_le hg2LoLe) hlbNN)
      (mul_le_mul_of_nonneg_left hLbLo (ofRat_nonneg (by grind)))
  have hgtHi : ofRat (R := R) (2 * gamma) * lnR (ofRat (rChoose nComps k : Rat)) ≤
      ofRat g2Hi * ofRat lbHi :=
    le_trans (mul_le_mul_of_nonneg_left hLbHi (ofRat_nonneg (by grind)))
      (mul_le_mul_of_nonneg_right (ofRat_le hg2HiGe) (le_trans hlnLbNN hLbHi))
  have hloR := ofRat_le (R := R) hloBd
  have hhiR := ofRat_le (R := R) hhiBd
  rw [ofRat_add, ofRat_add, ofRat_mul, ofRat_sub, ofRat_mul, ofRat_mul] at hloR hhiR
  unfold ebicR; rw [hdiv]
  exact ⟨by grind, by grind⟩

private theorem ratio_le_one_of_pos {a Z : R} (ha : 0 ≤ a) (hZ : 0 < Z) :
    a / (Z + a) ≤ ofRat 1 := by
  have hZa : 0 < Z + a := by grind
  rw [div_le_iff hZa, one_mul]; grind

private theorem ratio_mono_both {a A Z zLo : R} (ha0 : 0 ≤ a) (haA : a ≤ A)
    (hzPos : 0 < zLo) (hzLe : zLo ≤ Z) :
    a / (Z + a) ≤ A / (zLo + A) := by
  have hZa : 0 < Z + a := by grind
  have hZA : 0 < zLo + A := by grind
  have hne : zLo + A ≠ 0 := by grind
  rw [div_le_iff hZa]
  have h1 : a * zLo ≤ A * Z :=
    le_trans (mul_le_mul_of_nonneg_right haA (le_of_lt hzPos))
      (mul_le_mul_of_nonneg_left hzLe (le_trans ha0 haA))
  have h2 : a * (zLo + A) ≤ A * (Z + a) := by grind
  have h3 : A / (zLo + A) * (Z + a) * (zLo + A) = A * (Z + a) := by
    rw [show A / (zLo + A) * (Z + a) * (zLo + A) = (A / (zLo + A) * (zLo + A)) * (Z + a) by grind,
      div_mul_cancel hne]
  rw [← h3] at h2
  by_cases hres : a ≤ A / (zLo + A) * (Z + a)
  · exact hres
  · exfalso
    have := mul_lt_mul_of_pos_right (by grind : A / (zLo + A) * (Z + a) < a) hZA
    grind

/-- **Master Universal Lift (`ruqRatCert_to_witness`, `<= std3`):**
Lifts any monomorphic pure-`Rat` certificate `RuqRatCert P C O` into `RuqCheckWitness.{u} P C O`
over EVERY universe `u` and EVERY `[OrderedExpLogField R]`! -/
public theorem ruqRatCert_to_witness {P : RuqPoolSpec} {C : RuqCertSpec P} {O : RuqOutSpec P C}
    (h : RuqRatCert P C O) : RuqCheckWitness.{u} P C O := by
  rcases h with ⟨hnRaw, hp1, hnComps, hnPool, hkC, hkP, hnEff, hgam, htol, hCid, hPool, hCset,
    hShort, hMap, hRep, hzLoPos, hzLoLeHi, hM, ⟨uLo, uHi, hExp, hzLoSum, hzHiSum, hWStep⟩,
    hPip, hTailNN, hTailLe1, hTailRat⟩
  refine ⟨hnRaw, hp1, hnComps, hnPool, hkC, hkP, hnEff, hgam, htol, hCid, hPool, hCset,
    hShort, hMap, hRep, hzLoPos, hzLoLeHi,
    fun m => ⟨(hM m).1, (hM m).2.1, (hM m).2.2.2.1, (hM m).2.2.2.2⟩,
    fun c => ⟨(hPip c).1, (hPip c).2.1, (hPip c).2.2.1, (hPip c).2.2.2.1⟩,
    hTailNN, hTailLe1, ?_⟩
  intro R inst
  have hEbicR : ∀ m : Fin C.mDedup,
      ofRat (R := R) (O.ebicLo m) ≤
        ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ∧
      ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length ≤
        ofRat (O.ebicHi m) := fun m => ebicBracket_sound (hM m).2.2.1
  have hUR : ∀ m : Fin C.mDedup,
      ofRat (R := R) (uLo m) ≤ boltzmannUnnormR P C (ofRat O.eRef) m ∧
      boltzmannUnnormR (R := R) P C (ofRat O.eRef) m ≤ ofRat (uHi m) := fun m => by
    unfold boltzmannUnnormR
    have hxLo : ofRat (R := R) ((1 / 2) * (O.ebicLo m - O.eRef)) ≤
        ofRat (1 / 2) * (ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length -
          ofRat O.eRef) := by
      rw [ofRat_mul, ofRat_sub]
      exact mul_le_mul_of_nonneg_left (by have := (hEbicR m).1; grind) (ofRat_nonneg (by grind))
    have hxHi :
        ofRat (R := R) (1 / 2) *
          (ebicR P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length - ofRat O.eRef) ≤
        ofRat ((1 / 2) * (O.ebicHi m - O.eRef)) := by
      rw [ofRat_mul, ofRat_sub]
      exact mul_le_mul_of_nonneg_left (by have := (hEbicR m).2; grind) (ofRat_nonneg (by grind))
    exact expNegBracket_sound (hExp m) hxLo hxHi
  have hZLoR : ofRat (R := R) O.zLo ≤ boltzmannZR P C (ofRat O.eRef) := by
    refine le_trans (ofRat_le hzLoSum) ?_
    rw [ofRat_finSum]; exact finSumR_le fun m => (hUR m).1
  have hZHiR : boltzmannZR (R := R) P C (ofRat O.eRef) ≤ ofRat O.zHi := by
    refine le_trans ?_ (ofRat_le hzHiSum)
    rw [ofRat_finSum]; exact finSumR_le fun m => (hUR m).2
  have hZPosR : (0 : R) < boltzmannZR P C (ofRat O.eRef) :=
    lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt (ofRat_pos hzLoPos)) hZLoR,
      fun hle => (lt_iff_le_not_le.mp (ofRat_pos (R := R) hzLoPos)).2 (le_trans hZLoR hle)⟩
  have hZHiPosR : (0 : R) < ofRat O.zHi := ofRat_pos (by grind)
  have hWR : ∀ m : Fin C.mDedup,
      ofRat (R := R) (O.wLo m) ≤ boltzmannWeightsR P C m ∧
      boltzmannWeightsR (R := R) P C m ≤ ofRat (O.wHi m) := fun m => by
    rw [← boltzmannWeightsR_shift_eq P C (ofRat O.eRef) m]
    constructor
    · refine le_trans (ofRat_le (hWStep m).1) ?_
      rw [ofRat_div _ _ (by grind), div_le_iff hZHiPosR]
      have h1 : ofRat (R := R) (uLo m) ≤ boltzmannUnnormR P C (ofRat O.eRef) m := (hUR m).1
      have huPos : (0 : R) < boltzmannUnnormR P C (ofRat O.eRef) m :=
        OrderedExpLogField.expR_pos _
      have h2 := mul_le_mul_of_nonneg_left hZHiR (le_of_lt (div_pos huPos hZPosR))
      have hne : boltzmannZR (R := R) P C (ofRat O.eRef) ≠ 0 :=
        fun h => (lt_iff_le_not_le.mp hZPosR).2 (by rw [h]; exact le_refl (0 : R))
      rw [div_mul_cancel hne] at h2
      exact le_trans h1 h2
    · rcases (hWStep m).2 with h1 | hle
      · rw [h1, boltzmannWeightsR_shift_eq]; exact (boltzmannWeightsR_bounds P C m).2
      · refine le_trans ?_ (ofRat_le hle)
        rw [ofRat_div _ _ (by grind), div_le_iff hZPosR]
        have h1 : boltzmannUnnormR (R := R) P C (ofRat O.eRef) m ≤ ofRat (uHi m) := (hUR m).2
        have huNN : (0 : R) ≤ ofRat (uHi m) :=
          le_trans (le_of_lt (OrderedExpLogField.expR_pos _)) h1
        have h2 := mul_le_mul_of_nonneg_left hZLoR (div_nonneg huNN (ofRat_pos hzLoPos))
        have hne : ofRat (R := R) O.zLo ≠ 0 := by
          have hp := ofRat_pos (R := R) hzLoPos; grind
        rw [div_mul_cancel hne] at h2
        exact le_trans h1 h2
  have hPipR : ∀ c : Fin P.nComps,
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
  refine ⟨hEbicR, hZLoR, hZHiR, hWR, hPipR, fun hflag => ?_⟩
  rcases hTailRat hflag with ⟨hUnPos, hkMin, hT1 | hTBound⟩
  · refine ⟨hUnPos, hkMin, ?_⟩
    rw [hT1]
    have hnn : ∀ m : Nat,
        (0 : R) ≤ (List.range m).foldl
          (fun acc k =>
            if P.kMinUnseen ≤ k then
              acc + ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
                expR (-(ofRat (1 / 2) *
                  (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                    ofRat O.eRef)))
            else acc) 0 := by
      intro m; induction m with
      | zero => exact le_refl 0
      | succ m ih =>
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        split
        · have hterm : (0 : R) ≤ ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps m : Rat) *
              expR (-(ofRat (1 / 2) *
                (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo m -
                  ofRat O.eRef))) :=
            mul_nonneg (ofRat_nonneg Rat.natCast_nonneg)
              (le_of_lt (OrderedExpLogField.expR_pos _))
          grind
        · exact ih
    exact ratio_le_one_of_pos (hnn (P.kCap + 1)) hZPosR
  · rcases hTBound with ⟨lnUrLo, lnUrHi, lnNrLo, lnNrHi, lnNeLo, lnNeHi, g2Lo, zUnHi,
      lbLo, lbHi, hLo, tLo, tHi, hUrLn, hNrLn, hNeLn, hg2Le, hzUnNN, hkStep, hSumLe, hDivLe⟩
    refine ⟨hUnPos, hkMin, ?_⟩
    obtain ⟨hUrLo, _⟩ := lnBracket_sound (R := R) hUrLn
    obtain ⟨_, hNrHi⟩ := lnBracket_sound (R := R) hNrLn
    obtain ⟨hNeLo, _⟩ := lnBracket_sound (R := R) hNeLn
    have hTermLe : ∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
        ofRat (R := R) (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
          expR (-(ofRat (1 / 2) *
            (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef))) ≤
          ofRat (tHi k) := fun k hk1 hk2 => by
      obtain ⟨hLbK, _, hhLe, hExpK⟩ := hkStep k hk1 hk2
      obtain ⟨hLbLoR, hLbHiR⟩ := logBinomBracket_sound (R := R) hLbK
      have hChPos : (0 : R) < ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) :=
        ofRat_pos (Rat.natCast_pos.mpr (natChoose_pos P.nComps k (by omega)))
      have hProdEq :
          ofRat (R := R) (rChoose P.nComps k : Rat) *
            expR (-(ofRat (1 / 2) *
              (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef))) =
          expR (-(ofRat (1 / 2) *
            (ofRat P.nEff * (lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat))) -
              ofRat O.eRef + ofRat (k : Rat) * lnR (ofRat P.nEff) +
              ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat))))) := by
        have hchEq : ofRat (R := R) (rChoose P.nComps k : Rat) =
            expR (lnR (ofRat (rChoose P.nComps k : Rat))) :=
          (OrderedExpLogField.expR_lnR hChPos).symm
        calc
          ofRat (R := R) (rChoose P.nComps k : Rat) *
              expR (-(ofRat (1 / 2) *
                (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k - ofRat O.eRef)))
              = expR (lnR (ofRat (rChoose P.nComps k : Rat))) *
                  expR (-(ofRat (1 / 2) *
                    (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                      ofRat O.eRef))) :=
            congrArg (· * _) hchEq
          _ = expR (lnR (ofRat (rChoose P.nComps k : Rat)) +
                -(ofRat (1 / 2) *
                  (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                    ofRat O.eRef))) := (OrderedExpLogField.expR_add _ _).symm
          _ = _ := by
            congr 1
            unfold ebicR
            rw [lnR_div (ofRat_pos hUnPos) (ofRat_pos (Rat.natCast_pos.mpr hnRaw))]
            have hhalf2 : ofRat (R := R) (1 / 2) * ofRat (2 * (P.gamma - 1)) =
                ofRat (1 / 2) * ofRat (2 * P.gamma) - ofRat 1 := by
              rw [← ofRat_mul, ← ofRat_mul, ← ofRat_sub]; exact congrArg ofRat (by grind)
            have hchTerm :
                ofRat (R := R) (1 / 2) *
                  (ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat))) =
                ofRat (1 / 2) * (ofRat (2 * P.gamma) * lnR (ofRat (rChoose P.nComps k : Rat))) -
                  lnR (ofRat (rChoose P.nComps k : Rat)) := by
              rw [← mul_assoc, hhalf2]; grind
            have hA :
                ofRat (R := R) (1 / 2) *
                  (ofRat P.nEff * (lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat))) +
                    ofRat (k : Rat) * lnR (ofRat P.nEff) +
                    ofRat (2 * P.gamma) * lnR (ofRat (rChoose P.nComps k : Rat)) -
                    ofRat O.eRef) =
                ofRat (1 / 2) *
                  (ofRat P.nEff * (lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat))) -
                    ofRat O.eRef + ofRat (k : Rat) * lnR (ofRat P.nEff)) +
                ofRat (1 / 2) * (ofRat (2 * P.gamma) * lnR (ofRat (rChoose P.nComps k : Rat))) := by
              grind
            have hB :
                ofRat (R := R) (1 / 2) *
                  (ofRat P.nEff * (lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat))) -
                    ofRat O.eRef + ofRat (k : Rat) * lnR (ofRat P.nEff) +
                    ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat))) =
                ofRat (1 / 2) *
                  (ofRat P.nEff * (lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat))) -
                    ofRat O.eRef + ofRat (k : Rat) * lnR (ofRat P.nEff)) +
                ofRat (1 / 2) *
                  (ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat))) := by
              rw [left_distrib]
            rw [hA, hB, hchTerm]; grind
      rw [hProdEq]
      have hGtLe :
          ofRat (R := R) (if 0 ≤ g2Lo then g2Lo * lbLo k else g2Lo * lbHi k) ≤
          ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat)) := by
        have hlnNN : (0 : R) ≤ lnR (ofRat (rChoose P.nComps k : Rat)) :=
          le_trans (ofRat_nonneg hLbK.2.1) hLbLoR
        by_cases hg0 : 0 ≤ g2Lo
        · simp only [hg0, ↓reduceIte]; rw [ofRat_mul]
          exact le_trans (mul_le_mul_of_nonneg_right (ofRat_le hg2Le) (ofRat_nonneg hLbK.2.1))
            (mul_le_mul_of_nonneg_left hLbLoR (ofRat_nonneg (Rat.le_trans hg0 hg2Le)))
        · simp only [hg0, ↓reduceIte]; rw [ofRat_mul]
          have hgNeg : g2Lo ≤ 0 := by grind
          have hhiNN : (0 : R) ≤ ofRat (lbHi k) := le_trans hlnNN hLbHiR
          by_cases hgm : 0 ≤ 2 * (P.gamma - 1)
          · have h1 : ofRat (R := R) g2Lo * ofRat (lbHi k) ≤ 0 := by
              have := mul_nonneg (ofRat_nonneg (by grind : 0 ≤ -g2Lo)) hhiNN
              rw [ofRat_neg] at this; grind
            exact le_trans h1 (mul_nonneg (ofRat_nonneg hgm) hlnNN)
          · have h1 : ofRat (R := R) g2Lo * ofRat (lbHi k) ≤
                ofRat (2 * (P.gamma - 1)) * ofRat (lbHi k) :=
              mul_le_mul_of_nonneg_right (ofRat_le hg2Le) hhiNN
            have h2 : ofRat (R := R) (2 * (P.gamma - 1)) * ofRat (lbHi k) ≤
                ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat)) := by
              have := mul_le_mul_of_nonneg_left hLbHiR
                (ofRat_nonneg (by grind : 0 ≤ -(2 * (P.gamma - 1))))
              rw [ofRat_neg] at this; grind
            exact le_trans h1 h2
      have hArgGe : ofRat (R := R) (hLo k) ≤
          ofRat (1 / 2) *
            (ofRat P.nEff * (lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat))) -
              ofRat O.eRef + ofRat (k : Rat) * lnR (ofRat P.nEff) +
              ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat))) := by
        have h1 := ofRat_le (R := R) hhLe
        rw [ofRat_mul, ofRat_add, ofRat_add, ofRat_sub, ofRat_mul, ofRat_sub, ofRat_mul] at h1
        have hfit := mul_le_mul_of_nonneg_left (by grind :
            ofRat (R := R) lnUrLo - ofRat lnNrHi ≤
              lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat)))
          (ofRat_nonneg (by grind : (0 : Rat) ≤ P.nEff))
        have hpen := mul_le_mul_of_nonneg_left hNeLo (ofRat_nonneg (Rat.natCast_nonneg (a := k)))
        have hsum := mul_le_mul_of_nonneg_left (by grind :
            ofRat (R := R) P.nEff * (ofRat lnUrLo - ofRat lnNrHi) - ofRat O.eRef +
              ofRat (k : Rat) * ofRat lnNeLo +
              ofRat (if 0 ≤ g2Lo then g2Lo * lbLo k else g2Lo * lbHi k) ≤
            ofRat P.nEff * (lnR (ofRat P.unseenRssLo) - lnR (ofRat (P.nRaw : Rat))) -
              ofRat O.eRef + ofRat (k : Rat) * lnR (ofRat P.nEff) +
              ofRat (2 * (P.gamma - 1)) * lnR (ofRat (rChoose P.nComps k : Rat)))
          (ofRat_nonneg (by grind : (0 : Rat) ≤ 1 / 2))
        exact le_trans h1 hsum
      have hexp := (expNegBracket_sound (R := R) hExpK (le_refl _) (le_refl _)).2
      exact le_trans (expR_neg_anti hArgGe) hexp
    have hSumR :
        (0 : R) ≤ (List.range (P.kCap + 1)).foldl
          (fun acc k =>
            if P.kMinUnseen ≤ k then
              acc + ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
                expR (-(ofRat (1 / 2) *
                  (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                    ofRat O.eRef)))
            else acc) 0 ∧
        (List.range (P.kCap + 1)).foldl
          (fun acc k =>
            if P.kMinUnseen ≤ k then
              acc + ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
                expR (-(ofRat (1 / 2) *
                  (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                    ofRat O.eRef)))
            else acc) 0 ≤
          ofRat ((List.range (P.kCap + 1)).foldl
            (fun acc k => if P.kMinUnseen ≤ k then acc + tHi k else acc) 0) := by
      have aux : ∀ m : Nat, m ≤ P.kCap + 1 →
          (0 : R) ≤ (List.range m).foldl
            (fun acc k =>
              if P.kMinUnseen ≤ k then
                acc + ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
                  expR (-(ofRat (1 / 2) *
                    (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                      ofRat O.eRef)))
              else acc) 0 ∧
          (List.range m).foldl
            (fun acc k =>
              if P.kMinUnseen ≤ k then
                acc + ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps k : Rat) *
                  expR (-(ofRat (1 / 2) *
                    (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo k -
                      ofRat O.eRef)))
              else acc) 0 ≤
            ofRat ((List.range m).foldl
              (fun acc k => if P.kMinUnseen ≤ k then acc + tHi k else acc) 0) := by
        intro m
        induction m with
        | zero =>
          intro _
          rw [List.range_zero, List.foldl_nil, List.foldl_nil, ofRat_zero]
          exact ⟨le_refl _, le_refl _⟩
        | succ m ih =>
          intro hm
          obtain ⟨ih0, ihLe⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          by_cases hkm : P.kMinUnseen ≤ m
          · simp only [hkm, ↓reduceIte, ofRat_add]
            have htermNN : (0 : R) ≤ ofRat (Spec.Spectral.RashomonUq.natChoose P.nComps m : Rat) *
                expR (-(ofRat (1 / 2) *
                  (ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma P.unseenRssLo m -
                    ofRat O.eRef))) :=
              mul_nonneg (ofRat_nonneg Rat.natCast_nonneg)
                (le_of_lt (OrderedExpLogField.expR_pos _))
            have htm := hTermLe m hkm (by omega)
            exact ⟨by grind, by grind⟩
          · simp only [hkm, ↓reduceIte]
            exact ⟨ih0, ihLe⟩
      exact aux (P.kCap + 1) (Nat.le_refl _)
    have hLeZUn : _ ≤ ofRat (R := R) zUnHi := le_trans hSumR.2 (ofRat_le hSumLe)
    refine le_trans (ratio_mono_both hSumR.1 hLeZUn (ofRat_pos hzLoPos) hZLoR) ?_
    rw [← ofRat_add, ← ofRat_div _ _ (by grind)]
    exact ofRat_le hDivLe

end

#assert_std3 lnBracket_sound
#assert_std3 expNegBracket_sound
#assert_std3 logBinomBracket_sound
#assert_std3 ebicBracket_sound
#assert_std3 ruqRatCert_to_witness

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
