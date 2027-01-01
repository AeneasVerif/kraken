/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore
public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetMaybeFlushFloat
public import Kraken.Float.NondetFlushFloat
public import Kraken.Float.NondetExactFloat
public import Kraken.Float.NondetExactNormalFloat
public import Kraken.Float.ArchFloatCore
public import Kraken.Float.X64ParamFloat
public import Kraken.Float.X64DefaultFloat
public import Kraken.Float.AArch64ParamFloat
public import Kraken.Float.AArch64DefaultFloat
public import Kraken.Float.RV64GCParamFloat
public import Kraken.Float.RV64GCDefaultFloat
public import Kraken.Float.SpecEval.Core

/-! # SpecEval: Executable Testing, Enumeration, and Arch Evaluators for All 12 Float Specs -/

@[expose] public section

namespace SpecEval

open Float.Model UnpackedFloat
open NondetFloatCore (Bits Val Ideal WP havoc Representable NormalRep BracketsOn SignOk
  emin emax minNormal maxFinite afterTinyBound ratTrunc IntRnd InRange CmpPred qnan
  binary16 bfloat16 binary128 F16 BF16 F32 F64 F128)
open ArchFloatCore (Mode halfMaxUlp halfTinyBound isTinyBefore isTinyAfter isSqrtTinyBefore
  isSqrtTinyAfter zeroSign SignExact OverflowsToInf RoundsMode SqrtRoundsMode RoundsWithFlush
  SqrtRoundsWithFlush IntRoundMode realizeMode toIntCore)

/-! ## Section 4: Verified `SpecEnum` & `SpecTest` Adapters for All 6 `Nondet*Float` Models -/

section NondetAdapters
local macro "have_normGap " f:term : term =>
  `(show ∀ y : Rat, NormalRep $f y → y ≤ -minNormal $f ∨ y = 0 ∨ minNormal $f ≤ y by
      rintro y ⟨a, ha⟩; obtain ⟨k, hkOk, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
      rcases hkOk with hk0 | ⟨hge, _⟩
      · rw [hk0, magVal_zero] at hqa; right; left; cases a.sign <;> simp at hqa <;> grind
      · have : minNormal $f ≤ magVal $f k := by rw [← magVal_minNormal $f]; exact magVal_mono hge
        cases hsa : a.sign <;> simp [hsa] at hqa
        · exact Or.inr (Or.inr (by grind))
        · exact Or.inl (by grind))

local macro "have_mem_pair " a:term ", " b:term ", " r:term : term =>
  `(show ($r ∈ if $a == $b then [$a] else [$a, $b]) ↔ $r = $a ∨ $r = $b by
      by_cases h : $a == $b
      · simp only [h, ↓reduceIte, List.mem_singleton]; rw [beq_iff_eq.mp h]; simp
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false])

local macro "have_tinyNormal " f:term ", " q:term : term =>
  `(show ∀ (r : Bits $f) (s : Bool) (rv : Rat), r.normVal? = some (.fin s rv) → s = decide ($q < 0) →
        BracketsOn (NormalRep $f) (· ≤ $q) ($q ≤ ·) rv → r = Bits.zero $f (decide ($q < 0)) ∨ r = magBits $f (decide ($q < 0)) (minNormalMag $f) by
      intro r s rv hrv hs hB
      have hv := bits_val_of_normVal?_eq_some hrv
      have hMnOk : minNormalMag $f = 0 ∨ (minNormalMag $f ≤ minNormalMag $f ∧ minNormalMag $f ≤ maxFinMag $f) := Or.inr ⟨Nat.le_refl _, minNormalMag_le_maxFinMag $f⟩
      have hRep0 : NormalRep $f 0 := ⟨Bits.zero $f false, by simp [Bits.toNormalRat?, bits_normVal?_zero]⟩
      have hRepMn : NormalRep $f (if decide ($q < 0) then -minNormal $f else minNormal $f) := ⟨magBits $f (decide ($q < 0)) (minNormalMag $f), by rw [magBits_toNormalRat? _ hMnOk, magVal_minNormal]⟩
      rcases (have_normGap $f) rv ⟨r, by simp [Bits.toNormalRat?, hrv]⟩ with _ | h0 | _
      · have hqNeg : $q < 0 := by by_cases hn : $q < 0; exact hn; have := (hB 0 hRep0).1 (by grind); grind
        have := (hB (-minNormal $f) (by simpa [hqNeg] using hRepMn)).1 (by grind [Rat.abs])
        exact Or.inr (bits_val_inj_nonNaN (by rw [hv, magBits_val _ (minNormalMag_le_maxFinMag $f), magVal_minNormal, hs, show rv = -minNormal $f by grind]; simp [hqNeg]) (by rw [hv]; simp))
      · exact Or.inl (bits_val_inj_nonNaN (by rw [hv, bits_val_zero, hs, h0]) (by rw [hv]; simp))
      · have hqPos : 0 < $q := by by_cases hn : $q < 0; have := (hB 0 hRep0).2 (by grind); grind; grind
        have := (hB (minNormal $f) (by simpa [show ¬ ($q < 0) by grind] using hRepMn)).2 (by grind [Rat.abs])
        exact Or.inr (bits_val_inj_nonNaN (by rw [hv, magBits_val _ (minNormalMag_le_maxFinMag $f), magVal_minNormal, hs, show rv = minNormal $f by grind]; simp [show ¬ ($q < 0) by grind]) (by rw [hv]; simp)))

/-! ### 4A. `NondetFloat` (All-Modes IEEE 754 Gradual Underflow) -/

def nondetFloatRoundsList (f : Format) (q : Rat) (zs : Option Bool) : List (Bits f) :=
  if q == 0 then match zs with | some s => [Bits.zero f s] | none => [Bits.zero f false, Bits.zero f true]
  else
    let (lo, hi) := bracketRat f false q
    if q < -maxFinite f then [lo, Bits.inf f true]
    else if maxFinite f < q then [lo, Bits.inf f false]
    else if lo == hi then [lo] else [lo, hi]

def nondetFloatSqrtList (f : Format) (x : Rat) : List (Bits f) :=
  let (lo, hi) := bracketSqrt f false x; if lo == hi then [lo] else [lo, hi]

theorem signOk_nonzero_iff {q : Rat} (hq : q ≠ 0) (zs : Option Bool) (s : Bool) :
    SignOk q zs s ↔ s = decide (q < 0) := by
  unfold SignOk
  by_cases hn : q < 0
  · rw [decide_eq_true hn]; exact ⟨fun h => h.1 hn, fun h => ⟨fun _ => h, fun _ => by grind, fun hz => absurd hz hq⟩⟩
  · rw [decide_eq_false hn]; exact ⟨fun h => h.2.1 (by grind), fun h => ⟨fun _ => by grind, fun _ => h, fun hz => absurd hz hq⟩⟩

theorem nondetFloatRounds_iff (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) :
    r ∈ nondetFloatRoundsList f q zs ↔ NondetFloat.Rounds f q zs r := by
  unfold nondetFloatRoundsList NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal
  have hMaxPos : (0 : Rat) < maxFinite f := by have := one_lt_maxFinite f; grind
  by_cases hq0 : q == 0
  · have hqEq0 := beq_iff_eq.mp hq0; subst hqEq0; simp only [beq_self_eq_true, ↓reduceIte]
    have hRep0 : Representable f 0 := ⟨Bits.zero f false, by simp [Bits.toRat?, bits_val_zero]⟩
    have hZeroFin : ∀ s rv, r.val = .fin s rv → BracketsOn (Representable f) (· ≤ 0) (0 ≤ ·) rv → r = Bits.zero f s := by
      intro s rv hrv hB; have ⟨h1, h2⟩ := hB 0 hRep0
      exact bits_val_inj_nonNaN (by rw [hrv, bits_val_zero, Rat.le_antisymm (h2 Rat.le_refl) (h1 Rat.le_refl)]) (by rw [hrv]; simp)
    cases zs with
    | some z =>
      simp only [List.mem_singleton]
      refine ⟨fun h => by rw [h, bits_val_zero]; exact ⟨⟨fun _ => by grind, fun _ => by grind, fun _ _ hz => by cases hz; rfl⟩, fun _ _ => ⟨id, id⟩⟩, fun hr => ?_⟩
      cases hrv : r.val with
      | nan => rw [hrv] at hr; exact False.elim hr
      | inf _ => rw [hrv] at hr; grind
      | fin s rv => rw [hrv] at hr; rw [hZeroFin s rv hrv hr.2, hr.1.2.2 rfl z (by simp)]
    | none =>
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨by rintro (rfl | rfl) <;> (rw [bits_val_zero]; exact ⟨⟨fun _ => by grind, fun _ => by grind, fun _ _ hz => by cases hz⟩, fun _ _ => ⟨id, id⟩⟩), fun hr => ?_⟩
      cases hrv : r.val with
      | nan => rw [hrv] at hr; exact False.elim hr
      | inf _ => rw [hrv] at hr; grind
      | fin s rv => rw [hrv] at hr; cases s with | false => exact Or.inl (hZeroFin false rv hrv hr.2) | true => exact Or.inr (hZeroFin true rv hrv hr.2)
  · have hqNe0 : q ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hq0)
    simp only [hq0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨loV, hiV, hloV, hhiV, hloR, hhiR, _, _, hClLo, hClHi, _⟩ := bracketRat_nonzero_spec f hqNe0
    have hSignD := signOk_nonzero_iff hqNe0 zs
    have hFullEq : (match r.val with
        | .nan => False
        | .inf s => SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)
        | .fin s rv => SignOk q zs s ∧ BracketsOn (Representable f) (· ≤ q) (q ≤ ·) rv) ↔
        (r = (bracketRat f false q).1 ∨ r = (bracketRat f false q).2) ∨
        ((q < -maxFinite f ∨ maxFinite f < q) ∧ r = Bits.inf f (decide (q < 0))) := by
      cases hrv : r.val with
      | nan =>
        simp only [false_iff]; rintro ((rfl | rfl) | ⟨_, rfl⟩)
        · rw [hloV] at hrv; cases hrv
        · rw [hhiV] at hrv; cases hrv
        · rw [bits_val_inf] at hrv; cases hrv
      | inf s =>
        refine ⟨fun ⟨hsOk, hOvf⟩ => Or.inr ⟨hOvf, bits_val_inj_nonNaN (by rw [hrv, bits_val_inf, (hSignD s).mp hsOk]) (by rw [hrv]; simp)⟩, ?_⟩
        rintro ((rfl | rfl) | ⟨hOvf, hInf⟩)
        · rw [hloV] at hrv; cases hrv
        · rw [hhiV] at hrv; cases hrv
        · rw [hInf, bits_val_inf, Val.inf.injEq] at hrv; exact ⟨(hSignD s).mpr hrv.symm, hOvf⟩
      | fin s rv =>
        have hNoInf : r ≠ Bits.inf f (decide (q < 0)) := fun h => by rw [h, bits_val_inf] at hrv; cases hrv
        simp only [hNoInf, and_false, or_false]
        refine ⟨fun ⟨hsOk, hB⟩ => ?_, ?_⟩
        · have hs := (hSignD s).mp hsOk
          have hrRat : r.toRat? = some rv := by simp [Bits.toRat?, hrv]
          rcases (brackets_representable_iff f q hrRat).mp hB with h1 | h2
          · rw [hloR, Option.some.injEq] at h1; exact Or.inl (bits_val_inj_nonNaN (by rw [hrv, hloV, hs, h1]) (by rw [hrv]; simp))
          · rw [hhiR, Option.some.injEq] at h2; exact Or.inr (bits_val_inj_nonNaN (by rw [hrv, hhiV, hs, h2]) (by rw [hrv]; simp))
        · rintro (rfl | rfl)
          · rw [hloV, Val.fin.injEq] at hrv; obtain ⟨rfl, rfl⟩ := hrv
            exact ⟨(hSignD _).mpr rfl, (brackets_representable_iff f q hloR).mpr (Or.inl hloR)⟩
          · rw [hhiV, Val.fin.injEq] at hrv; obtain ⟨rfl, rfl⟩ := hrv
            exact ⟨(hSignD _).mpr rfl, (brackets_representable_iff f q hhiR).mpr (Or.inr hhiR)⟩
    refine Iff.trans ?_ hFullEq.symm
    split
    · rename_i hLt; rw [(hClLo hLt).1, decide_eq_true (by grind : q < 0)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hLt, true_or, true_and, or_self]
    · rename_i hLt; split
      · rename_i hGt; rw [(hClHi hGt).1, decide_eq_false (by grind : ¬ (q < 0))]
        simp only [List.mem_cons, List.not_mem_nil, or_false, hGt, or_true, true_and, or_self]
      · rename_i hGt; simp only [hLt, hGt, or_self, false_and, or_false]; exact have_mem_pair (bracketRat f false q).1, (bracketRat f false q).2, r

theorem nondetFloatSqrt_iff (f : Format) (x : Rat) (r : Bits f) :
    r ∈ nondetFloatSqrtList f x ↔ NondetFloat.SqrtRounds f x r := by
  unfold nondetFloatSqrtList NondetFloat.SqrtRounds
  rw [have_mem_pair (bracketSqrt f false x).1, (bracketSqrt f false x).2, r]
  obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, _, _, _⟩ := bracketSqrt_full_spec f x
  have hLoMax := Nat.le_trans hLoHi hHiMax
  refine ⟨?_, fun ⟨_, hrv, hB⟩ => (brackets_sqrt_representable_iff f x hrv).mp hB⟩
  rintro (rfl | rfl)
  · exact ⟨magVal f kLo, by rw [hlo, magBits_val false hLoMax]; simp, (brackets_sqrt_representable_iff f x (by rw [hlo, magBits_val false hLoMax]; simp)).mpr (Or.inl rfl)⟩
  · exact ⟨magVal f kHi, by rw [hhi, magBits_val false hHiMax]; simp, (brackets_sqrt_representable_iff f x (by rw [hhi, magBits_val false hHiMax]; simp)).mpr (Or.inr rfl)⟩

def nondetFloatRealizeEnum (f : Format) : (idl : Ideal) → SpecEnum (Bits f) (NondetFloat.realize f idl)
  | .nan => SpecEnum.qnan
  | .inf s => SpecEnum.pure (Bits.inf f s)
  | .fin q zs => SpecEnum.ofExact (nondetFloatRoundsList f q zs) fun _ => by unfold NondetFloat.realize; rw [wpAllows_forall, nondetFloatRounds_iff]
  | .sqrt x => SpecEnum.ofExact (nondetFloatSqrtList f x) fun _ => by unfold NondetFloat.realize; rw [wpAllows_forall, nondetFloatSqrt_iff]

def nondetFloatAddEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFloat.add a b) := nondetFloatRealizeEnum f (a.val.add b.val)
def nondetFloatSubEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFloat.sub a b) := nondetFloatAddEnum a b.neg
def nondetFloatMulEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFloat.mul a b) := nondetFloatRealizeEnum f (a.val.mul b.val)
def nondetFloatNmulEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFloat.nmul a b) := nondetFloatMulEnum a.neg b
def nondetFloatDivEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFloat.div a b) := nondetFloatRealizeEnum f (a.val.div b.val)
def nondetFloatSqrtEnum {f : Format} (a : Bits f) : SpecEnum (Bits f) (NondetFloat.sqrt a) := nondetFloatRealizeEnum f a.val.sqrt
def nondetFloatFmaEnum {f : Format} (x y z : Bits f) : SpecEnum (Bits f) (NondetFloat.fma x y z) := nondetFloatRealizeEnum f ((x.val.mul y.val).add z.val)
def nondetFloatConvertEnum {src dst : Format} (a : Bits src) : SpecEnum (Bits dst) (NondetFloat.convert (dst := dst) a) := nondetFloatRealizeEnum dst a.val
def nondetFloatOfRatEnum {f : Format} (q : Rat) : SpecEnum (Bits f) (NondetFloat.ofRat q) := nondetFloatRealizeEnum f (.fin q (some false))
def nondetFloatOfIntEnum {f : Format} (n : Int) : SpecEnum (Bits f) (NondetFloat.ofInt n) := nondetFloatOfRatEnum n
def nondetFloatCompareEnum {f : Format} (a b : Bits f) : SpecEnum (Option Ordering) (NondetFloat.compare a b) := SpecEnum.pure (a.val.cmp b.val)
def nondetFloatCmpPredEnum {f : Format} (p : CmpPred) (a b : Bits f) : SpecEnum Bool (NondetFloat.cmpPred p a b) := SpecEnum.pure (p.holds (a.val.cmp b.val))

/-! ### 4B. `NondetMaybeFlushFloat` (Tightest Flush-Oblivious Specification) -/

def nondetMaybeFlushRoundsList (f : Format) (q : Rat) (zs : Option Bool) : List (Bits f) :=
  let base := nondetFloatRoundsList f q zs
  if 0 < q.abs ∧ q.abs < minNormal f then dedupList (Bits.zero f (decide (q < 0)) :: base) else base

def nondetMaybeFlushSqrtList (f : Format) (x : Rat) : List (Bits f) :=
  let base := nondetFloatSqrtList f x
  if x < minNormal f * minNormal f then dedupList (Bits.zero f false :: base) else base

theorem nondetMaybeFlushRounds_iff (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) :
    r ∈ nondetMaybeFlushRoundsList f q zs ↔ NondetMaybeFlushFloat.Rounds f q zs r := by
  unfold nondetMaybeFlushRoundsList NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal
  have hBase := nondetFloatRounds_iff f q zs r
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal at hBase
  have hDiff : (match r.val with
      | .nan => False
      | .inf s => SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)
      | .fin s rv => SignOk q zs s ∧ (BracketsOn (Representable f) (· ≤ q) (q ≤ ·) rv ∨ (rv = 0 ∧ q.abs < minNormal f))) ↔
      (r ∈ nondetFloatRoundsList f q zs ∨ (0 < q.abs ∧ q.abs < minNormal f ∧ r = Bits.zero f (decide (q < 0)))) := by
    rw [hBase]
    cases hrv : r.val with
    | nan => simp only [false_iff, false_or]; rintro ⟨_, _, rfl⟩; rw [bits_val_zero] at hrv; cases hrv
    | inf _ => have hne : r ≠ Bits.zero f (decide (q < 0)) := fun h => (by rw [h, bits_val_zero] at hrv; cases hrv); simp [hne]
    | fin s rv =>
      refine ⟨?_, ?_⟩
      · rintro ⟨hsOk, hB | ⟨rfl, hLt⟩⟩
        · exact Or.inl ⟨hsOk, hB⟩
        · by_cases hq0 : q = 0
          · subst hq0; exact Or.inl ⟨hsOk, fun _ _ => ⟨id, id⟩⟩
          · exact Or.inr ⟨by grind [Rat.abs], hLt, bits_val_inj_nonNaN (by rw [hrv, bits_val_zero, (signOk_nonzero_iff hq0 zs s).mp hsOk]) (by rw [hrv]; simp)⟩
      · rintro (⟨hsOk, hB⟩ | ⟨hPos, hLt, hEq⟩)
        · exact ⟨hsOk, Or.inl hB⟩
        · rw [hEq, bits_val_zero, Val.fin.injEq] at hrv; obtain ⟨hs, hrv0⟩ := hrv
          exact ⟨(signOk_nonzero_iff (by grind [Rat.abs]) zs s).mpr hs.symm, Or.inr ⟨hrv0.symm, hLt⟩⟩
  refine Iff.trans ?_ hDiff.symm; dsimp only; split
  · rename_i htiny; rw [mem_dedupList, List.mem_cons]; simp only [htiny, true_and]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  · rename_i htiny; exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ htiny⟩

theorem nondetMaybeFlushSqrt_iff (f : Format) (x : Rat) (r : Bits f) :
    r ∈ nondetMaybeFlushSqrtList f x ↔ NondetMaybeFlushFloat.SqrtRounds f x r := by
  unfold nondetMaybeFlushSqrtList NondetMaybeFlushFloat.SqrtRounds NondetMaybeFlushFloat.Brackets
  have hBase := nondetFloatSqrt_iff f x r; unfold NondetFloat.SqrtRounds at hBase
  have hDiff : (∃ rv, r.val = .fin false rv ∧
      (BracketsOn (Representable f) (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv ∨ (rv = 0 ∧ x < minNormal f * minNormal f))) ↔
      (r ∈ nondetFloatSqrtList f x ∨ (x < minNormal f * minNormal f ∧ r = Bits.zero f false)) := by
    rw [hBase]
    exact ⟨fun ⟨rv, hrv, h⟩ => h.elim (fun hB => Or.inl ⟨rv, hrv, hB⟩) (fun ⟨h0, hLt⟩ => Or.inr ⟨hLt, bits_val_inj_nonNaN (by rw [hrv, bits_val_zero, h0]) (by rw [hrv]; simp)⟩),
           fun h => h.elim (fun ⟨rv, hrv, hB⟩ => ⟨rv, hrv, Or.inl hB⟩) (fun ⟨hLt, hEq⟩ => ⟨0, hEq ▸ bits_val_zero f false, Or.inr ⟨rfl, hLt⟩⟩)⟩
  refine Iff.trans ?_ hDiff.symm; dsimp only; split
  · rename_i htiny; rw [mem_dedupList, List.mem_cons]; simp only [htiny, true_and]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  · rename_i htiny; exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, _⟩ => absurd h1 htiny⟩

theorem nondetMaybeFlushRealize_mono (f : Format) (idl : Ideal) :
    WPMono (NondetMaybeFlushFloat.realize f idl) := by
  cases idl <;> first | exact wpMono_pure _ | exact wpMono_forall _

def nondetMaybeFlushRealizeEnum (f : Format) :
    (idl : Ideal) → SpecEnum (Bits f) (NondetMaybeFlushFloat.realize f idl)
  | .nan => SpecEnum.qnan
  | .inf s => SpecEnum.pure (Bits.inf f s)
  | .fin q zs => SpecEnum.ofExact (nondetMaybeFlushRoundsList f q zs) fun _ => by unfold NondetMaybeFlushFloat.realize; rw [wpAllows_forall, nondetMaybeFlushRounds_iff]
  | .sqrt x => SpecEnum.ofExact (nondetMaybeFlushSqrtList f x) fun _ => by unfold NondetMaybeFlushFloat.realize; rw [wpAllows_forall, nondetMaybeFlushSqrt_iff]

theorem wpAllows_bool_forall {α : Type} (w : Bool → WP α) (r : α) :
    WP.Allows (fun Q => ∀ d : Bool, w d Q) r ↔ WP.Allows (fun Q => w false Q ∧ w true Q) r := by
  have hEq : (fun Q => ∀ d : Bool, w d Q) = (fun Q => w false Q ∧ w true Q) :=
    funext fun _ => propext ⟨fun h => ⟨h false, h true⟩, fun ⟨hf, ht⟩ d => by cases d <;> assumption⟩
  rw [hEq]

def nondetMaybeFlushRound1Enum {src dst : Format} (op : Val → Ideal) (a : Bits src) :
    SpecEnum (Bits dst) (NondetMaybeFlushFloat.round1 op a) :=
  (SpecEnum.and (nondetMaybeFlushRealize_mono dst _) (nondetMaybeFlushRealize_mono dst _)
    (nondetMaybeFlushRealizeEnum dst (op (a.flush false).val))
    (nondetMaybeFlushRealizeEnum dst (op (a.flush true).val))).cast fun r =>
      (wpAllows_bool_forall (fun d => NondetMaybeFlushFloat.realize dst (op (a.flush d).val)) r).symm

def nondetMaybeFlushRound2Enum {f : Format} (op : Val → Val → Ideal) (a b : Bits f) :
    SpecEnum (Bits f) (NondetMaybeFlushFloat.round2 op a b) :=
  (SpecEnum.and (nondetMaybeFlushRealize_mono f _) (nondetMaybeFlushRealize_mono f _)
    (nondetMaybeFlushRealizeEnum f (op (a.flush false).val (b.flush false).val))
    (nondetMaybeFlushRealizeEnum f (op (a.flush true).val (b.flush true).val))).cast fun r =>
      (wpAllows_bool_forall (fun d => NondetMaybeFlushFloat.realize f (op (a.flush d).val (b.flush d).val)) r).symm

def nondetMaybeFlushRound3Enum {f : Format} (op : Val → Val → Val → Ideal) (a b c : Bits f) :
    SpecEnum (Bits f) (NondetMaybeFlushFloat.round3 op a b c) :=
  (SpecEnum.and (nondetMaybeFlushRealize_mono f _) (nondetMaybeFlushRealize_mono f _)
    (nondetMaybeFlushRealizeEnum f (op (a.flush false).val (b.flush false).val (c.flush false).val))
    (nondetMaybeFlushRealizeEnum f (op (a.flush true).val (b.flush true).val (c.flush true).val))).cast fun r =>
      (wpAllows_bool_forall (fun d => NondetMaybeFlushFloat.realize f (op (a.flush d).val (b.flush d).val (c.flush d).val)) r).symm

def nondetMaybeFlushAddEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetMaybeFlushFloat.add a b) := nondetMaybeFlushRound2Enum Val.add a b
def nondetMaybeFlushSubEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetMaybeFlushFloat.sub a b) := nondetMaybeFlushAddEnum a b.neg
def nondetMaybeFlushMulEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetMaybeFlushFloat.mul a b) := nondetMaybeFlushRound2Enum (fun x y => x.mul y) a b
def nondetMaybeFlushDivEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetMaybeFlushFloat.div a b) := nondetMaybeFlushRound2Enum (fun x y => x.div y) a b
def nondetMaybeFlushSqrtEnum {f : Format} (a : Bits f) : SpecEnum (Bits f) (NondetMaybeFlushFloat.sqrt a) := nondetMaybeFlushRound1Enum Val.sqrt a
def nondetMaybeFlushFmaEnum {f : Format} (x y z : Bits f) : SpecEnum (Bits f) (NondetMaybeFlushFloat.fma x y z) := nondetMaybeFlushRound3Enum (fun a b c => (a.mul b).add c) x y z
def nondetMaybeFlushConvertEnum {src dst : Format} (a : Bits src) : SpecEnum (Bits dst) (NondetMaybeFlushFloat.convert (dst := dst) a) := nondetMaybeFlushRound1Enum Val.exact a
def nondetMaybeFlushOfRatEnum {f : Format} (q : Rat) : SpecEnum (Bits f) (NondetMaybeFlushFloat.ofRat q) := nondetMaybeFlushRealizeEnum f (.fin q (some false))

/-! ### 4C. `NondetFlushFloat` (Always-Flushing `DAZ = FTZ = 1`) -/

def nondetFlushRoundsList (f : Format) (q : Rat) (zs : Option Bool) : List (Bits f) :=
  if q == 0 then match zs with | some s => [Bits.zero f s] | none => [Bits.zero f false, Bits.zero f true]
  else
    let s := decide (q < 0)
    if q.abs ≤ afterTinyBound f then [Bits.zero f s]
    else if q.abs < minNormal f then [Bits.zero f s, magBits f s (minNormalMag f)]
    else
      let (lo, hi) := bracketRat f true q
      if q < -maxFinite f then [lo, Bits.inf f true]
      else if maxFinite f < q then [lo, Bits.inf f false]
      else if lo == hi then [lo] else [lo, hi]

def nondetFlushSqrtList (f : Format) (x : Rat) : List (Bits f) :=
  if x ≤ afterTinyBound f * afterTinyBound f then [Bits.zero f false]
  else if x < minNormal f * minNormal f then [Bits.zero f false, magBits f false (minNormalMag f)]
  else let (lo, hi) := bracketSqrt f true x; if lo == hi then [lo] else [lo, hi]

theorem bracketRat_norm_nonzero_spec (f : Format) {q : Rat} (_hq : q ≠ 0) :
    let s := decide (q < 0)
    ∃ loV hiV : Rat,
      (bracketRat f true q).1.normVal? = some (.fin s loV) ∧
      (bracketRat f true q).2.normVal? = some (.fin s hiV) ∧
      (bracketRat f true q).1.toNormalRat? = some loV ∧
      (bracketRat f true q).2.toNormalRat? = some hiV ∧
      (q < -maxFinite f → (bracketRat f true q).1 = (bracketRat f true q).2) ∧
      (maxFinite f < q → (bracketRat f true q).1 = (bracketRat f true q).2) := by
  dsimp only; unfold bracketRat
  by_cases hneg : q < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    obtain ⟨kLo, kHi, hLoOk, hHiOk, _, hlo, hhi, hOvf, _⟩ := bracketNonneg_norm_spec f (by grind : 0 ≤ -q)
    have h1 : (bracketNonneg f true (-q)).2.neg = magBits f true kHi := by rw [hhi, magBits_neg false (hHiOk.elim (· ▸ Nat.zero_le _) (·.2))]; rfl
    have h2 : (bracketNonneg f true (-q)).1.neg = magBits f true kLo := by rw [hlo, magBits_neg false (hLoOk.elim (· ▸ Nat.zero_le _) (·.2))]; rfl
    exact ⟨-magVal f kHi, -magVal f kLo, by rw [h1, magBits_normVal? true hHiOk]; simp, by rw [h2, magBits_normVal? true hLoOk]; simp,
      by rw [h1, magBits_toNormalRat? true hHiOk]; simp, by rw [h2, magBits_toNormalRat? true hLoOk]; simp,
      fun hlt => by obtain ⟨rfl, rfl⟩ := hOvf (by grind); rw [h1, h2], fun _ => by have := one_lt_maxFinite f; grind⟩
  · simp only [hneg, decide_false, ↓reduceIte]
    obtain ⟨kLo, kHi, hLoOk, hHiOk, _, hlo, hhi, hOvf, _⟩ := bracketNonneg_norm_spec f (by grind : 0 ≤ q)
    exact ⟨magVal f kLo, magVal f kHi, by rw [hlo, magBits_normVal? false hLoOk]; simp, by rw [hhi, magBits_normVal? false hHiOk]; simp,
      by rw [hlo, magBits_toNormalRat? false hLoOk]; simp, by rw [hhi, magBits_toNormalRat? false hHiOk]; simp,
      fun _ => by have := one_lt_maxFinite f; grind, fun hgt => by obtain ⟨rfl, rfl⟩ := hOvf hgt; rw [hlo, hhi]⟩

theorem nondetFlushRounds_iff (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) :
    r ∈ nondetFlushRoundsList f q zs ↔ NondetFlushFloat.Rounds f q zs r := by
  unfold nondetFlushRoundsList NondetFlushFloat.Rounds
  have hAtPos := afterTinyBound_pos f; have hAtLtMn := afterTinyBound_lt_minNormal f; have hMnPos := minNormal_pos f
  have hMaxPos : (0 : Rat) < maxFinite f := by have := one_lt_maxFinite f; grind
  have hMnLeMax : minNormal f ≤ maxFinite f := by have := minNormal_le_one f; have := one_lt_maxFinite f; grind
  by_cases hq0 : q == 0
  · have hqEq0 := beq_iff_eq.mp hq0; subst hqEq0; simp only [beq_self_eq_true, ↓reduceIte]
    have h0abs : (0 : Rat).abs = 0 := by decide
    have hZeroFin : ∀ s rv, r.normVal? = some (.fin s rv) → ((afterTinyBound f < (0 : Rat).abs ∧ BracketsOn (NormalRep f) (· ≤ 0) (0 ≤ ·) rv) ∨ (rv = 0 ∧ (0 : Rat).abs < minNormal f)) → r = Bits.zero f s := by
      intro s rv hrv h2; have hrv0 : rv = 0 := h2.elim (fun ⟨h, _⟩ => by rw [h0abs] at h; grind) (·.1)
      have hv := bits_val_of_normVal?_eq_some hrv; exact bits_val_inj_nonNaN (by rw [hv, bits_val_zero, hrv0]) (by rw [hv]; simp)
    cases zs with
    | some z =>
      simp only [List.mem_singleton]
      refine ⟨fun h => by rw [h, bits_normVal?_zero]; exact ⟨⟨fun _ => by grind, fun _ => by grind, fun _ _ hz => by cases hz; rfl⟩, Or.inr ⟨rfl, by rw [h0abs]; exact hMnPos⟩⟩, fun hr => ?_⟩
      cases hrv : r.normVal? with
      | none => rw [hrv] at hr; exact False.elim hr
      | some u => cases u with
        | nan => rw [hrv] at hr; exact False.elim hr
        | inf _ => rw [hrv] at hr; grind
        | fin s rv => rw [hrv] at hr; rw [hZeroFin s rv hrv hr.2, hr.1.2.2 rfl z (by simp)]
    | none =>
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨by rintro (rfl | rfl) <;> (rw [bits_normVal?_zero]; exact ⟨⟨fun _ => by grind, fun _ => by grind, fun _ _ hz => by cases hz⟩, Or.inr ⟨rfl, by rw [h0abs]; exact hMnPos⟩⟩), fun hr => ?_⟩
      cases hrv : r.normVal? with
      | none => rw [hrv] at hr; exact False.elim hr
      | some u => cases u with
        | nan => rw [hrv] at hr; exact False.elim hr
        | inf _ => rw [hrv] at hr; grind
        | fin s rv => rw [hrv] at hr; cases s with | false => exact Or.inl (hZeroFin false rv hrv hr.2) | true => exact Or.inr (hZeroFin true rv hrv hr.2)
  · have hqNe0 : q ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hq0)
    simp only [hq0, Bool.false_eq_true, ↓reduceIte]
    have hSignD := signOk_nonzero_iff hqNe0 zs
    have hMnOk : minNormalMag f = 0 ∨ (minNormalMag f ≤ minNormalMag f ∧ minNormalMag f ≤ maxFinMag f) :=
      Or.inr ⟨Nat.le_refl _, minNormalMag_le_maxFinMag f⟩
    split
    · rename_i hTiny1; simp only [List.mem_singleton]
      refine ⟨fun h => by rw [h, bits_normVal?_zero]; exact ⟨(hSignD _).mpr rfl, Or.inr ⟨rfl, by grind⟩⟩, fun hr => ?_⟩
      cases hrv : r.normVal? with
      | none => rw [hrv] at hr; exact False.elim hr
      | some u => cases u with
        | nan => rw [hrv] at hr; exact False.elim hr
        | inf _ => rw [hrv] at hr; grind [Rat.abs]
        | fin s rv =>
          rw [hrv] at hr; have hrv0 : rv = 0 := hr.2.elim (fun ⟨_, _⟩ => by grind) (·.1)
          have hv := bits_val_of_normVal?_eq_some hrv
          exact bits_val_inj_nonNaN (by rw [hv, bits_val_zero, (hSignD s).mp hr.1, hrv0]) (by rw [hv]; simp)
    · rename_i hTiny1; split
      · rename_i hTiny2; simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hNormGap := have_normGap f
        refine ⟨?_, fun hr => ?_⟩
        · rintro (rfl | rfl)
          · rw [bits_normVal?_zero]; exact ⟨(hSignD _).mpr rfl, Or.inr ⟨rfl, hTiny2⟩⟩
          · rw [magBits_normVal? _ hMnOk, magVal_minNormal]
            exact ⟨(hSignD _).mpr rfl, Or.inl ⟨by grind, fun y hy => by rcases hNormGap y hy with _ | rfl | _ <;> by_cases hn : q < 0 <;> simp [hn] <;> grind [Rat.abs]⟩⟩
        · cases hrv : r.normVal? with
          | none => rw [hrv] at hr; exact False.elim hr
          | some u => cases u with
            | nan => rw [hrv] at hr; exact False.elim hr
            | inf _ => rw [hrv] at hr; grind [Rat.abs]
            | fin s rv =>
              rw [hrv] at hr; have hs := (hSignD s).mp hr.1
              rcases hr.2 with ⟨_, hB⟩ | ⟨rfl, _⟩
              · exact (have_tinyNormal f, q) r s rv hrv hs hB
              · have hv := bits_val_of_normVal?_eq_some hrv; exact Or.inl (bits_val_inj_nonNaN (by rw [hv, bits_val_zero, hs]) (by rw [hv]; simp))
      · rename_i hTiny2
        have hGtAt : afterTinyBound f < q.abs := by grind
        obtain ⟨loV, hiV, hloN, hhiN, hloR, hhiR, hClLo, hClHi⟩ := bracketRat_norm_nonzero_spec f hqNe0
        have hFullEq : (match r.normVal? with
            | some .nan | none => False
            | some (.inf s) => SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)
            | some (.fin s rv) => SignOk q zs s ∧ ((afterTinyBound f < q.abs ∧ BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) rv) ∨ (rv = 0 ∧ q.abs < minNormal f))) ↔
            (r = (bracketRat f true q).1 ∨ r = (bracketRat f true q).2) ∨ ((q < -maxFinite f ∨ maxFinite f < q) ∧ r = Bits.inf f (decide (q < 0))) := by
          cases hrv : r.normVal? with
          | none =>
            simp only [false_iff]; rintro ((rfl | rfl) | ⟨_, rfl⟩)
            · rw [hloN] at hrv; cases hrv
            · rw [hhiN] at hrv; cases hrv
            · rw [bits_normVal?_inf] at hrv; cases hrv
          | some u => cases u with
            | nan =>
              simp only [false_iff]; rintro ((rfl | rfl) | ⟨_, rfl⟩)
              · rw [hloN] at hrv; cases hrv
              · rw [hhiN] at hrv; cases hrv
              · rw [bits_normVal?_inf] at hrv; cases hrv
            | inf s =>
              have hv := bits_val_of_normVal?_eq_some hrv
              refine ⟨fun ⟨hsOk, hOvf⟩ => Or.inr ⟨hOvf, bits_val_inj_nonNaN (by rw [hv, bits_val_inf, (hSignD s).mp hsOk]) (by rw [hv]; simp)⟩, ?_⟩
              rintro ((rfl | rfl) | ⟨hOvf, hInf⟩)
              · rw [hloN] at hrv; cases hrv
              · rw [hhiN] at hrv; cases hrv
              · rw [hInf, bits_normVal?_inf, Option.some.injEq, Val.inf.injEq] at hrv; exact ⟨(hSignD s).mpr hrv.symm, hOvf⟩
            | fin s rv =>
              have hNoInf : r ≠ Bits.inf f (decide (q < 0)) := fun h => by rw [h, bits_normVal?_inf] at hrv; cases hrv
              simp only [hNoInf, and_false, or_false, hTiny2, hGtAt, true_and]
              have hv := bits_val_of_normVal?_eq_some hrv
              refine ⟨fun ⟨hsOk, hB⟩ => ?_, ?_⟩
              · have hs := (hSignD s).mp hsOk
                have hrRat : r.toNormalRat? = some rv := by simp [Bits.toNormalRat?, hrv]
                rcases (brackets_normalRep_iff f q hrRat).mp hB with h1 | h2
                · rw [hloR, Option.some.injEq] at h1; exact Or.inl (bits_val_inj_nonNaN (by rw [hv, bits_val_of_normVal?_eq_some hloN, hs, h1]) (by rw [hv]; simp))
                · rw [hhiR, Option.some.injEq] at h2; exact Or.inr (bits_val_inj_nonNaN (by rw [hv, bits_val_of_normVal?_eq_some hhiN, hs, h2]) (by rw [hv]; simp))
              · rintro (rfl | rfl)
                · rw [hloN, Option.some.injEq, Val.fin.injEq] at hrv; obtain ⟨rfl, rfl⟩ := hrv
                  exact ⟨(hSignD _).mpr rfl, (brackets_normalRep_iff f q hloR).mpr (Or.inl hloR)⟩
                · rw [hhiN, Option.some.injEq, Val.fin.injEq] at hrv; obtain ⟨rfl, rfl⟩ := hrv
                  exact ⟨(hSignD _).mpr rfl, (brackets_normalRep_iff f q hhiR).mpr (Or.inr hhiR)⟩
        refine Iff.trans ?_ hFullEq.symm
        split
        · rename_i hLt; rw [hClLo hLt, decide_eq_true (by grind : q < 0)]
          simp only [List.mem_cons, List.not_mem_nil, or_false, hLt, true_or, true_and, or_self]
        · rename_i hLt; split
          · rename_i hGt; rw [hClHi hGt, decide_eq_false (by grind : ¬ (q < 0))]
            simp only [List.mem_cons, List.not_mem_nil, or_false, hGt, or_true, true_and, or_self]
          · rename_i hGt; simp only [hLt, hGt, or_self, false_and, or_false]; exact have_mem_pair (bracketRat f true q).1, (bracketRat f true q).2, r

theorem nondetFlushSqrt_iff (f : Format) (x : Rat) (r : Bits f) :
    r ∈ nondetFlushSqrtList f x ↔ NondetFlushFloat.SqrtRounds f x r := by
  unfold nondetFlushSqrtList NondetFlushFloat.SqrtRounds
  have hAtPos := afterTinyBound_pos f; have hAtLtMn := afterTinyBound_lt_minNormal f
  have hSqLt : afterTinyBound f * afterTinyBound f < minNormal f * minNormal f := rat_sq_strictMono (Rat.le_of_lt hAtPos) hAtLtMn
  have hMnOk : minNormalMag f = 0 ∨ (minNormalMag f ≤ minNormalMag f ∧ minNormalMag f ≤ maxFinMag f) :=
    Or.inr ⟨Nat.le_refl _, minNormalMag_le_maxFinMag f⟩
  split
  · rename_i h1; simp only [List.mem_singleton]
    refine ⟨fun h => by rw [h, bits_normVal?_zero]; exact Or.inr ⟨rfl, by grind⟩, fun hr => ?_⟩
    cases hrv : r.normVal? with
    | none => rw [hrv] at hr; exact False.elim hr
    | some u => cases u with
      | nan | inf _ => rw [hrv] at hr; exact False.elim hr
      | fin s rv => cases s with
        | true => rw [hrv] at hr; exact False.elim hr
        | false =>
          rw [hrv] at hr; have hrv0 : rv = 0 := hr.elim (fun ⟨_, _⟩ => by grind) (·.1)
          have hv := bits_val_of_normVal?_eq_some hrv
          exact bits_val_inj_nonNaN (by rw [hv, bits_val_zero, hrv0]) (by rw [hv]; simp)
  · rename_i h1; split
    · rename_i h2; simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hxPos : 0 < x := by have := Rat.mul_pos hAtPos hAtPos; grind
      have hBr : bracketSqrt f true x = (Bits.zero f false, magBits f false (minNormalMag f)) := by
        unfold bracketSqrt
        have := rat_sq_mono (Rat.le_of_lt (minNormal_pos f)) (by have := minNormal_le_one f; have := one_lt_maxFinite f; grind : minNormal f ≤ maxFinite f)
        simp [show ¬ (x ≤ 0) by grind, show ¬ (maxFinite f * maxFinite f < x) by grind, h2]
      refine ⟨?_, fun hr => ?_⟩
      · rintro (rfl | rfl)
        · rw [bits_normVal?_zero]; exact Or.inr ⟨rfl, h2⟩
        · rw [magBits_normVal? false hMnOk]
          exact Or.inl ⟨by grind, by simpa using (brackets_sqrt_normalRep_iff f x (magBits_normVal? false hMnOk)).mpr (Or.inr (by rw [hBr]))⟩
      · cases hrv : r.normVal? with
        | none => rw [hrv] at hr; exact False.elim hr
        | some u => cases u with
          | nan | inf _ => rw [hrv] at hr; exact False.elim hr
          | fin s _ => cases s with
            | true => rw [hrv] at hr; exact False.elim hr
            | false =>
              rw [hrv] at hr; rcases hr with ⟨_, hB⟩ | ⟨rfl, _⟩
              · have := (brackets_sqrt_normalRep_iff f x hrv).mp hB; rwa [hBr] at this
              · have hv := bits_val_of_normVal?_eq_some hrv; exact Or.inl (bits_val_inj_nonNaN (by rw [hv, bits_val_zero]) (by rw [hv]; simp))
    · rename_i h2
      rw [have_mem_pair (bracketSqrt f true x).1, (bracketSqrt f true x).2, r]
      obtain ⟨_, _, hLoOk, hHiOk, _, hlo, hhi, _, _, _⟩ := bracketSqrt_norm_spec f x
      refine ⟨?_, fun hr => ?_⟩
      · rintro (rfl | rfl)
        · rw [hlo, magBits_normVal? false hLoOk]; exact Or.inl ⟨(by grind), (by simpa using (brackets_sqrt_normalRep_iff f x (by rw [hlo, magBits_normVal? false hLoOk]; simp)).mpr (Or.inl rfl))⟩
        · rw [hhi, magBits_normVal? false hHiOk]; exact Or.inl ⟨(by grind), (by simpa using (brackets_sqrt_normalRep_iff f x (by rw [hhi, magBits_normVal? false hHiOk]; simp)).mpr (Or.inr rfl))⟩
      · cases hrv : r.normVal? with
        | none => rw [hrv] at hr; exact False.elim hr
        | some u => cases u with
          | nan | inf _ => rw [hrv] at hr; exact False.elim hr
          | fin s _ => cases s with
            | true => rw [hrv] at hr; exact False.elim hr
            | false => rw [hrv] at hr; exact hr.elim (fun ⟨_, hB⟩ => (brackets_sqrt_normalRep_iff f x hrv).mp hB) (fun ⟨_, hlt⟩ => absurd hlt h2)

def nondetFlushRealizeEnum (f : Format) : (idl : Ideal) → SpecEnum (Bits f) (NondetFlushFloat.realize f idl)
  | .nan => SpecEnum.qnan
  | .inf s => SpecEnum.pure (Bits.inf f s)
  | .fin q zs => SpecEnum.ofExact (nondetFlushRoundsList f q zs) fun _ => by unfold NondetFlushFloat.realize; rw [wpAllows_forall, nondetFlushRounds_iff]
  | .sqrt x => SpecEnum.ofExact (nondetFlushSqrtList f x) fun _ => by unfold NondetFlushFloat.realize; rw [wpAllows_forall, nondetFlushSqrt_iff]

section FlushWrappers
open NondetFlushFloat (flushVal)
def nondetFlushAddEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFlushFloat.add a b) :=
  nondetFlushRealizeEnum f ((flushVal a).add (flushVal b))
def nondetFlushSubEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFlushFloat.sub a b) := nondetFlushAddEnum a b.neg
def nondetFlushMulEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFlushFloat.mul a b) :=
  nondetFlushRealizeEnum f ((flushVal a).mul (flushVal b))
def nondetFlushDivEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetFlushFloat.div a b) :=
  nondetFlushRealizeEnum f ((flushVal a).div (flushVal b))
def nondetFlushSqrtEnum {f : Format} (a : Bits f) : SpecEnum (Bits f) (NondetFlushFloat.sqrt a) :=
  nondetFlushRealizeEnum f (flushVal a).sqrt
def nondetFlushFmaEnum {f : Format} (x y z : Bits f) : SpecEnum (Bits f) (NondetFlushFloat.fma x y z) :=
  nondetFlushRealizeEnum f (((flushVal x).mul (flushVal y)).add (flushVal z))
def nondetFlushOfRatEnum {f : Format} (q : Rat) : SpecEnum (Bits f) (NondetFlushFloat.ofRat q) :=
  nondetFlushRealizeEnum f (.fin q (some false))
def nondetFlushConvertWithEnum (flushIn flushOut : Bool) {src dst : Format} (a : Bits src) :
    SpecEnum (Bits dst) (NondetFlushFloat.convertWith flushIn flushOut a) := by
  unfold NondetFlushFloat.convertWith
  cases h : (if flushIn then flushVal a else a.val) with
  | nan => exact SpecEnum.qnan
  | inf s => exact SpecEnum.pure (Bits.inf dst s)
  | fin s q =>
    cases flushOut
    · exact (nondetFloatRealizeEnum dst (.fin q (some s))).cast fun _ => Iff.rfl
    · exact (nondetFlushRealizeEnum dst (.fin q (some s))).cast fun _ => Iff.rfl
end FlushWrappers

/-! ### 4D. `NondetNormalFloat` (Normal-Grid Flush-Oblivious & Exact `InVal` Interval Bracketing) -/

local macro "have_subK " f:term ", " s:term : term =>
  `(show ∀ k, 0 < k → k < minNormalMag $f → (magBits $f $s k).isSubnormal = true ∧ (magBits $f $s k).sign = $s by
      intro k hk0 hkLt
      obtain ⟨hs', he', hm'⟩ := magBits_fields $s (Nat.le_trans (Nat.le_of_lt hkLt) (minNormalMag_le_maxFinMag $f))
      refine ⟨?_, hs'⟩
      have he0 : (magBits $f $s k).exp = 0#_ := BitVec.eq_of_toNat_eq (by rw [he', Nat.div_eq_of_lt (show k < 2 ^ ($f).mantissaBitsWithoutImplicit from hkLt)]; rfl)
      have hmNe0 : (magBits $f $s k).mant ≠ 0#_ := fun h => by
        have := congrArg BitVec.toNat h; rw [hm', Nat.mod_eq_of_lt (show k < 2 ^ ($f).mantissaBitsWithoutImplicit from hkLt)] at this; simp at this; omega
      simp [Bits.isSubnormal, he0, hmNe0])

def nondetNormalExactRoundsList (f : Format) (q : Rat) (zs : Option Bool) : List (Bits f) :=
  if q == 0 then
    match zs with | some s => [Bits.zero f s] | none => [Bits.zero f false, Bits.zero f true]
  else
    let (lo, hi) := bracketRat f true q
    if q < -maxFinite f then [lo, Bits.inf f true]
    else if maxFinite f < q then [lo, Bits.inf f false]
    else if lo == hi then [lo] else [lo, hi]

def nondetNormalRealizeEnum (f : Format) :
    (idl : Ideal) → SpecEnum (Bits f) (NondetNormalFloat.realize f idl)
  | .nan => SpecEnum.qnan
  | .inf s => SpecEnum.pure (Bits.inf f s)
  | .fin q zs =>
    if htiny : 0 < q.abs ∧ q.abs < minNormal f then
      let s := decide (q < 0)
      let p : Bits f → Bool := fun r =>
        (r == Bits.zero f s) || (r == magBits f s (minNormalMag f)) || (r.isSubnormal && r.sign == s)
      have hp : ∀ r, p r = true ↔ (NondetNormalFloat.realize f (.fin q zs)).Allows r := fun r => by
        unfold NondetNormalFloat.realize; rw [wpAllows_forall]; unfold NondetNormalFloat.Rounds
        have hqNe0 : q ≠ 0 := by grind [Rat.abs]
        have hMnOk : minNormalMag f = 0 ∨ (minNormalMag f ≤ minNormalMag f ∧ minNormalMag f ≤ maxFinMag f) :=
          Or.inr ⟨Nat.le_refl _, minNormalMag_le_maxFinMag f⟩
        have hSignD := signOk_nonzero_iff hqNe0 zs
        have hMaxPos : minNormal f ≤ maxFinite f := by have := minNormal_le_one f; have := one_lt_maxFinite f; grind
        have hNormGap := have_normGap f
        simp only [p, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        cases hrv : r.normVal? with
        | none =>
          have hSub := (bits_normVal?_eq_none_iff_isSubnormal r).mp hrv
          have hNe0 : r ≠ Bits.zero f s := fun h => by rw [h, bits_normVal?_zero] at hrv; cases hrv
          have hNeMn : r ≠ magBits f s (minNormalMag f) := fun h => by rw [h, magBits_normVal? s hMnOk] at hrv; cases hrv
          simp only [hNe0, hNeMn, false_or, hSub, true_and]
          cases hs : r.sign <;> by_cases hn : q < 0 <;> simp [s, hn] <;> grind [Rat.abs]
        | some u =>
          have hNotSub : r.isSubnormal = false := by
            cases hs : r.isSubnormal; rfl; rw [(bits_normVal?_eq_none_iff_isSubnormal r).mpr hs] at hrv; cases hrv
          simp only [hNotSub, Bool.false_eq_true, false_and, or_false]
          cases u with
          | nan =>
            simp only [iff_false, not_or]
            exact ⟨fun h => (by rw [h, bits_normVal?_zero] at hrv; cases hrv),
                   fun h => (by rw [h, magBits_normVal? s hMnOk] at hrv; cases hrv)⟩
          | inf sr =>
            have hFalse : ¬ (SignOk q zs sr ∧ (q < -maxFinite f ∨ maxFinite f < q)) := by grind [Rat.abs]
            simp only [hFalse, iff_false, not_or]
            exact ⟨fun h => (by rw [h, bits_normVal?_zero] at hrv; cases hrv),
                   fun h => (by rw [h, magBits_normVal? s hMnOk] at hrv; cases hrv)⟩
          | fin sr rv =>
            refine ⟨?_, fun ⟨hsOk, hB⟩ => (have_tinyNormal f, q) r sr rv hrv ((hSignD sr).mp hsOk) hB⟩
            rintro (rfl | rfl)
            · rw [bits_normVal?_zero, Option.some.injEq, Val.fin.injEq] at hrv; obtain ⟨rfl, rfl⟩ := hrv
              exact ⟨(hSignD _).mpr rfl, fun y hy => by rcases hNormGap y hy with _ | rfl | _ <;> by_cases hn : q < 0 <;> grind [Rat.abs]⟩
            · rw [magBits_normVal? s hMnOk, magVal_minNormal, Option.some.injEq, Val.fin.injEq] at hrv; obtain ⟨rfl, rfl⟩ := hrv
              exact ⟨(hSignD _).mpr rfl, fun y hy => by rcases hNormGap y hy with _ | rfl | _ <;> by_cases hn : q < 0 <;> simp [s, hn] <;> grind [Rat.abs]⟩
      { permits := p, permits_iff := hp, exact? := none, exact_iff := fun _ h => (by cases h),
        samples := [Bits.zero f s, magBits f s 1, magBits f s (minNormalMag f - 1), magBits f s (minNormalMag f)],
        samples_sound := fun r hr => (hp r).mp (by
          have hSubK := have_subK f, s
          have h2m : 2 ≤ minNormalMag f := by simpa [minNormalMag] using Nat.pow_le_pow_right (by decide : 0 < 2) f.hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · simp [p]
          · obtain ⟨h1, h2⟩ := hSubK 1 (by omega) (by omega); simp [p, h1, h2]
          · obtain ⟨h1, h2⟩ := hSubK (minNormalMag f - 1) (by omega) (by omega); simp [p, h1, h2]
          · simp [p]) }
    else
      SpecEnum.ofExact (nondetNormalExactRoundsList f q zs) fun r => by
        unfold NondetNormalFloat.realize; rw [wpAllows_forall]
        have hSame : NondetNormalFloat.Rounds f q zs r ↔ NondetFlushFloat.Rounds f q zs r := by
          unfold NondetNormalFloat.Rounds NondetFlushFloat.Rounds
          have := afterTinyBound_lt_minNormal f; have := afterTinyBound_pos f; have hMnPos := minNormal_pos f
          cases hrv : r.normVal? with
          | none => simp only [iff_false]; cases r.sign <;> grind [Rat.abs]
          | some u =>
            cases u with
            | nan | inf _ => rfl
            | fin sr rv =>
              by_cases hq0 : q = 0
              · subst hq0
                have h0abs : (0 : Rat).abs = 0 := by decide
                have hRep0 : NormalRep f 0 := ⟨Bits.zero f false, by simp [Bits.toNormalRat?, bits_normVal?_zero]⟩
                refine ⟨fun ⟨hsOk, hB⟩ => ⟨hsOk, Or.inr ⟨Rat.le_antisymm ((hB 0 hRep0).2 Rat.le_refl) ((hB 0 hRep0).1 Rat.le_refl), by rw [h0abs]; exact hMnPos⟩⟩, ?_⟩
                rintro ⟨hsOk, ⟨hgt, _⟩ | ⟨rfl, _⟩⟩
                · rw [h0abs] at hgt; grind
                · exact ⟨hsOk, fun _ _ => ⟨id, id⟩⟩
              · have : minNormal f ≤ q.abs := by grind [Rat.abs]
                simp [show afterTinyBound f < q.abs by grind, show ¬ q.abs < minNormal f by grind]
        rw [hSame, ← nondetFlushRounds_iff]; unfold nondetNormalExactRoundsList nondetFlushRoundsList
        by_cases hq0 : q == 0
        · simp [hq0]
        · have : q ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hq0)
          have := afterTinyBound_lt_minNormal f
          simp [hq0, show ¬ (q.abs ≤ afterTinyBound f) by grind [Rat.abs], show ¬ (q.abs < minNormal f) by grind [Rat.abs]]
  | .sqrt x =>
    if htiny : 0 < x ∧ x < minNormal f * minNormal f then
      let p : Bits f → Bool := fun r =>
        (r == Bits.zero f false) || (r == magBits f false (minNormalMag f)) || (r.isSubnormal && !r.sign)
      have hp : ∀ r, p r = true ↔ (NondetNormalFloat.realize f (.sqrt x)).Allows r := fun r => by
        unfold NondetNormalFloat.realize; rw [wpAllows_forall]; unfold NondetNormalFloat.SqrtRounds
        have hMnOk : minNormalMag f = 0 ∨ (minNormalMag f ≤ minNormalMag f ∧ minNormalMag f ≤ maxFinMag f) :=
          Or.inr ⟨Nat.le_refl _, minNormalMag_le_maxFinMag f⟩
        have hBr : bracketSqrt f true x = (Bits.zero f false, magBits f false (minNormalMag f)) := by
          unfold bracketSqrt
          have hSqMax : minNormal f * minNormal f ≤ maxFinite f * maxFinite f :=
            rat_sq_mono (Rat.le_of_lt (minNormal_pos f)) (by have := minNormal_le_one f; have := one_lt_maxFinite f; grind)
          simp [show ¬ (x ≤ 0) by grind, show ¬ (maxFinite f * maxFinite f < x) by grind, htiny.2]
        simp only [p, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
        cases hrv : r.normVal? with
        | none =>
          have hSub := (bits_normVal?_eq_none_iff_isSubnormal r).mp hrv
          have hNe0 : r ≠ Bits.zero f false := fun h => by rw [h, bits_normVal?_zero] at hrv; cases hrv
          have hNeMn : r ≠ magBits f false (minNormalMag f) := fun h => by rw [h, magBits_normVal? false hMnOk] at hrv; cases hrv
          simp [hNe0, hNeMn, hSub, htiny.1, htiny.2]
        | some u =>
          have hNotSub : r.isSubnormal = false := by
            cases hs : r.isSubnormal; rfl; rw [(bits_normVal?_eq_none_iff_isSubnormal r).mpr hs] at hrv; cases hrv
          simp only [hNotSub, Bool.false_eq_true, false_and, or_false]
          cases u with
          | nan | inf _ =>
            simp only [iff_false, not_or]
            exact ⟨fun h => (by rw [h, bits_normVal?_zero] at hrv; cases hrv),
                   fun h => (by rw [h, magBits_normVal? false hMnOk] at hrv; cases hrv)⟩
          | fin sr rv =>
            cases sr
            · unfold NondetNormalFloat.Brackets; dsimp only; rw [brackets_sqrt_normalRep_iff f x hrv, hBr]
            · simp only [iff_false, not_or]
              exact ⟨fun h => (by rw [h, bits_normVal?_zero] at hrv; cases hrv),
                     fun h => (by rw [h, magBits_normVal? false hMnOk] at hrv; cases hrv)⟩
      { permits := p, permits_iff := hp, exact? := none, exact_iff := fun _ h => (by cases h),
        samples := [Bits.zero f false, magBits f false 1, magBits f false (minNormalMag f - 1), magBits f false (minNormalMag f)],
        samples_sound := fun r hr => (hp r).mp (by
          have hSubK := have_subK f, false
          have h2m : 2 ≤ minNormalMag f := by simpa [minNormalMag] using Nat.pow_le_pow_right (by decide : 0 < 2) f.hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · simp [p]
          · obtain ⟨h1, h2⟩ := hSubK 1 (by omega) (by omega); simp [p, h1, h2]
          · obtain ⟨h1, h2⟩ := hSubK (minNormalMag f - 1) (by omega) (by omega); simp [p, h1, h2]
          · simp [p]) }
    else
      SpecEnum.ofExact
        (if (bracketSqrt f true x).1 == (bracketSqrt f true x).2 then [(bracketSqrt f true x).1]
         else [(bracketSqrt f true x).1, (bracketSqrt f true x).2]) fun r => by
        unfold NondetNormalFloat.realize; rw [wpAllows_forall]; unfold NondetNormalFloat.SqrtRounds NondetNormalFloat.Brackets
        rw [have_mem_pair (bracketSqrt f true x).1, (bracketSqrt f true x).2, r]
        obtain ⟨_, _, hLoOk, hHiOk, _, hlo, hhi, _, _, _⟩ := bracketSqrt_norm_spec f x
        refine ⟨?_, fun hr => ?_⟩
        · rintro (rfl | rfl)
          · rw [hlo, magBits_normVal? false hLoOk]; simpa using (brackets_sqrt_normalRep_iff f x (by rw [hlo, magBits_normVal? false hLoOk]; simp)).mpr (Or.inl rfl)
          · rw [hhi, magBits_normVal? false hHiOk]; simpa using (brackets_sqrt_normalRep_iff f x (by rw [hhi, magBits_normVal? false hHiOk]; simp)).mpr (Or.inr rfl)
        · cases hrv : r.normVal? with
          | none => rw [hrv] at hr; exact absurd ⟨hr.2.1, hr.2.2⟩ htiny
          | some u =>
            cases u with
            | nan | inf _ => rw [hrv] at hr; exact False.elim hr
            | fin sr _ => cases sr with
              | false => rw [hrv] at hr; exact (brackets_sqrt_normalRep_iff f x hrv).mp hr
              | true => rw [hrv] at hr; exact False.elim hr

structure RatInterval where
  lo : Option (Rat × Bool)
  hi : Option (Rat × Bool)
  deriving DecidableEq, Repr

namespace RatInterval

def mem (I : RatInterval) (q : Rat) : Prop :=
  (match I.lo with | none => True | some (a, true) => a ≤ q | some (a, false) => a < q) ∧
  (match I.hi with | none => True | some (b, true) => q ≤ b | some (b, false) => q < b)

def maxLo : Option (Rat × Bool) → Option (Rat × Bool) → Option (Rat × Bool)
  | none, b => b
  | a, none => a
  | some (a, ca), some (b, cb) => if a < b then some (b, cb) else if b < a then some (a, ca) else some (a, ca && cb)

def minHi : Option (Rat × Bool) → Option (Rat × Bool) → Option (Rat × Bool)
  | none, b => b
  | a, none => a
  | some (a, ca), some (b, cb) => if a < b then some (a, ca) else if b < a then some (b, cb) else some (a, ca && cb)

def inter (I J : RatInterval) : RatInterval := ⟨maxLo I.lo J.lo, minHi I.hi J.hi⟩

def isNonempty (I : RatInterval) : Bool :=
  match I.lo, I.hi with
  | some (a, ca), some (b, cb) => decide (a < b) || (decide (a = b) && ca && cb)
  | _, _ => true

def intersects (I J : RatInterval) : Bool := (I.inter J).isNonempty

theorem mem_inter_iff (I J : RatInterval) (q : Rat) : (I.inter J).mem q ↔ I.mem q ∧ J.mem q := by
  unfold inter mem
  have hLo : (match maxLo I.lo J.lo with | none => True | some (a, true) => a ≤ q | some (a, false) => a < q) ↔
      (match I.lo with | none => True | some (a, true) => a ≤ q | some (a, false) => a < q) ∧
      (match J.lo with | none => True | some (a, true) => a ≤ q | some (a, false) => a < q) := by
    rcases I.lo with _ | ⟨a, ca⟩ <;> rcases J.lo with _ | ⟨b, cb⟩ <;> simp [maxLo]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]; cases ca <;> cases cb <;> simp <;> grind
    · simp only [hlt, ↓reduceIte]; by_cases hgt : b < a
      · simp only [hgt, ↓reduceIte]; cases ca <;> cases cb <;> simp <;> grind
      · simp only [hgt, ↓reduceIte]; have heq : a = b := (by grind); subst heq; cases ca <;> cases cb <;> simp <;> grind
  have hHi : (match minHi I.hi J.hi with | none => True | some (b, true) => q ≤ b | some (b, false) => q < b) ↔
      (match I.hi with | none => True | some (b, true) => q ≤ b | some (b, false) => q < b) ∧
      (match J.hi with | none => True | some (b, true) => q ≤ b | some (b, false) => q < b) := by
    rcases I.hi with _ | ⟨a, ca⟩ <;> rcases J.hi with _ | ⟨b, cb⟩ <;> simp [minHi]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]; cases ca <;> cases cb <;> simp <;> grind
    · simp only [hlt, ↓reduceIte]; by_cases hgt : b < a
      · simp only [hgt, ↓reduceIte]; cases ca <;> cases cb <;> simp <;> grind
      · simp only [hgt, ↓reduceIte]; have heq : a = b := (by grind); subst heq; cases ca <;> cases cb <;> simp <;> grind
  dsimp only; rw [hLo, hHi]; exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩, fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩

theorem isNonempty_iff (I : RatInterval) : I.isNonempty = true ↔ ∃ q : Rat, I.mem q := by
  unfold isNonempty mem
  rcases I.lo with _ | ⟨a, ca⟩ <;> rcases I.hi with _ | ⟨b, cb⟩
  · simp
  · simp only [true_iff]; exact ⟨b - 1, trivial, by cases cb <;> simp <;> grind⟩
  · simp only [true_iff]; exact ⟨a + 1, by cases ca <;> simp <;> grind, trivial⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, fun ⟨q, hq1, hq2⟩ => by cases ca <;> cases cb <;> simp at hq1 hq2 ⊢ <;> grind⟩
    rintro (hlt | ⟨⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨(a + b) / 2, by cases ca <;> simp <;> grind, by cases cb <;> simp <;> grind⟩
    · exact ⟨a, Rat.le_refl, Rat.le_refl⟩

theorem intersects_iff (I J : RatInterval) : I.intersects J = true ↔ ∃ q : Rat, I.mem q ∧ J.mem q := by
  simp [intersects, isNonempty_iff, mem_inter_iff]

def add (I J : RatInterval) : RatInterval :=
  ⟨match I.lo, J.lo with | some (a, ca), some (b, cb) => some (a + b, ca && cb) | _, _ => none,
   match I.hi, J.hi with | some (a, ca), some (b, cb) => some (a + b, ca && cb) | _, _ => none⟩

def ofInVal {f : Format} (a : Bits f) : Option (Bool × RatInterval) :=
  match a.normVal? with
  | some (.fin s q) => some (s, ⟨some (q, true), some (q, true)⟩)
  | none => if a.sign then some (true, ⟨some (-minNormal f, false), some (0, true)⟩)
            else some (false, ⟨some (0, true), some (minNormal f, false)⟩)
  | _ => none

theorem ofInVal_iff {f : Format} (a : Bits f) (s : Bool) (I : RatInterval)
    (h : ofInVal a = some (s, I)) (v : Val) :
    NondetNormalFloat.InVal a v ↔ ∃ q : Rat, v = .fin s q ∧ I.mem q := by
  unfold ofInVal at h; unfold NondetNormalFloat.InVal
  cases hn : a.normVal? with
  | some u =>
    rw [hn] at h; cases u with
    | nan | inf _ => cases h
    | fin s' q' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun h => ⟨q', h, Rat.le_refl, Rat.le_refl⟩, fun ⟨q, h, h1, h2⟩ => h.trans (by rw [Rat.le_antisymm h2 h1])⟩
  | none =>
    rw [hn] at h; cases hs : a.sign <;> simp [hs] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [RatInterval.mem]

def normalPreimage (f : Format) (zs : Option Bool) (r : Bits f) : Option RatInterval :=
  match r.normVal? with
  | some .nan => none
  | some (.inf false) => some ⟨some (maxFinite f, false), none⟩
  | some (.inf true) => some ⟨none, some (-maxFinite f, false)⟩
  | none => if r.sign then some ⟨some (-minNormal f, false), some (0, false)⟩
            else some ⟨some (0, false), some (minNormal f, false)⟩
  | some (.fin s _) =>
      let k := r.exp.toNat * 2 ^ f.mantissaBitsWithoutImplicit + r.mant.toNat
      if k == 0 then
        if s then some ⟨some (-minNormal f, false), some (0, zs != some false)⟩
        else some ⟨some (0, zs != some true), some (minNormal f, false)⟩
      else
        let predV := if k == minNormalMag f then 0 else magVal f (k - 1)
        if s then some ⟨if k == maxFinMag f then none else some (-magVal f (k + 1), false), some (-predV, false)⟩
        else some ⟨some (predV, false), if k == maxFinMag f then none else some (magVal f (k + 1), false)⟩

theorem normalPreimage_iff (f : Format) (zs : Option Bool) (r : Bits f) (q : Rat) :
    NondetNormalFloat.Rounds f q zs r ↔ ∃ J, normalPreimage f zs r = some J ∧ J.mem q := by
  unfold NondetNormalFloat.Rounds normalPreimage
  have hMnPos := minNormal_pos f
  have hMaxPos : (0 : Rat) < maxFinite f := by have := one_lt_maxFinite f; grind
  cases hn : r.normVal? with
  | none => cases hs : r.sign <;> simp [RatInterval.mem]
  | some u =>
    cases u with
    | nan => simp
    | inf s =>
      cases s <;> simp only [Option.some.injEq, exists_eq_left', RatInterval.mem, and_true, true_and]
      · exact ⟨fun ⟨hsOk, h⟩ => h.elim (fun h1 => by cases hsOk.1 (by grind)) id,
               fun hgt => ⟨⟨fun h => by grind, fun _ => rfl, fun h => by grind⟩, Or.inr hgt⟩⟩
      · exact ⟨fun ⟨hsOk, h⟩ => h.elim id (fun h2 => by cases hsOk.2.1 (by grind)),
               fun hlt => ⟨⟨fun _ => rfl, fun h => by grind, fun h => by grind⟩, Or.inl hlt⟩⟩
    | fin s rv =>
      obtain ⟨kr, hkrOk, hrEq, hrvEq⟩ := magBits_of_normFin hn
      obtain ⟨_, he', hm'⟩ := magBits_fields s (hkrOk.elim (fun h => h ▸ Nat.zero_le _) (·.2))
      rw [← hrEq] at he' hm'
      have hkEq : r.exp.toNat * 2 ^ f.mantissaBitsWithoutImplicit + r.mant.toNat = kr := by
        rw [he', hm', Nat.mul_comm]; exact Nat.div_add_mod kr _
      dsimp only; rw [hkEq]
      have hNormGap := have_normGap f
      rcases hkrOk with rfl | ⟨hGeMn, hLeMax⟩
      · rw [magVal_zero] at hrvEq
        have hrv0 : rv = 0 := by cases s <;> simp at hrvEq <;> grind
        subst hrv0; simp only [beq_self_eq_true, ↓reduceIte]
        have hRepMnPos : NormalRep f (minNormal f) :=
          ⟨magBits f false (minNormalMag f), by rw [magBits_toNormalRat? false (Or.inr ⟨Nat.le_refl _, minNormalMag_le_maxFinMag f⟩), magVal_minNormal]; simp⟩
        have hRepMnNeg : NormalRep f (-minNormal f) :=
          ⟨magBits f true (minNormalMag f), by rw [magBits_toNormalRat? true (Or.inr ⟨Nat.le_refl _, minNormalMag_le_maxFinMag f⟩), magVal_minNormal]; simp⟩
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']; unfold RatInterval.mem SignOk
          have hUB : BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) 0 → q < minNormal f := fun hB => by
            by_cases hge : minNormal f ≤ q; have := (hB _ hRepMnPos).1 hge; grind; grind
          have hB0 : 0 ≤ q → q < minNormal f → BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) 0 := fun _ _ y hy => by
            rcases hNormGap y hy with _ | rfl | _ <;> grind
          cases zs with
          | none => exact ⟨fun ⟨hsOk, hB⟩ => ⟨by by_cases hn : q < 0; cases hsOk.1 hn; grind, hUB hB⟩,
                           fun ⟨h0, h1⟩ => ⟨⟨fun _ => by grind, fun _ => rfl, fun _ _ h => by cases h⟩, hB0 h0 h1⟩⟩
          | some z => cases z with
            | false => exact ⟨fun ⟨hsOk, hB⟩ => ⟨by by_cases hn : q < 0; cases hsOk.1 hn; grind, hUB hB⟩,
                              fun ⟨h0, h1⟩ => ⟨⟨fun _ => by grind, fun _ => rfl, fun _ _ h => by cases h; rfl⟩, hB0 h0 h1⟩⟩
            | true => simp only [bne_self_eq_false]; exact ⟨fun ⟨hsOk, hB⟩ => ⟨by by_cases hn : q < 0; cases hsOk.1 hn; by_cases h0 : q = 0; cases hsOk.2.2 h0 true rfl; grind, hUB hB⟩,
                              fun ⟨h0, h1⟩ => ⟨⟨fun _ => by grind, fun _ => trivial, fun _ => by grind⟩, hB0 (Rat.le_of_lt h0) h1⟩⟩
        · simp only [↓reduceIte, Option.some.injEq, exists_eq_left']; unfold RatInterval.mem SignOk
          have hLB : BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) 0 → -minNormal f < q := fun hB => by
            by_cases hle : q ≤ -minNormal f; have := (hB _ hRepMnNeg).2 hle; grind; grind
          have hB0 : -minNormal f < q → q ≤ 0 → BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) 0 := fun _ _ y hy => by
            rcases hNormGap y hy with _ | rfl | _ <;> grind
          cases zs with
          | none => exact ⟨fun ⟨hsOk, hB⟩ => ⟨hLB hB, by by_cases hp : 0 < q; cases hsOk.2.1 hp; grind⟩,
                           fun ⟨h0, h1⟩ => ⟨⟨fun _ => rfl, fun _ => by grind, fun _ _ h => by cases h⟩, hB0 h0 h1⟩⟩
          | some z => cases z with
            | false => simp only [bne_self_eq_false]; exact ⟨fun ⟨hsOk, hB⟩ => ⟨hLB hB, by by_cases hp : 0 < q; cases hsOk.2.1 hp; by_cases h0 : q = 0; cases hsOk.2.2 h0 false rfl; grind⟩,
                              fun ⟨h0, h1⟩ => ⟨⟨fun _ => trivial, fun _ => by grind, fun _ => by grind⟩, hB0 h0 (Rat.le_of_lt h1)⟩⟩
            | true => exact ⟨fun ⟨hsOk, hB⟩ => ⟨hLB hB, by by_cases hp : 0 < q; cases hsOk.2.1 hp; grind⟩,
                              fun ⟨h0, h1⟩ => ⟨⟨fun _ => rfl, fun _ => by grind, fun _ _ h => by cases h; rfl⟩, hB0 h0 h1⟩⟩
      · have hkrPos : 0 < kr := Nat.lt_of_lt_of_le (minNormalMag_pos f) hGeMn
        have hkrNe0 : (kr == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hkrNe0, Bool.false_eq_true, ↓reduceIte]
        let predV := if kr == minNormalMag f then 0 else magVal f (kr - 1)
        have hPredRep : NormalRep f predV := by
          dsimp only [predV]; by_cases hEqMn : kr == minNormalMag f
          · simp only [hEqMn, ↓reduceIte]; exact ⟨Bits.zero f false, by simp [Bits.toNormalRat?, bits_normVal?_zero]⟩
          · simp only [hEqMn, Bool.false_eq_true, ↓reduceIte]
            have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hEqMn)
            exact ⟨magBits f false (kr - 1), by rw [magBits_toNormalRat? false (Or.inr ⟨by omega, by omega⟩)]; simp⟩
        have hNegRep : ∀ y, NormalRep f y → NormalRep f (-y) := by
          rintro y ⟨a, ha⟩; obtain ⟨k, hkOk, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
          exact ⟨magBits f (!a.sign) k, by rw [magBits_toNormalRat? (!a.sign) hkOk]; cases hsa : a.sign <;> simp [hsa] at hqa ⊢ <;> grind⟩
        have hPredNegRep : NormalRep f (-predV) := hNegRep predV hPredRep
        have hPredLt : predV < magVal f kr := by
          dsimp only [predV]; by_cases hEqMn : kr == minNormalMag f
          · simp only [hEqMn, ↓reduceIte]; exact magVal_pos hkrPos
          · simp only [hEqMn, Bool.false_eq_true, ↓reduceIte]; exact magVal_strictMono (by omega)
        have hPredNonneg : 0 ≤ predV := by dsimp only [predV]; split; exact Rat.le_refl; exact magVal_nonneg f _
        have hBelowPred : ∀ y : Rat, NormalRep f y → y < magVal f kr → y ≤ predV := by
          rintro y ⟨a, ha⟩ hlt; obtain ⟨k, hkOk, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
          cases hsa : a.sign
          · simp [hsa] at hqa; rw [hqa] at hlt ⊢
            have hkLt : k < kr := by by_cases hge : kr ≤ k; have := magVal_mono (f := f) hge; grind; omega
            dsimp only [predV]; by_cases hEqMn : kr == minNormalMag f
            · simp only [hEqMn, ↓reduceIte]; have := beq_iff_eq.mp hEqMn
              rcases hkOk with rfl | ⟨_, _⟩
              · rw [magVal_zero]; exact Rat.le_refl
              · omega
            · simp only [hEqMn, Bool.false_eq_true, ↓reduceIte]; exact magVal_mono (by omega)
          · simp [hsa] at hqa; have := magVal_nonneg f k; grind
        have hAboveSucc : kr < maxFinMag f → ∀ y : Rat, NormalRep f y → magVal f kr < y → magVal f (kr + 1) ≤ y := by
          rintro _ y ⟨a, ha⟩ hgt; obtain ⟨k, _, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
          cases hsa : a.sign
          · simp [hsa] at hqa; rw [hqa] at hgt ⊢
            have hkGt : kr < k := by by_cases hle : k ≤ kr; have := magVal_mono (f := f) hle; grind; omega
            exact magVal_mono (by omega)
          · simp [hsa] at hqa; have := magVal_nonneg f k; have := magVal_pos (f := f) hkrPos; grind
        have hkrValPos : 0 < magVal f kr := magVal_pos hkrPos
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrvEq ⊢; subst hrvEq
          simp only [Option.some.injEq, exists_eq_left', RatInterval.mem]
          by_cases hMax : kr == maxFinMag f
          · simp only [hMax, ↓reduceIte, and_true]; have hkrEqMax := beq_iff_eq.mp hMax
            refine ⟨fun ⟨_, hB⟩ => by by_cases hle : q ≤ predV; have := (hB predV hPredRep).2 hle; grind; grind,
                    fun hgt => ⟨⟨fun h => by grind, fun _ => rfl, fun h => by grind⟩, fun y hy => ?_⟩⟩
            have hleMaxY : y ≤ magVal f kr := by rw [hkrEqMax, magVal_maxFin]; have := representable_abs_le_maxFinite (normalRep_imp_representable hy); grind [Rat.abs]
            exact ⟨fun _ => hleMaxY, fun hqy => by by_cases hltY : y < magVal f kr; have := hBelowPred y hy hltY; grind; grind⟩
          · simp only [hMax, Bool.false_eq_true, ↓reduceIte]
            have hLtMax : kr < maxFinMag f := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hMax); omega
            have hSuccRep : NormalRep f (magVal f (kr + 1)) := ⟨magBits f false (kr + 1), by rw [magBits_toNormalRat? false (Or.inr ⟨by omega, by omega⟩)]; simp⟩
            have := magVal_strictMono (f := f) (Nat.lt_succ_self kr)
            exact ⟨fun ⟨_, hB⟩ => ⟨by by_cases hle : q ≤ predV; have := (hB predV hPredRep).2 hle; grind; grind,
                                   by by_cases hge : magVal f (kr + 1) ≤ q; have := (hB _ hSuccRep).1 hge; grind; grind⟩,
                   fun ⟨hgt, hlt⟩ => ⟨⟨fun h => by grind, fun _ => rfl, fun h => by grind⟩, fun y hy =>
                     ⟨fun hyq => by by_cases h : magVal f kr < y; have := hAboveSucc hLtMax y hy h; grind; grind,
                      fun hqy => by by_cases h : y < magVal f kr; have := hBelowPred y hy h; grind; grind⟩⟩⟩
        · simp only [↓reduceIte] at hrvEq ⊢; subst hrvEq
          simp only [Option.some.injEq, exists_eq_left', RatInterval.mem]
          by_cases hMax : kr == maxFinMag f
          · simp only [hMax, ↓reduceIte, true_and]; have hkrEqMax := beq_iff_eq.mp hMax
            refine ⟨fun ⟨_, hB⟩ => by by_cases hge : -predV ≤ q; have := (hB (-predV) hPredNegRep).1 hge; grind; grind,
                    fun hlt => ⟨⟨fun _ => rfl, fun h => by grind, fun h => by grind⟩, fun y hy => ?_⟩⟩
            have hgeMinY : -magVal f kr ≤ y := by rw [hkrEqMax, magVal_maxFin]; have := representable_abs_le_maxFinite (normalRep_imp_representable hy); grind [Rat.abs]
            exact ⟨fun hyq => by by_cases hgtY : -magVal f kr < y; have := hBelowPred (-y) (hNegRep y hy) (by grind); grind; grind, fun _ => hgeMinY⟩
          · simp only [hMax, Bool.false_eq_true, ↓reduceIte]
            have hLtMax : kr < maxFinMag f := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hMax); omega
            have hSuccNegRep : NormalRep f (-magVal f (kr + 1)) := ⟨magBits f true (kr + 1), by rw [magBits_toNormalRat? true (Or.inr ⟨by omega, by omega⟩)]; simp⟩
            have := magVal_strictMono (f := f) (Nat.lt_succ_self kr)
            exact ⟨fun ⟨_, hB⟩ => ⟨by by_cases hle : q ≤ -magVal f (kr + 1); have := (hB _ hSuccNegRep).2 hle; grind; grind,
                                   by by_cases hge : -predV ≤ q; have := (hB (-predV) hPredNegRep).1 hge; grind; grind⟩,
                   fun ⟨hgt, hlt⟩ => ⟨⟨fun _ => rfl, fun h => by grind, fun h => by grind⟩, fun y hy =>
                     ⟨fun hyq => by by_cases h : -magVal f kr < y; have := hBelowPred (-y) (hNegRep y hy) (by grind); grind; grind,
                      fun hqy => by by_cases h : y < -magVal f kr; have := hAboveSucc hLtMax (-y) (hNegRep y hy) (by grind); grind; grind⟩⟩⟩

end RatInterval

section NormalTests
open RatInterval (ofInVal ofInVal_iff normalPreimage normalPreimage_iff)
open NondetNormalFloat (InVal round1 round2)

local macro "have_preimg_iff " f:term ", " zs:term ", " I:term ", " r:term : term =>
  `(show (match normalPreimage $f $zs $r with | some J => ($I).intersects J | none => false) = true ↔
        ∃ q : Rat, ($I).mem q ∧ NondetNormalFloat.Rounds $f q $zs $r by
      cases hJ : normalPreimage $f $zs $r with
      | none =>
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨q, _, hr⟩
        rcases (normalPreimage_iff $f $zs $r q).mp hr with ⟨J, hJ', _⟩; rw [hJ] at hJ'; cases hJ'
      | some J =>
        rw [RatInterval.intersects_iff]
        exact ⟨fun ⟨q, hqI, hqJ⟩ => ⟨q, hqI, (normalPreimage_iff $f $zs $r q).mpr ⟨J, hJ, hqJ⟩⟩,
               fun ⟨q, hqI, hr⟩ => by rcases (normalPreimage_iff $f $zs $r q).mp hr with ⟨J', hJ', hqJ⟩
                                      rw [hJ, Option.some.injEq] at hJ'; subst hJ'; exact ⟨q, hqI, hqJ⟩⟩)

local macro "have_inVal_ex " f:term ", " x:term : term =>
  `(show ∃ v, InVal $x v by
      unfold InVal; cases ($x).normVal? with
      | some u => exact ⟨u, rfl⟩
      | none => exact ⟨.fin ($x).sign 0, 0, rfl, by have := minNormal_pos $f; cases ($x).sign <;> simp <;> grind⟩)

def nondetNormalConvertTest {src dst : Format} (a : Bits src) :
    SpecTest (Bits dst) (NondetNormalFloat.convert (dst := dst) a) :=
  match h : ofInVal a with
  | some (s, I) =>
    { permits := fun r => match normalPreimage dst (some s) r with | some J => I.intersects J | none => false
      permits_iff := fun r => (have_preimg_iff dst, some s, I, r).trans <| by
        unfold NondetNormalFloat.convert round1 WP.Allows
        exact ⟨fun ⟨q, hq, hr⟩ _ hQ => hQ (.fin s q) ((ofInVal_iff a s I h _).mpr ⟨q, rfl, hq⟩) r hr,
               fun hAll => Classical.byContradiction fun hne => hAll (· ≠ r) (fun va hva => by
                 rcases (ofInVal_iff a s I h va).mp hva with ⟨q, rfl, hq⟩
                 exact fun _ hx hEq => hne ⟨q, hq, hEq ▸ hx⟩) rfl⟩ }
  | none =>
    match hn : a.normVal? with
    | some .nan => SpecTest.qnan.cast fun _ => by unfold NondetNormalFloat.convert round1 InVal; simp [hn, Val.exact, NondetNormalFloat.realize]
    | some (.inf s) => (SpecTest.pure (Bits.inf dst s)).cast fun _ => by unfold NondetNormalFloat.convert round1 InVal; simp [hn, Val.exact, NondetNormalFloat.realize]
    | some (.fin _ _) => absurd (by simp [ofInVal, hn] : ofInVal a ≠ none) (by simp [h])
    | none => absurd (by simp [ofInVal, hn]; cases a.sign <;> simp : ofInVal a ≠ none) (by simp [h])

def nondetNormalAddTest {f : Format} (a b : Bits f) :
    SpecTest (Bits f) (NondetNormalFloat.add a b) :=
  match ha : ofInVal a, hb : ofInVal b with
  | some (sa, Ia), some (sb, Ib) =>
    let zs := if sa == sb then some sa else none; let I := Ia.add Ib
    { permits := fun r => match normalPreimage f zs r with | some J => I.intersects J | none => false
      permits_iff := fun r => (have_preimg_iff f, zs, I, r).trans <| by
        have hShape : ∀ (x : Bits f) (sx : Bool) (Ix : RatInterval), ofInVal x = some (sx, Ix) →
            (∃ c, Ix = ⟨some (c, true), some (c, true)⟩) ∨
            Ix = ⟨some (0, true), some (minNormal f, false)⟩ ∨ Ix = ⟨some (-minNormal f, false), some (0, true)⟩ := by
          intro x sx Ix hx; unfold ofInVal at hx
          cases hnx : x.normVal? with
          | some u => rw [hnx] at hx; cases u with | nan | inf _ => cases hx | fin _ q' => simp at hx; exact Or.inl ⟨q', hx.2.symm⟩
          | none => rw [hnx] at hx; cases hsx : x.sign <;> simp [hsx] at hx
                    · exact Or.inr (Or.inl hx.2.symm)
                    · exact Or.inr (Or.inr hx.2.symm)
        have hSumMem : ∀ q : Rat, I.mem q ↔ ∃ qa qb, Ia.mem qa ∧ Ib.mem qb ∧ q = qa + qb := fun q => by
          have hMnPos := minNormal_pos f
          rcases hShape a sa Ia ha with ⟨ca, rfl⟩ | rfl | rfl <;> rcases hShape b sb Ib hb with ⟨cb, rfl⟩ | rfl | rfl <;>
            simp only [I, RatInterval.add, RatInterval.mem, Bool.and_true, Bool.and_false] <;>
            refine ⟨fun ⟨h1, h2⟩ => ?_, by rintro ⟨qa, qb, ⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩; grind⟩
          · exact ⟨ca, cb, ⟨Rat.le_refl, Rat.le_refl⟩, ⟨Rat.le_refl, Rat.le_refl⟩, by grind⟩
          · exact ⟨ca, q - ca, ⟨Rat.le_refl, Rat.le_refl⟩, ⟨by grind, by grind⟩, by grind⟩
          · exact ⟨ca, q - ca, ⟨Rat.le_refl, Rat.le_refl⟩, ⟨by grind, by grind⟩, by grind⟩
          · exact ⟨q - cb, cb, ⟨by grind, by grind⟩, ⟨Rat.le_refl, Rat.le_refl⟩, by grind⟩
          · exact ⟨q / 2, q / 2, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩
          · by_cases hq0 : 0 ≤ q
            · exact ⟨q, 0, ⟨hq0, by grind⟩, ⟨by grind, Rat.le_refl⟩, by grind⟩
            · exact ⟨0, q, ⟨Rat.le_refl, hMnPos⟩, ⟨by grind, by grind⟩, by grind⟩
          · exact ⟨q - cb, cb, ⟨by grind, by grind⟩, ⟨Rat.le_refl, Rat.le_refl⟩, by grind⟩
          · by_cases hq0 : 0 ≤ q
            · exact ⟨0, q, ⟨by grind, Rat.le_refl⟩, ⟨hq0, by grind⟩, by grind⟩
            · exact ⟨q, 0, ⟨by grind, by grind⟩, ⟨Rat.le_refl, hMnPos⟩, by grind⟩
          · exact ⟨q / 2, q / 2, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩
        have hZsEq : zs = (if sa = sb then some sa else none) := by dsimp only [zs]; cases sa <;> cases sb <;> rfl
        unfold NondetNormalFloat.add round2 WP.Allows
        refine ⟨fun ⟨q, hq, hr⟩ _ hQ => ?_, fun hAll => Classical.byContradiction fun hne => hAll (· ≠ r) (fun va vb hva hvb => by
            rcases (ofInVal_iff a sa Ia ha va).mp hva with ⟨qa, rfl, hqa⟩
            rcases (ofInVal_iff b sb Ib hb vb).mp hvb with ⟨qb, rfl, hqb⟩
            exact fun _ hx hEq => hne ⟨qa + qb, (hSumMem _).mpr ⟨qa, qb, hqa, hqb, rfl⟩, hZsEq ▸ hEq ▸ hx⟩) rfl⟩
        rcases (hSumMem q).mp hq with ⟨qa, qb, hqa, hqb, rfl⟩
        exact hQ (.fin sa qa) (.fin sb qb) ((ofInVal_iff a sa Ia ha _).mpr ⟨qa, rfl, hqa⟩)
          ((ofInVal_iff b sb Ib hb _).mpr ⟨qb, rfl, hqb⟩) r (hZsEq ▸ hr) }
  | none, _ =>
    match hna : a.normVal? with
    | some .nan =>
      SpecTest.qnan.cast fun _ => by
        have ⟨vb, hvb⟩ := have_inVal_ex f, b
        unfold NondetNormalFloat.add round2 InVal WP.Allows NondetFloatCore.qnan NondetNormalFloat.realize; simp only [hna]
        exact ⟨fun h Q hQ => h Q (hQ .nan vb rfl hvb), fun h Q hQ => h Q fun _ _ hva _ => (by subst hva; exact hQ)⟩
    | some (.inf sa) =>
      match hnb : b.normVal? with
      | some .nan => SpecTest.qnan.cast fun _ => by unfold NondetNormalFloat.add round2 InVal; simp [hna, hnb, Val.add, NondetNormalFloat.realize]
      | some (.inf sb) => (nondetNormalRealizeEnum f (if sa = sb then .inf sa else .nan)).toSpecTest.cast fun _ => by unfold NondetNormalFloat.add round2 InVal; simp [hna, hnb, Val.add]
      | some (.fin _ _) => (SpecTest.pure (Bits.inf f sa)).cast fun _ => by unfold NondetNormalFloat.add round2 InVal; simp [hna, hnb, Val.add, NondetNormalFloat.realize]
      | none =>
        (SpecTest.pure (Bits.inf f sa)).cast fun _ => by
          have hExB : ∃ q, (if b.sign then -minNormal f < q ∧ q ≤ 0 else 0 ≤ q ∧ q < minNormal f) :=
            ⟨0, by have := minNormal_pos f; cases b.sign <;> simp <;> grind⟩
          unfold NondetNormalFloat.add round2 InVal WP.Allows NondetNormalFloat.realize; simp only [hna, hnb]
          exact ⟨fun h Q hQ => (by rcases hExB with ⟨q, hq⟩; exact h Q (hQ (.inf sa) (.fin b.sign q) rfl ⟨q, rfl, hq⟩)),
                 fun h Q hQ => h Q fun _ _ hva hvb => (by subst hva; rcases hvb with ⟨_, rfl, _⟩; exact hQ)⟩
    | some (.fin _ _) => absurd (by simp [ofInVal, hna] : ofInVal a ≠ none) (by simp [ha])
    | none => absurd (by simp [ofInVal, hna]; cases a.sign <;> simp : ofInVal a ≠ none) (by simp [ha])
  | some (sa, Ia), none =>
    match hnb : b.normVal? with
    | some .nan =>
      SpecTest.qnan.cast fun _ => by
        have ⟨va, hva⟩ := have_inVal_ex f, a
        unfold NondetNormalFloat.add round2 InVal WP.Allows NondetFloatCore.qnan NondetNormalFloat.realize; simp only [hnb]
        exact ⟨fun h Q hQ => h Q (by have hnan : va.add .nan = .nan := (by cases va <;> rfl); have := hQ va .nan hva rfl; rw [hnan] at this; exact this),
               fun h Q hQ => h Q fun va _ _ hvb => (by subst hvb; have hnan : va.add .nan = .nan := (by cases va <;> rfl); rw [hnan]; exact hQ)⟩
    | some (.inf sb) =>
      (SpecTest.pure (Bits.inf f sb)).cast fun _ => by
        have ⟨va, hva⟩ := have_inVal_ex f, a
        rcases (ofInVal_iff a sa Ia ha va).mp hva with ⟨qa, rfl, hqa⟩
        unfold NondetNormalFloat.add round2 WP.Allows NondetNormalFloat.realize
        exact ⟨fun h Q hQ => h Q (hQ (.fin sa qa) (.inf sb) hva (by simp [InVal, hnb])),
               fun h Q hQ => h Q fun va vb hva' hvb => (by
                 rcases (ofInVal_iff a sa Ia ha va).mp hva' with ⟨_, rfl, _⟩
                 simp [InVal, hnb] at hvb; subst hvb; exact hQ)⟩
    | some (.fin _ _) => absurd (by simp [ofInVal, hnb] : ofInVal b ≠ none) (by simp [hb])
    | none => absurd (by simp [ofInVal, hnb]; cases b.sign <;> simp : ofInVal b ≠ none) (by simp [hb])

def nondetNormalSubTest {f : Format} (a b : Bits f) :
    SpecTest (Bits f) (NondetNormalFloat.sub a b) := nondetNormalAddTest a b.neg

def nondetNormalOfRatEnum {f : Format} (q : Rat) :
    SpecEnum (Bits f) (NondetNormalFloat.ofRat q) := nondetNormalRealizeEnum f (.fin q (some false))
end NormalTests
end NondetAdapters

/-! ### 4E. `NondetExactFloat` & `NondetExactNormalFloat` -/

section ExactEnums
local macro "mk_vacuous " h:term : term =>
  `({ permits := fun _ => true, permits_iff := fun _ => (by simp only [true_iff]; exact $h),
      exact? := none, exact_iff := fun _ h => (by cases h),
      samples := [Bits.zero _ false], samples_sound := fun _ _ => $h })

def nondetExactPinEnum (f : Format) (q : Rat) : SpecEnum (Bits f) (NondetExactFloat.pin f q) :=
  if h : isRepresentable f q = true then
    let xs := if q == 0 then [Bits.zero f false, Bits.zero f true] else [(bracketRat f false q).1]
    SpecEnum.ofExact xs fun r => by
      have hRep : Representable f q := (isRepresentable_iff f q).mp h
      have hPin : ∀ x, (NondetExactFloat.pin f q).Allows x ↔ x.toRat? = some q := fun x =>
        ⟨fun hA => hA (fun y => y.toRat? = some q) ⟨hRep, fun _ hy => hy⟩, fun hx _ ⟨_, hQ⟩ => hQ x hx⟩
      rw [hPin]; dsimp only [xs]
      by_cases hq0 : q == 0
      · have hqEq := beq_iff_eq.mp hq0; subst hqEq; simp [bits_toRat?_eq_zero_iff]
      · have hLoR : (bracketRat f false q).1.toRat? = some q := beq_iff_eq.mp h
        simp only [hq0, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
        exact ⟨fun heq => heq ▸ hLoR, fun hr => bits_toRat?_inj_nonzero (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hq0)) hr hLoR⟩
  else mk_vacuous (fun _ ⟨hr, _⟩ => absurd hr (fun hr => h ((isRepresentable_iff f q).mpr hr)))

def nondetExactNormalPinEnum (f : Format) (q : Rat) :
    SpecEnum (Bits f) (NondetExactNormalFloat.pin f q) :=
  if h : isNormalRep f q = true then
    let xs := if q == 0 then [Bits.zero f false, Bits.zero f true] else [(bracketRat f true q).1]
    SpecEnum.ofExact xs fun r => by
      have hRep : NormalRep f q := (isNormalRep_iff f q).mp h
      have hPin : ∀ x, (NondetExactNormalFloat.pin f q).Allows x ↔ x.toNormalRat? = some q := fun x =>
        ⟨fun hA => hA (fun y => y.toNormalRat? = some q) ⟨hRep, fun _ hy => hy⟩, fun hx _ ⟨_, hQ⟩ => hQ x hx⟩
      rw [hPin]; dsimp only [xs]
      by_cases hq0 : q == 0
      · have hqEq := beq_iff_eq.mp hq0; subst hqEq
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨by rintro (rfl | rfl) <;> simp [Bits.toNormalRat?, bits_normVal?_zero], fun hr => ?_⟩
        exact bits_toRat?_eq_zero_iff.mp (by simp [Bits.toRat?, bits_val_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff.mp hr)])
      · have hLoN : (bracketRat f true q).1.toNormalRat? = some q := beq_iff_eq.mp h
        have hLoR : (bracketRat f true q).1.toRat? = some q := by
          rw [bits_toRat?_eq_some_iff, bits_val_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff.mp hLoN)]
        simp only [hq0, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
        exact ⟨fun heq => heq ▸ hLoN, fun hr => bits_toRat?_inj_nonzero (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hq0))
          (by rw [bits_toRat?_eq_some_iff, bits_val_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff.mp hr)]) hLoR⟩
  else mk_vacuous (fun _ ⟨hr, _⟩ => absurd hr (fun hr => h ((isNormalRep_iff f q).mpr hr)))

def nondetExactLift2Enum {f : Format} (op : Rat → Rat → Rat) (a b : Bits f) :
    SpecEnum (Bits f) (NondetExactFloat.lift2 op a b) :=
  match ha : a.toRat?, hb : b.toRat? with
  | some qa, some qb => (nondetExactPinEnum f (op qa qb)).cast fun _ => by simp [NondetExactFloat.lift2, WP.Allows, ha, hb]
  | none, _ => mk_vacuous (fun _ ⟨_, _, hqa, _, _⟩ => by rw [ha] at hqa; cases hqa)
  | some _, none => mk_vacuous (fun _ ⟨_, _, _, hqb, _⟩ => by rw [hb] at hqb; cases hqb)

def nondetExactAddEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetExactFloat.add a b) :=
  nondetExactLift2Enum (· + ·) a b
def nondetExactSubEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetExactFloat.sub a b) :=
  nondetExactAddEnum a b.neg
def nondetExactMulEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetExactFloat.mul a b) :=
  nondetExactLift2Enum (· * ·) a b
def nondetExactOfRatEnum {f : Format} (q : Rat) : SpecEnum (Bits f) (NondetExactFloat.ofRat q) :=
  nondetExactPinEnum f q

def nondetExactNormalLift2Enum {f : Format} (op : Rat → Rat → Rat) (a b : Bits f) :
    SpecEnum (Bits f) (NondetExactNormalFloat.lift2 op a b) :=
  match ha : a.toNormalRat?, hb : b.toNormalRat? with
  | some qa, some qb => (nondetExactNormalPinEnum f (op qa qb)).cast fun _ => by simp [NondetExactNormalFloat.lift2, WP.Allows, ha, hb]
  | none, _ => mk_vacuous (fun _ ⟨_, _, hqa, _, _⟩ => by rw [ha] at hqa; cases hqa)
  | some _, none => mk_vacuous (fun _ ⟨_, _, _, hqb, _⟩ => by rw [hb] at hqb; cases hqb)

def nondetExactNormalAddEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetExactNormalFloat.add a b) :=
  nondetExactNormalLift2Enum (· + ·) a b
def nondetExactNormalSubEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetExactNormalFloat.sub a b) :=
  nondetExactNormalAddEnum a b.neg
def nondetExactNormalMulEnum {f : Format} (a b : Bits f) : SpecEnum (Bits f) (NondetExactNormalFloat.mul a b) :=
  nondetExactNormalLift2Enum (· * ·) a b
def nondetExactNormalOfRatEnum {f : Format} (q : Rat) : SpecEnum (Bits f) (NondetExactNormalFloat.ofRat q) :=
  nondetExactNormalPinEnum f q
end ExactEnums

/-! ### Exactness of `sqrtRoundsModeEval`, `realizeModeEval`, and `toIntCoreEval` -/

theorem sqrtRoundsMode_iff_eq (f : Format) (rm : Mode) {x : Rat} (hx0 : 0 < x)
    (hxMax : x ≤ maxFinite f * maxFinite f) (r : Bits f) :
    SqrtRoundsMode f rm x r ↔ r = sqrtRoundsModeEval f rm x := by
  obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, _, _, hIn⟩ := bracketSqrt_full_spec f x
  have hLoMax : kLo ≤ maxFinMag f := Nat.le_trans hLoHi hHiMax
  obtain ⟨hLoSq, hHiSq, hCases⟩ := hIn hx0 hxMax
  have hloV : (bracketSqrt f false x).1.val = .fin false (magVal f kLo) := by rw [hlo, magBits_val false hLoMax]; simp
  have hhiV : (bracketSqrt f false x).2.val = .fin false (magVal f kHi) := by rw [hhi, magBits_val false hHiMax]; simp
  have hloR : (bracketSqrt f false x).1.toRat? = some (magVal f kLo) := by rw [hlo, magBits_toRat? false hLoMax]; simp
  have hhiR : (bracketSqrt f false x).2.toRat? = some (magVal f kHi) := by rw [hhi, magBits_toRat? false hHiMax]; simp
  have hLoNN : 0 ≤ magVal f kLo := magVal_nonneg f kLo
  have hHiNN : 0 ≤ magVal f kHi := magVal_nonneg f kHi
  have hSound : SqrtRoundsMode f rm x (sqrtRoundsModeEval f rm x) := by
    unfold sqrtRoundsModeEval
    rcases hCases with ⟨rfl, hExact⟩ | ⟨rfl, hLoLt, hLtHi⟩
    · have hEqB : (bracketSqrt f false x).1 == (bracketSqrt f false x).2 := by rw [beq_iff_eq, hlo, hhi]
      simp only [hEqB, ↓reduceIte]; unfold SqrtRoundsMode; rw [hloV]; refine ⟨hLoNN, ?_⟩
      have hExactNear : ∀ yv : Rat, 0 ≤ yv →
          (yv < magVal f kLo → (magVal f kLo + yv) * (magVal f kLo + yv) < 4 * x) ∧
          (magVal f kLo < yv → 4 * x < (magVal f kLo + yv) * (magVal f kLo + yv)) := fun yv hy0 =>
        ⟨fun hlt => by have := rat_sq_strictMono (by grind) (by grind : magVal f kLo + yv < 2 * magVal f kLo); grind,
         fun hgt => by have := rat_sq_strictMono (by grind) (by grind : 2 * magVal f kLo < magVal f kLo + yv); grind⟩
      cases rm
      · intro _ yv _ hy0; have ⟨h1, h2⟩ := hExactNear yv hy0
        exact ⟨fun h => ⟨by grind [h1 h], by grind [h1 h]⟩, fun h => ⟨by grind [h2 h], by grind [h2 h]⟩⟩
      · intro _ yv _ hy0; have ⟨h1, h2⟩ := hExactNear yv hy0
        exact ⟨fun h => by grind [h1 h], fun h => ⟨by grind [h2 h], by grind [h2 h]⟩⟩
      · exact ⟨by grind, fun y _ hy0 hsq => by by_cases hlt : y < magVal f kLo; have := rat_sq_strictMono hy0 hlt; grind; grind⟩
      · exact ⟨by grind, fun y _ hy0 hsq => by by_cases hlt : magVal f kLo < y; have := rat_sq_strictMono hLoNN hlt; grind; grind⟩
      · exact ⟨by grind, fun y _ hy0 hsq => by by_cases hlt : magVal f kLo < y; have := rat_sq_strictMono hLoNN hlt; grind; grind⟩
      · exact ⟨(brackets_sqrt_representable_iff f x hloV).mpr (Or.inl rfl), fun hne => absurd hExact hne⟩
    · have hLoLtHi : magVal f kLo < magVal f (kLo + 1) := magVal_strictMono (Nat.lt_succ_self kLo)
      have hNeB : ((bracketSqrt f false x).1 == (bracketSqrt f false x).2) = false := by
        rw [beq_eq_false_iff_ne]; intro hEq; have hv := congrArg Bits.val hEq; rw [hloV, hhiV, Val.fin.injEq] at hv; grind
      simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
      have hLoGetD : (bracketSqrt f false x).1.toRat?.getD 0 = magVal f kLo := by simp [hloR]
      have hHiGetD : (bracketSqrt f false x).2.toRat?.getD 0 = magVal f (kLo + 1) := by simp [hhiR]
      have hPar : (bracketSqrt f false x).1.mant.toNat % 2 + (bracketSqrt f false x).2.mant.toNat % 2 = 1 := by
        rw [hlo, hhi]; exact magBits_parity_succ false hHiMax
      have hGap : ∀ y : Rat, Representable f y → 0 ≤ y → y ≤ magVal f kLo ∨ magVal f (kLo + 1) ≤ y := by
        rintro y ⟨a, ha⟩ hy0; obtain ⟨ka, _, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
        have hya : y = magVal f ka := by have := magVal_nonneg f ka; cases hsa : a.sign <;> simp [hsa] at hqa <;> grind
        rw [hya]; by_cases hle : ka ≤ kLo
        · exact Or.inl (magVal_mono hle)
        · exact Or.inr (magVal_mono (by omega : kLo + 1 ≤ ka))
      have hLoBound : ∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → 0 ≤ yv →
          (yv < magVal f kLo → (magVal f kLo + yv) * (magVal f kLo + yv) < 4 * x) ∧
          (magVal f kLo < yv → (magVal f kLo + magVal f (kLo + 1)) * (magVal f kLo + magVal f (kLo + 1)) ≤
            (magVal f kLo + yv) * (magVal f kLo + yv)) := fun y yv hy hy0 =>
        ⟨fun hlt => by have := rat_sq_strictMono (by grind) (by grind : magVal f kLo + yv < 2 * magVal f kLo); grind,
         fun hgt => by have hge : magVal f (kLo + 1) ≤ yv := by rcases hGap yv ⟨y, hy⟩ hy0 with h | h <;> grind
                       exact rat_sq_mono (by grind) (by grind)⟩
      have hHiBound : ∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → 0 ≤ yv →
          (yv < magVal f (kLo + 1) → (magVal f (kLo + 1) + yv) * (magVal f (kLo + 1) + yv) ≤
            (magVal f kLo + magVal f (kLo + 1)) * (magVal f kLo + magVal f (kLo + 1))) ∧
          (magVal f (kLo + 1) < yv → 4 * x < (magVal f (kLo + 1) + yv) * (magVal f (kLo + 1) + yv)) := fun y yv hy hy0 =>
        ⟨fun hlt => by have hle : yv ≤ magVal f kLo := by rcases hGap yv ⟨y, hy⟩ hy0 with h | h <;> grind
                       exact rat_sq_mono (by grind) (by grind),
         fun hgt => by have := rat_sq_strictMono (by grind) (by grind : 2 * magVal f (kLo + 1) < magVal f (kLo + 1) + yv); grind⟩
      rw [hLoGetD, hHiGetD]
      cases rm
      · dsimp only
        by_cases h1 : 4 * x < (magVal f kLo + magVal f (kLo + 1)) * (magVal f kLo + magVal f (kLo + 1))
        · simp only [h1, ↓reduceIte]; unfold SqrtRoundsMode; rw [hloV]
          exact ⟨hLoNN, fun y yv hy hy0 => have ⟨a, b⟩ := hLoBound y yv hy hy0;
            ⟨fun h => ⟨by grind [a h], by grind [a h]⟩, fun h => ⟨by grind [b h], by grind [b h]⟩⟩⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (magVal f kLo + magVal f (kLo + 1)) * (magVal f kLo + magVal f (kLo + 1)) < 4 * x
          · simp only [h2, ↓reduceIte]; unfold SqrtRoundsMode; rw [hhiV]
            exact ⟨hHiNN, fun y yv hy hy0 => have ⟨a, b⟩ := hHiBound y yv hy hy0;
              ⟨fun h => ⟨by grind [a h], by grind [a h]⟩, fun h => ⟨by grind [b h], by grind [b h]⟩⟩⟩
          · simp only [h2, ↓reduceIte]
            by_cases heven : (bracketSqrt f false x).1.mant.toNat % 2 == 0
            · simp only [heven, ↓reduceIte]; unfold SqrtRoundsMode; rw [hloV]
              exact ⟨hLoNN, fun y yv hy hy0 => have ⟨a, b⟩ := hLoBound y yv hy hy0;
                ⟨fun h => ⟨by grind [a h], fun _ => beq_iff_eq.mp heven⟩,
                 fun h => ⟨by grind [b h], fun _ => beq_iff_eq.mp heven⟩⟩⟩
            · simp only [heven, Bool.false_eq_true, ↓reduceIte]; unfold SqrtRoundsMode; rw [hhiV]
              have hhiEven : (bracketSqrt f false x).2.mant.toNat % 2 = 0 := by
                have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heven); omega
              exact ⟨hHiNN, fun y yv hy hy0 => have ⟨a, b⟩ := hHiBound y yv hy hy0;
                ⟨fun h => ⟨by grind [a h], fun _ => hhiEven⟩, fun h => ⟨by grind [b h], fun _ => hhiEven⟩⟩⟩
      · dsimp only
        by_cases h1 : 4 * x < (magVal f kLo + magVal f (kLo + 1)) * (magVal f kLo + magVal f (kLo + 1))
        · simp only [h1, ↓reduceIte]; unfold SqrtRoundsMode; rw [hloV]
          exact ⟨hLoNN, fun y yv hy hy0 => have ⟨a, b⟩ := hLoBound y yv hy hy0;
            ⟨fun h => by grind [a h], fun h => ⟨by grind [b h], by grind [b h]⟩⟩⟩
        · simp only [h1, ↓reduceIte]; unfold SqrtRoundsMode; rw [hhiV]
          exact ⟨hHiNN, fun y yv hy hy0 => have ⟨a, b⟩ := hHiBound y yv hy hy0;
            ⟨fun h => by grind [a h], fun h => ⟨by grind [b h], by grind [b h]⟩⟩⟩
      · unfold SqrtRoundsMode; rw [hhiV]
        exact ⟨hHiNN, hHiSq, fun y hy hy0 hsq => by rcases hGap y hy hy0 with hle | hge; have := rat_sq_mono hy0 hle; grind; exact hge⟩
      · unfold SqrtRoundsMode; rw [hloV]
        exact ⟨hLoNN, hLoSq, fun y hy hy0 hsq => by rcases hGap y hy hy0 with hle | hge; exact hle; have := rat_sq_mono hHiNN hge; grind⟩
      · unfold SqrtRoundsMode; rw [hloV]
        exact ⟨hLoNN, hLoSq, fun y hy hy0 hsq => by rcases hGap y hy hy0 with hle | hge; exact hle; have := rat_sq_mono hHiNN hge; grind⟩
      · dsimp only
        by_cases hodd : (bracketSqrt f false x).1.mant.toNat % 2 == 1
        · simp only [hodd, ↓reduceIte]; unfold SqrtRoundsMode; rw [hloV]
          exact ⟨hLoNN, (brackets_sqrt_representable_iff f x hloV).mpr (Or.inl rfl), fun _ => beq_iff_eq.mp hodd⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]; unfold SqrtRoundsMode; rw [hhiV]
          have hhiOdd : (bracketSqrt f false x).2.mant.toNat % 2 = 1 := by
            have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hodd); omega
          exact ⟨hHiNN, (brackets_sqrt_representable_iff f x hhiV).mpr (Or.inr rfl), fun _ => hhiOdd⟩
  refine ⟨fun hr => ?_, fun h => h ▸ hSound⟩
  let e := sqrtRoundsModeEval f rm x
  have he : SqrtRoundsMode f rm x e := hSound
  unfold SqrtRoundsMode at hr he
  cases hrv : r.val with
  | nan | inf _ => rw [hrv] at hr; exact False.elim hr
  | fin sr rv =>
    cases sr with
    | true => rw [hrv] at hr; exact False.elim hr
    | false =>
      rw [hrv] at hr
      cases hev : e.val with
      | nan | inf _ => rw [hev] at he; exact False.elim he
      | fin se ev =>
        cases se with
        | true => rw [hev] at he; exact False.elim he
        | false =>
          rw [hev] at he
          have hrRat : r.toRat? = some rv := by simp [Bits.toRat?, hrv]
          have heRat : e.toRat? = some ev := by simp [Bits.toRat?, hev]
          have hrvEqEv : rv = ev := by
            cases rm
            · have hRneNoLt : ∀ (a b : Bits f) (av bv : Rat), a.val = .fin false av → b.val = .fin false bv →
                  0 ≤ av → 0 ≤ bv →
                  (∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → 0 ≤ yv →
                    (yv < av → (av + yv) * (av + yv) ≤ 4 * x ∧ ((av + yv) * (av + yv) = 4 * x → a.mant.toNat % 2 = 0)) ∧
                    (av < yv → 4 * x ≤ (av + yv) * (av + yv) ∧ ((av + yv) * (av + yv) = 4 * x → a.mant.toNat % 2 = 0))) →
                  (∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → 0 ≤ yv →
                    (yv < bv → (bv + yv) * (bv + yv) ≤ 4 * x ∧ ((bv + yv) * (bv + yv) = 4 * x → b.mant.toNat % 2 = 0)) ∧
                    (bv < yv → 4 * x ≤ (bv + yv) * (bv + yv) ∧ ((bv + yv) * (bv + yv) = 4 * x → b.mant.toNat % 2 = 0))) →
                  av < bv → False := by
                intro a b av bv hav hbv ha0 hb0 ha hb hlt
                have haRat : a.toRat? = some av := by simp [Bits.toRat?, hav]
                have hbRat : b.toRat? = some bv := by simp [Bits.toRat?, hbv]
                have h1 := (ha b bv hbRat hb0).2 hlt
                have h2 := (hb a av haRat ha0).1 hlt
                have heqSq : (av + bv) * (av + bv) = 4 * x := by grind
                have haEven : a.mant.toNat % 2 = 0 := h1.2 heqSq
                have hbEven : b.mant.toNat % 2 = 0 := h2.2 (by grind)
                rcases hCases with ⟨rfl, hExact⟩ | ⟨rfl, hLoLt, hLtHi⟩
                · have hEqLo : ∀ (v : Rat), 0 ≤ v →
                      ((magVal f kLo < v → (v + magVal f kLo) * (v + magVal f kLo) ≤ 4 * x) ∧
                       (v < magVal f kLo → 4 * x ≤ (v + magVal f kLo) * (v + magVal f kLo))) →
                      v = magVal f kLo := fun v hv0 hopt => by
                    by_cases h1 : v < magVal f kLo
                    · have := hopt.2 h1; have := rat_sq_strictMono (by grind) (by grind : v + magVal f kLo < 2 * magVal f kLo); grind
                    · by_cases h2 : magVal f kLo < v
                      · have := hopt.1 h2; have := rat_sq_strictMono (by grind) (by grind : 2 * magVal f kLo < v + magVal f kLo); grind
                      · grind
                  have := hEqLo av ha0 ⟨fun h => (ha _ _ hloR hLoNN).1 h |>.1, fun h => (ha _ _ hloR hLoNN).2 h |>.1⟩
                  have := hEqLo bv hb0 ⟨fun h => (hb _ _ hloR hLoNN).1 h |>.1, fun h => (hb _ _ hloR hLoNN).2 h |>.1⟩
                  grind
                · have hPar : (bracketSqrt f false x).1.mant.toNat % 2 + (bracketSqrt f false x).2.mant.toNat % 2 = 1 := by
                    rw [hlo, hhi]; exact magBits_parity_succ false hHiMax
                  have hInBr : ∀ (c : Bits f) (cv : Rat), c.val = .fin false cv →
                      (∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → 0 ≤ yv →
                        (yv < cv → (cv + yv) * (cv + yv) ≤ 4 * x) ∧ (cv < yv → 4 * x ≤ (cv + yv) * (cv + yv))) →
                      c = (bracketSqrt f false x).1 ∨ c = (bracketSqrt f false x).2 := by
                    intro c cv hcv hopt
                    obtain ⟨kc, _, hceq, hqc⟩ := magBits_of_fin hcv
                    simp at hqc; have hcvNN : 0 ≤ cv := hqc ▸ magVal_nonneg f kc
                    have hGeLo : magVal f kLo ≤ cv := by
                      by_cases h1 : cv < magVal f kLo
                      · have := (hopt _ _ hloR hLoNN).2 h1; have := rat_sq_strictMono (by grind) (by grind : cv + magVal f kLo < 2 * magVal f kLo); grind
                      · grind
                    have hLeHi : cv ≤ magVal f (kLo + 1) := by
                      by_cases h1 : magVal f (kLo + 1) < cv
                      · have := (hopt _ _ hhiR hHiNN).1 h1; have := rat_sq_strictMono (by grind) (by grind : 2 * magVal f (kLo + 1) < cv + magVal f (kLo + 1)); grind
                      · grind
                    rw [hqc] at hGeLo hLeHi
                    have hk1 : kLo ≤ kc := by by_cases h : kc < kLo; have := magVal_strictMono (f := f) h; grind; omega
                    have hk2 : kc ≤ kLo + 1 := by by_cases h : kLo + 1 < kc; have := magVal_strictMono (f := f) h; grind; omega
                    rcases (by omega : kc = kLo ∨ kc = kLo + 1) with rfl | rfl
                    · exact Or.inl (hceq.trans hlo.symm)
                    · exact Or.inr (hceq.trans hhi.symm)
                  have haBr := hInBr a av hav fun y yv hy hy0 => ⟨fun h => (ha y yv hy hy0).1 h |>.1, fun h => (ha y yv hy hy0).2 h |>.1⟩
                  have hbBr := hInBr b bv hbv fun y yv hy hy0 => ⟨fun h => (hb y yv hy hy0).1 h |>.1, fun h => (hb y yv hy hy0).2 h |>.1⟩
                  rcases haBr with rfl | rfl <;> rcases hbBr with rfl | rfl
                  · rw [hloV, Val.fin.injEq] at hav hbv; grind
                  · omega
                  · omega
                  · rw [hhiV, Val.fin.injEq] at hav hbv; grind
              by_cases hlt : rv < ev
              · exact False.elim (hRneNoLt r e rv ev hrv hev hr.1 he.1 hr.2 he.2 hlt)
              · by_cases hgt : ev < rv
                · exact False.elim (hRneNoLt e r ev rv hev hrv he.1 hr.1 he.2 hr.2 hgt)
                · grind
            · by_cases hlt : rv < ev
              · have := (hr.2 e ev heRat he.1).2 hlt; have := (he.2 r rv hrRat hr.1).1 hlt; grind
              · by_cases hgt : ev < rv
                · have := (hr.2 e ev heRat he.1).1 hgt; have := (he.2 r rv hrRat hr.1).2 hgt; grind
                · grind
            · have := hr.2.2 ev ⟨e, heRat⟩ he.1 he.2.1; have := he.2.2 rv ⟨r, hrRat⟩ hr.1 hr.2.1; grind
            · have := hr.2.2 ev ⟨e, heRat⟩ he.1 he.2.1; have := he.2.2 rv ⟨r, hrRat⟩ hr.1 hr.2.1; grind
            · have := hr.2.2 ev ⟨e, heRat⟩ he.1 he.2.1; have := he.2.2 rv ⟨r, hrRat⟩ hr.1 hr.2.1; grind
            · have hrBr := (brackets_sqrt_representable_iff f x hrv).mp hr.2.1
              have heBr := (brackets_sqrt_representable_iff f x hev).mp he.2.1
              rcases hCases with ⟨rfl, _⟩ | ⟨rfl, hLoLt, hLtHi⟩
              · have hEqB : (bracketSqrt f false x).1 = (bracketSqrt f false x).2 := hlo.trans hhi.symm
                rw [hEqB] at hrBr heBr
                have h1 : r = (bracketSqrt f false x).2 := hrBr.elim id id
                have h2 : e = (bracketSqrt f false x).2 := heBr.elim id id
                rw [h1] at hrv; rw [h2] at hev; rw [hrv, Val.fin.injEq] at hev; exact hev.2
              · have hPar : (bracketSqrt f false x).1.mant.toNat % 2 + (bracketSqrt f false x).2.mant.toNat % 2 = 1 := by
                  rw [hlo, hhi]; exact magBits_parity_succ false hHiMax
                have hrNe : rv * rv ≠ x := by
                  rcases hrBr with rfl | rfl
                  · rw [hloV, Val.fin.injEq] at hrv; grind
                  · rw [hhiV, Val.fin.injEq] at hrv; grind
                have heNe : ev * ev ≠ x := by
                  rcases heBr with h | h
                  · rw [h, hloV, Val.fin.injEq] at hev; grind
                  · rw [h, hhiV, Val.fin.injEq] at hev; grind
                have hrOdd := hr.2.2 hrNe; have heOdd := he.2.2 heNe
                rcases hrBr with rfl | rfl <;> rcases heBr with heq | heq
                · rw [heq, hloV, Val.fin.injEq] at hev; rw [hloV, Val.fin.injEq] at hrv; grind
                · rw [heq] at heOdd; omega
                · rw [heq] at heOdd; omega
                · rw [heq, hhiV, Val.fin.injEq] at hev; rw [hhiV, Val.fin.injEq] at hrv; grind
          exact bits_val_inj_nonNaN (by rw [hrv, hev, hrvEqEv]) (by rw [hrv]; simp)

def roundsWithFlushEval (f : Format) (rm : Mode) (flushOut tininessBefore : Bool)
    (q : Rat) (zs : Option Bool) : Bits f :=
  if flushOut && (if tininessBefore then isTinyBefore f q else isTinyAfter f rm q) then
    Bits.zero f (decide (q < 0))
  else roundsModeEval f rm q zs

def sqrtRoundsWithFlushEval (f : Format) (rm : Mode) (flushOut tininessBefore : Bool) (x : Rat) : Bits f :=
  if flushOut && (if tininessBefore then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x) then
    Bits.zero f false
  else sqrtRoundsModeEval f rm x

theorem roundsWithFlush_iff_eq (f : Format) (rm : Mode) (flushOut tininessBefore : Bool)
    (q : Rat) (zs : Option Bool) (r : Bits f) :
    RoundsWithFlush f rm flushOut tininessBefore q zs r ↔
      r = roundsWithFlushEval f rm flushOut tininessBefore q zs := by
  unfold RoundsWithFlush roundsWithFlushEval
  by_cases h : (flushOut && (if tininessBefore then isTinyBefore f q else isTinyAfter f rm q)) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact roundsMode_iff_eq f rm q zs r

theorem sqrtRoundsWithFlush_iff_eq (f : Format) (rm : Mode) (flushOut tininessBefore : Bool)
    {x : Rat} (hx0 : 0 < x) (hxMax : x ≤ maxFinite f * maxFinite f) (r : Bits f) :
    SqrtRoundsWithFlush f rm flushOut tininessBefore x r ↔
      r = sqrtRoundsWithFlushEval f rm flushOut tininessBefore x := by
  unfold SqrtRoundsWithFlush sqrtRoundsWithFlushEval
  by_cases h : (flushOut && (if tininessBefore then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x)) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact sqrtRoundsMode_iff_eq f rm hx0 hxMax r

def realizeModeEval (f : Format) (rm : Mode) (flushOut tininessBefore : Bool) (defNaN : Bits f) :
    Ideal → Bits f
  | .nan => defNaN
  | .inf s => Bits.inf f s
  | .fin q zs => roundsWithFlushEval f rm flushOut tininessBefore q zs
  | .sqrt x => sqrtRoundsWithFlushEval f rm flushOut tininessBefore x

theorem realizeMode_wp_iff (f : Format) (rm : Mode) (flushOut tininessBefore : Bool)
    (defNaN : Bits f) (idl : Ideal)
    (hSqrt : ∀ x, idl = .sqrt x → 0 < x ∧ x ≤ maxFinite f * maxFinite f)
    (Q : Bits f → Prop) :
    realizeMode f rm flushOut tininessBefore defNaN idl Q ↔
      Q (realizeModeEval f rm flushOut tininessBefore defNaN idl) := by
  cases idl with
  | nan | inf _ => exact Iff.rfl
  | fin q zs =>
    exact ⟨fun h => h _ ((roundsWithFlush_iff_eq f rm flushOut tininessBefore q zs _).mpr rfl),
           fun h r hr => (roundsWithFlush_iff_eq f rm flushOut tininessBefore q zs r).mp hr ▸ h⟩
  | sqrt x =>
    obtain ⟨hx0, hxMax⟩ := hSqrt x rfl
    exact ⟨fun h => h _ ((sqrtRoundsWithFlush_iff_eq f rm flushOut tininessBefore hx0 hxMax _).mpr rfl),
           fun h r hr => (sqrtRoundsWithFlush_iff_eq f rm flushOut tininessBefore hx0 hxMax r).mp hr ▸ h⟩

def toIntCoreEval {f : Format} (rm : Mode) (signed : Bool) (w : Nat)
    (onInvalid : Bits f → BitVec w) (a : Bits f) : BitVec w :=
  match a.val with
  | .fin _ q => let t := intRoundModeEval rm q; if InRange signed w t then BitVec.ofInt w t else onInvalid a
  | _ => onInvalid a

theorem toIntCore_wp_iff {f : Format} (rm : Mode) (signed : Bool) (w : Nat)
    (onInvalid : Bits f → BitVec w) (a : Bits f) (Q : BitVec w → Prop) :
    toIntCore rm signed w onInvalid a Q ↔ Q (toIntCoreEval rm signed w onInvalid a) := by
  unfold toIntCore toIntCoreEval
  cases a.val with
  | nan | inf _ => exact Iff.rfl
  | fin _ q => exact ⟨fun h => h _ ((intRoundMode_iff_eq rm q _).mpr rfl),
                      fun h t ht => (intRoundMode_iff_eq rm q t).mp ht ▸ h⟩

theorem val_sqrt_bounds {f : Format} (a : Bits f) {x : Rat} (h : a.val.sqrt = .sqrt x) :
    0 < x ∧ x ≤ maxFinite f * maxFinite f := by
  cases hv : a.val with
  | nan => rw [hv] at h; cases h
  | inf s => cases s <;> (rw [hv] at h; cases h)
  | fin s q =>
    rw [hv] at h; unfold Val.sqrt at h
    by_cases hq0 : q = 0
    · simp [hq0] at h
    · by_cases hs : s = true
      · simp [hq0, hs] at h
      · simp [hq0, hs] at h; subst h
        obtain ⟨k, hk, _, hq⟩ := magBits_of_fin hv
        rw [Bool.eq_false_iff.mpr hs] at hq; simp only [Bool.false_eq_true, ↓reduceIte] at hq
        have hnn : 0 ≤ q := hq ▸ magVal_nonneg f k
        have hle : q ≤ maxFinite f := by rw [hq, ← magVal_maxFin f]; exact magVal_mono hk
        have h1 := one_lt_maxFinite f
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h1) (by grind : (0 : Rat) ≤ maxFinite f)
        grind

theorem val_add_ne_sqrt (v1 v2 : Val) (x : Rat) : v1.add v2 ≠ .sqrt x := by
  cases v1 <;> cases v2 <;> simp [Val.add] <;> split <;> simp
theorem val_exact_ne_sqrt (v : Val) (x : Rat) : Val.exact v ≠ .sqrt x := by cases v <;> simp [Val.exact]
theorem val_mul_ne_sqrt (v1 v2 : Val) (x : Rat) : Val.exact (v1.mul v2) ≠ .sqrt x := val_exact_ne_sqrt _ x
theorem val_div_ne_sqrt (v1 v2 : Val) (x : Rat) : Val.exact (v1.div v2) ≠ .sqrt x := val_exact_ne_sqrt _ x

/-! ## Section 5: First-Class Evaluators, Exact WP-Uniqueness, & `SpecEnum` for ALL 6 Arch Models -/

section ArchMacros
local macro "mk_enum " n:ident bs:bracketedBinder* " : " ty:term " | " wp:term " := " prf:term : command =>
  `(def $n $bs* : SpecEnum $ty $wp := SpecEnum.ofUnique _ $prf)
local macro "mk_enum2 " n:ident " : " wp:term " := " prf:term : command =>
  `(def $n {f : Format} (a b : Bits f) : SpecEnum (Bits f) ($wp a b) := SpecEnum.ofUnique _ ($prf a b))
local macro "mk_cenum2 " n:ident c:term " : " wp:term " := " prf:term : command =>
  `(def $n {f : Format} (cfg : $c) (a b : Bits f) : SpecEnum (Bits f) ($wp cfg a b) := SpecEnum.ofUnique _ ($prf cfg a b))
local macro "mk_rfl_wp " n:ident bs:bracketedBinder* " : " wp:term " | " ev:term " | " ty:term : command =>
  `(theorem $n $bs* (Q : $ty → Prop) : $wp Q ↔ Q $ev := Iff.rfl)

namespace X64Eval
open X64ParamFloat (Cfg defaultNaN propagateNaN intIndefinite)

def realize (f : Format) (cfg : Cfg) (idl : Ideal) : Bits f :=
  realizeModeEval f cfg.rm cfg.ftz false (defaultNaN f) idl

def withNaN {f : Format} (ops : List (Bits f)) (k : Bits f) : Bits f :=
  match propagateNaN ops with | some n => n | none => k

local macro "mk_bin " n:ident " := " e:term : command =>
  `(def $n {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f :=
      let a := a.flush cfg.daz; let b := b.flush cfg.daz; withNaN [a, b] (realize f cfg ($e a b)))
mk_bin add := fun a b => a.val.add b.val
mk_bin sub := fun a b => a.val.add b.neg.val
mk_bin mul := fun a b => a.val.mul b.val
mk_bin div := fun a b => a.val.div b.val

def sqrt {f : Format} (cfg : Cfg) (a : Bits f) : Bits f :=
  let a := a.flush cfg.daz; withNaN [a] (realize f cfg a.val.sqrt)
def fma {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f :=
  let x := x.flush cfg.daz; let y := y.flush cfg.daz; let z := z.flush cfg.daz
  withNaN [x, y, z] (realize f cfg ((x.val.mul y.val).add z.val))

abbrev fmadd132 {f : Format} (cfg : Cfg) (a b c : Bits f) : Bits f := fma cfg a c b
abbrev fmadd213 {f : Format} (cfg : Cfg) (a b c : Bits f) : Bits f := fma cfg b a c
abbrev fmadd231 {f : Format} (cfg : Cfg) (a b c : Bits f) : Bits f := fma cfg b c a

def convertWith {src dst : Format} (cfg : Cfg) (flushIn flushOut : Bool) (a : Bits src) : Bits dst :=
  let a := a.flush flushIn
  if a.isNaN then ArchFloatCore.Bits.convertNaN src dst a
  else realizeModeEval dst cfg.rm flushOut false (defaultNaN dst) a.val
abbrev convert {src dst : Format} (cfg : Cfg) (a : Bits src) : Bits dst := convertWith cfg cfg.daz cfg.ftz a
abbrev neg {f : Format} (a : Bits f) : Bits f := a.neg
abbrev abs {f : Format} (a : Bits f) : Bits f := a.abs
abbrev copysign {f : Format} (x y : Bits f) : Bits f := x.copysign y
def ofRat {f : Format} (cfg : Cfg) (q : Rat) : Bits f := realize f cfg (.fin q (some false))
abbrev ofInt {f : Format} (cfg : Cfg) (n : Int) : Bits f := ofRat cfg n

def minMax {f : Format} (cfg : Cfg) (max : Bool) (a b : Bits f) : Bits f :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz
  if a.val.cmp b.val == some (if max then .gt else .lt) then a else b
abbrev min {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := minMax cfg false a b
abbrev max {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := minMax cfg true a b
def compare {f : Format} (cfg : Cfg) (a b : Bits f) : Option Ordering :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz; a.val.cmp b.val
def cmpPred {f : Format} (cfg : Cfg) (p : CmpPred) (a b : Bits f) : Bool := p.holds (compare cfg a b)
def toInt {f : Format} (cfg : Cfg) (w : Nat) (a : Bits f) : BitVec w :=
  toIntCoreEval cfg.rm true w (fun _ => intIndefinite w) (a.flush cfg.daz)
def toIntTrunc {f : Format} (cfg : Cfg) (w : Nat) (a : Bits f) : BitVec w :=
  toIntCoreEval .rtz true w (fun _ => intIndefinite w) (a.flush cfg.daz)

theorem realize_wp_iff (f : Format) (cfg : Cfg) (idl : Ideal)
    (hSqrt : ∀ x, idl = .sqrt x → 0 < x ∧ x ≤ maxFinite f * maxFinite f) (Q : Bits f → Prop) :
    X64ParamFloat.realize f cfg idl Q ↔ Q (realize f cfg idl) :=
  realizeMode_wp_iff f cfg.rm cfg.ftz false (defaultNaN f) idl hSqrt Q

theorem withNaN_wp_iff {f : Format} (ops : List (Bits f)) {k : WP (Bits f)} {v : Bits f}
    (hk : ∀ Q, k Q ↔ Q v) (Q : Bits f → Prop) :
    X64ParamFloat.withNaN ops k Q ↔ Q (withNaN ops v) := by
  unfold X64ParamFloat.withNaN withNaN; cases propagateNaN ops <;> first | exact hk Q | exact Iff.rfl

local macro "mk_bin_wp " n:ident p:ident e:ident h:ident : command =>
  `(theorem $n {f : Format} (cfg : Cfg) (a b : Bits f) (Q : Bits f → Prop) :
      $p cfg a b Q ↔ Q ($e cfg a b) :=
    withNaN_wp_iff _ (realize_wp_iff f cfg _ (fun _ h => absurd h ($h _ _ _))) Q)
mk_bin_wp add_wp_iff X64ParamFloat.add add val_add_ne_sqrt
mk_bin_wp sub_wp_iff X64ParamFloat.sub sub val_add_ne_sqrt
mk_bin_wp mul_wp_iff X64ParamFloat.mul mul val_mul_ne_sqrt
mk_bin_wp div_wp_iff X64ParamFloat.div div val_div_ne_sqrt

theorem sqrt_wp_iff {f : Format} (cfg : Cfg) (a : Bits f) (Q : Bits f → Prop) :
    X64ParamFloat.sqrt cfg a Q ↔ Q (sqrt cfg a) :=
  withNaN_wp_iff _ (realize_wp_iff f cfg _ (fun _ h => val_sqrt_bounds _ h)) Q
theorem fma_wp_iff {f : Format} (cfg : Cfg) (x y z : Bits f) (Q : Bits f → Prop) :
    X64ParamFloat.fma cfg x y z Q ↔ Q (fma cfg x y z) :=
  withNaN_wp_iff _ (realize_wp_iff f cfg _ (fun _ h => absurd h (val_add_ne_sqrt _ _ _))) Q

theorem convertWith_wp_iff {src dst : Format} (cfg : Cfg) (flushIn flushOut : Bool)
    (a : Bits src) (Q : Bits dst → Prop) :
    X64ParamFloat.convertWith cfg flushIn flushOut a Q ↔ Q (convertWith cfg flushIn flushOut a) := by
  unfold X64ParamFloat.convertWith convertWith; dsimp only; split
  · exact Iff.rfl
  · exact realizeMode_wp_iff dst cfg.rm flushOut false (defaultNaN dst) _ (fun _ h => absurd h (val_exact_ne_sqrt _ _)) Q

theorem convert_wp_iff {src dst : Format} (cfg : Cfg) (a : Bits src) (Q : Bits dst → Prop) :
    X64ParamFloat.convert cfg a Q ↔ Q (convert cfg a) := convertWith_wp_iff cfg cfg.daz cfg.ftz a Q
theorem ofRat_wp_iff {f : Format} (cfg : Cfg) (q : Rat) (Q : Bits f → Prop) :
    X64ParamFloat.ofRat cfg q Q ↔ Q (ofRat cfg q) := realize_wp_iff f cfg _ (fun _ h => by cases h) Q
mk_rfl_wp minMax_wp_iff {f : Format} (cfg : Cfg) (max : Bool) (a b : Bits f) :
  X64ParamFloat.minMax cfg max a b | (minMax cfg max a b) | Bits f
mk_rfl_wp compare_wp_iff {f : Format} (cfg : Cfg) (a b : Bits f) :
  X64ParamFloat.compare cfg a b | (compare cfg a b) | Option Ordering
mk_rfl_wp cmpPred_wp_iff {f : Format} (cfg : Cfg) (p : CmpPred) (a b : Bits f) :
  X64ParamFloat.cmpPred cfg p a b | (cmpPred cfg p a b) | Bool
theorem toInt_wp_iff {f : Format} (cfg : Cfg) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    X64ParamFloat.toInt cfg w a Q ↔ Q (toInt cfg w a) := toIntCore_wp_iff cfg.rm true w _ _ Q
theorem toIntTrunc_wp_iff {f : Format} (cfg : Cfg) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    X64ParamFloat.toIntTrunc cfg w a Q ↔ Q (toIntTrunc cfg w a) := toIntCore_wp_iff .rtz true w _ _ Q

theorem default_realize_eq (f : Format) (idl : Ideal) (Q : Bits f → Prop) :
    X64DefaultFloat.realize f idl Q ↔ X64ParamFloat.realize f .default idl Q := by
  cases idl <;> simp [X64DefaultFloat.realize, X64ParamFloat.realize, realizeMode, RoundsWithFlush, SqrtRoundsWithFlush]

private theorem default_withNaN_eq {f : Format} (ops : List (Bits f)) (idl : Ideal) (Q : Bits f → Prop) :
    X64DefaultFloat.withNaN ops (X64DefaultFloat.realize f idl) Q ↔
      X64ParamFloat.withNaN ops (X64ParamFloat.realize f .default idl) Q := by
  unfold X64DefaultFloat.withNaN X64ParamFloat.withNaN X64DefaultFloat.propagateNaN propagateNaN
  cases ops.find? Bits.isNaN <;> first | exact default_realize_eq f idl Q | exact Iff.rfl

local macro "mk_def2 " n:ident d:ident p:ident e:ident w:ident : command =>
  `(theorem $n {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $d a b Q ↔ Q ($e .default a b) :=
      (by unfold $d $p; simp only [Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact default_withNaN_eq [a, b] _ Q :
        $d a b Q ↔ $p .default a b Q).trans ($w .default a b Q))
mk_def2 default_add_wp_iff X64DefaultFloat.add X64ParamFloat.add add add_wp_iff
mk_def2 default_sub_wp_iff X64DefaultFloat.sub X64ParamFloat.sub sub sub_wp_iff
mk_def2 default_mul_wp_iff X64DefaultFloat.mul X64ParamFloat.mul mul mul_wp_iff
mk_def2 default_div_wp_iff X64DefaultFloat.div X64ParamFloat.div div div_wp_iff
theorem default_sqrt_wp_iff {f : Format} (a : Bits f) (Q : Bits f → Prop) :
    X64DefaultFloat.sqrt a Q ↔ Q (sqrt .default a) :=
  (by unfold X64DefaultFloat.sqrt X64ParamFloat.sqrt; simp only [Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact default_withNaN_eq [a] _ Q :
    X64DefaultFloat.sqrt a Q ↔ X64ParamFloat.sqrt .default a Q).trans (sqrt_wp_iff .default a Q)
theorem default_fma_wp_iff {f : Format} (x y z : Bits f) (Q : Bits f → Prop) :
    X64DefaultFloat.fma x y z Q ↔ Q (fma .default x y z) :=
  (by unfold X64DefaultFloat.fma X64ParamFloat.fma; simp only [Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact default_withNaN_eq [x, y, z] _ Q :
    X64DefaultFloat.fma x y z Q ↔ X64ParamFloat.fma .default x y z Q).trans (fma_wp_iff .default x y z Q)

theorem default_convert_wp_iff {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) :
    X64DefaultFloat.convert a Q ↔ Q (convert .default a) :=
  (by unfold X64DefaultFloat.convert X64ParamFloat.convert X64ParamFloat.convertWith
      simp only [Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split <;> first | exact Iff.rfl | exact default_realize_eq dst _ Q :
    X64DefaultFloat.convert a Q ↔ X64ParamFloat.convert .default a Q).trans (convert_wp_iff .default a Q)
theorem default_ofRat_wp_iff {f : Format} (q : Rat) (Q : Bits f → Prop) :
    X64DefaultFloat.ofRat q Q ↔ Q (ofRat .default q) := (default_realize_eq f _ Q).trans (ofRat_wp_iff .default q Q)
theorem default_minMax_wp_iff {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    X64DefaultFloat.minMax max a b Q ↔ Q (minMax .default max a b) := by simp [X64DefaultFloat.minMax, minMax, Bits.flush]
theorem default_compare_wp_iff {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) :
    X64DefaultFloat.compare a b Q ↔ Q (compare .default a b) := by simp [X64DefaultFloat.compare, compare, Bits.flush]
theorem default_cmpPred_wp_iff {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) :
    X64DefaultFloat.cmpPred p a b Q ↔ Q (cmpPred .default p a b) := by simp [X64DefaultFloat.cmpPred, X64DefaultFloat.compare, cmpPred, compare, Bits.flush]
theorem default_toInt_wp_iff {f : Format} (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    X64DefaultFloat.toInt w a Q ↔ Q (toInt .default w a) := by
  simpa [X64DefaultFloat.toInt, X64ParamFloat.toInt, X64DefaultFloat.intIndefinite, intIndefinite, toInt, Bits.flush] using toInt_wp_iff .default w a Q
theorem default_toIntTrunc_wp_iff {f : Format} (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    X64DefaultFloat.toIntTrunc w a Q ↔ Q (toIntTrunc .default w a) := by
  simpa [X64DefaultFloat.toIntTrunc, X64ParamFloat.toIntTrunc, X64DefaultFloat.intIndefinite, intIndefinite, toIntTrunc, Bits.flush] using toIntTrunc_wp_iff .default w a Q

mk_cenum2 addEnum Cfg : X64ParamFloat.add := add_wp_iff
mk_cenum2 subEnum Cfg : X64ParamFloat.sub := sub_wp_iff
mk_cenum2 mulEnum Cfg : X64ParamFloat.mul := mul_wp_iff
mk_cenum2 divEnum Cfg : X64ParamFloat.div := div_wp_iff
mk_enum sqrtEnum {f : Format} (cfg : Cfg) (a : Bits f) : Bits f | X64ParamFloat.sqrt cfg a := sqrt_wp_iff cfg a
mk_enum fmaEnum {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f | X64ParamFloat.fma cfg x y z := fma_wp_iff cfg x y z
mk_enum convertEnum {src dst : Format} (cfg : Cfg) (a : Bits src) : Bits dst | X64ParamFloat.convert cfg a := convert_wp_iff cfg a
mk_enum ofRatEnum {f : Format} (cfg : Cfg) (q : Rat) : Bits f | X64ParamFloat.ofRat cfg q := ofRat_wp_iff cfg q
mk_enum toIntEnum {f : Format} (cfg : Cfg) (w : Nat) (a : Bits f) : BitVec w | X64ParamFloat.toInt cfg w a := toInt_wp_iff cfg w a
mk_enum2 defaultAddEnum : X64DefaultFloat.add := default_add_wp_iff
mk_enum defaultSqrtEnum {f : Format} (a : Bits f) : Bits f | X64DefaultFloat.sqrt a := default_sqrt_wp_iff a

end X64Eval

namespace AArch64Eval
open AArch64ParamFloat (Cfg flushes selectNaN defaultNaN convertNaN saturate)

def realize (f : Format) (cfg : Cfg) (idl : Ideal) : Bits f :=
  realizeModeEval f cfg.rm (flushes cfg f) true (defaultNaN f) idl

def withNaN {f : Format} (cfg : Cfg) (ops : List (Bits f)) (k : Bits f) : Bits f :=
  match selectNaN cfg.dn ops with | some n => n | none => k

local macro "mk_bin " n:ident " := " e:term : command =>
  `(def $n {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f :=
      let d := flushes cfg f; let a := a.flush d; let b := b.flush d
      withNaN cfg [a, b] (realize f cfg ($e a b)))
mk_bin fadd := fun a b => a.val.add b.val
mk_bin fsub := fun a b => a.val.add b.neg.val
mk_bin fmul := fun a b => a.val.mul b.val
def fnmul {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := (fmul cfg a b).neg
mk_bin fdiv := fun a b => a.val.div b.val

def fsqrt {f : Format} (cfg : Cfg) (a : Bits f) : Bits f :=
  let a := a.flush (flushes cfg f); withNaN cfg [a] (realize f cfg a.val.sqrt)

def fmadd {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f :=
  let d := flushes cfg f; let x := x.flush d; let y := y.flush d; let z := z.flush d
  let zeroInf := match x.val, y.val with
    | .fin _ qx, .inf _ => qx == 0 | .inf _, .fin _ qy => qy == 0 | _, _ => false
  match selectNaN cfg.dn [z, x, y] with
  | some n => if zeroInf && z.isQNaN && !x.isNaN && !y.isNaN then defaultNaN f else n
  | none => realize f cfg ((x.val.mul y.val).add z.val)

abbrev fmsub {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f := fmadd cfg x.neg y z
abbrev fnmadd {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f := fmadd cfg x.neg y z.neg
abbrev fnmsub {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f := fmadd cfg x y z.neg
abbrev fneg {f : Format} (a : Bits f) : Bits f := a.neg
abbrev fabs {f : Format} (a : Bits f) : Bits f := a.abs

def fcvt {src dst : Format} (cfg : Cfg) (a : Bits src) : Bits dst :=
  let cfg' := { cfg with fz16 := false }; let a := a.flush (flushes cfg' src)
  if a.isNaN then convertNaN cfg.dn src dst a else realize dst cfg' a.val
def bfcvt (cfg : Cfg) (a : F32) : BF16 :=
  let a := a.flush (flushes cfg Format.binary32)
  if a.isNaN then convertNaN cfg.dn Format.binary32 bfloat16 a else realize bfloat16 cfg a.val
def ofRat {f : Format} (cfg : Cfg) (q : Rat) : Bits f := realize f cfg (.fin q (some false))
abbrev ofInt {f : Format} (cfg : Cfg) (n : Int) : Bits f := ofRat cfg n

def minMax {f : Format} (cfg : Cfg) (max : Bool) (a b : Bits f) : Bits f :=
  let d := flushes cfg f; let a := a.flush d; let b := b.flush d
  withNaN cfg [a, b] <|
    let r := if a.val.cmp b.val == some (if max then .gt else .lt) then a else b
    match r.val with
    | .inf _ => r
    | .fin _ q => if q == 0 then Bits.zero f (if max then a.sign && b.sign else a.sign || b.sign) else r
    | .nan => defaultNaN f
abbrev fmin {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := minMax cfg false a b
abbrev fmax {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := minMax cfg true a b
def minMaxNum {f : Format} (cfg : Cfg) (max : Bool) (a b : Bits f) : Bits f :=
  minMax cfg max (if a.isQNaN && !b.isQNaN then Bits.inf f max else a)
    (if !a.isQNaN && b.isQNaN then Bits.inf f max else b)
abbrev fminnm {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := minMaxNum cfg false a b
abbrev fmaxnm {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := minMaxNum cfg true a b
def compare {f : Format} (cfg : Cfg) (a b : Bits f) : Option Ordering :=
  let d := flushes cfg f; (a.flush d).val.cmp (b.flush d).val
def cmpPred {f : Format} (cfg : Cfg) (p : CmpPred) (a b : Bits f) : Bool := p.holds (compare cfg a b)
def toFixed {f : Format} (cfg : Cfg) (irm : Mode) (signed : Bool) (w : Nat) (a : Bits f) : BitVec w :=
  toIntCoreEval irm signed w (saturate signed w) (a.flush (flushes cfg f))

local macro "mk_fcvt " n:ident m:term ", " s:term : command =>
  `(abbrev $n {f : Format} (cfg : Cfg) (w : Nat) (a : Bits f) : BitVec w := toFixed cfg $m $s w a)
mk_fcvt fcvtzs .rtz, true
mk_fcvt fcvtzu .rtz, false
mk_fcvt fcvtns .rne, true
mk_fcvt fcvtnu .rne, false
mk_fcvt fcvtas .rna, true
mk_fcvt fcvtau .rna, false
mk_fcvt fcvtms .rdn, true
mk_fcvt fcvtmu .rdn, false
mk_fcvt fcvtps .rup, true
mk_fcvt fcvtpu .rup, false

theorem realize_wp_iff (f : Format) (cfg : Cfg) (idl : Ideal)
    (hSqrt : ∀ x, idl = .sqrt x → 0 < x ∧ x ≤ maxFinite f * maxFinite f) (Q : Bits f → Prop) :
    AArch64ParamFloat.realize f cfg idl Q ↔ Q (realize f cfg idl) :=
  realizeMode_wp_iff f cfg.rm (flushes cfg f) true (defaultNaN f) idl hSqrt Q

theorem withNaN_wp_iff {f : Format} (cfg : Cfg) (ops : List (Bits f))
    {k : WP (Bits f)} {v : Bits f} (hk : ∀ Q, k Q ↔ Q v) (Q : Bits f → Prop) :
    AArch64ParamFloat.withNaN cfg ops k Q ↔ Q (withNaN cfg ops v) := by
  unfold AArch64ParamFloat.withNaN withNaN; cases selectNaN cfg.dn ops <;> first | exact hk Q | exact Iff.rfl

local macro "mk_bin_wp " n:ident p:ident e:ident h:ident : command =>
  `(theorem $n {f : Format} (cfg : Cfg) (a b : Bits f) (Q : Bits f → Prop) :
      $p cfg a b Q ↔ Q ($e cfg a b) :=
    withNaN_wp_iff cfg _ (realize_wp_iff f cfg _ (fun _ h => absurd h ($h _ _ _))) Q)
mk_bin_wp fadd_wp_iff AArch64ParamFloat.fadd fadd val_add_ne_sqrt
mk_bin_wp fsub_wp_iff AArch64ParamFloat.fsub fsub val_add_ne_sqrt
mk_bin_wp fmul_wp_iff AArch64ParamFloat.fmul fmul val_mul_ne_sqrt
theorem fnmul_wp_iff {f : Format} (cfg : Cfg) (a b : Bits f) (Q : Bits f → Prop) :
    AArch64ParamFloat.fnmul cfg a b Q ↔ Q (fnmul cfg a b) := fmul_wp_iff cfg a b (fun r => Q r.neg)
mk_bin_wp fdiv_wp_iff AArch64ParamFloat.fdiv fdiv val_div_ne_sqrt

theorem fsqrt_wp_iff {f : Format} (cfg : Cfg) (a : Bits f) (Q : Bits f → Prop) :
    AArch64ParamFloat.fsqrt cfg a Q ↔ Q (fsqrt cfg a) :=
  withNaN_wp_iff cfg _ (realize_wp_iff f cfg _ (fun _ h => val_sqrt_bounds _ h)) Q

theorem fmadd_wp_iff {f : Format} (cfg : Cfg) (x y z : Bits f) (Q : Bits f → Prop) :
    AArch64ParamFloat.fmadd cfg x y z Q ↔ Q (fmadd cfg x y z) := by
  unfold AArch64ParamFloat.fmadd fmadd; dsimp only
  cases selectNaN cfg.dn _ with
  | some _ => exact (fun (c : Bool) => by cases c <;> exact Iff.rfl : ∀ c : Bool, (if c = true then Q _ else Q _) ↔ Q (if c = true then _ else _)) _
  | none => exact realize_wp_iff f cfg _ (fun _ h => absurd h (val_add_ne_sqrt _ _ _)) Q

theorem fcvt_wp_iff {src dst : Format} (cfg : Cfg) (a : Bits src) (Q : Bits dst → Prop) :
    AArch64ParamFloat.fcvt cfg a Q ↔ Q (fcvt cfg a) := by
  unfold AArch64ParamFloat.fcvt fcvt; dsimp only; split
  · exact Iff.rfl
  · exact realize_wp_iff dst _ _ (fun _ h => absurd h (val_exact_ne_sqrt _ _)) Q

theorem bfcvt_wp_iff (cfg : Cfg) (a : F32) (Q : BF16 → Prop) :
    AArch64ParamFloat.bfcvt cfg a Q ↔ Q (bfcvt cfg a) := by
  unfold AArch64ParamFloat.bfcvt bfcvt; dsimp only; split
  · exact Iff.rfl
  · exact realize_wp_iff bfloat16 cfg _ (fun _ h => absurd h (val_exact_ne_sqrt _ _)) Q

theorem ofRat_wp_iff {f : Format} (cfg : Cfg) (q : Rat) (Q : Bits f → Prop) :
    AArch64ParamFloat.ofRat cfg q Q ↔ Q (ofRat cfg q) := realize_wp_iff f cfg _ (fun _ h => by cases h) Q

theorem minMax_wp_iff {f : Format} (cfg : Cfg) (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    AArch64ParamFloat.minMax cfg max a b Q ↔ Q (minMax cfg max a b) := by
  unfold AArch64ParamFloat.minMax minMax AArch64ParamFloat.withNaN withNaN; dsimp only
  cases selectNaN cfg.dn _ with
  | some _ => exact Iff.rfl
  | none =>
    cases (if (a.flush (flushes cfg f)).val.cmp (b.flush (flushes cfg f)).val ==
        some (if max then .gt else .lt) then a.flush (flushes cfg f) else b.flush (flushes cfg f)).val with
    | nan | inf _ => exact Iff.rfl
    | fin _ q => by_cases hq : (q == 0) = true <;> simp [hq]

theorem minMaxNum_wp_iff {f : Format} (cfg : Cfg) (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    AArch64ParamFloat.minMaxNum cfg max a b Q ↔ Q (minMaxNum cfg max a b) := minMax_wp_iff cfg max _ _ Q
mk_rfl_wp compare_wp_iff {f : Format} (cfg : Cfg) (a b : Bits f) :
  AArch64ParamFloat.compare cfg a b | (compare cfg a b) | Option Ordering
mk_rfl_wp cmpPred_wp_iff {f : Format} (cfg : Cfg) (p : CmpPred) (a b : Bits f) :
  AArch64ParamFloat.cmpPred cfg p a b | (cmpPred cfg p a b) | Bool
theorem toFixed_wp_iff {f : Format} (cfg : Cfg) (irm : Mode) (signed : Bool)
    (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    AArch64ParamFloat.toFixed cfg irm signed w a Q ↔ Q (toFixed cfg irm signed w a) :=
  toIntCore_wp_iff irm signed w _ _ Q

theorem default_flushes_false (f : Format) : flushes .default f = false := by unfold flushes; split <;> rfl
theorem default_selectNaN_eq {f : Format} (ops : List (Bits f)) :
    AArch64DefaultFloat.selectNaN ops = selectNaN false ops := by
  unfold AArch64DefaultFloat.selectNaN selectNaN AArch64ParamFloat.processNaN; cases ops.find? Bits.isSNaN <;> simp
theorem default_realize_eq (f : Format) (idl : Ideal) (Q : Bits f → Prop) :
    AArch64DefaultFloat.realize f idl Q ↔ AArch64ParamFloat.realize f .default idl Q := by
  cases idl <;> simp [AArch64DefaultFloat.realize, AArch64ParamFloat.realize, realizeMode,
    default_flushes_false, RoundsWithFlush, SqrtRoundsWithFlush]

private theorem default_withNaN_eq {f : Format} (ops : List (Bits f)) (idl : Ideal) (Q : Bits f → Prop) :
    AArch64DefaultFloat.withNaN ops (AArch64DefaultFloat.realize f idl) Q ↔
      AArch64ParamFloat.withNaN .default ops (AArch64ParamFloat.realize f .default idl) Q := by
  unfold AArch64DefaultFloat.withNaN AArch64ParamFloat.withNaN
  rw [default_selectNaN_eq]; cases selectNaN false ops <;> first | exact default_realize_eq f idl Q | exact Iff.rfl

local macro "mk_def2 " n:ident d:ident p:ident e:ident w:ident : command =>
  `(theorem $n {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $d a b Q ↔ Q ($e .default a b) :=
      (by unfold $d $p; simp only [default_flushes_false, Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact default_withNaN_eq [a, b] _ Q :
        $d a b Q ↔ $p .default a b Q).trans ($w .default a b Q))
mk_def2 default_fadd_wp_iff AArch64DefaultFloat.fadd AArch64ParamFloat.fadd fadd fadd_wp_iff
mk_def2 default_fsub_wp_iff AArch64DefaultFloat.fsub AArch64ParamFloat.fsub fsub fsub_wp_iff
mk_def2 default_fmul_wp_iff AArch64DefaultFloat.fmul AArch64ParamFloat.fmul fmul fmul_wp_iff
theorem default_fnmul_wp_iff {f : Format} (a b : Bits f) (Q : Bits f → Prop) :
    AArch64DefaultFloat.fnmul a b Q ↔ Q (fnmul .default a b) := default_fmul_wp_iff a b (fun r => Q r.neg)
mk_def2 default_fdiv_wp_iff AArch64DefaultFloat.fdiv AArch64ParamFloat.fdiv fdiv fdiv_wp_iff
theorem default_fsqrt_wp_iff {f : Format} (a : Bits f) (Q : Bits f → Prop) :
    AArch64DefaultFloat.fsqrt a Q ↔ Q (fsqrt .default a) :=
  (by unfold AArch64DefaultFloat.fsqrt AArch64ParamFloat.fsqrt; simp only [default_flushes_false, Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact default_withNaN_eq [a] _ Q :
    AArch64DefaultFloat.fsqrt a Q ↔ AArch64ParamFloat.fsqrt .default a Q).trans (fsqrt_wp_iff .default a Q)

theorem default_fmadd_wp_iff {f : Format} (x y z : Bits f) (Q : Bits f → Prop) :
    AArch64DefaultFloat.fmadd x y z Q ↔ Q (fmadd .default x y z) :=
  (by unfold AArch64DefaultFloat.fmadd AArch64ParamFloat.fmadd
      simp only [default_flushes_false, Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte, default_selectNaN_eq]
      cases selectNaN false [z, x, y] <;> first | exact default_realize_eq f _ Q | exact Iff.rfl :
    AArch64DefaultFloat.fmadd x y z Q ↔ AArch64ParamFloat.fmadd .default x y z Q).trans (fmadd_wp_iff .default x y z Q)

theorem default_fcvt_wp_iff {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) :
    AArch64DefaultFloat.fcvt a Q ↔ Q (fcvt .default a) :=
  (by unfold AArch64DefaultFloat.fcvt AArch64ParamFloat.fcvt convertNaN
      have hcfg : ({ Cfg.default with fz16 := false } : Cfg) = .default := rfl
      simp only [hcfg, default_flushes_false, Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split <;> first | exact Iff.rfl | exact default_realize_eq dst _ Q :
    AArch64DefaultFloat.fcvt a Q ↔ AArch64ParamFloat.fcvt .default a Q).trans (fcvt_wp_iff .default a Q)

theorem default_bfcvt_wp_iff (a : F32) (Q : BF16 → Prop) :
    AArch64DefaultFloat.bfcvt a Q ↔ Q (bfcvt .default a) := by
  have h : bfcvt .default a = fcvt .default a := by
    unfold bfcvt fcvt; have hcfg : ({ Cfg.default with fz16 := false } : Cfg) = .default := rfl; simp [hcfg, default_flushes_false]
  rw [h]; exact default_fcvt_wp_iff a Q

theorem default_ofRat_wp_iff {f : Format} (q : Rat) (Q : Bits f → Prop) :
    AArch64DefaultFloat.ofRat q Q ↔ Q (ofRat .default q) := (default_realize_eq f _ Q).trans (ofRat_wp_iff .default q Q)

theorem default_minMax_wp_iff {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    AArch64DefaultFloat.minMax max a b Q ↔ Q (minMax .default max a b) :=
  (by unfold AArch64DefaultFloat.minMax AArch64ParamFloat.minMax AArch64DefaultFloat.withNaN AArch64ParamFloat.withNaN
      simp only [default_flushes_false, Bits.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte, default_selectNaN_eq]; exact Iff.rfl :
    AArch64DefaultFloat.minMax max a b Q ↔ AArch64ParamFloat.minMax .default max a b Q).trans (minMax_wp_iff .default max a b Q)
theorem default_minMaxNum_wp_iff {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    AArch64DefaultFloat.minMaxNum max a b Q ↔ Q (minMaxNum .default max a b) := default_minMax_wp_iff max _ _ Q
theorem default_compare_wp_iff {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) :
    AArch64DefaultFloat.compare a b Q ↔ Q (compare .default a b) := by simp [AArch64DefaultFloat.compare, compare, default_flushes_false, Bits.flush]
theorem default_cmpPred_wp_iff {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) :
    AArch64DefaultFloat.cmpPred p a b Q ↔ Q (cmpPred .default p a b) := by simp [AArch64DefaultFloat.cmpPred, AArch64DefaultFloat.compare, cmpPred, compare, default_flushes_false, Bits.flush]
theorem default_toFixed_wp_iff {f : Format} (irm : Mode) (signed : Bool) (w : Nat) (a : Bits f)
    (Q : BitVec w → Prop) : AArch64DefaultFloat.toFixed irm signed w a Q ↔ Q (toFixed .default irm signed w a) := by
  have hSat : (AArch64DefaultFloat.saturate (f := f) signed w) = (saturate (f := f) signed w) := rfl
  simpa [AArch64DefaultFloat.toFixed, AArch64ParamFloat.toFixed, toFixed, default_flushes_false, Bits.flush, hSat] using toFixed_wp_iff .default irm signed w a Q

mk_cenum2 faddEnum Cfg : AArch64ParamFloat.fadd := fadd_wp_iff
mk_cenum2 fsubEnum Cfg : AArch64ParamFloat.fsub := fsub_wp_iff
mk_cenum2 fmulEnum Cfg : AArch64ParamFloat.fmul := fmul_wp_iff
mk_cenum2 fdivEnum Cfg : AArch64ParamFloat.fdiv := fdiv_wp_iff
mk_enum fsqrtEnum {f : Format} (cfg : Cfg) (a : Bits f) : Bits f | AArch64ParamFloat.fsqrt cfg a := fsqrt_wp_iff cfg a
mk_enum fmaddEnum {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f | AArch64ParamFloat.fmadd cfg x y z := fmadd_wp_iff cfg x y z
mk_enum fcvtEnum {src dst : Format} (cfg : Cfg) (a : Bits src) : Bits dst | AArch64ParamFloat.fcvt cfg a := fcvt_wp_iff cfg a
mk_enum toFixedEnum {f : Format} (cfg : Cfg) (irm : Mode) (signed : Bool) (w : Nat) (a : Bits f) :
  BitVec w | AArch64ParamFloat.toFixed cfg irm signed w a := toFixed_wp_iff cfg irm signed w a
mk_enum2 defaultFaddEnum : AArch64DefaultFloat.fadd := default_fadd_wp_iff
mk_enum defaultFsqrtEnum {f : Format} (a : Bits f) : Bits f | AArch64DefaultFloat.fsqrt a := default_fsqrt_wp_iff a

end AArch64Eval

namespace RV64GCEval
open RV64GCParamFloat (Cfg canonicalQNaN saturate)

def realize (f : Format) (cfg : Cfg) (idl : Ideal) : Bits f :=
  realizeModeEval f cfg.rm false true (canonicalQNaN f) idl
def fadd {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := realize f cfg (a.val.add b.val)
def fsub {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := realize f cfg (a.val.add b.neg.val)
def fmul {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := realize f cfg (a.val.mul b.val)
def fdiv {f : Format} (cfg : Cfg) (a b : Bits f) : Bits f := realize f cfg (a.val.div b.val)
def fsqrt {f : Format} (cfg : Cfg) (a : Bits f) : Bits f := realize f cfg a.val.sqrt
def fmadd {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f := realize f cfg ((x.val.mul y.val).add z.val)
abbrev fmsub {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f := fmadd cfg x y z.neg
abbrev fnmsub {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f := fmadd cfg x.neg y z
abbrev fnmadd {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f := fmadd cfg x.neg y z.neg
abbrev fsgnj {f : Format} (x y : Bits f) : Bits f := x.copysign y
abbrev fsgnjn {f : Format} (x y : Bits f) : Bits f := x.copysign y.neg
def fsgnjx {f : Format} (x y : Bits f) : Bits f := if y.sign then x.neg else x
abbrev fneg {f : Format} (a : Bits f) : Bits f := a.neg
abbrev fabs {f : Format} (a : Bits f) : Bits f := a.abs
def fcvt {src dst : Format} (cfg : Cfg) (a : Bits src) : Bits dst := realize dst cfg a.val
def ofRat {f : Format} (cfg : Cfg) (q : Rat) : Bits f := realize f cfg (.fin q (some false))
abbrev ofInt {f : Format} (cfg : Cfg) (n : Int) : Bits f := ofRat cfg n

def minMax {f : Format} (max : Bool) (a b : Bits f) : Bits f :=
  if a.isNaN && b.isNaN then canonicalQNaN f
  else if a.isNaN then b else if b.isNaN then a
  else match a.val.cmp b.val with
    | some .lt => if max then b else a
    | some .gt => if max then a else b
    | some .eq => match a.val with
        | .fin _ q => if q == 0 then Bits.zero f (if max then a.sign && b.sign else a.sign || b.sign) else a
        | _ => a
    | none => canonicalQNaN f
abbrev fmin {f : Format} (a b : Bits f) : Bits f := minMax false a b
abbrev fmax {f : Format} (a b : Bits f) : Bits f := minMax true a b
def compare {f : Format} (a b : Bits f) : Option Ordering := a.val.cmp b.val
def cmpPred {f : Format} (p : CmpPred) (a b : Bits f) : Bool := p.holds (compare a b)
abbrev feq {f : Format} (a b : Bits f) : Bool := cmpPred .eq a b
abbrev flt {f : Format} (a b : Bits f) : Bool := cmpPred .lt a b
abbrev fle {f : Format} (a b : Bits f) : Bool := cmpPred .le a b
def toInt {f : Format} (cfg : Cfg) (signed : Bool) (w : Nat) (a : Bits f) : BitVec w :=
  toIntCoreEval cfg.rm signed w (saturate signed w) a
def toIntTrunc {f : Format} (signed : Bool) (w : Nat) (a : Bits f) : BitVec w :=
  toIntCoreEval .rtz signed w (saturate signed w) a

theorem realize_wp_iff (f : Format) (cfg : Cfg) (idl : Ideal)
    (hSqrt : ∀ x, idl = .sqrt x → 0 < x ∧ x ≤ maxFinite f * maxFinite f) (Q : Bits f → Prop) :
    RV64GCParamFloat.realize f cfg idl Q ↔ Q (realize f cfg idl) :=
  realizeMode_wp_iff f cfg.rm false true (canonicalQNaN f) idl hSqrt Q

local macro "mk_bin_wp " n:ident p:ident e:ident h:ident : command =>
  `(theorem $n {f : Format} (cfg : Cfg) (a b : Bits f) (Q : Bits f → Prop) :
      $p cfg a b Q ↔ Q ($e cfg a b) :=
    realize_wp_iff f cfg _ (fun _ h => absurd h ($h _ _ _)) Q)
mk_bin_wp fadd_wp_iff RV64GCParamFloat.fadd fadd val_add_ne_sqrt
mk_bin_wp fsub_wp_iff RV64GCParamFloat.fsub fsub val_add_ne_sqrt
mk_bin_wp fmul_wp_iff RV64GCParamFloat.fmul fmul val_mul_ne_sqrt
mk_bin_wp fdiv_wp_iff RV64GCParamFloat.fdiv fdiv val_div_ne_sqrt
theorem fsqrt_wp_iff {f : Format} (cfg : Cfg) (a : Bits f) (Q : Bits f → Prop) :
    RV64GCParamFloat.fsqrt cfg a Q ↔ Q (fsqrt cfg a) :=
  realize_wp_iff f cfg _ (fun _ h => val_sqrt_bounds _ h) Q
theorem fmadd_wp_iff {f : Format} (cfg : Cfg) (x y z : Bits f) (Q : Bits f → Prop) :
    RV64GCParamFloat.fmadd cfg x y z Q ↔ Q (fmadd cfg x y z) :=
  realize_wp_iff f cfg _ (fun _ h => absurd h (val_add_ne_sqrt _ _ _)) Q
mk_rfl_wp fsgnjx_wp_iff {f : Format} (x y : Bits f) : RV64GCParamFloat.fsgnjx x y | (fsgnjx x y) | Bits f
theorem fcvt_wp_iff {src dst : Format} (cfg : Cfg) (a : Bits src) (Q : Bits dst → Prop) :
    RV64GCParamFloat.fcvt cfg a Q ↔ Q (fcvt cfg a) :=
  realize_wp_iff dst cfg _ (fun _ h => absurd h (val_exact_ne_sqrt _ _)) Q
theorem ofRat_wp_iff {f : Format} (cfg : Cfg) (q : Rat) (Q : Bits f → Prop) :
    RV64GCParamFloat.ofRat cfg q Q ↔ Q (ofRat cfg q) := realize_wp_iff f cfg _ (fun _ h => by cases h) Q

theorem minMax_wp_iff {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    RV64GCParamFloat.minMax max a b Q ↔ Q (minMax max a b) := by
  unfold RV64GCParamFloat.minMax minMax
  split
  · exact Iff.rfl
  · split
    · exact Iff.rfl
    · split
      · exact Iff.rfl
      · cases a.val.cmp b.val with
        | none => exact Iff.rfl
        | some o => cases o with
          | lt | gt => exact Iff.rfl
          | eq => cases a.val with
            | nan | inf _ => exact Iff.rfl
            | fin _ q => by_cases hq : (q == 0) = true <;> simp [hq]

mk_rfl_wp compare_wp_iff {f : Format} (a b : Bits f) : RV64GCParamFloat.compare a b | (compare a b) | Option Ordering
mk_rfl_wp cmpPred_wp_iff {f : Format} (p : CmpPred) (a b : Bits f) : RV64GCParamFloat.cmpPred p a b | (cmpPred p a b) | Bool
theorem toInt_wp_iff {f : Format} (cfg : Cfg) (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    RV64GCParamFloat.toInt cfg signed w a Q ↔ Q (toInt cfg signed w a) := toIntCore_wp_iff cfg.rm signed w _ a Q
theorem toIntTrunc_wp_iff {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    RV64GCParamFloat.toIntTrunc signed w a Q ↔ Q (toIntTrunc signed w a) := toIntCore_wp_iff .rtz signed w _ a Q

theorem default_realize_eq (f : Format) (idl : Ideal) (Q : Bits f → Prop) :
    RV64GCDefaultFloat.realize f idl Q ↔ RV64GCParamFloat.realize f .default idl Q := by
  cases idl <;> simp [RV64GCDefaultFloat.realize, RV64GCParamFloat.realize, realizeMode, RoundsWithFlush, SqrtRoundsWithFlush]

local macro "mk_def2 " n:ident d:ident e:ident w:ident : command =>
  `(theorem $n {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $d a b Q ↔ Q ($e .default a b) :=
      (default_realize_eq f _ Q).trans ($w .default a b Q))
mk_def2 default_fadd_wp_iff RV64GCDefaultFloat.fadd fadd fadd_wp_iff
mk_def2 default_fsub_wp_iff RV64GCDefaultFloat.fsub fsub fsub_wp_iff
mk_def2 default_fmul_wp_iff RV64GCDefaultFloat.fmul fmul fmul_wp_iff
mk_def2 default_fdiv_wp_iff RV64GCDefaultFloat.fdiv fdiv fdiv_wp_iff
theorem default_fsqrt_wp_iff {f : Format} (a : Bits f) (Q : Bits f → Prop) :
    RV64GCDefaultFloat.fsqrt a Q ↔ Q (fsqrt .default a) := (default_realize_eq f _ Q).trans (fsqrt_wp_iff .default a Q)
theorem default_fmadd_wp_iff {f : Format} (x y z : Bits f) (Q : Bits f → Prop) :
    RV64GCDefaultFloat.fmadd x y z Q ↔ Q (fmadd .default x y z) := (default_realize_eq f _ Q).trans (fmadd_wp_iff .default x y z Q)
mk_rfl_wp default_fsgnjx_wp_iff {f : Format} (x y : Bits f) : RV64GCDefaultFloat.fsgnjx x y | (fsgnjx x y) | Bits f
theorem default_fcvt_wp_iff {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) :
    RV64GCDefaultFloat.fcvt a Q ↔ Q (fcvt .default a) := (default_realize_eq dst _ Q).trans (fcvt_wp_iff .default a Q)
theorem default_ofRat_wp_iff {f : Format} (q : Rat) (Q : Bits f → Prop) :
    RV64GCDefaultFloat.ofRat q Q ↔ Q (ofRat .default q) := (default_realize_eq f _ Q).trans (ofRat_wp_iff .default q Q)
theorem default_minMax_wp_iff {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    RV64GCDefaultFloat.minMax max a b Q ↔ Q (minMax max a b) := minMax_wp_iff max a b Q
mk_rfl_wp default_compare_wp_iff {f : Format} (a b : Bits f) : RV64GCDefaultFloat.compare a b | (compare a b) | Option Ordering
mk_rfl_wp default_cmpPred_wp_iff {f : Format} (p : CmpPred) (a b : Bits f) : RV64GCDefaultFloat.cmpPred p a b | (cmpPred p a b) | Bool
theorem default_toInt_wp_iff {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    RV64GCDefaultFloat.toInt signed w a Q ↔ Q (toInt .default signed w a) := toInt_wp_iff .default signed w a Q
theorem default_toIntTrunc_wp_iff {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    RV64GCDefaultFloat.toIntTrunc signed w a Q ↔ Q (toIntTrunc signed w a) := toIntTrunc_wp_iff signed w a Q

mk_cenum2 faddEnum Cfg : RV64GCParamFloat.fadd := fadd_wp_iff
mk_cenum2 fsubEnum Cfg : RV64GCParamFloat.fsub := fsub_wp_iff
mk_cenum2 fmulEnum Cfg : RV64GCParamFloat.fmul := fmul_wp_iff
mk_cenum2 fdivEnum Cfg : RV64GCParamFloat.fdiv := fdiv_wp_iff
mk_enum fsqrtEnum {f : Format} (cfg : Cfg) (a : Bits f) : Bits f | RV64GCParamFloat.fsqrt cfg a := fsqrt_wp_iff cfg a
mk_enum fmaddEnum {f : Format} (cfg : Cfg) (x y z : Bits f) : Bits f | RV64GCParamFloat.fmadd cfg x y z := fmadd_wp_iff cfg x y z
mk_enum fcvtEnum {src dst : Format} (cfg : Cfg) (a : Bits src) : Bits dst | RV64GCParamFloat.fcvt cfg a := fcvt_wp_iff cfg a
mk_enum toIntEnum {f : Format} (cfg : Cfg) (signed : Bool) (w : Nat) (a : Bits f) :
  BitVec w | RV64GCParamFloat.toInt cfg signed w a := toInt_wp_iff cfg signed w a
mk_enum2 defaultFaddEnum : RV64GCDefaultFloat.fadd := default_fadd_wp_iff
mk_enum defaultFsqrtEnum {f : Format} (a : Bits f) : Bits f | RV64GCDefaultFloat.fsqrt a := default_fsqrt_wp_iff a

end RV64GCEval
end ArchMacros

/-! ## Section 6: Executable Smoke Tests -/

abbrev formatE2M1 : Format := { mantissaBitsWithoutImplicit := 1, exponentBits := 2 }

theorem e2m1_x64_default_add_sound_all_pairs :
    checkAllPairs (f := formatE2M1) NondetFloat.add (fun a b => (nondetFloatAddEnum a b).toSpecTest)
      (X64Eval.add .default) = true := by decide +kernel
theorem e2m1_aarch64_ftz_add_sound_all_pairs :
    checkAllPairs (f := formatE2M1) NondetFlushFloat.add (fun a b => (nondetFlushAddEnum a b).toSpecTest)
      (AArch64Eval.fadd { rm := .rne, fz := true }) = true := by decide +kernel
theorem e2m1_x64_ftz_add_sound_all_pairs :
    checkAllPairs (f := formatE2M1) NondetMaybeFlushFloat.add (fun a b => (nondetMaybeFlushAddEnum a b).toSpecTest)
      (X64Eval.add { rm := .rup, daz := true, ftz := true }) = true := by decide +kernel
theorem e2m1_rv64gc_sqrt_sound_all_unary :
    checkAllUnary (f := formatE2M1) NondetFloat.sqrt (fun a => (nondetFloatSqrtEnum a).toSpecTest)
      (RV64GCEval.fsqrt { rm := .rna }) = true := by decide +kernel
theorem e2m1_nondetNormal_add_sound_all_pairs :
    checkAllPairs (f := formatE2M1) NondetNormalFloat.add (fun a b => nondetNormalAddTest a b)
      (X64Eval.add { rm := .rdn, daz := false, ftz := true }) = true := by decide +kernel

theorem smoke_f64_0p1_add_0p2 :
    let a : F64 := X64Eval.ofRat .default (1 / 10)
    let b : F64 := X64Eval.ofRat .default (2 / 10)
    (X64Eval.add .default a b).raw = 0x3fd3333333333334#64 := by decide +kernel
theorem smoke_f64_sqrt_2 :
    let two : F64 := X64Eval.ofInt .default 2
    (X64Eval.sqrt .default two).raw = 0x3ff6a09e667f3bcd#64 := by decide +kernel
theorem smoke_f32_fma_exact :
    let a : F32 := X64Eval.ofRat .default (1 / 3)
    let b : F32 := X64Eval.ofInt .default 3
    let c : F32 := ⟨0xbf800000#32⟩
    (X64Eval.fma .default a b c).raw = 0x33000000#32 := by decide +kernel
theorem smoke_f32_overflow_rne_vs_rtz :
    let mx : F32 := magBits Format.binary32 false (maxFinMag Format.binary32)
    (X64Eval.add { rm := .rne } mx mx == Bits.inf Format.binary32 false) &&
    (X64Eval.add { rm := .rtz } mx mx == mx) = true := by decide +kernel
theorem smoke_f32_ftz_afterTinyBound_x64_vs_aarch64 :
    let q : Rat := halfTinyBound Format.binary32
    let x64Res : F32 := X64Eval.ofRat { rm := .rup, ftz := true } q
    let armRes : F32 := AArch64Eval.ofRat { rm := .rup, fz := true } q
    (x64Res == magBits Format.binary32 false (minNormalMag Format.binary32)) &&
    (armRes == Bits.zero Format.binary32 false) &&
    (nondetFlushOfRatEnum q).permits x64Res &&
    (nondetFlushOfRatEnum q).permits armRes = true := by decide +kernel
theorem smoke_f32_nan_propagation_3_isas :
    let snan : F32 := ⟨0x7f800001#32⟩
    let qnan : F32 := ⟨0x7fc00002#32⟩
    (X64Eval.add .default qnan snan == qnan) &&
    (AArch64Eval.fadd .default qnan snan == ArchFloatCore.Bits.quiet snan) &&
    (RV64GCEval.fadd .default qnan snan == RV64GCParamFloat.canonicalQNaN Format.binary32) = true := by decide +kernel
theorem smoke_f128_sqrt_2 :
    let two : F128 := RV64GCEval.ofInt .default 2
    (RV64GCEval.fsqrt .default two).raw = 0x3fff6a09e667f3bcc908b2fb1366ea95#128 := by decide +kernel

end SpecEval

end
