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

/-! ## Section 1: Core Generic Adapter Structures & Combinators -/

def WPMono {α : Type} (w : WP α) : Prop := ∀ P Q : α → Prop, (∀ x, P x → Q x) → w P → w Q
def WPPrincipal {α : Type} (w : WP α) : Prop := ∀ Q : α → Prop, w Q ↔ ∀ r, w.Allows r → Q r

theorem wpPrincipal_mono {α : Type} {w : WP α} (hp : WPPrincipal w) : WPMono w :=
  fun P Q hPQ hP => (hp Q).mpr fun r hr => hPQ r ((hp P).mp hP r hr)
theorem wpMono_pure {α : Type} (a : α) : WPMono (fun Q : α → Prop => Q a) := fun _ _ hPQ hP => hPQ a hP
theorem wpPrincipal_pure {α : Type} (a : α) : WPPrincipal (fun Q : α → Prop => Q a) :=
  fun Q => ⟨fun hQ _ hr => hr Q hQ, fun h => h a fun _ hP => hP⟩
theorem wpMono_forall {α : Type} (P : α → Prop) : WPMono (fun Q : α → Prop => ∀ r, P r → Q r) :=
  fun _ _ hPQ h r hr => hPQ r (h r hr)
theorem wpPrincipal_forall {α : Type} (P : α → Prop) : WPPrincipal (fun Q : α → Prop => ∀ r, P r → Q r) :=
  fun Q => ⟨fun h _ hr => hr Q h, fun h r hr => h r fun _ hR => hR r hr⟩
theorem wpPrincipal_of_unique {α : Type} {w : WP α} {a : α} (hw : ∀ Q, w Q ↔ Q a) : WPPrincipal w :=
  fun Q => (hw Q).trans ⟨fun hQ _ hr => hr Q ((hw Q).mpr hQ), fun h => h a fun R hR => (hw R).mp hR⟩
theorem wpAllows_of_unique {α : Type} {w : WP α} {a : α} (hw : ∀ Q, w Q ↔ Q a) (r : α) : w.Allows r ↔ r = a :=
  ⟨fun h => h (· = a) ((hw _).mpr rfl), fun h Q hQ => h ▸ (hw Q).mp hQ⟩
theorem wpAllows_forall {α : Type} (P : α → Prop) (r : α) : WP.Allows (fun Q => ∀ x, P x → Q x) r ↔ P r :=
  ⟨fun h => h P fun _ hx => hx, fun hr _ hQ => hQ r hr⟩

theorem wpAllows_and_iff {α : Type} {w1 w2 : WP α} (hm1 : WPMono w1) (hm2 : WPMono w2) (r : α) :
    WP.Allows (fun Q => w1 Q ∧ w2 Q) r ↔ w1.Allows r ∨ w2.Allows r := by
  refine ⟨fun h => ?_, fun h Q ⟨hQ1, hQ2⟩ => h.elim (· Q hQ1) (· Q hQ2)⟩
  by_cases h1 : w1.Allows r; · exact Or.inl h1
  refine Or.inr fun Q2 hQ2 => ?_
  have ⟨Q1, hQ1, hnQ1⟩ : ∃ Q1, w1 Q1 ∧ ¬ Q1 r :=
    Classical.byContradiction fun hne => h1 fun Q1 hQ1 => Classical.byContradiction fun hnr => hne ⟨Q1, hQ1, hnr⟩
  exact (h (fun x => Q1 x ∨ Q2 x) ⟨hm1 Q1 _ (fun _ => Or.inl) hQ1, hm2 Q2 _ (fun _ => Or.inr) hQ2⟩).elim (absurd · hnQ1) id

theorem wpMono_and {α : Type} {w1 w2 : WP α} (hm1 : WPMono w1) (hm2 : WPMono w2) :
    WPMono (fun Q => w1 Q ∧ w2 Q) := fun P Q hPQ ⟨h1, h2⟩ => ⟨hm1 P Q hPQ h1, hm2 P Q hPQ h2⟩

theorem wpPrincipal_and {α : Type} {w1 w2 : WP α} (hp1 : WPPrincipal w1) (hp2 : WPPrincipal w2) :
    WPPrincipal (fun Q => w1 Q ∧ w2 Q) := fun Q => by
  dsimp only; rw [hp1 Q, hp2 Q]
  have hA := wpAllows_and_iff (wpPrincipal_mono hp1) (wpPrincipal_mono hp2)
  exact ⟨fun ⟨h1, h2⟩ r hr => (hA r).mp hr |>.elim (h1 r) (h2 r),
         fun h => ⟨fun r hr => h r ((hA r).mpr (Or.inl hr)), fun r hr => h r ((hA r).mpr (Or.inr hr))⟩⟩

theorem wpAllows_havoc {α : Type} [Nonempty α] (w : WP α) (r : α) : (havoc w).Allows r ↔ w.Allows r :=
  ⟨fun h Q hQ => h Q (Or.inl hQ), fun h Q hQ => hQ.elim (h Q) (· r)⟩

structure SpecTest (α : Type) (w : WP α) where
  permits : α → Bool
  permits_iff : ∀ r, permits r = true ↔ w.Allows r

structure SpecEnum (α : Type) (w : WP α) extends SpecTest α w where
  exact? : Option (List α)
  exact_iff : ∀ xs, exact? = some xs → ∀ r, r ∈ xs ↔ w.Allows r
  samples : List α
  samples_sound : ∀ r ∈ samples, w.Allows r

namespace SpecTest
def pure {α : Type} [DecidableEq α] (a : α) : SpecTest α (fun Q => Q a) where
  permits r := decide (r = a)
  permits_iff r := by simp only [decide_eq_true_eq]; exact (wpAllows_of_unique (fun _ => Iff.rfl) r).symm
def ofUnique {α : Type} [DecidableEq α] {w : WP α} (a : α) (hw : ∀ Q, w Q ↔ Q a) : SpecTest α w where
  permits r := decide (r = a)
  permits_iff r := by simp only [decide_eq_true_eq]; exact (wpAllows_of_unique hw r).symm
def all {α : Type} {w : WP α} (h : ∀ r, w.Allows r) : SpecTest α w where
  permits _ := true
  permits_iff r := by simp [h r]
def ofHavoc {α : Type} [Nonempty α] {w : WP α} (t : SpecTest α w) : SpecTest α (havoc w) where
  permits := t.permits
  permits_iff r := (t.permits_iff r).trans (wpAllows_havoc w r).symm
def qnan {f : Format} : SpecTest (Bits f) NondetFloatCore.qnan where
  permits := Bits.isQNaN
  permits_iff r := (wpAllows_forall (fun x : Bits f => x.isQNaN = true) r).symm
def and {α : Type} {w1 w2 : WP α} (hm1 : WPMono w1) (hm2 : WPMono w2)
    (t1 : SpecTest α w1) (t2 : SpecTest α w2) : SpecTest α (fun Q => w1 Q ∧ w2 Q) where
  permits r := t1.permits r || t2.permits r
  permits_iff r := by rw [Bool.or_eq_true, t1.permits_iff, t2.permits_iff, wpAllows_and_iff hm1 hm2]
def cast {α : Type} {w1 w2 : WP α} (h : ∀ r, w1.Allows r ↔ w2.Allows r) (t : SpecTest α w1) : SpecTest α w2 where
  permits := t.permits
  permits_iff r := (t.permits_iff r).trans (h r)
end SpecTest

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let ys := dedupList xs; if x ∈ ys then ys else x :: ys

theorem mem_dedupList {α : Type} [DecidableEq α] {xs : List α} {r : α} : r ∈ dedupList xs ↔ r ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons x xs ih =>
    simp only [dedupList, List.mem_cons]; split
    · rename_i hmem; rw [ih]; refine ⟨Or.inr, ?_⟩; rintro (rfl | h); exact ih.mp hmem; exact h
    · simp [ih]

def mapOptionList {α β : Type} (g : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match g a, mapOptionList g as with | some b, some bs => some (b :: bs) | _, _ => none

theorem mem_flatten_mapOptionList {α β : Type} {g : α → Option (List β)} {as : List α}
    {bss : List (List β)} (h : mapOptionList g as = some bss) (r : β) :
    (∃ bs ∈ bss, r ∈ bs) ↔ ∃ a ∈ as, ∃ bs, g a = some bs ∧ r ∈ bs := by
  induction as generalizing bss with
  | nil => simp [mapOptionList] at h; subst h; simp
  | cons a as ih =>
    simp only [mapOptionList] at h
    cases h1 : g a with
    | none => simp [h1] at h
    | some bs1 =>
      cases h2 : mapOptionList g as with
      | none => simp [h1, h2] at h
      | some bss2 =>
        simp [h1, h2] at h; subst h; simp only [List.mem_cons, exists_eq_or_imp, ih h2]
        exact ⟨fun h => h.elim (fun hr => Or.inl ⟨bs1, h1, hr⟩) Or.inr,
               fun h => h.elim (fun ⟨_, hga, hr⟩ => Or.inl (by rw [h1, Option.some.injEq] at hga; exact hga ▸ hr)) Or.inr⟩

theorem allows_forall_list {α β : Type} (xs : List α) (k : α → WP β)
    (hk : ∀ a, WPMono (k a)) (r : β) :
    WP.Allows (fun Q => ∀ a ∈ xs, k a Q) r ↔ ∃ a ∈ xs, (k a).Allows r := by
  induction xs with
  | nil => exact ⟨fun h => False.elim (h (fun _ => False) (by simp)), fun ⟨_, ha, _⟩ => by cases ha⟩
  | cons x xs ih =>
    have hEq : (fun Q => ∀ a ∈ x :: xs, k a Q) = (fun Q => k x Q ∧ ∀ a ∈ xs, k a Q) := funext fun _ => by simp
    have hM : WPMono (fun Q => ∀ a ∈ xs, k a Q) := fun P Q hPQ hP a ha => hk a P Q hPQ (hP a ha)
    rw [hEq, wpAllows_and_iff (hk x) hM, ih]; simp

namespace SpecEnum
def ofExact {α : Type} [DecidableEq α] {w : WP α} (xs : List α) (h : ∀ r, r ∈ xs ↔ w.Allows r) : SpecEnum α w where
  permits r := decide (r ∈ xs)
  permits_iff r := by simp [h r]
  exact? := some xs
  exact_iff _ hys r := by cases hys; exact h r
  samples := xs
  samples_sound r hr := (h r).mp hr

def pure {α : Type} [DecidableEq α] (a : α) : SpecEnum α (fun Q => Q a) :=
  ofExact [a] fun r => List.mem_singleton.trans (wpAllows_of_unique (fun _ => Iff.rfl) r).symm

def ofUnique {α : Type} [DecidableEq α] {w : WP α} (a : α) (hw : ∀ Q, w Q ↔ Q a) : SpecEnum α w :=
  ofExact [a] fun r => List.mem_singleton.trans (wpAllows_of_unique hw r).symm

def cast {α : Type} {w1 w2 : WP α} (h : ∀ r, w1.Allows r ↔ w2.Allows r) (e : SpecEnum α w1) : SpecEnum α w2 where
  toSpecTest := e.toSpecTest.cast h
  exact? := e.exact?
  exact_iff xs hxs r := (e.exact_iff xs hxs r).trans (h r)
  samples := e.samples
  samples_sound r hr := (h r).mp (e.samples_sound r hr)

def ofHavoc {α : Type} [Nonempty α] {w : WP α} (e : SpecEnum α w) : SpecEnum α (havoc w) :=
  e.cast fun r => (wpAllows_havoc w r).symm

def and {α : Type} [DecidableEq α] {w1 w2 : WP α} (hm1 : WPMono w1) (hm2 : WPMono w2)
    (e1 : SpecEnum α w1) (e2 : SpecEnum α w2) : SpecEnum α (fun Q => w1 Q ∧ w2 Q) where
  toSpecTest := e1.toSpecTest.and hm1 hm2 e2.toSpecTest
  exact? := match e1.exact?, e2.exact? with | some xs1, some xs2 => some (dedupList (xs1 ++ xs2)) | _, _ => none
  exact_iff xs hxs r := by
    cases h1 : e1.exact? with
    | none => simp [h1] at hxs
    | some xs1 => cases h2 : e2.exact? with
      | none => simp [h1, h2] at hxs
      | some xs2 =>
        simp [h1, h2] at hxs; subst hxs
        rw [mem_dedupList, List.mem_append, e1.exact_iff xs1 h1 r, e2.exact_iff xs2 h2 r, wpAllows_and_iff hm1 hm2]
  samples := dedupList (e1.samples ++ e2.samples)
  samples_sound r hr := by
    rw [mem_dedupList, List.mem_append] at hr; rw [wpAllows_and_iff hm1 hm2]
    exact hr.elim (fun h1 => Or.inl (e1.samples_sound r h1)) (fun h2 => Or.inr (e2.samples_sound r h2))

def seq {α β : Type} [DecidableEq β] {w : WP α} {k : α → WP β}
    (hp : WPPrincipal w) (hk : ∀ a, WPMono (k a))
    (e1 : SpecEnum α w) (xs : List α) (hxs : e1.exact? = some xs)
    (ek : ∀ a, SpecEnum β (k a)) : SpecEnum β (fun Q => w (fun a => k a Q)) := by
  have hAllows : ∀ r, WP.Allows (fun Q => w (fun a => k a Q)) r ↔ ∃ a ∈ xs, (k a).Allows r := fun r => by
    have hEq : (fun Q => w (fun a => k a Q)) = (fun Q => ∀ a ∈ xs, k a Q) := funext fun Q => propext <|
      (hp _).trans ⟨fun h a ha => h a ((e1.exact_iff xs hxs a).mp ha), fun h a ha => h a ((e1.exact_iff xs hxs a).mpr ha)⟩
    rw [hEq, allows_forall_list xs k hk]
  exact {
    permits := fun r => xs.any fun a => (ek a).permits r
    permits_iff := fun r => (by rw [hAllows, List.any_eq_true]; exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, ((ek a).permits_iff r).mp h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, ((ek a).permits_iff r).mpr h⟩⟩)
    exact? := match mapOptionList (fun a => (ek a).exact?) xs with | some xss => some (dedupList xss.flatten) | none => none
    exact_iff := fun ys hys r => (by
      cases hm : mapOptionList (fun a => (ek a).exact?) xs with
      | none => simp [hm] at hys
      | some xss =>
        simp [hm] at hys; subst hys
        rw [mem_dedupList, List.mem_flatten, mem_flatten_mapOptionList hm r, hAllows]
        refine ⟨fun ⟨a, ha, bs, hbs, hr⟩ => ⟨a, ha, ((ek a).exact_iff bs hbs r).mp hr⟩, fun ⟨a, ha, hka⟩ => ?_⟩
        have hex : ∀ (l : List α) (xss : List (List β)), mapOptionList (fun a => (ek a).exact?) l = some xss → a ∈ l → ∃ bs, (ek a).exact? = some bs := by
          intro l; induction l with
          | nil => intro _ _ ha; cases ha
          | cons x l ih =>
            intro xss hm ha; simp only [mapOptionList] at hm
            cases h1 : (ek x).exact? with
            | none => simp [h1] at hm
            | some bs1 => cases h2 : mapOptionList (fun a => (ek a).exact?) l with
              | none => simp [h1, h2] at hm
              | some bss2 =>
                simp only [List.mem_cons] at ha
                exact ha.elim (fun heq => heq ▸ ⟨bs1, h1⟩) (ih bss2 h2)
        rcases hex xs xss hm ha with ⟨bs, hbs⟩; exact ⟨a, ha, bs, hbs, ((ek a).exact_iff bs hbs r).mpr hka⟩)
    samples := dedupList (xs.flatMap fun a => (ek a).samples)
    samples_sound := fun r hr => (by rw [mem_dedupList, List.mem_flatMap] at hr; rw [hAllows]; rcases hr with ⟨a, ha, hrs⟩; exact ⟨a, ha, (ek a).samples_sound r hrs⟩)
  }
end SpecEnum

def checkHW {α : Type} {w : WP α} (t : SpecTest α w) (hw : α) : Bool := t.permits hw
theorem checkHW_eq_true_iff {α : Type} {w : WP α} (t : SpecTest α w) (hw : α) : checkHW t hw = true ↔ w.Allows hw := t.permits_iff hw

def checkExact {α : Type} [DecidableEq α] {w : WP α} (e : SpecEnum α w) (observed : List α) : Bool :=
  match e.exact? with
  | some xs => observed.all e.permits && xs.all (fun x => decide (x ∈ observed))
  | none => observed.all e.permits

theorem checkExact_eq_true_sound {α : Type} [DecidableEq α] {w : WP α} (e : SpecEnum α w)
    (observed : List α) (h : checkExact e observed = true) : ∀ r ∈ observed, w.Allows r := by
  unfold checkExact at h
  cases hx : e.exact? with
  | none => simp only [hx, List.all_eq_true] at h; exact fun r hr => (e.permits_iff r).mp (h r hr)
  | some _ => simp only [hx, Bool.and_eq_true, List.all_eq_true] at h; exact fun r hr => (e.permits_iff r).mp (h.1 r hr)

theorem checkExact_eq_true_complete {α : Type} [DecidableEq α] {w : WP α} (e : SpecEnum α w)
    (xs observed : List α) (hx : e.exact? = some xs) (h : checkExact e observed = true) :
    ∀ r, w.Allows r ↔ r ∈ observed := by
  unfold checkExact at h; simp only [hx, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun r => ⟨fun hr => h.2 r ((e.exact_iff xs hx r).mpr hr), fun hr => (e.permits_iff r).mp (h.1 r hr)⟩

def unattained {α : Type} [DecidableEq α] {w : WP α} (e : SpecEnum α w) (observed : List α) : List α :=
  match e.exact? with
  | some xs => xs.filter fun x => decide (x ∉ observed)
  | none => e.samples.filter fun x => decide (x ∉ observed)

theorem unattained_sound {α : Type} [DecidableEq α] {w : WP α} (e : SpecEnum α w)
    (observed : List α) : ∀ r ∈ unattained e observed, w.Allows r ∧ r ∉ observed := by
  intro r hr; unfold unattained at hr
  cases hx : e.exact? with
  | some xs => simp only [hx, List.mem_filter, decide_eq_true_eq] at hr; exact ⟨(e.exact_iff xs hx r).mp hr.1, hr.2⟩
  | none => simp only [hx, List.mem_filter, decide_eq_true_eq] at hr; exact ⟨e.samples_sound r hr.1, hr.2⟩

def allBits (f : Format) : List (Bits f) := (List.range (2 ^ f.numBits)).map fun n => ⟨BitVec.ofNat f.numBits n⟩
theorem mem_allBits {f : Format} (a : Bits f) : a ∈ allBits f := by
  rw [allBits, List.mem_map]; exact ⟨a.raw.toNat, List.mem_range.mpr a.raw.isLt, by cases a; simp⟩

def checkAllUnary {f : Format} {α : Type} (spec : Bits f → WP α) (test : ∀ a, SpecTest α (spec a)) (hw : Bits f → α) : Bool :=
  (allBits f).all fun a => (test a).permits (hw a)

theorem checkAllUnary_eq_true_iff {f : Format} {α : Type} (spec : Bits f → WP α)
    (test : ∀ a, SpecTest α (spec a)) (hw : Bits f → α) :
    checkAllUnary spec test hw = true ↔ ∀ a : Bits f, (spec a).Allows (hw a) := by
  unfold checkAllUnary; rw [List.all_eq_true]
  exact ⟨fun h a => ((test a).permits_iff (hw a)).mp (h a (mem_allBits a)), fun h a _ => ((test a).permits_iff (hw a)).mpr (h a)⟩

def checkAllPairs {f : Format} {α : Type} (spec : Bits f → Bits f → WP α)
    (test : ∀ a b, SpecTest α (spec a b)) (hw : Bits f → Bits f → α) : Bool :=
  let bs := allBits f; bs.all fun a => bs.all fun b => (test a b).permits (hw a b)

theorem checkAllPairs_eq_true_iff {f : Format} {α : Type} (spec : Bits f → Bits f → WP α)
    (test : ∀ a b, SpecTest α (spec a b)) (hw : Bits f → Bits f → α) :
    checkAllPairs spec test hw = true ↔ ∀ a b : Bits f, (spec a b).Allows (hw a b) := by
  unfold checkAllPairs; simp only [List.all_eq_true]
  exact ⟨fun h a b => ((test a b).permits_iff (hw a b)).mp (h a (mem_allBits a) b (mem_allBits b)),
         fun h a _ b _ => ((test a b).permits_iff (hw a b)).mpr (h a b)⟩

/-! ## Section 2: Format Arithmetic, Magnitude Encoding, & $O(\text{numBits})$ Bracket Oracle -/

theorem rat_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide : (0 : Rat) < 2)

theorem rat_zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (k : Int) := by simpa [Rat.zpow_natCast] using Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  simpa using Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (rat_zpow_pos e1))

theorem rat_zpow_strictMono {e1 e2 : Int} (h : e1 < e2) : (2 : Rat) ^ e1 < (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  have h1 : (1 : Rat) < (2 : Rat) ^ (k : Int) := by
    rw [Rat.zpow_natCast, ← Rat.natCast_ofNat (a := 2), ← Rat.natCast_pow]
    exact Rat.natCast_lt_natCast.mpr (Nat.one_lt_two_pow (by omega))
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  simpa using Rat.mul_lt_mul_of_pos_left h1 (rat_zpow_pos e1)

theorem rat_pow2_mul (k : Nat) (e : Int) : ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ ((k : Int) + e) := by
  rw [show ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k from Rat.natCast_pow 2 k, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]

theorem minExponent_eq (f : Format) : f.minExponent = emin f - (f.mantissaBitsWithoutImplicit : Int) := by
  unfold Format.minExponent emin Format.exponentBias Format.mantissaBits
  have : 1 ≤ 2 ^ (f.exponentBits - 1) := Nat.one_le_two_pow
  have : ((2 ^ (f.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (f.exponentBits - 1) := by simp
  omega

theorem bias_pos (f : Format) : 1 ≤ f.exponentBias := by
  unfold Format.exponentBias
  have : 2 ≤ 2 ^ (f.exponentBits - 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by have := f.he; omega : 1 ≤ f.exponentBits - 1)
  omega

theorem two_pow_expBits (f : Format) : 2 ^ f.exponentBits = 2 * (f.exponentBias + 1) := by
  unfold Format.exponentBias; have : 1 ≤ 2 ^ (f.exponentBits - 1) := Nat.one_le_two_pow
  have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by rw [← Nat.pow_succ']; congr 1; have := f.he; omega
  omega

theorem two_pow_mantBits (f : Format) : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
  unfold Format.mantissaBits; rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]

theorem neg_one_toNat (n : Nat) (hn : 0 < n) : (-1#n).toNat = 2 ^ n - 1 := by
  have : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  simp [BitVec.toNat_neg, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ n)]

theorem minNormal_pos (f : Format) : (0 : Rat) < minNormal f := rat_zpow_pos _
theorem minNormal_le_one (f : Format) : minNormal f ≤ 1 := by
  unfold minNormal emin; have := bias_pos f; simpa using rat_zpow_mono (e1 := 1 - (f.exponentBias : Int)) (e2 := 0) (by omega)
theorem afterTinyBound_lt_minNormal (f : Format) : afterTinyBound f < minNormal f := by
  unfold afterTinyBound; have := rat_zpow_pos (f.minExponent - 1); grind
theorem afterTinyBound_pos (f : Format) : (0 : Rat) < afterTinyBound f := by
  unfold afterTinyBound minNormal; have := minExponent_eq f
  have := rat_zpow_strictMono (by have := f.hm; omega : f.minExponent - 1 < emin f); grind
theorem halfMaxUlp_pos (f : Format) : (0 : Rat) < halfMaxUlp f := rat_zpow_pos _

theorem one_lt_maxFinite (f : Format) : (1 : Rat) < maxFinite f := by
  unfold maxFinite emax; have := bias_pos f; have := f.hm; have := two_pow_mantBits f
  have : 2 ≤ 2 ^ f.mantissaBitsWithoutImplicit := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.hm
  have hmul := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega : 2 ^ f.mantissaBitsWithoutImplicit < 2 ^ f.mantissaBits - 1))
    (rat_zpow_pos ((f.exponentBias : Int) - (f.mantissaBitsWithoutImplicit : Int)))
  rw [rat_pow2_mul] at hmul
  have : (1 : Rat) ≤ (2 : Rat) ^ ((f.mantissaBitsWithoutImplicit : Int) + ((f.exponentBias : Int) - (f.mantissaBitsWithoutImplicit : Int))) := by
    simpa using rat_zpow_mono (e1 := 0) (by omega)
  grind

/-! ### Bit-Field Packing & Decoder Primitives -/

def packBits (f : Format) (s : Bool) (e : BitVec f.exponentBits) (m : BitVec f.mantissaBitsWithoutImplicit) : Bits f :=
  ⟨packComponents f (if s then .negative else .positive) e m⟩

theorem packComponents_msb (f : Format) (sg : UnpackedFloat.Sign)
    (e : BitVec f.exponentBits) (m : BitVec f.mantissaBitsWithoutImplicit) :
    (packComponents f sg e m).msb = (sg == .negative) := by
  unfold packComponents; rw [BitVec.msb_eq_getLsbD_last]
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  simp only [BitVec.getLsbD_append, show ¬ (f.numBits - 1 < f.mantissaBitsWithoutImplicit) by omega,
    show ¬ (f.numBits - 1 - f.mantissaBitsWithoutImplicit < f.exponentBits) by omega,
    show f.numBits - 1 - f.mantissaBitsWithoutImplicit - f.exponentBits = 0 by omega, ↓reduceIte]
  cases sg <;> decide

theorem packBits_fields (f : Format) (s : Bool) (e : BitVec f.exponentBits) (m : BitVec f.mantissaBitsWithoutImplicit) :
    (packBits f s e m).sign = s ∧ (packBits f s e m).exp = e ∧ (packBits f s e m).mant = m :=
  ⟨by unfold packBits Bits.sign; rw [packComponents_msb]; cases s <;> rfl, unpackExponent_packComponents, unpackMantissa_packComponents⟩

theorem bits_ext_fields {f : Format} {a b : Bits f} (hs : a.sign = b.sign) (he : a.exp = b.exp) (hm : a.mant = b.mant) : a = b := by
  cases a; cases b; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  by_cases h1 : i < f.mantissaBitsWithoutImplicit
  · simpa [Bits.mant, unpackMantissa, BitVec.getLsbD_extractLsb', h1] using congrArg (·.getLsbD i) hm
  · by_cases h2 : i < f.mantissaBitsWithoutImplicit + f.exponentBits
    · simpa [Bits.exp, unpackExponent, BitVec.getLsbD_extractLsb', show i - f.mantissaBitsWithoutImplicit < f.exponentBits by omega,
        show f.mantissaBitsWithoutImplicit + (i - f.mantissaBitsWithoutImplicit) = i by omega] using congrArg (·.getLsbD (i - f.mantissaBitsWithoutImplicit)) he
    · rw [show i = f.numBits - 1 by omega]; simpa [Bits.sign, BitVec.msb_eq_getLsbD_last] using hs

theorem bits_signMask_getLsbD (f : Format) (i : Nat) :
    (Bits.signMask f).raw.getLsbD i = decide (i = f.numBits - 1) := by
  unfold Bits.signMask; have : 0 < f.numBits := by unfold Format.numBits; omega
  rw [BitVec.getLsbD_intMin]
  by_cases hi : i = f.numBits - 1
  · subst hi; simp; omega
  · simp [hi]; omega

private theorem exp_zero_ne_neg_one (f : Format) : (0#f.exponentBits) ≠ -1#_ := fun h => by
  have := congrArg BitVec.toNat h; have hhe := f.he
  rw [BitVec.toNat_ofNat, Nat.zero_mod, neg_one_toNat _ (by omega)] at this
  have : 2 ^ f.exponentBits ≥ 4 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hhe
  omega

theorem bits_zero_fields (f : Format) (s : Bool) :
    (Bits.zero f s).sign = s ∧ (Bits.zero f s).exp = 0#_ ∧ (Bits.zero f s).mant = 0#_ := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl; have := f.he; have := f.hm
  cases s
  · exact ⟨by simp [Bits.zero, Bits.sign], BitVec.eq_of_getLsbD_eq fun _ _ => by simp [Bits.zero, Bits.exp, unpackExponent],
           BitVec.eq_of_getLsbD_eq fun _ _ => by simp [Bits.zero, Bits.mant, unpackMantissa]⟩
  · exact ⟨by simp [Bits.zero, Bits.sign, BitVec.msb_eq_getLsbD_last, bits_signMask_getLsbD],
           BitVec.eq_of_getLsbD_eq fun i hi => by simp [Bits.zero, Bits.exp, unpackExponent, BitVec.getLsbD_extractLsb', bits_signMask_getLsbD, show f.mantissaBitsWithoutImplicit + i ≠ f.numBits - 1 by omega],
           BitVec.eq_of_getLsbD_eq fun i hi => by simp [Bits.zero, Bits.mant, unpackMantissa, BitVec.getLsbD_extractLsb', bits_signMask_getLsbD, show i ≠ f.numBits - 1 by omega]⟩

theorem bits_inf_fields (f : Format) (s : Bool) :
    (Bits.inf f s).sign = s ∧ (Bits.inf f s).exp = -1#_ ∧ (Bits.inf f s).mant = 0#_ := by
  unfold Bits.inf packedInfinity
  have hall : BitVec.allOnes f.exponentBits = -1#_ := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes, neg_one_toNat f.exponentBits (by have := f.he; omega)])
  simpa [packBits, hall] using packBits_fields f s (BitVec.allOnes f.exponentBits) 0#_

theorem bits_neg_fields {f : Format} (a : Bits f) :
    a.neg.sign = !a.sign ∧ a.neg.exp = a.exp ∧ a.neg.mant = a.mant := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  exact ⟨by simp [Bits.neg, Bits.sign, BitVec.msb_eq_getLsbD_last, bits_signMask_getLsbD],
         BitVec.eq_of_getLsbD_eq fun i hi => by simp [Bits.neg, Bits.exp, unpackExponent, BitVec.getLsbD_extractLsb', bits_signMask_getLsbD, show f.mantissaBitsWithoutImplicit + i ≠ f.numBits - 1 by omega],
         BitVec.eq_of_getLsbD_eq fun i hi => by simp [Bits.neg, Bits.mant, unpackMantissa, BitVec.getLsbD_extractLsb', bits_signMask_getLsbD, show i ≠ f.numBits - 1 by omega]⟩

theorem bits_val_zero (f : Format) (s : Bool) : (Bits.zero f s).val = .fin s 0 := by
  obtain ⟨hs, he, hm⟩ := bits_zero_fields f s; simp [Bits.val, hs, he, hm, exp_zero_ne_neg_one f]
theorem bits_val_inf (f : Format) (s : Bool) : (Bits.inf f s).val = .inf s := by
  obtain ⟨hs, he, hm⟩ := bits_inf_fields f s; simp [Bits.val, hs, he, hm]
theorem bits_normVal?_zero (f : Format) (s : Bool) : (Bits.zero f s).normVal? = some (.fin s 0) := by
  obtain ⟨hs, he, hm⟩ := bits_zero_fields f s; simp [Bits.normVal?, hs, he, hm, exp_zero_ne_neg_one f]
theorem bits_normVal?_inf (f : Format) (s : Bool) : (Bits.inf f s).normVal? = some (.inf s) := by
  obtain ⟨hs, he, hm⟩ := bits_inf_fields f s; simp [Bits.normVal?, hs, he, hm]

theorem bits_normVal?_eq_none_iff_isSubnormal {f : Format} (a : Bits f) :
    a.normVal? = none ↔ a.isSubnormal = true := by
  unfold Bits.normVal? Bits.isSubnormal
  by_cases h1 : a.exp == -1#_
  · have h2 : (a.exp == 0#_) = false := by rw [beq_iff_eq.mp h1, beq_eq_false_iff_ne]; exact (exp_zero_ne_neg_one f).symm
    simp [h1, h2]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : a.exp == 0#_
    · simp only [h2, ↓reduceIte, Bool.true_and]
      by_cases hm : a.mant == 0#_
      · simp [beq_iff_eq.mp hm]
      · simp [hm, beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hm)]
    · simp [h2]

theorem bits_val_of_normVal?_eq_some {f : Format} {a : Bits f} {v : Val} (h : a.normVal? = some v) : a.val = v := by
  unfold Bits.normVal? at h; unfold Bits.val
  split at h
  · rename_i h1; simp [h1] at h ⊢; exact h
  · rename_i h1; simp only [h1]; split at h
    · rename_i h2; split at h
      · rename_i h3; simp only [Option.some.injEq] at h; subst h; simp [h2, beq_iff_eq.mp h3]
      · cases h
    · rename_i h2; simp only [Option.some.injEq] at h; subst h; simp [h2]

theorem bits_toRat?_eq_some_iff {f : Format} {a : Bits f} {q : Rat} : a.toRat? = some q ↔ a.val = .fin a.sign q := by
  unfold Bits.toRat?
  have hsign : ∀ s q', a.val = .fin s q' → s = a.sign := fun s q' hv => by
    unfold Bits.val at hv; split at hv
    · split at hv <;> cases hv
    · cases hv; rfl
  cases hv : a.val with | nan | inf _ => simp | fin s q' => have hs := hsign s q' hv; subst hs; simp

theorem bits_toNormalRat?_eq_some_iff {f : Format} {a : Bits f} {q : Rat} :
    a.toNormalRat? = some q ↔ a.normVal? = some (.fin a.sign q) := by
  unfold Bits.toNormalRat?
  have hsign : ∀ s q', a.normVal? = some (.fin s q') → s = a.sign := fun s q' hv => by
    unfold Bits.normVal? at hv; split at hv
    · split at hv <;> cases hv
    · split at hv
      · split at hv <;> cases hv; rfl
      · cases hv; rfl
  cases hv : a.normVal? with | none => simp | some u => cases u with | nan | inf _ => simp | fin s q' => have hs := hsign s q' hv; subst hs; simp

theorem bits_val_flush_false {f : Format} (a : Bits f) : (a.flush false).val = a.val := by simp [Bits.flush]

theorem bits_val_flush_true {f : Format} (a : Bits f) : (a.flush true).val = NondetFlushFloat.flushVal a := by
  unfold Bits.flush NondetFlushFloat.flushVal
  cases hn : a.normVal? with
  | none => simp [(bits_normVal?_eq_none_iff_isSubnormal a).mp hn, bits_val_zero]
  | some v =>
    have hs : a.isSubnormal = false := by cases h : a.isSubnormal; rfl; rw [(bits_normVal?_eq_none_iff_isSubnormal a).mpr h] at hn; cases hn
    simp [hs, bits_val_of_normVal?_eq_some hn]

theorem bits_defaultNaN_isQNaN (f : Format) (s : Bool) : (ArchFloatCore.Bits.defaultNaN f s).isQNaN = true := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl; have hhm := f.hm
  obtain ⟨_, hinfE, _⟩ := bits_inf_fields f s
  have hqm : ∀ i, (ArchFloatCore.Bits.quietMask f).getLsbD i = decide (i = f.mantissaBitsWithoutImplicit - 1) := fun i => by
    unfold ArchFloatCore.Bits.quietMask; rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < f.numBits
    · by_cases hge : i ≥ f.mantissaBitsWithoutImplicit - 1
      · simp [hlt, BitVec.getLsbD_ofNat]
        by_cases heq : i = f.mantissaBitsWithoutImplicit - 1
        · subst heq; simp; omega
        · simp [heq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : i - (f.mantissaBitsWithoutImplicit - 1) ≠ 0))]
      · simp [hlt, hge, show i ≠ f.mantissaBitsWithoutImplicit - 1 by omega]
    · simp [hlt, show i ≠ f.mantissaBitsWithoutImplicit - 1 by omega]
  have hexp : (ArchFloatCore.Bits.defaultNaN f s).exp = -1#_ := BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [ArchFloatCore.Bits.defaultNaN, Bits.exp, unpackExponent, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hqm,
      show f.mantissaBitsWithoutImplicit + i ≠ f.mantissaBitsWithoutImplicit - 1 by omega, decide_false, Bool.or_false]
    simpa [Bits.exp, unpackExponent, BitVec.getLsbD_extractLsb', hi] using congrArg (·.getLsbD i) hinfE
  have hmsb : (ArchFloatCore.Bits.defaultNaN f s).mant.msb = true := by
    rw [BitVec.msb_eq_getLsbD_last]; simp [ArchFloatCore.Bits.defaultNaN, Bits.mant, unpackMantissa, hqm, show f.mantissaBitsWithoutImplicit - 1 < f.mantissaBitsWithoutImplicit by omega]
  have hmantNe : (ArchFloatCore.Bits.defaultNaN f s).mant ≠ 0#_ := fun h => by have := congrArg BitVec.msb h; simp [hmsb] at this
  simp [Bits.isQNaN, Bits.isNaN, hexp, hmsb, hmantNe]

def SpecEnum.qnan {f : Format} : SpecEnum (Bits f) NondetFloatCore.qnan where
  toSpecTest := SpecTest.qnan
  exact? := none
  exact_iff _ h := by cases h
  samples := [ArchFloatCore.Bits.defaultNaN f false, ArchFloatCore.Bits.defaultNaN f true]
  samples_sound r hr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; unfold NondetFloatCore.qnan; rw [wpAllows_forall]
    rcases hr with rfl | rfl <;> exact bits_defaultNaN_isQNaN f _

/-! ### Magnitude Indexing (`magBits`, `magVal`) & Strict Monotonicity -/

def infMag (f : Format) : Nat := (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit
def maxFinMag (f : Format) : Nat := infMag f - 1
def minNormalMag (f : Format) : Nat := 2 ^ f.mantissaBitsWithoutImplicit
theorem minNormalMag_pos (f : Format) : 0 < minNormalMag f := Nat.two_pow_pos _

theorem minNormalMag_le_maxFinMag (f : Format) : minNormalMag f ≤ maxFinMag f := by
  unfold minNormalMag maxFinMag infMag
  have h4 : 4 ≤ 2 ^ f.exponentBits := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have := Nat.mul_le_mul_right (2 ^ f.mantissaBitsWithoutImplicit) (by omega : 3 ≤ 2 ^ f.exponentBits - 1); omega

def magBits (f : Format) (s : Bool) (k : Nat) : Bits f :=
  let m := 2 ^ f.mantissaBitsWithoutImplicit
  packBits f s (BitVec.ofNat f.exponentBits (k / m)) (BitVec.ofNat f.mantissaBitsWithoutImplicit (k % m))

def magVal (f : Format) (k : Nat) : Rat :=
  let e := k / 2 ^ f.mantissaBitsWithoutImplicit; let mant := k % 2 ^ f.mantissaBitsWithoutImplicit
  if e == 0 then (mant : Rat) * (2 : Rat) ^ f.minExponent
  else ((2 ^ f.mantissaBitsWithoutImplicit + mant : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)

theorem magBits_exp_lt {f : Format} {k : Nat} (hk : k ≤ maxFinMag f) :
    k / 2 ^ f.mantissaBitsWithoutImplicit < 2 ^ f.exponentBits - 1 := by
  unfold maxFinMag infMag at hk; have hm := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have h4 : 4 ≤ 2 ^ f.exponentBits := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  have := Nat.mul_pos (by omega : 0 < 2 ^ f.exponentBits - 1) hm
  exact (Nat.div_lt_iff_lt_mul hm).mpr (by omega)

theorem magBits_fields {f : Format} (s : Bool) {k : Nat} (hk : k ≤ maxFinMag f) :
    (magBits f s k).sign = s ∧
    (magBits f s k).exp.toNat = k / 2 ^ f.mantissaBitsWithoutImplicit ∧
    (magBits f s k).mant.toNat = k % 2 ^ f.mantissaBitsWithoutImplicit := by
  unfold magBits; obtain ⟨hs, he, hm⟩ := packBits_fields f s _ _
  exact ⟨hs, by rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (magBits_exp_lt hk) (Nat.sub_le _ _))],
         by rw [hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt k (Nat.two_pow_pos _))]⟩

theorem magBits_val {f : Format} (s : Bool) {k : Nat} (hk : k ≤ maxFinMag f) :
    (magBits f s k).val = .fin s (if s then -magVal f k else magVal f k) := by
  obtain ⟨hs, he, hm⟩ := magBits_fields s hk; have hltE := magBits_exp_lt hk; have hhe := f.he
  have hne : (magBits f s k).exp ≠ -1#_ := fun h => by have := congrArg BitVec.toNat h; rw [he, neg_one_toNat _ (by omega)] at this; omega
  have hbeq0 : ((magBits f s k).exp == 0#_) = (k / 2 ^ f.mantissaBitsWithoutImplicit == 0) := by
    cases h : (k / 2 ^ f.mantissaBitsWithoutImplicit == 0)
    · rw [beq_eq_false_iff_ne] at h ⊢; exact fun h0 => h (by rw [← he, h0]; rfl)
    · rw [beq_iff_eq] at h ⊢; exact BitVec.eq_of_toNat_eq (by rw [he, h]; rfl)
  unfold Bits.val magVal; simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hs, he, hm, hbeq0]

theorem magBits_toRat? {f : Format} (s : Bool) {k : Nat} (hk : k ≤ maxFinMag f) :
    (magBits f s k).toRat? = some (if s then -magVal f k else magVal f k) := by simp [Bits.toRat?, magBits_val s hk]

theorem magBits_normVal? {f : Format} (s : Bool) {k : Nat}
    (hk : k = 0 ∨ (minNormalMag f ≤ k ∧ k ≤ maxFinMag f)) :
    (magBits f s k).normVal? = some (.fin s (if s then -magVal f k else magVal f k)) := by
  have hkLe := hk.elim (· ▸ Nat.zero_le _) (·.2)
  obtain ⟨hs, he, hm⟩ := magBits_fields s hkLe; have hltE := magBits_exp_lt hkLe; have hhe := f.he
  have hne : (magBits f s k).exp ≠ -1#_ := fun h => by have := congrArg BitVec.toNat h; rw [he, neg_one_toNat _ (by omega)] at this; omega
  rcases hk with rfl | hnorm
  · have he0 : (magBits f s 0).exp = 0#_ := BitVec.eq_of_toNat_eq (by rw [he]; simp)
    have hm0 : (magBits f s 0).mant = 0#_ := BitVec.eq_of_toNat_eq (by rw [hm]; simp)
    simp [Bits.normVal?, magVal, he0, hm0, beq_eq_false_iff_ne.mpr (exp_zero_ne_neg_one f), hs]
  · have hePos : 0 < k / 2 ^ f.mantissaBitsWithoutImplicit := Nat.div_pos hnorm.1 (Nat.two_pow_pos _)
    have heNe0 : (magBits f s k).exp ≠ 0#_ := fun h => by have := congrArg BitVec.toNat h; rw [he, BitVec.toNat_ofNat, Nat.zero_mod] at this; omega
    simp [Bits.normVal?, magVal, beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heNe0, beq_eq_false_iff_ne.mpr (by omega : k / 2 ^ f.mantissaBitsWithoutImplicit ≠ 0), hs, he, hm]

theorem magBits_toNormalRat? {f : Format} (s : Bool) {k : Nat}
    (hk : k = 0 ∨ (minNormalMag f ≤ k ∧ k ≤ maxFinMag f)) :
    (magBits f s k).toNormalRat? = some (if s then -magVal f k else magVal f k) := by simp [Bits.toNormalRat?, magBits_normVal? s hk]

theorem magBits_zero (f : Format) (s : Bool) : magBits f s 0 = Bits.zero f s := by
  obtain ⟨hs1, he1, hm1⟩ := magBits_fields s (Nat.zero_le (maxFinMag f)); obtain ⟨hs2, he2, hm2⟩ := bits_zero_fields f s
  exact bits_ext_fields (hs1.trans hs2.symm) (BitVec.eq_of_toNat_eq (by rw [he1, he2]; simp)) (BitVec.eq_of_toNat_eq (by rw [hm1, hm2]; simp))

theorem magBits_neg {f : Format} (s : Bool) {k : Nat} (hk : k ≤ maxFinMag f) : (magBits f s k).neg = magBits f (!s) k := by
  obtain ⟨hs1, he1, hm1⟩ := bits_neg_fields (magBits f s k)
  obtain ⟨hs2, he2, hm2⟩ := magBits_fields s hk; obtain ⟨hs3, he3, hm3⟩ := magBits_fields (!s) hk
  exact bits_ext_fields (by rw [hs1, hs2, hs3]) (BitVec.eq_of_toNat_eq (by rw [he1, he2, he3])) (BitVec.eq_of_toNat_eq (by rw [hm1, hm2, hm3]))

theorem magVal_zero (f : Format) : magVal f 0 = 0 := by simp [magVal]

theorem magVal_minNormal (f : Format) : magVal f (minNormalMag f) = minNormal f := by
  unfold magVal minNormalMag minNormal emin
  rw [Nat.div_self (Nat.two_pow_pos _), Nat.mod_self]
  simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.add_zero]; rw [rat_pow2_mul]; congr 1; omega

theorem magVal_maxFin (f : Format) : magVal f (maxFinMag f) = maxFinite f := by
  unfold magVal maxFinMag infMag maxFinite emax; have hm := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have h4 : 4 ≤ 2 ^ f.exponentBits := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  have hdecomp : (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit - 1 =
      (2 ^ f.exponentBits - 2) * 2 ^ f.mantissaBitsWithoutImplicit + (2 ^ f.mantissaBitsWithoutImplicit - 1) := by
    have : (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit =
        (2 ^ f.exponentBits - 2) * 2 ^ f.mantissaBitsWithoutImplicit + 2 ^ f.mantissaBitsWithoutImplicit := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  rw [show ((2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit - 1) / 2 ^ f.mantissaBitsWithoutImplicit = 2 ^ f.exponentBits - 2 by
        rw [hdecomp, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega)]; omega,
      show ((2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit - 1) % 2 ^ f.mantissaBitsWithoutImplicit = 2 ^ f.mantissaBitsWithoutImplicit - 1 by
        rw [hdecomp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]]
  simp only [beq_eq_false_iff_ne.mpr (by omega : 2 ^ f.exponentBits - 2 ≠ 0), Bool.false_eq_true, ↓reduceIte]
  have := two_pow_mantBits f; have := two_pow_expBits f
  rw [show 2 ^ f.mantissaBitsWithoutImplicit + (2 ^ f.mantissaBitsWithoutImplicit - 1) = 2 ^ f.mantissaBits - 1 by omega,
      show ((2 ^ f.exponentBits - 2 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = (f.exponentBias : Int) - f.mantissaBitsWithoutImplicit by omega]

theorem magVal_nonneg (f : Format) (k : Nat) : (0 : Rat) ≤ magVal f k := by
  unfold magVal; dsimp only; split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))

theorem magVal_strictMono {f : Format} {k1 k2 : Nat} (h : k1 < k2) : magVal f k1 < magVal f k2 := by
  unfold magVal; dsimp only; let m := 2 ^ f.mantissaBitsWithoutImplicit; have hm := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  let e1 := k1 / m; let r1 := k1 % m; let e2 := k2 / m; let r2 := k2 % m
  change (if (e1 == 0) = true then (r1 : Rat) * (2 : Rat) ^ f.minExponent
    else ((m + r1 : Nat) : Rat) * (2 : Rat) ^ ((e1 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)) <
    (if (e2 == 0) = true then (r2 : Rat) * (2 : Rat) ^ f.minExponent
    else ((m + r2 : Nat) : Rat) * (2 : Rat) ^ ((e2 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
  have hr1 : r1 < m := Nat.mod_lt k1 hm; have hr2 : r2 < m := Nat.mod_lt k2 hm
  have hk1 : k1 = e1 * m + r1 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k1 m).symm
  have hk2 : k2 = e2 * m + r2 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k2 m).symm
  have heLe : e1 ≤ e2 := Nat.div_le_div_right (Nat.le_of_lt h)
  by_cases heq : e1 = e2
  · have hrLt : r1 < r2 := by have : e1 * m + r1 < e2 * m + r2 := (by omega); rw [heq] at this; omega
    by_cases he10 : e1 = 0
    · simp only [he10, heq.symm.trans he10, beq_self_eq_true, ↓reduceIte]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hrLt) (rat_zpow_pos _)
    · simp only [beq_eq_false_iff_ne.mpr he10, beq_eq_false_iff_ne.mpr (by omega : e2 ≠ 0), Bool.false_eq_true, ↓reduceIte]
      rw [show (e2 : Int) = (e1 : Int) from congrArg Int.ofNat heq.symm]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (Nat.add_lt_add_left hrLt m)) (rat_zpow_pos _)
  · have heLt : e1 < e2 := by omega
    simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le e1) heLt)), Bool.false_eq_true, ↓reduceIte]
    have hcoeff : (m : Rat) ≤ ((m + r2 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    by_cases he10 : e1 = 0
    · simp only [he10, beq_self_eq_true, ↓reduceIte]
      have h1 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hr1) (rat_zpow_pos f.minExponent)
      have hpow : (2 : Rat) ^ f.minExponent ≤ (2 : Rat) ^ ((e2 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) :=
        rat_zpow_mono (by rw [minExponent_eq]; unfold emin; omega)
      have := Rat.mul_le_mul_of_nonneg_right hcoeff (Rat.le_of_lt (rat_zpow_pos f.minExponent))
      have := Rat.mul_le_mul_of_nonneg_left hpow (Rat.natCast_nonneg (a := m + r2)); grind
    · simp only [beq_eq_false_iff_ne.mpr he10, Bool.false_eq_true, ↓reduceIte]
      have h1 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega : m + r1 < 2 * m))
        (rat_zpow_pos ((e1 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
      have h2 : ((2 * m : Nat) : Rat) * (2 : Rat) ^ ((e1 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) =
          (m : Rat) * (2 : Rat) ^ (((e1 + 1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) := by
        rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = (2 : Rat) from rfl,
            show ((e1 + 1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = 1 + ((e1 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) by omega,
            Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_one]; grind
      have hpow : (2 : Rat) ^ (((e1 + 1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) ≤
          (2 : Rat) ^ ((e2 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) := rat_zpow_mono (by omega)
      have := Rat.mul_le_mul_of_nonneg_right hcoeff (Rat.le_of_lt (rat_zpow_pos (((e1 + 1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)))
      have := Rat.mul_le_mul_of_nonneg_left hpow (Rat.natCast_nonneg (a := m + r2)); grind

theorem magVal_mono {f : Format} {k1 k2 : Nat} (h : k1 ≤ k2) : magVal f k1 ≤ magVal f k2 :=
  if heq : k1 = k2 then heq ▸ Rat.le_refl else Rat.le_of_lt (magVal_strictMono (by omega))
theorem magVal_pos {f : Format} {k : Nat} (hk : 0 < k) : (0 : Rat) < magVal f k := by rw [← magVal_zero f]; exact magVal_strictMono hk
theorem magVal_inj {f : Format} {k1 k2 : Nat} (h : magVal f k1 = magVal f k2) : k1 = k2 := by
  by_cases h1 : k1 < k2; have := magVal_strictMono (f := f) h1; grind
  by_cases h2 : k2 < k1; have := magVal_strictMono (f := f) h2; grind; omega

theorem magBits_of_fin {f : Format} {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    ∃ k ≤ maxFinMag f, a = magBits f s k ∧ q = if s then -magVal f k else magVal f k := by
  unfold Bits.val at h; split at h
  · split at h <;> cases h
  · rename_i hne; have hne' := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hne); have hhe := f.he
    have hltE : a.exp.toNat < 2 ^ f.exponentBits - 1 := by
      have := a.exp.isLt
      have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := fun heq => hne' (BitVec.eq_of_toNat_eq (by rw [heq, neg_one_toNat _ (by omega)]))
      omega
    have hm := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; have hltM := a.mant.isLt
    let k := a.exp.toNat * 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat
    have hkLe : k ≤ maxFinMag f := by
      unfold maxFinMag infMag
      have := Nat.mul_le_mul_right (2 ^ f.mantissaBitsWithoutImplicit) (by omega : a.exp.toNat + 1 ≤ 2 ^ f.exponentBits - 1)
      rw [Nat.succ_mul] at this; omega
    have hkDiv : k / 2 ^ f.mantissaBitsWithoutImplicit = a.exp.toNat := by
      show (a.exp.toNat * 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat) / 2 ^ f.mantissaBitsWithoutImplicit = a.exp.toNat
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hltM]; omega
    have hkMod : k % 2 ^ f.mantissaBitsWithoutImplicit = a.mant.toNat := by
      show (a.exp.toNat * 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat) % 2 ^ f.mantissaBitsWithoutImplicit = a.mant.toNat
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltM]
    cases h; obtain ⟨hs', he', hm'⟩ := magBits_fields a.sign hkLe
    have haEq : a = magBits f a.sign k := bits_ext_fields hs'.symm (BitVec.eq_of_toNat_eq (by rw [he', hkDiv])) (BitVec.eq_of_toNat_eq (by rw [hm', hkMod]))
    have hv := magBits_val a.sign hkLe; rw [← haEq] at hv; unfold Bits.val at hv; simp only [hne, Bool.false_eq_true, ↓reduceIte, Val.fin.injEq] at hv
    exact ⟨k, hkLe, haEq, hv.2⟩

theorem magBits_of_normFin {f : Format} {a : Bits f} {s : Bool} {q : Rat} (h : a.normVal? = some (.fin s q)) :
    ∃ k, (k = 0 ∨ (minNormalMag f ≤ k ∧ k ≤ maxFinMag f)) ∧
      a = magBits f s k ∧ q = if s then -magVal f k else magVal f k := by
  obtain ⟨k, hkLe, ha, hq⟩ := magBits_of_fin (bits_val_of_normVal?_eq_some h)
  refine ⟨k, ?_, ha, hq⟩; by_cases h0 : k = 0; · exact Or.inl h0
  refine Or.inr ⟨?_, hkLe⟩
  by_cases hlt : k < minNormalMag f
  · exfalso; obtain ⟨_, he, hm⟩ := magBits_fields s hkLe; rw [← ha] at he hm
    have he0 : a.exp = 0#_ := BitVec.eq_of_toNat_eq (by rw [he, Nat.div_eq_of_lt (show k < 2 ^ f.mantissaBitsWithoutImplicit from hlt)]; rfl)
    have hmNe0 : a.mant ≠ 0#_ := fun h0' => by
      have := congrArg BitVec.toNat h0'; rw [hm, Nat.mod_eq_of_lt (show k < 2 ^ f.mantissaBitsWithoutImplicit from hlt)] at this; simp at this; omega
    rw [(bits_normVal?_eq_none_iff_isSubnormal a).mpr (by simp [Bits.isSubnormal, he0, hmNe0])] at h; cases h
  · omega

theorem bits_val_inj_nonNaN {f : Format} {a b : Bits f} (heq : a.val = b.val) (hnn : a.val ≠ .nan) : a = b := by
  cases ha : a.val with
  | nan => exact absurd ha hnn
  | inf s =>
    rw [ha] at heq
    have hinf : ∀ x : Bits f, x.val = .inf s → x = Bits.inf f s := fun x hx => by
      unfold Bits.val at hx; split at hx
      · rename_i h1; split at hx
        · rename_i h2; cases hx; obtain ⟨hs', he', hm'⟩ := bits_inf_fields f x.sign
          exact bits_ext_fields hs'.symm ((beq_iff_eq.mp h1).trans he'.symm) ((beq_iff_eq.mp h2).trans hm'.symm)
        · cases hx
      · cases hx
    rw [hinf a ha, hinf b heq.symm]
  | fin s q =>
    rw [ha] at heq; obtain ⟨ka, _, rfl, hqa⟩ := magBits_of_fin ha; obtain ⟨kb, _, rfl, hqb⟩ := magBits_of_fin heq.symm
    rw [magVal_inj (by cases s <;> grind : magVal f ka = magVal f kb)]

theorem bits_toRat?_eq_zero_iff {f : Format} {a : Bits f} :
    a.toRat? = some 0 ↔ a = Bits.zero f false ∨ a = Bits.zero f true := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp [Bits.toRat?, bits_val_zero]⟩
  have hv := bits_toRat?_eq_some_iff.mp h
  cases hs : a.sign <;> (rw [hs] at hv)
  · exact Or.inl (bits_val_inj_nonNaN (by rw [hv, bits_val_zero]) (by rw [hv]; simp))
  · exact Or.inr (bits_val_inj_nonNaN (by rw [hv, bits_val_zero]) (by rw [hv]; simp))

theorem bits_toRat?_inj_nonzero {f : Format} {a b : Bits f} {q : Rat}
    (hq : q ≠ 0) (ha : a.toRat? = some q) (hb : b.toRat? = some q) : a = b := by
  have hva := bits_toRat?_eq_some_iff.mp ha; have hvb := bits_toRat?_eq_some_iff.mp hb
  obtain ⟨ka, _, _, hqa⟩ := magBits_of_fin hva; obtain ⟨kb, _, _, hqb⟩ := magBits_of_fin hvb
  have hsignEq : a.sign = b.sign := by
    have := magVal_nonneg f ka; have := magVal_nonneg f kb
    cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at hqa hqb <;> grind
  rw [hsignEq] at hva; exact bits_val_inj_nonNaN (hva.trans hvb.symm) (by rw [hva]; simp)

theorem magBits_parity_succ {f : Format} (s : Bool) {k : Nat} (hk : k + 1 ≤ maxFinMag f) :
    (magBits f s k).mant.toNat % 2 + (magBits f s (k + 1)).mant.toNat % 2 = 1 := by
  obtain ⟨_, _, hm1⟩ := magBits_fields s (Nat.le_of_lt (Nat.lt_of_succ_le hk)); obtain ⟨_, _, hm2⟩ := magBits_fields s hk
  have hdvd : 2 ∣ 2 ^ f.mantissaBitsWithoutImplicit := ⟨2 ^ (f.mantissaBitsWithoutImplicit - 1), by rw [← Nat.pow_succ']; congr 1; have := f.hm; omega⟩
  rw [hm1, hm2, Nat.mod_mod_of_dvd k hdvd, Nat.mod_mod_of_dvd (k + 1) hdvd]; omega

theorem representable_abs_le_maxFinite {f : Format} {q : Rat} (h : Representable f q) : q.abs ≤ maxFinite f := by
  rcases h with ⟨a, ha⟩; obtain ⟨k, hk, _, hq⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
  have : magVal f k ≤ maxFinite f := by rw [← magVal_maxFin f]; exact magVal_mono hk
  have := magVal_nonneg f k; cases a.sign <;> simp [hq] <;> grind [Rat.abs]

theorem normalRep_imp_representable {f : Format} {q : Rat} (h : NormalRep f q) : Representable f q :=
  let ⟨a, ha⟩ := h; ⟨a, by rw [bits_toRat?_eq_some_iff, bits_val_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff.mp ha)]⟩

/-! ### Binary Search `binSearchMax` -/

def binSearchMax (lo hi : Nat) (p : Nat → Bool) : Nat :=
  if h : lo < hi then let mid := lo + (hi - lo + 1) / 2; if p mid then binSearchMax mid hi p else binSearchMax lo (mid - 1) p
  else lo
termination_by hi - lo

theorem binSearchMax_bounds (lo hi : Nat) (p : Nat → Bool) (_hle : lo ≤ hi) :
    lo ≤ binSearchMax lo hi p ∧ binSearchMax lo hi p ≤ hi := by
  unfold binSearchMax; split
  · dsimp only; split
    · have := binSearchMax_bounds (lo + (hi - lo + 1) / 2) hi p (by omega); omega
    · have := binSearchMax_bounds lo (lo + (hi - lo + 1) / 2 - 1) p (by omega); omega
  · omega
termination_by hi - lo

theorem binSearchMax_true (lo hi : Nat) (p : Nat → Bool) (_hle : lo ≤ hi) (hlo : p lo = true) :
    p (binSearchMax lo hi p) = true := by
  unfold binSearchMax; split
  · dsimp only; split
    · rename_i hmid; exact binSearchMax_true _ hi p (by omega) hmid
    · exact binSearchMax_true lo _ p (by omega) hlo
  · exact hlo
termination_by hi - lo

theorem binSearchMax_next_false (lo hi : Nat) (p : Nat → Bool) (hle : lo ≤ hi) :
    binSearchMax lo hi p < hi → p (binSearchMax lo hi p + 1) = false := by
  unfold binSearchMax; split
  · dsimp only; split
    · exact binSearchMax_next_false _ hi p (by omega)
    · rename_i hmidF; have hb := binSearchMax_bounds lo (lo + (hi - lo + 1) / 2 - 1) p (by omega); intro _
      by_cases hlt' : binSearchMax lo (lo + (hi - lo + 1) / 2 - 1) p < lo + (hi - lo + 1) / 2 - 1
      · exact binSearchMax_next_false lo _ p (by omega) hlt'
      · rw [show binSearchMax lo (lo + (hi - lo + 1) / 2 - 1) p + 1 = lo + (hi - lo + 1) / 2 by omega]
        exact Bool.eq_false_iff.mpr hmidF
  · intro _; omega
termination_by hi - lo

theorem binSearchMax_gt_false {lo hi : Nat} {p : Nat → Bool} (hle : lo ≤ hi)
    (hanti : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → p b = true → p a = true)
    {k : Nat} (hk1 : binSearchMax lo hi p < k) (hk2 : k ≤ hi) : p k = false := by
  have hb := binSearchMax_bounds lo hi p hle; have hnext := binSearchMax_next_false lo hi p hle (by omega)
  cases hp : p k
  · rfl
  · have ht := hanti (binSearchMax lo hi p + 1) k (by omega) (by omega) hk2 hp; rw [hnext] at ht; cases ht

/-! ### $O(\text{numBits})$ Bracketing Oracles (`bracketRat`, `bracketSqrt`) -/

def bracketNonneg (f : Format) (normalOnly : Bool) (q : Rat) : Bits f × Bits f :=
  let kMax := maxFinMag f; let kMin := minNormalMag f
  if q ≤ 0 then (Bits.zero f false, Bits.zero f false)
  else if maxFinite f < q then let mx := magBits f false kMax; (mx, mx)
  else if normalOnly && decide (q < minNormal f) then (Bits.zero f false, magBits f false kMin)
  else
    let k := binSearchMax (if normalOnly then kMin else 0) kMax (fun j => decide (magVal f j ≤ q))
    let lo := magBits f false k; if magVal f k == q then (lo, lo) else (lo, magBits f false (k + 1))

def bracketRat (f : Format) (normalOnly : Bool) (q : Rat) : Bits f × Bits f :=
  if q < 0 then let (lo, hi) := bracketNonneg f normalOnly (-q); (hi.neg, lo.neg)
  else bracketNonneg f normalOnly q

def bracketSqrt (f : Format) (normalOnly : Bool) (x : Rat) : Bits f × Bits f :=
  let kMax := maxFinMag f; let kMin := minNormalMag f
  if x ≤ 0 then (Bits.zero f false, Bits.zero f false)
  else if maxFinite f * maxFinite f < x then let mx := magBits f false kMax; (mx, mx)
  else if normalOnly && decide (x < minNormal f * minNormal f) then (Bits.zero f false, magBits f false kMin)
  else
    let k := binSearchMax (if normalOnly then kMin else 0) kMax (fun j => decide (magVal f j * magVal f j ≤ x))
    let lo := magBits f false k; if magVal f k * magVal f k == x then (lo, lo) else (lo, magBits f false (k + 1))

def isRepresentable (f : Format) (q : Rat) : Bool := (bracketRat f false q).1.toRat? == some q
def isNormalRep (f : Format) (q : Rat) : Bool := (bracketRat f true q).1.toNormalRat? == some q

/-! ### Exact Bracketing & Representability Equivalence Theorems -/

theorem bracketNonneg_full_spec (f : Format) {q : Rat} (hq : 0 ≤ q) :
    ∃ kLo kHi : Nat, kLo ≤ kHi ∧ kHi ≤ maxFinMag f ∧
      (bracketNonneg f false q).1 = magBits f false kLo ∧
      (bracketNonneg f false q).2 = magBits f false kHi ∧
      (maxFinite f < q → kLo = maxFinMag f ∧ kHi = maxFinMag f) ∧
      (q ≤ maxFinite f →
        magVal f kLo ≤ q ∧ q ≤ magVal f kHi ∧
        (kLo = kHi ∧ magVal f kLo = q ∨ kHi = kLo + 1 ∧ magVal f kLo < q ∧ q < magVal f kHi)) := by
  unfold bracketNonneg; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : q ≤ 0
  · have hq0 : q = 0 := (by grind); subst hq0; have := one_lt_maxFinite f; simp only [Rat.le_refl, ↓reduceIte]
    exact ⟨0, 0, Nat.le_refl _, Nat.zero_le _, (magBits_zero f false).symm, (magBits_zero f false).symm,
      fun _ => by grind, fun _ => by simp [magVal_zero]⟩
  · simp only [h0, ↓reduceIte]
    by_cases hgt : maxFinite f < q
    · simp only [hgt, ↓reduceIte]
      exact ⟨maxFinMag f, maxFinMag f, Nat.le_refl _, Nat.le_refl _, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => by grind⟩
    · simp only [hgt, ↓reduceIte]
      let p : Nat → Bool := fun j => decide (magVal f j ≤ q)
      let k := binSearchMax 0 (maxFinMag f) p
      have hb := binSearchMax_bounds 0 (maxFinMag f) p (Nat.zero_le _)
      have hkle : magVal f k ≤ q := by simpa [p] using binSearchMax_true 0 (maxFinMag f) p (Nat.zero_le _) (by simp [p, magVal_zero, hq])
      by_cases heq : magVal f k == q
      · simp only [k, p] at heq; simp only [heq, ↓reduceIte]
        exact ⟨k, k, Nat.le_refl _, hb.2, rfl, rfl, fun _ => by grind, fun _ => ⟨hkle, by grind [beq_iff_eq.mp heq], Or.inl ⟨rfl, beq_iff_eq.mp heq⟩⟩⟩
      · simp only [k, p] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hlt : magVal f k < q := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq); grind
        have hkLtMax : k < maxFinMag f := by by_cases hmax : k = maxFinMag f; rw [hmax, magVal_maxFin] at hlt; grind; omega
        have hqLt : q < magVal f (k + 1) := by have : ¬ magVal f (k + 1) ≤ q := (by simpa [p] using binSearchMax_next_false 0 (maxFinMag f) p (Nat.zero_le _) hkLtMax); grind
        exact ⟨k, k + 1, by omega, by omega, rfl, rfl, fun _ => by grind, fun _ => ⟨hkle, Rat.le_of_lt hqLt, Or.inr ⟨rfl, hlt, hqLt⟩⟩⟩

theorem bracketNonneg_norm_spec (f : Format) {q : Rat} (hq : 0 ≤ q) :
    ∃ kLo kHi : Nat,
      (kLo = 0 ∨ (minNormalMag f ≤ kLo ∧ kLo ≤ maxFinMag f)) ∧
      (kHi = 0 ∨ (minNormalMag f ≤ kHi ∧ kHi ≤ maxFinMag f)) ∧
      kLo ≤ kHi ∧
      (bracketNonneg f true q).1 = magBits f false kLo ∧
      (bracketNonneg f true q).2 = magBits f false kHi ∧
      (maxFinite f < q → kLo = maxFinMag f ∧ kHi = maxFinMag f) ∧
      (q ≤ maxFinite f →
        magVal f kLo ≤ q ∧ q ≤ magVal f kHi ∧
        (kLo = kHi ∧ magVal f kLo = q ∨
          magVal f kLo < q ∧ q < magVal f kHi ∧
          ((kLo = 0 ∧ kHi = minNormalMag f) ∨ (minNormalMag f ≤ kLo ∧ kHi = kLo + 1)))) := by
  unfold bracketNonneg; simp only [Bool.true_and, ↓reduceIte]
  have hmnLe := minNormalMag_le_maxFinMag f
  by_cases h0 : q ≤ 0
  · have hq0 : q = 0 := (by grind); subst hq0; have := one_lt_maxFinite f; simp only [Rat.le_refl, ↓reduceIte]
    exact ⟨0, 0, Or.inl rfl, Or.inl rfl, Nat.le_refl _, (magBits_zero f false).symm, (magBits_zero f false).symm,
      fun _ => by grind, fun _ => by simp [magVal_zero]⟩
  · simp only [h0, ↓reduceIte]
    by_cases hgt : maxFinite f < q
    · simp only [hgt, ↓reduceIte]
      exact ⟨maxFinMag f, maxFinMag f, Or.inr ⟨hmnLe, Nat.le_refl _⟩, Or.inr ⟨hmnLe, Nat.le_refl _⟩,
        Nat.le_refl _, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => by grind⟩
    · simp only [hgt, ↓reduceIte]
      by_cases htiny : q < minNormal f
      · simp only [decide_eq_true htiny, ↓reduceIte]
        exact ⟨0, minNormalMag f, Or.inl rfl, Or.inr ⟨Nat.le_refl _, hmnLe⟩, Nat.zero_le _,
          (magBits_zero f false).symm, rfl, fun _ => by grind,
          fun _ => ⟨by rw [magVal_zero]; exact hq, by rw [magVal_minNormal]; exact Rat.le_of_lt htiny,
            Or.inr ⟨by rw [magVal_zero]; grind, by rw [magVal_minNormal]; exact htiny, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
      · simp only [decide_eq_false htiny, Bool.false_eq_true, ↓reduceIte]
        let p : Nat → Bool := fun j => decide (magVal f j ≤ q)
        let k := binSearchMax (minNormalMag f) (maxFinMag f) p
        have hb := binSearchMax_bounds (minNormalMag f) (maxFinMag f) p hmnLe
        have hkle : magVal f k ≤ q := by simpa [p] using binSearchMax_true (minNormalMag f) (maxFinMag f) p hmnLe (by simp [p, magVal_minNormal]; grind)
        by_cases heq : magVal f k == q
        · simp only [k, p] at heq; simp only [heq, ↓reduceIte]
          exact ⟨k, k, Or.inr hb, Or.inr hb, Nat.le_refl _, rfl, rfl, fun _ => by grind, fun _ => ⟨hkle, by grind [beq_iff_eq.mp heq], Or.inl ⟨rfl, beq_iff_eq.mp heq⟩⟩⟩
        · simp only [k, p] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte]
          have hlt : magVal f k < q := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq); grind
          have hkLtMax : k < maxFinMag f := by by_cases hmax : k = maxFinMag f; rw [hmax, magVal_maxFin] at hlt; grind; omega
          have hqLt : q < magVal f (k + 1) := by have : ¬ magVal f (k + 1) ≤ q := (by simpa [p] using binSearchMax_next_false (minNormalMag f) (maxFinMag f) p hmnLe hkLtMax); grind
          exact ⟨k, k + 1, Or.inr hb, Or.inr ⟨by omega, by omega⟩, by omega, rfl, rfl, fun _ => by grind,
            fun _ => ⟨hkle, Rat.le_of_lt hqLt, Or.inr ⟨hlt, hqLt, Or.inr ⟨hb.1, rfl⟩⟩⟩⟩

private theorem bracketsOn_neg_iff {P : Rat → Prop} (hNeg : ∀ y, P y ↔ P (-y)) (q rv : Rat) :
    BracketsOn P (· ≤ q) (q ≤ ·) rv ↔ BracketsOn P (· ≤ -q) (-q ≤ ·) (-rv) :=
  ⟨fun hB y hy => have ⟨h1, h2⟩ := hB (-y) ((hNeg y).mp hy); ⟨fun _ => by have := h2 (by grind); grind, fun _ => by have := h1 (by grind); grind⟩,
   fun hB y hy => have ⟨h1, h2⟩ := hB (-y) ((hNeg y).mp hy); ⟨fun _ => by have := h2 (by grind); grind, fun _ => by have := h1 (by grind); grind⟩⟩

theorem brackets_representable_iff (f : Format) (q : Rat) {r : Bits f} {rv : Rat}
    (hr : r.toRat? = some rv) :
    BracketsOn (Representable f) (· ≤ q) (q ≤ ·) rv ↔
      (bracketRat f false q).1.toRat? = some rv ∨ (bracketRat f false q).2.toRat? = some rv := by
  have hNonneg : ∀ q' : Rat, 0 ≤ q' → ∀ rv' : Rat, Representable f rv' →
      (BracketsOn (Representable f) (· ≤ q') (q' ≤ ·) rv' ↔
        (bracketNonneg f false q').1.toRat? = some rv' ∨ (bracketNonneg f false q').2.toRat? = some rv') := by
    intro q' hq' rv' hrv'
    obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, hOvf, hIn⟩ := bracketNonneg_full_spec f hq'
    have hLoMax := Nat.le_trans hLoHi hHiMax
    rw [show (bracketNonneg f false q').1.toRat? = some (magVal f kLo) by rw [hlo, magBits_toRat? false hLoMax]; simp,
        show (bracketNonneg f false q').2.toRat? = some (magVal f kHi) by rw [hhi, magBits_toRat? false hHiMax]; simp]
    simp only [Option.some.injEq]
    have hRepLo : Representable f (magVal f kLo) := ⟨magBits f false kLo, by rw [magBits_toRat? false hLoMax]; simp⟩
    have hRepHi : Representable f (magVal f kHi) := ⟨magBits f false kHi, by rw [magBits_toRat? false hHiMax]; simp⟩
    by_cases hgt : maxFinite f < q'
    · obtain ⟨rfl, rfl⟩ := hOvf hgt; rw [magVal_maxFin]
      refine ⟨fun hB => by have := (hB (maxFinite f) (by rw [← magVal_maxFin f]; exact hRepLo)).1 (Rat.le_of_lt hgt); have := representable_abs_le_maxFinite hrv'; grind [Rat.abs], ?_⟩
      rintro (rfl | rfl) y hy <;> exact ⟨fun _ => by have := representable_abs_le_maxFinite hy; grind [Rat.abs], fun _ => by have := representable_abs_le_maxFinite hy; grind [Rat.abs]⟩
    · obtain ⟨hLoLe, hLeHi, hCases⟩ := hIn (by grind)
      rcases hCases with ⟨rfl, hEq⟩ | ⟨rfl, hLoLt, hLtHi⟩
      · rw [hEq]
        refine ⟨fun hB => by have ⟨h1, h2⟩ := hB q' (by rw [← hEq]; exact hRepLo); have := h1 Rat.le_refl; have := h2 Rat.le_refl; exact Or.inl (by grind), ?_⟩
        rintro (rfl | rfl) _ _ <;> exact ⟨id, id⟩
      · refine ⟨fun hB => ?_, fun hEq y hy => ?_⟩
        · have h1 := (hB (magVal f kLo) hRepLo).1 hLoLe; have h2 := (hB (magVal f (kLo + 1)) hRepHi).2 hLeHi
          rcases hrv' with ⟨a, ha⟩; obtain ⟨ka, _, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
          have hrvEq : rv' = magVal f ka := by have := magVal_nonneg f kLo; have := magVal_nonneg f ka; cases hsa : a.sign <;> simp [hsa] at hqa <;> grind
          rw [hrvEq] at h1 h2 ⊢
          have hk1 : kLo ≤ ka := by by_cases h : ka < kLo; have := magVal_strictMono (f := f) h; grind; omega
          have hk2 : ka ≤ kLo + 1 := by by_cases h : kLo + 1 < ka; have := magVal_strictMono (f := f) h; grind; omega
          rcases (by omega : ka = kLo ∨ ka = kLo + 1) with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
        · have hGap : ∀ z, Representable f z → z ≤ magVal f kLo ∨ magVal f (kLo + 1) ≤ z := by
            rintro z ⟨a, ha⟩; obtain ⟨ka, _, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
            cases hsa : a.sign <;> simp [hsa] at hqa
            · rw [hqa]; by_cases hle : ka ≤ kLo; exact Or.inl (magVal_mono hle); exact Or.inr (magVal_mono (by omega))
            · have := magVal_nonneg f ka; have := magVal_nonneg f kLo; exact Or.inl (by grind)
          rcases hGap y hy with hle | hge <;> rcases hEq with rfl | rfl <;> grind
  unfold bracketRat
  by_cases hneg : q < 0
  · simp only [hneg, ↓reduceIte]
    have hNegRep : ∀ y, Representable f y ↔ Representable f (-y) := fun y =>
      have h1 : ∀ z, Representable f z → Representable f (-z) := fun z ⟨a, ha⟩ => by
        obtain ⟨k, hk, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
        exact ⟨magBits f (!a.sign) k, by rw [magBits_toRat? (!a.sign) hk]; cases hsa : a.sign <;> simp [hsa] at hqa ⊢ <;> grind⟩
      ⟨h1 y, fun h => by simpa using h1 (-y) h⟩
    rw [bracketsOn_neg_iff hNegRep, hNonneg (-q) (by grind) (-rv) ((hNegRep rv).mp ⟨r, hr⟩)]
    obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, _, _⟩ := bracketNonneg_full_spec f (by grind : 0 ≤ -q)
    have hLoMax := Nat.le_trans hLoHi hHiMax
    rw [show (bracketNonneg f false (-q)).1.toRat? = some (magVal f kLo) by rw [hlo, magBits_toRat? false hLoMax]; simp,
        show (bracketNonneg f false (-q)).2.toRat? = some (magVal f kHi) by rw [hhi, magBits_toRat? false hHiMax]; simp,
        show (bracketNonneg f false (-q)).1.neg.toRat? = some (-magVal f kLo) by rw [hlo, magBits_neg false hLoMax, Bool.not_false, magBits_toRat? true hLoMax]; simp,
        show (bracketNonneg f false (-q)).2.neg.toRat? = some (-magVal f kHi) by rw [hhi, magBits_neg false hHiMax, Bool.not_false, magBits_toRat? true hHiMax]; simp]
    simp only [Option.some.injEq]; grind
  · simp only [hneg, ↓reduceIte]; exact hNonneg q (by grind) rv ⟨r, hr⟩

theorem brackets_normalRep_iff (f : Format) (q : Rat) {r : Bits f} {rv : Rat}
    (hr : r.toNormalRat? = some rv) :
    BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) rv ↔
      (bracketRat f true q).1.toNormalRat? = some rv ∨ (bracketRat f true q).2.toNormalRat? = some rv := by
  have hNonneg : ∀ q' : Rat, 0 ≤ q' → ∀ rv' : Rat, NormalRep f rv' →
      (BracketsOn (NormalRep f) (· ≤ q') (q' ≤ ·) rv' ↔
        (bracketNonneg f true q').1.toNormalRat? = some rv' ∨ (bracketNonneg f true q').2.toNormalRat? = some rv') := by
    intro q' hq' rv' hrv'
    obtain ⟨kLo, kHi, hLoOk, hHiOk, _, hlo, hhi, hOvf, hIn⟩ := bracketNonneg_norm_spec f hq'
    rw [show (bracketNonneg f true q').1.toNormalRat? = some (magVal f kLo) by rw [hlo, magBits_toNormalRat? false hLoOk]; simp,
        show (bracketNonneg f true q').2.toNormalRat? = some (magVal f kHi) by rw [hhi, magBits_toNormalRat? false hHiOk]; simp]
    simp only [Option.some.injEq]
    have hRepLo : NormalRep f (magVal f kLo) := ⟨magBits f false kLo, by rw [magBits_toNormalRat? false hLoOk]; simp⟩
    have hRepHi : NormalRep f (magVal f kHi) := ⟨magBits f false kHi, by rw [magBits_toNormalRat? false hHiOk]; simp⟩
    by_cases hgt : maxFinite f < q'
    · obtain ⟨rfl, rfl⟩ := hOvf hgt; rw [magVal_maxFin]
      refine ⟨fun hB => by have := (hB (maxFinite f) (by rw [← magVal_maxFin f]; exact hRepLo)).1 (Rat.le_of_lt hgt); have := representable_abs_le_maxFinite (normalRep_imp_representable hrv'); grind [Rat.abs], ?_⟩
      rintro (rfl | rfl) y hy <;> exact ⟨fun _ => by have := representable_abs_le_maxFinite (normalRep_imp_representable hy); grind [Rat.abs], fun _ => by have := representable_abs_le_maxFinite (normalRep_imp_representable hy); grind [Rat.abs]⟩
    · obtain ⟨hLoLe, hLeHi, hCases⟩ := hIn (by grind)
      rcases hCases with ⟨rfl, hEq⟩ | ⟨hLoLt, hLtHi, hAdj⟩
      · rw [hEq]
        refine ⟨fun hB => by have ⟨h1, h2⟩ := hB q' (by rw [← hEq]; exact hRepLo); have := h1 Rat.le_refl; have := h2 Rat.le_refl; exact Or.inl (by grind), ?_⟩
        rintro (rfl | rfl) _ _ <;> exact ⟨id, id⟩
      · have hNoBetween : ∀ k, (k = 0 ∨ (minNormalMag f ≤ k ∧ k ≤ maxFinMag f)) → k ≤ kLo ∨ kHi ≤ k := fun k hk => by
          rcases hAdj with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;> rcases hk with rfl | ⟨_, _⟩ <;> omega
        refine ⟨fun hB => ?_, fun hEq y hy => ?_⟩
        · have h1 := (hB (magVal f kLo) hRepLo).1 hLoLe; have h2 := (hB (magVal f kHi) hRepHi).2 hLeHi
          rcases hrv' with ⟨a, ha⟩; obtain ⟨ka, hkaOk, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
          have hrvEq : rv' = magVal f ka := by have := magVal_nonneg f kLo; have := magVal_nonneg f ka; cases hsa : a.sign <;> simp [hsa] at hqa <;> grind
          rw [hrvEq] at h1 h2 ⊢
          have hk1 : kLo ≤ ka := by by_cases h : ka < kLo; have := magVal_strictMono (f := f) h; grind; omega
          have hk2 : ka ≤ kHi := by by_cases h : kHi < ka; have := magVal_strictMono (f := f) h; grind; omega
          rcases hNoBetween ka hkaOk with hle | hge
          · exact Or.inl (congrArg (magVal f) (by omega))
          · exact Or.inr (congrArg (magVal f) (by omega))
        · have hGap : ∀ z, NormalRep f z → z ≤ magVal f kLo ∨ magVal f kHi ≤ z := by
            rintro z ⟨a, ha⟩; obtain ⟨ka, hkaOk, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
            cases hsa : a.sign <;> simp [hsa] at hqa
            · rw [hqa]; rcases hNoBetween ka hkaOk with hle | hge; exact Or.inl (magVal_mono hle); exact Or.inr (magVal_mono hge)
            · have := magVal_nonneg f ka; have := magVal_nonneg f kLo; exact Or.inl (by grind)
          rcases hGap y hy with hle | hge <;> rcases hEq with rfl | rfl <;> grind
  unfold bracketRat
  by_cases hneg : q < 0
  · simp only [hneg, ↓reduceIte]
    have hNegRep : ∀ y, NormalRep f y ↔ NormalRep f (-y) := fun y =>
      have h1 : ∀ z, NormalRep f z → NormalRep f (-z) := fun z ⟨a, ha⟩ => by
        obtain ⟨k, hkOk, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
        exact ⟨magBits f (!a.sign) k, by rw [magBits_toNormalRat? (!a.sign) hkOk]; cases hsa : a.sign <;> simp [hsa] at hqa ⊢ <;> grind⟩
      ⟨h1 y, fun h => by simpa using h1 (-y) h⟩
    rw [bracketsOn_neg_iff hNegRep, hNonneg (-q) (by grind) (-rv) ((hNegRep rv).mp ⟨r, hr⟩)]
    obtain ⟨kLo, kHi, hLoOk, hHiOk, _, hlo, hhi, _, _⟩ := bracketNonneg_norm_spec f (by grind : 0 ≤ -q)
    have hLoMax := hLoOk.elim (· ▸ Nat.zero_le _) (·.2); have hHiMax := hHiOk.elim (· ▸ Nat.zero_le _) (·.2)
    rw [show (bracketNonneg f true (-q)).1.toNormalRat? = some (magVal f kLo) by rw [hlo, magBits_toNormalRat? false hLoOk]; simp,
        show (bracketNonneg f true (-q)).2.toNormalRat? = some (magVal f kHi) by rw [hhi, magBits_toNormalRat? false hHiOk]; simp,
        show (bracketNonneg f true (-q)).1.neg.toNormalRat? = some (-magVal f kLo) by rw [hlo, magBits_neg false hLoMax, Bool.not_false, magBits_toNormalRat? true hLoOk]; simp,
        show (bracketNonneg f true (-q)).2.neg.toNormalRat? = some (-magVal f kHi) by rw [hhi, magBits_neg false hHiMax, Bool.not_false, magBits_toNormalRat? true hHiOk]; simp]
    simp only [Option.some.injEq]; grind
  · simp only [hneg, ↓reduceIte]; exact hNonneg q (by grind) rv ⟨r, hr⟩

theorem isRepresentable_iff (f : Format) (q : Rat) : isRepresentable f q = true ↔ Representable f q := by
  unfold isRepresentable; rw [beq_iff_eq]
  refine ⟨fun h => ⟨(bracketRat f false q).1, h⟩, fun ⟨a, ha⟩ => ?_⟩
  rcases (brackets_representable_iff f q ha).mp (fun _ _ => ⟨id, id⟩) with h1 | h2
  · exact h1
  · have hAbs := representable_abs_le_maxFinite ⟨a, ha⟩
    unfold bracketRat at h2 ⊢; by_cases hneg : q < 0
    · simp only [hneg, ↓reduceIte] at h2 ⊢
      obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, _, hIn⟩ := bracketNonneg_full_spec f (by grind : 0 ≤ -q)
      have hLoMax := Nat.le_trans hLoHi hHiMax; obtain ⟨_, _, hCases⟩ := hIn (by grind [Rat.abs])
      rw [hlo, magBits_neg false hLoMax, Bool.not_false, magBits_toRat? true hLoMax] at h2
      rw [hhi, magBits_neg false hHiMax, Bool.not_false, magBits_toRat? true hHiMax]
      simp only [↓reduceIte, Option.some.injEq] at h2 ⊢
      rcases hCases with ⟨rfl, _⟩ | ⟨_, _, _⟩; exact h2; grind
    · simp only [hneg, ↓reduceIte] at h2 ⊢
      obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, _, hIn⟩ := bracketNonneg_full_spec f (by grind : 0 ≤ q)
      have hLoMax := Nat.le_trans hLoHi hHiMax; obtain ⟨_, _, hCases⟩ := hIn (by grind [Rat.abs])
      rw [hhi, magBits_toRat? false hHiMax] at h2; rw [hlo, magBits_toRat? false hLoMax]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2 ⊢
      rcases hCases with ⟨rfl, _⟩ | ⟨_, _, _⟩; exact h2; grind

theorem isNormalRep_iff (f : Format) (q : Rat) : isNormalRep f q = true ↔ NormalRep f q := by
  unfold isNormalRep; rw [beq_iff_eq]
  refine ⟨fun h => ⟨(bracketRat f true q).1, h⟩, fun ⟨a, ha⟩ => ?_⟩
  rcases (brackets_normalRep_iff f q ha).mp (fun _ _ => ⟨id, id⟩) with h1 | h2
  · exact h1
  · have hAbs := representable_abs_le_maxFinite (normalRep_imp_representable ⟨a, ha⟩)
    unfold bracketRat at h2 ⊢; by_cases hneg : q < 0
    · simp only [hneg, ↓reduceIte] at h2 ⊢
      obtain ⟨kLo, kHi, hLoOk, hHiOk, _, hlo, hhi, _, hIn⟩ := bracketNonneg_norm_spec f (by grind : 0 ≤ -q)
      obtain ⟨_, _, hCases⟩ := hIn (by grind [Rat.abs])
      rw [hlo, magBits_neg false (hLoOk.elim (· ▸ Nat.zero_le _) (·.2)), Bool.not_false, magBits_toNormalRat? true hLoOk] at h2
      rw [hhi, magBits_neg false (hHiOk.elim (· ▸ Nat.zero_le _) (·.2)), Bool.not_false, magBits_toNormalRat? true hHiOk]
      simp only [↓reduceIte, Option.some.injEq] at h2 ⊢
      rcases hCases with ⟨rfl, _⟩ | ⟨_, _, _⟩; exact h2; grind
    · simp only [hneg, ↓reduceIte] at h2 ⊢
      obtain ⟨kLo, kHi, hLoOk, hHiOk, _, hlo, hhi, _, hIn⟩ := bracketNonneg_norm_spec f (by grind : 0 ≤ q)
      obtain ⟨_, _, hCases⟩ := hIn (by grind [Rat.abs])
      rw [hhi, magBits_toNormalRat? false hHiOk] at h2; rw [hlo, magBits_toNormalRat? false hLoOk]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2 ⊢
      rcases hCases with ⟨rfl, _⟩ | ⟨_, _, _⟩; exact h2; grind

theorem rat_sq_strictMono {a b : Rat} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hab) ha
  have := Rat.mul_lt_mul_of_pos_right hab (by grind : 0 < b); grind

theorem rat_sq_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  if heq : a = b then heq ▸ Rat.le_refl else Rat.le_of_lt (rat_sq_strictMono ha (by grind))

theorem bracketSqrt_full_spec (f : Format) (x : Rat) :
    ∃ kLo kHi : Nat, kLo ≤ kHi ∧ kHi ≤ maxFinMag f ∧
      (bracketSqrt f false x).1 = magBits f false kLo ∧
      (bracketSqrt f false x).2 = magBits f false kHi ∧
      (x ≤ 0 → kLo = 0 ∧ kHi = 0) ∧
      (maxFinite f * maxFinite f < x → kLo = maxFinMag f ∧ kHi = maxFinMag f) ∧
      (0 < x → x ≤ maxFinite f * maxFinite f →
        magVal f kLo * magVal f kLo ≤ x ∧ x ≤ magVal f kHi * magVal f kHi ∧
        (kLo = kHi ∧ magVal f kLo * magVal f kLo = x ∨
          kHi = kLo + 1 ∧ magVal f kLo * magVal f kLo < x ∧ x < magVal f kHi * magVal f kHi)) := by
  unfold bracketSqrt; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : x ≤ 0
  · simp only [h0, ↓reduceIte]; have := one_lt_maxFinite f; have := Rat.mul_pos (by grind : (0 : Rat) < maxFinite f) (by grind : (0 : Rat) < maxFinite f)
    exact ⟨0, 0, Nat.le_refl _, Nat.zero_le _, (magBits_zero f false).symm, (magBits_zero f false).symm, fun _ => ⟨rfl, rfl⟩, fun _ => by grind, fun _ _ => by grind⟩
  · simp only [h0, ↓reduceIte]
    by_cases hgt : maxFinite f * maxFinite f < x
    · simp only [hgt, ↓reduceIte]
      exact ⟨maxFinMag f, maxFinMag f, Nat.le_refl _, Nat.le_refl _, rfl, rfl, fun _ => by grind, fun _ => ⟨rfl, rfl⟩, fun _ _ => by grind⟩
    · simp only [hgt, ↓reduceIte]
      let p : Nat → Bool := fun j => decide (magVal f j * magVal f j ≤ x)
      let k := binSearchMax 0 (maxFinMag f) p
      have hb := binSearchMax_bounds 0 (maxFinMag f) p (Nat.zero_le _)
      have hkle : magVal f k * magVal f k ≤ x := by simpa [p] using binSearchMax_true 0 (maxFinMag f) p (Nat.zero_le _) (by simp [p, magVal_zero]; grind)
      by_cases heq : magVal f k * magVal f k == x
      · simp only [k, p] at heq; simp only [heq, ↓reduceIte]
        exact ⟨k, k, Nat.le_refl _, hb.2, rfl, rfl, fun _ => by grind, fun _ => by grind, fun _ _ => ⟨hkle, by grind [beq_iff_eq.mp heq], Or.inl ⟨rfl, beq_iff_eq.mp heq⟩⟩⟩
      · simp only [k, p] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hlt : magVal f k * magVal f k < x := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq); grind
        have hkLtMax : k < maxFinMag f := by by_cases hmax : k = maxFinMag f; rw [hmax, magVal_maxFin] at hlt; grind; omega
        have hxLt : x < magVal f (k + 1) * magVal f (k + 1) := by have : ¬ magVal f (k + 1) * magVal f (k + 1) ≤ x := (by simpa [p] using binSearchMax_next_false 0 (maxFinMag f) p (Nat.zero_le _) hkLtMax); grind
        exact ⟨k, k + 1, by omega, by omega, rfl, rfl, fun _ => by grind, fun _ => by grind, fun _ _ => ⟨hkle, Rat.le_of_lt hxLt, Or.inr ⟨rfl, hlt, hxLt⟩⟩⟩

theorem bracketSqrt_norm_spec (f : Format) (x : Rat) :
    ∃ kLo kHi : Nat,
      (kLo = 0 ∨ (minNormalMag f ≤ kLo ∧ kLo ≤ maxFinMag f)) ∧
      (kHi = 0 ∨ (minNormalMag f ≤ kHi ∧ kHi ≤ maxFinMag f)) ∧
      kLo ≤ kHi ∧
      (bracketSqrt f true x).1 = magBits f false kLo ∧
      (bracketSqrt f true x).2 = magBits f false kHi ∧
      (x ≤ 0 → kLo = 0 ∧ kHi = 0) ∧
      (maxFinite f * maxFinite f < x → kLo = maxFinMag f ∧ kHi = maxFinMag f) ∧
      (0 < x → x ≤ maxFinite f * maxFinite f →
        magVal f kLo * magVal f kLo ≤ x ∧ x ≤ magVal f kHi * magVal f kHi ∧
        (kLo = kHi ∧ magVal f kLo * magVal f kLo = x ∨
          magVal f kLo * magVal f kLo < x ∧ x < magVal f kHi * magVal f kHi ∧
          ((kLo = 0 ∧ kHi = minNormalMag f) ∨ (minNormalMag f ≤ kLo ∧ kHi = kLo + 1)))) := by
  unfold bracketSqrt; simp only [Bool.true_and, ↓reduceIte]
  have hmnLe := minNormalMag_le_maxFinMag f
  by_cases h0 : x ≤ 0
  · simp only [h0, ↓reduceIte]; have := one_lt_maxFinite f; have := Rat.mul_pos (by grind : (0 : Rat) < maxFinite f) (by grind : (0 : Rat) < maxFinite f)
    exact ⟨0, 0, Or.inl rfl, Or.inl rfl, Nat.le_refl _, (magBits_zero f false).symm, (magBits_zero f false).symm, fun _ => ⟨rfl, rfl⟩, fun _ => by grind, fun _ _ => by grind⟩
  · simp only [h0, ↓reduceIte]
    by_cases hgt : maxFinite f * maxFinite f < x
    · simp only [hgt, ↓reduceIte]
      exact ⟨maxFinMag f, maxFinMag f, Or.inr ⟨hmnLe, Nat.le_refl _⟩, Or.inr ⟨hmnLe, Nat.le_refl _⟩,
        Nat.le_refl _, rfl, rfl, fun _ => by grind, fun _ => ⟨rfl, rfl⟩, fun _ _ => by grind⟩
    · simp only [hgt, ↓reduceIte]
      by_cases htiny : x < minNormal f * minNormal f
      · simp only [decide_eq_true htiny, ↓reduceIte]
        exact ⟨0, minNormalMag f, Or.inl rfl, Or.inr ⟨Nat.le_refl _, hmnLe⟩, Nat.zero_le _,
          (magBits_zero f false).symm, rfl, fun _ => by grind, fun _ => by grind,
          fun hxPos _ => ⟨by rw [magVal_zero]; simp; exact Rat.le_of_lt hxPos, by rw [magVal_minNormal]; exact Rat.le_of_lt htiny,
            Or.inr ⟨by rw [magVal_zero]; simp; exact hxPos, by rw [magVal_minNormal]; exact htiny, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
      · simp only [decide_eq_false htiny, Bool.false_eq_true, ↓reduceIte]
        let p : Nat → Bool := fun j => decide (magVal f j * magVal f j ≤ x)
        let k := binSearchMax (minNormalMag f) (maxFinMag f) p
        have hb := binSearchMax_bounds (minNormalMag f) (maxFinMag f) p hmnLe
        have hkle : magVal f k * magVal f k ≤ x := by simpa [p] using binSearchMax_true (minNormalMag f) (maxFinMag f) p hmnLe (by simp [p, magVal_minNormal]; grind)
        by_cases heq : magVal f k * magVal f k == x
        · simp only [k, p] at heq; simp only [heq, ↓reduceIte]
          exact ⟨k, k, Or.inr hb, Or.inr hb, Nat.le_refl _, rfl, rfl, fun _ => by grind, fun _ => by grind,
            fun _ _ => ⟨hkle, by grind [beq_iff_eq.mp heq], Or.inl ⟨rfl, beq_iff_eq.mp heq⟩⟩⟩
        · simp only [k, p] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte]
          have hlt : magVal f k * magVal f k < x := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq); grind
          have hkLtMax : k < maxFinMag f := by by_cases hmax : k = maxFinMag f; rw [hmax, magVal_maxFin] at hlt; grind; omega
          have hxLt : x < magVal f (k + 1) * magVal f (k + 1) := by have : ¬ magVal f (k + 1) * magVal f (k + 1) ≤ x := (by simpa [p] using binSearchMax_next_false (minNormalMag f) (maxFinMag f) p hmnLe hkLtMax); grind
          exact ⟨k, k + 1, Or.inr hb, Or.inr ⟨by omega, by omega⟩, by omega, rfl, rfl, fun _ => by grind, fun _ => by grind,
            fun _ _ => ⟨hkle, Rat.le_of_lt hxLt, Or.inr ⟨hlt, hxLt, Or.inr ⟨hb.1, rfl⟩⟩⟩⟩

private theorem brackets_sqrt_core {f : Format} {x : Rat} {P : Rat → Prop} {kLo kHi kr : Nat}
    (hLoHi : kLo ≤ kHi) (hkr : kr ≤ maxFinMag f)
    (hRepLo : P (magVal f kLo)) (hRepHi : P (magVal f kHi)) (hRep0 : P 0)
    (hMaxBound : ∀ y, P y → y ≤ maxFinite f)
    (hLe0 : x ≤ 0 → kLo = 0 ∧ kHi = 0)
    (hOvf : maxFinite f * maxFinite f < x → kLo = maxFinMag f ∧ kHi = maxFinMag f)
    (hIn : 0 < x → x ≤ maxFinite f * maxFinite f →
      magVal f kLo * magVal f kLo ≤ x ∧ x ≤ magVal f kHi * magVal f kHi ∧
      ((kLo = kHi ∧ magVal f kLo * magVal f kLo = x) ∨
       (magVal f kLo * magVal f kLo < x ∧ x < magVal f kHi * magVal f kHi ∧
        (kr ≤ kLo ∨ kHi ≤ kr) ∧ (∀ y, P y → 0 ≤ y → y ≤ magVal f kLo ∨ magVal f kHi ≤ y)))) :
    BracketsOn P (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) (magVal f kr) ↔
      kr = kLo ∨ kr = kHi := by
  by_cases h0 : x ≤ 0
  · obtain ⟨rfl, rfl⟩ := hLe0 h0
    refine ⟨fun hB => by have ⟨h1, h2⟩ := hB 0 hRep0; have hge := h1 (Or.inl Rat.le_refl); have hle := h2 ⟨Rat.le_refl, by simp; exact h0⟩; exact Or.inl (magVal_inj (by rw [Rat.le_antisymm hle hge, magVal_zero])), ?_⟩
    rintro (rfl | rfl) y _ <;> exact ⟨by rw [magVal_zero]; rintro (hy0 | hsq); exact hy0; by_cases hp : 0 < y; have := Rat.mul_pos hp hp; grind; grind, fun ⟨hy0, _⟩ => by rw [magVal_zero]; exact hy0⟩
  · by_cases hgt : maxFinite f * maxFinite f < x
    · obtain ⟨rfl, rfl⟩ := hOvf hgt
      refine ⟨fun hB => by have h1 := (hB (maxFinite f) (by rw [← magVal_maxFin f]; exact hRepLo)).1 (Or.inr (Rat.le_of_lt hgt)); have hle : magVal f kr ≤ maxFinite f := (by rw [← magVal_maxFin f]; exact magVal_mono hkr); exact Or.inl (magVal_inj (by rw [magVal_maxFin]; grind)), ?_⟩
      rintro (rfl | rfl) y hy <;> (rw [magVal_maxFin]; have hyle := hMaxBound y hy; exact ⟨fun _ => hyle, fun ⟨hy0, _⟩ => by have := rat_sq_mono hy0 hyle; grind⟩)
    · obtain ⟨hLoLe, hLeHi, hCases⟩ := hIn (by grind) (by grind)
      rcases hCases with ⟨rfl, hEq⟩ | ⟨hLoLt, hLtHi, hKrGap, hGap⟩
      · refine ⟨fun hB => by have ⟨h1, h2⟩ := hB (magVal f kLo) hRepLo; exact Or.inl (magVal_inj (Rat.le_antisymm (h2 ⟨magVal_nonneg f kLo, hEq ▸ Rat.le_refl⟩) (h1 (Or.inr (hEq ▸ Rat.le_refl))))), ?_⟩
        intro hEqR y _; rw [hEqR.elim id id]
        exact ⟨fun h => h.elim (fun hy0 => Rat.le_trans hy0 (magVal_nonneg f kLo)) (fun _ => by by_cases hlt : magVal f kLo < y; have := rat_sq_strictMono (magVal_nonneg f kLo) hlt; grind; grind),
               fun ⟨hy0, _⟩ => by by_cases hlt : y < magVal f kLo; have := rat_sq_strictMono hy0 hlt; grind; grind⟩
      · refine ⟨fun hB => ?_, fun hEq y hy => ?_⟩
        · have h1 := (hB (magVal f kLo) hRepLo).1 (Or.inr hLoLe); have h2 := (hB (magVal f kHi) hRepHi).2 ⟨magVal_nonneg f _, hLeHi⟩
          have hk1 : kLo ≤ kr := by by_cases h : kr < kLo; have := magVal_strictMono (f := f) h; grind; omega
          have hk2 : kr ≤ kHi := by by_cases h : kHi < kr; have := magVal_strictMono (f := f) h; grind; omega
          rcases hKrGap with _ | _; exact Or.inl (by omega); exact Or.inr (by omega)
        · have hBelow : (y ≤ 0 ∨ y * y ≤ x) → y ≤ magVal f kLo := fun hcond => by
            by_cases hy0 : y ≤ 0
            · exact Rat.le_trans hy0 (magVal_nonneg f kLo)
            · rcases hGap y hy (by grind) with hle | hge
              · exact hle
              · have := rat_sq_mono (magVal_nonneg f kHi) hge; rcases hcond with _ | _; grind; grind
          have hAbove : 0 ≤ y → x ≤ y * y → magVal f kHi ≤ y := fun hy0 _ => by
            rcases hGap y hy hy0 with hle | hge
            · have := rat_sq_mono hy0 hle; grind
            · exact hge
          rcases hEq with rfl | rfl
          · exact ⟨hBelow, fun ⟨hy0, hsq⟩ => Rat.le_trans (magVal_mono hLoHi) (hAbove hy0 hsq)⟩
          · exact ⟨fun h => Rat.le_trans (hBelow h) (magVal_mono hLoHi), fun ⟨hy0, hsq⟩ => hAbove hy0 hsq⟩

theorem brackets_sqrt_representable_iff (f : Format) (x : Rat) {r : Bits f} {rv : Rat}
    (hr : r.val = .fin false rv) :
    BracketsOn (Representable f) (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv ↔
      r = (bracketSqrt f false x).1 ∨ r = (bracketSqrt f false x).2 := by
  obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, hLe0, hOvf, hIn⟩ := bracketSqrt_full_spec f x
  have hLoMax := Nat.le_trans hLoHi hHiMax
  obtain ⟨kr, hkr, hrEq, hrvEq⟩ := magBits_of_fin hr; simp only [Bool.false_eq_true, ↓reduceIte] at hrvEq
  have hEqBits : ∀ k, k ≤ maxFinMag f → (r = magBits f false k ↔ kr = k) := fun k hk =>
    ⟨fun h => by rw [hrEq] at h; have hv := congrArg Bits.val h; rw [magBits_val false hkr, magBits_val false hk] at hv; simp only [Bool.false_eq_true, ↓reduceIte, Val.fin.injEq, true_and] at hv; exact magVal_inj hv,
     fun h => by rw [hrEq, h]⟩
  rw [hlo, hhi, hEqBits kLo hLoMax, hEqBits kHi hHiMax, hrvEq]
  refine brackets_sqrt_core hLoHi hkr ⟨magBits f false kLo, by rw [magBits_toRat? false hLoMax]; simp⟩
    ⟨magBits f false kHi, by rw [magBits_toRat? false hHiMax]; simp⟩ ⟨Bits.zero f false, by simp [Bits.toRat?, bits_val_zero]⟩
    (fun y hy => by have := representable_abs_le_maxFinite hy; grind [Rat.abs]) hLe0 hOvf fun hx0 hxMax => ?_
  obtain ⟨h1, h2, hC⟩ := hIn hx0 hxMax
  refine ⟨h1, h2, hC.elim Or.inl fun ⟨hEq, hLt1, hLt2⟩ => Or.inr ⟨hLt1, hLt2, by omega, fun y ⟨a, ha⟩ hy0 => ?_⟩⟩
  obtain ⟨ka, _, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
  have hya : y = magVal f ka := by have := magVal_nonneg f ka; cases hsa : a.sign <;> simp [hsa] at hqa <;> grind
  rw [hya]; by_cases hle : ka ≤ kLo; exact Or.inl (magVal_mono hle); exact Or.inr (magVal_mono (by omega))

theorem brackets_sqrt_normalRep_iff (f : Format) (x : Rat) {r : Bits f} {rv : Rat}
    (hr : r.normVal? = some (.fin false rv)) :
    BracketsOn (NormalRep f) (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv ↔
      r = (bracketSqrt f true x).1 ∨ r = (bracketSqrt f true x).2 := by
  obtain ⟨kLo, kHi, hLoOk, hHiOk, hLoHi, hlo, hhi, hLe0, hOvf, hIn⟩ := bracketSqrt_norm_spec f x
  have hLoMax := hLoOk.elim (· ▸ Nat.zero_le _) (·.2); have hHiMax := hHiOk.elim (· ▸ Nat.zero_le _) (·.2)
  obtain ⟨kr, hkrOk, hrEq, hrvEq⟩ := magBits_of_normFin hr
  have hkr := hkrOk.elim (· ▸ Nat.zero_le _) (·.2); simp only [Bool.false_eq_true, ↓reduceIte] at hrvEq
  have hEqBits : ∀ k, k ≤ maxFinMag f → (r = magBits f false k ↔ kr = k) := fun k hk =>
    ⟨fun h => by rw [hrEq] at h; have hv := congrArg Bits.val h; rw [magBits_val false hkr, magBits_val false hk] at hv; simp only [Bool.false_eq_true, ↓reduceIte, Val.fin.injEq, true_and] at hv; exact magVal_inj hv,
     fun h => by rw [hrEq, h]⟩
  rw [hlo, hhi, hEqBits kLo hLoMax, hEqBits kHi hHiMax, hrvEq]
  refine brackets_sqrt_core hLoHi hkr ⟨magBits f false kLo, by rw [magBits_toNormalRat? false hLoOk]; simp⟩
    ⟨magBits f false kHi, by rw [magBits_toNormalRat? false hHiOk]; simp⟩ ⟨Bits.zero f false, by simp [Bits.toNormalRat?, bits_normVal?_zero]⟩
    (fun y hy => by have := representable_abs_le_maxFinite (normalRep_imp_representable hy); grind [Rat.abs]) hLe0 hOvf fun hx0 hxMax => ?_
  obtain ⟨h1, h2, hC⟩ := hIn hx0 hxMax
  refine ⟨h1, h2, hC.elim Or.inl fun ⟨hLt1, hLt2, hAdj⟩ => ?_⟩
  have hNo : ∀ k, (k = 0 ∨ (minNormalMag f ≤ k ∧ k ≤ maxFinMag f)) → k ≤ kLo ∨ kHi ≤ k := fun k hk => by
    rcases hAdj with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;> rcases hk with rfl | ⟨_, _⟩ <;> omega
  refine Or.inr ⟨hLt1, hLt2, hNo kr hkrOk, fun y ⟨a, ha⟩ hy0 => ?_⟩
  obtain ⟨ka, hkaOk, _, hqa⟩ := magBits_of_normFin (bits_toNormalRat?_eq_some_iff.mp ha)
  have hya : y = magVal f ka := by have := magVal_nonneg f ka; cases hsa : a.sign <;> simp [hsa] at hqa <;> grind
  rw [hya]; rcases hNo ka hkaOk with hle | hge; exact Or.inl (magVal_mono hle); exact Or.inr (magVal_mono hge)

/-! ## Section 3: Exact Mode Evaluators (`roundsModeEval`, `sqrtRoundsModeEval`, `intRoundModeEval`) -/

def exactSign (rm : Mode) (q : Rat) (zs : Option Bool) : Bool :=
  if q < 0 then true else if 0 < q then false else zeroSign rm zs

def overflowsToInfBool (f : Format) (rm : Mode) (q : Rat) : Bool :=
  match rm with
  | .rne | .rna => decide (maxFinite f + halfMaxUlp f ≤ q.abs)
  | .rup => decide (maxFinite f < q)
  | .rdn => decide (q < -maxFinite f)
  | .rtz | .rto => false

theorem overflowsToInfBool_iff (f : Format) (rm : Mode) (q : Rat) :
    overflowsToInfBool f rm q = true ↔ OverflowsToInf f rm q := by
  cases rm <;> simp [overflowsToInfBool, OverflowsToInf]

def roundsModeEval (f : Format) (rm : Mode) (q : Rat) (zs : Option Bool) : Bits f :=
  if overflowsToInfBool f rm q then Bits.inf f (exactSign rm q zs)
  else if q == 0 then Bits.zero f (zeroSign rm zs)
  else
    let (lo, hi) := bracketRat f false q
    if lo == hi then lo
    else
      let loV := lo.toRat?.getD 0; let hiV := hi.toRat?.getD 0
      let dLo := q - loV; let dHi := hiV - q
      match rm with
      | .rne => if dLo < dHi then lo else if dHi < dLo then hi else if lo.mant.toNat % 2 == 0 then lo else hi
      | .rna => if dLo < dHi then lo else if dHi < dLo then hi else if q < 0 then lo else hi
      | .rup => hi
      | .rdn => lo
      | .rtz => if q < 0 then hi else lo
      | .rto => if lo.mant.toNat % 2 == 1 then lo else hi

def sqrtRoundsModeEval (f : Format) (rm : Mode) (x : Rat) : Bits f :=
  let (lo, hi) := bracketSqrt f false x
  if lo == hi then lo
  else
    let loV := lo.toRat?.getD 0; let hiV := hi.toRat?.getD 0
    let midSq := (loV + hiV) * (loV + hiV); let fourX := 4 * x
    match rm with
    | .rne => if fourX < midSq then lo else if midSq < fourX then hi else if lo.mant.toNat % 2 == 0 then lo else hi
    | .rna => if fourX < midSq then lo else hi
    | .rup => hi
    | .rdn | .rtz => lo
    | .rto => if lo.mant.toNat % 2 == 1 then lo else hi

def intRoundModeEval (rm : Mode) (q : Rat) : Int :=
  let fl := q.floor; let cl := q.ceil
  match rm with
  | .rup => cl
  | .rdn => fl
  | .rtz => ratTrunc q
  | .rne =>
      let dLo := q - (fl : Rat); let dHi := (cl : Rat) - q
      if dLo < dHi then fl else if dHi < dLo then cl else if fl % 2 == 0 then fl else cl
  | .rna =>
      let dLo := q - (fl : Rat); let dHi := (cl : Rat) - q
      if dLo < dHi then fl else if dHi < dLo then cl else if q < 0 then fl else cl
  | .rto => if (fl : Rat) == q then fl else if fl % 2 != 0 then fl else cl

theorem representable_neg_iff {f : Format} {y : Rat} :
    Representable f y ↔ Representable f (-y) := by
  have h1 : ∀ z, Representable f z → Representable f (-z) := by
    rintro z ⟨a, ha⟩; obtain ⟨k, hk, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
    exact ⟨magBits f (!a.sign) k, by rw [magBits_toRat? (!a.sign) hk]; cases hsa : a.sign <;> simp [hsa] at hqa ⊢ <;> grind⟩
  exact ⟨h1 y, fun h => by simpa using h1 (-y) h⟩

theorem bracketRat_nonzero_spec (f : Format) {q : Rat} (hq : q ≠ 0) :
    let s := decide (q < 0)
    let lo := (bracketRat f false q).1
    let hi := (bracketRat f false q).2
    ∃ loV hiV : Rat,
      lo.val = .fin s loV ∧ hi.val = .fin s hiV ∧
      lo.toRat? = some loV ∧ hi.toRat? = some hiV ∧
      (q < 0 → loV ≤ hiV ∧ hiV ≤ 0) ∧
      (0 < q → 0 ≤ loV ∧ loV ≤ hiV) ∧
      (q < -maxFinite f → lo = hi ∧ loV = -maxFinite f ∧ hiV = -maxFinite f) ∧
      (maxFinite f < q → lo = hi ∧ loV = maxFinite f ∧ hiV = maxFinite f) ∧
      (-maxFinite f ≤ q → q ≤ maxFinite f →
        loV ≤ q ∧ q ≤ hiV ∧
        ((lo = hi ∧ loV = q ∧ hiV = q) ∨
         (lo ≠ hi ∧ loV < q ∧ q < hiV ∧
          lo.mant.toNat % 2 + hi.mant.toNat % 2 = 1 ∧
          ∀ y : Rat, Representable f y → y ≤ loV ∨ hiV ≤ y))) := by
  dsimp only; unfold bracketRat
  by_cases hneg : q < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, hOvf, hIn⟩ := bracketNonneg_full_spec f (by grind : 0 ≤ -q)
    have hLoMax := Nat.le_trans hLoHi hHiMax
    have h1 : (bracketNonneg f false (-q)).2.neg = magBits f true kHi := by rw [hhi, magBits_neg false hHiMax]; rfl
    have h2 : (bracketNonneg f false (-q)).1.neg = magBits f true kLo := by rw [hlo, magBits_neg false hLoMax]; rfl
    refine ⟨-magVal f kHi, -magVal f kLo, by rw [h1, magBits_val true hHiMax]; simp, by rw [h2, magBits_val true hLoMax]; simp,
      by rw [h1, magBits_toRat? true hHiMax]; simp, by rw [h2, magBits_toRat? true hLoMax]; simp,
      fun _ => ⟨by have := magVal_mono (f := f) hLoHi; grind, by have := magVal_nonneg f kLo; grind⟩,
      fun _ => by grind, fun hlt => by obtain ⟨rfl, rfl⟩ := hOvf (by grind); rw [h1, h2, magVal_maxFin]; exact ⟨rfl, rfl, rfl⟩,
      fun _ => by have := one_lt_maxFinite f; grind, fun _ _ => ?_⟩
    obtain ⟨hLoLe, hLeHi, hCases⟩ := hIn (by grind)
    refine ⟨by grind, by grind, ?_⟩
    rcases hCases with ⟨rfl, hEq⟩ | ⟨rfl, hLoLt, hLtHi⟩
    · rw [h1, h2]; exact Or.inl ⟨rfl, by grind, by grind⟩
    · rw [h1, h2]; refine Or.inr ⟨fun hEqB => ?_, by grind, by grind, by have := magBits_parity_succ (f := f) true hHiMax; omega, ?_⟩
      · have hv := congrArg Bits.val hEqB; rw [magBits_val true hHiMax, magBits_val true hLoMax] at hv
        simp only [↓reduceIte, Val.fin.injEq, true_and] at hv; have := magVal_strictMono (f := f) (Nat.lt_succ_self kLo); grind
      · rintro y ⟨a, ha⟩; obtain ⟨ka, _, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
        cases hsa : a.sign <;> simp [hsa] at hqa
        · have := magVal_nonneg f ka; have := magVal_nonneg f kLo; exact Or.inr (by grind)
        · rw [hqa]; by_cases hle : ka ≤ kLo
          · exact Or.inr (by have := magVal_mono (f := f) hle; grind)
          · exact Or.inl (by have := magVal_mono (f := f) (by omega : kLo + 1 ≤ ka); grind)
  · simp only [hneg, decide_false, ↓reduceIte]
    have hqPos : 0 < q := by grind
    obtain ⟨kLo, kHi, hLoHi, hHiMax, hlo, hhi, hOvf, hIn⟩ := bracketNonneg_full_spec f (Rat.le_of_lt hqPos)
    have hLoMax := Nat.le_trans hLoHi hHiMax
    refine ⟨magVal f kLo, magVal f kHi, by rw [hlo, magBits_val false hLoMax]; simp, by rw [hhi, magBits_val false hHiMax]; simp,
      by rw [hlo, magBits_toRat? false hLoMax]; simp, by rw [hhi, magBits_toRat? false hHiMax]; simp,
      fun _ => by grind, fun _ => ⟨magVal_nonneg f kLo, magVal_mono hLoHi⟩,
      fun _ => by have := one_lt_maxFinite f; grind,
      fun hgt => by obtain ⟨rfl, rfl⟩ := hOvf hgt; rw [hlo, hhi, magVal_maxFin]; exact ⟨rfl, rfl, rfl⟩, fun _ hLe => ?_⟩
    obtain ⟨hLoLe, hLeHi, hCases⟩ := hIn hLe
    refine ⟨hLoLe, hLeHi, ?_⟩
    rcases hCases with ⟨rfl, hEq⟩ | ⟨rfl, hLoLt, hLtHi⟩
    · rw [hlo, hhi]; exact Or.inl ⟨rfl, hEq, hEq⟩
    · rw [hlo, hhi]; refine Or.inr ⟨fun hEqB => ?_, hLoLt, hLtHi, magBits_parity_succ (f := f) false hHiMax, ?_⟩
      · have hv := congrArg Bits.val hEqB; rw [magBits_val false hLoMax, magBits_val false hHiMax] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, Val.fin.injEq, true_and] at hv; have := magVal_strictMono (f := f) (Nat.lt_succ_self kLo); grind
      · rintro y ⟨a, ha⟩; obtain ⟨ka, _, _, hqa⟩ := magBits_of_fin (bits_toRat?_eq_some_iff.mp ha)
        cases hsa : a.sign <;> simp [hsa] at hqa
        · rw [hqa]; by_cases hle : ka ≤ kLo
          · exact Or.inl (magVal_mono hle)
          · exact Or.inr (magVal_mono (by omega : kLo + 1 ≤ ka))
        · have := magVal_nonneg f ka; have := magVal_nonneg f kLo; exact Or.inl (by grind)

private theorem magBits_maxFin_mant_odd (f : Format) (s : Bool) :
    (magBits f s (maxFinMag f)).mant.toNat % 2 = 1 := by
  obtain ⟨_, _, hm'⟩ := magBits_fields s (Nat.le_refl (maxFinMag f))
  have hhm := f.hm
  have hdvd : 2 ∣ 2 ^ f.mantissaBitsWithoutImplicit :=
    ⟨2 ^ (f.mantissaBitsWithoutImplicit - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  rw [hm', Nat.mod_mod_of_dvd _ hdvd]; unfold maxFinMag infMag
  have h4 : 4 ≤ 2 ^ f.exponentBits := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  have hPos : 0 < (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hEven : (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit % 2 = 0 := by rcases hdvd with ⟨c, hc⟩; rw [hc, Nat.mul_left_comm]; omega
  have := Nat.sub_add_cancel hPos; omega

theorem roundsMode_iff_eq (f : Format) (rm : Mode) (q : Rat) (zs : Option Bool) (r : Bits f) :
    RoundsMode f rm q zs r ↔ r = roundsModeEval f rm q zs := by
  have hOvfIff := overflowsToInfBool_iff f rm q
  have hMaxPos : (0 : Rat) < maxFinite f := by have := one_lt_maxFinite f; grind
  have hHalfPos := halfMaxUlp_pos f
  have hSound : RoundsMode f rm q zs (roundsModeEval f rm q zs) := by
    unfold roundsModeEval
    by_cases hOvf : overflowsToInfBool f rm q = true
    · simp only [hOvf, ↓reduceIte]; unfold RoundsMode; rw [bits_val_inf]; exact ⟨rfl, hOvfIff.mp hOvf⟩
    · have hNotOvf : ¬ OverflowsToInf f rm q := fun h => hOvf (hOvfIff.mpr h)
      simp only [hOvf, Bool.false_eq_true, ↓reduceIte]
      by_cases hq0 : q == 0
      · have hqEq0 := beq_iff_eq.mp hq0; subst hqEq0; simp only [beq_self_eq_true, ↓reduceIte]
        unfold RoundsMode; rw [bits_val_zero]; refine ⟨by simp [SignExact], hNotOvf, ?_⟩
        cases rm
        · intro _ _ _; exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
        · intro _ _ _; exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
        · exact ⟨Rat.le_refl, fun _ _ h => h⟩
        · exact ⟨Rat.le_refl, fun _ _ h => h⟩
        · exact ⟨Rat.le_refl, fun _ _ _ => by grind [Rat.abs]⟩
        · exact ⟨fun _ _ => ⟨id, id⟩, fun hnr => absurd ⟨Bits.zero f false, by simp [Bits.toRat?, bits_val_zero]⟩ hnr⟩
      · have hqNe0 : q ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hq0)
        simp only [hq0, Bool.false_eq_true, ↓reduceIte]
        have hSignLo : SignExact rm q zs (decide (q < 0)) := by
          unfold SignExact; by_cases hn : q < 0 <;> simp [hn]; simp [show 0 < q by grind]
        obtain ⟨loV, hiV, hloV, hhiV, hloR, hhiR, hNegSign, hPosSign, hClLo, hClHi, hIn⟩ := bracketRat_nonzero_spec f hqNe0
        let lo := (bracketRat f false q).1; let hi := (bracketRat f false q).2
        by_cases hEqLH : lo == hi
        · simp only [lo, hi] at hEqLH; simp only [hEqLH, ↓reduceIte]
          have hloEqHi := beq_iff_eq.mp hEqLH
          unfold RoundsMode; rw [hloV]; refine ⟨hSignLo, hNotOvf, ?_⟩
          by_cases hLtMin : q < -maxFinite f
          · obtain ⟨_, hloM, _⟩ := hClLo hLtMin
            have hMaxOdd : lo.mant.toNat % 2 = 1 := by
              have hvMax := magBits_val true (Nat.le_refl (maxFinMag f)); rw [magVal_maxFin] at hvMax
              rw [decide_eq_true (by grind), hloM] at hloV
              have hEqMax : lo = magBits f true (maxFinMag f) := bits_val_inj_nonNaN (by rw [hloV, hvMax]; simp) (by rw [hloV]; simp)
              rw [hEqMax]; exact magBits_maxFin_mant_odd f true
            rw [hloM]; cases rm
            · exact fun y _ hy => have := representable_abs_le_maxFinite ⟨y, hy⟩; ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
            · exact fun y _ hy => have := representable_abs_le_maxFinite ⟨y, hy⟩; ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
            · exact ⟨Rat.le_of_lt hLtMin, fun _ hy _ => by have := representable_abs_le_maxFinite hy; grind [Rat.abs]⟩
            · exact absurd hLtMin hNotOvf
            · exact ⟨by grind [Rat.abs], fun _ hy _ => by have := representable_abs_le_maxFinite hy; grind [Rat.abs]⟩
            · exact ⟨(brackets_representable_iff f q (hloM ▸ hloR)).mpr (Or.inl (hloM ▸ hloR)), fun _ => hMaxOdd⟩
          · by_cases hGtMax : maxFinite f < q
            · obtain ⟨_, hloM, _⟩ := hClHi hGtMax
              have hMaxOdd : lo.mant.toNat % 2 = 1 := by
                have hvMax := magBits_val false (Nat.le_refl (maxFinMag f)); rw [magVal_maxFin] at hvMax
                rw [decide_eq_false (by grind), hloM] at hloV
                have hEqMax : lo = magBits f false (maxFinMag f) := bits_val_inj_nonNaN (by rw [hloV, hvMax]; simp) (by rw [hloV]; simp)
                rw [hEqMax]; exact magBits_maxFin_mant_odd f false
              rw [hloM]; cases rm
              · exact fun y _ hy => have := representable_abs_le_maxFinite ⟨y, hy⟩; ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
              · exact fun y _ hy => have := representable_abs_le_maxFinite ⟨y, hy⟩; ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
              · exact absurd hGtMax hNotOvf
              · exact ⟨Rat.le_of_lt hGtMax, fun _ hy _ => by have := representable_abs_le_maxFinite hy; grind [Rat.abs]⟩
              · exact ⟨by grind [Rat.abs], fun _ hy _ => by have := representable_abs_le_maxFinite hy; grind [Rat.abs]⟩
              · exact ⟨(brackets_representable_iff f q (hloM ▸ hloR)).mpr (Or.inl (hloM ▸ hloR)), fun _ => hMaxOdd⟩
            · obtain ⟨_, _, hCases⟩ := hIn (by grind) (by grind)
              rcases hCases with ⟨_, hEqQ, _⟩ | ⟨hne, _⟩
              · rw [hEqQ]; cases rm
                · exact fun _ _ _ => ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
                · exact fun _ _ _ => ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
                · exact ⟨Rat.le_refl, fun _ _ h => h⟩
                · exact ⟨Rat.le_refl, fun _ _ h => h⟩
                · exact ⟨Rat.le_refl, fun _ _ h => h⟩
                · exact ⟨fun _ _ => ⟨id, id⟩, fun hnr => absurd ⟨lo, hEqQ ▸ hloR⟩ hnr⟩
              · exact absurd hloEqHi hne
        · simp only [lo, hi] at hEqLH; simp only [hEqLH, Bool.false_eq_true, ↓reduceIte]
          have hNeLH : lo ≠ hi := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hEqLH)
          obtain ⟨hLoLe, hLeHi, hCases⟩ := hIn (by by_cases h : q < -maxFinite f; exact absurd (hClLo h).1 hNeLH; grind)
            (by by_cases h : maxFinite f < q; exact absurd (hClHi h).1 hNeLH; grind)
          rcases hCases with ⟨hEq, _⟩ | ⟨_, hLoLt, hLtHi, hPar, hGap⟩
          · exact absurd hEq hNeLH
          rw [show (bracketRat f false q).1.toRat?.getD 0 = loV by simp [hloR],
              show (bracketRat f false q).2.toRat?.getD 0 = hiV by simp [hhiR]]
          have hNearLo : q - loV ≤ hiV - q → ∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → (loV - q).abs ≤ (yv - q).abs := fun _ y yv hy => by
            rcases hGap yv ⟨y, hy⟩ with _ | _ <;> grind [Rat.abs]
          have hNearHi : hiV - q ≤ q - loV → ∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → (hiV - q).abs ≤ (yv - q).abs := fun _ y yv hy => by
            rcases hGap yv ⟨y, hy⟩ with _ | _ <;> grind [Rat.abs]
          have hTieLo : q - loV < hiV - q → ∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → (loV - q).abs = (yv - q).abs → loV ≠ yv → False := fun _ y yv hy _ _ => by
            rcases hGap yv ⟨y, hy⟩ with _ | _ <;> grind [Rat.abs]
          have hTieHi : hiV - q < q - loV → ∀ (y : Bits f) (yv : Rat), y.toRat? = some yv → (hiV - q).abs = (yv - q).abs → hiV ≠ yv → False := fun _ y yv hy _ _ => by
            rcases hGap yv ⟨y, hy⟩ with _ | _ <;> grind [Rat.abs]
          cases rm
          · dsimp only
            by_cases h1 : q - loV < hiV - q
            · simp only [h1, ↓reduceIte]; unfold RoundsMode; rw [hloV]
              exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearLo (by grind) y yv hy, fun he hne => absurd (hTieLo h1 y yv hy he hne) id⟩⟩
            · simp only [h1, ↓reduceIte]; by_cases h2 : hiV - q < q - loV
              · simp only [h2, ↓reduceIte]; unfold RoundsMode; rw [hhiV]
                exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearHi (by grind) y yv hy, fun he hne => absurd (hTieHi h2 y yv hy he hne) id⟩⟩
              · simp only [h2, ↓reduceIte]; by_cases heven : (bracketRat f false q).1.mant.toNat % 2 == 0
                · simp only [heven, ↓reduceIte]; unfold RoundsMode; rw [hloV]
                  exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearLo (by grind) y yv hy, fun _ _ => beq_iff_eq.mp heven⟩⟩
                · simp only [heven, Bool.false_eq_true, ↓reduceIte]; unfold RoundsMode; rw [hhiV]
                  have hhiEven : (bracketRat f false q).2.mant.toNat % 2 = 0 := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heven); omega
                  exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearHi (by grind) y yv hy, fun _ _ => hhiEven⟩⟩
          · dsimp only
            by_cases h1 : q - loV < hiV - q
            · simp only [h1, ↓reduceIte]; unfold RoundsMode; rw [hloV]
              exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearLo (by grind) y yv hy, fun he hne => absurd (hTieLo h1 y yv hy he hne) id⟩⟩
            · simp only [h1, ↓reduceIte]; by_cases h2 : hiV - q < q - loV
              · simp only [h2, ↓reduceIte]; unfold RoundsMode; rw [hhiV]
                exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearHi (by grind) y yv hy, fun he hne => absurd (hTieHi h2 y yv hy he hne) id⟩⟩
              · simp only [h2, ↓reduceIte]; by_cases hqNeg : q < 0
                · simp only [hqNeg, ↓reduceIte]; unfold RoundsMode; rw [hloV]; have := hNegSign hqNeg
                  exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearLo (by grind) y yv hy, fun _ _ => by rcases hGap yv ⟨y, hy⟩ with _ | _ <;> grind [Rat.abs]⟩⟩
                · simp only [hqNeg, ↓reduceIte]; unfold RoundsMode; rw [hhiV]; have := hPosSign (by grind)
                  exact ⟨hSignLo, hNotOvf, fun y yv hy => ⟨hNearHi (by grind) y yv hy, fun _ _ => by rcases hGap yv ⟨y, hy⟩ with _ | _ <;> grind [Rat.abs]⟩⟩
          · unfold RoundsMode; rw [hhiV]; exact ⟨hSignLo, hNotOvf, hLeHi, fun y hy hqy => by rcases hGap y hy with _ | hge; grind; exact hge⟩
          · unfold RoundsMode; rw [hloV]; exact ⟨hSignLo, hNotOvf, hLoLe, fun y hy hyq => by rcases hGap y hy with hle | _; exact hle; grind⟩
          · dsimp only
            have hAbsRep : ∀ y, Representable f y → Representable f y.abs := fun y hy => by
              by_cases hy0 : 0 ≤ y
              · rwa [show y.abs = y by grind [Rat.abs]]
              · rw [show y.abs = -y by grind [Rat.abs]]; exact representable_neg_iff.mp hy
            by_cases hqNeg : q < 0
            · simp only [hqNeg, ↓reduceIte]; unfold RoundsMode; rw [hhiV]; have := hNegSign hqNeg
              exact ⟨hSignLo, hNotOvf, by grind [Rat.abs], fun y hy _ => by rcases hGap (-y.abs) (representable_neg_iff.mp (hAbsRep y hy)) with _ | _ <;> grind [Rat.abs]⟩
            · simp only [hqNeg, ↓reduceIte]; unfold RoundsMode; rw [hloV]; have := hPosSign (by grind)
              exact ⟨hSignLo, hNotOvf, by grind [Rat.abs], fun y hy _ => by rcases hGap y.abs (hAbsRep y hy) with _ | _ <;> grind [Rat.abs]⟩
          · dsimp only
            by_cases hodd : (bracketRat f false q).1.mant.toNat % 2 == 1
            · simp only [hodd, ↓reduceIte]; unfold RoundsMode; rw [hloV]
              exact ⟨hSignLo, hNotOvf, (brackets_representable_iff f q hloR).mpr (Or.inl hloR), fun _ => beq_iff_eq.mp hodd⟩
            · simp only [hodd, Bool.false_eq_true, ↓reduceIte]; unfold RoundsMode; rw [hhiV]
              have hhiOdd : (bracketRat f false q).2.mant.toNat % 2 = 1 := by have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hodd); omega
              exact ⟨hSignLo, hNotOvf, (brackets_representable_iff f q hhiR).mpr (Or.inr hhiR), fun _ => hhiOdd⟩
  refine ⟨fun hr => ?_, fun h => h ▸ hSound⟩
  let e := roundsModeEval f rm q zs; have he : RoundsMode f rm q zs e := hSound
  unfold RoundsMode at hr he
  cases hrv : r.val with
  | nan => rw [hrv] at hr; exact False.elim hr
  | inf sr =>
    rw [hrv] at hr; cases hev : e.val with
    | nan => rw [hev] at he; exact False.elim he
    | fin _ _ => rw [hev] at he; exact absurd hr.2 he.2.1
    | inf se => rw [hev] at he; exact bits_val_inj_nonNaN (by rw [hrv, hev, hr.1.trans he.1.symm]) (by rw [hrv]; simp)
  | fin sr rv =>
    rw [hrv] at hr; cases hev : e.val with
    | nan => rw [hev] at he; exact False.elim he
    | inf _ => rw [hev] at he; exact absurd he.2 hr.2.1
    | fin se ev =>
      rw [hev] at he; have hsEq : sr = se := hr.1.trans he.1.symm
      have hrRat : r.toRat? = some rv := by simp [Bits.toRat?, hrv]
      have heRat : e.toRat? = some ev := by simp [Bits.toRat?, hev]
      have hSignSame : (sr = true → rv ≤ 0 ∧ ev ≤ 0) ∧ (sr = false → 0 ≤ rv ∧ 0 ≤ ev) := by
        obtain ⟨kr, _, _, hqr⟩ := magBits_of_fin hrv; obtain ⟨ke, _, _, hqe⟩ := magBits_of_fin hev
        have := magVal_nonneg f kr; have := magVal_nonneg f ke; rw [← hsEq] at hqe
        exact ⟨fun hs => by simp [hs] at hqr hqe; grind, fun hs => by simp [hs] at hqr hqe; grind⟩
      have hrvEqEv : rv = ev := by
        cases rm
        · have h1 := hr.2.2 e ev heRat; have h2 := he.2.2 r rv hrRat
          by_cases hne : rv = ev; · exact hne
          exfalso; have hdEq : (rv - q).abs = (ev - q).abs := by grind
          have hrEven := h1.2 hdEq hne; have heEven := h2.2 hdEq.symm (Ne.symm hne)
          have hqNe0 : q ≠ 0 := fun h => by subst h; grind [Rat.abs]
          obtain ⟨loV, hiV, hloV, hhiV, hloR, hhiR, _, _, _, _, hIn⟩ := bracketRat_nonzero_spec f hqNe0
          by_cases hlt : q < -maxFinite f
          · have := representable_abs_le_maxFinite ⟨r, hrRat⟩; have := representable_abs_le_maxFinite ⟨e, heRat⟩; grind [Rat.abs]
          · by_cases hgt : maxFinite f < q
            · have := representable_abs_le_maxFinite ⟨r, hrRat⟩; have := representable_abs_le_maxFinite ⟨e, heRat⟩; grind [Rat.abs]
            · obtain ⟨_, _, hCases⟩ := hIn (by grind) (by grind)
              rcases hCases with ⟨_, hEqQ, _⟩ | ⟨_, _, _, hPar, hGap⟩
              · have := (hr.2.2 _ loV hloR).1; have := (he.2.2 _ loV hloR).1; rw [hEqQ] at *; grind [Rat.abs]
              · have := (hr.2.2 _ loV hloR).1; have := (hr.2.2 _ hiV hhiR).1
                have := (he.2.2 _ loV hloR).1; have := (he.2.2 _ hiV hhiR).1
                have hrIn : rv = loV ∨ rv = hiV := by rcases hGap rv ⟨r, hrRat⟩ with _ | _ <;> grind [Rat.abs]
                have heIn : ev = loV ∨ ev = hiV := by rcases hGap ev ⟨e, heRat⟩ with _ | _ <;> grind [Rat.abs]
                have hSignD : sr = decide (q < 0) := by rw [hr.1]; by_cases hn : q < 0 <;> simp [hn]; simp [show 0 < q by grind]
                rcases hrIn with rfl | rfl <;> rcases heIn with rfl | rfl
                · exact hne rfl
                · have hreq : r = (bracketRat f false q).1 := bits_val_inj_nonNaN (by rw [hrv, hloV, hSignD]) (by rw [hrv]; simp)
                  have heeq : e = (bracketRat f false q).2 := bits_val_inj_nonNaN (by rw [hev, hhiV, ← hsEq, hSignD]) (by rw [hev]; simp)
                  rw [hreq] at hrEven; rw [heeq] at heEven; omega
                · have hreq : r = (bracketRat f false q).2 := bits_val_inj_nonNaN (by rw [hrv, hhiV, hSignD]) (by rw [hrv]; simp)
                  have heeq : e = (bracketRat f false q).1 := bits_val_inj_nonNaN (by rw [hev, hloV, ← hsEq, hSignD]) (by rw [hev]; simp)
                  rw [hreq] at hrEven; rw [heeq] at heEven; omega
                · exact hne rfl
        · have h1 := hr.2.2 e ev heRat; have h2 := he.2.2 r rv hrRat
          by_cases hne : rv = ev; · exact hne
          have hdEq : (rv - q).abs = (ev - q).abs := by grind
          have := h1.2 hdEq hne; have := h2.2 hdEq.symm (Ne.symm hne)
          cases hsr : sr
          · have := hSignSame.2 hsr; grind [Rat.abs]
          · have := hSignSame.1 hsr; grind [Rat.abs]
        · have := hr.2.2.2 ev ⟨e, heRat⟩ he.2.2.1; have := he.2.2.2 rv ⟨r, hrRat⟩ hr.2.2.1; grind
        · have := hr.2.2.2 ev ⟨e, heRat⟩ he.2.2.1; have := he.2.2.2 rv ⟨r, hrRat⟩ hr.2.2.1; grind
        · have := hr.2.2.2 ev ⟨e, heRat⟩ he.2.2.1; have := he.2.2.2 rv ⟨r, hrRat⟩ hr.2.2.1
          cases hsr : sr
          · have := hSignSame.2 hsr; grind [Rat.abs]
          · have := hSignSame.1 hsr; grind [Rat.abs]
        · obtain ⟨hrB, hrOdd⟩ := hr.2.2; obtain ⟨heB, heOdd⟩ := he.2.2
          by_cases hRepQ : Representable f q
          · have ⟨h1, h2⟩ := hrB q hRepQ; have ⟨h3, h4⟩ := heB q hRepQ
            have := h1 Rat.le_refl; have := h2 Rat.le_refl; have := h3 Rat.le_refl; have := h4 Rat.le_refl; grind
          · have hqNe0 : q ≠ 0 := fun h => hRepQ (h ▸ ⟨Bits.zero f false, by simp [Bits.toRat?, bits_val_zero]⟩)
            have hr1 := hrOdd hRepQ; have he1 := heOdd hRepQ
            have hbrR := (brackets_representable_iff f q hrRat).mp hrB
            have hbrE := (brackets_representable_iff f q heRat).mp heB
            obtain ⟨loV, hiV, hloV, hhiV, hloR, hhiR, _, _, hClLo, hClHi, hIn⟩ := bracketRat_nonzero_spec f hqNe0
            rw [hloR, hhiR, Option.some.injEq, Option.some.injEq] at hbrR hbrE
            have hSignD : sr = decide (q < 0) := by rw [hr.1]; by_cases hn : q < 0 <;> simp [hn]; simp [show 0 < q by grind]
            by_cases hne : rv = ev; · exact hne
            exfalso
            by_cases hlt : q < -maxFinite f
            · obtain ⟨_, hloM, hhiM⟩ := hClLo hlt; grind
            · by_cases hgt : maxFinite f < q
              · obtain ⟨_, hloM, hhiM⟩ := hClHi hgt; grind
              · obtain ⟨_, _, hCases⟩ := hIn (by grind) (by grind)
                rcases hCases with ⟨_, hEqQ, _⟩ | ⟨_, _, _, hPar, _⟩
                · exact hRepQ ⟨(bracketRat f false q).1, by rw [hloR, hEqQ]⟩
                · rcases hbrR with h1 | h1 <;> rcases hbrE with h2 | h2
                  · exact hne (h1.symm.trans h2)
                  · have hreq : r = (bracketRat f false q).1 := bits_val_inj_nonNaN (by rw [hrv, hloV, hSignD, h1]) (by rw [hrv]; simp)
                    have heeq : e = (bracketRat f false q).2 := bits_val_inj_nonNaN (by rw [hev, hhiV, ← hsEq, hSignD, h2]) (by rw [hev]; simp)
                    rw [hreq] at hr1; rw [heeq] at he1; omega
                  · have hreq : r = (bracketRat f false q).2 := bits_val_inj_nonNaN (by rw [hrv, hhiV, hSignD, h1]) (by rw [hrv]; simp)
                    have heeq : e = (bracketRat f false q).1 := bits_val_inj_nonNaN (by rw [hev, hloV, ← hsEq, hSignD, h2]) (by rw [hev]; simp)
                    rw [hreq] at hr1; rw [heeq] at he1; omega
                  · exact hne (h1.symm.trans h2)
      exact bits_val_inj_nonNaN (by rw [hrv, hev, hsEq, hrvEqEv]) (by rw [hrv]; simp)

theorem intRoundMode_iff_eq (rm : Mode) (q : Rat) (t : Int) :
    IntRoundMode rm q t ↔ t = intRoundModeEval rm q := by
  have hflLe : (q.floor : Rat) ≤ q := Rat.le_floor_iff.mp (Int.le_refl _)
  have hleCl : q ≤ (q.ceil : Rat) := Rat.ceil_le_iff.mp (Int.le_refl _)
  have hIntGap : ∀ k : Int, k ≤ q.floor ∨ q.ceil ≤ k := fun k =>
    if h1 : (k : Rat) ≤ q then Or.inl (Rat.le_floor_iff.mpr h1) else Or.inr (Rat.ceil_le_iff.mpr (by grind))
  have hClEq : (q.floor : Rat) ≠ q → q.ceil = q.floor + 1 := fun hne => by
    have h2 : q.ceil ≤ q.floor + 1 := Rat.ceil_le_iff.mpr (Rat.le_of_lt (by simpa [Rat.intCast_add] using Rat.lt_floor_add_one q))
    have h3 : q.floor < q.ceil := by by_cases hle : q.ceil ≤ q.floor; have := Rat.intCast_le_intCast.mpr hle; grind; omega
    omega
  have hNearFl : q - (q.floor : Rat) ≤ (q.ceil : Rat) - q → ∀ k : Int, ((q.floor : Rat) - q).abs ≤ ((k : Rat) - q).abs := fun hd k => by
    rcases hIntGap k with hle | hge
    · have := Rat.intCast_le_intCast.mpr hle; grind [Rat.abs]
    · have := Rat.intCast_le_intCast.mpr hge; grind [Rat.abs]
  have hNearCl : (q.ceil : Rat) - q ≤ q - (q.floor : Rat) → ∀ k : Int, ((q.ceil : Rat) - q).abs ≤ ((k : Rat) - q).abs := fun hd k => by
    rcases hIntGap k with hle | hge
    · have := Rat.intCast_le_intCast.mpr hle; grind [Rat.abs]
    · have := Rat.intCast_le_intCast.mpr hge; grind [Rat.abs]
  have hStrictFl : q - (q.floor : Rat) < (q.ceil : Rat) - q → ∀ k : Int, ((k : Rat) - q).abs = ((q.floor : Rat) - q).abs → k ≠ q.floor → False := fun h1 k _ hne => by
    rcases hIntGap k with hle | hge
    · have := Rat.intCast_lt_intCast.mpr (by omega : k < q.floor); grind [Rat.abs]
    · have := Rat.intCast_le_intCast.mpr hge; grind [Rat.abs]
  have hStrictCl : (q.ceil : Rat) - q < q - (q.floor : Rat) → ∀ k : Int, ((k : Rat) - q).abs = ((q.ceil : Rat) - q).abs → k ≠ q.ceil → False := fun h2 k _ hne => by
    rcases hIntGap k with hle | hge
    · have := Rat.intCast_le_intCast.mpr hle; grind [Rat.abs]
    · have := Rat.intCast_lt_intCast.mpr (by omega : q.ceil < k); grind [Rat.abs]
  have hSound : IntRoundMode rm q (intRoundModeEval rm q) := by
    unfold intRoundModeEval
    cases rm
    · dsimp only
      by_cases h1 : q - (q.floor : Rat) < (q.ceil : Rat) - q
      · simp only [h1, ↓reduceIte]; exact ⟨hNearFl (by grind), fun k heq hne => absurd hne (fun _ => hStrictFl h1 k heq hne)⟩
      · simp only [h1, ↓reduceIte]; by_cases h2 : (q.ceil : Rat) - q < q - (q.floor : Rat)
        · simp only [h2, ↓reduceIte]; exact ⟨hNearCl (by grind), fun k heq hne => absurd hne (fun _ => hStrictCl h2 k heq hne)⟩
        · simp only [h2, ↓reduceIte]; by_cases heven : q.floor % 2 == 0
          · simp only [heven, ↓reduceIte]; exact ⟨hNearFl (by grind), fun _ _ _ => beq_iff_eq.mp heven⟩
          · simp only [heven, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hNearCl (by grind), fun k heq hne => ?_⟩
            have hflNeQ : (q.floor : Rat) ≠ q := fun hfq => hne (Rat.intCast_inj.mp (by grind [Rat.abs] : (k : Rat) = (q.ceil : Rat)))
            have := hClEq hflNeQ; have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heven); omega
    · dsimp only
      by_cases h1 : q - (q.floor : Rat) < (q.ceil : Rat) - q
      · simp only [h1, ↓reduceIte]; exact ⟨hNearFl (by grind), fun k heq hne => absurd hne (fun _ => hStrictFl h1 k heq hne)⟩
      · simp only [h1, ↓reduceIte]; by_cases h2 : (q.ceil : Rat) - q < q - (q.floor : Rat)
        · simp only [h2, ↓reduceIte]; exact ⟨hNearCl (by grind), fun k heq hne => absurd hne (fun _ => hStrictCl h2 k heq hne)⟩
        · simp only [h2, ↓reduceIte]; by_cases hqNeg : q < 0
          · simp only [hqNeg, ↓reduceIte]; have hclLe0 : q.ceil ≤ 0 := Rat.ceil_le_iff.mpr (Rat.le_of_lt hqNeg)
            refine ⟨hNearFl (by grind), fun k heq hne => ?_⟩
            rcases hIntGap k with hle | hge
            · have := Rat.intCast_lt_intCast.mpr (by omega : k < q.floor); grind [Rat.abs]
            · have hkCl : k = q.ceil := Rat.intCast_inj.mp (by have := Rat.intCast_le_intCast.mpr hge; grind [Rat.abs])
              have : q.floor ≤ q.ceil := Rat.intCast_le_intCast.mp (by grind); omega
          · simp only [hqNeg, ↓reduceIte]; have h0LeFl : 0 ≤ q.floor := Rat.le_floor_iff.mpr (by grind)
            refine ⟨hNearCl (by grind), fun k heq hne => ?_⟩
            rcases hIntGap k with hle | hge
            · have hkFl : k = q.floor := Rat.intCast_inj.mp (by have := Rat.intCast_le_intCast.mpr hle; grind [Rat.abs])
              have : q.floor ≤ q.ceil := Rat.intCast_le_intCast.mp (by grind); omega
            · have := Rat.intCast_lt_intCast.mpr (by omega : q.ceil < k); grind [Rat.abs]
    · simp [IntRoundMode]
    · simp [IntRoundMode]
    · simp [IntRoundMode]
    · dsimp only; by_cases hEq : (q.floor : Rat) == q
      · simp only [hEq, ↓reduceIte]; exact ⟨Or.inl rfl, fun hne => absurd (beq_iff_eq.mp hEq) hne⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        have := hClEq (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hEq))
        by_cases hodd : q.floor % 2 != 0
        · simp only [hodd, ↓reduceIte]; exact ⟨Or.inl rfl, fun _ => bne_iff_ne.mp hodd⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          have : ¬ (q.floor % 2 ≠ 0) := fun h => hodd (bne_iff_ne.mpr h)
          exact ⟨Or.inr rfl, fun _ => by omega⟩
  refine ⟨fun ht => ?_, fun h => h ▸ hSound⟩
  let e := intRoundModeEval rm q; have he : IntRoundMode rm q e := hSound
  cases rm
  · unfold IntRoundMode at ht he; dsimp only at ht he
    have hdEq : ((t : Rat) - q).abs = ((e : Rat) - q).abs := Rat.le_antisymm (ht.1 e) (he.1 t)
    by_cases hne : t = e; · exact hne
    exfalso
    have htEven := ht.2 e hdEq.symm (Ne.symm hne); have heEven := he.2 t hdEq hne
    have hflEq : (q.floor : Rat) ≠ q := fun hfq =>
      hne (Rat.intCast_inj.mp (by have := ht.1 q.floor; have := he.1 q.floor; rw [hfq] at *; grind [Rat.abs]))
    have := hClEq hflEq
    have hIn : ∀ z : Int, (∀ k : Int, ((z : Rat) - q).abs ≤ ((k : Rat) - q).abs) → z = q.floor ∨ z = q.ceil := fun z hz => by
      rcases hIntGap z with hle | hge
      · have := Rat.intCast_le_intCast.mpr hle; have := hz q.floor; exact Or.inl (Rat.intCast_inj.mp (by grind [Rat.abs]))
      · have := Rat.intCast_le_intCast.mpr hge; have := hz q.ceil; exact Or.inr (Rat.intCast_inj.mp (by grind [Rat.abs]))
    have := hIn t ht.1; have := hIn e he.1; omega
  · unfold IntRoundMode at ht he; dsimp only at ht he
    have hdEq : ((t : Rat) - q).abs = ((e : Rat) - q).abs := Rat.le_antisymm (ht.1 e) (he.1 t)
    by_cases hne : t = e; · exact hne
    exfalso
    have hAbsEq : t.natAbs = e.natAbs := Nat.le_antisymm (he.2 t hdEq hne) (ht.2 e hdEq.symm (Ne.symm hne))
    have hNeg : t = -e := by omega
    have hq0 : q = 0 := by have htR : (t : Rat) = -(e : Rat) := (by rw [hNeg, Rat.intCast_neg]); have : (t : Rat) ≠ (e : Rat) := fun h => hne (Rat.intCast_inj.mp h); grind [Rat.abs]
    subst hq0; have := ht.1 0; have : t = 0 := Rat.intCast_inj.mp (by grind [Rat.abs]); omega
  · exact ht.trans he.symm
  · exact ht.trans he.symm
  · exact ht.trans he.symm
  · unfold IntRoundMode at ht he
    by_cases hflEq : (q.floor : Rat) = q
    · have : q.ceil = q.floor := by have := Rat.ceil_le_iff.mpr (by rw [hflEq]; exact Rat.le_refl); have := Rat.intCast_le_intCast.mp (by grind : (q.floor : Rat) ≤ (q.ceil : Rat)); omega
      rcases ht.1 with _ | _ <;> rcases he.1 with _ | _ <;> omega
    · have := hClEq hflEq
      have hclNeQ : (q.ceil : Rat) ≠ q := fun hcq => by have := Rat.le_floor_iff.mpr (by rw [hcq]; exact Rat.le_refl); omega
      have htOdd : t % 2 ≠ 0 := ht.1.elim (fun h => ht.2 (h ▸ hflEq)) (fun h => ht.2 (h ▸ hclNeQ))
      have heOdd : e % 2 ≠ 0 := he.1.elim (fun h => he.2 (h ▸ hflEq)) (fun h => he.2 (h ▸ hclNeQ))
      rcases ht.1 with _ | _ <;> rcases he.1 with _ | _ <;> omega


end SpecEval

end
