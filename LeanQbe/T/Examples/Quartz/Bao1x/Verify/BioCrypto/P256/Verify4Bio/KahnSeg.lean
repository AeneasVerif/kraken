/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnPlan

/-!
# Compositional Segment Summaries & Gluing (`P256.Verify4Bio.KahnSeg`)

Provides `SegSummary`, `SegBundle s sum`, `SegBundle.empty`, and `SegBundle.append` for
compositional frontier gluing of 4-core Kahn plan segments under decidable `checkGlue`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. 4-Core Vector Clock & Frontier Boolean Algebra -/

def v4False : Vec4 Bool := ⟨false, false, false, false⟩
def v4Zero : Vec4 Nat := ⟨0, 0, 0, 0⟩

def v4Or (a b : Vec4 Bool) : Vec4 Bool :=
  ⟨a.e0 || b.e0, a.e1 || b.e1, a.e2 || b.e2, a.e3 || b.e3⟩

def v4Overlap (a b : Vec4 Bool) : Bool :=
  (a.e0 && b.e0) || (a.e1 && b.e1) || (a.e2 && b.e2) || (a.e3 && b.e3)

def v4Prop (v : Vec4 Bool) (m : Vec4 (Vec4 Bool)) : Vec4 Bool :=
  let r0 := if v.e0 then m.e0 else v4False
  let r1 := if v.e1 then m.e1 else v4False
  let r2 := if v.e2 then m.e2 else v4False
  let r3 := if v.e3 then m.e3 else v4False
  v4Or v (v4Or (v4Or r0 r1) (v4Or r2 r3))

def v4Pull (m : Vec4 (Vec4 Bool)) (v : Vec4 Bool) : Vec4 Bool :=
  ⟨v.e0 || v4Overlap m.e0 v, v.e1 || v4Overlap m.e1 v,
   v.e2 || v4Overlap m.e2 v, v.e3 || v4Overlap m.e3 v⟩

def m4Compose (m₁ m₂ : Vec4 (Vec4 Bool)) : Vec4 (Vec4 Bool) :=
  ⟨v4Or m₂.e0 (v4Prop m₁.e0 m₂), v4Or m₂.e1 (v4Prop m₁.e1 m₂),
   v4Or m₂.e2 (v4Prop m₁.e2 m₂), v4Or m₂.e3 (v4Prop m₁.e3 m₂)⟩

def vcMax (a b : Vec4 Nat) : Vec4 Nat :=
  ⟨max a.e0 b.e0, max a.e1 b.e1, max a.e2 b.e2, max a.e3 b.e3⟩

def evAt (ev : List Nat) (b : Nat) : Nat := ev.getD b 0

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: tl, 0, v => v :: tl
  | hd :: tl, k + 1, v => hd :: listSet tl k v

/-! ## 2. `SegSummary`, Semantic Validity, & `SegBundle` -/

structure SegSummary where
  initN : Vec4 Nat
  initEv : List Nat
  finN : Vec4 Nat
  finEv : List Nat
  noPushAny : Bool
  coreReach : Vec4 (Vec4 Bool)
  pushTail : Vec4 (Option (Vec4 Bool))
  pushHead : Vec4 (Option (Vec4 Bool))
  popTail : Vec4 (Option (Vec4 Bool))
  popHead : Vec4 (Option (Vec4 Bool))
  clrTail : List (Option (Vec4 Bool))
  setHead : List (Option (Vec4 Bool))
  any3Head : Option (Vec4 Bool)
  deriving DecidableEq, Repr

def TailOk (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan)
    (p : CoreId × ShapeOp → Bool) (ot : Option (Vec4 Bool)) : Prop :=
  match ot with
  | none => ∀ i (hi : i < s.length), p (s[i]'hi) = false
  | some v =>
    (∃ i, ∃ hi : i < s.length, p (s[i]'hi) = true) ∧
    (∀ i (hi : i < s.length), p (s[i]'hi) = true →
      ∀ c : CoreId, v.get c = true →
        ∃ k, ∃ hk : k < s.length, (s[k]'hk).1 = c ∧ HwCausalEq initN initEv s i k)

def HeadOk (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan)
    (p : CoreId × ShapeOp → Bool) (oh : Option (Vec4 Bool)) : Prop :=
  match oh with
  | none => ∀ i (hi : i < s.length), p (s[i]'hi) = false
  | some v =>
    (∃ j, ∃ hj : j < s.length, p (s[j]'hj) = true) ∧
    (∀ j (hj : j < s.length), p (s[j]'hj) = true →
      ∀ c : CoreId, v.get c = true →
        c = (s[j]'hj).1 ∨
        ∃ a r, ∃ ha : a < j, ∃ hr : r < j,
          (s[a]'(Nat.lt_trans ha hj)).1 = c ∧
          (s[r]'(Nat.lt_trans hr hj)).1 = (s[j]'hj).1 ∧
          HwCausalEq initN initEv s a r)

def CoreReachOk (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan)
    (m : Vec4 (Vec4 Bool)) : Prop :=
  ∀ c1 c2 : CoreId, (m.get c1).get c2 = true →
    ∃ a b, ∃ ha : a < s.length, ∃ hb : b < s.length,
      (s[a]'ha).1 = c1 ∧ (s[b]'hb).1 = c2 ∧ HwCausalEq initN initEv s a b

def SegBundle (s : SPlan) (sum : SegSummary) : Prop :=
  sum.initEv.length = 10 ∧
  sum.finEv.length = 10 ∧
  sum.clrTail.length = 10 ∧
  sum.setHead.length = 10 ∧
  SPlanOk sum.initN (evAt sum.initEv) s ∧
  (∀ fid : FifoId,
    s.countP (fun x => isPopF fid x.2) ≤ sum.initN.get fid + s.countP (fun x => isPushF fid x.2) ∧
    sum.finN.get fid = sum.initN.get fid + s.countP (fun x => isPushF fid x.2) -
      s.countP (fun x => isPopF fid x.2)) ∧
  (∀ b, b < 10 →
    s.countP (fun x => isEvClrB b x.2) ≤ evAt sum.initEv b + s.countP (fun x => isEvSetB b x.2) ∧
    evAt sum.finEv b = evAt sum.initEv b + s.countP (fun x => isEvSetB b x.2) -
      s.countP (fun x => isEvClrB b x.2)) ∧
  (sum.noPushAny = true → ∀ i (hi : i < s.length), ∀ fid, (s[i]'hi).2 ≠ .pushAny fid) ∧
  CoreReachOk sum.initN (evAt sum.initEv) s sum.coreReach ∧
  (∀ fid : FifoId, TailOk sum.initN (evAt sum.initEv) s (fun x =>
    isPushF fid x.2) (sum.pushTail.get fid)) ∧
  (∀ fid : FifoId, HeadOk sum.initN (evAt sum.initEv) s (fun x =>
    isPushF fid x.2) (sum.pushHead.get fid)) ∧
  (∀ fid : FifoId, TailOk sum.initN (evAt sum.initEv) s (fun x =>
    isPopF fid x.2) (sum.popTail.get fid)) ∧
  (∀ fid : FifoId, HeadOk sum.initN (evAt sum.initEv) s (fun x =>
    isPopF fid x.2) (sum.popHead.get fid)) ∧
  (∀ b, b < 10 → TailOk sum.initN (evAt sum.initEv) s (fun x =>
    isEvClrB b x.2) (sum.clrTail.getD b none)) ∧
  (∀ b, b < 10 → HeadOk sum.initN (evAt sum.initEv) s (fun x =>
    isEvSetB b x.2) (sum.setHead.getD b none)) ∧
  HeadOk sum.initN (evAt sum.initEv) s (fun x => x.2 == .pushAny 3) sum.any3Head

def optGlue (t h : Option (Vec4 Bool)) : Bool :=
  match t, h with
  | some vt, some vh => v4Overlap vt vh
  | _, _ => true

def checkGlue (s₁ s₂ : SegSummary) : Bool :=
  s₁.noPushAny &&
  decide (s₁.finN = s₂.initN) &&
  (s₁.finEv == s₂.initEv) &&
  optGlue s₁.pushTail.e0 s₂.pushHead.e0 &&
  optGlue s₁.pushTail.e1 s₂.pushHead.e1 &&
  optGlue s₁.pushTail.e2 s₂.pushHead.e2 &&
  optGlue s₁.pushTail.e3 s₂.pushHead.e3 &&
  optGlue s₁.popTail.e0 s₂.popHead.e0 &&
  optGlue s₁.popTail.e1 s₂.popHead.e1 &&
  optGlue s₁.popTail.e2 s₂.popHead.e2 &&
  optGlue s₁.popTail.e3 s₂.popHead.e3 &&
  optGlue s₁.popTail.e3 s₂.any3Head &&
  ((List.range 10).all fun b => optGlue (s₁.clrTail.getD b none) (s₂.setHead.getD b none))

def optTailMerge (t₁ t₂ : Option (Vec4 Bool)) (m₂ : Vec4 (Vec4 Bool)) : Option (Vec4 Bool) :=
  match t₂ with
  | some v₂ => some v₂
  | none => t₁.map (fun v₁ => v4Prop v₁ m₂)

def optHeadMerge (h₁ h₂ : Option (Vec4 Bool)) (m₁ : Vec4 (Vec4 Bool)) : Option (Vec4 Bool) :=
  match h₁ with
  | some v₁ => some v₁
  | none => h₂.map (fun v₂ => v4Pull m₁ v₂)

def mergeSummary (s₁ s₂ : SegSummary) : SegSummary :=
  { initN := s₁.initN
    initEv := s₁.initEv
    finN := s₂.finN
    finEv := s₂.finEv
    noPushAny := s₁.noPushAny && s₂.noPushAny
    coreReach := m4Compose s₁.coreReach s₂.coreReach
    pushTail := ⟨optTailMerge s₁.pushTail.e0 s₂.pushTail.e0 s₂.coreReach,
      optTailMerge s₁.pushTail.e1 s₂.pushTail.e1 s₂.coreReach,
      optTailMerge s₁.pushTail.e2 s₂.pushTail.e2 s₂.coreReach,
      optTailMerge s₁.pushTail.e3 s₂.pushTail.e3 s₂.coreReach⟩
    pushHead := ⟨optHeadMerge s₁.pushHead.e0 s₂.pushHead.e0 s₁.coreReach,
      optHeadMerge s₁.pushHead.e1 s₂.pushHead.e1 s₁.coreReach,
      optHeadMerge s₁.pushHead.e2 s₂.pushHead.e2 s₁.coreReach,
      optHeadMerge s₁.pushHead.e3 s₂.pushHead.e3 s₁.coreReach⟩
    popTail := ⟨optTailMerge s₁.popTail.e0 s₂.popTail.e0 s₂.coreReach,
      optTailMerge s₁.popTail.e1 s₂.popTail.e1 s₂.coreReach,
      optTailMerge s₁.popTail.e2 s₂.popTail.e2 s₂.coreReach,
      optTailMerge s₁.popTail.e3 s₂.popTail.e3 s₂.coreReach⟩
    popHead := ⟨optHeadMerge s₁.popHead.e0 s₂.popHead.e0 s₁.coreReach,
      optHeadMerge s₁.popHead.e1 s₂.popHead.e1 s₁.coreReach,
      optHeadMerge s₁.popHead.e2 s₂.popHead.e2 s₁.coreReach,
      optHeadMerge s₁.popHead.e3 s₂.popHead.e3 s₁.coreReach⟩
    clrTail := (List.range 10).map fun b =>
      optTailMerge (s₁.clrTail.getD b none) (s₂.clrTail.getD b none) s₂.coreReach
    setHead := (List.range 10).map fun b =>
      optHeadMerge (s₁.setHead.getD b none) (s₂.setHead.getD b none) s₁.coreReach
    any3Head := optHeadMerge s₁.any3Head s₂.any3Head s₁.coreReach }

def emptySummary (initN : Vec4 Nat) (initEv : List Nat) : SegSummary :=
  { initN := initN
    initEv := initEv
    finN := initN
    finEv := initEv
    noPushAny := true
    coreReach := ⟨v4False, v4False, v4False, v4False⟩
    pushTail := ⟨none, none, none, none⟩
    pushHead := ⟨none, none, none, none⟩
    popTail := ⟨none, none, none, none⟩
    popHead := ⟨none, none, none, none⟩
    clrTail := List.replicate 10 none
    setHead := List.replicate 10 none
    any3Head := none }

end

/-! ## 3. Shared Algebra & Causal Embedding Lemmas -/

public section

theorem v4Or_get (a b : Vec4 Bool) (c : CoreId) :
    (v4Or a b).get c = (a.get c || b.get c) := by
  rcases c with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem v4Overlap_iff (a b : Vec4 Bool) :
    v4Overlap a b = true ↔ ∃ c : CoreId, a.get c = true ∧ b.get c = true := by
  constructor
  · intro h
    unfold v4Overlap at h
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;>
    cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> simp at h
    all_goals first
      | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩ | exact ⟨3, rfl, rfl⟩
  · rintro ⟨⟨k, hk⟩, ha, hb⟩
    unfold v4Overlap
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [Vec4.get] at ha hb; simp [ha, hb]

theorem v4Prop_get (v : Vec4 Bool) (m : Vec4 (Vec4 Bool)) (c : CoreId) :
    (v4Prop v m).get c = true ↔
      v.get c = true ∨ ∃ mid : CoreId, v.get mid = true ∧ (m.get mid).get c = true := by
  unfold v4Prop
  dsimp only
  simp only [v4Or_get, Bool.or_eq_true]
  constructor
  · rintro (hv | ((h0 | h1) | (h2 | h3)))
    · exact Or.inl hv
    · cases hv0 : v.e0 with
      | false =>
        simp [hv0, v4False] at h0
        cases c with | mk k hk => match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => cases h0
      | true => simp [hv0] at h0; exact Or.inr ⟨0, hv0, h0⟩
    · cases hv1 : v.e1 with
      | false =>
        simp [hv1, v4False] at h1
        cases c with | mk k hk => match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => cases h1
      | true => simp [hv1] at h1; exact Or.inr ⟨1, hv1, h1⟩
    · cases hv2 : v.e2 with
      | false =>
        simp [hv2, v4False] at h2
        cases c with | mk k hk => match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => cases h2
      | true => simp [hv2] at h2; exact Or.inr ⟨2, hv2, h2⟩
    · cases hv3 : v.e3 with
      | false =>
        simp [hv3, v4False] at h3
        cases c with | mk k hk => match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => cases h3
      | true => simp [hv3] at h3; exact Or.inr ⟨3, hv3, h3⟩
  · rintro (hv | ⟨⟨k, hk⟩, hvm, hmc⟩)
    · exact Or.inl hv
    · match k, hk with
      | 0, _ =>
        exact Or.inr (Or.inl (Or.inl (by
          simp only [Vec4.get] at hvm hmc; simp only [hvm, ↓reduceIte]; exact hmc)))
      | 1, _ =>
        exact Or.inr (Or.inl (Or.inr (by
          simp only [Vec4.get] at hvm hmc; simp only [hvm, ↓reduceIte]; exact hmc)))
      | 2, _ =>
        exact Or.inr (Or.inr (Or.inl (by
          simp only [Vec4.get] at hvm hmc; simp only [hvm, ↓reduceIte]; exact hmc)))
      | 3, _ =>
        exact Or.inr (Or.inr (Or.inr (by
          simp only [Vec4.get] at hvm hmc; simp only [hvm, ↓reduceIte]; exact hmc)))

theorem v4Pull_get (m : Vec4 (Vec4 Bool)) (v : Vec4 Bool) (c : CoreId) :
    (v4Pull m v).get c = true ↔
      v.get c = true ∨ ∃ mid : CoreId, (m.get c).get mid = true ∧ v.get mid = true := by
  rcases c with ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [v4Pull, Vec4.get, Bool.or_eq_true, v4Overlap_iff]

theorem m4Compose_get (m₁ m₂ : Vec4 (Vec4 Bool)) (c1 c2 : CoreId) :
    ((m4Compose m₁ m₂).get c1).get c2 = true ↔
      (m₂.get c1).get c2 = true ∨ (m₁.get c1).get c2 = true ∨
      ∃ mid : CoreId, (m₁.get c1).get mid = true ∧ (m₂.get mid).get c2 = true := by
  rcases c1 with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    change (v4Or m₂.e0 (v4Prop m₁.e0 m₂)).get c2 = true ↔ _
    rw [v4Or_get, Bool.or_eq_true, v4Prop_get]; rfl
  | 1, _ =>
    change (v4Or m₂.e1 (v4Prop m₁.e1 m₂)).get c2 = true ↔ _
    rw [v4Or_get, Bool.or_eq_true, v4Prop_get]; rfl
  | 2, _ =>
    change (v4Or m₂.e2 (v4Prop m₁.e2 m₂)).get c2 = true ↔ _
    rw [v4Or_get, Bool.or_eq_true, v4Prop_get]; rfl
  | 3, _ =>
    change (v4Or m₂.e3 (v4Prop m₁.e3 m₂)).get c2 = true ↔ _
    rw [v4Or_get, Bool.or_eq_true, v4Prop_get]; rfl

theorem vcMax_get (a b : Vec4 Nat) (c : CoreId) :
    (vcMax a b).get c = max (a.get c) (b.get c) := by
  rcases c with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem listSet_length {α : Type} (l : List α) (k : Nat) (v : α) :
    (listSet l k v).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons _ tl ih => cases k with | zero => rfl | succ j => simp [listSet, ih]

theorem listSet_getD {α : Type} (l : List α) (k i : Nat) (v d : α) (hk : k < l.length) :
    (listSet l k v).getD i d = if i = k then v else l.getD i d := by
  induction l generalizing k i with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero => cases i <;> simp [listSet]
    | succ k' =>
      cases i with
      | zero => simp [listSet]
      | succ j =>
        simp only [listSet, List.getD_cons_succ]
        rw [ih k' j (Nat.lt_of_succ_lt_succ hk)]
        by_cases hjk : j = k' <;> simp [hjk]

theorem hwCausalEq_trans' {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {i k j : Nat} (h1 : HwCausalEq initN initEv s i k) (h2 : HwCausalEq initN initEv s k j) :
    HwCausalEq initN initEv s i j := by
  induction h1 with
  | refl => exact h2
  | step hp _ ih => exact .step hp (ih h2)

theorem hwCausalEq_prog' {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {i j : Nat} (hi : i < s.length) (hj : j < s.length) (hle : i ≤ j)
    (hc : (s[i]'hi).1 = (s[j]'hj).1) : HwCausalEq initN initEv s i j := by
  by_cases heq : i = j
  · subst heq; exact .refl i hi
  · exact .step ⟨hi, hj, by omega, Or.inl hc⟩ (.refl j hj)

theorem hwCausalEq_append_left {initN : Vec4 Nat} {initEv : Nat → Nat}
    {s₁ s₂ : SPlan} {i j : Nat} (h : HwCausalEq initN initEv s₁ i j) :
    HwCausalEq initN initEv (s₁ ++ s₂) i j := by
  induction h with
  | refl i hi => exact .refl i (by rw [List.length_append]; omega)
  | @step i k _ hp _ ih =>
    rcases hp with ⟨hi, hk, hlt, hcase⟩
    have hi' : i < (s₁ ++ s₂).length := by rw [List.length_append]; omega
    have hk' : k < (s₁ ++ s₂).length := by rw [List.length_append]; omega
    refine .step ⟨hi', hk', hlt, ?_⟩ ih
    rcases hcase with hc | ⟨fid, hp1, hp2, hrm⟩ | ⟨b, hs1, hw2, hrm⟩
    · left; simp only [List.getElem_append_left hi, List.getElem_append_left hk]; exact hc
    · right; left
      refine ⟨fid, by simpa [List.getElem_append_left hi] using hp1,
        by simpa [List.getElem_append_left hk] using hp2, ?_⟩
      simp only [popRankBefore, pushRankBefore, List.take_append_of_le_length (Nat.le_of_lt hi),
        List.take_append_of_le_length (Nat.le_of_lt hk)]
      exact hrm
    · right; right
      refine ⟨b, by simpa [List.getElem_append_left hi] using hs1,
        by simpa [List.getElem_append_left hk] using hw2, ?_⟩
      simp only [clrRankBefore, setRankBefore, List.take_append_of_le_length (Nat.le_of_lt hi),
        List.take_append_of_le_length (Nat.le_of_lt hk)]
      exact hrm

theorem hwCausalEq_append_right {initN finN : Vec4 Nat} {initEv finEv : Nat → Nat}
    {s₁ s₂ : SPlan}
    (hN : ∀ fid : FifoId,
      s₁.countP (fun x => isPopF fid x.2) ≤ initN.get fid + s₁.countP (fun x => isPushF fid x.2) ∧
      finN.get fid = initN.get fid + s₁.countP (fun x => isPushF fid x.2) -
        s₁.countP (fun x => isPopF fid x.2))
    (hE : ∀ b, b < 10 →
      s₁.countP (fun x => isEvClrB b x.2) ≤ initEv b + s₁.countP (fun x => isEvSetB b x.2) ∧
      finEv b = initEv b + s₁.countP (fun x => isEvSetB b x.2) -
        s₁.countP (fun x => isEvClrB b x.2))
    (hWf₂ : ∀ k (hk : k < s₂.length), sEntryWf (s₂[k]'hk) = true)
    {i j : Nat} (h : HwCausalEq finN finEv s₂ i j) :
    HwCausalEq initN initEv (s₁ ++ s₂) (s₁.length + i) (s₁.length + j) := by
  have takeR : ∀ k, (s₁ ++ s₂).take (s₁.length + k) = s₁ ++ s₂.take k := fun k => by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  induction h with
  | refl i hi => exact .refl (s₁.length + i) (by rw [List.length_append]; omega)
  | @step i k _ hp _ ih =>
    rcases hp with ⟨hi, hk, hlt, hcase⟩
    have hi' : s₁.length + i < (s₁ ++ s₂).length := by rw [List.length_append]; omega
    have hk' : s₁.length + k < (s₁ ++ s₂).length := by rw [List.length_append]; omega
    refine .step ⟨hi', hk', by omega, ?_⟩ ih
    rcases hcase with hc | ⟨fid, hp1, hp2, hrm⟩ | ⟨b, hs1, hw2, hrm⟩
    · left
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hc
    · right; left
      refine ⟨fid, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using hp1
      · simpa [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using hp2
      · simp only [popRankBefore, pushRankBefore, takeR, List.countP_append]
        have ⟨hle, heq⟩ := hN fid
        simp only [popRankBefore, pushRankBefore] at hrm
        omega
    · right; right
      have hbLt : b < 10 := by
        have hw := hWf₂ i hi
        have hbi : (s₂[i]'hi).2 = .evSet b := by
          cases h2 : (s₂[i]'hi).2 <;> simp [isEvSetB, h2] at hs1; subst hs1; rfl
        have hpi : s₂[i]'hi = ((s₂[i]'hi).1, .evSet b) := Prod.ext rfl hbi
        rw [hpi] at hw; simp only [sEntryWf, Bool.and_eq_true] at hw
        have := of_decide_eq_true hw.1; omega
      refine ⟨b, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using hs1
      · simpa [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using hw2
      · simp only [clrRankBefore, setRankBefore, takeR, List.countP_append]
        have ⟨hle, heq⟩ := hE b hbLt
        simp only [clrRankBefore, setRankBefore] at hrm
        omega

/-! ## 4. Compositional Gluing: `SegBundle.empty` & `SegBundle.append` -/

theorem SegBundle.empty (initN : Vec4 Nat) (initEv : List Nat) (hL : initEv.length = 10) :
    SegBundle [] (emptySummary initN initEv) := by
  refine ⟨hL, hL, by simp [emptySummary], by simp [emptySummary],
    ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
     ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩,
    fun fid => by simp [emptySummary],
    fun b _ => by simp [emptySummary],
    (fun _ _ h => by cases h),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h)⟩
  · intro ⟨k1, hk1⟩ ⟨k2, hk2⟩ hc
    match k1, hk1, k2, hk2 with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => cases hc
  · intro ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => intro _ h; cases h
  · intro ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => intro _ h; cases h
  · intro ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => intro _ h; cases h
  · intro ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => intro _ h; cases h
  · intro b hb
    simp only [emptySummary, List.getD_eq_getElem?_getD, List.getElem?_replicate, hb,
      ↓reduceIte, Option.getD_some, TailOk]
    intro _ h; cases h
  · intro b hb
    simp only [emptySummary, List.getD_eq_getElem?_getD, List.getElem?_replicate, hb,
      ↓reduceIte, Option.getD_some, HeadOk]
    intro _ h; cases h

theorem SegBundle.toSPlanOk {s : SPlan} {sum : SegSummary} (h : SegBundle s sum) :
    SPlanOk sum.initN (evAt sum.initEv) s := h.2.2.2.2.1

end

private theorem glue_cross {initN finN : Vec4 Nat} {initEv finEv : Nat → Nat}
    {s₁ s₂ : SPlan} {p₁ p₂ : CoreId × ShapeOp → Bool}
    {ot₁ oh₂ : Option (Vec4 Bool)}
    (hN : ∀ fid : FifoId,
      s₁.countP (fun x => isPopF fid x.2) ≤ initN.get fid + s₁.countP (fun x => isPushF fid x.2) ∧
      finN.get fid = initN.get fid + s₁.countP (fun x => isPushF fid x.2) -
        s₁.countP (fun x => isPopF fid x.2))
    (hE : ∀ b, b < 10 →
      s₁.countP (fun x => isEvClrB b x.2) ≤ initEv b + s₁.countP (fun x => isEvSetB b x.2) ∧
      finEv b = initEv b + s₁.countP (fun x => isEvSetB b x.2) -
        s₁.countP (fun x => isEvClrB b x.2))
    (hWf₂ : ∀ k (hk : k < s₂.length), sEntryWf (s₂[k]'hk) = true)
    (hT₁ : TailOk initN initEv s₁ p₁ ot₁)
    (hH₂ : HeadOk finN finEv s₂ p₂ oh₂)
    (hGlue : optGlue ot₁ oh₂ = true)
    {i j₂ : Nat} (hi : i < s₁.length) (hj₂ : j₂ < s₂.length)
    (hp₁ : p₁ (s₁[i]'hi) = true) (hp₂ : p₂ (s₂[j₂]'hj₂) = true) :
    ∃ r, ∃ hr : r < s₁.length + j₂,
      ((s₁ ++ s₂)[r]'(by rw [List.length_append]; omega)).1 = (s₂[j₂]'hj₂).1 ∧
      HwCausalEq initN initEv (s₁ ++ s₂) i r := by
  cases ot₁ with
  | none => exact absurd hp₁ (by rw [hT₁ i hi]; decide)
  | some vt =>
    cases oh₂ with
    | none => exact absurd hp₂ (by rw [hH₂ j₂ hj₂]; decide)
    | some vh =>
      simp only [optGlue, v4Overlap_iff] at hGlue
      obtain ⟨c, htc, hhc⟩ := hGlue
      obtain ⟨k, hk, hkc, hik⟩ := hT₁.2 i hi hp₁ c htc
      rcases hH₂.2 j₂ hj₂ hp₂ c hhc with hcj | ⟨a, r₂, ha, hr₂, hac, hrc, har⟩
      · refine ⟨k, by omega, ?_, hwCausalEq_append_left hik⟩
        rw [List.getElem_append_left hk]; exact hkc.trans hcj
      · refine ⟨s₁.length + r₂, by omega, ?_, ?_⟩
        · simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact hrc
        · have h1 := hwCausalEq_append_left (s₂ := s₂) hik
          have h2 : HwCausalEq initN initEv (s₁ ++ s₂) k (s₁.length + a) :=
            hwCausalEq_prog' (by rw [List.length_append]; omega)
              (by rw [List.length_append]; omega) (by omega)
              (by simp only [List.getElem_append_left hk,
                List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                  exact hkc.trans hac.symm)
          have h3 := hwCausalEq_append_right hN hE hWf₂ har
          exact hwCausalEq_trans' h1 (hwCausalEq_trans' h2 h3)

private theorem tailOk_append {initN finN : Vec4 Nat} {initEv finEv : Nat → Nat}
    {s₁ s₂ : SPlan} {p : CoreId × ShapeOp → Bool}
    {ot₁ ot₂ : Option (Vec4 Bool)} {m₂ : Vec4 (Vec4 Bool)}
    (hN : ∀ fid : FifoId,
      s₁.countP (fun x => isPopF fid x.2) ≤ initN.get fid + s₁.countP (fun x => isPushF fid x.2) ∧
      finN.get fid = initN.get fid + s₁.countP (fun x => isPushF fid x.2) -
        s₁.countP (fun x => isPopF fid x.2))
    (hE : ∀ b, b < 10 →
      s₁.countP (fun x => isEvClrB b x.2) ≤ initEv b + s₁.countP (fun x => isEvSetB b x.2) ∧
      finEv b = initEv b + s₁.countP (fun x => isEvSetB b x.2) -
        s₁.countP (fun x => isEvClrB b x.2))
    (hWf₂ : ∀ k (hk : k < s₂.length), sEntryWf (s₂[k]'hk) = true)
    (hT₁ : TailOk initN initEv s₁ p ot₁)
    (hT₂ : TailOk finN finEv s₂ p ot₂)
    (hM₂ : CoreReachOk finN finEv s₂ m₂)
    (hCross : ∀ i j₂ (hi : i < s₁.length) (hj₂ : j₂ < s₂.length),
      p (s₁[i]'hi) = true → p (s₂[j₂]'hj₂) = true →
      HwCausalEq initN initEv (s₁ ++ s₂) i (s₁.length + j₂)) :
    TailOk initN initEv (s₁ ++ s₂) p (optTailMerge ot₁ ot₂ m₂) := by
  cases ot₂ with
  | some v₂ =>
    simp only [optTailMerge]
    obtain ⟨⟨j₂, hj₂, hpj₂⟩, hT₂Body⟩ := hT₂
    refine ⟨⟨s₁.length + j₂, by rw [List.length_append]; omega, ?_⟩, ?_⟩
    · simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hpj₂
    · intro i hi hpi c hvc
      by_cases hlt : i < s₁.length
      · rw [List.getElem_append_left hlt] at hpi
        obtain ⟨k₂, hk₂, hkc, hjk⟩ := hT₂Body j₂ hj₂ hpj₂ c hvc
        refine ⟨s₁.length + k₂, by rw [List.length_append]; omega, ?_,
          hwCausalEq_trans' (hCross i j₂ hlt hj₂ hpi hpj₂)
            (hwCausalEq_append_right hN hE hWf₂ hjk)⟩
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hkc
      · have hi₂ : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (by omega)] at hpi
        obtain ⟨k₂, hk₂, hkc, hik⟩ := hT₂Body (i - s₁.length) hi₂ hpi c hvc
        have heqI : s₁.length + (i - s₁.length) = i := by omega
        refine ⟨s₁.length + k₂, by rw [List.length_append]; omega, ?_,
          heqI ▸ hwCausalEq_append_right hN hE hWf₂ hik⟩
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hkc
  | none =>
    simp only [optTailMerge]
    cases ot₁ with
    | none =>
      intro i hi
      by_cases hlt : i < s₁.length
      · rw [List.getElem_append_left hlt]; exact hT₁ i hlt
      · have hj : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (by omega)]; exact hT₂ _ hj
    | some v₁ =>
      obtain ⟨⟨i₁, hi₁, hpi₁⟩, hT₁Body⟩ := hT₁
      refine ⟨⟨i₁, by rw [List.length_append]; omega,
        by rw [List.getElem_append_left hi₁]; exact hpi₁⟩, ?_⟩
      intro i hi hpi c hvc
      by_cases hlt : i < s₁.length
      · rw [List.getElem_append_left hlt] at hpi
        rw [v4Prop_get] at hvc
        rcases hvc with hv1 | ⟨mid, hvm, hm2⟩
        · obtain ⟨k, hk, hkc, hik⟩ := hT₁Body i hlt hpi c hv1
          exact ⟨k, by rw [List.length_append]; omega,
            by rw [List.getElem_append_left hk]; exact hkc, hwCausalEq_append_left hik⟩
        · obtain ⟨k, hk, hkc, hik⟩ := hT₁Body i hlt hpi mid hvm
          obtain ⟨a, b, ha, hb, hac, hbc, hab⟩ := hM₂ mid c hm2
          refine ⟨s₁.length + b, by rw [List.length_append]; omega, ?_, ?_⟩
          · simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hbc
          · have h1 := hwCausalEq_append_left (s₂ := s₂) hik
            have h2 : HwCausalEq initN initEv (s₁ ++ s₂) k (s₁.length + a) :=
              hwCausalEq_prog' (by rw [List.length_append]; omega)
                (by rw [List.length_append]; omega) (by omega)
                (by simp only [List.getElem_append_left hk,
                  List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                    exact hkc.trans hac.symm)
            have h3 := hwCausalEq_append_right hN hE hWf₂ hab
            exact hwCausalEq_trans' h1 (hwCausalEq_trans' h2 h3)
      · have hj : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (by omega)] at hpi
        exact absurd hpi (by rw [hT₂ _ hj]; decide)

private theorem headOk_append {initN finN : Vec4 Nat} {initEv finEv : Nat → Nat}
    {s₁ s₂ : SPlan} {p : CoreId × ShapeOp → Bool}
    {oh₁ oh₂ : Option (Vec4 Bool)} {m₁ : Vec4 (Vec4 Bool)}
    (hN : ∀ fid : FifoId,
      s₁.countP (fun x => isPopF fid x.2) ≤ initN.get fid + s₁.countP (fun x => isPushF fid x.2) ∧
      finN.get fid = initN.get fid + s₁.countP (fun x => isPushF fid x.2) -
        s₁.countP (fun x => isPopF fid x.2))
    (hE : ∀ b, b < 10 →
      s₁.countP (fun x => isEvClrB b x.2) ≤ initEv b + s₁.countP (fun x => isEvSetB b x.2) ∧
      finEv b = initEv b + s₁.countP (fun x => isEvSetB b x.2) -
        s₁.countP (fun x => isEvClrB b x.2))
    (hWf₂ : ∀ k (hk : k < s₂.length), sEntryWf (s₂[k]'hk) = true)
    (hH₁ : HeadOk initN initEv s₁ p oh₁)
    (hH₂ : HeadOk finN finEv s₂ p oh₂)
    (hM₁ : CoreReachOk initN initEv s₁ m₁)
    (hCross : ∀ i j₂ (hi : i < s₁.length) (hj₂ : j₂ < s₂.length),
      p (s₁[i]'hi) = true → p (s₂[j₂]'hj₂) = true →
      ∃ r, ∃ hr : r < s₁.length + j₂,
        ((s₁ ++ s₂)[r]'(by rw [List.length_append]; omega)).1 = (s₂[j₂]'hj₂).1 ∧
        HwCausalEq initN initEv (s₁ ++ s₂) i r) :
    HeadOk initN initEv (s₁ ++ s₂) p (optHeadMerge oh₁ oh₂ m₁) := by
  cases oh₁ with
  | some v₁ =>
    simp only [optHeadMerge]
    obtain ⟨⟨i₁, hi₁, hpi₁⟩, hH₁Body⟩ := hH₁
    refine ⟨⟨i₁, by rw [List.length_append]; omega,
      by rw [List.getElem_append_left hi₁]; exact hpi₁⟩, ?_⟩
    intro j hj hpj c hvc
    by_cases hlt : j < s₁.length
    · rw [List.getElem_append_left hlt] at hpj ⊢
      rcases hH₁Body j hlt hpj c hvc with hc | ⟨a, r, ha, hr, hac, hrc, har⟩
      · exact Or.inl hc
      · right
        refine ⟨a, r, ha, hr, ?_, ?_, hwCausalEq_append_left har⟩
        · rw [List.getElem_append_left (Nat.lt_trans ha hlt)]; exact hac
        · rw [List.getElem_append_left (Nat.lt_trans hr hlt)]; exact hrc
    · have hj₂ : j - s₁.length < s₂.length := by rw [List.length_append] at hj; omega
      rw [List.getElem_append_right (by omega)] at hpj ⊢
      obtain ⟨r, hr, hrc, hir⟩ := hCross i₁ (j - s₁.length) hi₁ hj₂ hpi₁ hpj
      have hrJ : r < j := by omega
      rcases hH₁Body i₁ hi₁ hpi₁ c hvc with hci | ⟨a, r₁, ha, hr₁, hac, hr1c, har⟩
      · right
        refine ⟨i₁, r, by omega, hrJ, ?_, hrc, hir⟩
        rw [List.getElem_append_left hi₁]; exact hci.symm
      · right
        refine ⟨a, r, by omega, hrJ, ?_, hrc, ?_⟩
        · rw [List.getElem_append_left (Nat.lt_trans ha hi₁)]; exact hac
        · have h1 := hwCausalEq_append_left (s₂ := s₂) har
          have h2 : HwCausalEq initN initEv (s₁ ++ s₂) r₁ i₁ :=
            hwCausalEq_prog' (by rw [List.length_append]; omega)
              (by rw [List.length_append]; omega) (by omega)
              (by simp only [List.getElem_append_left (Nat.lt_trans hr₁ hi₁),
                List.getElem_append_left hi₁]; exact hr1c)
          exact hwCausalEq_trans' h1 (hwCausalEq_trans' h2 hir)
  | none =>
    simp only [optHeadMerge]
    cases oh₂ with
    | none =>
      intro i hi
      by_cases hlt : i < s₁.length
      · rw [List.getElem_append_left hlt]; exact hH₁ i hlt
      · have hj : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (by omega)]; exact hH₂ _ hj
    | some v₂ =>
      obtain ⟨⟨j₂, hj₂, hpj₂⟩, hH₂Body⟩ := hH₂
      refine ⟨⟨s₁.length + j₂, by rw [List.length_append]; omega, ?_⟩, ?_⟩
      · simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hpj₂
      · intro j hj hpj c hvc
        by_cases hlt : j < s₁.length
        · rw [List.getElem_append_left hlt] at hpj
          exact absurd hpj (by rw [hH₁ j hlt]; decide)
        · have hj' : j - s₁.length < s₂.length := by rw [List.length_append] at hj; omega
          rw [List.getElem_append_right (by omega)] at hpj ⊢
          rw [v4Pull_get] at hvc
          rcases hvc with hv2 | ⟨mid, hm1, hvm⟩
          · rcases hH₂Body (j - s₁.length) hj' hpj c hv2 with hc | ⟨a, r, ha, hr, hac, hrc, har⟩
            · exact Or.inl hc
            · right
              refine ⟨s₁.length + a, s₁.length + r, by omega, by omega, ?_, ?_,
                hwCausalEq_append_right hN hE hWf₂ har⟩
              · simp only [List.getElem_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact hac
              · simp only [List.getElem_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact hrc
          · obtain ⟨a₁, b₁, ha₁, hb₁, ha1c, hb1c, hab₁⟩ := hM₁ c mid hm1
            rcases hH₂Body (j - s₁.length) hj' hpj mid hvm with hmid | ⟨a₂, r₂, ha₂, hr₂, ha2c,
              hr2c, har₂⟩
            · right
              refine ⟨a₁, b₁, by omega, by omega, ?_, ?_, hwCausalEq_append_left hab₁⟩
              · rw [List.getElem_append_left ha₁]; exact ha1c
              · rw [List.getElem_append_left hb₁]; exact hb1c.trans hmid
            · right
              refine ⟨a₁, s₁.length + r₂, by omega, by omega, ?_, ?_, ?_⟩
              · rw [List.getElem_append_left ha₁]; exact ha1c
              · simp only [List.getElem_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact hr2c
              · have h1 := hwCausalEq_append_left (s₂ := s₂) hab₁
                have h2 : HwCausalEq initN initEv (s₁ ++ s₂) b₁ (s₁.length + a₂) :=
                  hwCausalEq_prog' (by rw [List.length_append]; omega)
                    (by rw [List.length_append]; omega) (by omega)
                    (by simp only [List.getElem_append_left hb₁,
                      List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                        exact hb1c.trans ha2c.symm)
                have h3 := hwCausalEq_append_right hN hE hWf₂ har₂
                exact hwCausalEq_trans' h1 (hwCausalEq_trans' h2 h3)

private theorem sPlanSerialOk_append {initN finN : Vec4 Nat} {initEv finEv : Nat → Nat}
    {s₁ s₂ : SPlan}
    (hS₁ : SPlanSerialOk initN initEv s₁)
    (hS₂ : SPlanSerialOk finN finEv s₂)
    (hNoAny₁ : ∀ i (hi : i < s₁.length), ∀ fid, (s₁[i]'hi).2 ≠ .pushAny fid)
    (hN : ∀ fid : FifoId,
      s₁.countP (fun x => isPopF fid x.2) ≤ initN.get fid + s₁.countP (fun x => isPushF fid x.2) ∧
      finN.get fid = initN.get fid + s₁.countP (fun x => isPushF fid x.2) -
        s₁.countP (fun x => isPopF fid x.2))
    (hE : ∀ b, b < 10 →
      s₁.countP (fun x => isEvClrB b x.2) ≤ initEv b + s₁.countP (fun x => isEvSetB b x.2) ∧
      finEv b = initEv b + s₁.countP (fun x => isEvSetB b x.2) -
        s₁.countP (fun x => isEvClrB b x.2)) :
    SPlanSerialOk initN initEv (s₁ ++ s₂) := by
  have takeR : ∀ k, (s₁ ++ s₂).take (s₁.length + k) = s₁ ++ s₂.take k := fun k => by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hlt : i < s₁.length
    · rw [List.getElem_append_left hlt]; exact hS₁.1 i hlt
    · have hj : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
      rw [List.getElem_append_right (by omega)]; exact hS₂.1 _ hj
  · by_cases hlt : i < s₁.length
    · have h1 := hS₁.2 i hlt
      simp only [List.getElem_append_left hlt]
      cases hop : (s₁[i]'hlt).2 with
      | push fid | pushAny fid =>
        rw [hop] at h1; dsimp only at h1
        refine ⟨by simp only [pushRankBefore, popRankBefore,
          List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact h1.1,
          fun j hj => by rw [List.getElem_append_left (Nat.lt_trans hj hlt)]; exact h1.2 j hj⟩
      | pop fid =>
        rw [hop] at h1; dsimp only at h1
        refine ⟨by simp only [pushRankBefore, popRankBefore,
          List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact h1.1,
          fun j hj => by rw [List.getElem_append_left (Nat.lt_trans hj hlt)]; exact h1.2 j hj⟩
      | evSet b | evWait b =>
        rw [hop] at h1; dsimp only at h1
        simpa only [setRankBefore, clrRankBefore,
          List.take_append_of_le_length (Nat.le_of_lt hlt)] using h1
      | evClr b =>
        rw [hop] at h1; dsimp only at h1
        rcases h1 with ⟨hb, w, hw, hwc, hww, hcr⟩
        refine ⟨by simpa only [setRankBefore, clrRankBefore,
          List.take_append_of_le_length (Nat.le_of_lt hlt)] using hb,
          w, hw, by rw [List.getElem_append_left (Nat.lt_trans hw hlt)]; exact hwc,
          by rw [List.getElem_append_left (Nat.lt_trans hw hlt)]; exact hww,
          by simpa only [clrRankBefore, List.take_append_of_le_length (Nat.le_of_lt hlt),
            List.take_append_of_le_length (Nat.le_of_lt (Nat.lt_trans hw hlt))] using hcr⟩
      | halt => trivial
    · have hj : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
      have h2 := hS₂.2 (i - s₁.length) hj
      have heqI : i = s₁.length + (i - s₁.length) := by omega
      have htakeI : (s₁ ++ s₂).take i = s₁ ++ s₂.take (i - s₁.length) := by
        rw [← takeR (i - s₁.length), ← heqI]
      simp only [List.getElem_append_right (show s₁.length ≤ i by omega)]
      cases hop : (s₂[i - s₁.length]'hj).2 with
      | push fid | pushAny fid =>
        rw [hop] at h2; dsimp only at h2
        have ⟨hleN, heqN⟩ := hN fid
        refine ⟨?_, fun j hjLt => ?_⟩
        · simp only [pushRankBefore, popRankBefore, htakeI, List.countP_append]
          simp only [pushRankBefore, popRankBefore] at h2; omega
        · by_cases hjs : j < s₁.length
          · rw [List.getElem_append_left hjs]; exact hNoAny₁ j hjs fid
          · rw [List.getElem_append_right (by omega)]; exact h2.2 (j - s₁.length) (by omega)
      | pop fid =>
        rw [hop] at h2; dsimp only at h2
        have ⟨hleN, heqN⟩ := hN fid
        refine ⟨?_, fun j hjLt => ?_⟩
        · simp only [pushRankBefore, popRankBefore, htakeI, List.countP_append]
          simp only [pushRankBefore, popRankBefore] at h2; omega
        · by_cases hjs : j < s₁.length
          · rw [List.getElem_append_left hjs]; exact hNoAny₁ j hjs fid
          · rw [List.getElem_append_right (by omega)]; exact h2.2 (j - s₁.length) (by omega)
      | evSet b =>
        rw [hop] at h2; dsimp only at h2
        have hwf := hS₂.1 (i - s₁.length) hj
        have hpi : s₂[i - s₁.length]'hj = ((s₂[i - s₁.length]'hj).1, .evSet b) := Prod.ext rfl hop
        rw [hpi] at hwf; simp only [sEntryWf, Bool.and_eq_true] at hwf
        have hbLt : b < 10 := by have := of_decide_eq_true hwf.1; omega
        have ⟨hleE, heqE⟩ := hE b hbLt
        simp only [setRankBefore, clrRankBefore, htakeI, List.countP_append]
        simp only [setRankBefore, clrRankBefore] at h2; omega
      | evWait b =>
        rw [hop] at h2; dsimp only at h2
        have hwf := hS₂.1 (i - s₁.length) hj
        have hpi : s₂[i - s₁.length]'hj = ((s₂[i - s₁.length]'hj).1, .evWait b) := Prod.ext rfl hop
        rw [hpi] at hwf; simp only [sEntryWf, Bool.and_eq_true] at hwf
        have hbLt : b < 10 := by have := of_decide_eq_true hwf.1; omega
        have ⟨hleE, heqE⟩ := hE b hbLt
        simp only [setRankBefore, clrRankBefore, htakeI, List.countP_append]
        simp only [setRankBefore, clrRankBefore] at h2; omega
      | evClr b =>
        rw [hop] at h2; dsimp only at h2
        have hwf := hS₂.1 (i - s₁.length) hj
        have hpi : s₂[i - s₁.length]'hj = ((s₂[i - s₁.length]'hj).1, .evClr b) := Prod.ext rfl hop
        rw [hpi] at hwf; simp only [sEntryWf, Bool.and_eq_true] at hwf
        have hbLt : b < 10 := by have := of_decide_eq_true hwf.1; omega
        have ⟨hleE, heqE⟩ := hE b hbLt
        rcases h2 with ⟨hbal, w, hw, hwc, hww, hcr⟩
        refine ⟨?_, s₁.length + w, by omega, ?_, ?_, ?_⟩
        · simp only [setRankBefore, clrRankBefore, htakeI, List.countP_append]
          simp only [setRankBefore, clrRankBefore] at hbal; omega
        · simp only [List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]; exact hwc
        · simp only [List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]; exact hww
        · simp only [clrRankBefore, htakeI, takeR, List.countP_append]
          simp only [clrRankBefore] at hcr; omega
      | halt => trivial

public section

theorem SegBundle.append {s₁ s₂ : SPlan} {sum₁ sum₂ : SegSummary}
    (hGlue : checkGlue sum₁ sum₂ = true)
    (hB₁ : SegBundle s₁ sum₁) (hB₂ : SegBundle s₂ sum₂) :
    SegBundle (s₁ ++ s₂) (mergeSummary sum₁ sum₂) := by
  unfold checkGlue at hGlue
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hGlue
  rcases hGlue with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoAny1, hFinN⟩, hFinEv⟩, hPu0⟩, hPu1⟩, hPu2⟩, hPu3⟩,
      hPo0⟩, hPo1⟩, hPo2⟩, hPo3⟩, hAny3⟩, hEvGlue⟩
  rcases hB₁ with ⟨hIE1, hFE1, hCT1, hSH1, ⟨hSer1, hCaus1⟩, hN1, hE1, hNA1, hM1,
    hPuT1, hPuH1, hPoT1, hPoH1, hClT1, hSeH1, hAnH1⟩
  rcases hB₂ with ⟨hIE2, hFE2, hCT2, hSH2, ⟨hSer2, hCaus2⟩, hN2, hE2, hNA2, hM2,
    hPuT2, hPuH2, hPoT2, hPoH2, hClT2, hSeH2, hAnH2⟩
  have hPuGlue : ∀ fid : FifoId, optGlue (sum₁.pushTail.get fid) (sum₂.pushHead.get fid) = true :=
    by
    intro ⟨k, hk⟩; match k, hk with
    | 0, _ => exact hPu0 | 1, _ => exact hPu1 | 2, _ => exact hPu2 | 3, _ => exact hPu3
  have hPoGlue : ∀ fid : FifoId, optGlue (sum₁.popTail.get fid) (sum₂.popHead.get fid) = true := by
    intro ⟨k, hk⟩; match k, hk with
    | 0, _ => exact hPo0 | 1, _ => exact hPo1 | 2, _ => exact hPo2 | 3, _ => exact hPo3
  have hN1' : ∀ fid : FifoId,
      s₁.countP (fun x => isPopF fid x.2) ≤ sum₁.initN.get fid + s₁.countP (fun x =>
        isPushF fid x.2) ∧
      sum₂.initN.get fid = sum₁.initN.get fid + s₁.countP (fun x => isPushF fid x.2) -
        s₁.countP (fun x => isPopF fid x.2) := fun fid => by
    have h := hN1 fid; rwa [hFinN] at h
  have hE1' : ∀ b, b < 10 →
      s₁.countP (fun x => isEvClrB b x.2) ≤ evAt sum₁.initEv b + s₁.countP (fun x =>
        isEvSetB b x.2) ∧
      evAt sum₂.initEv b = evAt sum₁.initEv b + s₁.countP (fun x => isEvSetB b x.2) -
        s₁.countP (fun x => isEvClrB b x.2) := fun b hb => by
    have h := hE1 b hb; rwa [hFinEv] at h
  have hCrossPush : ∀ fid i j₂ (hi : i < s₁.length) (hj₂ : j₂ < s₂.length),
      isPushF fid (s₁[i]'hi).2 = true → isPushF fid (s₂[j₂]'hj₂).2 = true →
      ∃ r, ∃ hr : r < s₁.length + j₂,
        ((s₁ ++ s₂)[r]'(by rw [List.length_append]; omega)).1 = (s₂[j₂]'hj₂).1 ∧
        HwCausalEq sum₁.initN (evAt sum₁.initEv) (s₁ ++ s₂) i r := fun fid i j₂ hi hj₂ h1 h2 =>
    glue_cross hN1' hE1' hSer2.1 (hPuT1 fid) (hPuH2 fid) (hPuGlue fid) hi hj₂ h1 h2
  have hCrossPop : ∀ fid i j₂ (hi : i < s₁.length) (hj₂ : j₂ < s₂.length),
      isPopF fid (s₁[i]'hi).2 = true → isPopF fid (s₂[j₂]'hj₂).2 = true →
      ∃ r, ∃ hr : r < s₁.length + j₂,
        ((s₁ ++ s₂)[r]'(by rw [List.length_append]; omega)).1 = (s₂[j₂]'hj₂).1 ∧
        HwCausalEq sum₁.initN (evAt sum₁.initEv) (s₁ ++ s₂) i r := fun fid i j₂ hi hj₂ h1 h2 =>
    glue_cross hN1' hE1' hSer2.1 (hPoT1 fid) (hPoH2 fid) (hPoGlue fid) hi hj₂ h1 h2
  have hCrossEv : ∀ b (hb : b < 10) i j₂ (hi : i < s₁.length) (hj₂ : j₂ < s₂.length),
      isEvClrB b (s₁[i]'hi).2 = true → isEvSetB b (s₂[j₂]'hj₂).2 = true →
      ∃ r, ∃ hr : r < s₁.length + j₂,
        ((s₁ ++ s₂)[r]'(by rw [List.length_append]; omega)).1 = (s₂[j₂]'hj₂).1 ∧
        HwCausalEq sum₁.initN (evAt sum₁.initEv) (s₁ ++ s₂) i r := fun b hb i j₂ hi hj₂ h1 h2 =>
    glue_cross hN1' hE1' hSer2.1 (hClT1 b hb) (hSeH2 b hb)
      (hEvGlue b (List.mem_range.mpr hb)) hi hj₂ h1 h2
  have hCrossAny : ∀ i j₂ (hi : i < s₁.length) (hj₂ : j₂ < s₂.length),
      isPopF 3 (s₁[i]'hi).2 = true → (s₂[j₂]'hj₂).2 = .pushAny 3 →
      ∃ r, ∃ hr : r < s₁.length + j₂,
        ((s₁ ++ s₂)[r]'(by rw [List.length_append]; omega)).1 = (s₂[j₂]'hj₂).1 ∧
        HwCausalEq sum₁.initN (evAt sum₁.initEv) (s₁ ++ s₂) i r := fun i j₂ hi hj₂ h1 h2 =>
    glue_cross hN1' hE1' hSer2.1 (hPoT1 3) hAnH2 hAny3 hi hj₂ h1 (by simp [h2])
  have mkOrd : ∀ {p₁ p₂ : CoreId × ShapeOp → Bool},
      (∀ i j (hi : i < s₁.length) (hj : j < s₁.length), i < j → p₁ (s₁[i]'hi) = true →
        p₂ (s₁[j]'hj) = true →
        ∃ r, ∃ hr : r < j, (s₁[r]'(Nat.lt_trans hr hj)).1 = (s₁[j]'hj).1 ∧
          HwCausalEq sum₁.initN (evAt sum₁.initEv) s₁ i r) →
      (∀ i j (hi : i < s₂.length) (hj : j < s₂.length), i < j → p₁ (s₂[i]'hi) = true →
        p₂ (s₂[j]'hj) = true →
        ∃ r, ∃ hr : r < j, (s₂[r]'(Nat.lt_trans hr hj)).1 = (s₂[j]'hj).1 ∧
          HwCausalEq sum₂.initN (evAt sum₂.initEv) s₂ i r) →
      (∀ i j₂ (hi : i < s₁.length) (hj₂ : j₂ < s₂.length), p₁ (s₁[i]'hi) = true →
        p₂ (s₂[j₂]'hj₂) = true →
        ∃ r, ∃ hr : r < s₁.length + j₂,
          ((s₁ ++ s₂)[r]'(by rw [List.length_append]; omega)).1 = (s₂[j₂]'hj₂).1 ∧
          HwCausalEq sum₁.initN (evAt sum₁.initEv) (s₁ ++ s₂) i r) →
      ∀ i j (hi : i < (s₁ ++ s₂).length) (hj : j < (s₁ ++ s₂).length), i < j →
        p₁ ((s₁ ++ s₂)[i]'hi) = true → p₂ ((s₁ ++ s₂)[j]'hj) = true →
        ∃ r, ∃ hr : r < j, ((s₁ ++ s₂)[r]'(Nat.lt_trans hr hj)).1 = ((s₁ ++ s₂)[j]'hj).1 ∧
          HwCausalEq sum₁.initN (evAt sum₁.initEv) (s₁ ++ s₂) i r := by
    intro p₁ p₂ h1 h2 hX i j hi hj hlt hp1 hp2
    by_cases hj1 : j < s₁.length
    · have hi1 : i < s₁.length := by omega
      rw [List.getElem_append_left hi1] at hp1
      rw [List.getElem_append_left hj1] at hp2 ⊢
      obtain ⟨r, hr, hrc, hir⟩ := h1 i j hi1 hj1 hlt hp1 hp2
      exact ⟨r, hr, by rw [List.getElem_append_left (Nat.lt_trans hr hj1)]; exact hrc,
        hwCausalEq_append_left hir⟩
    · have hj2 : j - s₁.length < s₂.length := by rw [List.length_append] at hj; omega
      rw [List.getElem_append_right (by omega)] at hp2 ⊢
      by_cases hi1 : i < s₁.length
      · rw [List.getElem_append_left hi1] at hp1
        obtain ⟨r, hr, hrc, hir⟩ := hX i (j - s₁.length) hi1 hj2 hp1 hp2
        exact ⟨r, by omega, hrc, hir⟩
      · have hi2 : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (by omega)] at hp1
        obtain ⟨r, hr, hrc, hir⟩ := h2 (i - s₁.length) (j - s₁.length) hi2 hj2 (by omega) hp1 hp2
        have heqI : s₁.length + (i - s₁.length) = i := by omega
        refine ⟨s₁.length + r, by omega, ?_, heqI ▸ hwCausalEq_append_right hN1' hE1' hSer2.1 hir⟩
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hrc
  have hCausal : SPlanCausalOk sum₁.initN (evAt sum₁.initEv) (s₁ ++ s₂) := by
    refine ⟨fun i j hi hj hlt fid =>
        mkOrd (p₁ := fun x => isPushF fid x.2) (p₂ := fun x => isPushF fid x.2)
          (fun a b ha hb h => hCaus1.1 a b ha hb h fid)
          (fun a b ha hb h => hCaus2.1 a b ha hb h fid) (hCrossPush fid) i j hi hj hlt,
      fun i j hi hj hlt fid =>
        mkOrd (p₁ := fun x => isPopF fid x.2) (p₂ := fun x => isPopF fid x.2)
          (fun a b ha hb h => hCaus1.2.1 a b ha hb h fid)
          (fun a b ha hb h => hCaus2.2.1 a b ha hb h fid) (hCrossPop fid) i j hi hj hlt,
      fun i j hi hj hlt b hci hsj => ?_,
      fun i j hi hj hlt hpi haj => ?_⟩
    · have hbLt : b < 10 := by
        have hw := (sPlanSerialOk_append hSer1 hSer2 (hNA1 hNoAny1) hN1' hE1').1 j hj
        have hbj : ((s₁ ++ s₂)[j]'hj).2 = .evSet b := by
          cases h2 : ((s₁ ++ s₂)[j]'hj).2 <;> simp [isEvSetB, h2] at hsj; subst hsj; rfl
        have hpj : (s₁ ++ s₂)[j]'hj = (((s₁ ++ s₂)[j]'hj).1, .evSet b) := Prod.ext rfl hbj
        rw [hpj] at hw; simp only [sEntryWf, Bool.and_eq_true] at hw
        have := of_decide_eq_true hw.1; omega
      exact mkOrd (p₁ := fun x => isEvClrB b x.2) (p₂ := fun x => isEvSetB b x.2)
        (fun a c ha hc h => hCaus1.2.2.1 a c ha hc h b)
        (fun a c ha hc h => hCaus2.2.2.1 a c ha hc h b) (hCrossEv b hbLt) i j hi hj hlt hci hsj
    · exact mkOrd (p₁ := fun x => isPopF 3 x.2) (p₂ := fun x => x.2 == .pushAny 3)
        (fun a c ha hc h ha1 hc1 => hCaus1.2.2.2 a c ha hc h ha1 (beq_iff_eq.mp hc1))
        (fun a c ha hc h ha1 hc1 => hCaus2.2.2.2 a c ha hc h ha1 (beq_iff_eq.mp hc1))
        (fun a c ha hc ha1 hc1 => hCrossAny a c ha hc ha1 (beq_iff_eq.mp hc1))
        i j hi hj hlt hpi (by simp [haj])
  refine ⟨hIE1, hFE2, by simp [mergeSummary], by simp [mergeSummary],
    ⟨sPlanSerialOk_append hSer1 hSer2 (hNA1 hNoAny1) hN1' hE1', hCausal⟩,
    fun fid => ?_, fun b hb => ?_, fun hna i hi fid => ?_, ?_,
    fun fid => ?_, fun fid => ?_, fun fid => ?_, fun fid => ?_,
    fun b hb => ?_, fun b hb => ?_, ?_⟩
  · have ⟨hle1, heq1⟩ := hN1' fid; have ⟨hle2, heq2⟩ := hN2 fid
    simp only [mergeSummary, List.countP_append]; omega
  · have ⟨hle1, heq1⟩ := hE1' b hb; have ⟨hle2, heq2⟩ := hE2 b hb
    simp only [mergeSummary, List.countP_append]; omega
  · simp only [mergeSummary, Bool.and_eq_true] at hna
    by_cases hlt : i < s₁.length
    · rw [List.getElem_append_left hlt]; exact hNA1 hna.1 i hlt fid
    · have hj : i - s₁.length < s₂.length := by rw [List.length_append] at hi; omega
      rw [List.getElem_append_right (by omega)]; exact hNA2 hna.2 _ hj fid
  · intro c1 c2 hc
    simp only [mergeSummary, m4Compose_get] at hc
    rcases hc with h2 | h1 | ⟨mid, h1, h2⟩
    · obtain ⟨a, b, ha, hb, hac, hbc, hab⟩ := hM2 c1 c2 h2
      refine ⟨s₁.length + a, s₁.length + b, by rw [List.length_append]; omega,
        by rw [List.length_append]; omega, ?_, ?_, hwCausalEq_append_right hN1' hE1' hSer2.1 hab⟩
      · simp only [List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; exact hac
      · simp only [List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; exact hbc
    · obtain ⟨a, b, ha, hb, hac, hbc, hab⟩ := hM1 c1 c2 h1
      exact ⟨a, b, by rw [List.length_append]; omega, by rw [List.length_append]; omega,
        by rw [List.getElem_append_left ha]; exact hac,
        by rw [List.getElem_append_left hb]; exact hbc, hwCausalEq_append_left hab⟩
    · obtain ⟨a₁, b₁, ha₁, hb₁, ha1c, hb1c, hab₁⟩ := hM1 c1 mid h1
      obtain ⟨a₂, b₂, ha₂, hb₂, ha2c, hb2c, hab₂⟩ := hM2 mid c2 h2
      refine ⟨a₁, s₁.length + b₂, by rw [List.length_append]; omega,
        by rw [List.length_append]; omega, by rw [List.getElem_append_left ha₁]; exact ha1c, ?_, ?_⟩
      · simp only [List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; exact hb2c
      · exact hwCausalEq_trans' (hwCausalEq_append_left hab₁)
          (hwCausalEq_trans' (hwCausalEq_prog' (by rw [List.length_append]; omega)
            (by rw [List.length_append]; omega) (by omega)
            (by simp only [List.getElem_append_left hb₁,
              List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                exact hb1c.trans ha2c.symm))
            (hwCausalEq_append_right hN1' hE1' hSer2.1 hab₂))
  · have hget : (mergeSummary sum₁ sum₂).pushTail.get fid =
        optTailMerge (sum₁.pushTail.get fid) (sum₂.pushTail.get fid) sum₂.coreReach := by
      rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hget]
    exact tailOk_append hN1' hE1' hSer2.1 (hPuT1 fid) (hPuT2 fid) hM2
      (fun i j₂ hi hj₂ h1 h2 => by
        obtain ⟨r, hr, hrc, hir⟩ := hCrossPush fid i j₂ hi hj₂ h1 h2
        exact hwCausalEq_trans' hir (hwCausalEq_prog' (by rw [List.length_append]; omega)
          (by rw [List.length_append]; omega) (by omega)
          (by simp only [List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]; exact hrc)))
  · have hget : (mergeSummary sum₁ sum₂).pushHead.get fid =
        optHeadMerge (sum₁.pushHead.get fid) (sum₂.pushHead.get fid) sum₁.coreReach := by
      rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hget]
    exact headOk_append hN1' hE1' hSer2.1 (hPuH1 fid) (hPuH2 fid) hM1 (hCrossPush fid)
  · have hget : (mergeSummary sum₁ sum₂).popTail.get fid =
        optTailMerge (sum₁.popTail.get fid) (sum₂.popTail.get fid) sum₂.coreReach := by
      rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hget]
    exact tailOk_append hN1' hE1' hSer2.1 (hPoT1 fid) (hPoT2 fid) hM2
      (fun i j₂ hi hj₂ h1 h2 => by
        obtain ⟨r, hr, hrc, hir⟩ := hCrossPop fid i j₂ hi hj₂ h1 h2
        exact hwCausalEq_trans' hir (hwCausalEq_prog' (by rw [List.length_append]; omega)
          (by rw [List.length_append]; omega) (by omega)
          (by simp only [List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]; exact hrc)))
  · have hget : (mergeSummary sum₁ sum₂).popHead.get fid =
        optHeadMerge (sum₁.popHead.get fid) (sum₂.popHead.get fid) sum₁.coreReach := by
      rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hget]
    exact headOk_append hN1' hE1' hSer2.1 (hPoH1 fid) (hPoH2 fid) hM1 (hCrossPop fid)
  · have hget : (mergeSummary sum₁ sum₂).clrTail.getD b none =
        optTailMerge (sum₁.clrTail.getD b none) (sum₂.clrTail.getD b none) sum₂.coreReach := by
      simp [mergeSummary, List.getD_eq_getElem?_getD, hb]
    rw [hget]
    exact tailOk_append hN1' hE1' hSer2.1 (hClT1 b hb) (hClT2 b hb) hM2
      (fun i j₂ hi hj₂ h1 h2 => by
        have hw1 := hSer1.1 i hi; have hw2 := hSer2.1 j₂ hj₂
        have hb1 : (s₁[i]'hi).2 = .evClr b :=
          by cases h : (s₁[i]'hi).2 <;> simp [isEvClrB, h] at h1; subst h1; rfl
        have hb2 : (s₂[j₂]'hj₂).2 = .evClr b :=
          by cases h : (s₂[j₂]'hj₂).2 <;> simp [isEvClrB, h] at h2; subst h2; rfl
        have hp1 : s₁[i]'hi = ((s₁[i]'hi).1, .evClr b) := Prod.ext rfl hb1
        have hp2 : s₂[j₂]'hj₂ = ((s₂[j₂]'hj₂).1, .evClr b) := Prod.ext rfl hb2
        rw [hp1] at hw1; rw [hp2] at hw2
        simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hw1 hw2
        exact hwCausalEq_prog' (by rw [List.length_append]; omega)
          (by rw [List.length_append]; omega) (by omega)
          (by simp only [List.getElem_append_left hi,
            List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              exact hw1.2.symm.trans hw2.2))
  · have hget : (mergeSummary sum₁ sum₂).setHead.getD b none =
        optHeadMerge (sum₁.setHead.getD b none) (sum₂.setHead.getD b none) sum₁.coreReach := by
      simp [mergeSummary, List.getD_eq_getElem?_getD, hb]
    rw [hget]
    exact headOk_append hN1' hE1' hSer2.1 (hSeH1 b hb) (hSeH2 b hb) hM1
      (fun i j₂ hi hj₂ h1 h2 => by
        have hw1 := hSer1.1 i hi; have hw2 := hSer2.1 j₂ hj₂
        have hb1 : (s₁[i]'hi).2 = .evSet b :=
          by cases h : (s₁[i]'hi).2 <;> simp [isEvSetB, h] at h1; subst h1; rfl
        have hb2 : (s₂[j₂]'hj₂).2 = .evSet b :=
          by cases h : (s₂[j₂]'hj₂).2 <;> simp [isEvSetB, h] at h2; subst h2; rfl
        have hp1 : s₁[i]'hi = ((s₁[i]'hi).1, .evSet b) := Prod.ext rfl hb1
        have hp2 : s₂[j₂]'hj₂ = ((s₂[j₂]'hj₂).1, .evSet b) := Prod.ext rfl hb2
        rw [hp1] at hw1; rw [hp2] at hw2
        simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hw1 hw2
        exact ⟨i, by omega, by rw [List.getElem_append_left hi]; exact hw1.2.symm.trans hw2.2,
          .refl i (by rw [List.length_append]; omega)⟩)
  · exact headOk_append hN1' hE1' hSer2.1 hAnH1 hAnH2 hM1
      (fun i _ hi _ h1 => absurd (beq_iff_eq.mp h1) (hNA1 hNoAny1 i hi 3))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
