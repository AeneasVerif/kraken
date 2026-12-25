/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardTreeBound
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0MpTreeBound`: Must-Pick `SOS1` Group-Split BnB Potential & Finite Termination

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) combinatorial potential and finite termination
theory for Stage-2 `ℓ₀` Branch-and-Bound with active disjoint must-pick (`SOS1`) groups:

1. **Weighted Support Potential (`binomWeightSum`, `mpNodePotential`, `mpStackPotential`):**
   - `MpNode p` tracks partial assignment `ν : Fin p → NodeState` plus active pairwise-disjoint
     must-pick groups `mps : List (Fin p → Bool)`.
   - `mpNodeWeight K nd := ((2 + |mps|) * binomSum uFree rEff + binomWeightSum uFree rEff) *
     ∏_{G ∈ mps} |G|` and `mpNodePotential K nd := mpNodeWeight K nd - 1`.
2. **Strict Descent Across Every Stage-2 Tree Transition (`MpBnbStep`):**
   - `pop` (prune / leaf / infeasible)
   - `screenBranch` (standard `fixed0` / `fixed1` branch on free undecided variable after screening)
   - `clusterBranch` (`clusterFixAll0` vs `clusterFixOne1` on a free undecided cluster)
   - `mustPickGroupBranch` (fixes undecided disjoint `G` (`|G| ≥ 2`) to `fixed0` vs adds `G` to
     `mps`)
   - `mustPickHalfSplit` (splits active `G = G₁ ⊔ G₂` into nonempty disjoint halves with optional
     immediate singleton collapse on either or both children)
   - `mustPickSingletonCollapse` (collapses size-1 active must-pick group `{j}` into `fixed1`)
   - `mustPickDom0Screen` (fixes a dominated member of active `G` (`|G| ≥ 2`) to `fixed0`)
3. **Polynomial-in-`p` Finite Termination (`mp_bnb_terminates_within_bound` &
   `mp_bnb_root_terminates_within_bound`):**
   - Any valid `MpBnbStep` trace starting from a well-formed stack terminates in at most
     `mpStackPotential K (trace 0)` steps, and from root in at most
     `2 * binomSum p K + binomWeightSum p K - 1 ≤ (K + 2) * (p + 1) ^ K - 1` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 1. Definitions: `binomWeightSum`, `MpNode`, Well-Formedness, & `MpBnbStep` -/

/-- Cardinality-weighted partial binomial sum `∑_{k=0}^{r} k * C(n, k)` counting total remaining
active free variables across all `≤ r`-sparse supports of size-`n` free coordinates. -/
@[expose] public def binomWeightSum (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => binomWeightSum n k + (k + 1) * natChoose n (k + 1)

/-- Branch-and-Bound node state with active disjoint must-pick (`SOS1`) groups. -/
public structure MpNode (p : Nat) where
  ν : Fin p → NodeState
  mps : List (Fin p → Bool)

/-- Whether coordinate `j` belongs to any active must-pick group in `mps`. -/
@[expose] public def inAnyMp {p : Nat} (mps : List (Fin p → Bool)) (j : Fin p) : Bool :=
  mps.any (fun G => G j)

/-- Pairwise disjointness of active must-pick groups in `mps`. -/
@[expose] public def PairwiseDisjointGroups {p : Nat} : List (Fin p → Bool) → Prop
  | [] => True
  | G :: rest =>
      (∀ H ∈ rest, ∀ j : Fin p, G j = true → H j = false) ∧ PairwiseDisjointGroups rest

/-- Well-formedness invariant for an `MpNode`: every active must-pick group is nonempty, consists
entirely of undecided variables in `nd.ν`, and is pairwise disjoint from all other groups. -/
@[expose] public def MpNodeWf {p : Nat} (nd : MpNode p) : Prop :=
  (∀ G ∈ nd.mps, 1 ≤ finCount G) ∧
  (∀ G ∈ nd.mps, ∀ j : Fin p, G j = true → nd.ν j = .undec) ∧
  PairwiseDisjointGroups nd.mps

/-- Stack-wide well-formedness invariant for open `MpNode` stacks. -/
@[expose] public def MpStackWf {p : Nat} (stk : List (MpNode p)) : Prop :=
  ∀ nd ∈ stk, MpNodeWf nd

/-- Count of free undecided coordinates (undecided in `nd.ν` and outside all active `nd.mps`). -/
@[expose] public def mpFreeUndecCount {p : Nat} (nd : MpNode p) : Nat :=
  finCount (fun j => (nd.ν j == .undec) && !(inAnyMp nd.mps j))

/-- Product of active must-pick group sizes `∏_{G ∈ mps} |G|`. -/
@[expose] public def mpGroupProd {p : Nat} : List (Fin p → Bool) → Nat
  | [] => 1
  | G :: rest => finCount G * mpGroupProd rest

/-- Exact weighted-support count for `nd` under cardinality cap `K`:
`((2 + |mps|) * binomSum uFree rEff + binomWeightSum uFree rEff) * ∏_{G ∈ mps} |G|`. -/
@[expose] public def mpNodeWeight {p : Nat} (K : Nat) (nd : MpNode p) : Nat :=
  let uFree := mpFreeUndecCount nd
  let rEff := K - (nodeFixed1Count nd.ν + nd.mps.length)
  ((2 + nd.mps.length) * binomSum uFree rEff + binomWeightSum uFree rEff) * mpGroupProd nd.mps

/-- Well-founded `Nat` potential for a single `MpNode`: `mpNodeWeight K nd - 1`. -/
@[expose] public def mpNodePotential {p : Nat} (K : Nat) (nd : MpNode p) : Nat :=
  mpNodeWeight K nd - 1

/-- Total remaining potential across an open stack of `MpNode`s. -/
@[expose] public def mpStackPotential {p : Nat} (K : Nat) (stk : List (MpNode p)) : Nat :=
  (stk.map (mpNodePotential K)).sum

/-- Monotone screening on free undecided variables (leaving active must-pick group members intact).
-/
@[expose] public def MpScreenRefines {p : Nat} (nd : MpNode p) (ν' : Fin p → NodeState) : Prop :=
  ScreenRefines nd.ν ν' ∧ ∀ j : Fin p, inAnyMp nd.mps j = true → ν' j = nd.ν j

/-- Fix every member of group `G` to `.fixed0`. -/
@[expose] public def fixGroup0 {p : Nat} (G : Fin p → Bool)
    (ν : Fin p → NodeState) : Fin p → NodeState :=
  fun j => if G j then .fixed0 else ν j

/-- Remove a single member `j` from a must-pick group `G`. -/
@[expose] public def mpRemoveFromGroup {p : Nat} (G : Fin p → Bool) (j : Fin p) : Fin p → Bool :=
  fun i => if i = j then false else G i

/-- Resolution of a nonempty half-split subgroup `G'`: either retain `G'` in `l₁ ++ G' :: l₂`, or
(when `G'` is a singleton `{jStar}`) immediately collapse it to `ν[jStar := .fixed1]`. -/
public inductive MpResolveSubgroup {p : Nat} (ν : Fin p → NodeState)
    (l₁ l₂ : List (Fin p → Bool)) (G' : Fin p → Bool) : MpNode p → Prop where
  | keep : MpResolveSubgroup ν l₁ l₂ G' ⟨ν, l₁ ++ G' :: l₂⟩
  | collapse (jStar : Fin p) (hmem : G' jStar = true)
      (huniq : ∀ i : Fin p, G' i = true → i = jStar) :
      MpResolveSubgroup ν l₁ l₂ G' ⟨setAssign ν jStar .fixed1, l₁ ++ l₂⟩

/-- Valid single-step transition of a Stage-2 `ℓ₀` BnB solver with `SOS1` must-pick group
branching, half-splitting, singleton collapse, and dominated-member `fixed0` screening. -/
public inductive MpBnbStep {p : Nat} (K : Nat) :
    List (MpNode p) → List (MpNode p) → Prop where
  | pop {nd : MpNode p} {rest : List (MpNode p)} :
      MpBnbStep K (nd :: rest) rest
  | screenBranch {nd : MpNode p} {ν' : Fin p → NodeState} {j : Fin p}
      {rest : List (MpNode p)}
      (hscr : MpScreenRefines nd ν')
      (hu : ν' j = .undec) (hfree : inAnyMp nd.mps j = false)
      (hlt : nodeFixed1Count ν' + nd.mps.length < K) :
      MpBnbStep K (nd :: rest)
        (⟨setAssign ν' j .fixed0, nd.mps⟩ :: ⟨setAssign ν' j .fixed1, nd.mps⟩ :: rest)
  | clusterBranch {nd : MpNode p} {ν' : Fin p → NodeState} (C : Fin p → Bool)
      {jStar : Fin p} {rest : List (MpNode p)}
      (hscr : MpScreenRefines nd ν')
      (hC : C jStar = true) (hu : ν' jStar = .undec)
      (hCfree : ∀ i : Fin p, C i = true → inAnyMp nd.mps i = false)
      (hlt : nodeFixed1Count ν' + nd.mps.length < K) :
      MpBnbStep K (nd :: rest)
        (⟨clusterFixAll0 C ν', nd.mps⟩ :: ⟨clusterFixOne1 C ν' jStar, nd.mps⟩ :: rest)
  | mustPickGroupBranch {nd : MpNode p} {ν' : Fin p → NodeState} (G : Fin p → Bool)
      {rest : List (MpNode p)}
      (hscr : MpScreenRefines nd ν')
      (hGsize : 2 ≤ finCount G)
      (hGundec : ∀ i : Fin p, G i = true → ν' i = .undec)
      (hGfree : ∀ i : Fin p, G i = true → inAnyMp nd.mps i = false)
      (hlt : nodeFixed1Count ν' + nd.mps.length < K) :
      MpBnbStep K (nd :: rest)
        (⟨fixGroup0 G ν', nd.mps⟩ :: ⟨ν', G :: nd.mps⟩ :: rest)
  | mustPickHalfSplit {nd : MpNode p} {l₁ l₂ : List (Fin p → Bool)}
      (G G₁ G₂ : Fin p → Bool) {child₁ child₂ : MpNode p} {rest : List (MpNode p)}
      (hmps : nd.mps = l₁ ++ G :: l₂)
      (hpart : ∀ i : Fin p, G i = (G₁ i || G₂ i))
      (hdisj : ∀ i : Fin p, G₁ i = true → G₂ i = false)
      (hG1 : 1 ≤ finCount G₁) (hG2 : 1 ≤ finCount G₂)
      (hc1 : MpResolveSubgroup (fixGroup0 G₂ nd.ν) l₁ l₂ G₁ child₁)
      (hc2 : MpResolveSubgroup (fixGroup0 G₁ nd.ν) l₁ l₂ G₂ child₂) :
      MpBnbStep K (nd :: rest) (child₁ :: child₂ :: rest)
  | mustPickSingletonCollapse {nd : MpNode p} {l₁ l₂ : List (Fin p → Bool)}
      (G : Fin p → Bool) {jStar : Fin p} {rest : List (MpNode p)}
      (hmps : nd.mps = l₁ ++ G :: l₂)
      (hmem : G jStar = true)
      (huniq : ∀ i : Fin p, G i = true → i = jStar) :
      MpBnbStep K (nd :: rest) (⟨setAssign nd.ν jStar .fixed1, l₁ ++ l₂⟩ :: rest)
  | mustPickDom0Screen {nd : MpNode p} {l₁ l₂ : List (Fin p → Bool)}
      (G : Fin p → Bool) {j : Fin p} {rest : List (MpNode p)}
      (hmps : nd.mps = l₁ ++ G :: l₂)
      (hmem : G j = true) (hGsize : 2 ≤ finCount G) :
      MpBnbStep K (nd :: rest)
        (⟨setAssign nd.ν j .fixed0, l₁ ++ mpRemoveFromGroup G j :: l₂⟩ :: rest)

/-! ## 2. Private List & Counting Helpers -/

private theorem inAnyMp_eq_true_iff {p : Nat} {mps : List (Fin p → Bool)} {j : Fin p} :
    inAnyMp mps j = true ↔ ∃ G ∈ mps, G j = true := by
  unfold inAnyMp; exact List.any_eq_true

private theorem inAnyMp_eq_false_iff {p : Nat} {mps : List (Fin p → Bool)} {j : Fin p} :
    inAnyMp mps j = false ↔ ∀ G ∈ mps, G j = false := by
  unfold inAnyMp; simp

private theorem inAnyMp_append {p : Nat} (l₁ l₂ : List (Fin p → Bool)) (j : Fin p) :
    inAnyMp (l₁ ++ l₂) j = (inAnyMp l₁ j || inAnyMp l₂ j) := by
  unfold inAnyMp; exact List.any_append

private theorem inAnyMp_cons {p : Nat} (G : Fin p → Bool) (rest : List (Fin p → Bool))
    (j : Fin p) :
    inAnyMp (G :: rest) j = (G j || inAnyMp rest j) := rfl

private theorem mpGroupProd_append {p : Nat} (l₁ l₂ : List (Fin p → Bool)) :
    mpGroupProd (l₁ ++ l₂) = mpGroupProd l₁ * mpGroupProd l₂ := by
  induction l₁ with
  | nil => simp [mpGroupProd]
  | cons G rest ih => simp [mpGroupProd, ih, Nat.mul_assoc]

private theorem mpGroupProd_pos {p : Nat} {mps : List (Fin p → Bool)}
    (hpos : ∀ G ∈ mps, 1 ≤ finCount G) :
    1 ≤ mpGroupProd mps := by
  induction mps with
  | nil => exact Nat.le_refl 1
  | cons G rest ih =>
    unfold mpGroupProd
    have h1 := hpos G List.mem_cons_self
    have h2 := ih (fun H hH => hpos H (List.mem_cons_of_mem G hH))
    exact Nat.mul_pos h1 h2

private theorem pairwiseDisjoint_append_cons_disj {p : Nat}
    {l₁ l₂ : List (Fin p → Bool)} {G : Fin p → Bool}
    (hpd : PairwiseDisjointGroups (l₁ ++ G :: l₂)) :
    (∀ H ∈ l₁ ++ l₂, ∀ j : Fin p, G j = true → H j = false) ∧
    PairwiseDisjointGroups (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append] at hpd ⊢
    exact hpd
  | cons A rest ih =>
    simp only [List.cons_append] at hpd ⊢
    have ⟨hA, hrest⟩ := hpd
    have ⟨hGrest, hpdRest⟩ := ih hrest
    have hAG : ∀ j : Fin p, G j = true → A j = false := fun j hGj => by
      cases hAj : A j with
      | false => rfl
      | true =>
        have hfalse := hA G (List.mem_append_right rest List.mem_cons_self) j hAj
        rw [hGj] at hfalse; cases hfalse
    refine ⟨fun H hH j hGj => ?_, fun H hH j hAj => ?_, hpdRest⟩
    · simp only [List.mem_cons] at hH
      rcases hH with rfl | hHrest
      · exact hAG j hGj
      · exact hGrest H hHrest j hGj
    · have hH' : H ∈ rest ++ G :: l₂ := by
        simp only [List.mem_append] at hH ⊢
        rcases hH with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem G h2)
      exact hA H hH' j hAj

private theorem pairwiseDisjoint_replace_sub {p : Nat}
    {l₁ l₂ : List (Fin p → Bool)} {G G' : Fin p → Bool}
    (hpd : PairwiseDisjointGroups (l₁ ++ G :: l₂))
    (hsub : ∀ j : Fin p, G' j = true → G j = true) :
    PairwiseDisjointGroups (l₁ ++ G' :: l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append] at hpd ⊢
    exact ⟨fun H hH j hG'j => hpd.1 H hH j (hsub j hG'j), hpd.2⟩
  | cons A rest ih =>
    simp only [List.cons_append] at hpd ⊢
    refine ⟨fun H hH j hAj => ?_, ih hpd.2⟩
    simp only [List.mem_append, List.mem_cons] at hH
    rcases hH with h1 | rfl | h2
    · exact hpd.1 H (List.mem_append_left _ h1) j hAj
    · cases hHj : H j with
      | false => rfl
      | true =>
        have hGj := hsub j hHj
        have hfalse := hpd.1 G (List.mem_append_right rest List.mem_cons_self) j hAj
        rw [hGj] at hfalse; cases hfalse
    · exact hpd.1 H (List.mem_append_right rest (List.mem_cons_of_mem G h2)) j hAj

private theorem finCount_singleton {p : Nat} {G : Fin p → Bool} {jStar : Fin p}
    (hmem : G jStar = true) (huniq : ∀ i : Fin p, G i = true → i = jStar) :
    finCount G = 1 := by
  have hcongr : finCount G = finCount (fun i : Fin p => if i = jStar then true else false) :=
    finCount_congr fun i => by
      by_cases hij : i = jStar
      · subst hij; simp [hmem]
      · simp only [hij, ↓reduceIte]
        cases hGi : G i with
        | false => rfl
        | true => exact absurd (huniq i hGi) hij
  rw [hcongr]
  have hup := finCount_update (fun (_ : Fin p) => false) jStar true
  rw [finCount_false] at hup
  simp only [Bool.false_eq_true, ↓reduceIte] at hup
  omega

private theorem finCount_mpRemoveFromGroup {p : Nat} {G : Fin p → Bool} {j : Fin p}
    (hmem : G j = true) :
    finCount (mpRemoveFromGroup G j) + 1 = finCount G := by
  unfold mpRemoveFromGroup
  have hup := finCount_update G j false
  simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hup
  omega

/-! ## 3. Combinatorial Lemmas & Strict Descent Across All `MpBnbStep` Rules -/

public section

/-- `binomWeightSum 0 r = 0`. -/
public theorem binomWeightSum_zero_left (r : Nat) : binomWeightSum 0 r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [binomWeightSum, natChoose, ih]

/-- `binomWeightSum u 0 = 0`. -/
public theorem binomWeightSum_zero_right (u : Nat) : binomWeightSum u 0 = 0 := rfl

/-- Exact Pascal recurrence for `binomWeightSum`:
`binomWeightSum (u + 1) (r + 1) = binomWeightSum u (r + 1) + binomWeightSum u r + binomSum u r`. -/
public theorem binomWeightSum_pascal (u r : Nat) :
    binomWeightSum (u + 1) (r + 1) =
      binomWeightSum u (r + 1) + binomWeightSum u r + binomSum u r := by
  induction r with
  | zero =>
    simp [binomWeightSum, binomSum, natChoose]; omega
  | succ r ih =>
    change binomWeightSum (u + 1) (r + 1) + (r + 2) * natChoose (u + 1) (r + 2) =
      (binomWeightSum u (r + 1) + (r + 2) * natChoose u (r + 2)) +
      (binomWeightSum u r + (r + 1) * natChoose u (r + 1)) +
      (binomSum u r + natChoose u (r + 1))
    have hch : natChoose (u + 1) (r + 2) = natChoose u (r + 1) + natChoose u (r + 2) := rfl
    rw [ih, hch]
    grind

/-- Monotonicity of `binomSum` in `u`. -/
public theorem binomSum_mono_u {u₁ u₂ : Nat} (h : u₁ ≤ u₂) (r : Nat) :
    binomSum u₁ r ≤ binomSum u₂ r := by
  have hcb := cardSubtreeBound_mono_u h r
  rw [cardSubtreeBound_eq_two_mul_binomSum_sub_one,
      cardSubtreeBound_eq_two_mul_binomSum_sub_one] at hcb
  have hp1 := binomSum_pos u₁ r
  have hp2 := binomSum_pos u₂ r
  omega

/-- Monotonicity of `binomSum` in `r`. -/
public theorem binomSum_mono_r (u : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    binomSum u r₁ ≤ binomSum u r₂ := by
  have hcb := cardSubtreeBound_mono_r u h
  rw [cardSubtreeBound_eq_two_mul_binomSum_sub_one,
      cardSubtreeBound_eq_two_mul_binomSum_sub_one] at hcb
  have hp1 := binomSum_pos u r₁
  have hp2 := binomSum_pos u r₂
  omega

/-- Monotonicity of `binomWeightSum` in `u`. -/
public theorem binomWeightSum_mono_u {u₁ u₂ : Nat} (h : u₁ ≤ u₂) (r : Nat) :
    binomWeightSum u₁ r ≤ binomWeightSum u₂ r := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step u _ ih =>
    refine Nat.le_trans ih ?_
    cases r with
    | zero => exact Nat.le_refl 0
    | succ r =>
      rw [binomWeightSum_pascal]
      omega

/-- Monotonicity of `binomWeightSum` in `r`. -/
public theorem binomWeightSum_mono_r (u : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    binomWeightSum u r₁ ≤ binomWeightSum u r₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step r _ ih =>
    change binomWeightSum u r₁ ≤ binomWeightSum u r + (r + 1) * natChoose u (r + 1)
    omega

/-- Upper bound `binomWeightSum u r ≤ r * binomSum u r`. -/
public theorem binomWeightSum_le_mul_binomSum (u r : Nat) :
    binomWeightSum u r ≤ r * binomSum u r := by
  induction r with
  | zero => simp [binomWeightSum]
  | succ r ih =>
    change binomWeightSum u r + (r + 1) * natChoose u (r + 1) ≤
      (r + 1) * (binomSum u r + natChoose u (r + 1))
    rw [Nat.mul_add]
    have h1 : r * binomSum u r ≤ (r + 1) * binomSum u r :=
      Nat.mul_le_mul_right _ (Nat.le_succ r)
    omega

/-- Key group-split binomial inequality:
`binomSum u (r + 1) + g * binomSum u r ≤ binomSum (u + g) (r + 1)`. -/
public theorem binomSum_group_split_le (u r g : Nat) :
    binomSum u (r + 1) + g * binomSum u r ≤ binomSum (u + g) (r + 1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show u + (g + 1) = (u + g) + 1 by omega, binomSum_pascal]
    have hmono : binomSum u r ≤ binomSum (u + g) r := binomSum_mono_u (Nat.le_add_right u g) r
    rw [Nat.succ_mul]
    omega

/-- Key group-split weighted-binomial inequality:
`binomWeightSum u (r + 1) + g * (binomSum u r + binomWeightSum u r) ≤
 binomWeightSum (u + g) (r + 1)`. -/
public theorem binomWeightSum_group_split_le (u r g : Nat) :
    binomWeightSum u (r + 1) + g * (binomSum u r + binomWeightSum u r) ≤
      binomWeightSum (u + g) (r + 1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show u + (g + 1) = (u + g) + 1 by omega, binomWeightSum_pascal]
    have hm1 : binomSum u r ≤ binomSum (u + g) r := binomSum_mono_u (Nat.le_add_right u g) r
    have hm2 : binomWeightSum u r ≤ binomWeightSum (u + g) r :=
      binomWeightSum_mono_u (Nat.le_add_right u g) r
    rw [Nat.succ_mul]
    omega

/-- Every well-formed `MpNode` has `mpNodeWeight K nd ≥ 2` and `mpNodePotential K nd ≥ 1`. -/
public theorem mpNodePotential_pos {p : Nat} (K : Nat) {nd : MpNode p} (hwf : MpNodeWf nd) :
    2 ≤ mpNodeWeight K nd ∧ 1 ≤ mpNodePotential K nd := by
  have hb := binomSum_pos (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length))
  have hp := mpGroupProd_pos hwf.1
  have h1 : 2 ≤ (2 + nd.mps.length) *
      binomSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) +
      binomWeightSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) := by
    have hm : 2 * 1 ≤ (2 + nd.mps.length) *
        binomSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) :=
      Nat.mul_le_mul (by omega) hb
    omega
  have hw : 2 ≤ mpNodeWeight K nd := by
    unfold mpNodeWeight
    have hm := Nat.mul_le_mul h1 hp
    omega
  exact ⟨hw, by unfold mpNodePotential; omega⟩

public theorem mpStackPotential_nil {p : Nat} (K : Nat) :
    mpStackPotential K ([] : List (MpNode p)) = 0 := rfl

public theorem mpStackPotential_cons {p : Nat} (K : Nat) (nd : MpNode p)
    (rest : List (MpNode p)) :
    mpStackPotential K (nd :: rest) = mpNodePotential K nd + mpStackPotential K rest := rfl

public theorem mpStackPotential_pos_of_ne_nil {p : Nat} (K : Nat) {stk : List (MpNode p)}
    (hwf : MpStackWf stk) (hne : stk ≠ []) :
    1 ≤ mpStackPotential K stk := by
  cases stk with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    rw [mpStackPotential_cons]
    have hpos := (mpNodePotential_pos K (hwf nd List.mem_cons_self)).2
    omega

/-- Exact root potential `mpStackPotential K [⟨all undec, []⟩]` and polynomial bound
`≤ (K + 2) * (p + 1) ^ K - 1`. -/
public theorem mpStackPotential_root (p K : Nat) :
    mpStackPotential K [⟨fun (_ : Fin p) => NodeState.undec, []⟩] =
      2 * binomSum p K + binomWeightSum p K - 1 ∧
    mpStackPotential K [⟨fun (_ : Fin p) => NodeState.undec, []⟩] ≤
      (K + 2) * (p + 1) ^ K - 1 := by
  have hu : mpFreeUndecCount ⟨fun (_ : Fin p) => NodeState.undec, []⟩ = p := by
    unfold mpFreeUndecCount inAnyMp
    simp only [beq_self_eq_true, List.any_nil, Bool.not_false, Bool.and_self]
    exact finCount_true
  have heq : mpStackPotential K [⟨fun (_ : Fin p) => NodeState.undec, []⟩] =
      2 * binomSum p K + binomWeightSum p K - 1 := by
    simp only [mpStackPotential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, mpNodePotential, mpNodeWeight, hu, nodeFixed1Count_all_undec, List.length_nil,
      Nat.add_zero, Nat.sub_zero, mpGroupProd, Nat.mul_one]
  have hw := binomWeightSum_le_mul_binomSum p K
  have hb := binomSum_le_pow p K
  have hmul : (K + 2) * binomSum p K ≤ (K + 2) * (p + 1) ^ K := Nat.mul_le_mul_left (K + 2) hb
  refine ⟨heq, ?_⟩
  rw [heq]
  have hadd : 2 * binomSum p K + K * binomSum p K = (K + 2) * binomSum p K := by grind
  omega

/-- Popping the top well-formed node strictly decreases `mpStackPotential` by at least `1`. -/
public theorem mpStackPotential_pop {p : Nat} (K : Nat) {nd : MpNode p}
    (hwf : MpNodeWf nd) (rest : List (MpNode p)) :
    mpStackPotential K rest + 1 ≤ mpStackPotential K (nd :: rest) := by
  rw [mpStackPotential_cons]
  have hpos := (mpNodePotential_pos K hwf).2
  omega

/-- Screening free undecided variables preserves `MpNodeWf` and never increases
`mpStackPotential`. -/
public theorem mpStackPotential_screen {p : Nat} (K : Nat) {nd : MpNode p}
    {ν' : Fin p → NodeState} (hwf : MpNodeWf nd) (hscr : MpScreenRefines nd ν')
    (rest : List (MpNode p)) :
    MpNodeWf ⟨ν', nd.mps⟩ ∧
    mpStackPotential K (⟨ν', nd.mps⟩ :: rest) ≤ mpStackPotential K (nd :: rest) := by
  have hwf' : MpNodeWf ⟨ν', nd.mps⟩ := by
    refine ⟨hwf.1, fun G hG j hGj => ?_, hwf.2.2⟩
    dsimp only
    have hin : inAnyMp nd.mps j = true := inAnyMp_eq_true_iff.mpr ⟨G, hG, hGj⟩
    rw [hscr.2 j hin]
    exact hwf.2.1 G hG j hGj
  have hu_le : mpFreeUndecCount ⟨ν', nd.mps⟩ ≤ mpFreeUndecCount nd := by
    unfold mpFreeUndecCount
    refine finCount_le fun j hj => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hj ⊢
    refine ⟨?_, hj.2⟩
    rcases hscr.1 j with heq | ⟨hu, hf | hf⟩
    · rw [← heq]; exact hj.1
    · rw [hf] at hj; cases hj.1
    · rw [hf] at hj; cases hj.1
  have hf1_le : nodeFixed1Count nd.ν ≤ nodeFixed1Count ν' := (screenRefines_counts hscr.1).2.1
  have hr_le : K - (nodeFixed1Count ν' + nd.mps.length) ≤
      K - (nodeFixed1Count nd.ν + nd.mps.length) := by omega
  have hb_le : binomSum (mpFreeUndecCount ⟨ν', nd.mps⟩)
        (K - (nodeFixed1Count ν' + nd.mps.length)) ≤
      binomSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) :=
    Nat.le_trans (binomSum_mono_u hu_le _) (binomSum_mono_r _ hr_le)
  have hbw_le : binomWeightSum (mpFreeUndecCount ⟨ν', nd.mps⟩)
        (K - (nodeFixed1Count ν' + nd.mps.length)) ≤
      binomWeightSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) :=
    Nat.le_trans (binomWeightSum_mono_u hu_le _) (binomWeightSum_mono_r _ hr_le)
  have hw_le : mpNodeWeight K ⟨ν', nd.mps⟩ ≤ mpNodeWeight K nd := by
    unfold mpNodeWeight
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ hb_le) hbw_le)
  refine ⟨hwf', ?_⟩
  rw [mpStackPotential_cons, mpStackPotential_cons]
  unfold mpNodePotential
  omega

/-- Binary branching on a free undecided coordinate decreases `mpStackPotential` by at least `2`
(hence `≥ 1`) and preserves `MpNodeWf` on both children. -/
public theorem mpStackPotential_screen_branch {p : Nat} (K : Nat) {nd : MpNode p}
    {ν' : Fin p → NodeState} {j : Fin p} (hwf : MpNodeWf nd) (hscr : MpScreenRefines nd ν')
    (hu : ν' j = .undec) (hfree : inAnyMp nd.mps j = false)
    (hlt : nodeFixed1Count ν' + nd.mps.length < K) (rest : List (MpNode p)) :
    MpNodeWf ⟨setAssign ν' j .fixed0, nd.mps⟩ ∧
    MpNodeWf ⟨setAssign ν' j .fixed1, nd.mps⟩ ∧
    mpStackPotential K
        (⟨setAssign ν' j .fixed0, nd.mps⟩ :: ⟨setAssign ν' j .fixed1, nd.mps⟩ :: rest) + 1 ≤
      mpStackPotential K (nd :: rest) := by
  have ⟨hwf', hscr_pot⟩ := mpStackPotential_screen K hwf hscr rest
  have hwf0 : MpNodeWf ⟨setAssign ν' j .fixed0, nd.mps⟩ := by
    refine ⟨hwf'.1, fun G hG i hGi => ?_, hwf'.2.2⟩
    dsimp only; unfold setAssign
    by_cases hij : i = j
    · subst hij
      have hin : inAnyMp nd.mps i = true := inAnyMp_eq_true_iff.mpr ⟨G, hG, hGi⟩
      rw [hfree] at hin; cases hin
    · simp only [hij, ↓reduceIte]; exact hwf'.2.1 G hG i hGi
  have hwf1 : MpNodeWf ⟨setAssign ν' j .fixed1, nd.mps⟩ := by
    refine ⟨hwf'.1, fun G hG i hGi => ?_, hwf'.2.2⟩
    dsimp only; unfold setAssign
    by_cases hij : i = j
    · subst hij
      have hin : inAnyMp nd.mps i = true := inAnyMp_eq_true_iff.mpr ⟨G, hG, hGi⟩
      rw [hfree] at hin; cases hin
    · simp only [hij, ↓reduceIte]; exact hwf'.2.1 G hG i hGi
  let nd' : MpNode p := ⟨ν', nd.mps⟩
  let nd0 : MpNode p := ⟨setAssign ν' j .fixed0, nd.mps⟩
  let nd1 : MpNode p := ⟨setAssign ν' j .fixed1, nd.mps⟩
  have hu0 : mpFreeUndecCount nd0 + 1 = mpFreeUndecCount nd' := by
    unfold mpFreeUndecCount; dsimp only [nd0, nd']
    have hc : finCount (fun i => (setAssign ν' j .fixed0 i == .undec) && !(inAnyMp nd.mps i)) =
        finCount (fun i => if i = j then false else (ν' i == .undec) && !(inAnyMp nd.mps i)) :=
      finCount_congr fun i => by
        unfold setAssign
        by_cases hij : i = j <;> simp [hij]
    rw [hc]
    have hup := finCount_update (fun i => (ν' i == .undec) && !(inAnyMp nd.mps i)) j false
    simp only [hu, beq_self_eq_true, hfree, Bool.not_false, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte] at hup
    omega
  have hu1 : mpFreeUndecCount nd1 = mpFreeUndecCount nd0 := by
    unfold mpFreeUndecCount; dsimp only [nd1, nd0]
    refine finCount_congr fun i => ?_
    unfold setAssign
    by_cases hij : i = j
    · simp [hij]; rfl
    · simp [hij]
  have hf0 : nodeFixed1Count (setAssign ν' j .fixed0) = nodeFixed1Count ν' :=
    nodeFixed1Count_setAssign_fixed0 ν' j hu
  have hf1 : nodeFixed1Count (setAssign ν' j .fixed1) = nodeFixed1Count ν' + 1 :=
    nodeFixed1Count_setAssign_fixed1 ν' j hu
  obtain ⟨r', hr'⟩ : ∃ r', K - (nodeFixed1Count ν' + nd.mps.length) = r' + 1 :=
    ⟨K - (nodeFixed1Count ν' + nd.mps.length) - 1, by omega⟩
  have hr0 : K - (nodeFixed1Count (setAssign ν' j .fixed0) + nd.mps.length) = r' + 1 := by omega
  have hr1 : K - (nodeFixed1Count (setAssign ν' j .fixed1) + nd.mps.length) = r' := by omega
  have hw_le : mpNodeWeight K nd0 + mpNodeWeight K nd1 ≤ mpNodeWeight K nd' := by
    unfold mpNodeWeight
    dsimp only [nd0, nd1, nd'] at hu0 hu1 hr0 hr1 ⊢
    rw [hu1, ← hu0, hr0, hr1, hr', binomSum_pascal, binomWeightSum_pascal]
    let u0 := mpFreeUndecCount nd0
    let P := mpGroupProd nd.mps
    have h1 : ((2 + nd.mps.length) * binomSum u0 (r' + 1) + binomWeightSum u0 (r' + 1)) +
        ((2 + nd.mps.length) * binomSum u0 r' + binomWeightSum u0 r') ≤
        (2 + nd.mps.length) * (binomSum u0 (r' + 1) + binomSum u0 r') +
        (binomWeightSum u0 (r' + 1) + binomWeightSum u0 r' + binomSum u0 r') := by grind
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right P h1
  have hpos0 := (mpNodePotential_pos K hwf0).1
  have hpos1 := (mpNodePotential_pos K hwf1).1
  refine ⟨hwf0, hwf1, ?_⟩
  rw [mpStackPotential_cons, mpStackPotential_cons] at hscr_pot ⊢
  rw [mpStackPotential_cons]
  unfold mpNodePotential at *
  dsimp only [nd0, nd1, nd'] at hw_le
  omega

/-- Whole-cluster SOS1 branching on a free undecided cluster preserves `MpNodeWf` and strictly
decreases `mpStackPotential` by at least `1`. -/
public theorem mpStackPotential_cluster_branch {p : Nat} (K : Nat) {nd : MpNode p}
    {ν' : Fin p → NodeState} (C : Fin p → Bool) {jStar : Fin p}
    (hwf : MpNodeWf nd) (hscr : MpScreenRefines nd ν')
    (hC : C jStar = true) (hu : ν' jStar = .undec)
    (hCfree : ∀ i : Fin p, C i = true → inAnyMp nd.mps i = false)
    (hlt : nodeFixed1Count ν' + nd.mps.length < K) (rest : List (MpNode p)) :
    MpNodeWf ⟨clusterFixAll0 C ν', nd.mps⟩ ∧
    MpNodeWf ⟨clusterFixOne1 C ν' jStar, nd.mps⟩ ∧
    mpStackPotential K
        (⟨clusterFixAll0 C ν', nd.mps⟩ :: ⟨clusterFixOne1 C ν' jStar, nd.mps⟩ :: rest) + 1 ≤
      mpStackPotential K (nd :: rest) := by
  have hbr := mpStackPotential_screen_branch K hwf hscr hu (hCfree jStar hC) hlt rest
  have hscr0 : MpScreenRefines ⟨setAssign ν' jStar .fixed0, nd.mps⟩ (clusterFixAll0 C ν') := by
    refine ⟨fun i => ?_, fun i hin => ?_⟩
    · dsimp only; unfold setAssign clusterFixAll0
      by_cases hij : i = jStar
      · subst hij; simp [hC, hu]
      · simp only [hij, ↓reduceIte]
        cases C i <;> cases hi : ν' i <;> simp
    · dsimp only; unfold setAssign clusterFixAll0
      have hCi : C i = false := by
        cases h : C i with
        | false => rfl
        | true => have := hCfree i h; rw [hin] at this; cases this
      have hij : i ≠ jStar := fun h => by subst h; rw [hC] at hCi; cases hCi
      simp [hij, hCi]
  have hscr1 : MpScreenRefines ⟨setAssign ν' jStar .fixed1, nd.mps⟩
      (clusterFixOne1 C ν' jStar) := by
    refine ⟨fun i => ?_, fun i hin => ?_⟩
    · dsimp only; unfold setAssign clusterFixOne1
      by_cases hij : i = jStar
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        cases C i <;> cases hi : ν' i <;> simp
    · dsimp only; unfold setAssign clusterFixOne1
      have hCi : C i = false := by
        cases h : C i with
        | false => rfl
        | true => have := hCfree i h; rw [hin] at this; cases this
      have hij : i ≠ jStar := fun h => by subst h; rw [hC] at hCi; cases hCi
      simp [hij, hCi]
  have ⟨hwf0, hpot0⟩ := mpStackPotential_screen K hbr.1 hscr0 []
  have ⟨hwf1, hpot1⟩ := mpStackPotential_screen K hbr.2.1 hscr1 []
  refine ⟨hwf0, hwf1, ?_⟩
  simp only [mpStackPotential_cons, mpStackPotential_nil, Nat.add_zero] at hpot0 hpot1
  have hbrPot := hbr.2.2
  simp only [mpStackPotential_cons] at hbrPot ⊢
  omega

/-- Must-pick group branching (`G → fixed0` vs adding `G` to `mps`) preserves `MpNodeWf` and
strictly decreases `mpStackPotential` by at least `1`. -/
public theorem mpStackPotential_mustPickGroupBranch {p : Nat} (K : Nat) {nd : MpNode p}
    {ν' : Fin p → NodeState} (G : Fin p → Bool) (hwf : MpNodeWf nd) (hscr : MpScreenRefines nd ν')
    (hGsize : 2 ≤ finCount G) (hGundec : ∀ i : Fin p, G i = true → ν' i = .undec)
    (hGfree : ∀ i : Fin p, G i = true → inAnyMp nd.mps i = false)
    (hlt : nodeFixed1Count ν' + nd.mps.length < K) (rest : List (MpNode p)) :
    MpNodeWf ⟨fixGroup0 G ν', nd.mps⟩ ∧
    MpNodeWf ⟨ν', G :: nd.mps⟩ ∧
    mpStackPotential K (⟨fixGroup0 G ν', nd.mps⟩ :: ⟨ν', G :: nd.mps⟩ :: rest) + 1 ≤
      mpStackPotential K (nd :: rest) := by
  have ⟨hwf', hscr_pot⟩ := mpStackPotential_screen K hwf hscr rest
  have hwfL : MpNodeWf ⟨fixGroup0 G ν', nd.mps⟩ := by
    refine ⟨hwf'.1, fun H hH i hHi => ?_, hwf'.2.2⟩
    dsimp only; unfold fixGroup0
    cases hGi : G i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hwf'.2.1 H hH i hHi
    | true =>
      have hin : inAnyMp nd.mps i = true := inAnyMp_eq_true_iff.mpr ⟨H, hH, hHi⟩
      rw [hGfree i hGi] at hin; cases hin
  have hwfR : MpNodeWf ⟨ν', G :: nd.mps⟩ := by
    refine ⟨fun H hH => ?_, fun H hH i hHi => ?_, fun H hH i hGi => ?_, hwf'.2.2⟩
    · simp only [List.mem_cons] at hH
      rcases hH with rfl | hH'
      · omega
      · exact hwf'.1 H hH'
    · dsimp only; simp only [List.mem_cons] at hH
      rcases hH with rfl | hH'
      · exact hGundec i hHi
      · exact hwf'.2.1 H hH' i hHi
    · exact inAnyMp_eq_false_iff.mp (hGfree i hGi) H hH
  let nd' : MpNode p := ⟨ν', nd.mps⟩
  let ndL : MpNode p := ⟨fixGroup0 G ν', nd.mps⟩
  let ndR : MpNode p := ⟨ν', G :: nd.mps⟩
  have huL : mpFreeUndecCount ndL + finCount G = mpFreeUndecCount nd' := by
    unfold mpFreeUndecCount; dsimp only [ndL, nd']
    have hdisj : ∀ i : Fin p,
        ((fixGroup0 G ν' i == .undec) && !(inAnyMp nd.mps i)) = true → G i = false := by
      intro i hi
      unfold fixGroup0 at hi
      cases hGi : G i with
      | false => rfl
      | true => simp [hGi] at hi
    have hadd := finCount_add_disjoint
      (fun i => (fixGroup0 G ν' i == .undec) && !(inAnyMp nd.mps i)) G hdisj
    have hor : finCount (fun i => ((fixGroup0 G ν' i == .undec) && !(inAnyMp nd.mps i)) || G i) =
        finCount (fun i => (ν' i == .undec) && !(inAnyMp nd.mps i)) :=
      finCount_congr fun i => by
        unfold fixGroup0
        cases hGi : G i with
        | false => simp
        | true => simp [hGundec i hGi, hGfree i hGi]
    rw [← hadd, hor]
  have huR : mpFreeUndecCount ndR = mpFreeUndecCount ndL := by
    unfold mpFreeUndecCount; dsimp only [ndR, ndL]
    refine finCount_congr fun i => ?_
    rw [inAnyMp_cons]; unfold fixGroup0
    cases G i <;> simp
  have hfL : nodeFixed1Count (fixGroup0 G ν') = nodeFixed1Count ν' := by
    unfold nodeFixed1Count
    refine finCount_congr fun i => ?_
    unfold fixGroup0
    cases hGi : G i with
    | false => rfl
    | true => simp [hGundec i hGi]; rfl
  obtain ⟨r', hr'⟩ : ∃ r', K - (nodeFixed1Count ν' + nd.mps.length) = r' + 1 :=
    ⟨K - (nodeFixed1Count ν' + nd.mps.length) - 1, by omega⟩
  have hrL : K - (nodeFixed1Count (fixGroup0 G ν') + nd.mps.length) = r' + 1 := by omega
  have hrR : K - (nodeFixed1Count ν' + (G :: nd.mps).length) = r' := by
    simp only [List.length_cons]; omega
  have hw_le : mpNodeWeight K ndL + mpNodeWeight K ndR ≤ mpNodeWeight K nd' := by
    unfold mpNodeWeight
    dsimp only [ndL, ndR, nd'] at huL huR hrL hrR ⊢
    rw [huR, ← huL, hrL, hrR, hr', List.length_cons, mpGroupProd]
    let u0 := mpFreeUndecCount ndL
    let g := finCount G
    let m := nd.mps.length
    let P := mpGroupProd nd.mps
    have h1 := binomSum_group_split_le u0 r' g
    have h2 := binomWeightSum_group_split_le u0 r' g
    have hcomb :
        ((2 + m) * binomSum u0 (r' + 1) + binomWeightSum u0 (r' + 1)) +
        ((2 + (m + 1)) * binomSum u0 r' + binomWeightSum u0 r') * g ≤
        (2 + m) * binomSum (u0 + g) (r' + 1) + binomWeightSum (u0 + g) (r' + 1) := by
      have hmul1 : (2 + m) * (binomSum u0 (r' + 1) + g * binomSum u0 r') ≤
          (2 + m) * binomSum (u0 + g) (r' + 1) := Nat.mul_le_mul_left (2 + m) h1
      have hexp : ((2 + m) * binomSum u0 (r' + 1) + binomWeightSum u0 (r' + 1)) +
          ((2 + (m + 1)) * binomSum u0 r' + binomWeightSum u0 r') * g =
          (2 + m) * (binomSum u0 (r' + 1) + g * binomSum u0 r') +
          (binomWeightSum u0 (r' + 1) + g * (binomSum u0 r' + binomWeightSum u0 r')) := by
        grind
      rw [hexp]
      exact Nat.add_le_add hmul1 h2
    have hmulP := Nat.mul_le_mul_right P hcomb
    rw [Nat.add_mul, Nat.mul_assoc] at hmulP
    exact hmulP
  have hposL := (mpNodePotential_pos K hwfL).1
  have hposR := (mpNodePotential_pos K hwfR).1
  refine ⟨hwfL, hwfR, ?_⟩
  rw [mpStackPotential_cons, mpStackPotential_cons] at hscr_pot ⊢
  rw [mpStackPotential_cons]
  unfold mpNodePotential at *
  dsimp only [ndL, ndR, nd'] at hw_le
  omega

/-- Collapsing a singleton active must-pick group `{jStar}` to `.fixed1` preserves `MpNodeWf` and
strictly decreases `mpStackPotential` by at least `1`. -/
public theorem mpStackPotential_mustPickSingletonCollapse {p : Nat} (K : Nat) {nd : MpNode p}
    {l₁ l₂ : List (Fin p → Bool)} (G : Fin p → Bool) {jStar : Fin p}
    (hwf : MpNodeWf nd) (hmps : nd.mps = l₁ ++ G :: l₂)
    (hmem : G jStar = true) (huniq : ∀ i : Fin p, G i = true → i = jStar)
    (rest : List (MpNode p)) :
    MpNodeWf ⟨setAssign nd.ν jStar .fixed1, l₁ ++ l₂⟩ ∧
    mpStackPotential K (⟨setAssign nd.ν jStar .fixed1, l₁ ++ l₂⟩ :: rest) + 1 ≤
      mpStackPotential K (nd :: rest) := by
  have hpd := pairwiseDisjoint_append_cons_disj (hmps ▸ hwf.2.2)
  have hGmem : G ∈ nd.mps := hmps ▸ List.mem_append_right l₁ List.mem_cons_self
  have huj : nd.ν jStar = .undec := hwf.2.1 G hGmem jStar hmem
  have hwf' : MpNodeWf ⟨setAssign nd.ν jStar .fixed1, l₁ ++ l₂⟩ := by
    refine ⟨fun H hH => ?_, fun H hH i hHi => ?_, hpd.2⟩
    · have hH' : H ∈ nd.mps := by
        rw [hmps]; simp only [List.mem_append] at hH ⊢
        rcases hH with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem G h2)
      exact hwf.1 H hH'
    · dsimp only
      have hne : i ≠ jStar := fun h => by
        subst h
        have hf := hpd.1 H hH i hmem
        rw [hHi] at hf; cases hf
      unfold setAssign; simp only [hne, ↓reduceIte]
      have hH' : H ∈ nd.mps := by
        rw [hmps]; simp only [List.mem_append] at hH ⊢
        rcases hH with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem G h2)
      exact hwf.2.1 H hH' i hHi
  let nd' : MpNode p := ⟨setAssign nd.ν jStar .fixed1, l₁ ++ l₂⟩
  have hu_eq : mpFreeUndecCount nd' = mpFreeUndecCount nd := by
    unfold mpFreeUndecCount; dsimp only [nd']
    refine finCount_congr fun i => ?_
    rw [hmps, inAnyMp_append, inAnyMp_append, inAnyMp_cons]
    unfold setAssign
    by_cases hij : i = jStar
    · subst hij; simp [hmem]
    · have hGi : G i = false := by
        cases h : G i with
        | false => rfl
        | true => exact absurd (huniq i h) hij
      simp [hij, hGi]
  have hf1 : nodeFixed1Count (setAssign nd.ν jStar .fixed1) = nodeFixed1Count nd.ν + 1 :=
    nodeFixed1Count_setAssign_fixed1 nd.ν jStar huj
  have hlen : nd.mps.length = (l₁ ++ l₂).length + 1 := by
    rw [hmps]; simp; omega
  have hr_eq : K - (nodeFixed1Count (setAssign nd.ν jStar .fixed1) + (l₁ ++ l₂).length) =
      K - (nodeFixed1Count nd.ν + nd.mps.length) := by omega
  have hG1 : finCount G = 1 := finCount_singleton hmem huniq
  have hP_eq : mpGroupProd (l₁ ++ l₂) = mpGroupProd nd.mps := by
    rw [hmps, mpGroupProd_append, mpGroupProd_append, mpGroupProd, hG1, Nat.one_mul]
  have hpos_P := mpGroupProd_pos hwf.1
  have hw_lt : mpNodeWeight K nd' + 1 ≤ mpNodeWeight K nd := by
    unfold mpNodeWeight
    dsimp only [nd'] at hu_eq ⊢
    rw [hu_eq, hr_eq, hP_eq, hlen]
    let r := K - (nodeFixed1Count nd.ν + ((l₁ ++ l₂).length + 1))
    let B := binomSum (mpFreeUndecCount nd) r
    let W := binomWeightSum (mpFreeUndecCount nd) r
    let m' := (l₁ ++ l₂).length
    let P := mpGroupProd nd.mps
    have hdiff : ((2 + m') * B + W) + B = (2 + (m' + 1)) * B + W := by grind
    have hmul : ((2 + m') * B + W) * P + B * P = ((2 + (m' + 1)) * B + W) * P := by
      rw [← Nat.add_mul, hdiff]
    have hBP : 1 ≤ B * P := Nat.mul_pos (binomSum_pos _ _) hpos_P
    change ((2 + m') * B + W) * P + 1 ≤ ((2 + (m' + 1)) * B + W) * P
    omega
  have hpos' := (mpNodePotential_pos K hwf').1
  refine ⟨hwf', ?_⟩
  rw [mpStackPotential_cons, mpStackPotential_cons]
  unfold mpNodePotential
  dsimp only [nd'] at hw_lt hpos'
  omega

/-- Half-splitting an active must-pick group `G = G₁ ⊔ G₂` (with optional immediate singleton
collapse on either or both children) preserves `MpNodeWf` and strictly decreases `mpStackPotential`
by at least `1`. -/
public theorem mpStackPotential_mustPickHalfSplit {p : Nat} (K : Nat) {nd : MpNode p}
    {l₁ l₂ : List (Fin p → Bool)} (G G₁ G₂ : Fin p → Bool) {child₁ child₂ : MpNode p}
    (hwf : MpNodeWf nd) (hmps : nd.mps = l₁ ++ G :: l₂)
    (hpart : ∀ i : Fin p, G i = (G₁ i || G₂ i))
    (hdisj : ∀ i : Fin p, G₁ i = true → G₂ i = false)
    (hG1 : 1 ≤ finCount G₁) (hG2 : 1 ≤ finCount G₂)
    (hc1 : MpResolveSubgroup (fixGroup0 G₂ nd.ν) l₁ l₂ G₁ child₁)
    (hc2 : MpResolveSubgroup (fixGroup0 G₁ nd.ν) l₁ l₂ G₂ child₂)
    (rest : List (MpNode p)) :
    MpNodeWf child₁ ∧ MpNodeWf child₂ ∧
    mpStackPotential K (child₁ :: child₂ :: rest) + 1 ≤ mpStackPotential K (nd :: rest) := by
  have hpd := pairwiseDisjoint_append_cons_disj (hmps ▸ hwf.2.2)
  have hGmem : G ∈ nd.mps := hmps ▸ List.mem_append_right l₁ List.mem_cons_self
  have hsub1 : ∀ i : Fin p, G₁ i = true → G i = true := fun i hi => by rw [hpart i, hi]; rfl
  have hsub2 : ∀ i : Fin p, G₂ i = true → G i = true := fun i hi => by
    rw [hpart i, hi, Bool.or_true]
  let pre₁ : MpNode p := ⟨fixGroup0 G₂ nd.ν, l₁ ++ G₁ :: l₂⟩
  let pre₂ : MpNode p := ⟨fixGroup0 G₁ nd.ν, l₁ ++ G₂ :: l₂⟩
  have hwfPre1 : MpNodeWf pre₁ := by
    refine ⟨fun H hH => ?_, fun H hH i hHi => ?_,
      pairwiseDisjoint_replace_sub (hmps ▸ hwf.2.2) hsub1⟩
    · dsimp only [pre₁] at hH
      simp only [List.mem_append, List.mem_cons] at hH
      rcases hH with h1 | rfl | h2
      · exact hwf.1 H (hmps ▸ List.mem_append_left _ h1)
      · exact hG1
      · exact hwf.1 H (hmps ▸ List.mem_append_right l₁ (List.mem_cons_of_mem G h2))
    · dsimp only [pre₁] at hH ⊢; unfold fixGroup0
      simp only [List.mem_append, List.mem_cons] at hH
      rcases hH with h1 | rfl | h2
      · have hG2i : G₂ i = false := by
          cases h2i : G₂ i with
          | false => rfl
          | true =>
            have hf := hpd.1 H (List.mem_append_left l₂ h1) i (hsub2 i h2i)
            rw [hHi] at hf; cases hf
        simp only [hG2i, Bool.false_eq_true, ↓reduceIte]
        exact hwf.2.1 H (hmps ▸ List.mem_append_left _ h1) i hHi
      · simp only [hdisj i hHi, Bool.false_eq_true, ↓reduceIte]
        exact hwf.2.1 G hGmem i (hsub1 i hHi)
      · have hG2i : G₂ i = false := by
          cases h2i : G₂ i with
          | false => rfl
          | true =>
            have hf := hpd.1 H (List.mem_append_right l₁ h2) i (hsub2 i h2i)
            rw [hHi] at hf; cases hf
        simp only [hG2i, Bool.false_eq_true, ↓reduceIte]
        exact hwf.2.1 H (hmps ▸ List.mem_append_right l₁ (List.mem_cons_of_mem G h2)) i hHi
  have hdisjSym : ∀ i : Fin p, G₂ i = true → G₁ i = false := fun i h2 => by
    cases h1 : G₁ i with
    | false => rfl
    | true => have hf := hdisj i h1; rw [h2] at hf; cases hf
  have hwfPre2 : MpNodeWf pre₂ := by
    refine ⟨fun H hH => ?_, fun H hH i hHi => ?_,
      pairwiseDisjoint_replace_sub (hmps ▸ hwf.2.2) hsub2⟩
    · dsimp only [pre₂] at hH
      simp only [List.mem_append, List.mem_cons] at hH
      rcases hH with h1 | rfl | h2
      · exact hwf.1 H (hmps ▸ List.mem_append_left _ h1)
      · exact hG2
      · exact hwf.1 H (hmps ▸ List.mem_append_right l₁ (List.mem_cons_of_mem G h2))
    · dsimp only [pre₂] at hH ⊢; unfold fixGroup0
      simp only [List.mem_append, List.mem_cons] at hH
      rcases hH with h1 | rfl | h2
      · have hG1i : G₁ i = false := by
          cases h1i : G₁ i with
          | false => rfl
          | true =>
            have hf := hpd.1 H (List.mem_append_left l₂ h1) i (hsub1 i h1i)
            rw [hHi] at hf; cases hf
        simp only [hG1i, Bool.false_eq_true, ↓reduceIte]
        exact hwf.2.1 H (hmps ▸ List.mem_append_left _ h1) i hHi
      · simp only [hdisjSym i hHi, Bool.false_eq_true, ↓reduceIte]
        exact hwf.2.1 G hGmem i (hsub2 i hHi)
      · have hG1i : G₁ i = false := by
          cases h1i : G₁ i with
          | false => rfl
          | true =>
            have hf := hpd.1 H (List.mem_append_right l₁ h2) i (hsub1 i h1i)
            rw [hHi] at hf; cases hf
        simp only [hG1i, Bool.false_eq_true, ↓reduceIte]
        exact hwf.2.1 H (hmps ▸ List.mem_append_right l₁ (List.mem_cons_of_mem G h2)) i hHi
  have huPre1 : mpFreeUndecCount pre₁ = mpFreeUndecCount nd := by
    unfold mpFreeUndecCount
    refine finCount_congr fun i => ?_
    dsimp only [pre₁]
    rw [hmps, inAnyMp_append, inAnyMp_append, inAnyMp_cons, inAnyMp_cons, hpart i]
    unfold fixGroup0
    cases G₁ i <;> cases G₂ i <;> simp
  have huPre2 : mpFreeUndecCount pre₂ = mpFreeUndecCount nd := by
    unfold mpFreeUndecCount
    refine finCount_congr fun i => ?_
    dsimp only [pre₂]
    rw [hmps, inAnyMp_append, inAnyMp_append, inAnyMp_cons, inAnyMp_cons, hpart i]
    unfold fixGroup0
    cases G₁ i <;> cases G₂ i <;> simp
  have hfPre1 : nodeFixed1Count pre₁.ν = nodeFixed1Count nd.ν := by
    unfold nodeFixed1Count
    refine finCount_congr fun i => ?_
    dsimp only [pre₁]; unfold fixGroup0
    cases h2 : G₂ i with
    | false => rfl
    | true => simp [hwf.2.1 G hGmem i (hsub2 i h2)]; rfl
  have hfPre2 : nodeFixed1Count pre₂.ν = nodeFixed1Count nd.ν := by
    unfold nodeFixed1Count
    refine finCount_congr fun i => ?_
    dsimp only [pre₂]; unfold fixGroup0
    cases h1 : G₁ i with
    | false => rfl
    | true => simp [hwf.2.1 G hGmem i (hsub1 i h1)]; rfl
  have hlen1 : pre₁.mps.length = nd.mps.length := by dsimp only [pre₁]; rw [hmps]; simp
  have hlen2 : pre₂.mps.length = nd.mps.length := by dsimp only [pre₂]; rw [hmps]; simp
  have hGsum : finCount G = finCount G₁ + finCount G₂ := by
    rw [← finCount_add_disjoint G₁ G₂ hdisj]
    exact finCount_congr hpart
  have hPsum : mpGroupProd pre₁.mps + mpGroupProd pre₂.mps = mpGroupProd nd.mps := by
    dsimp only [pre₁, pre₂]
    rw [hmps, mpGroupProd_append, mpGroupProd_append, mpGroupProd_append,
      mpGroupProd, mpGroupProd, mpGroupProd, hGsum]
    grind
  have hw_eq : mpNodeWeight K pre₁ + mpNodeWeight K pre₂ = mpNodeWeight K nd := by
    unfold mpNodeWeight
    rw [huPre1, huPre2, hfPre1, hfPre2, hlen1, hlen2, ← Nat.mul_add, hPsum]
  have hres1 : MpNodeWf child₁ ∧ mpNodePotential K child₁ ≤ mpNodePotential K pre₁ := by
    cases hc1 with
    | keep => exact ⟨hwfPre1, Nat.le_refl _⟩
    | collapse jStar hmem huniq =>
      have hcol := mpStackPotential_mustPickSingletonCollapse K G₁ hwfPre1 rfl hmem huniq []
      simp only [mpStackPotential_cons, mpStackPotential_nil, Nat.add_zero] at hcol
      have hle : mpNodePotential K ⟨setAssign (fixGroup0 G₂ nd.ν) jStar .fixed1, l₁ ++ l₂⟩ + 1 ≤
          mpNodePotential K pre₁ := hcol.2
      exact ⟨hcol.1, by omega⟩
  have hres2 : MpNodeWf child₂ ∧ mpNodePotential K child₂ ≤ mpNodePotential K pre₂ := by
    cases hc2 with
    | keep => exact ⟨hwfPre2, Nat.le_refl _⟩
    | collapse jStar hmem huniq =>
      have hcol := mpStackPotential_mustPickSingletonCollapse K G₂ hwfPre2 rfl hmem huniq []
      simp only [mpStackPotential_cons, mpStackPotential_nil, Nat.add_zero] at hcol
      have hle : mpNodePotential K ⟨setAssign (fixGroup0 G₁ nd.ν) jStar .fixed1, l₁ ++ l₂⟩ + 1 ≤
          mpNodePotential K pre₂ := hcol.2
      exact ⟨hcol.1, by omega⟩
  have hpos1 := (mpNodePotential_pos K hwfPre1).1
  have hpos2 := (mpNodePotential_pos K hwfPre2).1
  refine ⟨hres1.1, hres2.1, ?_⟩
  rw [mpStackPotential_cons, mpStackPotential_cons, mpStackPotential_cons]
  unfold mpNodePotential at *
  omega

/-- Fixing a dominated member `j` of an active must-pick group `G` (`|G| ≥ 2`) to `.fixed0`
preserves `MpNodeWf` and strictly decreases `mpStackPotential` by at least `2` (hence `≥ 1`). -/
public theorem mpStackPotential_mustPickDom0Screen {p : Nat} (K : Nat) {nd : MpNode p}
    {l₁ l₂ : List (Fin p → Bool)} (G : Fin p → Bool) {j : Fin p}
    (hwf : MpNodeWf nd) (hmps : nd.mps = l₁ ++ G :: l₂)
    (hmem : G j = true) (hGsize : 2 ≤ finCount G) (rest : List (MpNode p)) :
    MpNodeWf ⟨setAssign nd.ν j .fixed0, l₁ ++ mpRemoveFromGroup G j :: l₂⟩ ∧
    mpStackPotential K (⟨setAssign nd.ν j .fixed0, l₁ ++ mpRemoveFromGroup G j :: l₂⟩ :: rest) + 1 ≤
      mpStackPotential K (nd :: rest) := by
  have hpd := pairwiseDisjoint_append_cons_disj (hmps ▸ hwf.2.2)
  have hGmem : G ∈ nd.mps := hmps ▸ List.mem_append_right l₁ List.mem_cons_self
  have huj : nd.ν j = .undec := hwf.2.1 G hGmem j hmem
  have hG'cnt := finCount_mpRemoveFromGroup hmem
  have hsub : ∀ i : Fin p, mpRemoveFromGroup G j i = true → G i = true := fun i hi => by
    unfold mpRemoveFromGroup at hi
    by_cases hij : i = j
    · simp [hij] at hi
    · simpa [hij] using hi
  let nd' : MpNode p := ⟨setAssign nd.ν j .fixed0, l₁ ++ mpRemoveFromGroup G j :: l₂⟩
  have hwf' : MpNodeWf nd' := by
    refine ⟨fun H hH => ?_, fun H hH i hHi => ?_,
      pairwiseDisjoint_replace_sub (hmps ▸ hwf.2.2) hsub⟩
    · dsimp only [nd'] at hH
      simp only [List.mem_append, List.mem_cons] at hH
      rcases hH with h1 | rfl | h2
      · exact hwf.1 H (hmps ▸ List.mem_append_left _ h1)
      · omega
      · exact hwf.1 H (hmps ▸ List.mem_append_right l₁ (List.mem_cons_of_mem G h2))
    · dsimp only [nd'] at hH ⊢; unfold setAssign
      simp only [List.mem_append, List.mem_cons] at hH
      rcases hH with h1 | rfl | h2
      · have hne : i ≠ j := fun h => by
          subst h; have hf := hpd.1 H (List.mem_append_left l₂ h1) i hmem
          rw [hHi] at hf; cases hf
        simp only [hne, ↓reduceIte]
        exact hwf.2.1 H (hmps ▸ List.mem_append_left _ h1) i hHi
      · have hne : i ≠ j := fun h => by subst h; unfold mpRemoveFromGroup at hHi; simp at hHi
        simp only [hne, ↓reduceIte]
        exact hwf.2.1 G hGmem i (hsub i hHi)
      · have hne : i ≠ j := fun h => by
          subst h; have hf := hpd.1 H (List.mem_append_right l₁ h2) i hmem
          rw [hHi] at hf; cases hf
        simp only [hne, ↓reduceIte]
        exact hwf.2.1 H (hmps ▸ List.mem_append_right l₁ (List.mem_cons_of_mem G h2)) i hHi
  have hu_eq : mpFreeUndecCount nd' = mpFreeUndecCount nd := by
    unfold mpFreeUndecCount
    refine finCount_congr fun i => ?_
    dsimp only [nd']
    rw [hmps, inAnyMp_append, inAnyMp_append, inAnyMp_cons, inAnyMp_cons]
    unfold setAssign mpRemoveFromGroup
    by_cases hij : i = j
    · subst hij; simp [hmem]
    · simp [hij]
  have hf_eq : nodeFixed1Count nd'.ν = nodeFixed1Count nd.ν :=
    nodeFixed1Count_setAssign_fixed0 nd.ν j huj
  have hlen : nd'.mps.length = nd.mps.length := by dsimp only [nd']; rw [hmps]; simp
  have hP1 : 1 ≤ mpGroupProd l₁ := mpGroupProd_pos fun H hH =>
    hwf.1 H (hmps ▸ List.mem_append_left _ hH)
  have hP2 : 1 ≤ mpGroupProd l₂ := mpGroupProd_pos fun H hH =>
    hwf.1 H (hmps ▸ List.mem_append_right l₁ (List.mem_cons_of_mem G hH))
  have hP_lt : mpGroupProd nd'.mps + 1 ≤ mpGroupProd nd.mps := by
    dsimp only [nd']
    rw [hmps, mpGroupProd_append, mpGroupProd_append, mpGroupProd, mpGroupProd, ← hG'cnt]
    have hpos12 : 1 ≤ mpGroupProd l₁ * mpGroupProd l₂ := Nat.mul_pos hP1 hP2
    have heq : mpGroupProd l₁ * ((finCount (mpRemoveFromGroup G j) + 1) * mpGroupProd l₂) =
        mpGroupProd l₁ * (finCount (mpRemoveFromGroup G j) * mpGroupProd l₂) +
          mpGroupProd l₁ * mpGroupProd l₂ := by grind
    rw [heq]; omega
  have hb := binomSum_pos (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length))
  have hCge2 : 2 ≤ (2 + nd.mps.length) *
      binomSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) +
      binomWeightSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) := by
    have hm : 2 * 1 ≤ (2 + nd.mps.length) *
        binomSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) :=
      Nat.mul_le_mul (by omega) hb
    omega
  have hw_lt : mpNodeWeight K nd' + 1 ≤ mpNodeWeight K nd := by
    unfold mpNodeWeight
    rw [hu_eq, hf_eq, hlen]
    let C := (2 + nd.mps.length) *
      binomSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length)) +
      binomWeightSum (mpFreeUndecCount nd) (K - (nodeFixed1Count nd.ν + nd.mps.length))
    have hmul : C * (mpGroupProd nd'.mps + 1) ≤ C * mpGroupProd nd.mps :=
      Nat.mul_le_mul_left C hP_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    change C * mpGroupProd nd'.mps + 1 ≤ C * mpGroupProd nd.mps
    omega
  have hpos' := (mpNodePotential_pos K hwf').1
  refine ⟨hwf', ?_⟩
  rw [mpStackPotential_cons, mpStackPotential_cons]
  unfold mpNodePotential
  dsimp only [nd'] at hw_lt hpos'
  omega

/-! ## 4. Unified `MpBnbStep` Descent & Finite Termination Theorems -/

/-- Every valid `MpBnbStep` preserves `MpStackWf` AND strictly decreases `mpStackPotential`
by at least `1`. -/
public theorem mpBnbStep_wf_and_potential_lt {p K : Nat} {s₁ s₂ : List (MpNode p)}
    (hwf : MpStackWf s₁) (hstep : MpBnbStep K s₁ s₂) :
    MpStackWf s₂ ∧ mpStackPotential K s₂ + 1 ≤ mpStackPotential K s₁ := by
  cases hstep with
  | pop =>
    have htop := hwf _ List.mem_cons_self
    refine ⟨fun x hx => hwf x (List.mem_cons_of_mem _ hx), mpStackPotential_pop K htop _⟩
  | @screenBranch nd ν' j rest hscr hu hfree hlt =>
    have htop := hwf nd List.mem_cons_self
    have ⟨h0, h1, hpot⟩ := mpStackPotential_screen_branch K htop hscr hu hfree hlt rest
    refine ⟨fun x hx => ?_, hpot⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact h0
    · exact h1
    · exact hwf x (List.mem_cons_of_mem _ hr)
  | @clusterBranch nd ν' C jStar rest hscr hC hu hCfree hlt =>
    have htop := hwf nd List.mem_cons_self
    have ⟨h0, h1, hpot⟩ := mpStackPotential_cluster_branch K C htop hscr hC hu hCfree hlt rest
    refine ⟨fun x hx => ?_, hpot⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact h0
    · exact h1
    · exact hwf x (List.mem_cons_of_mem _ hr)
  | @mustPickGroupBranch nd ν' G rest hscr hGsize hGundec hGfree hlt =>
    have htop := hwf nd List.mem_cons_self
    have ⟨hL, hR, hpot⟩ :=
      mpStackPotential_mustPickGroupBranch K G htop hscr hGsize hGundec hGfree hlt rest
    refine ⟨fun x hx => ?_, hpot⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact hL
    · exact hR
    · exact hwf x (List.mem_cons_of_mem _ hr)
  | @mustPickHalfSplit nd l₁ l₂ G G₁ G₂ c₁ c₂ rest hmps hpart hdisj hG1 hG2 hc1 hc2 =>
    have htop := hwf nd List.mem_cons_self
    have ⟨h1, h2, hpot⟩ :=
      mpStackPotential_mustPickHalfSplit K G G₁ G₂ htop hmps hpart hdisj hG1 hG2 hc1 hc2 rest
    refine ⟨fun x hx => ?_, hpot⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact h1
    · exact h2
    · exact hwf x (List.mem_cons_of_mem _ hr)
  | @mustPickSingletonCollapse nd l₁ l₂ G jStar rest hmps hmem huniq =>
    have htop := hwf nd List.mem_cons_self
    have ⟨h1, hpot⟩ :=
      mpStackPotential_mustPickSingletonCollapse K G htop hmps hmem huniq rest
    refine ⟨fun x hx => ?_, hpot⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact h1
    · exact hwf x (List.mem_cons_of_mem _ hr)
  | @mustPickDom0Screen nd l₁ l₂ G j rest hmps hmem hGsize =>
    have htop := hwf nd List.mem_cons_self
    have ⟨h1, hpot⟩ := mpStackPotential_mustPickDom0Screen K G htop hmps hmem hGsize rest
    refine ⟨fun x hx => ?_, hpot⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact h1
    · exact hwf x (List.mem_cons_of_mem _ hr)

/-- Accounting invariant along any `t`-step sequence of valid `MpBnbStep` transitions:
preserves `MpStackWf` and `t + mpStackPotential K (trace t) ≤ mpStackPotential K (trace 0)`. -/
public theorem mpBnb_nodes_add_potential_le {p K : Nat}
    (trace : Nat → List (MpNode p)) (t : Nat)
    (hwf0 : MpStackWf (trace 0))
    (hsteps : ∀ k < t, MpBnbStep K (trace k) (trace (k + 1))) :
    MpStackWf (trace t) ∧ t + mpStackPotential K (trace t) ≤ mpStackPotential K (trace 0) := by
  induction t with
  | zero => exact ⟨hwf0, by simp⟩
  | succ t ih =>
    have ⟨hwft, hacc⟩ := ih (fun k hk => hsteps k (Nat.lt_trans hk (Nat.lt_succ_self t)))
    have ⟨hwfNext, hlt⟩ := mpBnbStep_wf_and_potential_lt hwft (hsteps t (Nat.lt_succ_self t))
    exact ⟨hwfNext, by omega⟩

/-- **Must-Pick `SOS1` Group-Split BnB Finite Termination Theorem (`<= std3`):**
Starting from ANY well-formed initial stack `trace 0` with potential `Φ₀ := mpStackPotential K
(trace 0)`, ANY trace of valid `MpBnbStep` transitions terminates with empty stack (`[]`) in at
most `Φ₀` node expansions. -/
public theorem mp_bnb_terminates_within_bound {p K : Nat}
    (trace : Nat → List (MpNode p))
    (hwf0 : MpStackWf (trace 0))
    (hstep : ∀ t, trace t ≠ [] → MpBnbStep K (trace t) (trace (t + 1)))
    (hdone : ∀ t, trace t = [] → trace (t + 1) = []) :
    trace (mpStackPotential K (trace 0)) = [] ∧
      ∃ t ≤ mpStackPotential K (trace 0), trace t = [] := by
  have hstay : ∀ {a b : Nat}, a ≤ b → trace a = [] → trace b = [] := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | @step m _ ih => exact hdone m ih
  suffices hnil : trace (mpStackPotential K (trace 0)) = [] from
    ⟨hnil, mpStackPotential K (trace 0), Nat.le_refl _, hnil⟩
  by_cases hne : trace (mpStackPotential K (trace 0)) = []
  · exact hne
  · exfalso
    have hall : ∀ k < mpStackPotential K (trace 0), trace k ≠ [] := fun k hk h0 =>
      hne (hstay (Nat.le_of_lt hk) h0)
    have ⟨hwfEnd, hacc⟩ := mpBnb_nodes_add_potential_le trace (mpStackPotential K (trace 0))
      hwf0 (fun k hk => hstep k (hall k hk))
    have hpos := mpStackPotential_pos_of_ne_nil K hwfEnd hne
    omega

/-- Root termination corollary for `MpBnbStep`: starting from `[⟨fun _ => .undec, []⟩]`, ANY valid
`SOS1` must-pick group-split BnB trace terminates in at most
`2 * binomSum p K + binomWeightSum p K - 1 ≤ (K + 2) * (p + 1) ^ K - 1` node expansions. -/
public theorem mp_bnb_root_terminates_within_bound {p K : Nat}
    (trace : Nat → List (MpNode p))
    (hinit : trace 0 = [⟨fun (_ : Fin p) => NodeState.undec, []⟩])
    (hstep : ∀ t, trace t ≠ [] → MpBnbStep K (trace t) (trace (t + 1)))
    (hdone : ∀ t, trace t = [] → trace (t + 1) = []) :
    let B := 2 * binomSum p K + binomWeightSum p K - 1
    trace B = [] ∧ (∃ t ≤ B, trace t = []) ∧ B ≤ (K + 2) * (p + 1) ^ K - 1 := by
  intro B
  have hwf0 : MpStackWf (trace 0) := by
    rw [hinit]; intro nd hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    subst hnd
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), trivial⟩
  have ⟨hpot_eq, hpoly⟩ := mpStackPotential_root p K
  have hterm := mp_bnb_terminates_within_bound trace hwf0 hstep hdone
  rw [hinit, hpot_eq] at hterm
  rw [hpot_eq] at hpoly
  exact ⟨hterm.1, hterm.2, hpoly⟩

end

/-! ## 5. Strict `<= std3` Compile-Time Axiom Guards -/

#assert_std3 binomWeightSum_zero_left
#assert_std3 binomWeightSum_zero_right
#assert_std3 binomWeightSum_pascal
#assert_std3 binomSum_mono_u
#assert_std3 binomSum_mono_r
#assert_std3 binomWeightSum_mono_u
#assert_std3 binomWeightSum_mono_r
#assert_std3 binomWeightSum_le_mul_binomSum
#assert_std3 binomSum_group_split_le
#assert_std3 binomWeightSum_group_split_le
#assert_std3 mpNodePotential_pos
#assert_std3 mpStackPotential_nil
#assert_std3 mpStackPotential_cons
#assert_std3 mpStackPotential_pos_of_ne_nil
#assert_std3 mpStackPotential_root
#assert_std3 mpStackPotential_pop
#assert_std3 mpStackPotential_screen
#assert_std3 mpStackPotential_screen_branch
#assert_std3 mpStackPotential_cluster_branch
#assert_std3 mpStackPotential_mustPickGroupBranch
#assert_std3 mpStackPotential_mustPickSingletonCollapse
#assert_std3 mpStackPotential_mustPickHalfSplit
#assert_std3 mpStackPotential_mustPickDom0Screen
#assert_std3 mpBnbStep_wf_and_potential_lt
#assert_std3 mpBnb_nodes_add_potential_le
#assert_std3 mp_bnb_terminates_within_bound
#assert_std3 mp_bnb_root_terminates_within_bound

end LeanQbe.T.Examples.NumOpt.Spec
