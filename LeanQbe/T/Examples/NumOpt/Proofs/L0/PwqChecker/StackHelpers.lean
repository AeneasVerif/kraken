/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.StackHelpers`: Pure `PwqPoolInv` Stack-Step Transitions (`<= std3`)

Pure zero-`grind`, zero-`omega` mathematical transition lemmas preserving `PwqPoolInv` across all
branching, SOS1, infeasibility, and collapse steps (`pwq1_step_branch_sos1` and
`pwq1_step_infeas_collapse`), including `COMP_DISTINCT` distinct-cluster availability bounds.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackHelpers

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers

public section

/-! ## 1. Support-Count & Box-Infeasibility Lemmas -/

private theorem rat_ite01_nn (c : Prop) [Decidable c] : (0 : Rat) ≤ if c then (1 : Rat) else 0 :=
  if h : c then (ite_eq_left h) ▸ (by decide : (0 : Rat) ≤ 1)
  else (ite_eq_right h) ▸ Rat.le_refl

private theorem rat_neg_lt_of_lt_neg {a b : Rat} (h : -a < b) : -b < a := by
  have h1 : -a + a < b + a := Rat.add_lt_add_right.mpr h
  rw [Rat.neg_add_cancel] at h1
  have h2 : (-b) + 0 < (-b) + (b + a) := Rat.add_lt_add_left.mpr h1
  rw [Rat.add_zero, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h2
  exact h2

theorem pwq_supportCount_ge_k1_add_mp {p : Nat} {nd : PwqNode p} {β : RVec p}
    (hcons : PwqNodeConsistentRaw nd β) :
    finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => ((nd.mm >>> g.val) &&& 1#64) == 1#64) ≤ supportCount β := by
  have hrat : ((finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => ((nd.mm >>> g.val) &&& 1#64) == 1#64) : Nat) : Rat) ≤
      (supportCount β : Rat) := by
    rw [Rat.natCast_add, finCount_cast_rat, finCount_cast_rat]
    unfold supportCount; rw [finCount_cast_rat]
    have hmpLe :
        finSum (fun g : Fin 64 =>
          if (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true then (1 : Rat) else 0) ≤
        finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) := by
      have h1 :
          finSum (fun g : Fin 64 =>
            if (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true then (1 : Rat) else 0) ≤
          finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) := by
        refine finSum_le fun g => ?_
        by_cases hbt : (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true
        · simp only [hbt, ↓reduceIte]
          obtain ⟨j0, hj0r, hj0nz⟩ := hcons.2.2 g (beq_iff_eq.mp hbt)
          exact calc (1 : Rat) = finSum (fun j : Fin p => if j = j0 then (1 : Rat) else 0) :=
              (finSum_ite_eq j0 (1 : Rat)).symm
            _ ≤ _ := finSum_le fun j => by
              by_cases hjj : j = j0
              · subst hjj; simp [hj0r, hj0nz]
              · rw [ite_eq_right hjj]; exact rat_ite01_nn _
        · simp only [hbt]
          exact calc (0 : Rat) = finSum (fun _ : Fin p => (0 : Rat)) := finSum_zero.symm
            _ ≤ _ := finSum_le fun _ => rat_ite01_nn _
      have h2 : finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) =
          finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) :=
        finSum_swap _
      have h3 : finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) ≤
          finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) := by
        refine finSum_le fun j => ?_
        by_cases hMP : ∃ g0 : Fin 64, nd.raw j = BitVec.ofNat 8 (3 + g0.val) ∧ β j ≠ 0
        · rcases hMP with ⟨g0, hg0r, hg0nz⟩
          have hne2 : nd.raw j ≠ 2#8 := by rw [hg0r]; exact (pwq_bv8_3_add_ne g0).2.2.1
          rw [ite_eq_left ⟨hne2, hg0nz⟩]
          have hleG : finSum (fun g : Fin 64 =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0) ≤
              finSum (fun g : Fin 64 => if g = g0 then (1 : Rat) else 0) :=
            finSum_le fun g => by
              by_cases hgg : g = g0
              · subst hgg; simp [hg0r, hg0nz]
              · simp only [hgg, ↓reduceIte]
                have hneTag : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) := fun heq =>
                  hgg (pwq_bv8_3_add_inj (hg0r.symm.trans heq)).symm
                simp [hneTag]
          rw [finSum_ite_eq g0 (1 : Rat)] at hleG; exact hleG
        · have hz : (fun g : Fin 64 => if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧
              β j ≠ 0 then (1 : Rat) else 0) = fun _ => 0 := funext fun g => by
            have hnot : ¬ (nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0) := fun h => hMP ⟨g, h⟩
            simp [hnot]
          rw [hz, finSum_zero]; exact rat_ite01_nn _
      exact pwq_r_tr h1 (h2 ▸ h3)
    have hsum : finSum (fun j : Fin p => if (nd.raw j == 2#8) = true then (1 : Rat) else 0) +
        finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) ≤
        finSum (fun j : Fin p => if (if β j = 0 then false else true) = true then (1 : Rat)
          else 0) := by
      rw [← finSum_add]; refine finSum_le fun j => ?_
      by_cases h2 : nd.raw j = 2#8
      · simp [h2, hcons.2.1 j h2, Rat.add_zero]
      · by_cases hnz : β j = 0
        · simp [h2, hnz, Rat.add_zero]
        · simp [h2, hnz, Rat.zero_add]
    exact pwq_r_tr (pwq_r_al hmpLe) hsum
  exact Rat.natCast_le_natCast.mp hrat

theorem pwq_supportCount_le_avail_std {p : Nat} {nd : PwqNode p} {β : RVec p}
    (hcons : PwqNodeConsistentRaw nd β) :
    supportCount β ≤ finCount (fun j : Fin p => nd.raw j != 1#8) := by
  unfold supportCount
  exact finCount_le fun j hj => by
    by_cases hz : β j = 0
    · simp [hz] at hj
    · exact bne_iff_ne.mpr fun h1 => hz (hcons.1 j h1)

theorem pwq_supportCount_le_avail_comp {p nComps : Nat} {compId : Fin p → Nat}
    {nd : PwqNode p} {β : RVec p}
    (hCid : ∀ j : Fin p, compId j < nComps)
    (hcomp : PwqCompDisjointFeasNat compId β)
    (hcons : PwqNodeConsistentRaw nd β) :
    supportCount β ≤
      finCount (fun c : Fin nComps =>
        decide (∃ j : Fin p, compId j = c.val ∧ nd.raw j ≠ 1#8)) := by
  have hrat : (supportCount β : Rat) ≤
      (finCount (fun c : Fin nComps =>
        decide (∃ j : Fin p, compId j = c.val ∧ nd.raw j ≠ 1#8)) : Rat) := by
    unfold supportCount; rw [finCount_cast_rat, finCount_cast_rat]
    have hpart : finSum (fun j : Fin p =>
          if (if β j = 0 then false else true) = true then (1 : Rat) else 0) =
        finSum (fun c : Fin nComps => finSum (fun j : Fin p =>
          if compId j = c.val ∧ β j ≠ 0 then (1 : Rat) else 0)) := by
      rw [finSum_swap]; refine finSum_congr fun j => ?_
      let cj : Fin nComps := ⟨compId j, hCid j⟩
      rw [finSum_congr (g := fun c : Fin nComps =>
          if c = cj then (if β j ≠ 0 then (1 : Rat) else 0) else 0) (fun c => by
        by_cases hc : c = cj
        · subst hc; simp [cj]
        · have hne : compId j ≠ c.val := fun hv => hc (Fin.ext hv.symm)
          simp [hc, hne]), finSum_ite_eq]
      by_cases hz : β j = 0 <;> simp [hz]
    rw [hpart]; refine finSum_le fun c => ?_
    by_cases hex : ∃ j0 : Fin p, compId j0 = c.val ∧ β j0 ≠ 0
    · obtain ⟨j0, hcj0, hnz0⟩ := hex
      have hne1 : nd.raw j0 ≠ 1#8 := fun h1 => hnz0 (hcons.1 j0 h1)
      have hexA : ∃ j : Fin p, compId j = c.val ∧ nd.raw j ≠ 1#8 := ⟨j0, hcj0, hne1⟩
      simp only [hexA, decide_true, ↓reduceIte]
      rw [finSum_congr (g := fun j => if j = j0 then (1 : Rat) else 0) (fun j => by
        by_cases hj : j = j0
        · subst hj; simp [hcj0, hnz0]
        · simp only [hj, ↓reduceIte]
          by_cases hcj : compId j = c.val
          · have hz := (hcomp j j0 hj (hcj.trans hcj0.symm)).resolve_right hnz0
            simp [hcj, hz]
          · simp [hcj]), finSum_ite_eq]
      exact Rat.le_refl
    · rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        have hnot : ¬ (compId j = c.val ∧ β j ≠ 0) := fun h => hex ⟨j, h⟩
        simp [hnot]), finSum_zero]
      exact rat_ite01_nn _
  exact Rat.natCast_le_natCast.mp hrat

theorem pwq_supportCount_le_k1_add_und {p : Nat} {nd : PwqNode p} {β : RVec p}
    (hcons : PwqNodeConsistentRaw nd β) :
    supportCount β ≤
      finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun j : Fin p => nd.raw j != 1#8 && nd.raw j != 2#8) := by
  have hle : (supportCount β : Rat) ≤
      ((finCount (fun j : Fin p => nd.raw j == 2#8) +
        finCount (fun j : Fin p => nd.raw j != 1#8 && nd.raw j != 2#8) : Nat) : Rat) := by
    unfold supportCount
    simp only [Rat.natCast_add, finCount_cast_rat, ← finSum_add]
    refine finSum_le fun j => ?_
    by_cases hz : β j = 0
    · simp only [hz, ↓reduceIte, Bool.false_eq_true]
      exact Rat.add_nonneg (rat_ite01_nn _) (rat_ite01_nn _)
    · have hne1 : nd.raw j ≠ 1#8 := fun h1 => hz (hcons.1 j h1)
      simp only [hz, ↓reduceIte]
      by_cases h2 : nd.raw j = 2#8
      · simp [h2, Rat.add_zero]
      · simp [hne1, h2, Rat.zero_add]
  exact Rat.natCast_le_natCast.mp hle

theorem pwq_box_infeas_minEff {loBit hiBit dminBit : BitVec 64} {loO hiO : Option Rat}
    (hloD : decodeLoBound loBit = some loO) (hhiD : decodeHiBound hiBit = some hiO)
    (hdF : f64IsFinite dminBit = true)
    (hgt : fcmpLeaf .gt .d loBit (dminBit ^^^ 0x8000000000000000#64) = true)
    (hlt : fcmpLeaf .lt .d hiBit dminBit = true) :
    ∀ z : Rat, loSat loO z → hiSat hiO z → f64ValRat dminBit ≤ z.abs → False := by
  have hloF : f64IsFinite loBit = true ∧ loO = some (f64ValRat loBit) := by
    unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
      by_cases heq : (loBit == ivNInfBits) = true
      · have hni : loBit = ivNInfBits := beq_iff_eq.mp heq; subst hni
        have hndF : f64IsFinite (dminBit ^^^ 0x8000000000000000#64) = true := by
          rw [f64IsFinite_fneg]; exact hdF
        have hfa : (unpackFloat .d (dminBit ^^^ 0x8000000000000000#64)).isFinite = true :=
          (f64IsFinite_iff_isFinite _).symm.trans hndF
        unfold fcmpLeaf at hgt
        rw [show ivNInfBits = 0xFFF0000000000000#64 from rfl, unpack_ninf] at hgt
        cases hu : unpackFloat .d (dminBit ^^^ 0x8000000000000000#64) with
        | notANumber | infinity _ => rw [hu] at hfa; cases hfa
        | zero _ | finite _ _ _ _ => rw [hu] at hgt; cases hgt
      · dsimp only [ivNInfBits] at heq; rw [ite_eq_right heq] at hloD; cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      by_cases heq : (hiBit == ivPInfBits) = true
      · have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq; subst hpi
        have hfa : (unpackFloat .d dminBit).isFinite = true :=
          (f64IsFinite_iff_isFinite _).symm.trans hdF
        unfold fcmpLeaf at hlt
        rw [show ivPInfBits = 0x7FF0000000000000#64 from rfl, unpack_pinf] at hlt
        cases hu : unpackFloat .d dminBit with
        | notANumber | infinity _ => rw [hu] at hfa; cases hfa
        | zero _ | finite _ _ _ _ => rw [hu] at hlt; cases hlt
      · dsimp only [ivPInfBits] at heq; rw [ite_eq_right heq] at hhiD; cases hhiD
  have hndF : f64IsFinite (dminBit ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
  have hloGt : -f64ValRat dminBit < f64ValRat loBit := by
    have h := (fcmpLeaf_eq_rat_gt hloF.1 hndF).mp hgt; rwa [f64ValRat_neg] at h
  have hhiLt : f64ValRat hiBit < f64ValRat dminBit := (fcmpLeaf_eq_rat_lt hhiF.1 hdF).mp hlt
  intro z hlo hhi habs
  rw [hloF.2] at hlo; rw [hhiF.2] at hhi
  change f64ValRat loBit ≤ z at hlo; change z ≤ f64ValRat hiBit at hhi
  rw [rat_abs_eq] at habs
  by_cases hnn : 0 ≤ z
  · rw [ite_eq_left hnn] at habs; exact Rat.not_lt.mpr (pwq_r_tr habs hhi) hhiLt
  · rw [ite_eq_right hnn] at habs
    exact Rat.not_lt.mpr habs (rat_neg_lt_of_lt_neg (pwq_r_lt_le hloGt hlo))

theorem pwq_box_infeas_zero {loBit hiBit : BitVec 64} {loO hiO : Option Rat}
    (hloD : decodeLoBound loBit = some loO) (hhiD : decodeHiBound hiBit = some hiO)
    (heqL : fcmpLeaf .eq .d loBit 0#64 = true) (heqH : fcmpLeaf .eq .d hiBit 0#64 = true) :
    ∀ z : Rat, loSat loO z → hiSat hiO z → z = 0 := by
  have hloF : f64IsFinite loBit = true ∧ loO = some (f64ValRat loBit) := by
    unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
      by_cases heq : (loBit == ivNInfBits) = true
      · have hni : loBit = ivNInfBits := beq_iff_eq.mp heq; subst hni
        unfold fcmpLeaf at heqL
        rw [show ivNInfBits = 0xFFF0000000000000#64 from rfl, unpack_ninf] at heqL
        cases heqL
      · dsimp only [ivNInfBits] at heq; rw [ite_eq_right heq] at hloD; cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      by_cases heq : (hiBit == ivPInfBits) = true
      · have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq; subst hpi
        unfold fcmpLeaf at heqH
        rw [show ivPInfBits = 0x7FF0000000000000#64 from rfl, unpack_pinf] at heqH
        cases heqH
      · dsimp only [ivPInfBits] at heq; rw [ite_eq_right heq] at hhiD; cases hhiD
  have hzL : f64ValRat loBit = 0 := (fcmpLeaf_eq_zero_iff hloF.1).mp heqL
  have hzH : f64ValRat hiBit = 0 := (fcmpLeaf_eq_zero_iff hhiF.1).mp heqH
  intro z hlo hhi
  rw [hloF.2, hzL] at hlo; rw [hhiF.2, hzH] at hhi
  exact Rat.le_antisymm hhi hlo

/-! ## 2. `PwqPoolInv` Transition Lemmas (`BRANCH`, `SOS1_*`, `INFEAS`, `COLLAPSE0/1`) -/

/-- `OP_BRANCH` preservation of `PwqPoolInv`. -/
theorem pwq_poolInv_branch {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd c0 c1 : PwqNode P.p} {rest : List (PwqNode P.p)} {bv : Fin P.p}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hbv0 : nd.raw bv = 0#8)
    (hc0m : c0.mm = nd.mm) (hc1m : c1.mm = nd.mm)
    (hc0r : ∀ j : Fin P.p, c0.raw j = if j = bv then 1#8 else nd.raw j)
    (hc1r : ∀ j : Fin P.p, c1.raw j =
      if j = bv then 2#8
      else if pwq1HasCompDist flags = true ∧ compId j = compId bv then 1#8
      else nd.raw j)
    (hSib : pwq1HasCompDist flags = true → ∀ j : Fin P.p, j ≠ bv → compId j = compId bv →
      nd.raw j ≠ 2#8 ∧ ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val)) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol (c1 :: c0 :: rest) := by
  have hwf := hinv.2.1 nd List.mem_cons_self
  have hwf0 : PwqNodeWf flags compId c0 := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · rw [hc0r j, hc0m]; by_cases hj : j = bv
      · simp [hj]
      · simp only [hj, ↓reduceIte]; exact hwf.1 j
    · rw [hc0r j₁] at h1; rw [hc0r j₂] at h2
      have hn1 : j₁ ≠ bv := fun h => by
        subst h; simp only [↓reduceIte] at h1; exact (pwq_bv8_3_add_ne g).2.1 h1.symm
      have hn2 : j₂ ≠ bv := fun h => by
        subst h; simp only [↓reduceIte] at h2; exact (pwq_bv8_3_add_ne g).2.1 h2.symm
      simp only [hn1, hn2, ↓reduceIte] at h1 h2; exact hwf.2 hcd g j₁ j₂ h1 h2
  have hwf1 : PwqNodeWf flags compId c1 := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · rw [hc1r j, hc1m]; by_cases hj : j = bv
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        by_cases hcs : pwq1HasCompDist flags = true ∧ compId j = compId bv
        · simp [hcs]
        · simp only [hcs, ↓reduceIte]; exact hwf.1 j
    · have hnd_of_c1 : ∀ j, c1.raw j = BitVec.ofNat 8 (3 + g.val) →
          nd.raw j = BitVec.ofNat 8 (3 + g.val) := fun j hj => by
        rw [hc1r j] at hj
        by_cases hjb : j = bv
        · subst hjb; simp only [↓reduceIte] at hj
          exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 hj.symm)
        · rw [ite_eq_right hjb] at hj
          by_cases hcs : pwq1HasCompDist flags = true ∧ compId j = compId bv
          · rw [ite_eq_left hcs] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.1 hj.symm)
          · rw [ite_eq_right hcs] at hj; exact hj
      exact hwf.2 hcd g j₁ j₂ (hnd_of_c1 j₁ h1) (hnd_of_c1 j₂ h2)
  refine ⟨hinv.1, ?_, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact hwf1
    · exact hwf0
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left
        by_cases hz : β bv = 0
        · refine ⟨c0, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_⟩
          · intro j hj; rw [hc0r j] at hj; by_cases hjb : j = bv
            · rw [hjb]; exact hz
            · simp only [hjb, ↓reduceIte] at hj; exact hcons.1 j hj
          · intro j hj; rw [hc0r j] at hj; by_cases hjb : j = bv
            · subst hjb; simp only [↓reduceIte] at hj; exact absurd hj (by decide)
            · simp only [hjb, ↓reduceIte] at hj; exact hcons.2.1 j hj
          · intro g hg; rw [hc0m] at hg
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hg
            have hne : j0 ≠ bv := fun h => by
              subst h; rw [hbv0] at hj0; exact (pwq_bv8_3_add_ne g).1 hj0.symm
            exact ⟨j0, by rw [hc0r j0, ite_eq_right hne]; exact hj0, hnz0⟩
        · refine ⟨c1, List.mem_cons_self, ?_, ?_, ?_⟩
          · intro j hj; rw [hc1r j] at hj; by_cases hjb : j = bv
            · subst hjb; simp only [↓reduceIte] at hj; exact absurd hj (by decide)
            · simp only [hjb, ↓reduceIte] at hj
              by_cases hcs : pwq1HasCompDist flags = true ∧ compId j = compId bv
              · exact (hβ.2.2.2 hcs.1 j bv hjb hcs.2).resolve_right hz
              · simp only [hcs, ↓reduceIte] at hj; exact hcons.1 j hj
          · intro j hj; rw [hc1r j] at hj; by_cases hjb : j = bv
            · rw [hjb]; exact hz
            · rw [ite_eq_right hjb] at hj
              by_cases hcs : pwq1HasCompDist flags = true ∧ compId j = compId bv
              · rw [ite_eq_left hcs] at hj; exact absurd hj (by decide)
              · rw [ite_eq_right hcs] at hj; exact hcons.2.1 j hj
          · intro g hg; rw [hc1m] at hg
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hg
            have hne : j0 ≠ bv := fun h => by
              subst h; rw [hbv0] at hj0; exact (pwq_bv8_3_add_ne g).1 hj0.symm
            have hnotSib : ¬(pwq1HasCompDist flags = true ∧ compId j0 = compId bv) := fun hcs =>
              (hSib hcs.1 j0 hne hcs.2).2 g hj0
            exact ⟨j0, by rw [hc1r j0, ite_eq_right hne, ite_eq_right hnotSib]; exact hj0, hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hcons⟩)
    · exact Or.inr (Or.inr h3)

/-- `OP_SOS1_BRANCH` preservation of `PwqPoolInv`. -/
theorem pwq_poolInv_sos1_branch {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd c0 c1 : PwqNode P.p} {rest : List (PwqNode P.p)}
    {g : Fin 64} {S : Fin P.p → Bool}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hgFree : ((nd.mm >>> g.val) &&& 1#64) = 0#64)
    (hSUndec : ∀ j : Fin P.p, S j = true → nd.raw j = 0#8)
    (hSComp : pwq1HasCompDist flags = true → ∀ j₁ j₂ : Fin P.p, S j₁ = true → S j₂ = true →
      compId j₁ = compId j₂)
    (hc0m : c0.mm = nd.mm) (hc1m : c1.mm = nd.mm ||| (1#64 <<< g.val))
    (hc0r : ∀ j : Fin P.p, c0.raw j = if S j then 1#8 else nd.raw j)
    (hc1r : ∀ j : Fin P.p, c1.raw j = if S j then BitVec.ofNat 8 (3 + g.val) else nd.raw j) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol (c1 :: c0 :: rest) := by
  have hwf := hinv.2.1 nd List.mem_cons_self
  have hwf0 : PwqNodeWf flags compId c0 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc0r j, hc0m]; by_cases hS : S j = true
      · simp [hS]
      · rw [ite_eq_right hS]; exact hwf.1 j
    · rw [hc0r j₁] at h1; rw [hc0r j₂] at h2
      by_cases hS1 : S j₁ = true
      · rw [ite_eq_left hS1] at h1; exact False.elim ((pwq_bv8_3_add_ne g').2.1 h1.symm)
      · by_cases hS2 : S j₂ = true
        · rw [ite_eq_left hS2] at h2; exact False.elim ((pwq_bv8_3_add_ne g').2.1 h2.symm)
        · rw [ite_eq_right hS1] at h1; rw [ite_eq_right hS2] at h2; exact hwf.2 hcd g' j₁ j₂ h1 h2
  have hwf1 : PwqNodeWf flags compId c1 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc1r j, hc1m]; by_cases hS : S j = true
      · rw [ite_eq_left hS]
        exact Or.inr (Or.inr (Or.inr ⟨g, rfl, (pwq_bit64_or_shl_iff nd.mm g g).mpr (Or.inr rfl)⟩))
      · rw [ite_eq_right hS]
        rcases hwf.1 j with h0 | h1 | h2 | ⟨g', h3, hbit⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr
            ⟨g', h3, (pwq_bit64_or_shl_iff nd.mm g g').mpr (Or.inl hbit)⟩))
    · rw [hc1r j₁] at h1; rw [hc1r j₂] at h2
      by_cases hS1 : S j₁ = true
      · rw [ite_eq_left hS1] at h1
        have hgg : g = g' := pwq_bv8_3_add_inj h1; subst hgg
        by_cases hS2 : S j₂ = true
        · exact hSComp hcd j₁ j₂ hS1 hS2
        · rw [ite_eq_right hS2] at h2
          rcases hwf.1 j₂ with h0 | h1' | h2' | ⟨g'', h3, hbit⟩
          · exact False.elim ((pwq_bv8_3_add_ne g).1 (h2.symm.trans h0))
          · exact False.elim ((pwq_bv8_3_add_ne g).2.1 (h2.symm.trans h1'))
          · exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 (h2.symm.trans h2'))
          · have hge := pwq_bv8_3_add_inj (h2.symm.trans h3); subst hge
            rw [hgFree] at hbit; exact absurd hbit (by decide)
      · rw [ite_eq_right hS1] at h1
        by_cases hS2 : S j₂ = true
        · rw [ite_eq_left hS2] at h2
          have hgg : g = g' := pwq_bv8_3_add_inj h2; subst hgg
          rcases hwf.1 j₁ with h0 | h1' | h2' | ⟨g'', h3, hbit⟩
          · exact False.elim ((pwq_bv8_3_add_ne g).1 (h1.symm.trans h0))
          · exact False.elim ((pwq_bv8_3_add_ne g).2.1 (h1.symm.trans h1'))
          · exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 (h1.symm.trans h2'))
          · have hge := pwq_bv8_3_add_inj (h1.symm.trans h3); subst hge
            rw [hgFree] at hbit; exact absurd hbit (by decide)
        · rw [ite_eq_right hS2] at h2; exact hwf.2 hcd g' j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact hwf1
    · exact hwf0
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left
        by_cases hex : ∃ j : Fin P.p, S j = true ∧ β j ≠ 0
        · obtain ⟨jS, hSjS, hnzS⟩ := hex
          refine ⟨c1, List.mem_cons_self, ?_, ?_, ?_⟩
          · intro j hj; rw [hc1r j] at hj; by_cases hS : S j = true
            · rw [ite_eq_left hS] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.1 hj)
            · rw [ite_eq_right hS] at hj; exact hcons.1 j hj
          · intro j hj; rw [hc1r j] at hj; by_cases hS : S j = true
            · rw [ite_eq_left hS] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 hj)
            · rw [ite_eq_right hS] at hj; exact hcons.2.1 j hj
          · intro g' hg'; rw [hc1m, pwq_bit64_or_shl_iff] at hg'
            rcases hg' with hbit | rfl
            · obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hbit
              have hSf : S j0 = false := by
                cases h : S j0
                · rfl
                · exfalso; rw [hSUndec j0 h] at hj0; exact (pwq_bv8_3_add_ne g').1 hj0.symm
              exact ⟨j0, by rw [hc1r j0]; simp [hSf, hj0], hnz0⟩
            · exact ⟨jS, by rw [hc1r jS]; simp [hSjS], hnzS⟩
        · refine ⟨c0, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_⟩
          · intro j hj; rw [hc0r j] at hj; by_cases hS : S j = true
            · exact Classical.byContradiction fun hnz => hex ⟨j, hS, hnz⟩
            · rw [ite_eq_right hS] at hj; exact hcons.1 j hj
          · intro j hj; rw [hc0r j] at hj; by_cases hS : S j = true
            · rw [ite_eq_left hS] at hj; exact absurd hj (by decide)
            · rw [ite_eq_right hS] at hj; exact hcons.2.1 j hj
          · intro g' hg'; rw [hc0m] at hg'
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'
            have hSf : S j0 = false := by
              cases h : S j0
              · rfl
              · exfalso; rw [hSUndec j0 h] at hj0; exact (pwq_bv8_3_add_ne g').1 hj0.symm
            exact ⟨j0, by rw [hc0r j0]; simp [hSf, hj0], hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hcons⟩)
    · exact Or.inr (Or.inr h3)

/-- `OP_SOS1_SPLIT` preservation of `PwqPoolInv`. -/
theorem pwq_poolInv_sos1_split {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd c0 c1 : PwqNode P.p} {rest : List (PwqNode P.p)}
    {g : Fin 64} {S : Fin P.p → Bool}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hgAct : ((nd.mm >>> g.val) &&& 1#64) = 1#64)
    (hSInG : ∀ j : Fin P.p, S j = true → nd.raw j = BitVec.ofNat 8 (3 + g.val))
    (hc0m : c0.mm = nd.mm) (hc1m : c1.mm = nd.mm)
    (hc0r : ∀ j : Fin P.p, c0.raw j = if S j then 1#8 else nd.raw j)
    (hc1r : ∀ j : Fin P.p, c1.raw j =
      if S j then BitVec.ofNat 8 (3 + g.val)
      else if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
        (if pwq1HasCompDist flags then 1#8 else 0#8)
      else nd.raw j) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol (c1 :: c0 :: rest) := by
  have hwf := hinv.2.1 nd List.mem_cons_self
  have hwf0 : PwqNodeWf flags compId c0 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc0r j, hc0m]; by_cases hS : S j = true
      · simp [hS]
      · rw [ite_eq_right hS]; exact hwf.1 j
    · rw [hc0r j₁] at h1; rw [hc0r j₂] at h2
      by_cases hS1 : S j₁ = true
      · rw [ite_eq_left hS1] at h1; exact False.elim ((pwq_bv8_3_add_ne g').2.1 h1.symm)
      · by_cases hS2 : S j₂ = true
        · rw [ite_eq_left hS2] at h2; exact False.elim ((pwq_bv8_3_add_ne g').2.1 h2.symm)
        · rw [ite_eq_right hS1] at h1; rw [ite_eq_right hS2] at h2; exact hwf.2 hcd g' j₁ j₂ h1 h2
  have hwf1 : PwqNodeWf flags compId c1 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc1r j, hc1m]; by_cases hS : S j = true
      · rw [ite_eq_left hS]; exact Or.inr (Or.inr (Or.inr ⟨g, rfl, hgAct⟩))
      · rw [ite_eq_right hS]
        by_cases hrg : nd.raw j = BitVec.ofNat 8 (3 + g.val)
        · rw [ite_eq_left hrg]
          by_cases hcd : pwq1HasCompDist flags = true
          · simp [hcd]
          · simp [hcd]
        · rw [ite_eq_right hrg]; exact hwf.1 j
    · have hnd_of_c1 : ∀ j, c1.raw j = BitVec.ofNat 8 (3 + g'.val) →
          nd.raw j = BitVec.ofNat 8 (3 + g'.val) := fun j hj => by
        rw [hc1r j] at hj
        by_cases hS : S j = true
        · rw [ite_eq_left hS] at hj; rw [hSInG j hS]; exact hj
        · rw [ite_eq_right hS] at hj
          by_cases hrg : nd.raw j = BitVec.ofNat 8 (3 + g.val)
          · rw [ite_eq_left hrg] at hj
            by_cases hcd' : pwq1HasCompDist flags = true
            · rw [ite_eq_left hcd'] at hj; exact False.elim ((pwq_bv8_3_add_ne g').2.1 hj.symm)
            · rw [ite_eq_right hcd'] at hj; exact False.elim ((pwq_bv8_3_add_ne g').1 hj.symm)
          · rw [ite_eq_right hrg] at hj; exact hj
      exact hwf.2 hcd g' j₁ j₂ (hnd_of_c1 j₁ h1) (hnd_of_c1 j₂ h2)
  refine ⟨hinv.1, ?_, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact hwf1
    · exact hwf0
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left
        by_cases hex : ∃ j : Fin P.p, S j = true ∧ β j ≠ 0
        · obtain ⟨jS, hSjS, hnzS⟩ := hex
          refine ⟨c1, List.mem_cons_self, ?_, ?_, ?_⟩
          · intro j hj; rw [hc1r j] at hj; by_cases hS : S j = true
            · rw [ite_eq_left hS] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.1 hj)
            · rw [ite_eq_right hS] at hj
              by_cases hrg : x.raw j = BitVec.ofNat 8 (3 + g.val)
              · rw [ite_eq_left hrg] at hj
                by_cases hcd : pwq1HasCompDist flags = true
                · have hne : j ≠ jS := fun he => by subst he; exact hS hSjS
                  exact (hβ.2.2.2 hcd j jS hne
                    (hwf.2 hcd g j jS hrg (hSInG jS hSjS))).resolve_right hnzS
                · rw [ite_eq_right hcd] at hj; exact absurd hj (by decide)
              · rw [ite_eq_right hrg] at hj; exact hcons.1 j hj
          · intro j hj; rw [hc1r j] at hj; by_cases hS : S j = true
            · rw [ite_eq_left hS] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 hj)
            · rw [ite_eq_right hS] at hj
              by_cases hrg : x.raw j = BitVec.ofNat 8 (3 + g.val)
              · rw [ite_eq_left hrg] at hj
                by_cases hcd : pwq1HasCompDist flags = true
                · rw [ite_eq_left hcd] at hj; exact absurd hj (by decide)
                · rw [ite_eq_right hcd] at hj; exact absurd hj (by decide)
              · rw [ite_eq_right hrg] at hj; exact hcons.2.1 j hj
          · intro g' hg'; rw [hc1m] at hg'
            by_cases hgg : g' = g
            · subst hgg; exact ⟨jS, by rw [hc1r jS]; simp [hSjS], hnzS⟩
            · obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'
              have hneG : x.raw j0 ≠ BitVec.ofNat 8 (3 + g.val) := fun h =>
                hgg (pwq_bv8_3_add_inj (hj0.symm.trans h))
              have hSf : S j0 = false := by
                cases h : S j0
                · rfl
                · exact False.elim (hneG (hSInG j0 h))
              exact ⟨j0, by
                rw [hc1r j0, ite_eq_right (by rw [hSf]; decide), ite_eq_right hneG]; exact hj0,
                hnz0⟩
        · refine ⟨c0, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_⟩
          · intro j hj; rw [hc0r j] at hj; by_cases hS : S j = true
            · exact Classical.byContradiction fun hnz => hex ⟨j, hS, hnz⟩
            · rw [ite_eq_right hS] at hj; exact hcons.1 j hj
          · intro j hj; rw [hc0r j] at hj; by_cases hS : S j = true
            · rw [ite_eq_left hS] at hj; exact absurd hj (by decide)
            · rw [ite_eq_right hS] at hj; exact hcons.2.1 j hj
          · intro g' hg'; rw [hc0m] at hg'
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'
            have hSf : S j0 = false := by
              cases h : S j0
              · rfl
              · exact False.elim (hex ⟨j0, h, hnz0⟩)
            exact ⟨j0, by rw [hc0r j0]; simp [hSf, hj0], hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hcons⟩)
    · exact Or.inr (Or.inr h3)

/-- `OP_SOS1_SINGLETON` preservation of `PwqPoolInv`. -/
theorem pwq_poolInv_sos1_singleton {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd nd' : PwqNode P.p} {rest : List (PwqNode P.p)}
    {g : Fin 64} {idx : Fin P.p}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hgAct : ((nd.mm >>> g.val) &&& 1#64) = 1#64)
    (hidx : nd.raw idx = BitVec.ofNat 8 (3 + g.val))
    (huniq : ∀ j : Fin P.p, j ≠ idx → nd.raw j ≠ BitVec.ofNat 8 (3 + g.val))
    (hm' : nd'.mm = nd.mm &&& ~~~(1#64 <<< g.val))
    (hr' : ∀ j : Fin P.p, nd'.raw j = if j = idx then 2#8 else nd.raw j) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd' :: rest) := by
  have hwf := hinv.2.1 nd List.mem_cons_self
  have hwf' : PwqNodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hr' j, hm']; by_cases hj : j = idx
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        rcases hwf.1 j with h0 | h1 | h2 | ⟨g', h3, hbit⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · have hgg : g' ≠ g := fun he => by subst he; exact huniq j hj h3
          exact Or.inr (Or.inr (Or.inr ⟨g', h3,
            (pwq_bit64_and_not_shl_iff nd.mm g g').mpr ⟨hbit, hgg⟩⟩))
    · rw [hr' j₁] at h1; rw [hr' j₂] at h2
      by_cases h1i : j₁ = idx
      · simp only [h1i, ↓reduceIte] at h1; exact False.elim ((pwq_bv8_3_add_ne g').2.2.1 h1.symm)
      · by_cases h2i : j₂ = idx
        · simp only [h2i, ↓reduceIte] at h2; exact False.elim ((pwq_bv8_3_add_ne g').2.2.1 h2.symm)
        · simp only [h1i, h2i, ↓reduceIte] at h1 h2; exact hwf.2 hcd g' j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwf'
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left; refine ⟨nd', List.mem_cons_self, ?_, ?_, ?_⟩
        · intro j hj; rw [hr' j] at hj; by_cases hji : j = idx
          · simp only [hji, ↓reduceIte] at hj; exact absurd hj (by decide)
          · simp only [hji, ↓reduceIte] at hj; exact hcons.1 j hj
        · intro j hj; rw [hr' j] at hj; by_cases hji : j = idx
          · subst hji
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hgAct
            by_cases he : j0 = j
            · rwa [← he]
            · exact False.elim (huniq j0 he hj0)
          · simp only [hji, ↓reduceIte] at hj; exact hcons.2.1 j hj
        · intro g' hg'; rw [hm', pwq_bit64_and_not_shl_iff] at hg'
          obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'.1
          have hne : j0 ≠ idx := fun he => by
            subst he; exact hg'.2 (pwq_bv8_3_add_inj (hj0.symm.trans hidx))
          exact ⟨j0, by rw [hr' j0]; simp [hne, hj0], hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · exact Or.inr (Or.inr h3)

/-- `OP_INFEAS` preservation of `PwqPoolInv`. -/
theorem pwq_poolInv_infeas {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd : PwqNode P.p} {rest : List (PwqNode P.p)}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hinf : ∀ β : RVec P.p, PwqFeas P flags K dmin compId β → ¬ PwqNodeConsistentRaw nd β) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol rest := by
  refine ⟨hinv.1, fun x hx => hinv.2.1 x (List.mem_cons_of_mem _ hx), fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
  · exact Or.inl h1
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact False.elim (hinf β hβ hcons)
    · exact Or.inr (Or.inl ⟨x, hr, hcons⟩)
  · exact Or.inr (Or.inr h3)

/-- `OP_COLLAPSE0` preservation of `PwqPoolInv`. -/
theorem pwq_poolInv_collapse0 {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd nd' : PwqNode P.p} {rest : List (PwqNode P.p)}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hfull : finCount (fun j : Fin P.p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => ((nd.mm >>> g.val) &&& 1#64) == 1#64) = K)
    (hm' : nd'.mm = nd.mm)
    (hr' : ∀ j : Fin P.p, nd'.raw j = if nd.raw j = 0#8 then 1#8 else nd.raw j) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd' :: rest) := by
  have hwf := hinv.2.1 nd List.mem_cons_self
  have hwf' : PwqNodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · rw [hr' j, hm']; by_cases h0 : nd.raw j = 0#8
      · simp [h0]
      · rw [ite_eq_right h0]; exact hwf.1 j
    · rw [hr' j₁] at h1; rw [hr' j₂] at h2
      by_cases h01 : nd.raw j₁ = 0#8
      · simp only [h01, ↓reduceIte] at h1; exact False.elim ((pwq_bv8_3_add_ne g).2.1 h1.symm)
      · by_cases h02 : nd.raw j₂ = 0#8
        · simp only [h02, ↓reduceIte] at h2; exact False.elim ((pwq_bv8_3_add_ne g).2.1 h2.symm)
        · simp only [h01, h02, ↓reduceIte] at h1 h2; exact hwf.2 hcd g j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwf'
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left; refine ⟨nd', List.mem_cons_self, ?_, ?_, ?_⟩
        · intro j hj; rw [hr' j] at hj; by_cases h0 : x.raw j = 0#8
          · refine Classical.byContradiction fun hnz => ?_
            have hcap : (pwq1CardMode flags K).cap = K := by unfold pwq1CardMode; split <;> rfl
            have hcard : supportCount β ≤ K := by
              have := cardFeas_le_cap hβ.2.1; rwa [hcap] at this
            let β0 : RVec P.p := fun i => if i = j then 0 else β i
            have hcons0 : PwqNodeConsistentRaw x β0 :=
              ⟨fun i hi => by
                 dsimp only [β0]; by_cases he : i = j
                 · simp [he]
                 · simp [he, hcons.1 i hi],
               fun i hi => by
                 dsimp only [β0]
                 have hne : i ≠ j := fun he => by
                   subst he; rw [h0] at hi; exact absurd hi (by decide)
                 simp [hne, hcons.2.1 i hi],
               fun g hg => by
                 obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hg
                 have hne : j0 ≠ j := fun he => by
                   subst he; rw [h0] at hj0; exact (pwq_bv8_3_add_ne g).1 hj0.symm
                 exact ⟨j0, hj0, by dsimp only [β0]; simp [hne, hnz0]⟩⟩
            have hge0 := pwq_supportCount_ge_k1_add_mp hcons0
            rw [hfull] at hge0
            have hinc : supportCount β0 + 1 = supportCount β := by
              have hrat : (supportCount β0 : Rat) + 1 = (supportCount β : Rat) := by
                unfold supportCount; rw [finCount_cast_rat, finCount_cast_rat]
                conv => lhs; rhs; rw [(finSum_ite_eq j (1 : Rat)).symm]
                rw [← finSum_add]; refine finSum_congr fun i => ?_; dsimp only [β0]
                by_cases he : i = j
                · subst he; simp [hnz, Rat.zero_add]
                · by_cases hz : β i = 0 <;> simp [he, hz, Rat.add_zero]
              have hnat : ((supportCount β0 + 1 : Nat) : Rat) = (supportCount β : Rat) := by
                simpa [Rat.natCast_add] using hrat
              exact Rat.natCast_inj.mp hnat
            exact Nat.not_lt_of_ge hcard (hinc ▸ Nat.lt_succ_of_le hge0)
          · simp only [h0, ↓reduceIte] at hj; exact hcons.1 j hj
        · intro j hj; rw [hr' j] at hj; by_cases h0 : x.raw j = 0#8
          · simp only [h0, ↓reduceIte] at hj; exact absurd hj (by decide)
          · simp only [h0, ↓reduceIte] at hj; exact hcons.2.1 j hj
        · intro g hg; rw [hm'] at hg
          obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hg
          have hne0 : x.raw j0 ≠ 0#8 := by rw [hj0]; exact (pwq_bv8_3_add_ne g).1
          exact ⟨j0, by rw [hr' j0, ite_eq_right hne0]; exact hj0, hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · exact Or.inr (Or.inr h3)

/-- `OP_COLLAPSE1` preservation of `PwqPoolInv`. -/
theorem pwq_poolInv_collapse1 {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd nd' : PwqNode P.p} {rest : List (PwqNode P.p)}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hex : pwq1HasExactK flags = true)
    (hnoMp : ∀ j : Fin P.p, nd.raw j = 0#8 ∨ nd.raw j = 1#8 ∨ nd.raw j = 2#8)
    (hfull : finCount (fun j : Fin P.p => nd.raw j == 2#8) +
      finCount (fun j : Fin P.p => nd.raw j == 0#8) = K)
    (hm' : nd'.mm = 0#64)
    (hr' : ∀ j : Fin P.p, nd'.raw j = if nd.raw j = 0#8 then 2#8 else nd.raw j) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd' :: rest) := by
  have hwf' : PwqNodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun _ g j₁ _ h1 _ => ?_⟩
    · rw [hr' j]; rcases hnoMp j with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
    · rw [hr' j₁] at h1; rcases hnoMp j₁ with h0 | h1' | h2'
      · simp only [h0, ↓reduceIte] at h1; exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 h1.symm)
      · have hne : (1#8 : BitVec 8) ≠ 0#8 := by decide
        simp only [h1', hne, ↓reduceIte] at h1; exact False.elim ((pwq_bv8_3_add_ne g).2.1 h1.symm)
      · have hne : (2#8 : BitVec 8) ≠ 0#8 := by decide
        simp only [h2', hne, ↓reduceIte] at h1
        exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 h1.symm)
  refine ⟨hinv.1, ?_, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwf'
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left; refine ⟨nd', List.mem_cons_self, ?_, ?_, ?_⟩
        · intro j hj; rw [hr' j] at hj; by_cases h0 : x.raw j = 0#8
          · simp only [h0, ↓reduceIte] at hj; exact absurd hj (by decide)
          · simp only [h0, ↓reduceIte] at hj; exact hcons.1 j hj
        · intro j hj; rw [hr' j] at hj; by_cases h0 : x.raw j = 0#8
          · intro hz
            have hcard : supportCount β = K := by
              have hc := hβ.2.1; unfold pwq1CardMode at hc; simp [hex, CardFeas] at hc; exact hc
            let nd0 : PwqNode P.p := ⟨fun i => if i = j then 1#8 else x.raw i, 0#64⟩
            have hcons0 : PwqNodeConsistentRaw nd0 β :=
              ⟨fun i hi => by
                 dsimp only [nd0] at hi; by_cases he : i = j
                 · rw [he]; exact hz
                 · rw [ite_eq_right he] at hi; exact hcons.1 i hi,
               fun i hi => by
                 dsimp only [nd0] at hi; by_cases he : i = j
                 · rw [ite_eq_left he] at hi; exact absurd hi (by decide)
                 · rw [ite_eq_right he] at hi; exact hcons.2.1 i hi,
               fun g hg => by dsimp only [nd0] at hg; simp at hg⟩
            have hle0 := pwq_supportCount_le_k1_add_und hcons0
            have hdec : finCount (fun i : Fin P.p => nd0.raw i == 2#8) +
                finCount (fun i : Fin P.p => nd0.raw i != 1#8 && nd0.raw i != 2#8) + 1 = K := by
              rw [← hfull]
              have hrat : (finCount (fun i : Fin P.p => nd0.raw i == 2#8) : Rat) +
                  (finCount (fun i : Fin P.p => nd0.raw i != 1#8 && nd0.raw i != 2#8) : Rat) + 1 =
                  (finCount (fun i : Fin P.p => x.raw i == 2#8) : Rat) +
                  (finCount (fun i : Fin P.p => x.raw i == 0#8) : Rat) := by
                rw [finCount_cast_rat, finCount_cast_rat, finCount_cast_rat, finCount_cast_rat]
                conv => lhs; rhs; rw [(finSum_ite_eq j (1 : Rat)).symm]
                rw [← finSum_add, ← finSum_add, ← finSum_add]
                refine finSum_congr fun i => ?_
                by_cases he : i = j
                · subst he
                  have h1 : nd0.raw i = 1#8 := by dsimp only [nd0]; simp
                  rw [h1, h0]
                  have hb : ((1#8 == 2#8) = false) ∧ ((1#8 != 1#8 && 1#8 != 2#8) = false) ∧
                      ((0#8 == 2#8) = false) ∧ ((0#8 == 0#8) = true) := by decide
                  simp only [hb, ↓reduceIte, Bool.false_eq_true, Rat.add_zero, Rat.zero_add]
                · have hraw : nd0.raw i = x.raw i := by dsimp only [nd0]; simp [he]
                  rw [hraw]
                  rcases hnoMp i with ha | hb | hc
                  · rw [ha]
                    have hq : ((0#8 == 2#8) = false) ∧ ((0#8 != 1#8 && 0#8 != 2#8) = true) ∧
                        ((0#8 == 0#8) = true) := by decide
                    simp only [hq, he, ↓reduceIte, Bool.false_eq_true, Rat.add_zero]
                  · rw [hb]
                    have hq : ((1#8 == 2#8) = false) ∧ ((1#8 != 1#8 && 1#8 != 2#8) = false) ∧
                        ((1#8 == 0#8) = false) := by decide
                    simp only [hq, he, ↓reduceIte, Bool.false_eq_true, Rat.add_zero]
                  · rw [hc]
                    have hq : ((2#8 == 2#8) = true) ∧ ((2#8 != 1#8 && 2#8 != 2#8) = false) ∧
                        ((2#8 == 0#8) = false) := by decide
                    simp only [hq, he, ↓reduceIte, Bool.false_eq_true, Rat.add_zero]
              have hnat : ((finCount (fun i : Fin P.p => nd0.raw i == 2#8) +
                  finCount (fun i : Fin P.p =>
                    nd0.raw i != 1#8 && nd0.raw i != 2#8) + 1 : Nat) : Rat) =
                  ((finCount (fun i : Fin P.p => x.raw i == 2#8) +
                    finCount (fun i : Fin P.p => x.raw i == 0#8) : Nat) : Rat) := by
                simpa [Rat.natCast_add] using hrat
              exact Rat.natCast_inj.mp hnat
            rw [hcard] at hle0
            exact Nat.not_lt_of_ge hle0 (hdec ▸ Nat.lt_succ_self _)
          · simp only [h0, ↓reduceIte] at hj; exact hcons.2.1 j hj
        · intro g hg; rw [hm'] at hg; simp at hg
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · exact Or.inr (Or.inr h3)

end

#assert_std3 pwq_supportCount_ge_k1_add_mp
#assert_std3 pwq_supportCount_le_avail_std
#assert_std3 pwq_supportCount_le_avail_comp
#assert_std3 pwq_supportCount_le_k1_add_und
#assert_std3 pwq_box_infeas_minEff
#assert_std3 pwq_box_infeas_zero
#assert_std3 pwq_poolInv_branch
#assert_std3 pwq_poolInv_sos1_branch
#assert_std3 pwq_poolInv_sos1_split
#assert_std3 pwq_poolInv_sos1_singleton
#assert_std3 pwq_poolInv_infeas
#assert_std3 pwq_poolInv_collapse0
#assert_std3 pwq_poolInv_collapse1

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackHelpers
