/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Reference Model for `Kissat-MAB` UCB1 Bandit (`Vibesat.Mab.Ref`)

Pure functional specifications and algebraic correctness theorems (`<= std3`, `0` sorry) for:
- `ilog2Ref`: exact floor `log2(x)` (`2 ^ r ≤ x < 2 ^ (r + 1)` for `x ≥ 1`).
- `isqrtRef`: exact floor `⌊√x⌋` (`r ^ 2 ≤ x < (r + 1) ^ 2`).
- `mabEpochRewardRef`: Kissat-MAB reward `R = (bumped << 16) / (confls * (ilog2(confls+2)+1))`.
- `ucb1ScoreRef` / `ucb1SelectRef`: UCB1 multi-armed bandit selector proving:
  1. Unpulled-arm exploration (`∃ i, pulls[i] = 0 → pulls[selected] = 0`).
  2. Valid arm index (`0 < n_arms → selected < n_arms`).
  3. Exact UCB1 score optimality (`∀ i < n_arms, score(i) ≤ score(selected)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Mab.Ref

@[expose] public section

/-- Exact floor base-2 logarithm on `Nat` (`0` for `x ≤ 1`). -/
def ilog2Ref : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + ilog2Ref ((n + 2) / 2)

/-- Exact floor integer square root via `Nat.sqrt`. -/
def isqrtRef (x : Nat) : Nat := Nat.sqrt x

/-- Cap constant `2^56 - 1` preventing 64-bit arithmetic overflow in MAB scaling. -/
def mabCap56 : Nat := 0x00FFFFFFFFFFFFFF

/-- Cap constant `2^48 - 1` preventing left-shift overflow in Q16 reward scaling. -/
def mabCap48 : Nat := 0x0000FFFFFFFFFFFF

/-- Pure Kissat-MAB Q16 epoch reward model. -/
def mabEpochRewardRef (bumped confls : Nat) : Nat :=
  if confls == 0 then 0
  else
    let c := min confls mabCap56
    let lg := ilog2Ref (c + 2) + 1
    let denom := c * lg
    if denom == 0 then 0
    else
      let b := min bumped mabCap48
      (b * 65536) / denom

/-- Pure UCB1 fixed-point score for a pulled arm (`p > 0`). -/
def ucb1ArmScoreRef (reward pulls total cQ16 : Nat) : Nat :=
  let tCap := min total mabCap56
  let logT := ilog2Ref (tCap + 1) + 1
  let mean := reward / pulls
  let sq := isqrtRef ((logT * 1048576) / pulls)
  let expl := if cQ16 > 0xFFFFFFFF then 0 else (cQ16 * sq) / 1024
  min (2 ^ 64 - 1) (mean + expl)

/-- Index of the first arm with `pulls[i] == 0`, if any. -/
def firstUnpulledAux (pulls : List Nat) (n idx : Nat) : Option Nat :=
  if idx < n then
    if pulls[idx]?.getD 0 == 0 then some idx
    else firstUnpulledAux pulls n (idx + 1)
  else none
termination_by n - idx

/-- Argmax scan over UCB1 arm scores on `[idx .. n)`. -/
def ucb1ArgmaxAux (rewards pulls : List Nat) (n total cQ16 idx bestArm bestVal : Nat) : Nat :=
  if idx < n then
    let sc := ucb1ArmScoreRef (rewards[idx]?.getD 0) (pulls[idx]?.getD 0) total cQ16
    let (ba, bv) := if idx == 0 || sc > bestVal then (idx, sc) else (bestArm, bestVal)
    ucb1ArgmaxAux rewards pulls n total cQ16 (idx + 1) ba bv
  else bestArm
termination_by n - idx

/-- Pure reference UCB1 multi-armed bandit arm selector. -/
def ucb1SelectRef (rewards pulls : List Nat) (nArms total cQ16 : Nat) : Nat :=
  if nArms == 0 then 0
  else
    match firstUnpulledAux pulls nArms 0 with
    | some i => i
    | none => ucb1ArgmaxAux rewards pulls nArms total cQ16 0 0 0

end

/-! ## Pure Mathematical Theorems (`<= std3`) -/

public theorem ilog2Ref_zero : ilog2Ref 0 = 0 := by simp [ilog2Ref]
public theorem ilog2Ref_one : ilog2Ref 1 = 0 := by simp [ilog2Ref]

public theorem ilog2Ref_step {x : Nat} (hx : 1 < x) :
    ilog2Ref x = 1 + ilog2Ref (x / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 2 := ⟨x - 2, by omega⟩
  rw [ilog2Ref]

public theorem ilog2Ref_bounds {x : Nat} (hx : 1 ≤ x) :
    2 ^ ilog2Ref x ≤ x ∧ x < 2 ^ (ilog2Ref x + 1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h1 : x = 1
    · subst h1; simp [ilog2Ref_one]
    · have hgt : 1 < x := by omega
      rw [ilog2Ref_step hgt]
      have hhalf_ge : 1 ≤ x / 2 := by omega
      have hhalf_lt : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hl, hu⟩ := ih (x / 2) hhalf_lt hhalf_ge
      constructor
      · have : 2 ^ (1 + ilog2Ref (x / 2)) = 2 * 2 ^ ilog2Ref (x / 2) := by
          rw [Nat.pow_add, Nat.pow_one]
        omega
      · have : 2 ^ (1 + ilog2Ref (x / 2) + 1) = 2 * 2 ^ (ilog2Ref (x / 2) + 1) := by
          rw [show 1 + ilog2Ref (x / 2) + 1 = 1 + (ilog2Ref (x / 2) + 1) by omega,
              Nat.pow_add, Nat.pow_one]
        omega

public theorem ilog2Ref_le_63 {x : Nat} (hx : x < 2 ^ 64) : ilog2Ref x ≤ 63 := by
  by_cases h0 : x = 0
  · subst h0; simp [ilog2Ref_zero]
  · have ⟨hl, _⟩ := ilog2Ref_bounds (x := x) (by omega)
    match Nat.lt_or_ge (ilog2Ref x) 64 with
    | .inl hlt => omega
    | .inr hge =>
      have hpow : 2 ^ 64 ≤ 2 ^ ilog2Ref x := Nat.pow_le_pow_right (by decide) hge
      omega

public theorem isqrtRef_bounds (x : Nat) :
    isqrtRef x * isqrtRef x ≤ x ∧ x < (isqrtRef x + 1) * (isqrtRef x + 1) :=
  ⟨Nat.sqrt_le x, Nat.lt_succ_sqrt x⟩

public theorem isqrtRef_unique {x r : Nat}
    (hl : r * r ≤ x) (hu : x < (r + 1) * (r + 1)) : r = isqrtRef x := by
  have ⟨hl', hu'⟩ := isqrtRef_bounds x
  rcases Nat.lt_trichotomy r (isqrtRef x) with hlt | heq | hgt
  · have hle : r + 1 ≤ isqrtRef x := hlt
    have hm : (r + 1) * (r + 1) ≤ isqrtRef x * isqrtRef x := Nat.mul_le_mul hle hle
    omega
  · exact heq
  · have hle : isqrtRef x + 1 ≤ r := hgt
    have hm : (isqrtRef x + 1) * (isqrtRef x + 1) ≤ r * r := Nat.mul_le_mul hle hle
    omega

private theorem firstUnpulledAux_some {pulls : List Nat} {n idx i : Nat}
    (h : firstUnpulledAux pulls n idx = some i) :
    idx ≤ i ∧ i < n ∧ pulls[i]?.getD 0 = 0 ∧
      ∀ j, idx ≤ j → j < i → pulls[j]?.getD 0 ≠ 0 := by
  unfold firstUnpulledAux at h
  split at h
  · rename_i hlt
    split at h
    · rename_i hz
      injection h with hi
      subst hi
      refine ⟨Nat.le_refl _, hlt, by simpa using hz, fun j h1 h2 => by omega⟩
    · rename_i hnz
      have ih := firstUnpulledAux_some h
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun j h1 h2 => ?_⟩
      by_cases hjeq : j = idx
      · subst hjeq; simpa using hnz
      · exact ih.2.2.2 j (by omega) h2
  · cases h
termination_by n - idx

private theorem firstUnpulledAux_none {pulls : List Nat} {n idx : Nat}
    (h : firstUnpulledAux pulls n idx = none) :
    ∀ j, idx ≤ j → j < n → pulls[j]?.getD 0 ≠ 0 := by
  unfold firstUnpulledAux at h
  split at h
  · rename_i hlt
    split at h
    · cases h
    · rename_i hnz
      have ih := firstUnpulledAux_none h
      intro j h1 h2
      by_cases hjeq : j = idx
      · subst hjeq; simpa using hnz
      · exact ih j (by omega) h2
  · intro j h1 h2; omega
termination_by n - idx

private theorem ucb1ArgmaxAux_props {rewards pulls : List Nat}
    {n total cQ16 idx bestArm bestVal : Nat}
    (hinit : idx = 0 ∨ (bestArm < n ∧
      bestVal = ucb1ArmScoreRef (rewards[bestArm]?.getD 0) (pulls[bestArm]?.getD 0) total cQ16 ∧
      ∀ j < idx, ucb1ArmScoreRef (rewards[j]?.getD 0) (pulls[j]?.getD 0) total cQ16 ≤ bestVal))
    (hn : 0 < n) (hle : idx ≤ n) :
    let r := ucb1ArgmaxAux rewards pulls n total cQ16 idx bestArm bestVal
    r < n ∧ ∀ j < n, ucb1ArmScoreRef (rewards[j]?.getD 0) (pulls[j]?.getD 0) total cQ16 ≤
      ucb1ArmScoreRef (rewards[r]?.getD 0) (pulls[r]?.getD 0) total cQ16 := by
  unfold ucb1ArgmaxAux
  split
  · rename_i hlt
    dsimp only
    let sc := ucb1ArmScoreRef (rewards[idx]?.getD 0) (pulls[idx]?.getD 0) total cQ16
    by_cases hcond : (idx == 0 || sc > bestVal) = true
    · simp only [sc, hcond, ↓reduceIte]
      apply ucb1ArgmaxAux_props
      · right
        refine ⟨hlt, rfl, fun j hj => ?_⟩
        by_cases hjeq : j = idx
        · subst hjeq; exact Nat.le_refl _
        · rcases hinit with h0 | ⟨_, _, hall⟩
          · omega
          · have hjlt : j < idx := by omega
            have hle' := hall j hjlt
            have hgt : sc > bestVal := by
              simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rcases hcond with h0 | hgt
              · omega
              · exact hgt
            exact Nat.le_trans hle' (Nat.le_of_lt hgt)
      · exact hn
      · omega
    · simp only [sc, hcond, Bool.false_eq_true, ↓reduceIte]
      have hidx_ne : idx ≠ 0 := by
        intro h0; simp [h0] at hcond
      have hsc_le : sc ≤ bestVal := by
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          decide_eq_false_iff_not, Nat.not_lt] at hcond
        exact hcond.2
      rcases hinit with h0 | ⟨hba, hbv, hall⟩
      · exact absurd h0 hidx_ne
      · apply ucb1ArgmaxAux_props
        · right
          refine ⟨hba, hbv, fun j hj => ?_⟩
          by_cases hjeq : j = idx
          · subst hjeq; exact hsc_le
          · exact hall j (by omega)
        · exact hn
        · omega
  · rename_i hge
    have heq : idx = n := by omega
    subst heq
    rcases hinit with h0 | ⟨hba, hbv, hall⟩
    · omega
    · exact ⟨hba, fun j hj => hbv ▸ hall j hj⟩
termination_by n - idx

/-- `ucb1SelectRef` always returns a valid arm index `< nArms` whenever `0 < nArms`. -/
public theorem ucb1SelectRef_lt {rewards pulls : List Nat} {nArms total cQ16 : Nat}
    (hn : 0 < nArms) :
    ucb1SelectRef rewards pulls nArms total cQ16 < nArms := by
  unfold ucb1SelectRef
  have hne : (nArms == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases h : firstUnpulledAux pulls nArms 0 with
  | some i => exact (firstUnpulledAux_some h).2.1
  | none => exact (ucb1ArgmaxAux_props (Or.inl rfl) hn (Nat.zero_le _)).1

/-- Whenever any arm is unpulled (`pulls[i] = 0`), `ucb1SelectRef` picks the first unpulled arm. -/
public theorem ucb1SelectRef_unpulled {rewards pulls : List Nat} {nArms total cQ16 : Nat}
    (hex : ∃ i < nArms, pulls[i]?.getD 0 = 0) :
    let r := ucb1SelectRef rewards pulls nArms total cQ16
    r < nArms ∧ pulls[r]?.getD 0 = 0 := by
  obtain ⟨i0, hi0, hzi0⟩ := hex
  have hn : 0 < nArms := by omega
  unfold ucb1SelectRef
  have hne : (nArms == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases h : firstUnpulledAux pulls nArms 0 with
  | some i =>
    have hs := firstUnpulledAux_some h
    exact ⟨hs.2.1, hs.2.2.1⟩
  | none =>
    exact absurd hzi0 (firstUnpulledAux_none h i0 (Nat.zero_le _) hi0)

/-- When every arm has been pulled (`pulls[i] > 0`), `ucb1SelectRef` maximizes `ucb1ArmScoreRef`. -/
public theorem ucb1SelectRef_opt {rewards pulls : List Nat} {nArms total cQ16 : Nat}
    (hn : 0 < nArms) (hall : ∀ i < nArms, pulls[i]?.getD 0 ≠ 0) :
    let r := ucb1SelectRef rewards pulls nArms total cQ16
    r < nArms ∧ ∀ j < nArms,
      ucb1ArmScoreRef (rewards[j]?.getD 0) (pulls[j]?.getD 0) total cQ16 ≤
        ucb1ArmScoreRef (rewards[r]?.getD 0) (pulls[r]?.getD 0) total cQ16 := by
  unfold ucb1SelectRef
  have hne : (nArms == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases h : firstUnpulledAux pulls nArms 0 with
  | some i =>
    have hs := firstUnpulledAux_some h
    exact absurd hs.2.2.1 (hall i hs.2.1)
  | none =>
    exact ucb1ArgmaxAux_props (Or.inl rfl) hn (Nat.zero_le _)

end LeanQbe.T.Examples.Vibesat.Mab.Ref
