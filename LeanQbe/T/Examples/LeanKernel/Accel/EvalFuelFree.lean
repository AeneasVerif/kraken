/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec

/-!
# Fuel-Free Kernel Trigger `evalFuelFree` (`Examples/LeanKernel/Accel/EvalFuelFree`)

Constructive `WordLoopMem`-style fuel search over `2 ^ e` + proof irrelevance:
- `findFuel` (`Acc.rec` over `fuelStepRel`, pure `Nat`/`Bool` — zero `Classical.choice`, zero
  `Quot`, zero `String`/`Array`/`ByteArray`).
- `evalFuelFree (prog inBuf scrLen : Nat) (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk)`
  returning `(rc, outBuf) : Nat × Nat`.
- Fuel monotonicity (`runSteps_mono`, `runSafeMod0_mono`, `runSafeLqb0_mono`).
- `evalFuelFree_irrel`: kernel-definitional proof irrelevance (`rfl`).
- `evalFuelFree_eq_of_runSafe`: for ANY `e` and ANY proof `h` (even classical), if
  `runSafeLqb0 prog inBuf scrLen (2 ^ e) = .ok res`, then `evalFuelFree prog inBuf scrLen h = res`.
  Note: because `fuelAcc` is an opaque `theorem` (`thmInfo`) passed to `Acc.rec`, upstream Lean 4
  `Kernel_0` reduces `runSafeLqb0` (not `evalFuelFree`) definitionally by `rfl`; kernel
  acceleration targeting literal `Kernel_accel ⊆ Kernel_0` hooks `runSafeLqb0` and composes
  propositionally with `evalFuelFree_eq_of_runSafe`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Fuel-Monotone Result Refinement & Constructive `findFuel` -/

/-- `r.Le r'`: `r'` agrees with `r` unless `r = .outOfFuel`. -/
def Res.Le {α : Type} (r r' : Res α) : Prop := r = .outOfFuel ∨ r = r'

/-- Step relation for constructive unbounded search over `e = 0, 1, 2, ...`. -/
def fuelStepRel (P : Nat → Bool) (m n : Nat) : Prop :=
  m = n + 1 ∧ P n = false

end

public section

theorem fuelAcc (P : Nat → Bool) :
    ∀ k n, P (n + k) = true → Acc (fuelStepRel P) n
  | 0, n, h => Acc.intro n fun _ hr =>
      False.elim (Bool.noConfusion (Eq.trans h.symm hr.2))
  | k + 1, n, h => Acc.intro n fun m hr =>
      fuelAcc P k m (by rw [hr.1, Nat.succ_add]; exact h)

end

@[expose] public section

/-- Recursive fuel search via `Acc.rec` (computable, 0 `Classical.choice`). -/
def findFuelAux (P : Nat → Bool) :
    (n : Nat) → Acc (fuelStepRel P) n → {m : Nat // P m = true} :=
  fun _ hacc => Acc.rec (motive := fun _ _ => {m : Nat // P m = true})
    (fun k _ ih =>
      match h : P k with
      | true => ⟨k, h⟩
      | false => ih (k + 1) ⟨rfl, h⟩) hacc

/-- Constructively find the least `n : Nat` with `P n = true` given `∃ n, P n = true`. -/
def findFuel (P : Nat → Bool) (h : ∃ n, P n = true) : {n : Nat // P n = true} :=
  findFuelAux P 0 (let ⟨n, hn⟩ := h; fuelAcc P n 0 (by rw [Nat.zero_add]; exact hn))

/-- **Fuel-Free Kernel Trigger (`evalFuelFree`)**: searches over `fuel = 2 ^ e` via `findFuel`
and returns `(rc, outBuf) : Nat × Nat`. -/
def evalFuelFree (prog inBuf scrLen : Nat)
    (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk) : Nat × Nat :=
  let res := findFuel (fun e => (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk) h
  (runSafeLqb0 prog inBuf scrLen (2 ^ res.1)).getOk res.2

end

/-! ## 2. Fuel Monotonicity & Proof-Irrelevant Outcome Determination -/

public section

theorem Res.eq_ok_getOk {α : Type} : (r : Res α) → (h : r.isOk = true) → r = .ok (r.getOk h)
  | .ok _, _ => rfl

theorem Res.Le.refl {α : Type} (r : Res α) : r.Le r := .inr rfl

theorem Res.Le.eq_ok {α : Type} {v : α} {r : Res α} (h : (Res.ok v).Le r) : r = .ok v :=
  h.elim (fun hc => nomatch hc) Eq.symm

theorem runSteps_mono (m : FlatMod0) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (st : ExecState) :
    (runSteps m f₁ st).Le (runSteps m f₂ st) := by
  induction f₁ generalizing f₂ st with
  | zero => exact .inl rfl
  | succ k ih =>
    cases f₂ with
    | zero => exact absurd hle (Nat.not_succ_le_zero k)
    | succ j =>
      simp only [runSteps]
      cases stepMod0 m st with
      | cont st' => exact ih (Nat.le_of_succ_le_succ hle) st'
      | halt rc mem' => exact .inr rfl
      | stuck => exact .inr rfl

theorem runSafeMod0_mono (m : FlatMod0) (inBuf scrLen : Nat) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) :
    (runSafeMod0 m inBuf scrLen f₁).Le (runSafeMod0 m inBuf scrLen f₂) := by
  unfold runSafeMod0
  cases initState m inBuf scrLen with
  | none => exact .inr rfl
  | some p =>
    obtain ⟨st0, inLen⟩ := p
    dsimp only
    rcases runSteps_mono m hle st0 with h0 | heq
    · rw [h0]; exact .inl rfl
    · rw [heq]; exact .inr rfl

theorem runSafeLqb0_mono (prog inBuf scrLen : Nat) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) :
    (runSafeLqb0 prog inBuf scrLen f₁).Le (runSafeLqb0 prog inBuf scrLen f₂) := by
  unfold runSafeLqb0
  cases decodeMod0 prog with
  | none => exact .inr rfl
  | some m => exact runSafeMod0_mono m inBuf scrLen hle

theorem runSafeMod0_eq_of_ok_ok {m : FlatMod0} {inBuf scrLen f₁ f₂ : Nat} {r₁ r₂ : Nat × Nat}
    (h₁ : runSafeMod0 m inBuf scrLen f₁ = .ok r₁)
    (h₂ : runSafeMod0 m inBuf scrLen f₂ = .ok r₂) : r₁ = r₂ := by
  have hle₁ := runSafeMod0_mono m inBuf scrLen (Nat.le_max_left f₁ f₂)
  have hle₂ := runSafeMod0_mono m inBuf scrLen (Nat.le_max_right f₁ f₂)
  rw [h₁] at hle₁
  rw [h₂] at hle₂
  exact Res.ok.inj (hle₁.eq_ok.symm.trans hle₂.eq_ok)

theorem runSafeLqb0_eq_of_ok_ok {prog inBuf scrLen f₁ f₂ : Nat} {r₁ r₂ : Nat × Nat}
    (h₁ : runSafeLqb0 prog inBuf scrLen f₁ = .ok r₁)
    (h₂ : runSafeLqb0 prog inBuf scrLen f₂ = .ok r₂) : r₁ = r₂ := by
  have hle₁ := runSafeLqb0_mono prog inBuf scrLen (Nat.le_max_left f₁ f₂)
  have hle₂ := runSafeLqb0_mono prog inBuf scrLen (Nat.le_max_right f₁ f₂)
  rw [h₁] at hle₁
  rw [h₂] at hle₂
  exact Res.ok.inj (hle₁.eq_ok.symm.trans hle₂.eq_ok)

/-- Kernel-definitional proof irrelevance of `evalFuelFree` (`rfl`). -/
theorem evalFuelFree_irrel (prog inBuf scrLen : Nat)
    (h₁ h₂ : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk) :
    evalFuelFree prog inBuf scrLen h₁ = evalFuelFree prog inBuf scrLen h₂ :=
  rfl

/-- Every `evalFuelFree` call witnesses a concrete `2 ^ e` run returning its exact result. -/
theorem evalFuelFree_ok_witness (prog inBuf scrLen : Nat)
    (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk) :
    ∃ e, runSafeLqb0 prog inBuf scrLen (2 ^ e) = .ok (evalFuelFree prog inBuf scrLen h) := by
  unfold evalFuelFree
  exact ⟨(findFuel (fun e => (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk) h).1,
         Res.eq_ok_getOk _ _⟩

/-- **Proof-Irrelevant Trigger Soundness (`evalFuelFree_eq_of_runSafe`)**:
for ANY exponent `e` and ANY proof `h` (constructive or classical), if
`runSafeLqb0 prog inBuf scrLen (2 ^ e) = .ok res`, then `evalFuelFree prog inBuf scrLen h = res`. -/
theorem evalFuelFree_eq_of_runSafe {prog inBuf scrLen e : Nat} {res : Nat × Nat}
    (hRun : runSafeLqb0 prog inBuf scrLen (2 ^ e) = .ok res)
    (h : ∃ e', (runSafeLqb0 prog inBuf scrLen (2 ^ e')).isOk) :
    evalFuelFree prog inBuf scrLen h = res := by
  obtain ⟨e', hRun'⟩ := evalFuelFree_ok_witness prog inBuf scrLen h
  exact runSafeLqb0_eq_of_ok_ok hRun' hRun

/-- Step characterization of `findFuelAux` when `P k = true`. -/
theorem findFuelAux_eq_of_true (P : Nat → Bool) (k : Nat) (hacc : Acc (fuelStepRel P) k)
    (ht : P k = true) : (findFuelAux P k hacc).1 = k := by
  cases hacc with
  | intro _ _ =>
    change (match h : P k with | true => (⟨k, h⟩ : {m // P m = true}) | false => _).1 = k
    split
    · rfl
    · rename_i hf; rw [ht] at hf; exact Bool.noConfusion hf

/-- Step characterization of `findFuelAux` when `P k = false`. -/
theorem findFuelAux_eq_of_false (P : Nat → Bool) (k : Nat) (hacc : Acc (fuelStepRel P) k)
    (hf : P k = false) :
    (findFuelAux P k hacc).1 =
      (findFuelAux P (k + 1) (match hacc with | Acc.intro _ inv => inv (k + 1) ⟨rfl, hf⟩)).1 := by
  cases hacc with
  | intro _ inv =>
    change (match h : P k with
      | true => (⟨k, h⟩ : {m // P m = true})
      | false => findFuelAux P (k + 1) (inv (k + 1) ⟨rfl, h⟩)).1 = _
    split
    · rename_i ht; rw [hf] at ht; exact Bool.noConfusion ht
    · rfl

end

end LeanQbe.T.Examples.LeanKernel.Accel
