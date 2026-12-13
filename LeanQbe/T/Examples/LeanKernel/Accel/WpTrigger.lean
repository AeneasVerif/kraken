/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Det
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Proof-Gated `Wp` Kernel Triggers (`Examples/LeanKernel/Accel/WpTrigger`)

Defines the two `Wp`-requiring kernel trigger entrypoints that allow downstream verified
interpreters / JIT backends (`SoundInterp`) to execute with **zero runtime fuel checks** while
retaining exact propositional equality with both `runSafeLqb0 ... fuel` and `evalFuelFree`:

1. `CallSafeWithin prog inBuf scrLen fuel : Prop`
   (`(runSafeLqb0 prog inBuf scrLen fuel).isOk = true`).
2. `runSafeLqb0Wp (prog inBuf scrLen fuel : Nat) (_h : CallSafeWithin prog inBuf scrLen fuel)` —
   5-argument `Kernel_0`-reducible trigger whose safety/termination proof witnesses termination
   within `fuel`.
3. `evalWpLqb0 (prog inBuf scrLen : Nat) (h : CallSafe prog inBuf scrLen)` — 4-argument fuel-free
   trigger backed by `evalFuelFree` and `callSafe_iff_exists_pow2_ok`.
4. Exact definitional proof irrelevance (`rfl`), `SoundInterp` fuel-free agreement
   (`runSafeLqb0Wp_eq_ok_of_soundInterp`, `evalWpLqb0_eq_soundInterp`), and pairwise determinism
   across arbitrary `SoundInterp`s (`evalWpLqb0_det_between`), all `<= std3` with zero ISA imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-- Termination & safety witness for `runSafeLqb0` within an explicit fuel budget `fuel`. -/
def CallSafeWithin (prog inBuf scrLen fuel : Nat) : Prop :=
  (runSafeLqb0 prog inBuf scrLen fuel).isOk = true

/-- 5-argument `Wp`-gated trigger returning `runSafeLqb0 prog inBuf scrLen fuel`.
Because the proof argument `h : CallSafeWithin prog inBuf scrLen fuel` certifies termination
within `fuel`, any fuel-free `SoundInterp` agrees identically with `.ok (I.run ...)`! -/
def runSafeLqb0Wp (prog inBuf scrLen fuel : Nat)
    (_h : CallSafeWithin prog inBuf scrLen fuel) : Res (Nat × Nat) :=
  runSafeLqb0 prog inBuf scrLen fuel

/-- 4-argument fuel-free `Wp`-gated trigger backed directly by `evalFuelFree` and `CallSafe`. -/
def evalWpLqb0 (prog inBuf scrLen : Nat)
    (h : CallSafe prog inBuf scrLen) : Nat × Nat :=
  evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp h)

end

public section

/-- Any `CallSafeWithin` witness implies fuel-free `CallSafe`. -/
theorem callSafeWithin_to_callSafe {prog inBuf scrLen fuel : Nat}
    (h : CallSafeWithin prog inBuf scrLen fuel) : CallSafe prog inBuf scrLen :=
  (runSafeLqb0_complete (Res.eq_ok_getOk _ h)).toSafe

/-- Kernel-definitional proof irrelevance of `runSafeLqb0Wp` (`rfl`). -/
theorem runSafeLqb0Wp_irrel (prog inBuf scrLen fuel : Nat)
    (h₁ h₂ : CallSafeWithin prog inBuf scrLen fuel) :
    runSafeLqb0Wp prog inBuf scrLen fuel h₁ = runSafeLqb0Wp prog inBuf scrLen fuel h₂ :=
  rfl

/-- Kernel-definitional proof irrelevance of `evalWpLqb0` (`rfl`). -/
theorem evalWpLqb0_irrel (prog inBuf scrLen : Nat)
    (h₁ h₂ : CallSafe prog inBuf scrLen) :
    evalWpLqb0 prog inBuf scrLen h₁ = evalWpLqb0 prog inBuf scrLen h₂ :=
  rfl

/-- Fuel-free `SoundInterp` exact agreement with `runSafeLqb0Wp`: zero fuel checks needed in `I`,
yet exact equality `runSafeLqb0Wp prog inBuf scrLen fuel hf = .ok (I.run ...)` holds! -/
theorem runSafeLqb0Wp_eq_ok_of_soundInterp (I : SoundInterp) {prog inBuf scrLen fuel : Nat}
    (hf : CallSafeWithin prog inBuf scrLen fuel) (hdom : I.Dom prog inBuf scrLen) :
    runSafeLqb0Wp prog inBuf scrLen fuel hf =
      .ok (I.run prog inBuf scrLen (callSafeWithin_to_callSafe hf) hdom) := by
  have hrun : runSafeLqb0 prog inBuf scrLen fuel =
      .ok ((runSafeLqb0 prog inBuf scrLen fuel).getOk hf) :=
    Res.eq_ok_getOk _ hf
  have heq : (runSafeLqb0 prog inBuf scrLen fuel).getOk hf =
      I.run prog inBuf scrLen (callSafeWithin_to_callSafe hf) hdom :=
    refRun_ok_eq_soundInterp I hrun (callSafeWithin_to_callSafe hf) hdom
  unfold runSafeLqb0Wp
  rw [hrun, heq]

/-- Any fuel-free `SoundInterp` agrees identically with `evalWpLqb0`. -/
theorem evalWpLqb0_eq_soundInterp (I : SoundInterp) {prog inBuf scrLen : Nat}
    (hs : CallSafe prog inBuf scrLen) (hdom : I.Dom prog inBuf scrLen) :
    evalWpLqb0 prog inBuf scrLen hs = I.run prog inBuf scrLen hs hdom :=
  refInterp_eq_soundInterp I prog inBuf scrLen hs hdom

/-- Any two `SoundInterp`s `I₁, I₂` agree identically with `evalWpLqb0` and with each other. -/
theorem evalWpLqb0_det_between (I₁ I₂ : SoundInterp) {prog inBuf scrLen : Nat}
    (hs : CallSafe prog inBuf scrLen)
    (hd₁ : I₁.Dom prog inBuf scrLen) (hd₂ : I₂.Dom prog inBuf scrLen) :
    evalWpLqb0 prog inBuf scrLen hs = I₁.run prog inBuf scrLen hs hd₁ ∧
    evalWpLqb0 prog inBuf scrLen hs = I₂.run prog inBuf scrLen hs hd₂ ∧
    I₁.run prog inBuf scrLen hs hd₁ = I₂.run prog inBuf scrLen hs hd₂ := by
  have h₁ := evalWpLqb0_eq_soundInterp I₁ hs hd₁
  have h₂ := evalWpLqb0_eq_soundInterp I₂ hs hd₂
  exact ⟨h₁, h₂, h₁.symm.trans h₂⟩

/-- Direct bridge between the 5-arg `runSafeLqb0Wp` trigger and the 4-arg `evalWpLqb0` trigger. -/
theorem runSafeLqb0Wp_eq_ok_evalWpLqb0 {prog inBuf scrLen fuel : Nat}
    (hf : CallSafeWithin prog inBuf scrLen fuel) :
    runSafeLqb0Wp prog inBuf scrLen fuel hf =
      .ok (evalWpLqb0 prog inBuf scrLen (callSafeWithin_to_callSafe hf)) :=
  runSafeLqb0Wp_eq_ok_of_soundInterp refInterp hf trivial

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 callSafeWithin_to_callSafe
#assert_std3 runSafeLqb0Wp_irrel
#assert_std3 evalWpLqb0_irrel
#assert_std3 runSafeLqb0Wp_eq_ok_of_soundInterp
#assert_std3 evalWpLqb0_eq_soundInterp
#assert_std3 evalWpLqb0_det_between
#assert_std3 runSafeLqb0Wp_eq_ok_evalWpLqb0

end LeanQbe.T.Examples.LeanKernel.Accel
