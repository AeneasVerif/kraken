/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree

/-!
# Weakest-Precondition Semantics (`Lqb0.Wp`) & Singleton Determinism (`Accel/Det`)

`WordLoopMem`-pattern WP semantics & sound-interpreter determinism for `LQB0` so downstream
`S1`, `CoreVM` (Milestone 1), and Option J-A JIT (Milestone 2) plug in directly with zero
lockstep bisimulation boilerplate:

1. **Weakest-Precondition Semantics**:
   - `Lqb0.Wp` (`ExecWp`): inductive weakest precondition over `stepMod0`.
   - `ModCallSpec` (on decoded `FlatMod0`), `CallSpec` (on `SizedBytes` `Nat`
     `(prog, inBuf, scrLen)`), and `CallSafe`.
   - Exact equivalence between `CallSpec` / `CallSafe` and `runSafeLqb0` / `evalFuelFree`
     (`runSafeLqb0_total`, `runSafeLqb0_sound`, `runSafeLqb0_complete`,
      `callSafe_iff_exists_pow2_ok`, `evalFuelFree_sound`).
2. **Sound-Interpreter Interfaces & Singleton Determinism**:
   - `SoundInterp` (fuel-free) and `SoundFuelInterp` (fuel-indexed).
   - `soundOutcome_det`, `soundInterp_eq_singleton`, `soundInterp_det`,
     `soundInterp_det_subsingleton`, `soundFuelInterp_det`.
   - Packaged reference interpreters `refFuelInterp` and `refInterp`, with
     `refInterp_eq_soundInterp`, `refRun_ok_eq_soundInterp`, and `evalFuelFree_eq_soundOutcome`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Weakest-Precondition Semantics (`Lqb0.Wp`, `ModCallSpec`, `CallSpec`) -/

/-- Inductive weakest-precondition semantics for `LQB0` execution (`Lqb0.Wp`). -/
inductive Lqb0.Wp (m : FlatMod0) : ExecState → (Nat × List Nat → Prop) → Prop
  | halt {st : ExecState} {rc : Nat} {mem' : List Nat} {Q : Nat × List Nat → Prop} :
      stepMod0 m st = .halt rc mem' →
      Q (rc, mem') →
      Lqb0.Wp m st Q
  | step {st st' : ExecState} {Q : Nat × List Nat → Prop} :
      stepMod0 m st = .cont st' →
      Lqb0.Wp m st' Q →
      Lqb0.Wp m st Q

/-- Decoded-module call specification over `(inBuf, scrLen)` returning `(rc, outBuf)`. -/
def ModCallSpec (m : FlatMod0) (inBuf scrLen : Nat) (Q : Nat × Nat → Prop) : Prop :=
  ∃ st0 inLen,
    initState m inBuf scrLen = some (st0, inLen) ∧
    Lqb0.Wp m st0 (fun res =>
      Q (res.1, encodeBytesNat ((res.2.drop inLen).take m.outLen)))

/-- Top-level `SizedBytes` `Nat` call specification (`CallSpec`). -/
def CallSpec (prog inBuf scrLen : Nat) (Q : Nat × Nat → Prop) : Prop :=
  ∃ m, decodeMod0 prog = some m ∧ ModCallSpec m inBuf scrLen Q

/-- Safety & termination witness for an `LQB0` call (independent of any specific `Q`). -/
def CallSafe (prog inBuf scrLen : Nat) : Prop :=
  CallSpec prog inBuf scrLen (fun _ => True)

/-! ## 2. Sound-Interpreter Interfaces (`SoundInterp`, `SoundFuelInterp`) -/

/-- A fuel-free sound interpreter for `LQB0` over a supported domain `Dom` (e.g. `evalFuelFree`,
`CoreVM`, or `Option J-A JIT`). Receives only `(prog, inBuf, scrLen, hsafe, hdom)` — never `Q`. -/
structure SoundInterp where
  Dom : Nat → Nat → Nat → Prop := fun _ _ _ => True
  run : (prog inBuf scrLen : Nat) →
        CallSafe prog inBuf scrLen →
        Dom prog inBuf scrLen →
        Nat × Nat
  sound : ∀ (prog inBuf scrLen : Nat)
            (hsafe : CallSafe prog inBuf scrLen)
            (hdom : Dom prog inBuf scrLen)
            (Q : Nat × Nat → Prop),
            CallSpec prog inBuf scrLen Q →
            Q (run prog inBuf scrLen hsafe hdom)

/-- A proof-free fuel-indexed sound interpreter for `LQB0` over a supported domain `Dom`.
`reflect` is unconditional (independent of `CallSafe` / `Dom`), so no backend can fabricate
`.ok` on trapping, OOB, malformed, or diverging calls. -/
structure SoundFuelInterp where
  Dom : Nat → Nat → Nat → Prop := fun _ _ _ => True
  run : Nat → Nat → Nat → Nat → Res (Nat × Nat)
  reflect : ∀ (prog inBuf scrLen fuel : Nat) (out : Nat × Nat),
              run prog inBuf scrLen fuel = .ok out →
              CallSpec prog inBuf scrLen (Eq out)
  total : ∀ (prog inBuf scrLen : Nat),
            CallSafe prog inBuf scrLen →
            Dom prog inBuf scrLen →
            ∃ fuel0, ∀ fuel, fuel0 ≤ fuel → (run prog inBuf scrLen fuel).isOk = true

end

/-! ## 3. WP Monotonicity, Soundness, Completeness, & `evalFuelFree` Bridge -/

public section

theorem Lqb0.Wp.mono {m : FlatMod0} {st : ExecState} {Q₁ Q₂ : Nat × List Nat → Prop}
    (himp : ∀ r, Q₁ r → Q₂ r) (hw : Lqb0.Wp m st Q₁) : Lqb0.Wp m st Q₂ := by
  induction hw with
  | halt hstep hq => exact .halt hstep (himp _ hq)
  | step hstep _ ih => exact .step hstep (ih himp)

theorem ModCallSpec.mono {m : FlatMod0} {inBuf scrLen : Nat} {Q₁ Q₂ : Nat × Nat → Prop}
    (himp : ∀ r, Q₁ r → Q₂ r) (h : ModCallSpec m inBuf scrLen Q₁) :
    ModCallSpec m inBuf scrLen Q₂ := by
  obtain ⟨st0, inLen, hinit, hwp⟩ := h
  exact ⟨st0, inLen, hinit, hwp.mono (fun _ hq => himp _ hq)⟩

theorem CallSpec.mono {prog inBuf scrLen : Nat} {Q₁ Q₂ : Nat × Nat → Prop}
    (himp : ∀ r, Q₁ r → Q₂ r) (h : CallSpec prog inBuf scrLen Q₁) :
    CallSpec prog inBuf scrLen Q₂ := by
  obtain ⟨m, hdec, hm⟩ := h
  exact ⟨m, hdec, hm.mono himp⟩

theorem CallSpec.toSafe {prog inBuf scrLen : Nat} {Q : Nat × Nat → Prop}
    (h : CallSpec prog inBuf scrLen Q) : CallSafe prog inBuf scrLen :=
  h.mono (fun _ _ => trivial)

theorem CallSafe.ofSingleton {prog inBuf scrLen : Nat}
    (h : ∃ y, CallSpec prog inBuf scrLen (Eq y)) : CallSafe prog inBuf scrLen :=
  let ⟨_, hy⟩ := h; hy.toSafe

/-- Total correctness of `runSteps` with respect to `Lqb0.Wp`. -/
theorem runSteps_total {m : FlatMod0} {st : ExecState} {Q : Nat × List Nat → Prop}
    (hw : Lqb0.Wp m st Q) :
    ∃ out, Q out ∧ ∃ fuel0, ∀ fuel, fuel0 ≤ fuel → runSteps m fuel st = .ok out := by
  induction hw with
  | halt hstep hq =>
    refine ⟨(_, _), hq, 1, fun fuel hfuel => ?_⟩
    cases fuel with
    | zero => omega
    | succ k => simp [runSteps, hstep]
  | step hstep _ ih =>
    obtain ⟨out, hq, fuel0, hok⟩ := ih
    refine ⟨out, hq, fuel0 + 1, fun fuel hfuel => ?_⟩
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [runSteps, hstep]
      exact hok k (Nat.le_of_succ_le_succ hfuel)

/-- Completeness of `Lqb0.Wp`: every terminating `runSteps` run satisfies singleton `Lqb0.Wp`. -/
theorem runSteps_complete {m : FlatMod0} {fuel : Nat} {st : ExecState} {out : Nat × List Nat}
    (hrun : runSteps m fuel st = .ok out) : Lqb0.Wp m st (Eq out) := by
  induction fuel generalizing st with
  | zero => simp [runSteps] at hrun
  | succ k ih =>
    simp only [runSteps] at hrun
    cases hstep : stepMod0 m st with
    | cont st' =>
      rw [hstep] at hrun
      exact .step hstep (ih hrun)
    | halt rc mem' =>
      rw [hstep] at hrun
      cases hrun
      exact .halt hstep rfl
    | stuck =>
      rw [hstep] at hrun
      cases hrun

/-- Soundness of `runSteps` with respect to `Lqb0.Wp`. -/
theorem runSteps_sound {m : FlatMod0} {st : ExecState} {Q : Nat × List Nat → Prop}
    (hw : Lqb0.Wp m st Q) {fuel : Nat} {out : Nat × List Nat}
    (hrun : runSteps m fuel st = .ok out) : Q out := by
  obtain ⟨out', hq, fuel0, hok⟩ := runSteps_total hw
  have hle := runSteps_mono m (Nat.le_max_left fuel fuel0) st
  rw [hrun] at hle
  have heq := hle.eq_ok.symm.trans (hok (max fuel fuel0) (Nat.le_max_right fuel fuel0))
  cases Res.ok.inj heq
  exact hq

theorem runSafeMod0_total {m : FlatMod0} {inBuf scrLen : Nat} {Q : Nat × Nat → Prop}
    (hspec : ModCallSpec m inBuf scrLen Q) :
    ∃ out, Q out ∧ ∃ fuel0, ∀ fuel, fuel0 ≤ fuel →
      runSafeMod0 m inBuf scrLen fuel = .ok out := by
  obtain ⟨st0, inLen, hinit, hwp⟩ := hspec
  obtain ⟨⟨rc, mem'⟩, hq, fuel0, hok⟩ := runSteps_total hwp
  refine ⟨(rc, encodeBytesNat ((mem'.drop inLen).take m.outLen)), hq, fuel0, fun fuel hf => ?_⟩
  unfold runSafeMod0
  rw [hinit]
  dsimp only
  rw [hok fuel hf]

theorem runSafeMod0_complete {m : FlatMod0} {inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hrun : runSafeMod0 m inBuf scrLen fuel = .ok out) :
    ModCallSpec m inBuf scrLen (Eq out) := by
  unfold runSafeMod0 at hrun
  cases hinit : initState m inBuf scrLen with
  | none => rw [hinit] at hrun; cases hrun
  | some p =>
    obtain ⟨st0, inLen⟩ := p
    rw [hinit] at hrun
    dsimp only at hrun
    cases hst : runSteps m fuel st0 with
    | ok res =>
      rw [hst] at hrun
      cases hrun
      refine ⟨st0, inLen, hinit, (runSteps_complete hst).mono ?_⟩
      rintro ⟨rc, mem'⟩ heq
      cases heq
      rfl
    | stuck => rw [hst] at hrun; cases hrun
    | outOfFuel => rw [hst] at hrun; cases hrun

theorem runSafeLqb0_total {prog inBuf scrLen : Nat} {Q : Nat × Nat → Prop}
    (hspec : CallSpec prog inBuf scrLen Q) :
    ∃ out, Q out ∧ ∃ fuel0, ∀ fuel, fuel0 ≤ fuel →
      runSafeLqb0 prog inBuf scrLen fuel = .ok out := by
  obtain ⟨m, hdec, hm⟩ := hspec
  obtain ⟨out, hq, fuel0, hok⟩ := runSafeMod0_total hm
  refine ⟨out, hq, fuel0, fun fuel hf => ?_⟩
  unfold runSafeLqb0
  rw [hdec]
  exact hok fuel hf

theorem runSafeLqb0_sound {prog inBuf scrLen : Nat} {Q : Nat × Nat → Prop}
    (hspec : CallSpec prog inBuf scrLen Q) {fuel : Nat} {out : Nat × Nat}
    (hrun : runSafeLqb0 prog inBuf scrLen fuel = .ok out) : Q out := by
  obtain ⟨out', hq, fuel0, hok⟩ := runSafeLqb0_total hspec
  have heq := runSafeLqb0_eq_of_ok_ok hrun (hok fuel0 (Nat.le_refl fuel0))
  cases heq
  exact hq

theorem runSafeLqb0_complete {prog inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hrun : runSafeLqb0 prog inBuf scrLen fuel = .ok out) :
    CallSpec prog inBuf scrLen (Eq out) := by
  unfold runSafeLqb0 at hrun
  cases hdec : decodeMod0 prog with
  | none => rw [hdec] at hrun; cases hrun
  | some m =>
    rw [hdec] at hrun
    exact ⟨m, hdec, runSafeMod0_complete hrun⟩

theorem runSafeLqb0_ne_stuck {prog inBuf scrLen : Nat}
    (hsafe : CallSafe prog inBuf scrLen) (fuel : Nat) :
    runSafeLqb0 prog inBuf scrLen fuel ≠ .stuck := by
  intro hstuck
  obtain ⟨_, _, fuel0, hok⟩ := runSafeLqb0_total hsafe
  have hle := runSafeLqb0_mono prog inBuf scrLen (Nat.le_max_left fuel fuel0)
  rw [hstuck, hok (max fuel fuel0) (Nat.le_max_right fuel fuel0)] at hle
  rcases hle with h | h <;> cases h

private theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega

/-- Exact equivalence between `CallSafe` and the `evalFuelFree` termination witness. -/
theorem callSafe_iff_exists_pow2_ok (prog inBuf scrLen : Nat) :
    CallSafe prog inBuf scrLen ↔
      ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk = true := by
  constructor
  · intro hsafe
    obtain ⟨out, _, fuel0, hok⟩ := runSafeLqb0_total hsafe
    refine ⟨fuel0, ?_⟩
    rw [hok (2 ^ fuel0) (le_two_pow fuel0)]
    rfl
  · rintro ⟨e, hok⟩
    exact (runSafeLqb0_complete (Res.eq_ok_getOk _ hok)).toSafe

theorem evalFuelFree_sound {prog inBuf scrLen : Nat}
    (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk)
    {Q : Nat × Nat → Prop} (hspec : CallSpec prog inBuf scrLen Q) :
    Q (evalFuelFree prog inBuf scrLen h) := by
  obtain ⟨e, hrun⟩ := evalFuelFree_ok_witness prog inBuf scrLen h
  exact runSafeLqb0_sound hspec hrun

/-- **Non-vacuity of `CallSpec`:** no `LQB0` call can satisfy the `False` postcondition. -/
theorem CallSpec.not_false {prog inBuf scrLen : Nat} :
    ¬ CallSpec prog inBuf scrLen (fun _ => False) :=
  fun h => let ⟨_, hf, _⟩ := runSafeLqb0_total h; hf

/-- **Uniqueness of singleton `CallSpec`:** `CallSpec ... (Eq y₁) → CallSpec ... (Eq y₂) → y₁ = y₂`.
-/
theorem CallSpec.singleton_unique {prog inBuf scrLen : Nat} {y₁ y₂ : Nat × Nat}
    (h₁ : CallSpec prog inBuf scrLen (Eq y₁)) (h₂ : CallSpec prog inBuf scrLen (Eq y₂)) :
    y₁ = y₂ := by
  obtain ⟨_, hout1, fuel0, hf⟩ := runSafeLqb0_total h₁
  exact hout1.trans (runSafeLqb0_sound h₂ (hf fuel0 (Nat.le_refl fuel0))).symm

/-- Every `CallSafe` call has a unique deterministic singleton postcondition. -/
theorem CallSafe.toSingleton {prog inBuf scrLen : Nat}
    (hsafe : CallSafe prog inBuf scrLen) :
    ∃ y, CallSpec prog inBuf scrLen (Eq y) := by
  obtain ⟨out, _, fuel0, hok⟩ := runSafeLqb0_total hsafe
  exact ⟨out, runSafeLqb0_complete (hok fuel0 (Nat.le_refl fuel0))⟩

/-! ## 4. Singleton Determinism (`soundOutcome_det`, `soundInterp_det`, Reference Bridge) -/

/-- **Relational / General Sound-Outcome Determinism (`soundOutcome_det`)**:
any two sound outcomes (e.g. `evalFuelFree` vs `CoreVM` or `Option J-A JIT`) of a
singleton-postcondition call are equal — zero lockstep bisimulation boilerplate! -/
theorem soundOutcome_det {prog inBuf scrLen : Nat} {out₁ out₂ : Nat × Nat}
    (hs₁ : ∀ Q, CallSpec prog inBuf scrLen Q → Q out₁)
    (hs₂ : ∀ Q, CallSpec prog inBuf scrLen Q → Q out₂)
    (hsingle : ∃ y, CallSpec prog inBuf scrLen (Eq y)) :
    out₁ = out₂ := by
  obtain ⟨y, hy⟩ := hsingle
  exact (hs₁ (Eq y) hy).symm.trans (hs₂ (Eq y) hy)

/-- Singleton pinning for any `SoundInterp`. -/
theorem soundInterp_eq_singleton (I : SoundInterp) {prog inBuf scrLen : Nat}
    (hsafe : CallSafe prog inBuf scrLen) (hdom : I.Dom prog inBuf scrLen)
    {y : Nat × Nat} (hy : CallSpec prog inBuf scrLen (Eq y)) :
    I.run prog inBuf scrLen hsafe hdom = y :=
  (I.sound prog inBuf scrLen hsafe hdom (Eq y) hy).symm

/-- Master determinism theorem for ALL `SoundInterp`s on singleton `CallSpec`. -/
theorem soundInterp_det (I₁ I₂ : SoundInterp) (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen)
    (hd₁ : I₁.Dom prog inBuf scrLen) (hd₂ : I₂.Dom prog inBuf scrLen)
    (hsingle : ∃ y, CallSpec prog inBuf scrLen (Eq y)) :
    I₁.run prog inBuf scrLen hsafe hd₁ = I₂.run prog inBuf scrLen hsafe hd₂ := by
  obtain ⟨y, hy⟩ := hsingle
  exact (soundInterp_eq_singleton I₁ hsafe hd₁ hy).trans
    (soundInterp_eq_singleton I₂ hsafe hd₂ hy).symm

/-- General subsingleton postcondition determinism for ALL `SoundInterp`s. -/
theorem soundInterp_det_subsingleton (I₁ I₂ : SoundInterp) (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen)
    (hd₁ : I₁.Dom prog inBuf scrLen) (hd₂ : I₂.Dom prog inBuf scrLen)
    {Q : Nat × Nat → Prop} (hsub : ∀ a b, Q a → Q b → a = b)
    (hQ : CallSpec prog inBuf scrLen Q) :
    I₁.run prog inBuf scrLen hsafe hd₁ = I₂.run prog inBuf scrLen hsafe hd₂ :=
  hsub _ _ (I₁.sound prog inBuf scrLen hsafe hd₁ Q hQ) (I₂.sound prog inBuf scrLen hsafe hd₂ Q hQ)

/-- Every `.ok` outcome of a `SoundFuelInterp` satisfies every `CallSpec` postcondition `Q`. -/
theorem SoundFuelInterp.sound (I : SoundFuelInterp) (prog inBuf scrLen : Nat)
    (Q : Nat × Nat → Prop) (hspec : CallSpec prog inBuf scrLen Q)
    (fuel : Nat) (out : Nat × Nat) (hrun : I.run prog inBuf scrLen fuel = .ok out) :
    Q out := by
  obtain ⟨_, heq, fuel0, hf⟩ := runSafeLqb0_total (I.reflect prog inBuf scrLen fuel out hrun)
  exact heq ▸ runSafeLqb0_sound hspec (hf fuel0 (Nat.le_refl fuel0))

/-- No `SoundFuelInterp` can fabricate `.ok` on a trapping, OOB, malformed, or diverging call. -/
theorem SoundFuelInterp.not_ok_of_not_safe (I : SoundFuelInterp)
    {prog inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hunsafe : ¬ CallSafe prog inBuf scrLen) :
    I.run prog inBuf scrLen fuel ≠ .ok out :=
  fun hok => hunsafe (I.reflect prog inBuf scrLen fuel out hok).toSafe

/-- Fuel-indexed sound interpreter determinism (independent of fuel choices; requires no
external `CallSafe` / `hsingle` assumption thanks to unconditional `reflect`). -/
theorem soundFuelInterp_det (I₁ I₂ : SoundFuelInterp) {prog inBuf scrLen f₁ f₂ : Nat}
    {out₁ out₂ : Nat × Nat}
    (h₁ : I₁.run prog inBuf scrLen f₁ = .ok out₁)
    (h₂ : I₂.run prog inBuf scrLen f₂ = .ok out₂) :
    out₁ = out₂ :=
  CallSpec.singleton_unique (I₁.reflect prog inBuf scrLen f₁ out₁ h₁)
    (I₂.reflect prog inBuf scrLen f₂ out₂ h₂)

/-- Direct plug-in lemma for downstream `CoreVM` / Option J-A JIT backends:
any sound outcome `out` equals `evalFuelFree prog inBuf scrLen h`! -/
theorem evalFuelFree_eq_soundOutcome {prog inBuf scrLen : Nat} {out : Nat × Nat}
    (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk)
    (hsound : ∀ Q, CallSpec prog inBuf scrLen Q → Q out) :
    out = evalFuelFree prog inBuf scrLen h :=
  soundOutcome_det hsound
    (fun _ hQ => evalFuelFree_sound h hQ)
    ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mpr h).toSingleton

/-- Any `.ok` result from a `SoundFuelInterp` unconditionally certifies `CallSafe` and equals
`evalFuelFree` (closing `Kernel_accel ⊆ Kernel_0` without a pre-existing safety witness). -/
theorem soundFuelInterp_ok_eq_evalFuelFree (I : SoundFuelInterp)
    {prog inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hok : I.run prog inBuf scrLen fuel = .ok out)
    (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk :=
      (callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp
        (I.reflect prog inBuf scrLen fuel out hok).toSafe) :
    out = evalFuelFree prog inBuf scrLen h :=
  evalFuelFree_eq_soundOutcome h (fun Q hQ => I.sound prog inBuf scrLen Q hQ fuel out hok)

end

@[expose] public section

def SoundFuelInterp.toInterp (I : SoundFuelInterp) : SoundInterp where
  Dom := I.Dom
  run prog inBuf scrLen hsafe hdom :=
    let res := findFuel (fun fuel => (I.run prog inBuf scrLen fuel).isOk) (by
      obtain ⟨fuel0, hok⟩ := I.total prog inBuf scrLen hsafe hdom
      exact ⟨fuel0, hok fuel0 (Nat.le_refl fuel0)⟩)
    (I.run prog inBuf scrLen res.1).getOk res.2
  sound prog inBuf scrLen _ _ Q hspec :=
    I.sound prog inBuf scrLen Q hspec _ _ (Res.eq_ok_getOk _ _)

/-- The reference interpreter `runSafeLqb0` packaged as a `SoundFuelInterp`. -/
def refFuelInterp : SoundFuelInterp where
  run := runSafeLqb0
  reflect _ _ _ _ _ hrun := runSafeLqb0_complete hrun
  total _ _ _ hsafe _ :=
    let ⟨_, _, fuel0, hok⟩ := runSafeLqb0_total hsafe
    ⟨fuel0, fun fuel hf => by rw [hok fuel hf]; rfl⟩

/-- The fuel-free reference trigger `evalFuelFree` packaged as a `SoundInterp`. -/
def refInterp : SoundInterp where
  run prog inBuf scrLen hsafe _ :=
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe)
  sound _ _ _ hsafe _ _ hspec :=
    evalFuelFree_sound ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe) hspec

end

public section

/-- Any `SoundInterp` agrees identically with `evalFuelFree` on every safe call. -/
theorem refInterp_eq_soundInterp (I : SoundInterp) (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : I.Dom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      I.run prog inBuf scrLen hsafe hdom :=
  soundInterp_det refInterp I prog inBuf scrLen hsafe trivial hdom hsafe.toSingleton

/-- Any terminating `runSafeLqb0` outcome agrees identically with any `SoundInterp`. -/
theorem refRun_ok_eq_soundInterp (I : SoundInterp) {prog inBuf scrLen fuel : Nat}
    {out : Nat × Nat} (hrun : runSafeLqb0 prog inBuf scrLen fuel = .ok out)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : I.Dom prog inBuf scrLen) :
    out = I.run prog inBuf scrLen hsafe hdom :=
  soundOutcome_det
    (fun _ hQ => runSafeLqb0_sound hQ hrun)
    (fun Q hQ => I.sound prog inBuf scrLen hsafe hdom Q hQ)
    hsafe.toSingleton

end

end LeanQbe.T.Examples.LeanKernel.Accel
