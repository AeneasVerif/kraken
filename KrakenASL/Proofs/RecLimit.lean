module

public import KrakenASL.Proofs.Eval

/-! # `ELUsingAArch32`'s recursion limit is never reached

`ELUsingAArch32` carries `recurselimit 3`: the lowering gives it room for 3 live activations
(`ELUsingAArch32_rec 3`), and a call with no room left is a model failure. `ELUsingAArch32_rec 3`
is `ELUsingAArch32` unrolled 3 times with that failure at the bottom (`rec_eq_unroll`). This file
proves that the bottom is never reached: unrolled 3 times, `ELUsingAArch32` and every other
member of the recursive group give the same result whatever stands at the bottom
(`unroll_indep`, `with_indep`), from every state. So the limit never decides an outcome, and any
limit of at least 3 gives the same model (`ELUsingAArch32_rec_ge`).

The group's other members call `ELUsingAArch32` only at `EL3` and `EL2`. `ELUsingAArch32(EL3)`
returns before calling anything that recurses; `ELUsingAArch32(EL2)` recurses only into
`ELUsingAArch32(EL3)`. So `EL3` needs room 1, `EL2` room 2, and every other argument room 3. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

section
variable {lim lim' : Bits → M Bool}

/-- The members that call `ELUsingAArch32` only at `EL3`. -/
theorem congr3 (h3 : lim (Bits.lit 2 3) = lim' (Bits.lit 2 3)) :
    IsSecureEL2Enabled_with lim = IsSecureEL2Enabled_with lim' ∧
    EL2Enabled_with lim = EL2Enabled_with lim' ∧
    EffectiveSCR_EL3_NS_with lim = EffectiveSCR_EL3_NS_with lim' ∧
    EffectiveSCR_EL3_RW_with lim = EffectiveSCR_EL3_RW_with lim' := by
  have e1 : IsSecureEL2Enabled_with lim = IsSecureEL2Enabled_with lim' := by
    simp only [IsSecureEL2Enabled_with, h3]
  have e2 : EL2Enabled_with lim = EL2Enabled_with lim' := by
    simp only [EL2Enabled_with, h3, e1]
  have e3 : EffectiveSCR_EL3_NS_with lim = EffectiveSCR_EL3_NS_with lim' := by
    simp only [EffectiveSCR_EL3_NS_with, h3]
  have e4 : EffectiveSCR_EL3_RW_with lim = EffectiveSCR_EL3_RW_with lim' := by
    simp only [EffectiveSCR_EL3_RW_with, e3]
  exact ⟨e1, e2, e3, e4⟩

/-- Every member depends on its `ELUsingAArch32` only at `EL3` and `EL2`. -/
theorem congr32 (h3 : lim (Bits.lit 2 3) = lim' (Bits.lit 2 3))
    (h2 : lim (Bits.lit 2 2) = lim' (Bits.lit 2 2)) :
    (∀ el, ELIsInHost_with lim el = ELIsInHost_with lim' el) ∧
    (∀ el sec, ELStateUsingAArch32K_with lim el sec = ELStateUsingAArch32K_with lim' el sec) ∧
    (∀ el sec, ELStateUsingAArch32_with lim el sec = ELStateUsingAArch32_with lim' el sec) := by
  obtain ⟨-, e2, -, e4⟩ := congr3 h3
  have e5 : ∀ el, ELIsInHost_with lim el = ELIsInHost_with lim' el := by
    intro el; simp only [ELIsInHost_with, h2, e2]
  have e6 : ∀ el sec, ELStateUsingAArch32K_with lim el sec =
      ELStateUsingAArch32K_with lim' el sec := by
    intro el sec; simp only [ELStateUsingAArch32K_with, e4, e5]
  have e7 : ∀ el sec, ELStateUsingAArch32_with lim el sec =
      ELStateUsingAArch32_with lim' el sec := by
    intro el sec; simp only [ELStateUsingAArch32_with, e6]
  exact ⟨e5, e6, e7⟩

/-- At `EL3`, `ELStateUsingAArch32` does not call `ELUsingAArch32`. -/
theorem state3 (sec : Bool) :
    ELStateUsingAArch32_with lim (Bits.lit 2 3) sec =
      ELStateUsingAArch32_with lim' (Bits.lit 2 3) sec := by
  simp [ELStateUsingAArch32_with, ELStateUsingAArch32K_with, Asl.Bits.eq, Asl.Bits.lit]

/-- At `EL2`, `ELStateUsingAArch32` calls `ELUsingAArch32` only at `EL3`. -/
theorem state2 (h3 : lim (Bits.lit 2 3) = lim' (Bits.lit 2 3)) (sec : Bool) :
    ELStateUsingAArch32_with lim (Bits.lit 2 2) sec =
      ELStateUsingAArch32_with lim' (Bits.lit 2 2) sec := by
  obtain ⟨-, -, -, e4⟩ := congr3 h3
  simp [ELStateUsingAArch32_with, ELStateUsingAArch32K_with, Asl.Bits.eq, Asl.Bits.lit, e4]

end

/-- `ELUsingAArch32` unrolled `k` times, with `bot` in place of the call that has no room left. -/
def unroll : Nat → (Bits → M Bool) → Bits → M Bool
  | 0, bot => bot
  | k + 1, bot => fun el =>
    (do return (← ELStateUsingAArch32_with (unroll k bot) el (← IsSecureBelowEL3)))

/-- The lowering's `ELUsingAArch32` with room `n` is the `n`-fold unrolling whose bottom is the
recursion-limit failure. -/
theorem rec_eq_unroll : ∀ n, ELUsingAArch32_rec n =
    unroll n (fun _ => StateT.lift (Asl.fail "recursion limit in ELUsingAArch32"))
  | 0 => by funext el; rw [ELUsingAArch32_rec, unroll]
  | n + 1 => by funext el; rw [ELUsingAArch32_rec, unroll, rec_eq_unroll n]

theorem unroll_succ (k : Nat) (bot : Bits → M Bool) (el : Bits) :
    unroll (k + 1) bot el =
      (do return (← ELStateUsingAArch32_with (unroll k bot) el (← IsSecureBelowEL3))) := rfl

/-- Unrolled once, `ELUsingAArch32(EL3)` never reaches the bottom. -/
theorem unroll3 (k : Nat) (bot bot' : Bits → M Bool) :
    unroll (k + 1) bot (Bits.lit 2 3) = unroll 1 bot' (Bits.lit 2 3) := by
  simp only [unroll_succ, state3 (lim := unroll k bot) (lim' := unroll 0 bot')]

/-- Unrolled twice, `ELUsingAArch32(EL2)` never reaches the bottom. -/
theorem unroll2 (k : Nat) (bot bot' : Bits → M Bool) :
    unroll (k + 2) bot (Bits.lit 2 2) = unroll 2 bot' (Bits.lit 2 2) := by
  simp only [unroll_succ (k + 1), unroll_succ 1,
    state2 (lim := unroll (k + 1) bot) (lim' := unroll 1 bot') (unroll3 k bot bot')]

/-- **The recursion limit is never reached.** Unrolled 3 times (the limit), `ELUsingAArch32`
does not depend on what stands in for a call with no room left: whatever the bottom (the
recursion-limit failure, or anything else), the result is the same, from every state. -/
theorem unroll_indep (bot bot' : Bits → M Bool) (el : Bits) :
    unroll 3 bot el = unroll 3 bot' el := by
  have h3 : unroll 2 bot (Bits.lit 2 3) = unroll 2 bot' (Bits.lit 2 3) :=
    (unroll3 1 bot bot').trans (unroll3 1 bot' bot').symm
  have h2 : unroll 2 bot (Bits.lit 2 2) = unroll 2 bot' (Bits.lit 2 2) := unroll2 0 bot bot'
  simp only [unroll_succ 2, (congr32 h3 h2).2.2]

/-- The same for the group's other entry points: each, given `ELUsingAArch32` unrolled 3 times,
does not depend on the bottom. -/
theorem with_indep (bot bot' : Bits → M Bool) :
    IsSecureEL2Enabled_with (unroll 3 bot) = IsSecureEL2Enabled_with (unroll 3 bot') ∧
    EL2Enabled_with (unroll 3 bot) = EL2Enabled_with (unroll 3 bot') ∧
    EffectiveSCR_EL3_NS_with (unroll 3 bot) = EffectiveSCR_EL3_NS_with (unroll 3 bot') ∧
    EffectiveSCR_EL3_RW_with (unroll 3 bot) = EffectiveSCR_EL3_RW_with (unroll 3 bot') ∧
    (∀ el, ELIsInHost_with (unroll 3 bot) el = ELIsInHost_with (unroll 3 bot') el) ∧
    (∀ el sec, ELStateUsingAArch32K_with (unroll 3 bot) el sec =
      ELStateUsingAArch32K_with (unroll 3 bot') el sec) ∧
    (∀ el sec, ELStateUsingAArch32_with (unroll 3 bot) el sec =
      ELStateUsingAArch32_with (unroll 3 bot') el sec) := by
  have h3 := unroll_indep bot bot' (Bits.lit 2 3)
  have h2 := unroll_indep bot bot' (Bits.lit 2 2)
  obtain ⟨e1, e2, e3, e4⟩ := congr3 h3
  obtain ⟨e5, e6, e7⟩ := congr32 h3 h2
  exact ⟨e1, e2, e3, e4, e5, e6, e7⟩

theorem unroll_add (m : Nat) (bot : Bits → M Bool) :
    ∀ k, unroll (m + k) bot = unroll k (unroll m bot)
  | 0 => rfl
  | k + 1 => by
    funext el
    show unroll ((m + k) + 1) bot el = _
    rw [unroll_succ, unroll_succ, unroll_add m bot k]

/-- Corollary: with room for at least 3 activations, `ELUsingAArch32` is `ELUsingAArch32` with
room 3. -/
theorem ELUsingAArch32_rec_ge (n : Nat) (h : 3 ≤ n) (el : Bits) :
    ELUsingAArch32_rec n el = ELUsingAArch32 el := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ELUsingAArch32, rec_eq_unroll, rec_eq_unroll, Nat.add_comm, unroll_add, unroll_indep]

end KrakenASL.Proofs
