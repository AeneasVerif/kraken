module

public import LeanQbe.T.Examples.FiatCrypto.Core.Expr

/-!
# Interval Bounds Analysis and Soundness (`FiatCrypto.Core.Bounds`)

Computable interval checker `E.rng` and boolean gate `E.check` certifying nonnegativity,
machine-width fitting (`< 2^64` for single-word `w`/`k`, `< 2^128` for double-word `d`),
and exact soundness theorem `E.rng_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Core

/-- 64-bit word bound `2^64`. -/
@[expose] public def W64 : Nat := 2 ^ 64

/-- 128-bit double-word bound `2^128`. -/
@[expose] public def W128 : Nat := 2 ^ 128

/-- Sound interval `[lo, hi]`; `none` on possible negativity, overflow `≥ 2^128`,
or an unsupported operand width. -/
@[expose] public def E.rng (B : Nat → Nat × Nat) : E → Option (Nat × Nat)
  | .var i =>
    let (lo, hi) := B i
    if lo ≤ hi ∧ hi < W64 then some (lo, hi) else none
  | .const c =>
    if c < W64 then some (c, c) else none
  | .add a b =>
    match a.rng B, b.rng B with
    | some (la, ha), some (lb, hb) =>
      if ha + hb < W128 then some (la + lb, ha + hb) else none
    | _, _ => none
  | .sub a b =>
    match a.rng B, b.rng B with
    | some (la, ha), some (lb, hb) =>
      if hb ≤ la ∧ ha < W64 ∧ hb < W64 then some (la - hb, ha - lb) else none
    | _, _ => none
  | .mul a b =>
    match a.rng B, b.rng B with
    | some (la, ha), some (lb, hb) =>
      if ha < W64 ∧ hb < W64 then some (la * lb, ha * hb) else none
    | _, _ => none
  | .shr a k =>
    match a.rng B with
    | some (la, ha) =>
      let qhi := ha / 2 ^ k
      if qhi < W64 then some (la / 2 ^ k, qhi) else none
    | none => none
  | .low a k =>
    match a.rng B with
    | some (la, ha) =>
      if k ≤ 64 then
        let m := 2 ^ k - 1
        if ha ≤ m then some (la, ha) else some (0, m)
      else none
    | none => none

/-- Boolean interval-check gate. -/
@[expose] public def E.check (B : Nat → Nat × Nat) (e : E) : Bool :=
  (e.rng B).isSome

public theorem E.rng_le_hi {B : Nat → Nat × Nat} {e : E} {lo hi : Nat}
    (h : e.rng B = some (lo, hi)) : lo ≤ hi ∧ hi < W128 := by
  induction e generalizing lo hi with
  | var i =>
    simp only [E.rng] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨hc.1, Nat.lt_trans hc.2 (by decide)⟩
    · cases h
  | const c =>
    simp only [E.rng] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨Nat.le_refl _, Nat.lt_trans hc (by decide)⟩
    · cases h
  | add a b iha ihb =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        simp only [ha, hb] at h
        split at h
        · rename_i hc
          cases h
          exact ⟨Nat.add_le_add (iha ha).1 (ihb hb).1, hc⟩
        · cases h
  | sub a b iha ihb =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        simp only [ha, hb] at h
        split at h
        · rename_i hc
          cases h
          have h1 := iha ha
          have h2 := ihb hb
          exact ⟨by omega, Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc.2.1) (by decide)⟩
        · cases h
  | mul a b iha ihb =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        simp only [ha, hb] at h
        split at h
        · rename_i hc
          cases h
          have h1 := iha ha
          have h2 := ihb hb
          have hlt : ha' * hb' < W128 := by
            have h1' : ha' ≤ W64 - 1 := Nat.le_sub_one_of_lt hc.1
            have h2' : hb' ≤ W64 - 1 := Nat.le_sub_one_of_lt hc.2
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1' h2') (by decide)
          exact ⟨Nat.mul_le_mul h1.1 h2.1, hlt⟩
        · cases h
  | shr a k iha =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      simp only [ha] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨Nat.div_le_div_right (iha ha).1, Nat.lt_trans hc (by decide)⟩
      · cases h
  | low a k iha =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      simp only [ha] at h
      split at h
      · rename_i hk
        have hm : 2 ^ k - 1 < W64 := by
          have hp : 2 ^ k ≤ W64 := Nat.pow_le_pow_right (by decide) hk
          have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
          omega
        split at h
        · rename_i hle
          cases h
          exact ⟨(iha ha).1, Nat.lt_trans (Nat.lt_of_le_of_lt hle hm) (by decide)⟩
        · cases h
          exact ⟨Nat.zero_le _, Nat.lt_trans hm (by decide)⟩
      · cases h

public theorem E.rng_sound {B : Nat → Nat × Nat} {ρ : Nat → Nat} {e : E} {lo hi : Nat}
    (hB : ∀ i, (B i).1 ≤ ρ i ∧ ρ i ≤ (B i).2) (h : e.rng B = some (lo, hi)) :
    (lo : Int) ≤ e.eval ρ ∧ e.eval ρ ≤ (hi : Int) := by
  induction e generalizing lo hi with
  | var i =>
    simp only [E.rng] at h
    split at h
    · cases h
      have hbi := hB i
      simp only [E.eval]
      exact ⟨by exact_mod_cast hbi.1, by exact_mod_cast hbi.2⟩
    · cases h
  | const c =>
    simp only [E.rng] at h
    split at h
    · cases h
      exact ⟨Int.le_refl _, Int.le_refl _⟩
    · cases h
  | add a b iha ihb =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        simp only [ha, hb] at h
        split at h
        · cases h
          have h1 := iha ha
          have h2 := ihb hb
          simp only [E.eval]
          omega
        · cases h
  | sub a b iha ihb =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        simp only [ha, hb] at h
        split at h
        · rename_i hc
          cases h
          have h1 := iha ha
          have h2 := ihb hb
          have hpb := (E.rng_le_hi hb).1
          have hpa := (E.rng_le_hi ha).1
          simp only [E.eval]
          omega
        · cases h
  | mul a b iha ihb =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      cases hb : b.rng B with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨lb, hb'⟩
        simp only [ha, hb] at h
        split at h
        · cases h
          have h1 := iha ha
          have h2 := ihb hb
          have ha_nn : 0 ≤ a.eval ρ := Int.le_trans (Int.natCast_nonneg _) h1.1
          have hb_nn : 0 ≤ b.eval ρ := Int.le_trans (Int.natCast_nonneg _) h2.1
          have ha_eq : a.eval ρ = ((a.eval ρ).toNat : Int) := (Int.toNat_of_nonneg ha_nn).symm
          have hb_eq : b.eval ρ = ((b.eval ρ).toNat : Int) := (Int.toNat_of_nonneg hb_nn).symm
          have h1n : la ≤ (a.eval ρ).toNat ∧ (a.eval ρ).toNat ≤ ha' := by omega
          have h2n : lb ≤ (b.eval ρ).toNat ∧ (b.eval ρ).toNat ≤ hb' := by omega
          simp only [E.eval]
          rw [ha_eq, hb_eq]
          constructor
          · exact_mod_cast Nat.mul_le_mul h1n.1 h2n.1
          · exact_mod_cast Nat.mul_le_mul h1n.2 h2n.2
        · cases h
  | shr a k iha =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      simp only [ha] at h
      split at h
      · cases h
        have h1 := iha ha
        have ha_nn : 0 ≤ a.eval ρ := Int.le_trans (Int.natCast_nonneg _) h1.1
        have ha_eq : a.eval ρ = ((a.eval ρ).toNat : Int) := (Int.toNat_of_nonneg ha_nn).symm
        have h1n : la ≤ (a.eval ρ).toNat ∧ (a.eval ρ).toNat ≤ ha' := by omega
        simp only [E.eval]
        rw [ha_eq, ← Int.natCast_ediv]
        exact ⟨by exact_mod_cast Nat.div_le_div_right h1n.1,
               by exact_mod_cast Nat.div_le_div_right h1n.2⟩
      · cases h
  | low a k iha =>
    simp only [E.rng] at h
    cases ha : a.rng B with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨la, ha'⟩
      simp only [ha] at h
      split at h
      · have h1 := iha ha
        have ha_nn : 0 ≤ a.eval ρ := Int.le_trans (Int.natCast_nonneg _) h1.1
        have ha_eq : a.eval ρ = ((a.eval ρ).toNat : Int) := (Int.toNat_of_nonneg ha_nn).symm
        have h1n : la ≤ (a.eval ρ).toNat ∧ (a.eval ρ).toNat ≤ ha' := by omega
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        simp only [E.eval]
        rw [ha_eq, ← Int.natCast_emod]
        split at h
        · rename_i hle
          cases h
          have hlt : (a.eval ρ).toNat < 2 ^ k := by omega
          rw [Nat.mod_eq_of_lt hlt]
          exact ⟨by exact_mod_cast h1n.1, by exact_mod_cast h1n.2⟩
        · cases h
          have hmod_lt : (a.eval ρ).toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
          exact ⟨Int.natCast_nonneg _,
                 by exact_mod_cast (show (a.eval ρ).toNat % 2 ^ k ≤ 2 ^ k - 1 by omega)⟩
      · cases h

end LeanQbe.T.Examples.FiatCrypto.Core
