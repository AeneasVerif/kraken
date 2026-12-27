/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.NttKronecker
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlDsaRoundingMath

/-!
# ML-DSA `Decompose` / `UseHint` / Danger-Zone Pure RV32IM Arithmetic & Relocatable CT Helpers
(`BioCrypto.Pqc.Subr.MlDsa.RoundingDzBase`)

Pure RV32IM bit-vector arithmetic equivalence with `MlDsaRoundingMath` (`decompose`, `useHint`,
`useHint_makeHint_eq`, `applySparseHints_eq_useHint_map`, branchless `SLTU` range check) plus
shared relocatable `byteStepCT` (`CtProfile.bao1x`) stepping helpers used by `RoundingDzDecomp`
and `RoundingDz`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Pure RV32IM Arithmetic Equivalence with `MlDsaRoundingMath.decompose` -/

private theorem caddq_neg_mod (n : Nat) (h1 : 2 ^ 32 - 8380417 < n) (h2 : n < 2 ^ 32) :
    (n + 8380417) % 2 ^ 32 = n + 8380417 - 2 ^ 32 := by omega

private theorem bv32_ushiftRight_toNat (x : BitVec 32) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = x.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem caddq_neg_lt (n : Nat) (h : n < 2 ^ 32) :
    n + 8380417 - 2 ^ 32 < 8380417 := by omega

/-- Exact RV32IM canonicalization step `a + (a >>>s 31 &&& q)` maps `(-q, q)` to `[0, q)`. -/
theorem rv32_caddq_eq (a : BitVec 32)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) :
    let c := a + ((a.sshiftRight 31) &&& 8380417#32)
    (c.toNat : Int) = a.toInt % mldsaQ ∧ c.toNat < mldsaQ ∧ c.toInt = (c.toNat : Int) := by
  dsimp only [mldsaQ] at hlo hhi ⊢
  have hlt : a.toNat < 2 ^ 32 := a.isLt
  have h1 : a.toInt = if a.toNat < 2 ^ 31 then (a.toNat : Int) else (a.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hmask : (a.sshiftRight 31 &&& 8380417#32) =
      if a.toNat < 2 ^ 31 then 0#32 else 8380417#32 := by
    have hmsb : a.msb = decide (2 ^ 31 ≤ a.toNat) := by
      rw [BitVec.msb_eq_toInt, h1]
      by_cases h : a.toNat < 2 ^ 31
      · simp [h, show ¬ (2 ^ 31 ≤ a.toNat) by omega, show ¬ ((a.toNat : Int) < 0) by omega]
      · simp [h, show 2 ^ 31 ≤ a.toNat by omega]
        omega
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hsr : (a.sshiftRight 31).getLsbD i = a.msb := by
      rw [BitVec.getLsbD_sshiftRight, decide_eq_false (by omega : ¬ 32 ≤ i)]
      by_cases hi0 : i = 0
      · subst hi0; simpa using (BitVec.msb_eq_getLsbD_last a).symm
      · simp [show ¬ (31 + i < 32) by omega]
    rw [BitVec.getLsbD_and, hsr, hmsb]
    by_cases h : a.toNat < 2 ^ 31
    · simp [h, show ¬ (2 ^ 31 ≤ a.toNat) by omega]
    · simp [h, show 2 ^ 31 ≤ a.toNat by omega]
  have hcNat : (a + (a.sshiftRight 31 &&& 8380417#32)).toNat =
      if a.toNat < 2 ^ 31 then a.toNat else (a.toNat + 8380417) % 2 ^ 32 := by
    rw [hmask]
    by_cases h : a.toNat < 2 ^ 31
    · rw [ite_eq_left h, ite_eq_left h, BitVec.add_zero]
    · rw [ite_eq_right h, ite_eq_right h, BitVec.toNat_add,
        show (8380417#32 : BitVec 32).toNat = 8380417 by decide]
  clear hmask
  by_cases h : a.toNat < 2 ^ 31
  · rw [ite_eq_left h] at h1 hcNat
    have hltQ : (a + (a.sshiftRight 31 &&& 8380417#32)).toNat < 8380417 := by
      rw [hcNat]; omega
    have hmod : a.toInt % ((8380417 : Nat) : Int) = (a.toNat : Int) := by
      rw [h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    refine ⟨by rw [hcNat, hmod], hltQ, ?_⟩
    rw [BitVec.toInt_eq_toNat_cond,
      ite_eq_left (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hltQ (by decide)) (by decide))]
  · rw [ite_eq_right h] at h1 hcNat
    have hge : 2 ^ 32 - 8380417 < a.toNat := by clear hcNat; omega
    have hcEq : (a + (a.sshiftRight 31 &&& 8380417#32)).toNat =
        a.toNat + 8380417 - 2 ^ 32 := hcNat.trans (caddq_neg_mod a.toNat hge hlt)
    clear hcNat
    have hltQ : (a + (a.sshiftRight 31 &&& 8380417#32)).toNat < 8380417 :=
      hcEq ▸ caddq_neg_lt a.toNat hlt
    have hcast : ((a.toNat + 8380417 - 2 ^ 32 : Nat) : Int) = (a.toNat : Int) + 8380417 - 2 ^ 32 :=
      by clear hcEq hltQ; omega
    have hmod : a.toInt % ((8380417 : Nat) : Int) = (a.toNat : Int) + 8380417 - 2 ^ 32 := by
      rw [show a.toInt = ((a.toNat : Int) + 8380417 - 2 ^ 32) + ((8380417 : Nat) : Int) * (-1) by
          clear hcEq hltQ hcast; omega,
        Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by clear hcEq hltQ hcast; omega) (by clear hcEq hltQ hcast; omega)]
    refine ⟨by rw [hcEq, hmod, hcast], hltQ, ?_⟩
    rw [BitVec.toInt_eq_toNat_cond,
      ite_eq_left (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hltQ (by decide)) (by decide))]

/-- Exact RV32IM branchless ML-DSA-44 `Decompose` (`γ₂ = 95232`, `m = 44`) matching
`decomp44Subr` instruction-for-instruction and proved equal to `MlDsaRoundingMath.decompose`
for ALL `-(mldsaQ : Int) < a.toInt < mldsaQ`! -/
def rv32Decomp44 (a : BitVec 32) : BitVec 32 × BitVec 32 :=
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 95231#32) 369459553#32).ushiftRight 14
  let r0Raw := c - r1Raw * 190464#32
  let lt44 : BitVec 32 := if r1Raw.ult 44#32 then 1#32 else 0#32
  let wrap := lt44 ^^^ 1#32
  let r0 := r0Raw - wrap
  let r1 := r1Raw &&& (0#32 - lt44)
  (r1, r0)

private theorem magic_div_190464 {n : Nat} (hn : n < 8380417 + 95231) :
    n * 369459553 / (2 ^ 32 * 2 ^ 14) = n / 190464 := by
  have hdiv : n = 190464 * (n / 190464) + n % 190464 := (Nat.div_add_mod n 190464).symm
  have hr : n % 190464 < 190464 := Nat.mod_lt _ (by decide)
  generalize n / 190464 = q at hdiv ⊢
  generalize n % 190464 = r at hdiv hr
  have hq : q ≤ 44 := by omega
  exact Nat.div_eq_of_lt_le (m := n * 369459553) (n := 2 ^ 32 * 2 ^ 14) (k := q)
    (by omega) (by omega)

private theorem magic_div_523776 {n : Nat} (hn : n < 8380417 + 261887) :
    n * 268697857 / (2 ^ 32 * 2 ^ 15) = n / 523776 := by
  have hdiv : n = 523776 * (n / 523776) + n % 523776 := (Nat.div_add_mod n 523776).symm
  have hr : n % 523776 < 523776 := Nat.mod_lt _ (by decide)
  generalize n / 523776 = q at hdiv ⊢
  generalize n % 523776 = r at hdiv hr
  have hq : q ≤ 16 := by omega
  exact Nat.div_eq_of_lt_le (m := n * 268697857) (n := 2 ^ 32 * 2 ^ 15) (k := q)
    (by omega) (by omega)

theorem rv32Decomp44_eq_math (a : BitVec 32)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) :
    let (r1, r0) := rv32Decomp44 a
    ((r1.toNat : Int), r0.toInt) = decompose a.toInt mldsa44.gamma2 := by
  have hcq := rv32_caddq_eq a hlo hhi
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  have hcMod : (c.toNat : Int) = a.toInt % mldsaQ := hcq.1
  have hcLtQ : c.toNat < 8380417 := hcq.2.1
  have hcInt : c.toInt = (c.toNat : Int) := hcq.2.2
  clear hcq hlo hhi
  have haddNat : (c + 95231#32).toNat = c.toNat + 95231 := by
    rw [BitVec.toNat_add, show (95231#32 : BitVec 32).toNat = 95231 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have haddInt : (c + 95231#32).toInt = (c.toNat : Int) + 95231 := by
    rw [BitVec.toInt_eq_toNat_cond, haddNat, ite_eq_left (by omega)]
    omega
  have hmulh : (rvMulh (c + 95231#32) 369459553#32).toNat =
      ((c.toNat + 95231) * 369459553) / 2 ^ 32 := by
    have hm := rvMulh_toInt (c + 95231#32) 369459553#32
    rw [haddInt, show (369459553#32 : BitVec 32).toInt = 369459553 by decide] at hm
    have hlt := (rvMulh (c + 95231#32) 369459553#32).isLt
    rw [BitVec.toInt_eq_toNat_cond] at hm
    generalize (rvMulh (c + 95231#32) 369459553#32).toNat = m at hm hlt ⊢
    generalize c.toNat = cn at hm hcLtQ ⊢
    split at hm <;> omega
  let r1Raw := (rvMulh (c + 95231#32) 369459553#32).ushiftRight 14
  have hr1RawNat : r1Raw.toNat = (c.toNat + 95231) / 190464 := by
    dsimp only [r1Raw]
    rw [bv32_ushiftRight_toNat, hmulh, Nat.div_div_eq_div_mul]
    exact magic_div_190464 (by omega)
  have hr1RawBnd : r1Raw.toNat ≤ 44 := by rw [hr1RawNat]; omega
  have hr0RawInt :
      (c - r1Raw * 190464#32).toInt = (c.toNat : Int) - (r1Raw.toNat : Int) * 190464 := by
    have hprod : (r1Raw * 190464#32).toNat = r1Raw.toNat * 190464 := by
      rw [BitVec.toNat_mul, show (190464#32 : BitVec 32).toNat = 190464 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toInt_sub, hcInt, BitVec.toInt_eq_toNat_cond, hprod, ite_eq_left (by omega)]
    exact Int.bmod_eq_of_le (by clear hcMod hmulh; omega) (by clear hcMod hmulh; omega)
  have hult : r1Raw.ult 44#32 = decide (r1Raw.toNat < 44) := by simp [BitVec.ult]
  change (let lt44 : BitVec 32 := if r1Raw.ult 44#32 then 1#32 else 0#32
    (((r1Raw &&& (0#32 - lt44)).toNat : Int), ((c - r1Raw * 190464#32) - (lt44 ^^^ 1#32)).toInt)) =
    decompose a.toInt 95232
  symm
  by_cases h44 : r1Raw.toNat < 44
  · have hltT : r1Raw.ult 44#32 = true := by rw [hult, decide_eq_true h44]
    simp only [hltT, ↓reduceIte]
    have hx : (1#32 ^^^ 1#32 : BitVec 32) = 0#32 := by decide
    have hm : (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 := by decide
    rw [hx, BitVec.sub_zero, hm, BitVec.and_allOnes]
    apply decompose_unique a.toInt 95232 44 _ _ (by decide) (by decide)
    · rw [hr0RawInt]
      have hre : (r1Raw.toNat : Int) * ((2 * 95232 : Nat) : Int) +
          ((c.toNat : Int) - (r1Raw.toNat : Int) * 190464) = (c.toNat : Int) := by
        clear hcMod hmulh; omega
      rw [hre, hcMod, Int.emod_emod]
    · rw [hr0RawInt]; clear hcMod hmulh; omega
    · rw [hr0RawInt]; clear hcMod hmulh; omega
    · rw [hr0RawInt]; clear hcMod hmulh; intro _; omega
    · clear hcMod hmulh; omega
    · clear hcMod hmulh; omega
  · have hEq44 : r1Raw.toNat = 44 := by clear hcMod hmulh; omega
    have hltF : r1Raw.ult 44#32 = false := by rw [hult, decide_eq_false h44]
    simp only [hltF, Bool.false_eq_true, ↓reduceIte]
    have hx : (0#32 ^^^ 1#32 : BitVec 32) = 1#32 := by decide
    have hm : (0#32 - 0#32 : BitVec 32) = 0#32 := by decide
    rw [hx, hm, BitVec.and_zero]
    have hr0Sub1 : ((c - r1Raw * 190464#32) - 1#32).toInt =
        (c.toNat : Int) - 8380416 - 1 := by
      rw [BitVec.toInt_sub, hr0RawInt, hEq44, show (1#32 : BitVec 32).toInt = 1 by decide]
      exact Int.bmod_eq_of_le (by clear hcMod hmulh; omega) (by clear hcMod hmulh; omega)
    apply decompose_unique a.toInt 95232 44 _ _ (by decide) (by decide)
    · rw [hr0Sub1]
      have hre : ((0#32 : BitVec 32).toNat : Int) * ((2 * 95232 : Nat) : Int) +
          ((c.toNat : Int) - 8380416 - 1) = (c.toNat : Int) + (mldsaQ : Int) * (-1) := by
        rw [show (0#32 : BitVec 32).toNat = 0 by decide]
        dsimp only [mldsaQ]; clear hcMod hmulh; omega
      rw [hre, Int.add_mul_emod_self_left, hcMod, Int.emod_emod]
    · rw [hr0Sub1]; clear hcMod hmulh; omega
    · rw [hr0Sub1]; clear hcMod hmulh; omega
    · intro hne; exact absurd rfl hne
    · decide
    · decide

/-- Exact RV32IM branchless ML-DSA-65/87 `Decompose` (`γ₂ = 261888`, `m = 16`) matching
`decomp6587Subr` instruction-for-instruction and proved equal to `MlDsaRoundingMath.decompose`
for ALL `-(mldsaQ : Int) < a.toInt < mldsaQ`! -/
def rv32Decomp6587 (a : BitVec 32) : BitVec 32 × BitVec 32 :=
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 261887#32) 268697857#32).ushiftRight 15
  let r0Raw := c - r1Raw * 523776#32
  let wrap := r1Raw.ushiftRight 4
  let r0 := r0Raw - wrap
  let r1 := r1Raw &&& 15#32
  (r1, r0)

theorem rv32Decomp6587_eq_math (a : BitVec 32)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) :
    let (r1, r0) := rv32Decomp6587 a
    ((r1.toNat : Int), r0.toInt) = decompose a.toInt mldsa65.gamma2 := by
  have hcq := rv32_caddq_eq a hlo hhi
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  have hcMod : (c.toNat : Int) = a.toInt % mldsaQ := hcq.1
  have hcLtQ : c.toNat < 8380417 := hcq.2.1
  have hcInt : c.toInt = (c.toNat : Int) := hcq.2.2
  clear hcq hlo hhi
  have haddNat : (c + 261887#32).toNat = c.toNat + 261887 := by
    rw [BitVec.toNat_add, show (261887#32 : BitVec 32).toNat = 261887 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have haddInt : (c + 261887#32).toInt = (c.toNat : Int) + 261887 := by
    rw [BitVec.toInt_eq_toNat_cond, haddNat, ite_eq_left (by omega)]
    omega
  have hmulh : (rvMulh (c + 261887#32) 268697857#32).toNat =
      ((c.toNat + 261887) * 268697857) / 2 ^ 32 := by
    have hm := rvMulh_toInt (c + 261887#32) 268697857#32
    rw [haddInt, show (268697857#32 : BitVec 32).toInt = 268697857 by decide] at hm
    have hlt := (rvMulh (c + 261887#32) 268697857#32).isLt
    rw [BitVec.toInt_eq_toNat_cond] at hm
    generalize (rvMulh (c + 261887#32) 268697857#32).toNat = m at hm hlt ⊢
    generalize c.toNat = cn at hm hcLtQ ⊢
    split at hm <;> omega
  let r1Raw := (rvMulh (c + 261887#32) 268697857#32).ushiftRight 15
  have hr1RawNat : r1Raw.toNat = (c.toNat + 261887) / 523776 := by
    dsimp only [r1Raw]
    rw [bv32_ushiftRight_toNat, hmulh, Nat.div_div_eq_div_mul]
    exact magic_div_523776 (by omega)
  have hr1RawBnd : r1Raw.toNat ≤ 16 := by rw [hr1RawNat]; omega
  have hr0RawInt :
      (c - r1Raw * 523776#32).toInt = (c.toNat : Int) - (r1Raw.toNat : Int) * 523776 := by
    have hprod : (r1Raw * 523776#32).toNat = r1Raw.toNat * 523776 := by
      rw [BitVec.toNat_mul, show (523776#32 : BitVec 32).toNat = 523776 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toInt_sub, hcInt, BitVec.toInt_eq_toNat_cond, hprod, ite_eq_left (by omega)]
    have hbnd : ∀ cn q1 : Nat, cn < 8380417 → q1 = (cn + 261887) / 523776 →
        -2 ^ 31 ≤ (cn : Int) - (q1 : Int) * 523776 ∧
        (cn : Int) - (q1 : Int) * 523776 < 2 ^ 31 := fun _ _ _ _ => by omega
    have h2 := hbnd c.toNat r1Raw.toNat hcLtQ hr1RawNat
    exact Int.bmod_eq_of_le h2.1 h2.2
  have hwrapNat : (r1Raw.ushiftRight 4).toNat = r1Raw.toNat / 16 := by
    rw [bv32_ushiftRight_toNat]
  have hwrapInt : (r1Raw.ushiftRight 4).toInt = (r1Raw.toNat / 16 : Nat) := by
    rw [BitVec.toInt_eq_toNat_cond, hwrapNat, ite_eq_left (by clear hcMod hmulh hr1RawNat; omega)]
  have hr1Mod : (r1Raw &&& 15#32).toNat = r1Raw.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hr0Int : ((c - r1Raw * 523776#32) - r1Raw.ushiftRight 4).toInt =
      (c.toNat : Int) - (r1Raw.toNat : Int) * 523776 - (r1Raw.toNat / 16 : Nat) := by
    rw [BitVec.toInt_sub, hr0RawInt, hwrapInt]
    have hbnd : ∀ cn q1 : Nat, cn < 8380417 → q1 = (cn + 261887) / 523776 → q1 ≤ 16 →
        -2 ^ 31 ≤ (cn : Int) - (q1 : Int) * 523776 - (q1 / 16 : Nat) ∧
        (cn : Int) - (q1 : Int) * 523776 - (q1 / 16 : Nat) < 2 ^ 31 := fun _ _ _ _ _ => by omega
    have h2 := hbnd c.toNat r1Raw.toNat hcLtQ hr1RawNat hr1RawBnd
    exact Int.bmod_eq_of_le h2.1 h2.2
  change (((r1Raw &&& 15#32).toNat : Int),
    ((c - r1Raw * 523776#32) - r1Raw.ushiftRight 4).toInt) = decompose a.toInt 261888
  symm
  have hPure : ∀ cn q1 : Nat, cn < 8380417 → q1 = (cn + 261887) / 523776 → q1 ≤ 16 →
      let r1 : Int := (q1 % 16 : Nat)
      let r0 : Int := (cn : Int) - (q1 : Int) * 523776 - (q1 / 16 : Nat)
      (r1 * ((2 * 261888 : Nat) : Int) + r0 =
        if q1 = 16 then (cn : Int) + (mldsaQ : Int) * (-1) else (cn : Int)) ∧
      -(261888 : Int) ≤ r0 ∧ r0 ≤ 261888 ∧ (r1 ≠ 0 → -(261888 : Int) < r0) ∧ 0 ≤ r1 ∧ r1 < 16 := by
    intro cn q1 _ _ _
    dsimp only [mldsaQ]
    by_cases h16 : q1 = 16
    · subst h16; simp only [↓reduceIte]; refine ⟨by omega, by omega, by omega, fun _ => by omega,
        by omega, by omega⟩
    · simp only [h16, ↓reduceIte]
      have hlt16 : q1 < 16 := by omega
      have hmod16 : q1 % 16 = q1 := Nat.mod_eq_of_lt hlt16
      have hdiv16 : q1 / 16 = 0 := Nat.div_eq_of_lt hlt16
      rw [hmod16, hdiv16]
      refine ⟨by omega, by omega, by omega, fun _ => by omega, by omega, by omega⟩
  have hp := hPure c.toNat r1Raw.toNat hcLtQ hr1RawNat hr1RawBnd
  dsimp only at hp
  apply decompose_unique a.toInt 261888 16 _ _ (by decide) (by decide)
  · rw [hr1Mod, hr0Int, hp.1]
    split
    · rw [Int.add_mul_emod_self_left, hcMod, Int.emod_emod]
    · rw [hcMod, Int.emod_emod]
  · rw [hr0Int]; exact hp.2.1
  · rw [hr0Int]; exact hp.2.2.1
  · rw [hr1Mod, hr0Int]; exact hp.2.2.2.1
  · rw [hr1Mod]; exact hp.2.2.2.2.1
  · rw [hr1Mod]; exact hp.2.2.2.2.2

/-! ## 2. Pure RV32IM `UseHint` & Infinity-Norm Range-Check Equivalence -/

/-- Pure RV32IM branchless `Decompose` + `UseHint` for ML-DSA-65/87 (`γ₂ = 261888`, `m = 16`),
matching `ver6587DecompUseHintSubr` instruction-for-instruction. -/
def rv32UseHint6587 (h : Bool) (a : BitVec 32) : BitVec 32 :=
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1 := ((rvMulh (c + 261887#32) 268697857#32).ushiftRight 15) &&& 15#32
  if !h then r1
  else
    let gt0 : BitVec 32 :=
      if (c - r1 * 523776#32 + 4294967295#32).ult 261888#32 then 1#32 else 0#32
    let delta := (gt0 <<< 1) + 4294967295#32
    (r1 + delta) &&& 15#32

/-- Pure RV32IM `Decompose` + `UseHint` for ML-DSA-44 (`γ₂ = 95232`, `m = 44`),
matching `ver44DecompUseHintSubr` instruction-for-instruction. -/
def rv32UseHint44 (h : Bool) (a : BitVec 32) : BitVec 32 :=
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 95231#32) 369459553#32).ushiftRight 14
  let r1 := r1Raw &&& (0#32 - (if r1Raw.ult 44#32 then 1#32 else 0#32))
  if !h then r1
  else
    if (c - r1 * 190464#32 + 4294967295#32).ult 95232#32 then
      if r1 + 1#32 = 44#32 then 0#32 else r1 + 1#32
    else
      if r1 = 0#32 then 43#32 else r1 + 4294967295#32

private theorem mod_2p32_add_sub_lt (cn p bound : Nat) (_hcn : cn < 2 ^ 30) (_hp : p < 2 ^ 30)
    (hb : bound < 2 ^ 30) (hlo : p ≤ cn + bound) (hhi : cn ≤ p + bound) :
    ((2 ^ 32 + cn - p + (2 ^ 32 - 1)) % 2 ^ 32 < bound) ↔ ((cn : Int) - (p : Int) > 0) := by
  by_cases hgt : p < cn
  · have hmod : (2 ^ 32 + cn - p + (2 ^ 32 - 1)) % 2 ^ 32 = cn - p - 1 := by
      have heq : 2 ^ 32 + cn - p + (2 ^ 32 - 1) = (cn - p - 1) + 2 ^ 32 * 2 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hmod : (2 ^ 32 + cn - p + (2 ^ 32 - 1)) % 2 ^ 32 = 2 ^ 32 + cn - p - 1 := by
      have heq : 2 ^ 32 + cn - p + (2 ^ 32 - 1) = (2 ^ 32 + cn - p - 1) + 2 ^ 32 * 1 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

private theorem useHint_gt0_6587 (cn q1 : Nat) (hcn : cn < 8380417)
    (hq1 : q1 = (cn + 261887) / 523776) :
    decide ((2 ^ 32 + cn - (q1 % 16) * 523776 + (2 ^ 32 - 1)) % 2 ^ 32 < 261888) =
      decide ((cn : Int) - (q1 : Int) * 523776 - (q1 / 16 : Nat) > 0) := by
  have hdiv : q1 * 523776 ≤ cn + 261887 ∧ cn + 261887 < (q1 + 1) * 523776 := by omega
  clear hq1
  by_cases h16 : q1 = 16
  · subst h16
    have hmod : (2 ^ 32 + cn - (16 % 16) * 523776 + (2 ^ 32 - 1)) % 2 ^ 32 = cn - 1 := by
      have heq : 2 ^ 32 + cn - (16 % 16) * 523776 + (2 ^ 32 - 1) = (cn - 1) + 2 ^ 32 * 2 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, decide_eq_false (by omega), decide_eq_false (by omega)]
  · have hq1Lt : q1 < 16 := by omega
    rw [Nat.mod_eq_of_lt hq1Lt, Nat.div_eq_of_lt hq1Lt]
    have hiff := mod_2p32_add_sub_lt cn (q1 * 523776) 261888 (by omega) (by omega) (by omega)
      (by omega) (by omega)
    exact decide_eq_decide.mpr (hiff.trans (by simp [Int.natCast_mul]))

private theorem useHint_gt0_44 (cn q1 : Nat) (hcn : cn < 8380417)
    (hq1 : q1 = (cn + 95231) / 190464) :
    decide ((2 ^ 32 + cn - (if q1 < 44 then q1 else 0) * 190464 + (2 ^ 32 - 1)) % 2 ^ 32 < 95232) =
      decide ((cn : Int) - (q1 : Int) * 190464 - (if q1 < 44 then (0 : Int) else 1) > 0) := by
  have hdiv : q1 * 190464 ≤ cn + 95231 ∧ cn + 95231 < (q1 + 1) * 190464 := by omega
  clear hq1
  by_cases h44 : q1 < 44
  · simp only [h44, ↓reduceIte]
    have hiff := mod_2p32_add_sub_lt cn (q1 * 190464) 95232 (by omega) (by omega) (by omega)
      (by omega) (by omega)
    exact decide_eq_decide.mpr (hiff.trans (by simp [Int.natCast_mul]))
  · simp only [h44, ↓reduceIte]
    have hmod : (2 ^ 32 + cn - 0 * 190464 + (2 ^ 32 - 1)) % 2 ^ 32 = cn - 1 := by
      have heq : 2 ^ 32 + cn - 0 * 190464 + (2 ^ 32 - 1) = (cn - 1) + 2 ^ 32 * 2 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, decide_eq_false (by omega), decide_eq_false (by omega)]

theorem rv32UseHint6587_eq_math (h : Bool) (a : BitVec 32)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) :
    ((rv32UseHint6587 h a).toNat : Int) = useHint h a.toInt mldsa65.gamma2 := by
  have hdec := rv32Decomp6587_eq_math a hlo hhi
  have hcq := rv32_caddq_eq a hlo hhi
  unfold useHint rv32UseHint6587
  unfold rv32Decomp6587 at hdec
  dsimp only [mldsa65, mldsaQ] at hdec hcq ⊢
  rw [show ((8380417 - 1) / (2 * 261888) : Nat) = 16 by decide, ← hdec]
  dsimp only
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 261887#32) 268697857#32).ushiftRight 15
  let r1 := r1Raw &&& 15#32
  have hcLtQ : c.toNat < 8380417 := hcq.2.1
  have hcInt : c.toInt = (c.toNat : Int) := hcq.2.2
  clear hdec hcq hlo hhi
  cases h
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr1RawNat : r1Raw.toNat = (c.toNat + 261887) / 523776 := by
      have haddNat : (c + 261887#32).toNat = c.toNat + 261887 := by
        rw [BitVec.toNat_add, show (261887#32 : BitVec 32).toNat = 261887 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have haddInt : (c + 261887#32).toInt = (c.toNat : Int) + 261887 := by
        rw [BitVec.toInt_eq_toNat_cond, haddNat, ite_eq_left (by omega)]
        omega
      have hmulh : (rvMulh (c + 261887#32) 268697857#32).toNat =
          ((c.toNat + 261887) * 268697857) / 2 ^ 32 := by
        have hm := rvMulh_toInt (c + 261887#32) 268697857#32
        rw [haddInt, show (268697857#32 : BitVec 32).toInt = 268697857 by decide] at hm
        have hlt := (rvMulh (c + 261887#32) 268697857#32).isLt
        rw [BitVec.toInt_eq_toNat_cond] at hm
        generalize (rvMulh (c + 261887#32) 268697857#32).toNat = m at hm hlt ⊢
        generalize c.toNat = cn at hm hcLtQ ⊢
        split at hm <;> omega
      dsimp only [r1Raw]
      rw [bv32_ushiftRight_toNat, hmulh, Nat.div_div_eq_div_mul]
      exact magic_div_523776 (by omega)
    have hr1Nat : r1.toNat = r1Raw.toNat % 16 := by
      dsimp only [r1]
      rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    have hr1Lt16 : r1.toNat < 16 := by omega
    have hr1RawLe : r1Raw.toNat ≤ 16 := by omega
    have hgt0 : (c - r1 * 523776#32 + 4294967295#32).ult 261888#32 =
        decide (((c - r1Raw * 523776#32) - r1Raw.ushiftRight 4).toInt > 0) := by
      have hprod : (r1 * 523776#32).toNat = r1.toNat * 523776 := by
        rw [BitVec.toNat_mul, show (523776#32 : BitVec 32).toNat = 523776 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hprodRaw : (r1Raw * 523776#32).toNat = r1Raw.toNat * 523776 := by
        rw [BitVec.toNat_mul, show (523776#32 : BitVec 32).toNat = 523776 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hr0Eq : ((c - r1Raw * 523776#32) - r1Raw.ushiftRight 4).toInt =
          (c.toNat : Int) - (r1Raw.toNat : Int) * 523776 - (r1Raw.toNat / 16 : Nat) := by
        clear hr1RawNat hr1Nat hr1Lt16
        have hwrapNat : (r1Raw.ushiftRight 4).toNat = r1Raw.toNat / 16 := by
          rw [bv32_ushiftRight_toNat]
        have hwrapInt : (r1Raw.ushiftRight 4).toInt = (r1Raw.toNat / 16 : Nat) := by
          rw [BitVec.toInt_eq_toNat_cond, hwrapNat, ite_eq_left (by omega)]
        have hr0Raw : (c - r1Raw * 523776#32).toInt =
            (c.toNat : Int) - (r1Raw.toNat : Int) * 523776 := by
          rw [BitVec.toInt_sub, hcInt, BitVec.toInt_eq_toNat_cond, hprodRaw,
            ite_eq_left (by omega)]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [BitVec.toInt_sub, hr0Raw, hwrapInt]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hsub : (c - r1 * 523776#32 + 4294967295#32).toNat =
          (2 ^ 32 + c.toNat - r1.toNat * 523776 + (2 ^ 32 - 1)) % 2 ^ 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_sub, hprod,
          show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide, Nat.mod_add_mod]
        congr 1; clear hr1RawNat hr0Eq; omega
      simp only [BitVec.ult, hsub, hr0Eq, hr1Nat,
        show (261888#32 : BitVec 32).toNat = 261888 by decide]
      exact useHint_gt0_6587 c.toNat r1Raw.toNat hcLtQ hr1RawNat
    change (((r1 + (((if (c - r1 * 523776#32 + 4294967295#32).ult 261888#32 then 1#32 else 0#32)
      <<< 1) + 4294967295#32)) &&& 15#32).toNat : Int) =
      if ((c - r1Raw * 523776#32) - r1Raw.ushiftRight 4).toInt > 0 then
        ((r1.toNat : Int) + 1) % (16 : Nat)
      else ((r1.toNat : Int) - 1) % (16 : Nat)
    rw [hgt0]
    clear hcLtQ hcInt hr1RawNat hr1Nat hr1RawLe hgt0
    by_cases hpos : ((c - r1Raw * 523776#32) - r1Raw.ushiftRight 4).toInt > 0
    · rw [decide_eq_true hpos]
      simp only [hpos, ↓reduceIte]
      rw [show ((1#32 : BitVec 32) <<< 1) + 4294967295#32 = 1#32 by decide,
        BitVec.toNat_and, BitVec.toNat_add,
        show (1#32 : BitVec 32).toNat = 1 by decide,
        show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : r1.toNat + 1 < 2 ^ 32)]
      omega
    · rw [decide_eq_false hpos]
      simp only [hpos, Bool.false_eq_true, ↓reduceIte]
      rw [show ((0#32 : BitVec 32) <<< 1) + 4294967295#32 = 4294967295#32 by decide,
        BitVec.toNat_and, BitVec.toNat_add,
        show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide,
        show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      by_cases hz : r1.toNat = 0
      · rw [hz]; decide
      · have hmod : (r1.toNat + (2 ^ 32 - 1)) % 2 ^ 32 = r1.toNat - 1 := by omega
        rw [hmod, Nat.mod_eq_of_lt (by omega : r1.toNat - 1 < 16)]
        omega

private theorem useHint44_step_eq (r1 : BitVec 32) (hr1 : r1.toNat < 44) (pos : Bool) :
    ((if pos then (if r1 + 1#32 = 44#32 then 0#32 else r1 + 1#32)
      else (if r1 = 0#32 then 43#32 else r1 + 4294967295#32)).toNat : Int) =
    if pos then ((r1.toNat : Int) + 1) % (44 : Nat)
    else ((r1.toNat : Int) - 1) % (44 : Nat) := by
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz : r1 = 0#32
    · rw [ite_eq_left hz, hz]; decide
    · have htn : r1.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      rw [ite_eq_right hz, BitVec.toNat_add,
        show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide]
      have hmod : (r1.toNat + (2 ^ 32 - 1)) % 2 ^ 32 = r1.toNat - 1 := by omega
      rw [hmod]; omega
  · simp only [↓reduceIte]
    by_cases h43 : r1 + 1#32 = 44#32
    · have htn : r1.toNat = 43 := by
        have := congrArg BitVec.toNat h43
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 by decide,
          show (44#32 : BitVec 32).toNat = 44 by decide,
          Nat.mod_eq_of_lt (by omega : r1.toNat + 1 < 2 ^ 32)] at this
        omega
      rw [ite_eq_left h43, htn]; decide
    · have htn : r1.toNat ≠ 43 := by
        intro h43'; apply h43; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, h43']; decide
      rw [ite_eq_right h43, BitVec.toNat_add,
        show (1#32 : BitVec 32).toNat = 1 by decide,
        Nat.mod_eq_of_lt (by omega : r1.toNat + 1 < 2 ^ 32)]
      omega

theorem rv32UseHint44_eq_math (h : Bool) (a : BitVec 32)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) :
    ((rv32UseHint44 h a).toNat : Int) = useHint h a.toInt mldsa44.gamma2 := by
  have hdec := rv32Decomp44_eq_math a hlo hhi
  have hcq := rv32_caddq_eq a hlo hhi
  unfold useHint rv32UseHint44
  unfold rv32Decomp44 at hdec
  dsimp only [mldsa44, mldsaQ] at hdec hcq ⊢
  rw [show ((8380417 - 1) / (2 * 95232) : Nat) = 44 by decide, ← hdec]
  dsimp only
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 95231#32) 369459553#32).ushiftRight 14
  let lt44 : BitVec 32 := if r1Raw.ult 44#32 then 1#32 else 0#32
  let r1 := r1Raw &&& (0#32 - lt44)
  have hcLtQ : c.toNat < 8380417 := hcq.2.1
  have hcInt : c.toInt = (c.toNat : Int) := hcq.2.2
  clear hdec hcq hlo hhi
  cases h
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr1RawNat : r1Raw.toNat = (c.toNat + 95231) / 190464 := by
      have haddNat : (c + 95231#32).toNat = c.toNat + 95231 := by
        rw [BitVec.toNat_add, show (95231#32 : BitVec 32).toNat = 95231 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have haddInt : (c + 95231#32).toInt = (c.toNat : Int) + 95231 := by
        rw [BitVec.toInt_eq_toNat_cond, haddNat, ite_eq_left (by omega)]
        omega
      have hmulh : (rvMulh (c + 95231#32) 369459553#32).toNat =
          ((c.toNat + 95231) * 369459553) / 2 ^ 32 := by
        have hm := rvMulh_toInt (c + 95231#32) 369459553#32
        rw [haddInt, show (369459553#32 : BitVec 32).toInt = 369459553 by decide] at hm
        have hlt := (rvMulh (c + 95231#32) 369459553#32).isLt
        rw [BitVec.toInt_eq_toNat_cond] at hm
        generalize (rvMulh (c + 95231#32) 369459553#32).toNat = m at hm hlt ⊢
        generalize c.toNat = cn at hm hcLtQ ⊢
        split at hm <;> omega
      dsimp only [r1Raw]
      rw [bv32_ushiftRight_toNat, hmulh, Nat.div_div_eq_div_mul]
      exact magic_div_190464 (by omega)
    have hult44 : r1Raw.ult 44#32 = decide (r1Raw.toNat < 44) := by simp [BitVec.ult]
    have hr1Nat : r1.toNat = if r1Raw.toNat < 44 then r1Raw.toNat else 0 := by
      dsimp only [r1, lt44]
      rw [hult44]
      by_cases h44 : r1Raw.toNat < 44
      · rw [decide_eq_true h44]
        simp only [h44, ↓reduceIte]
        rw [show (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes]
      · rw [decide_eq_false h44]
        simp only [h44, Bool.false_eq_true, ↓reduceIte]
        rw [show (0#32 - 0#32 : BitVec 32) = 0#32 by decide, BitVec.and_zero]; rfl
    have hr1Lt44 : r1.toNat < 44 := by split at hr1Nat <;> omega
    have hr1RawLe : r1Raw.toNat ≤ 44 := by omega
    have hgt0 : (c - r1 * 190464#32 + 4294967295#32).ult 95232#32 =
        decide (((c - r1Raw * 190464#32) - (lt44 ^^^ 1#32)).toInt > 0) := by
      have hwrapNat : (lt44 ^^^ 1#32).toNat = if r1Raw.toNat < 44 then 0 else 1 := by
        dsimp only [lt44]
        rw [hult44]
        by_cases h44 : r1Raw.toNat < 44
        · simp [h44, show (1#32 ^^^ 1#32 : BitVec 32) = 0#32 by decide]
        · simp [h44, show (0#32 ^^^ 1#32 : BitVec 32) = 1#32 by decide]
      have hprodRaw : (r1Raw * 190464#32).toNat = r1Raw.toNat * 190464 := by
        rw [BitVec.toNat_mul, show (190464#32 : BitVec 32).toNat = 190464 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hr0Eq : ((c - r1Raw * 190464#32) - (lt44 ^^^ 1#32)).toInt =
          (c.toNat : Int) - (r1Raw.toNat : Int) * 190464 -
            (if r1Raw.toNat < 44 then (0 : Int) else 1) := by
        clear hr1RawNat hult44 hr1Nat hr1Lt44
        have hr0Raw : (c - r1Raw * 190464#32).toInt =
            (c.toNat : Int) - (r1Raw.toNat : Int) * 190464 := by
          rw [BitVec.toInt_sub, hcInt, BitVec.toInt_eq_toNat_cond, hprodRaw,
            ite_eq_left (by omega)]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        have hwrapInt : (lt44 ^^^ 1#32).toInt = if r1Raw.toNat < 44 then 0 else 1 := by
          rw [BitVec.toInt_eq_toNat_cond, hwrapNat, ite_eq_left (by split <;> omega)]
          split <;> rfl
        rw [BitVec.toInt_sub, hr0Raw, hwrapInt]
        exact Int.bmod_eq_of_le (by split <;> omega) (by split <;> omega)
      have hprod : (r1 * 190464#32).toNat = r1.toNat * 190464 := by
        rw [BitVec.toNat_mul, show (190464#32 : BitVec 32).toNat = 190464 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hsub : (c - r1 * 190464#32 + 4294967295#32).toNat =
          (2 ^ 32 + c.toNat - r1.toNat * 190464 + (2 ^ 32 - 1)) % 2 ^ 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_sub, hprod,
          show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide, Nat.mod_add_mod]
        congr 1; clear hr1RawNat hr0Eq; omega
      simp only [BitVec.ult, hsub, hr0Eq, hr1Nat,
        show (95232#32 : BitVec 32).toNat = 95232 by decide]
      exact useHint_gt0_44 c.toNat r1Raw.toNat hcLtQ hr1RawNat
    change ((if (c - r1 * 190464#32 + 4294967295#32).ult 95232#32 then
      if r1 + 1#32 = 44#32 then 0#32 else r1 + 1#32
      else if r1 = 0#32 then 43#32 else r1 + 4294967295#32).toNat : Int) =
      if ((c - r1Raw * 190464#32) - (lt44 ^^^ 1#32)).toInt > 0 then
        ((r1.toNat : Int) + 1) % (44 : Nat)
      else ((r1.toNat : Int) - 1) % (44 : Nat)
    rw [hgt0]
    have hstep := useHint44_step_eq r1 hr1Lt44
      (decide (((c - r1Raw * 190464#32) - (lt44 ^^^ 1#32)).toInt > 0))
    simpa only [decide_eq_true_eq] using hstep

/-- **FIPS 204 `UseHint` Recovery & Sparse-Hint Bridge (All 3 ML-DSA Parameter Sets):**
Connects `rv32UseHint44` & `rv32UseHint6587` directly to `MlDsaRoundingMath.useHint_makeHint_eq`
and `MlDsaRoundingMath.applySparseHints_eq_useHint_map`. -/
theorem mldsa_useHint_recovery_and_sparse (a : BitVec 32) (z : Int)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) :
    ((-(mldsa44.gamma2 : Int) ≤ z ∧ z ≤ mldsa44.gamma2) →
      ((rv32UseHint44 (makeHint z a.toInt mldsa44.gamma2) a).toNat : Int) =
        highBits (a.toInt + z) mldsa44.gamma2) ∧
    ((-(mldsa65.gamma2 : Int) ≤ z ∧ z ≤ mldsa65.gamma2) →
      ((rv32UseHint6587 (makeHint z a.toInt mldsa65.gamma2) a).toNat : Int) =
        highBits (a.toInt + z) mldsa65.gamma2) ∧
    (∀ (idxs : List Nat) (r : List Int) (g2 : Nat),
      applySparseHints idxs r g2 =
        (List.range mldsaN).map fun i => useHint (idxs.contains i) (r.getD i 0) g2) :=
  ⟨fun ⟨hz1, hz2⟩ => (rv32UseHint44_eq_math _ a hlo hhi).trans
      (useHint_makeHint_eq z a.toInt 95232 44 (by decide) (by decide) (by decide) hz1 hz2),
   fun ⟨hz1, hz2⟩ => (rv32UseHint6587_eq_math _ a hlo hhi).trans
      (useHint_makeHint_eq z a.toInt 261888 16 (by decide) (by decide) (by decide) hz1 hz2),
   applySparseHints_eq_useHint_map⟩

/-- Exact branchless RV32IM infinity-norm range check (`SLTU (v + (bound - 1)) (2 * bound - 1)`):
valid for all ML-DSA `r₀` (`bound = γ₂ - β`) and `z` (`bound = γ₁ - β`) bounds! -/
theorem rv32_rangeCheck_iff (v : BitVec 32) (bound : Nat)
    (hb1 : 0 < bound) (hb2 : bound < 2 ^ 30)
    (hv1 : -(2 ^ 30 : Int) ≤ v.toInt) (hv2 : v.toInt < 2 ^ 30) :
    (v + BitVec.ofNat 32 (bound - 1)).ult (BitVec.ofNat 32 (2 * bound - 1)) = true ↔
      -(bound : Int) < v.toInt ∧ v.toInt < (bound : Int) := by
  have hvlt := v.isLt
  have h1 : v.toInt = if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : bound - 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 2 * bound - 1 < 2 ^ 32), decide_eq_true_eq]
  split at h1
  · rw [Nat.mod_eq_of_lt (by omega : v.toNat + (bound - 1) < 2 ^ 32)]; omega
  · have hge : 2 ^ 32 - 2 ^ 30 ≤ v.toNat := by omega
    by_cases hwrap : v.toNat + (bound - 1) < 2 ^ 32
    · rw [Nat.mod_eq_of_lt hwrap]; omega
    · rw [show (v.toNat + (bound - 1)) % 2 ^ 32 = v.toNat + (bound - 1) - 2 ^ 32 by omega]; omega

/-! ## 3. Shared Relocatable `byteStepCT` Stepping Helpers -/

theorem decomp_reloc_pcStep {off k : Nat} (hoff : off < 4096) (hk : k ≤ 256) :
    (Int64.ofNat (off + k)).toBitVec.setWidth 32 = BitVec.ofNat 32 off + BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (Int64.ofNat (off + k)).toBitVec.toNat = off + k := by
    change (BitVec.ofNat 64 (off + k)).toNat = off + k
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, h64]
  rw [Nat.mod_eq_of_lt (by omega : off + k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off + k < 2 ^ 32)]

theorem decomp_reloc_pcAdd {off a b : Nat} (hoff : off < 4096) (hab : a + b ≤ 256) :
    Int64.ofBitVec (((Int64.ofNat (off + a)).toBitVec.setWidth 32 +
      BitVec.ofNat 32 b).zeroExtend 64) = Int64.ofNat (off + (a + b)) := by
  apply Int64.toBitVec.inj
  apply BitVec.eq_of_toNat_eq
  have h1 : (Int64.ofNat (off + a)).toBitVec.toNat = off + a := by
    change (BitVec.ofNat 64 (off + a)).toNat = off + a
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (Int64.ofNat (off + (a + b))).toBitVec.toNat = off + (a + b) := by
    change (BitVec.ofNat 64 (off + (a + b))).toNat = off + (a + b)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Int64.toBitVec_ofBitVec, h2]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  rw [Nat.mod_eq_of_lt (by omega : off + a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off + a + b < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off + a + b < 2 ^ 64), Nat.add_assoc]

theorem effects_all_mono {D : Type} {w : Nat} {e : Kraken.Effects D w}
    {P Q : MachineState D → Prop} (h : e.All P) (himp : ∀ s, P s → Q s) : e.All Q := by
  induction e with
  | done a => exact himp a h
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact False.elim h
  | undefined _ ih => exact fun a => ih a (h a)
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () h

theorem execStraightLineCT_split {prof : CtProfile}
    {st st1 : MachineStateCT 32} {b1 b2 : List (Nat × Instr)}
    {Q : MachineStateCT 32 → Prop}
    (h1 : execStraightLineCT Config.rv32imc prof st b1 (· = st1))
    (h2 : execStraightLineCT Config.rv32imc prof st1 b2 Q) :
    execStraightLineCT Config.rv32imc prof st (b1 ++ b2) Q := by
  induction b1 generalizing st with
  | nil => subst h1; exact h2
  | cons hd tl ih =>
    rcases hd with ⟨sz, ins⟩
    dsimp only [List.cons_append, execStraightLineCT, execDecodedCT] at h1 ⊢
    exact effects_all_mono h1 fun ms' ⟨hpc, htl⟩ => ⟨hpc, ih htl⟩

theorem step_branch_reloc_ct {subr : ByteArray} {off a sz disp : Nat}
    {rs1 rs2 : Reg} {isEq : Bool} {d : MachineData 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hoff : off < 4096) (heven : off % 2 = 0) (ha : a % 2 = 0) (hsz : a + sz ≤ 256)
    (hd : a + disp ≤ 256) (hde : disp % 2 = 0)
    (hfd : fetchDecode Config.rv32imc subr (BitVec.ofNat 32 off) (Int64.ofNat (off + a)) =
      some (sz, ⟨if isEq then .BEQ rs1 rs2 (.int64 (Int64.ofNat disp))
                  else .BNE rs1 rs2 (.int64 (Int64.ofNat disp))⟩))
    (htaken : (if isEq then d.regs.get rs1 == d.regs.get rs2
               else d.regs.get rs1 != d.regs.get rs2) = true →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr (BitVec.ofNat 32 off)) Q
        ⟨⟨d, Int64.ofNat (off + (a + disp))⟩,
         tr ++ [.fetch (BitVec.ofNat 32 off + BitVec.ofNat 32 a) sz, .branch true]⟩)
    (hfall : (if isEq then d.regs.get rs1 == d.regs.get rs2
              else d.regs.get rs1 != d.regs.get rs2) = false →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr (BitVec.ofNat 32 off)) Q
        ⟨⟨d, Int64.ofNat (off + (a + sz))⟩,
         tr ++ [.fetch (BitVec.ofNat 32 off + BitVec.ofNat 32 a) sz, .branch false]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr (BitVec.ofNat 32 off)) Q
      ⟨⟨d, Int64.ofNat (off + a)⟩, tr⟩ := by
  have hsum64 : Int64.ofNat (off + a) + Int64.ofNat disp = Int64.ofNat (off + (a + disp)) := by
    apply Int64.toBitVec.inj
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (off + a) + BitVec.ofNat 64 disp).toNat =
      (BitVec.ofNat 64 (off + (a + disp))).toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off + a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : disp < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off + a + disp < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 64), Nat.add_assoc]
  have hpc64 : Int64.ofBitVec ((Int64.ofNat (off + (a + disp))).toBitVec.setWidth 32
      |>.zeroExtend 64) = Int64.ofNat (off + (a + disp)) := by
    apply Int64.toBitVec.inj
    apply BitVec.eq_of_toNat_eq
    have h64 : (Int64.ofNat (off + (a + disp))).toBitVec.toNat = off + (a + disp) := by
      change (BitVec.ofNat 64 (off + (a + disp))).toNat = off + (a + disp)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Int64.toBitVec_ofBitVec, h64]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, h64]
    rw [Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 64)]
  have hal : ((Int64.ofNat (off + (a + disp))).toBitVec.setWidth 32).toNat % 2 = 0 := by
    rw [decomp_reloc_pcStep hoff hd, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a + disp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 32)]
    omega
  cases isEq
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfd htaken hfall
    refine byteStepCT_fetch_step hfd ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      CtProfile.bao1x, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All]
    rw [hsum64, hpc64, decomp_reloc_pcAdd hoff hsz,
      decomp_reloc_pcStep hoff (by omega : a ≤ 256)]
    cases hc : (d.regs.get rs1 != d.regs.get rs2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hfall hc
    · simp only [↓reduceIte, hal]
      exact htaken hc
  · simp only [↓reduceIte] at hfd htaken hfall
    refine byteStepCT_fetch_step hfd ?_
    unfold execDecodedCT execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      CtProfile.bao1x, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All]
    rw [hsum64, hpc64, decomp_reloc_pcAdd hoff hsz,
      decomp_reloc_pcStep hoff (by omega : a ≤ 256)]
    cases hc : (d.regs.get rs1 == d.regs.get rs2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hfall hc
    · simp only [↓reduceIte, hal]
      exact htaken hc

theorem step_jal_x0_reloc_ct {subr : ByteArray} {off a sz disp : Nat}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hoff : off < 4096) (heven : off % 2 = 0) (ha : a % 2 = 0) (hd : a + disp ≤ 256)
    (hde : disp % 2 = 0)
    (hfd : fetchDecode Config.rv32imc subr (BitVec.ofNat 32 off) (Int64.ofNat (off + a)) =
      some (sz, ⟨.JAL .x0 (.int64 (Int64.ofNat disp))⟩))
    (hnext : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr (BitVec.ofNat 32 off)) Q
      ⟨⟨d, Int64.ofNat (off + (a + disp))⟩,
       tr ++ [.fetch (BitVec.ofNat 32 off + BitVec.ofNat 32 a) sz, .jump]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr (BitVec.ofNat 32 off)) Q
      ⟨⟨d, Int64.ofNat (off + a)⟩, tr⟩ := by
  have hsum64 : Int64.ofNat (off + a) + Int64.ofNat disp = Int64.ofNat (off + (a + disp)) := by
    apply Int64.toBitVec.inj
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (off + a) + BitVec.ofNat 64 disp).toNat =
      (BitVec.ofNat 64 (off + (a + disp))).toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off + a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : disp < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off + a + disp < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 64), Nat.add_assoc]
  have hpc64 : Int64.ofBitVec ((Int64.ofNat (off + (a + disp))).toBitVec.setWidth 32
      |>.zeroExtend 64) = Int64.ofNat (off + (a + disp)) := by
    apply Int64.toBitVec.inj
    apply BitVec.eq_of_toNat_eq
    have h64 : (Int64.ofNat (off + (a + disp))).toBitVec.toNat = off + (a + disp) := by
      change (BitVec.ofNat 64 (off + (a + disp))).toNat = off + (a + disp)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Int64.toBitVec_ofBitVec, h64]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, h64]
    rw [Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 64)]
  have hal : ((Int64.ofNat (off + (a + disp))).toBitVec.setWidth 32).toNat % 2 = 0 := by
    rw [decomp_reloc_pcStep hoff hd, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a + disp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off + (a + disp) < 2 ^ 32)]
    omega
  refine byteStepCT_fetch_step hfd ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.set,
    ConstExpr.interp!, ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass,
    CtProfile.bao1x, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All]
  simp only [hsum64, hpc64, hal, ↓reduceIte, decomp_reloc_pcStep hoff (by omega : a ≤ 256),
    Kraken.Effects.All]
  exact hnext

def ver6587ShiftBlock : List (Nat × Instr) :=
  [ (4, ⟨.ANDI .x27 .ra (.int64 1)⟩), (4, ⟨.SRLI .ra .ra 1⟩) ]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
