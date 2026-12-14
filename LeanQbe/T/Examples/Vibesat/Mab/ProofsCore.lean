/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Mab.Ref
public import LeanQbe.T.Examples.Vibesat.Mab.Src
public import LeanQbe.T.Examples.Vibesat.Mab.Spec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Core Pure-Arithmetic & UCB1 Selector WP Proofs (`Vibesat.Mab.ProofsCore`)

Verifies (`<= std3`, `0` sorry):
- `vibesat_mab_ilog2_wp`: exact floor `log2(x)` (`ilog2Ref`).
- `vibesat_mab_isqrt_wp`: exact floor `⌊√x⌋` (`isqrtRef`).
- `vibesat_mab_epoch_reward_wp`: exact Kissat-MAB epoch reward (`mabEpochRewardRef`).
- `vibesat_mab_ucb1_select_wp`: exact UCB1 arm selection (`ucb1SelectRef`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Mab.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Vibesat.Mab.Ref LeanQbe.T.Examples.Vibesat.Mab.Src
open LeanQbe.T.Examples.Vibesat.Mab.Spec

local fc_grind_recipe! mab_cap56 := "ftactic => unfold mabCap56; c0_grind"
local fc_grind_recipe! mab_cap48 := "ftactic => unfold mabCap48; c0_grind"

/-! ## 1. Pure Arithmetic Helpers -/

private theorem pow2_mul_pow2 (k : Nat) : 2 ^ k * 2 ^ k = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, ← ih]; grind

private theorem mul_le_mul_of_pow (s k : Nat) (hk : k ≤ 31) (hsb : s + 2 * 2 ^ k ≤ 2 ^ 32) :
    2 * s * 2 ^ k + 4 ^ k < 2 ^ 64 := by
  have h1 : (s + 2 * 2 ^ k) * 2 ^ k ≤ 2 ^ 32 * 2 ^ k := Nat.mul_le_mul_right _ hsb
  have h2 : 2 ^ 32 * 2 ^ k ≤ 2 ^ 32 * 2 ^ 31 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
  have h3 := pow2_mul_pow2 k
  have h9 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  grind

/-! ## 2. `vibesat_mab_ilog2` WP Proof -/

public theorem vibesat_mab_ilog2_wp (Γ : Env) :
    ∀ a m Q X, mabIlog2Spec a m Q X → Func.wp Γ vibesat_mab_ilog2_body a m Q X := by
  rintro ⟨x0, ⟨⟩⟩ m Q X hQ
  dsimp only [mabIlog2Spec] at hQ
  unfold Func.wp vibesat_mab_ilog2_body
  sym =>
    fsteps_nogrp
    floop_inv
      (inv := fun (x, r, ()) => r.toNat + ilog2Ref x.toNat = ilog2Ref x0.toNat)
      (μ := fun (x, _r, ()) => x.toNat)
    · fsteps_nogrp
      · ftactic => simp
    · fsteps_nogrp
      · ftactic => c0_grind
      · ftactic =>
          have := ilog2Ref_step (show 1 < x.toNat by c0_grind)
          have := ilog2Ref_le_63 x0.isLt
          c0_grind
      · ftactic =>
          have hle1 : x.toNat ≤ 1 := by c0_grind
          have hzx : ilog2Ref x.toNat = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
            · simp [h0, ilog2Ref_zero]
            · simp [h1, ilog2Ref_one]
          have := ilog2Ref_le_63 x0.isLt
          have heq : r = BitVec.ofNat 64 (ilog2Ref x0.toNat) := by
            apply BitVec.eq_of_toNat_eq; c0_grind
          simpa [heq] using hQ

/-! ## 3. `vibesat_mab_isqrt` WP Proof -/

private def IsqrtLoop2Inv (x0 : Nat) (x res bit : BitVec 64) : Prop :=
  (bit = 0#64 ∧ res.toNat * res.toNat ≤ x0 ∧ x0 < (res.toNat + 1) * (res.toNat + 1)) ∨
  (∃ s k : Nat, k ≤ 31 ∧ bit.toNat = 4 ^ k ∧ res.toNat = 2 * s * 2 ^ k ∧
    x0 = s * s + x.toNat ∧ x.toNat < 4 * s * 2 ^ k + 4 * 4 ^ k ∧ s + 2 * 2 ^ k ≤ 2 ^ 32)

private theorem isqrt_sq_succ (s b : Nat) :
    (s + b) * (s + b) = s * s + (2 * s * b + b * b) := by grind

private theorem isqrt_loop2_step_ge {x0 : Nat} {x res bit : BitVec 64}
    {s k : Nat} (hk : k ≤ 31) (hbit : bit.toNat = 4 ^ k) (hres : res.toNat = 2 * s * 2 ^ k)
    (hx0 : x0 = s * s + x.toNat) (hxlt : x.toNat < 4 * s * 2 ^ k + 4 * 4 ^ k)
    (hsb : s + 2 * 2 ^ k ≤ 2 ^ 32) (hge : (res + bit).toNat ≤ x.toNat) :
    IsqrtLoop2Inv x0 (x - (res + bit)) ((res >>> (1#64)) + bit) (bit >>> (2#64)) := by
  have h2k_sq : 2 ^ k * 2 ^ k = 4 ^ k := pow2_mul_pow2 k
  have hsum_lt := mul_le_mul_of_pow s k hk hsb
  have hcand_nat : (res + bit).toNat = 2 * s * 2 ^ k + 4 ^ k := by c0_grind
  have hx'_nat : (x - (res + bit)).toNat = x.toNat - (2 * s * 2 ^ k + 4 ^ k) := by c0_grind
  have hr1_nat : (res >>> (1#64)).toNat = s * 2 ^ k := by c0_grind
  have hres'_nat : ((res >>> (1#64)) + bit).toNat = (s + 2 ^ k) * 2 ^ k := by
    rw [BitVec.toNat_add, hr1_nat, hbit, Nat.mod_eq_of_lt (by grind), Nat.add_mul, h2k_sq]
  cases k with
  | zero =>
    left
    have hbit' : bit >>> (2#64) = 0#64 := by apply BitVec.eq_of_toNat_eq; c0_grind
    simp only [Nat.pow_zero, Nat.mul_one] at *
    have := isqrt_sq_succ s 1; have := isqrt_sq_succ s 2
    exact ⟨hbit', by grind, by grind⟩
  | succ k' =>
    right
    have h2s : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4s : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2sq : 2 ^ k' * 2 ^ k' = 4 ^ k' := pow2_mul_pow2 k'
    refine ⟨s + 2 ^ (k' + 1), k', by omega, by c0_grind, ?_, ?_, ?_, by omega⟩
    · rw [hres'_nat, h2s]; grind
    · rw [hx'_nat]; have := isqrt_sq_succ s (2 ^ (k' + 1)); grind
    · rw [hx'_nat]
      have : 4 * (s + 2 ^ (k' + 1)) * 2 ^ k' = 2 * s * 2 ^ (k' + 1) + 2 * 4 ^ (k' + 1) := by
        rw [Nat.mul_add, Nat.add_mul, h2s, h4s, ← h2sq]; grind
      grind

private theorem isqrt_loop2_step_lt {x0 : Nat} {x res bit : BitVec 64}
    {s k : Nat} (hk : k ≤ 31) (hbit : bit.toNat = 4 ^ k) (hres : res.toNat = 2 * s * 2 ^ k)
    (hx0 : x0 = s * s + x.toNat) (hsb : s + 2 * 2 ^ k ≤ 2 ^ 32)
    (hlt : x.toNat < (res + bit).toNat) :
    IsqrtLoop2Inv x0 x (res >>> (1#64)) (bit >>> (2#64)) := by
  have hsum_lt := mul_le_mul_of_pow s k hk hsb
  have hcand_nat : (res + bit).toNat = 2 * s * 2 ^ k + 4 ^ k := by c0_grind
  have hr1_nat : (res >>> (1#64)).toNat = s * 2 ^ k := by c0_grind
  cases k with
  | zero =>
    left
    have hbit' : bit >>> (2#64) = 0#64 := by apply BitVec.eq_of_toNat_eq; c0_grind
    simp only [Nat.pow_zero, Nat.mul_one] at *
    have := isqrt_sq_succ s 1
    exact ⟨hbit', by grind, by grind⟩
  | succ k' =>
    right
    have h2s : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4s : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨s, k', by omega, by c0_grind, ?_, hx0, by grind, by omega⟩
    rw [hr1_nat, h2s]; grind

private theorem isqrt_loop2_nz {x0 : Nat} {x res b : BitVec 64}
    (h : IsqrtLoop2Inv x0 x res b) (hne : b ≠ 0#64) :
    ∃ s k : Nat, k ≤ 31 ∧ b.toNat = 4 ^ k ∧ res.toNat = 2 * s * 2 ^ k ∧
      x0 = s * s + x.toNat ∧ x.toNat < 4 * s * 2 ^ k + 4 * 4 ^ k ∧ s + 2 * 2 ^ k ≤ 2 ^ 32 :=
  h.resolve_left (fun hl => hne hl.1)

public theorem vibesat_mab_isqrt_wp (Γ : Env) :
    ∀ a m Q X, mabIsqrtSpec a m Q X → Func.wp Γ vibesat_mab_isqrt_body a m Q X := by
  rintro ⟨x0, ⟨⟩⟩ m Q X hQ
  dsimp only [mabIsqrtSpec] at hQ
  unfold Func.wp vibesat_mab_isqrt_body
  sym =>
    fsteps_nogrp
    floop_inv
      (inv := fun (bit, ()) => (bit = 0#64 ∧ x0 = 0#64) ∨
        ∃ k : Nat, k ≤ 31 ∧ bit.toNat = 4 ^ k ∧ x0.toNat < 4 * 4 ^ k)
      (μ := fun (bit, ()) => bit.toNat)
    · fsteps_nogrp
      · ftactic => exact Or.inr ⟨31, Nat.le_refl _, by decide, by have := x0.isLt; omega⟩
    · fsteps_nogrp
      · ftactic => c0_grind
      · ftactic =>
          rcases ‹_ ∨ _› with ⟨rfl, _⟩ | ⟨k, hk, hbit, _⟩
          · c0_grind
          · cases k with
            | zero =>
              simp only [Nat.pow_zero] at hbit
              exact Or.inl ⟨by apply BitVec.eq_of_toNat_eq; c0_grind,
                by apply BitVec.eq_of_toNat_eq; c0_grind⟩
            | succ k' =>
              have h4s : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
              exact Or.inr ⟨k', by omega, by c0_grind, by c0_grind⟩
      · floop_inv
          (inv := fun (x, res, b, ()) => IsqrtLoop2Inv x0.toNat x res b)
          (μ := fun (_x, _res, b, ()) => b.toNat)
        · fsteps_nogrp
          · ftactic =>
              rcases ‹_ ∨ _› with ⟨rfl, rfl⟩ | ⟨k, hk, hbit, hlt⟩
              · exact Or.inl ⟨rfl, by simp, by simp⟩
              · refine Or.inr ⟨0, k, hk, hbit, by simp, by simp, by simpa using hlt, ?_⟩
                have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
                omega
        · fsteps_nogrp
          · fjoin_same (fun (x', res', ()) =>
              IsqrtLoop2Inv x0.toNat x' res' (b >>> (2#64)))
            · fsteps_nogrp
              · ftactic =>
                  obtain ⟨_, k, _, hb, _, _, _, _⟩ :=
                    isqrt_loop2_nz ‹IsqrtLoop2Inv x0.toNat x res b› ‹¬b = 0›
                  have : 0 < 4 ^ k := Nat.pow_pos (by decide); c0_grind
              · ftactic => assumption
            · fsteps_nogrp
              · ftactic =>
                  obtain ⟨_, _, hk, hb, hr, hx0, hxlt, hsb⟩ :=
                    isqrt_loop2_nz ‹IsqrtLoop2Inv x0.toNat x res b› ‹¬b = 0›
                  exact isqrt_loop2_step_ge hk hb hr hx0 hxlt hsb (by c0_grind)
              · ftactic =>
                  obtain ⟨_, _, hk, hb, hr, hx0, _, hsb⟩ :=
                    isqrt_loop2_nz ‹IsqrtLoop2Inv x0.toNat x res b› ‹¬b = 0›
                  exact isqrt_loop2_step_lt hk hb hr hx0 hsb (by c0_grind)
          · ftactic =>
              rcases ‹IsqrtLoop2Inv _ _ _ _› with ⟨_, hl, hu⟩ | ⟨_, k, _, hb, _, _, _, _⟩
              · have hr := isqrtRef_unique hl hu
                have heq : res = BitVec.ofNat 64 (isqrtRef x0.toNat) := by
                  apply BitVec.eq_of_toNat_eq; c0_grind
                simpa [heq] using hQ
              · have : 0 < 4 ^ k := Nat.pow_pos (by decide); c0_grind

/-! ## 4. `vibesat_mab_epoch_reward` WP Proof -/

private theorem epoch_denom_toNat {c : BitVec 64} (hc_le : c.toNat ≤ mabCap56) :
    (c * (BitVec.ofNat 64 (ilog2Ref (c + 2).toNat) + 1)).toNat =
      c.toNat * (ilog2Ref (c.toNat + 2) + 1) := by
  have hc2 : (c + 2).toNat = c.toNat + 2 := by unfold mabCap56 at hc_le; c0_grind
  have hlg_le : ilog2Ref (c.toNat + 2) ≤ 63 := by rw [← hc2]; exact ilog2Ref_le_63 (c + 2).isLt
  have hlg_nat : (BitVec.ofNat 64 (ilog2Ref (c + 2).toNat) + 1).toNat =
      ilog2Ref (c.toNat + 2) + 1 := by rw [hc2]; c0_grind
  rw [BitVec.toNat_mul, hlg_nat, Nat.mod_eq_of_lt]
  have := Nat.mul_le_mul hc_le (show ilog2Ref (c.toNat + 2) + 1 ≤ 64 by omega)
  unfold mabCap56 at this; omega

public theorem vibesat_mab_epoch_reward_wp (Γ : Env)
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec) :
    ∀ a m Q X, mabEpochRewardSpec a m Q X →
      Func.wp Γ vibesat_mab_epoch_reward_body a m Q X := by
  rintro ⟨bumped, confls, ⟨⟩⟩ m Q X hQ
  dsimp only [mabEpochRewardSpec] at hQ
  unfold Func.wp vibesat_mab_epoch_reward_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hres : mabEpochRewardRef bumped.toNat confls.toNat = 0 := by
          simp [mabEpochRewardRef, show confls.toNat = 0 by c0_grind]
        simpa [hres] using hQ
    · ftactic => have hcnz : confls.toNat ≠ 0 := by c0_grind
      fjoin_same (fun (c, ()) => c.toNat = min confls.toNat mabCap56)
      · fsteps_nogrp
        fcall hLog
        ftactic =>
          have hc_le : c.toNat ≤ mabCap56 := by c0_grind
          have hc_pos : 0 < c.toNat := by unfold mabCap56 at *; omega
          have hdnz : c.toNat * (ilog2Ref (c.toNat + 2) + 1) ≠ 0 :=
            Nat.mul_ne_zero (by omega) (by omega)
        fsteps_nogrp
        · ftactic =>
            have hc2_mod : (c.toNat + 2) % 2 ^ 64 = (c + 2).toNat := by
              rw [BitVec.toNat_add]; rfl
            have hd := congrArg BitVec.toNat ‹c * _ = 0›
            rw [hc2_mod, epoch_denom_toNat hc_le] at hd
            exact absurd hd hdnz
        · fjoin_same (fun (b, ()) => b.toNat = min bumped.toNat mabCap48)
          · fsteps_nogrp
            · ftactic =>
                have hc_eq : c.toNat = min confls.toNat mabCap56 := by assumption
                have hb_eq : b.toNat = min bumped.toNat mabCap48 := by assumption
                have hb_le : b.toNat ≤ mabCap48 := by omega
                have hsh : (b <<< (16 : Nat)).toNat = b.toNat * 65536 := by
                  unfold mabCap48 at hb_le; c0_grind
                have hdiv : (b <<< (16 : Nat)) /
                    (c * (BitVec.ofNat 64 (ilog2Ref (c + 2).toNat) + 1)) =
                    BitVec.ofNat 64 (mabEpochRewardRef bumped.toNat confls.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_udiv, hsh, epoch_denom_toNat hc_le]
                  unfold mabEpochRewardRef
                  simp only [beq_false_of_ne hcnz, beq_false_of_ne hdnz, Bool.false_eq_true,
                    ↓reduceIte, ← hc_eq, ← hb_eq, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt]
                  have := Nat.div_le_self (b.toNat * 65536)
                    (c.toNat * (ilog2Ref (c.toNat + 2) + 1))
                  unfold mabCap48 at hb_le; omega
                rw [hdiv]; exact hQ
          · fsteps_nogrp
            all_goals frecipe mab_cap48
      · fsteps_nogrp
        all_goals frecipe mab_cap56

/-! ## 5. `vibesat_mab_ucb1_select` WP Proof -/

private theorem firstUnpulledAux_eq_of_all_nz {puls : List (BitVec 64)} {n idx : Nat}
    (hle : idx ≤ n) (hnz : ∀ j < idx, (puls.map BitVec.toNat)[j]?.getD 0 ≠ 0) :
    firstUnpulledAux (puls.map BitVec.toNat) n 0 =
      firstUnpulledAux (puls.map BitVec.toNat) n idx := by
  induction idx with
  | zero => rfl
  | succ k ih =>
    rw [ih (by omega) (fun j hj => hnz j (by omega))]
    conv => lhs; unfold firstUnpulledAux
    simp only [show k < n by omega, ↓reduceIte, beq_false_of_ne (hnz k (by omega)),
      Bool.false_eq_true]

private theorem ucb1_sub_allOnes (e : BitVec 64) :
    (~~~(0 : BitVec 64)).toNat = 2 ^ 64 - 1 ∧
    ((~~~(0 : BitVec 64)) - e).toNat = 2 ^ 64 - 1 - e.toNat := by
  have hn0 : (~~~(0 : BitVec 64)).toNat = 2 ^ 64 - 1 := by simp
  have := e.isLt
  exact ⟨hn0, by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hn0]; omega)), hn0]⟩

private theorem ucb1_sat_hi {m e : BitVec 64} {score : Nat}
    (hscore : score = min (2 ^ 64 - 1) (m.toNat + e.toNat))
    (h : ((~~~(0 : BitVec 64)) - e).toNat < m.toNat) :
    (~~~(0 : BitVec 64)).toNat = score := by
  obtain ⟨hn0, hsub⟩ := ucb1_sub_allOnes e
  subst hscore; have := m.isLt; rw [hsub] at h; rw [hn0]; omega

private theorem ucb1_sat_lo {m e : BitVec 64} {score : Nat}
    (hscore : score = min (2 ^ 64 - 1) (m.toNat + e.toNat))
    (h : ¬(((~~~(0 : BitVec 64)) - e).toNat < m.toNat)) :
    (m + e).toNat = score := by
  obtain ⟨_, hsub⟩ := ucb1_sub_allOnes e
  subst hscore; have := e.isLt; have := m.isLt
  rw [hsub] at h; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ucb1ArmScoreRef_eq (r p total cQ16 logN meanN sqN explN : Nat)
    (hlog : logN = ilog2Ref (min total mabCap56 + 1) + 1)
    (hmean : meanN = r / p)
    (hsq : sqN = isqrtRef ((logN * 1048576) / p))
    (hexpl : explN = if cQ16 > 0xFFFFFFFF then 0 else (cQ16 * sqN) / 1024) :
    ucb1ArmScoreRef r p total cQ16 = min (2 ^ 64 - 1) (meanN + explN) := by
  unfold ucb1ArmScoreRef; subst hlog hmean hsq hexpl; rfl

private theorem ucb1ArgmaxAux_step_true {rm pm : List Nat}
    {n total cQ16 k ba bv scN : Nat} (hlt : k < n)
    (hsc : scN = ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16)
    (hcond : k = 0 ∨ bv < scN) :
    ucb1ArgmaxAux rm pm n total cQ16 k ba bv =
      ucb1ArgmaxAux rm pm n total cQ16 (k + 1) k scN := by
  conv => lhs; unfold ucb1ArgmaxAux
  have hcond_b :
      ((k == 0) ||
        decide (ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16 > bv)) = true := by
    rw [← hsc]
    rcases hcond with rfl | hgt
    · rfl
    · rw [decide_eq_true (show scN > bv from hgt), Bool.or_true]
  simp only [hlt, ↓reduceIte, hcond_b]
  rw [← hsc]

private theorem ucb1ArgmaxAux_step_false {rm pm : List Nat}
    {n total cQ16 k ba bv scN : Nat} (hlt : k < n)
    (hsc : scN = ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16)
    (hkne : k ≠ 0) (hle : ¬(bv < scN)) :
    ucb1ArgmaxAux rm pm n total cQ16 k ba bv =
      ucb1ArgmaxAux rm pm n total cQ16 (k + 1) ba bv := by
  conv => lhs; unfold ucb1ArgmaxAux
  have hcond_f :
      ((k == 0) ||
        decide (ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16 > bv)) = false := by
    rw [← hsc, beq_false_of_ne hkne, decide_eq_false hle]; rfl
  simp only [hlt, ↓reduceIte, hcond_f, Bool.false_eq_true]

private c0_subexpr! ucb1Phase2Sub from vibesat_mab_ucb1_select_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

local fc_grind_recipe! mab_pul_nz := "
  ftactic =>
    intro h0; exact hall_nz k.toNat ‹_›
      (by simp [List.getElem?_eq_getElem (by omega : k.toNat < puls.length), h0])
"

private theorem ucb1_phase2_wp {Γ : Env}
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec)
    (hSqrt : Γ.Has "vibesat_mab_isqrt" mabIsqrtSpec)
    {rewPtr pulPtr nArms total cQ16 : BitVec 64}
    {rews puls : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hrl : nArms.toNat ≤ rews.length) (hpl : nArms.toNat ≤ puls.length)
    (hnb : nArms.toNat < 2 ^ 60) (hnz_n : nArms.toNat ≠ 0)
    (hall_nz : ∀ j < nArms.toNat, ((puls.map BitVec.toNat)[j]?.getD 0) ≠ 0)
    (hfu_none : firstUnpulledAux (puls.map BitVec.toNat) nArms.toNat 0 = none)
    (hm : (array (t := i64) rewPtr rews ⋆ array (t := i64) pulPtr puls ⋆ R) m)
    (hQ : Q (BitVec.ofNat 64
        (ucb1SelectRef (rews.map BitVec.toNat) (puls.map BitVec.toNat)
          nArms.toNat total.toNat cQ16.toNat), ()) m) :
    wp Γ Q X (ucb1Phase2Sub rewPtr pulPtr nArms total cQ16) m := by
  let rm := rews.map BitVec.toNat
  let pm := puls.map BitVec.toNat
  unfold ucb1Phase2Sub
  sym =>
    fjoin_same (fun (tcap, ()) => tcap.toNat = min total.toNat mabCap56)
    · fsteps_nogrp
      fcall hLog
      ftactic =>
        have htcap : tcap.toNat = min total.toNat mabCap56 := by assumption
        have ht1 : (tcap + 1).toNat = min total.toNat mabCap56 + 1 := by
          unfold mabCap56 at *; c0_grind
        have hlog_le : ilog2Ref (tcap + 1).toNat ≤ 63 := ilog2Ref_le_63 (tcap + 1).isLt
        let logBv : BitVec 64 := BitVec.ofNat 64 (ilog2Ref (tcap + 1).toNat) + 1
        have hlog_nat : logBv.toNat = ilog2Ref (min total.toNat mabCap56 + 1) + 1 := by
          dsimp only [logBv]; rw [← ht1]; c0_grind
        have hlog_le64 : logBv.toNat ≤ 64 := by rw [hlog_nat, ← ht1]; omega
      fsteps_nogrp
      floop_inv
        (inv := fun (k, ba, bv, ()) => k.toNat ≤ nArms.toNat ∧ ba.toNat < nArms.toNat ∧
          ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat k.toNat ba.toNat bv.toNat =
          ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat 0 0 0)
        (μ := fun (k, _ba, _bv, ()) => nArms.toNat - k.toNat)
      · fsteps_nogrp
        · ftactic => exact ⟨Nat.zero_le _, by c0_grind, rfl⟩
      · fsteps_nogrp
        · frecipe mab_pul_nz
        · frecipe mab_pul_nz
        · fcall hSqrt
          ftactic =>
            have hk_lt : k.toNat < nArms.toNat := by assumption
            have hk_rl : k.toNat < rews.length := by omega
            have hk_pl : k.toNat < puls.length := by omega
            have hsh20 : (logBv <<< (20 : Nat)).toNat = logBv.toNat * 1048576 := by c0_grind
            let sqNat := isqrtRef ((logBv <<< (20 : Nat)) / puls[k.toNat]).toNat
            have hsq_le : sqNat ≤ 8192 := by
              have hnum_le : ((logBv <<< (20 : Nat)) / puls[k.toNat]).toNat ≤ 67108864 := by
                rw [BitVec.toNat_udiv, hsh20]
                have := Nat.div_le_self (logBv.toNat * 1048576) (puls[k.toNat]).toNat
                omega
              have ⟨hl, _⟩ := isqrtRef_bounds ((logBv <<< (20 : Nat)) / puls[k.toNat]).toNat
              by_cases hgt : 8192 < sqNat
              · have := Nat.mul_le_mul hgt hgt; dsimp only [sqNat] at this; omega
              · omega
            have hsq_eq : sqNat = isqrtRef ((logBv.toNat * 1048576) / (puls[k.toNat]).toNat) := by
              dsimp only [sqNat]; rw [BitVec.toNat_udiv, hsh20]
          fjoin_same (fun (expl, ()) => expl.toNat =
            if cQ16.toNat > 0xFFFFFFFF then 0 else (cQ16.toNat * sqNat) / 1024)
          · fjoin_same (fun (sc, ()) => sc.toNat =
              ucb1ArmScoreRef (rm[k.toNat]?.getD 0) (pm[k.toNat]?.getD 0)
                total.toNat cQ16.toNat)
            · fjoin_same (fun (ba', bv', ()) => ba'.toNat < nArms.toNat ∧
                ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat
                  (k.toNat + 1) ba'.toNat bv'.toNat =
                ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat 0 0 0)
              · fsteps_nogrp
                · ftactic => c0_grind
                · ftactic =>
                    exact ⟨by c0_grind, ‹_›,
                      by rw [show (k + 1).toNat = k.toNat + 1 by c0_grind]; assumption⟩
              · ftactic =>
                  have hsc : sc.toNat = ucb1ArmScoreRef (rm[k.toNat]?.getD 0)
                      (pm[k.toNat]?.getD 0) total.toNat cQ16.toNat := by assumption
                  have harg_eq : ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat
                      k.toNat ba.toNat bv.toNat =
                      ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat 0 0 0 := by
                    assumption
                fsteps_nogrp
                · ftactic =>
                    exact ⟨hk_lt, by
                      rw [← ucb1ArgmaxAux_step_true hk_lt hsc (Or.inl (by c0_grind)), harg_eq]⟩
                · ftactic =>
                    exact ⟨hk_lt, by
                      rw [← ucb1ArgmaxAux_step_true hk_lt hsc (Or.inr ‹_›), harg_eq]⟩
                · ftactic =>
                    exact ⟨‹ba.toNat < _›, by
                      rw [← ucb1ArgmaxAux_step_false hk_lt hsc (by c0_grind) ‹_›, harg_eq]⟩
            · ftactic =>
                rename_i Jsc hJsc
                have hrm_k : rm[k.toNat]?.getD 0 = (rews[k.toNat]'hk_rl).toNat := by
                  simp [rm, List.getElem?_eq_getElem hk_rl]
                have hpm_k : pm[k.toNat]?.getD 0 = (puls[k.toNat]'hk_pl).toNat := by
                  simp [pm, List.getElem?_eq_getElem hk_pl]
                have hsc_def := ucb1ArmScoreRef_eq
                  (rm[k.toNat]?.getD 0) (pm[k.toNat]?.getD 0) total.toNat cQ16.toNat
                  logBv.toNat (rews[k.toNat]'hk_rl / puls[k.toNat]'hk_pl).toNat sqNat expl.toNat
                  hlog_nat (by rw [BitVec.toNat_udiv, hrm_k, hpm_k])
                  (by rw [hpm_k]; exact hsq_eq) ‹_›
                dsimp only [wp, Op.wp, OpCode.wp, liftCmp, lift1, lift2, vals, Arg.val,
                  CmpOp.evalBits, Ty.hasFloat]
                refine ⟨fun hgt => hJsc _ ?_, fun hle => hJsc _ ?_⟩
                · simp only [BitVec.ult, decide_eq_true_eq] at hgt
                  exact ucb1_sat_hi hsc_def hgt
                · simp only [BitVec.ult, decide_eq_false_iff_not] at hle
                  exact ucb1_sat_lo hsc_def hle
          · fsteps_nogrp
            · ftactic => c0_grind
            · ftactic =>
                have hle : ¬(0xFFFFFFFF < cQ16.toNat) := by c0_grind
                simp only [hle, ↓reduceIte]
                have hmul_lt : cQ16.toNat * sqNat < 2 ^ 64 := by
                  have := Nat.mul_le_mul (by omega : cQ16.toNat ≤ 0xFFFFFFFF) hsq_le; omega
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat]
                have hsq_mod :
                    isqrtRef ((logBv <<< (20 : Nat)) / puls[k.toNat]).toNat % 2 ^ 64 =
                      sqNat := Nat.mod_eq_of_lt (by omega)
                dsimp only [logBv] at hsq_mod
                rw [hsq_mod, Nat.mod_eq_of_lt hmul_lt, Nat.shiftRight_eq_div_pow]
        · ftactic =>
            have hk_eq : k.toNat = nArms.toNat := by omega
            have harg_eq : ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat
                k.toNat ba.toNat bv.toNat =
                ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat 0 0 0 := by assumption
            have hba_eq : ba.toNat = ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat := by
              unfold ucb1SelectRef
              dsimp only [rm, pm] at harg_eq ⊢
              simp only [beq_false_of_ne hnz_n, Bool.false_eq_true, ↓reduceIte, hfu_none]
              rw [← harg_eq, hk_eq]
              unfold ucb1ArgmaxAux; simp only [Nat.lt_irrefl, ↓reduceIte]
            have hbv : ba = BitVec.ofNat 64
                (ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [← hba_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ba.isLt]
            simpa [rm, pm, hbv] using hQ
    · fsteps_nogrp
      all_goals frecipe mab_cap56

public theorem vibesat_mab_ucb1_select_wp (Γ : Env)
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec)
    (hSqrt : Γ.Has "vibesat_mab_isqrt" mabIsqrtSpec) :
    ∀ a m Q X, mabUcb1SelectSpec a m Q X →
      Func.wp Γ vibesat_mab_ucb1_select_body a m Q X := by
  rintro ⟨rewPtr, pulPtr, nArms, total, cQ16, ⟨⟩⟩ m Q X ⟨rews, puls, R, hrl, hpl, hnb, hm, hQ⟩
  let rm := rews.map BitVec.toNat
  let pm := puls.map BitVec.toNat
  unfold Func.wp vibesat_mab_ucb1_select_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hsel : ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat = 0 := by
          simp [ucb1SelectRef, show nArms.toNat = 0 by wnf_omega]
        simpa [rm, pm, hsel] using hQ
    · ftactic => have hnz_n : nArms.toNat ≠ 0 := by wnf_omega
      floop_inv
        (inv := fun (i, ()) => i.toNat ≤ nArms.toNat ∧ ∀ j < i.toNat, pm[j]?.getD 0 ≠ 0)
        (μ := fun (i, ()) => nArms.toNat - i.toNat)
      · fsteps_nogrp
        · ftactic => exact ⟨Nat.zero_le _, fun _ hj => by wnf_omega⟩
      · fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < nArms.toNat := by assumption
            have hi_pl : i.toNat < puls.length := by omega
            have hfu : firstUnpulledAux pm nArms.toNat 0 = some i.toNat := by
              rw [firstUnpulledAux_eq_of_all_nz (by omega) ‹∀ j < i.toNat, _›]
              have hpm0 : (puls.map BitVec.toNat)[i.toNat]?.getD 0 = 0 := by
                simp only [List.getElem?_map, List.getElem?_eq_getElem hi_pl, Option.map_some,
                  Option.getD_some, show puls[i.toNat] = 0#64 by assumption, BitVec.toNat_ofNat,
                  Nat.zero_mod]
              unfold firstUnpulledAux
              simp only [hi_lt, hpm0, beq_self_eq_true, ↓reduceIte]
            have hsel : ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat = i.toNat := by
              simp [ucb1SelectRef, beq_false_of_ne hnz_n, hfu]
            have hi_eq : i = BitVec.ofNat 64
                (ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [hsel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt]
            simpa [rm, pm, hi_eq] using hQ
        · ftactic => wnf_omega
        · ftactic =>
            have hprev : ∀ j < i.toNat, pm[j]?.getD 0 ≠ 0 := by assumption
            refine ⟨by wnf_omega, fun j hj => ?_⟩
            by_cases hjeq : j = i.toNat
            · subst hjeq
              rw [show pm[i.toNat]?.getD 0 = (puls[i.toNat]'(by omega)).toNat by
                simp [pm, List.getElem?_eq_getElem (by omega : i.toNat < puls.length)]]
              wnf_omega
            · exact hprev j (by wnf_omega)
        · ftactic =>
            have hall_nz : ∀ j < nArms.toNat, pm[j]?.getD 0 ≠ 0 := by
              have hi_eq : i.toNat = nArms.toNat := by omega
              rw [← hi_eq]; assumption
            have hfu_none : firstUnpulledAux pm nArms.toNat 0 = none := by
              rw [firstUnpulledAux_eq_of_all_nz (Nat.le_refl _) hall_nz]
              unfold firstUnpulledAux; simp only [Nat.lt_irrefl, ↓reduceIte]
            fsplit_wp (ucb1_phase2_wp hLog hSqrt hrl hpl hnb hnz_n hall_nz hfu_none hm hQ)

end LeanQbe.T.Examples.Vibesat.Mab.Proofs
