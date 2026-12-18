/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckValWp

/-!
# FrameCalc V2.8 WPs for `SLVS1` Wire Sizing & Validation (`Slvs2CheckValWp.lean`)

`Γ`-parametric FrameCalc V2.8 (`<= std3`, `0 sorry`, zero `bv_omega`, zero `sep_ac`) WP proofs for:
1. `slvs1_expected_bytes_wp` (fn 18)
2. `slvs2_scratch_bytes_wp` (fn 19)
3. `slvs2_validate_dag_wp` (fn 20)
4. `slvs2_validate_vars_wp` (fn 21)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ValWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers.Kit (ofInt32_ofBytes_toBytes4 u32_load_at_eq
  wp_join1_pure)
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ValWp (f64BitsIsFinite_of_bv_lt
  ofInt_drop4_toBytes8 ofInt_take4_toBytes8 slvs1GetU32_lt_2_32 slvs1GetU32_of_getElem_even
  slvs1GetU32_of_getElem_odd slvsKraw_scratch_bytes_v2_wp slvsKraw_validate_vars_v2_wp
  validate_dag_offG_eq)

/-! ## 1. BitVec, Alignment, `array64` U32/U64 Load, & `f64` Predicate Helpers -/

private theorem lt_of_le_ne {a b : Nat} (hle : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hle) hne

private theorem lt_of_mod64_le {a b : Nat} (hb : b ≤ 65536) (h : a < b % 2 ^ 64) : a < b := by
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb (by decide))] at h

private theorem eq_of_le_not_mod64 {a b : Nat} (hb : b ≤ 65536) (hle : a ≤ b)
    (hnot : ¬ a < b % 2 ^ 64) : a = b := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb (by decide))] at hnot
  exact Nat.le_antisymm hle (Nat.not_lt.mp hnot)

/-! ## 2. `slvs1_expected_bytes_wp` (`18`) & `slvs2_scratch_bytes_wp` (`19`) -/

public theorem slvs2_scratch_bytes_wp (Γ : Env) :
    ∀ xs m Q X, slvs2ScratchBytesSpec xs m Q X →
      Func.wp Γ slvs2_scratch_bytes.body xs m Q X :=
  slvsKraw_scratch_bytes_v2_wp Γ

#assert_std3 slvs2_scratch_bytes_wp

/-! ## 3. Header Bounds, `f64` BitVec Bridges, & FrameCalc U32 Sub-Word Helpers -/

private theorem checkHeader_bounds {ws : List (BitVec 64)} (hhdr : slvs2CheckHeader ws = true) :
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let nGuards := slvs1GetU32 ws 0 7
    let boxGdt := (flags / 2) % 2 == 1
    flags < 4 ∧
    (1 ≤ nVars ∧ nVars ≤ 2048) ∧
    (1 ≤ mEqs ∧ mEqs ≤ 2048 ∧ mEqs ≤ nVars) ∧
    (1 ≤ nNodes ∧ nNodes ≤ 65536) ∧
    nConsts ≤ 65536 ∧
    ((boxGdt = true → nGuards ≤ 2048) ∧ (boxGdt = false → nGuards = 0)) ∧
    ws.length * 8 = slvs1ExpectedBytes flags nVars mEqs nNodes nConsts nGuards ∧
    ws.length * 8 = slvs1PayloadBytesRaw flags nVars mEqs nNodes nConsts nGuards ∧
    ws.length < 2 ^ 56 := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, hlenEq, _, _⟩ := slvs2CheckHeader_sound hhdr
  change slvs1GetU32 ws 0 2 < 4 at h1
  change 1 ≤ slvs1GetU32 ws 0 3 ∧ slvs1GetU32 ws 0 3 ≤ 2048 at h2
  change 1 ≤ slvs1GetU32 ws 0 4 ∧ slvs1GetU32 ws 0 4 ≤ 2048 ∧
    slvs1GetU32 ws 0 4 ≤ slvs1GetU32 ws 0 3 at h3
  change 1 ≤ slvs1GetU32 ws 0 5 ∧ slvs1GetU32 ws 0 5 ≤ 65536 at h4
  change slvs1GetU32 ws 0 6 ≤ 65536 at h5
  change ((slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true → slvs1GetU32 ws 0 7 ≤ 2048) ∧
    ((slvs1GetU32 ws 0 2 / 2 % 2 == 1) = false → slvs1GetU32 ws 0 7 = 0) at h6
  change ws.length * 8 = slvs1ExpectedBytes (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
    (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) at hlenEq
  have hValid : slvs1ValidDims (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3) (slvs1GetU32 ws 0 4)
      (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) = true := by
    unfold slvs1ValidDims slvs1MaxVars slvs1MaxEqs slvs1MaxNodes slvs1MaxConsts slvs1MaxGuards
    by_cases hbg : ((slvs1GetU32 ws 0 2 / 2) % 2 == 1) = true
    · have := h6.1 hbg
      simp only [hbg, ↓reduceIte, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_false_iff_not]; c0_grind
    · have := h6.2 (Bool.eq_false_iff.mpr hbg)
      simp only [hbg, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_false_iff_not, bne_eq_false_iff_eq]; c0_grind
  have hRaw : ws.length * 8 = slvs1PayloadBytesRaw (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
      (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6) (slvs1GetU32 ws 0 7) := by
    rw [hlenEq]; unfold slvs1ExpectedBytes; simp only [hValid, ↓reduceIte]
  have hwsLt : ws.length < 2 ^ 56 := by
    have hngLe : slvs1GetU32 ws 0 7 ≤ 2048 := by
      by_cases hbg : (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true
      · exact h6.1 hbg
      · have := h6.2 (Bool.eq_false_iff.mpr hbg); c0_grind
    have hm8 : 8 * slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4 ≤ 8 * 2048 * 2048 :=
      Nat.mul_le_mul (by c0_grind) h3.2.1
    unfold slvs1PayloadBytesRaw slvs1Align8 slvs1HdrBytes at hRaw
    dsimp only at hRaw
    split at hRaw <;> (try split at hRaw) <;> (try split at hRaw) <;> c0_grind
  exact ⟨h1, h2, h3, h4, h5, h6, hlenEq, hRaw, hwsLt⟩

/-! ## 4. Shared Validation Helpers & `slvs2_validate_dag_wp` (`20`) -/

private theorem checkHeader_wordLen {ws : List (BitVec 64)} (hhdr : slvs2CheckHeader ws = true) :
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let nGuards := slvs1GetU32 ws 0 7
    8 + 2 * nNodes + nConsts + 2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs +
      (if flags % 2 == 1 then 0 else mEqs * mEqs) +
      (if (flags / 2) % 2 == 1 then
        nVars + (if nGuards > 0 then slvs1Align8 (4 * nGuards) / 8 else 0)
       else 0) = ws.length := by
  obtain ⟨_, _, _, _, _, _, _, hRaw, _⟩ := checkHeader_bounds hhdr
  have hAlignM := slvs1Align8_div8_mul8 (4 * slvs1GetU32 ws 0 4)
  have hAlignG := slvs1Align8_div8_mul8 (4 * slvs1GetU32 ws 0 7)
  unfold slvs1PayloadBytesRaw slvs1HdrBytes at hRaw; dsimp only at hRaw ⊢
  have h8m : 8 * slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4 =
      8 * (slvs1GetU32 ws 0 4 * slvs1GetU32 ws 0 4) := Nat.mul_assoc 8 _ _
  rw [← hAlignM, ← hAlignG, h8m] at hRaw
  by_cases hro : (slvs1GetU32 ws 0 2 % 2 == 1) = true <;>
    by_cases hbg : (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true
  · simp only [hro, hbg, ↓reduceIte] at hRaw ⊢
    by_cases hg : slvs1GetU32 ws 0 7 > 0 <;> simp only [hg, ↓reduceIte] at hRaw ⊢ <;> c0_grind
  · simp only [hro, hbg, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢; c0_grind
  · simp only [hro, hbg, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢
    by_cases hg : slvs1GetU32 ws 0 7 > 0 <;> simp only [hg, ↓reduceIte] at hRaw ⊢ <;> c0_grind
  · simp only [hro, hbg, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢; c0_grind

private theorem checkNodeWord_of_branches {ws : List (BitVec 64)} {maxOp nVars nConsts i : Nat}
    (hpad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hopLe : slvs1GetU32 ws 8 (4 * i) ≤ maxOp)
    (h0 : slvs1GetU32 ws 8 (4 * i) = 0 →
      slvs1GetU32 ws 8 (4 * i + 1) < nConsts ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0)
    (h1 : slvs1GetU32 ws 8 (4 * i) = 1 →
      slvs1GetU32 ws 8 (4 * i + 1) < nVars ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0)
    (h6 : 6 ≤ slvs1GetU32 ws 8 (4 * i) →
      slvs1GetU32 ws 8 (4 * i + 1) < i ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0)
    (hbin : slvs1GetU32 ws 8 (4 * i) ≠ 0 → slvs1GetU32 ws 8 (4 * i) ≠ 1 →
      ¬ 6 ≤ slvs1GetU32 ws 8 (4 * i) →
      slvs1GetU32 ws 8 (4 * i + 1) < i ∧ slvs1GetU32 ws 8 (4 * i + 2) < i) :
    slvs2CheckNodeWord ws maxOp nVars nConsts i = true := by
  unfold slvs2CheckNodeWord; dsimp only; change _ = true
  have hpad2 : slvs2GetU32 ws 8 (4 * i + 3) = 0 := hpad
  rw [hpad2]
  have hbad : (0 != 0 || decide (slvs2GetU32 ws 8 (4 * i) > maxOp)) = false := by
    simp only [bne_self_eq_false, Bool.false_or, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr hopLe
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  by_cases hc0 : slvs1GetU32 ws 8 (4 * i) = 0
  · simp only [show slvs2GetU32 ws 8 (4 * i) = 0 from hc0, beq_self_eq_true, ↓reduceIte]
    exact decide_eq_true (h0 hc0)
  · simp only [beq_eq_false_iff_ne.mpr (show slvs2GetU32 ws 8 (4 * i) ≠ 0 from hc0),
      Bool.false_eq_true, ↓reduceIte]
    by_cases hc1 : slvs1GetU32 ws 8 (4 * i) = 1
    · simp only [show slvs2GetU32 ws 8 (4 * i) = 1 from hc1, beq_self_eq_true, ↓reduceIte]
      exact decide_eq_true (h1 hc1)
    · simp only [beq_eq_false_iff_ne.mpr (show slvs2GetU32 ws 8 (4 * i) ≠ 1 from hc1),
        Bool.false_eq_true, ↓reduceIte]
      by_cases hc6 : 6 ≤ slvs1GetU32 ws 8 (4 * i)
      · rw [ite_eq_left (show 6 ≤ slvs2GetU32 ws 8 (4 * i) from hc6)]; exact decide_eq_true (h6 hc6)
      · rw [ite_eq_right (show ¬ 6 ≤ slvs2GetU32 ws 8 (4 * i) from hc6)]
        exact decide_eq_true (hbin hc0 hc1 hc6)

private theorem bv64_ofNat_eq_one {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 1) :
    n = 1 := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h2; exact h2

private theorem checkNodeWord_op0 {ws : List (BitVec 64)} {maxOp nVars nConsts i : Nat}
    (hnc : nConsts < 2 ^ 64) (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ maxOp)
    (h0 : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i)) = 0)
    (ha : ¬ nConsts % 2 ^ 64 ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i + 2)) = 0) :
    slvs2CheckNodeWord ws maxOp nVars nConsts i = true := by
  have hop0 := bv64_ofNat_eq_zero (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i)) (by decide)) h0
  have haLt : slvs1GetU32 ws 8 (4 * i + 1) < nConsts := by
    have := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
    rw [Nat.mod_eq_of_lt hnc, Nat.mod_eq_of_lt (by c0_grind)] at ha; c0_grind
  have hb0 := bv64_ofNat_eq_zero
    (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)) (by decide)) hb
  exact checkNodeWord_of_branches hPad hLe (fun _ => ⟨haLt, hb0⟩)
    (fun h => by c0_grind) (fun h => by c0_grind) (fun h => absurd hop0 h)

private theorem checkNodeWord_op1 {ws : List (BitVec 64)} {maxOp nVars nConsts i : Nat}
    (hnv : nVars < 2 ^ 64) (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ maxOp)
    (h1 : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i)) = 1)
    (ha : ¬ nVars % 2 ^ 64 ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i + 2)) = 0) :
    slvs2CheckNodeWord ws maxOp nVars nConsts i = true := by
  have hop1 := bv64_ofNat_eq_one (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i)) (by decide)) h1
  have haLt : slvs1GetU32 ws 8 (4 * i + 1) < nVars := by
    have := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
    rw [Nat.mod_eq_of_lt hnv, Nat.mod_eq_of_lt (by c0_grind)] at ha; c0_grind
  have hb0 := bv64_ofNat_eq_zero
    (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)) (by decide)) hb
  exact checkNodeWord_of_branches hPad hLe (fun h => by c0_grind)
    (fun _ => ⟨haLt, hb0⟩) (fun h => by c0_grind) (fun _ h => absurd hop1 h)

private theorem checkNodeWord_op6 {ws : List (BitVec 64)} {maxOp nVars nConsts i : Nat}
    (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ maxOp)
    (h6 : BitVec.toNat (6 : BitVec 64) ≤ slvs1GetU32 ws 8 (4 * i) % 2 ^ 64)
    (ha : ¬ i ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i + 2)) = 0) :
    slvs2CheckNodeWord ws maxOp nVars nConsts i = true := by
  have hop6 : 6 ≤ slvs1GetU32 ws 8 (4 * i) := by
    have hlt := slvs1GetU32_lt_2_32 ws 8 (4 * i)
    rw [Nat.mod_eq_of_lt (by c0_grind)] at h6; exact h6
  have haLt : slvs1GetU32 ws 8 (4 * i + 1) < i := by
    have := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
    rw [Nat.mod_eq_of_lt (by c0_grind)] at ha; c0_grind
  have hb0 := bv64_ofNat_eq_zero
    (Nat.lt_trans (slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)) (by decide)) hb
  exact checkNodeWord_of_branches hPad hLe (fun h => by c0_grind)
    (fun h => by c0_grind) (fun _ => ⟨haLt, hb0⟩) (fun _ _ h => absurd hop6 h)

private theorem checkNodeWord_bin {ws : List (BitVec 64)} {maxOp nVars nConsts i : Nat}
    (hPad : slvs1GetU32 ws 8 (4 * i + 3) = 0)
    (hLe : slvs1GetU32 ws 8 (4 * i) ≤ maxOp)
    (hn0 : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i)) ≠ 0)
    (hn1 : BitVec.ofNat 64 (slvs1GetU32 ws 8 (4 * i)) ≠ 1)
    (hlt6 : ¬ BitVec.toNat (6 : BitVec 64) ≤ slvs1GetU32 ws 8 (4 * i) % 2 ^ 64)
    (ha : ¬ i ≤ slvs1GetU32 ws 8 (4 * i + 1) % 2 ^ 64)
    (hb : ¬ i ≤ slvs1GetU32 ws 8 (4 * i + 2) % 2 ^ 64) :
    slvs2CheckNodeWord ws maxOp nVars nConsts i = true := by
  have hOpLt := slvs1GetU32_lt_2_32 ws 8 (4 * i)
  have hALt := slvs1GetU32_lt_2_32 ws 8 (4 * i + 1)
  have hBLt := slvs1GetU32_lt_2_32 ws 8 (4 * i + 2)
  rw [Nat.mod_eq_of_lt (by c0_grind)] at hlt6 ha hb
  exact checkNodeWord_of_branches hPad hLe
    (fun h => absurd (by rw [h]; rfl) hn0)
    (fun h => absurd (by rw [h]; rfl) hn1)
    (fun h => absurd h hlt6)
    (fun _ _ _ => ⟨by c0_grind, by c0_grind⟩)

public theorem slvs2_validate_dag_wp (Γ : Env) :
    ∀ xs m Q X, slvs2ValidateDagSpec xs m Q X →
      Func.wp Γ slvs2_validate_dag.body xs m Q X := by
  dsimp [slvs2_validate_dag]
  rintro ⟨inPtr, maxOpBV, ⟨⟩⟩ m Q X ⟨ws, R, hm, hhdr, _, hQ⟩
  have hQ3 : Q (3#64, ()) m :=
    hQ 3#64 (by decide) (by decide) (fun h => absurd h (by decide))
  have hQ0 := fun h => hQ 0#64 (by decide) (by decide) (fun _ => h)
  clear hQ
  obtain ⟨hFl, ⟨hV1, hVM⟩, ⟨hM1, hMM, hMV⟩, ⟨hN1, hNM⟩, hCM, ⟨hG1, hG0⟩,
    _, _, hwsLt⟩ := checkHeader_bounds hhdr
  have hLenGe := checkHeader_wordLen hhdr
  dsimp only at hLenGe
  let flags := slvs1GetU32 ws 0 2
  let nVars := slvs1GetU32 ws 0 3
  let mEqs := slvs1GetU32 ws 0 4
  let nNodes := slvs1GetU32 ws 0 5
  let nConsts := slvs1GetU32 ws 0 6
  let nGuards := slvs1GetU32 ws 0 7
  have hAlignM := slvs1Align8_div8_mul8 (4 * mEqs)
  have hngLe : nGuards ≤ 2048 := by
    by_cases hbg : ((flags / 2) % 2 == 1) = true
    · exact hG1 hbg
    · have := hG0 (Bool.eq_false_iff.mpr hbg); c0_grind
  let resOnlyBV : BitVec 64 := if flags % 2 == 1 then 1#64 else 0#64
  let boxGdtBV : BitVec 64 := if (flags / 2) % 2 == 1 then 1#64 else 0#64
  dsimp only [Func.wp, slvs2_validate_dag_body]
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i ld2 ld3 ld4 ld5 ld6 ld7
      dsimp only [ld2, ld3, ld4, ld5, ld6, ld7]
      have hws8 : 8 ≤ ws.length := by c0_grind
      simp only [ofInt_take4_toBytes8, ofInt_drop4_toBytes8,
        show (8 : Nat) / 8 = 1 by decide, show (16 : Nat) / 8 = 2 by decide,
        show (24 : Nat) / 8 = 3 by decide,
        slvs1GetU32_of_getElem_even (ws := ws) (k := 1) (Nat.lt_of_lt_of_le (by decide) hws8),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 1) (Nat.lt_of_lt_of_le (by decide) hws8),
        slvs1GetU32_of_getElem_even (ws := ws) (k := 2) (Nat.lt_of_lt_of_le (by decide) hws8),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 2) (Nat.lt_of_lt_of_le (by decide) hws8),
        slvs1GetU32_of_getElem_even (ws := ws) (k := 3) (Nat.lt_of_lt_of_le (by decide) hws8),
        slvs1GetU32_of_getElem_odd (ws := ws) (k := 3) (Nat.lt_of_lt_of_le (by decide) hws8),
        show 2 * 1 = 2 from rfl, show 2 * 1 + 1 = 3 from rfl,
        show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl,
        show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl]
      clear ld2 ld3 ld4 ld5 ld6 ld7
      rw [bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 0 3),
        bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 0 4),
        bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 0 5),
        bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 0 6),
        bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 0 7)]
      apply wp_join1_pure resOnlyBV; rotate_left
      · intro J hJ
        sym =>
          fsteps_nogrp
          · tactic =>
              dsimp only [resOnlyBV] at hJ
              rw [← (flag_bit1_resOnly hFl).1 (by assumption)] at hJ; exact hJ
          · tactic =>
              dsimp only [resOnlyBV] at hJ
              rw [← (flag_bit1_resOnly hFl).2 (by assumption)] at hJ; exact hJ
      intro _
      sym => fsteps_nogrp; tactic =>
      apply wp_join1_pure boxGdtBV; rotate_left
      · intro J hJ
        sym =>
          fsteps_nogrp
          · tactic =>
              dsimp only [boxGdtBV] at hJ
              rw [← (flag_bit2_boxGdt hFl).1 (by assumption)] at hJ; exact hJ
          · tactic =>
              dsimp only [boxGdtBV] at hJ
              rw [← (flag_bit2_boxGdt hFl).2 (by assumption)] at hJ; exact hJ
      intro _
      sym => fsteps_nogrp; tactic =>
      -- Loop 1: validate nodes[0..nNodes-1]
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ nNodes ∧
          ∀ j : Fin nNodes, j.val < i.toNat →
            slvs2CheckNodeWord ws maxOpBV.toNat nVars nConsts j.val = true)
        (μ := fun (i, ()) => nNodes - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      rename_i ih hiLe hNodesOk
      sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hQ3)
        · tactic =>
            rename_i hcLt ldOp ldA ldB ldPad hcPad
            have hiLt : i.toNat < nNodes := lt_of_mod64_le hNM hcLt
            have hi65 : i.toNat < 65536 := Nat.lt_of_lt_of_le hiLt hNM
            obtain ⟨h0, h1, h2, h3⟩ := bv64_node_offs i hi65
            have hwsNode : 8 + 2 * i.toNat + 1 < ws.length := by c0_grind
            have hOpEq : ldOp = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat)) := by
              dsimp only [ldOp]
              rw [ofInt_take4_toBytes8,
                slvs1GetU32_of_getElem_even (by rw [h0]; c0_grind),
                show 2 * ((64#64 + 16#64 * i).toNat / 8) = 2 * 8 + 4 * i.toNat by rw [h0]; c0_grind,
                ← slvs1GetU32_add_word]
            have hAEq : ldA = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat + 1)) :=
              u32_load_at_eq h1 (by c0_grind)
            have hBEq : ldB = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat + 2)) := by
              dsimp only [ldB]
              rw [ofInt_take4_toBytes8,
                slvs1GetU32_of_getElem_even (by c0_grind),
                show 2 * ((64#64 + 16#64 * i + 8#64).toNat / 8) =
                  2 * 8 + (4 * i.toNat + 2) by rw [h2]; c0_grind, ← slvs1GetU32_add_word]
            have hPEq : ldPad = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * i.toNat + 3)) :=
              u32_load_at_eq h3 (by c0_grind)
            have hcOp : ¬ maxOpBV.toNat < ldOp.toNat % 2 ^ 64 := by assumption
            rw [hPEq] at hcPad
            rw [hOpEq] at hcOp
            have hPad0 := bv32_ofNat_eq_zero (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat + 3)) hcPad
            have hOpLe : slvs1GetU32 ws 8 (4 * i.toNat) ≤ maxOpBV.toNat := by
              have hlt32 := slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat)
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
                Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide))] at hcOp
              exact Nat.not_lt.mp hcOp
            apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
              (Inv := fun _ => slvs2CheckNodeWord ws maxOpBV.toNat nVars nConsts i.toNat = true)
            · intro _ _ hCheck
              obtain ⟨hi1, hiDec, hiLe'⟩ := slvsKraw_bv64_step hiLt hNM
              sym =>
                fsteps_nogrp
                · tactic => exact hiDec
                · tactic =>
                    refine ⟨rfl, hiLe', fun j hj => ?_⟩
                    rw [hi1] at hj
                    by_cases hjeq : j.val = i.toNat
                    · rw [hjeq]; exact hCheck
                    · exact hNodesOk j (lt_of_le_ne hj hjeq)
            · intro J1 hJ1
              rw [hOpEq, hAEq, hBEq,
                bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat)),
                bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat + 1)),
                bv32_setWidth64_ofNat _ (slvs1GetU32_lt_2_32 ws 8 (4 * i.toNat + 2))]
              clear h0 h1 h2 h3 hOpEq hAEq hBEq hPEq hwsNode
              sym =>
                fsteps
                all_goals try (ftactic => exact hQ3)
                · tactic =>
                    exact hJ1 () (checkNodeWord_op0 (Nat.lt_of_le_of_lt hCM (by decide : 65536 < 2
                      ^ 64))
                      hPad0 hOpLe (by assumption) (by assumption) (by assumption))
                · tactic =>
                    exact hJ1 () (checkNodeWord_op1 (Nat.lt_of_le_of_lt hVM (by decide : 2048 < 2 ^
                      64))
                      hPad0 hOpLe (by assumption) (by assumption) (by assumption))
                · tactic =>
                    exact hJ1 () (checkNodeWord_op6 hPad0 hOpLe
                      (by assumption) (by assumption) (by assumption))
                · tactic =>
                    exact hJ1 () (checkNodeWord_bin hPad0 hOpLe
                      (by assumption) (by assumption) (by assumption)
                      (by assumption) (by assumption))
        tactic =>
          have hiEq : i.toNat = nNodes := eq_of_le_not_mod64 hNM hiLe hc
          have hAllNodes : (List.finRange nNodes).all
              (fun j => slvs2CheckNodeWord ws maxOpBV.toNat nVars nConsts j.val) = true :=
            allFin_of_forall _ fun j => hNodesOk j (by rw [hiEq]; exact j.isLt)
          clear hc hiEq ih hiLe hNodesOk i
          -- Loop 2: validate consts[0..nConsts-1]
          floop_inv
            (inv := fun (k, ()) ml2 =>
              ml2 = m ∧ k.toNat ≤ nConsts ∧
              ∀ j : Fin nConsts, j.val < k.toNat →
                f64BitsIsFinite (ws.getD (8 + 2 * nNodes + j.val) 0#64) = true)
            (μ := fun (k, ()) => nConsts - k.toNat)
          · fjump
            exact ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
          rename_i ih2 hkLe hConstsOk
          sym =>
            fsteps_nogrp
            all_goals try (ftactic => exact hQ3)
            · tactic =>
                have hkLt : k.toNat < nConsts := lt_of_mod64_le hCM (by assumption)
                exact (slvsKraw_bv64_step hkLt hCM).2.1
            · tactic =>
                have hkLt : k.toNat < nConsts := lt_of_mod64_le hCM (by assumption)
                obtain ⟨hk1, _, hkLe'⟩ := slvsKraw_bv64_step hkLt hCM
                have hIdx := bv64_const_idx_eq hNM (Nat.lt_of_lt_of_le hkLt hCM)
                have hwsC : 8 + 2 * nNodes + k.toNat < ws.length := by c0_grind
                have hFin : f64BitsIsFinite (ws.getD (8 + 2 * nNodes + k.toNat) 0#64) = true := by
                  have hget : ws.getD (8 + 2 * nNodes + k.toNat) 0#64 =
                      ws[8 + 2 * nNodes + k.toNat]'hwsC := by
                    simp [List.getD, hwsC]
                  rw [hget]; apply f64BitsIsFinite_of_bv_lt
                  have hlt : (((ws[(64 + 16 % 2 ^ 64 * (nNodes % 2 ^ 64) +
                      8 % 2 ^ 64 * k.toNat) % 2 ^ 64 / 8]'(by rw [hIdx]; exact hwsC)) >>> 52#64) &&&
                      2047#64).toNat < 2047 := by assumption
                  have hwsEq : ws[(64 + 16 % 2 ^ 64 * (nNodes % 2 ^ 64) +
                      8 % 2 ^ 64 * k.toNat) % 2 ^ 64 / 8]'(by rw [hIdx]; exact hwsC) =
                      ws[8 + 2 * nNodes + k.toNat]'hwsC := by congr 1
                  rwa [hwsEq] at hlt
                refine ⟨rfl, hkLe', fun j hj => ?_⟩
                rw [hk1] at hj
                by_cases hjeq : j.val = k.toNat
                · rw [hjeq]; exact hFin
                · exact hConstsOk j (lt_of_le_ne hj hjeq)
            tactic =>
              have hkEq : k.toNat = nConsts := eq_of_le_not_mod64 hCM hkLe hc
              have hAllConsts : (List.finRange nConsts).all
                  (fun j => f64BitsIsFinite (ws.getD (8 + 2 * nNodes + j.val) 0#64)) = true :=
                allFin_of_forall _ fun j => hConstsOk j (by rw [hkEq]; exact j.isLt)
              clear hc hkEq ih2 hkLe hConstsOk k
              -- Loop 3: validate eq_roots[0..mEqs-1]
              have hMM65 : mEqs ≤ 65536 := Nat.le_trans hMM (by decide)
              floop_inv
                (inv := fun (r, ()) ml3 =>
                  ml3 = m ∧ r.toNat ≤ mEqs ∧
                  ∀ j : Fin mEqs, j.val < r.toNat →
                    slvs1GetU32 ws (8 + 2 * nNodes + nConsts) j.val < nNodes)
                (μ := fun (r, ()) => mEqs - r.toNat)
              · fjump
                exact ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
              rename_i ih3 hrLe hEqOk
              sym =>
                fsteps_nogrp
                all_goals try (ftactic => exact hQ3)
                · tactic =>
                    have hrLt : r.toNat < mEqs := lt_of_mod64_le hMM65 (by assumption)
                    exact (slvsKraw_bv64_step hrLt hMM65).2.1
                · tactic =>
                    rename_i _ ldR
                    have hrLt : r.toNat < mEqs := lt_of_mod64_le hMM65 (by assumption)
                    have hStepR := slvsKraw_bv64_step hrLt hMM65
                    have hRootLt : slvs1GetU32 ws (8 + 2 * nNodes + nConsts) r.toNat < nNodes := by
                      have hOff := bv64_eqRoot_off_eq hNM hCM (Nat.lt_of_lt_of_le hrLt hMM)
                      have hREq : ldR = BitVec.ofNat 32
                          (slvs1GetU32 ws (8 + 2 * nNodes + nConsts) r.toNat) :=
                        u32_load_at_eq hOff (by unfold slvs1Align8 at hAlignM; c0_grind)
                      have hRLt := slvs1GetU32_lt_2_32 ws (8 + 2 * nNodes + nConsts) r.toNat
                      have hlt : ¬ slvs1GetU32 ws 0 5 % 2 ^ 64 ≤ ldR.toNat % 2 ^ 64 := by assumption
                      rw [hREq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRLt,
                        Nat.mod_eq_of_lt (Nat.lt_trans hRLt (by decide)),
                        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hNM (by decide))] at hlt
                      exact Nat.not_le.mp hlt
                    refine ⟨rfl, hStepR.2.2, fun j hj => ?_⟩
                    rw [hStepR.1] at hj
                    by_cases hjeq : j.val = r.toNat
                    · rw [hjeq]; exact hRootLt
                    · exact hEqOk j (lt_of_le_ne hj hjeq)
                tactic =>
                  have hrEq : r.toNat = mEqs := eq_of_le_not_mod64 hMM65 hrLe hc
                  have hAllEq : (List.finRange mEqs).all
                      (fun j => decide (slvs1GetU32 ws
                        (8 + 2 * nNodes + nConsts) j.val < nNodes)) = true :=
                    allFin_of_forall _ fun j => decide_eq_true (hEqOk j (by
                        rw [hrEq]; exact j.isLt))
                  clear hc hrEq ih3 hrLe hEqOk r
                  -- Conditional Loop 4: guard_roots
                  let wG : Nat := 8 + 2 * nNodes + nConsts + 2 * (slvs1Align8 (4 * mEqs) / 8) +
                    nVars + mEqs + (if flags % 2 == 1 then 0 else mEqs * mEqs) + nVars
                  apply wp_join_state_pure (α := Unit) (proj := fun _ => ())
                    (Inv := fun _ =>
                      ((flags / 2) % 2 == 1) = true →
                        (List.finRange nGuards).all
                          (fun j => decide (slvs1GetU32 ws wG j.val < nNodes)) = true)
                  · intro _ _ hGAll
                    sym =>
                      fsteps_nogrp
                      tactic => exact hQ0 ⟨hAllNodes, hAllConsts, hAllEq, hGAll⟩
                  intro J hJ
                  clear hAllNodes hAllConsts hAllEq hQ0
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hbgT : ((flags / 2) % 2 == 1) = true :=
                          bool_of_flagBV_ne (by assumption)
                        have hng65 : nGuards ≤ 65536 := Nat.le_trans hngLe (by decide)
                        have hgPos : 0 < nGuards := lt_of_mod64_le hng65 (by assumption)
                        have hOffG := validate_dag_offG_eq (nVars := nVars)
                          (nNodes := nNodes) (nConsts := nConsts) hMM
                        dsimp only at hOffG
                        apply wp_join1_pure (BitVec.ofNat 64 (8 * (wG - nVars))); rotate_left
                        · intro J2 hJ2
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hroF : (flags % 2 == 1) = false :=
                                  bool_of_flagBV_eq (by assumption)
                                have hEq : wG - nVars = 8 + 2 * nNodes + nConsts +
                                    2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs +
                                    mEqs * mEqs := by
                                  dsimp only [wG]
                                  simp only [hroF, Bool.false_eq_true, ↓reduceIte,
                                    Nat.add_sub_cancel]
                                rw [hEq] at hJ2
                                dsimp only [nNodes, nConsts, mEqs, nVars] at hOffG hJ2
                                rw [hOffG.2]; exact hJ2
                            · tactic =>
                                have hroT : (flags % 2 == 1) = true :=
                                  bool_of_flagBV_ne (by assumption)
                                have hEq : wG - nVars = 8 + 2 * nNodes + nConsts +
                                    2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs := by
                                  dsimp only [wG]
                                  simp only [hroT, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel]
                                rw [hEq] at hJ2
                                dsimp only [nNodes, nConsts, mEqs, nVars] at hOffG hJ2
                                rw [hOffG.1]; exact hJ2
                        intro _
                        sym => fsteps_nogrp; tactic =>
                        floop_inv
                          (inv := fun (g, ()) ml4 =>
                            ml4 = m ∧ g.toNat ≤ nGuards ∧
                            ∀ j : Fin nGuards, j.val < g.toNat →
                              slvs1GetU32 ws wG j.val < nNodes)
                          (μ := fun (g, ()) => nGuards - g.toNat)
                        · fjump
                          exact ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
                        rename_i ih4 hgLe hGOk
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hgLt : g.toNat < nGuards := lt_of_mod64_le hng65 (by assumption)
                              have hbgT' : (slvs1GetU32 ws 0 2 / 2 % 2 == 1) = true := hbgT
                              have hgPos' : 0 < slvs1GetU32 ws 0 7 := hgPos
                              have hLenG : wG + slvs1Align8 (4 * nGuards) / 8 = ws.length := by
                                dsimp only [wG, flags, nVars, mEqs, nNodes, nConsts, nGuards]
                                rw [ite_eq_left hbgT', ite_eq_left hgPos'] at hLenGe; c0_grind
                              have hPG := bv64_guard_ptr_eq inPtr (wG := wG) (nVars := nVars)
                                (Nat.le_add_left nVars _)
                                (Nat.lt_of_le_of_lt (hLenG ▸ Nat.le_add_right _ _) hwsLt)
                                (Nat.lt_of_lt_of_le hgLt hngLe)
                              have hLG := inBuf_load_u32_at (w0 := wG) (j := g.toNat)
                                (by have h1 : nGuards ≤ 2 * (slvs1Align8 (4 * nGuards) / 8) := by
                                      unfold slvs1Align8; c0_grind
                                    c0_grind) hm
                              rw [← hPG] at hLG; clear hPG hLenG hOffG
                              have hGLt := slvs1GetU32_lt_2_32 ws wG g.toNat
                              have hStepG := slvsKraw_bv64_step hgLt hng65
                              generalize hgRoot : slvs1GetU32 ws wG g.toNat = gRoot at hLG hGLt
                              refine ⟨_, hLG, ?_⟩; clear hLG
                              sym =>
                                fsteps_nogrp
                                all_goals try (ftactic => exact hQ3)
                                · tactic => exact hStepG.2.1
                                · tactic =>
                                    have hGRLt : gRoot < nNodes := by
                                      have hlt : ¬ slvs1GetU32 ws 0 5 % 2 ^ 64 ≤
                                          (BitVec.ofNat 32 gRoot).toNat % 2 ^ 64 := by assumption
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hGLt,
                                        Nat.mod_eq_of_lt (Nat.lt_trans hGLt (by decide)),
                                        Nat.mod_eq_of_lt
                                          (Nat.lt_of_le_of_lt hNM (by decide))] at hlt
                                      exact Nat.not_le.mp hlt
                                    refine ⟨rfl, hStepG.2.2, fun j hj => ?_⟩
                                    rw [hStepG.1] at hj
                                    by_cases hjeq : j.val = g.toNat
                                    · rw [hjeq, hgRoot]; exact hGRLt
                                    · exact hGOk j (lt_of_le_ne hj hjeq)
                          · tactic =>
                              have hgEq : g.toNat = nGuards :=
                                eq_of_le_not_mod64 hng65 hgLe (by assumption)
                              exact hJ () fun _ => allFin_of_forall _ fun j =>
                                decide_eq_true (hGOk j (by rw [hgEq]; exact j.isLt))
                    · tactic =>
                        refine hJ () fun _ => allFin_of_forall _ fun g => ?_
                        have hng65 : nGuards ≤ 65536 := Nat.le_trans hngLe (by decide)
                        have hg0 : nGuards = 0 :=
                          eq_of_le_not_mod64 hng65 (Nat.zero_le _) (by assumption) |>.symm
                        exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))
                    · tactic =>
                        refine hJ () fun hbg => False.elim ?_
                        exact Bool.false_ne_true
                          ((bool_of_flagBV_eq (by assumption)).symm.trans hbg)

#assert_std3 slvs2_validate_dag_wp

/-! ## 5. `slvs2_validate_vars_wp` (`21`) -/

public theorem slvs2_validate_vars_wp (Γ : Env) :
    ∀ xs m Q X, slvs2ValidateVarsSpec xs m Q X →
      Func.wp Γ slvs2_validate_vars.body xs m Q X :=
  slvsKraw_validate_vars_v2_wp Γ

#assert_std3 slvs2_validate_vars_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ValWp
