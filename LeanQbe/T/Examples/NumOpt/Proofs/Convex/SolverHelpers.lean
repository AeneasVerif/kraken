/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Proofs.SolverHelpers`: Shared Pure Math, IEEE-754 Discharge & Work-Slab Framing

Zero-duplication shared helper library (`<= std3`, zero Mathlib) imported by all parallel
`Proofs/Solver/*` leaves:
1. **Sizing Arithmetic & Exact Work-Slab Framing (`VsolvStateMem` ↔ `bytes`):**
   `bwenVsolvWorkBytes_eq_of_valid`, `bwenVsolvWorkBytes_lt_2_60`,
   `array_i8_eq_bytes`, `bytes_eq_array_i8`, and bidirectional `vsolv_work_slab_split` carving
   `bytes workPtr (bytes64 wws)` into header, `BwenProbMem`, `BwenVsolvCfgMem`,
   `BwenVsolvStateMem`/`VsolvStateMem`, and `Rtail`, with lossless reverse rejoining preserving
   `wb'.take bwenOutHdrBytes` and `(wb'.drop bwenOutHdrBytes).take (8 * p)`.
2. **Zero-Clamp & Tier-1 Duality-to-Objective Helpers:**
   `bwenZeroClamp_boxFeas`, `ivClamp_finite_eq_ratClamp`, `ivClamp_zero_eq_bwenZeroClamp`,
   `tier1_obj_sub_le_of_cert`, `tier1_primal_lower_le_obj`,
   and `tier1_obj_le_primal_upper`.
3. **IEEE-754 Scalar Proximal Step Rounding Bound:**
   `ratSoftAsym_lipschitz`, `ratSoftAsym_abs_le`, and `scalar_prox_step_ieee754_err`.
4. **`BwenBoxRegime` Closed-Form No-Overflow & Single-Coordinate CCD Step Discharge:**
   `regime_pow2_bounds`, `colSq_dot_bound_of_pow200`, `ccdDriftBound_*`,
   `regime_refresh_residual_drift`, `regime_dot_precond_corr`, and `regime_ccd_coord_step`.
5. **Full-Cycle Convergence Bridge (`Tier1CycleProgress` from Step List):**
   `approxCycle_boxFeas`, snoc step-extension helpers, and `regime_ccd_cycle_progress`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 1. Sizing Arithmetic & Exact Work-Slab Framing (`VsolvStateMem` ↔ `bytes`) -/

/-- Pointer-offset layout predicate (the 11 pointer fields of `VsolvInitLayout`, invariant across
`bwen_vsolv_solve_core` even as `st.iters` and `st.cert` change). -/
@[expose] public def VsolvPtrsAt (workPtr : BitVec 64) (n p ng : Nat) (st : BwenVsolvStateStruct) :
    Prop :=
  let effNg := if ng == 0 then 1 else ng
  let oBeta := bwenOutHdrBytes
  let oTheta := oBeta + p * 8
  let oScreen := oTheta + n * 8
  let oProb := oScreen + bwenAlign8 p
  let oCfg := oProb + bwenAlign8 104
  let oSt := oCfg + bwenAlign8 32
  let oCn2 := oSt + bwenAlign8 168
  let oCnh := oCn2 + p * 8
  let oGfrob := oCnh + p * 8
  let oR := oGfrob + effNg * 8
  let oW2n := oR + n * 8
  let oBPrev := oW2n + 2 * n * 8
  let oBTmp := oBPrev + p * 8
  let oRTmp := oBTmp + p * 8
  st.pBeta = workPtr + BitVec.ofNat 64 oBeta ∧
  st.pTheta = workPtr + BitVec.ofNat 64 oTheta ∧
  st.pScreen = workPtr + BitVec.ofNat 64 oScreen ∧
  st.pColNorm2 = workPtr + BitVec.ofNat 64 oCn2 ∧
  st.pColNormHi = workPtr + BitVec.ofNat 64 oCnh ∧
  st.pGrpFrob = workPtr + BitVec.ofNat 64 oGfrob ∧
  st.pR = workPtr + BitVec.ofNat 64 oR ∧
  st.pWork2n = workPtr + BitVec.ofNat 64 oW2n ∧
  st.pBetaPrev = workPtr + BitVec.ofNat 64 oBPrev ∧
  st.pBetaTmp = workPtr + BitVec.ofNat 64 oBTmp ∧
  st.pRTmp = workPtr + BitVec.ofNat 64 oRTmp

/-- All 11 backing arrays of `BwenVsolvState` at their canonical `workPtr` offsets. -/
@[expose] public def VsolvWorkArraysMem (workPtr : BitVec 64) (n p ng : Nat) (sb : VsolvBufs) : Mem
    64 → Prop :=
  let effNg := if ng == 0 then 1 else ng
  let oBeta := bwenOutHdrBytes
  let oTheta := oBeta + p * 8
  let oScreen := oTheta + n * 8
  let oProb := oScreen + bwenAlign8 p
  let oCfg := oProb + bwenAlign8 104
  let oSt := oCfg + bwenAlign8 32
  let oCn2 := oSt + bwenAlign8 168
  let oCnh := oCn2 + p * 8
  let oGfrob := oCnh + p * 8
  let oR := oGfrob + effNg * 8
  let oW2n := oR + n * 8
  let oBPrev := oW2n + 2 * n * 8
  let oBTmp := oBPrev + p * 8
  let oRTmp := oBTmp + p * 8
  array64 (workPtr + BitVec.ofNat 64 oBeta) sb.betaWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oTheta) sb.thetaWs ⋆
  array (t := i8) (workPtr + BitVec.ofNat 64 oScreen) sb.scrBs ⋆
  array64 (workPtr + BitVec.ofNat 64 oCn2) sb.cn2Ws ⋆
  array64 (workPtr + BitVec.ofNat 64 oCnh) sb.cnhWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oGfrob) sb.gfrobWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oR) sb.rWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oW2n) sb.w2nWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oBPrev) sb.betaPrevWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oBTmp) sb.betaTmpWs ⋆
  array64 (workPtr + BitVec.ofNat 64 oRTmp) sb.rTmpWs

/-- Per-coordinate residual drift bound after `j` CCD updates inside one covering cycle. -/
@[expose] public def ccdDriftBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) (j :
    Nat) : Rat :=
  ratPow (1 + u64) j * (R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64))

/-- Exact pure IEEE-754 model of `bwen_vsolv_scalar_prox_step` (`bwen_verified_solver.h:51-63`)
on finite inputs. -/
@[expose] public def vsolvScalarProxStep (cJ aJ lpJ lnJ loJ hiJ : BitVec 64) : BitVec 64 :=
  let clamp (x : BitVec 64) : BitVec 64 :=
    if fcmpLeaf .lt .d x loJ then loJ
    else if fcmpLeaf .gt .d x hiJ then hiJ
    else x
  if !fcmpLeaf .gt .d aJ 0#64 then clamp 0#64
  else
    let xUnc :=
      if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
      else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ) aJ
      else 0#64
    clamp xUnc


/-! ### Private Pure-Kernel `Rat`/`Nat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Nat) (· * ·) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (α := Nat) (· * ·) := ⟨Nat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.sub_eq_add_neg, r_add_div, Rat.div_def (-b), Rat.neg_mul, ← Rat.div_def,
    ← Rat.sub_eq_add_neg]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_np {x : Rat} (h : x ≤ 0) : x.abs = -x := by
  rw [rat_abs_eq]; split
  · rename_i h0; rw [Rat.le_antisymm h h0, Rat.neg_zero]
  · rfl
private theorem r_abs_div_pos {a d : Rat} (hd : 0 < d) : (a / d).abs = a.abs / d := by
  have hm := rat_abs_mul (a / d) d
  rw [r_abs_nn (Rat.le_of_lt hd), r_div_mul_cancel (Rat.ne_of_gt hd)] at hm
  exact (Rat.mul_div_cancel (Rat.ne_of_gt hd)).symm.trans (congrArg (· / d) hm.symm)
private theorem r_abs_tri {a b c : Rat} : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := rat_abs_add_le (a - b) (b - c); rwa [r_sub_add] at h
private theorem r_abs_le_of_diff {a b : Rat} : a.abs ≤ (a - b).abs + b.abs := by
  have h := rat_abs_add_le (a - b) b; rwa [Rat.sub_add_cancel] at h
private theorem r_le_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : a ≤ b + d := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).2; rwa [Rat.sub_add_cancel, Rat.add_comm] at h1
private theorem r_ge_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : b - d ≤ a := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).1
  rwa [Rat.sub_add_cancel, Rat.add_comm (-d) b, ← Rat.sub_eq_add_neg] at h1
private theorem r_abs_zero_eq {x : Rat} (h : x.abs = 0) : x = 0 := by
  have h1 := rat_le_abs x; have h2 := rat_neg_le_abs x; rw [h] at h1 h2
  exact Rat.le_antisymm h1 (by have h3 := Rat.neg_le_neg h2; rwa [Rat.neg_neg, Rat.neg_zero] at h3)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_half_pos : (0 : Rat) < 1 / 2 := rat_div_pos (by decide) (by decide)
private theorem r_half_mul (a : Rat) : (1 / 2 : Rat) * a = a / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.mul_comm]; exact r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_nn {k : Nat} : (0 : Rat) ≤ (k : Rat) := Rat.natCast_nonneg
private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by rw [r_two_eq, Rat.add_mul, Rat.one_mul]
private theorem r_half_add_half : (1 / 2 : Rat) + 1 / 2 = 1 := by
  have hm : ((1 / 2 : Rat) + 1 / 2) * 2 = 1 * 2 := by
    rw [Rat.add_mul, Rat.mul_comm (1 / 2), r_two_mul_half, Rat.one_mul, r_two_eq]
  exact (Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)).symm.trans
    ((congrArg (· / 2) hm).trans (Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)))
private theorem r_one_sub_half : (1 : Rat) - 1 / 2 = 1 / 2 := by
  have h := congrArg (· - 1 / 2) r_half_add_half
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h; exact h.symm
private theorem r_half_le_one : (1 / 2 : Rat) ≤ 1 := by
  have h := r_le_add_r (a := (1 / 2 : Rat)) (Rat.le_of_lt r_half_pos)
  rwa [r_half_add_half] at h
private theorem r_div2_div2 (x : Rat) : (1 / 2 : Rat) * (x / 2) = x / 4 := by
  have h4 : (4 : Rat) = 2 * 2 := by
    change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
  have hm : ((1 / 2 : Rat) * (x / 2)) * 4 = x := by
    rw [h4, show (1 / 2 : Rat) * (x / 2) * (2 * 2) = ((1 / 2 : Rat) * 2) * (x / 2 * 2) by ac_rfl,
      Rat.mul_comm (1 / 2), r_two_mul_half, Rat.one_mul,
      r_div_mul_cancel (by decide : (2 : Rat) ≠ 0)]
  exact (Rat.mul_div_cancel (by decide : (4 : Rat) ≠ 0)).symm.trans (congrArg (· / 4) hm)
private theorem bwenAlign8_le_add7 (k : Nat) : bwenAlign8 k ≤ k + 7 := by
  unfold bwenAlign8; exact Nat.div_mul_le_self (k + 7) 8
private theorem le_bwenAlign8 (k : Nat) : k ≤ bwenAlign8 k := by
  unfold bwenAlign8
  have hdm := Nat.div_add_mod (k + 7) 8
  have hmod : (k + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (k + 7) (by decide))
  rw [Nat.mul_comm] at hdm
  have hle : (k + 7) / 8 * 8 + (k + 7) % 8 ≤ (k + 7) / 8 * 8 + 7 := Nat.add_le_add_left hmod _
  rw [hdm] at hle; exact Nat.le_of_add_le_add_right hle

public theorem bwenVsolvWorkBytes_eq_of_valid {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p) :
    bwenVsolvWorkBytes n p ng =
      let effNg := if ng == 0 then 1 else ng
      bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p +
      bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 +
      p * 8 + p * 8 + effNg * 8 + n * 8 + 2 * n * 8 + p * 8 + p * 8 + n * 8 := by
  unfold bwenMaxDim at hnM hpM
  unfold bwenVsolvWorkBytes bwenMaxDim
  have hfalse : (n == 0 || p == 0 || n > 1048576 || p > 1048576 || ng > p) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.not_lt.mpr hnM⟩,
      Nat.not_lt.mpr hpM⟩, Nat.not_lt.mpr hng⟩
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

public theorem bwenVsolvWorkBytes_lt_2_60 (n p ng : Nat) :
    bwenVsolvWorkBytes n p ng < 2 ^ 60 := by
  unfold bwenVsolvWorkBytes bwenMaxDim bwenOutHdrBytes
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have hnLe : n ≤ 1048576 := Nat.le_of_not_lt h.1.1.2
    have hpLe : p ≤ 1048576 := Nat.le_of_not_lt h.1.2
    have hngLe : ng ≤ p := Nat.le_of_not_lt h.2
    have hEffLe : (if ng == 0 then 1 else ng) ≤ 1048576 := by
      split
      · decide
      · exact Nat.le_trans hngLe hpLe
    have hAlLe : bwenAlign8 p ≤ 1048583 :=
      Nat.le_trans (bwenAlign8_le_add7 p) (Nat.add_le_add_right hpLe 7)
    have hC : bwenAlign8 104 = 104 ∧ bwenAlign8 32 = 32 ∧ bwenAlign8 168 = 168 := ⟨rfl, rfl, rfl⟩
    have hm8 : ∀ {a : Nat}, a ≤ 1048576 → a * 8 ≤ 8388608 := fun h => Nat.mul_le_mul_right 8 h
    have hp8 := hm8 hpLe; have hn8 := hm8 hnLe; have he8 := hm8 hEffLe
    have h2n8 : 2 * n * 8 ≤ 16777216 := Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hnLe)
    dsimp only; rw [hC.1, hC.2.1, hC.2.2]
    have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 64) hp8) hn8) hAlLe
    have h2 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 (Nat.le_refl 104))
      (Nat.le_refl 32)) (Nat.le_refl 168)
    have h3 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 hp8) hp8) he8) hn8
    have h4 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h3 h2n8) hp8) hp8) hn8
    exact Nat.lt_of_le_of_lt h4 (by decide)

public theorem valid_dims_of_bwenVsolvWorkBytes_ne_zero {n p ng : Nat}
    (h : bwenVsolvWorkBytes n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenVsolvWorkBytes at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    exact ⟨Nat.pos_of_ne_zero hnot.1.1.1.1, Nat.le_of_not_lt hnot.1.1.2,
      Nat.pos_of_ne_zero hnot.1.1.1.2, Nat.le_of_not_lt hnot.1.2, Nat.le_of_not_lt hnot.2⟩

public theorem bwenVsolvWorkBytes_ne_zero_of_valid {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p) :
    bwenVsolvWorkBytes n p ng ≠ 0 := by
  rw [bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hng]
  dsimp only [bwenOutHdrBytes]
  exact Nat.ne_of_gt (by
    repeat apply Nat.add_pos_left
    decide)

public theorem vsolvPtrsAt_of_initLayout {workPtr : BitVec 64} {ps : BwenProbStruct}
    {st : BwenVsolvStateStruct} (h : VsolvInitLayout workPtr ps st) :
    VsolvPtrsAt workPtr ps.n.toNat ps.p.toNat ps.nGroups.toNat st := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

public theorem vsolvStateMem_eq_of_ptrs {workPtr stPtr : BitVec 64} {n p ng : Nat}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    (hptrs : VsolvPtrsAt workPtr n p ng st) :
    VsolvStateMem stPtr st sb =
      (BwenVsolvStateMem stPtr st ⋆ VsolvWorkArraysMem workPtr n p ng sb) := by
  rcases hptrs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  unfold VsolvStateMem VsolvWorkArraysMem
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  simp only [sep_assoc]

private theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem toBytes1_u8_toBitVec (u : UInt8) :
    Int.toBytes 1 u.toBitVec.toInt = [u] := by
  have hu := u.toNat_lt
  have ha : 0 ≤ (u.toNat : Int) ∧ (u.toNat : Int) < (2 : Int) ^ (8 * 1) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hu⟩
  have hmod : u.toBitVec.toInt % ((2 : Int) ^ (8 * 1)) = (u.toNat : Int) := by
    rw [BitVec.toInt_eq_msb_cond]
    have hnat : u.toBitVec.toNat = u.toNat := rfl
    rw [hnat]
    cases u.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.emod_eq_of_lt ha.1 ha.2
    · simp only [↓reduceIte]
      have hpow : (2 : Int) ^ (8 * 1) = (2 ^ 8 : Nat) := rfl
      rw [← hpow, Int.sub_emod_right]; exact Int.emod_eq_of_lt ha.1 ha.2
  rw [← Int.toBytes_emod 1 u.toBitVec.toInt]
  dsimp only [Int.take]
  rw [hmod]
  simp only [Int.toBytes, Int.take]
  rw [Int.emod_eq_of_lt ha.1 ha.2]; simp

public theorem bytesOf_i8_map_toBitVec (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => rfl
  | cons u rest ih =>
    change Int.toBytes 1 ((u.toBitVec).setWidth 8).toInt ++
      bytesOf (t := i8) (rest.map UInt8.toBitVec) = u :: rest
    rw [BitVec.setWidth_eq, toBytes1_u8_toBitVec, ih]
    rfl

public theorem array_i8_eq_bytes (a : BitVec 64) (xs : List (BitVec 8)) (h : xs.length ≤ 2 ^ 64) :
    array (t := i8) a xs = bytes a (bytesOf (t := i8) xs) := by
  have h1 : i8.bytes * xs.length ≤ 2 ^ 64 := by change 1 * xs.length ≤ 2 ^ 64; rwa [Nat.one_mul]
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i8) a xs h1 hm).symm
  · rintro rfl; exact array_bytes (t := i8) a xs h1

public theorem bytes_eq_array_i8 (a : BitVec 64) (bs : List UInt8) (h : bs.length ≤ 2 ^ 64) :
    bytes a bs = array (t := i8) a (bs.map UInt8.toBitVec) := by
  rw [array_i8_eq_bytes a (bs.map UInt8.toBitVec) (by simpa using h), bytesOf_i8_map_toBitVec]

private def bwenProbOfList (ws : List (BitVec 64)) : BwenProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64⟩

private theorem bwenProbOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 13) :
    (bwenProbOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenProbOfList, BwenProbStruct.toWords]

private def bwenVsolvCfgOfList (ws : List (BitVec 64)) : BwenVsolvCfgStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64,
   u64ToU32Lo (ws.getD 2 0#64), u64ToU32Hi (ws.getD 2 0#64),
   u64ToU32Lo (ws.getD 3 0#64), u64ToU32Hi (ws.getD 3 0#64)⟩

private theorem bwenVsolvCfgOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 4) :
    (bwenVsolvCfgOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp_all [bwenVsolvCfgOfList, BwenVsolvCfgStruct.toWords]

private def bwenVsolvStateOfList (ws : List (BitVec 64)) : BwenVsolvStateStruct :=
  ⟨⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
    ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64, ws.getD 8 0#64⟩,
   ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64, ws.getD 13 0#64,
   ws.getD 14 0#64, ws.getD 15 0#64, ws.getD 16 0#64, ws.getD 17 0#64, ws.getD 18 0#64,
   ws.getD 19 0#64, ws.getD 20 0#64⟩

private theorem bwenVsolvStateOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 21) :
    (bwenVsolvStateOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14,
    _ | ⟨w15, _ | ⟨w16, _ | ⟨w17, _ | ⟨w18, _ | ⟨w19, _ | ⟨w20,
    _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenVsolvStateOfList, BwenVsolvStateStruct.toWords, BwenCertOutStruct.toWords]

private theorem bytes_join2 (a : BitVec 64) (b1 b2 : List UInt8)
    (h : b1.length + b2.length ≤ 2 ^ 64) :
    (bytes a b1 ⋆ bytes (a + BitVec.ofNat 64 b1.length) b2) = bytes a (b1 ++ b2) :=
  (Mem.At_append_sep b1 b2 a h).symm

private theorem array64_split_chain (a : BitVec 64) (ws : List (BitVec 64)) :
    ∀ (off : Nat) (lens : List Nat), off + lens.sum ≤ ws.length →
      array64 (a + BitVec.ofNat 64 (8 * off)) (ws.drop off) =
        (lens.foldr
          (fun len acc => fun k =>
            array64 (a + BitVec.ofNat 64 (8 * k)) ((ws.drop k).take len) ⋆ acc (k + len))
          (fun k => array64 (a + BitVec.ofNat 64 (8 * k)) (ws.drop k))
          off)
  | _, [], _ => rfl
  | off, len :: rest, h => by
    simp only [List.sum_cons] at h
    have hle1 : off + len ≤ ws.length :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h
    have hle2 : len ≤ (ws.drop off).length := by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' hle1
    rw [array64_split_at _ (ws.drop off) len hle2, List.drop_drop,
      BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    rw [array64_split_chain a ws (off + len) rest (by rwa [Nat.add_assoc])]
    rfl

private theorem sep_perm_slab_fwd
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ (A1 ⋆ (A2 ⋆ ((A3 ⋆ A4) ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ (A12 ⋆
      (A13 ⋆ (A14 ⋆ (A15 ⋆ A16))))))))))))))) m) :
    (A0 ⋆ A5 ⋆ A6 ⋆ A7 ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15) ⋆ (A4 ⋆ A16)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_perm_slab_rev
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A5 ⋆ A6 ⋆ A7 ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15) ⋆ (A4 ⋆ A16)) m) :
    ((A0 ⋆ A1 ⋆ A2) ⋆ (A3 ⋆ A4) ⋆
      (A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16)) m :=
  sep_cast h (by ac_rfl)

private theorem vsolv_slab_offs (n p ng : Nat) :
    let effNg := if ng == 0 then 1 else ng
    let wScr := bwenAlign8 p / 8
    let hdrAndOut := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
    let w0 := 8; let w1 := w0 + p; let w2 := w1 + n; let w3 := w2 + wScr
    let w4 := w3 + 13; let w5 := w4 + 4; let w6 := w5 + 21; let w7 := w6 + p
    let w8 := w7 + p; let w9 := w8 + effNg; let w10 := w9 + n; let w11 := w10 + 2 * n
    let w12 := w11 + p; let w13 := w12 + p
    8 * w0 = bwenOutHdrBytes ∧
    8 * w1 = bwenOutHdrBytes + p * 8 ∧
    8 * w2 = bwenOutHdrBytes + p * 8 + n * 8 ∧
    8 * w3 = hdrAndOut ∧
    8 * w4 = hdrAndOut + 104 ∧
    8 * w5 = hdrAndOut + 104 + 32 ∧
    8 * w6 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 ∧
    8 * w7 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 ∧
    8 * w8 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 ∧
    8 * w9 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 ∧
    8 * w10 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 ∧
    8 * w11 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 + 2 * n * 8 ∧
    8 * w12 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 + 2 * n * 8 + p * 8 ∧
    8 * w13 = hdrAndOut + bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 + p * 8 + p * 8 +
      effNg * 8 + n * 8 + 2 * n * 8 + p * 8 + p * 8 := by
  have hstep : ∀ a b : Nat, 8 * (a + b) = 8 * a + b * 8 := fun a b => by
    rw [Nat.mul_add, Nat.mul_comm 8 b]
  have hC : bwenAlign8 104 = 104 ∧ bwenAlign8 32 = 32 ∧ bwenAlign8 168 = 168 := ⟨rfl, rfl, rfl⟩
  dsimp only
  simp only [hC.1, hC.2.1, hC.2.2, hstep, bwenAlign8_div8_mul8,
    show 8 * 8 = bwenOutHdrBytes from rfl, show 13 * 8 = 104 from rfl,
    show 4 * 8 = 32 from rfl, show 21 * 8 = 168 from rfl, and_self]

private theorem vsolv_work_slab_rejoin_raw {workPtr : BitVec 64} {n p ng totalWords : Nat}
    {padBs : List UInt8} {tailWs : List (BitVec 64)}
    {hdrWs' : List (BitVec 64)} {ps' : BwenProbStruct} {cfg' : BwenVsolvCfgStruct}
    {st' : BwenVsolvStateStruct} {sb' : VsolvBufs} {m' : Mem 64}
    (hlen60 : totalWords * 8 < 2 ^ 60)
    (hw14Le : 8 + p + n + bwenAlign8 p / 8 + 13 + 4 + 21 + p + p +
      (if ng == 0 then 1 else ng) + n + 2 * n + p + p + n ≤ totalWords)
    (hPadLen : padBs.length = bwenAlign8 p - p)
    (hTailLen : tailWs.length = totalWords - (8 + p + n + bwenAlign8 p / 8 + 13 + 4 + 21 + p + p +
      (if ng == 0 then 1 else ng) + n + 2 * n + p + p + n))
    (hhdrL : hdrWs'.length = 8) (hwf : VsolvBufsWf n p ng st' sb')
    (hm' :
      let hdrAndOut := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
      let oScreen := bwenOutHdrBytes + p * 8 + n * 8
      let w14 := 8 + p + n + bwenAlign8 p / 8 + 13 + 4 + 21 + p + p +
        (if ng == 0 then 1 else ng) + n + 2 * n + p + p + n
      (array64 workPtr hdrWs' ⋆
        BwenProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps' ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg' ⋆
        BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' ⋆
        VsolvWorkArraysMem workPtr n p ng sb' ⋆
        (bytes (workPtr + BitVec.ofNat 64 (oScreen + p)) padBs ⋆
          array64 (workPtr + BitVec.ofNat 64 (8 * w14)) tailWs)) m') :
    ∃ wb' : List UInt8,
      wb'.length = totalWords * 8 ∧
      bytes workPtr wb' m' ∧
      wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
      (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs := by
  let effNg := if ng == 0 then 1 else ng
  let wScr := bwenAlign8 p / 8
  have hScrMul : wScr * 8 = bwenAlign8 p := bwenAlign8_div8_mul8 p
  have hpLeScr : p ≤ bwenAlign8 p := le_bwenAlign8 p
  let w0 := 8; let w1 := w0 + p; let w2 := w1 + n; let w3 := w2 + wScr
  let w4 := w3 + 13; let w5 := w4 + 4; let w6 := w5 + 21; let w7 := w6 + p
  let w8 := w7 + p; let w9 := w8 + effNg; let w10 := w9 + n; let w11 := w10 + 2 * n
  let w12 := w11 + p; let w13 := w12 + p; let w14 := w13 + n
  have hOffs := vsolv_slab_offs n p ng
  rcases hwf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  let preWs := hdrWs' ++ sb'.betaWs ++ sb'.thetaWs
  let postWs := ps'.toWords ++ cfg'.toWords ++ st'.toWords ++
    sb'.cn2Ws ++ sb'.cnhWs ++ sb'.gfrobWs ++ sb'.rWs ++ sb'.w2nWs ++
    sb'.betaPrevWs ++ sb'.betaTmpWs ++ sb'.rTmpWs ++ tailWs
  let midBs := bytesOf (t := i8) sb'.scrBs ++ padBs
  let wb' := bytes64 preWs ++ midBs ++ bytes64 postWs
  have hPreLen : preWs.length = w2 := by
    dsimp only [preWs, w2, w1, w0]; simp only [List.length_append, hhdrL, hbL, hthL]
  have hMidLen : midBs.length = bwenAlign8 p := by
    dsimp only [midBs]; rw [List.length_append, bytesOf_length, hscL, hPadLen]
    change 1 * p + (bwenAlign8 p - p) = bwenAlign8 p
    rw [Nat.one_mul, Nat.add_sub_of_le hpLeScr]
  let postFix := 13 + 4 + 21 + p + p + effNg + n + 2 * n + p + p + n
  have hw14Eq : w14 = w3 + postFix := by
    dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, postFix]; ac_rfl
  have hw14Le' : w3 + postFix ≤ totalWords := hw14Eq ▸ hw14Le
  have hw3Le : w3 ≤ totalWords := Nat.le_trans (Nat.le_add_right w3 postFix) hw14Le'
  have hPostLen : postWs.length = totalWords - w3 := by
    dsimp only [postWs]
    simp only [List.length_append, bwenProbStruct_toWords_length,
      bwenVsolvCfgStruct_toWords_length, bwenVsolvStateStruct_toWords_length,
      hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL, hTailLen]
    change postFix + (totalWords - w14) = totalWords - w3
    rw [hw14Eq, ← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hw14Le')]
  have h8w3 : 8 * w3 = 8 * w2 + bwenAlign8 p := by
    dsimp only [w3]; rw [Nat.mul_add, Nat.mul_comm 8 wScr, hScrMul]
  have hWbLen : wb'.length = totalWords * 8 := by
    dsimp only [wb']
    rw [List.length_append, List.length_append, bytes64_length_eq, bytes64_length_eq,
      hPreLen, hMidLen, hPostLen, ← h8w3, ← Nat.mul_add, Nat.add_sub_of_le hw3Le, Nat.mul_comm]
  have hTotLe64 : totalWords * 8 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans hlen60 (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hPreArr : array64 workPtr preWs =
      (array64 workPtr hdrWs' ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w0)) sb'.betaWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w1)) sb'.thetaWs) := by
    dsimp only [preWs]
    rw [array64_append, array64_append]
    simp only [List.length_append, hhdrL, hbL, w0, w1, sep_assoc]
  have hPostArr : array64 (workPtr + BitVec.ofNat 64 (8 * w3)) postWs =
      (array64 (workPtr + BitVec.ofNat 64 (8 * w3)) ps'.toWords ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w4)) cfg'.toWords ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w5)) st'.toWords ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w6)) sb'.cn2Ws ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w7)) sb'.cnhWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w8)) sb'.gfrobWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w9)) sb'.rWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w10)) sb'.w2nWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w11)) sb'.betaPrevWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w12)) sb'.betaTmpWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w13)) sb'.rTmpWs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w14)) tailWs) := by
    dsimp only [postWs, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, effNg]
    repeat rw [array64_append]
    simp only [List.length_append, bwenProbStruct_toWords_length,
      bwenVsolvCfgStruct_toWords_length, bwenVsolvStateStruct_toWords_length,
      hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← Nat.mul_add, ← Nat.add_assoc, sep_assoc]
  have h8w3Le : 8 * w3 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_comm 8 w3 ▸ Nat.mul_le_mul_right 8 hw3Le) hTotLe64
  have hAlLe64 : bwenAlign8 p ≤ 2 ^ 64 := Nat.le_trans (h8w3 ▸ Nat.le_add_left _ _) h8w3Le
  have hMidSep :
      (array (t := i8) (workPtr + BitVec.ofNat 64 (8 * w2)) sb'.scrBs ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2 + p)) padBs) =
      bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs := by
    rw [array_i8_eq_bytes _ sb'.scrBs (by rw [hscL]; exact Nat.le_trans hpLeScr hAlLe64)]
    have hboL : (bytesOf (t := i8) sb'.scrBs).length = p := by
      rw [bytesOf_length, hscL]; exact Nat.one_mul p
    have haddr : workPtr + BitVec.ofNat 64 (8 * w2 + p) =
        workPtr + BitVec.ofNat 64 (8 * w2) +
        BitVec.ofNat 64 (bytesOf (t := i8) sb'.scrBs).length := by
      rw [hboL, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [haddr]
    exact bytes_join2 _ _ _ (by rw [hboL, hPadLen, Nat.add_sub_of_le hpLeScr]; exact hAlLe64)
  have hm1 : (array64 workPtr preWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * w3)) postWs) m' := by
    unfold BwenProbMem BwenVsolvCfgMem BwenVsolvStateMem VsolvWorkArraysMem at hm'
    dsimp only at hm'
    rw [hPreArr, ← hMidSep, hPostArr]
    rw [hOffs.1, hOffs.2.1, hOffs.2.2.1, hOffs.2.2.2.1, hOffs.2.2.2.2.1,
      hOffs.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact sep_perm_slab_rev hm'
  have hPreBytesLen : (bytes64 preWs).length = 8 * w2 := by rw [bytes64_length_eq, hPreLen]
  have hPostBytesLen : (bytes64 postWs).length = 8 * (totalWords - w3) := by
    rw [bytes64_length_eq, hPostLen]
  have hJoinAll :
      (array64 workPtr preWs ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * w3)) postWs) =
      bytes workPtr wb' := by
    have hPreFit : 8 * preWs.length ≤ 2 ^ 64 := by
      rw [hPreLen]; exact Nat.le_trans (h8w3 ▸ Nat.le_add_right _ _) h8w3Le
    have hPostFit : 8 * postWs.length ≤ 2 ^ 64 := by
      rw [hPostLen, Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.sub_le _ _)) hTotLe64
    rw [array64_eq_bytes workPtr preWs hPreFit, array64_eq_bytes _ postWs hPostFit]
    have h1 : (bytes workPtr (bytes64 preWs) ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2)) midBs) =
        bytes workPtr (bytes64 preWs ++ midBs) := by
      rw [← hPreBytesLen]
      exact bytes_join2 workPtr (bytes64 preWs) midBs
        (by rw [hPreBytesLen, hMidLen, ← h8w3]; exact h8w3Le)
    have h2 : (bytes workPtr (bytes64 preWs ++ midBs) ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w3)) (bytes64 postWs)) =
        bytes workPtr wb' := by
      have hl12 : (bytes64 preWs ++ midBs).length = 8 * w3 := by
        rw [List.length_append, hPreBytesLen, hMidLen, ← h8w3]
      rw [← hl12]
      exact bytes_join2 workPtr _ _ (by
        rw [hl12, hPostBytesLen, ← Nat.mul_add, Nat.add_sub_of_le hw3Le, Nat.mul_comm]
        exact hTotLe64)
    rw [h1, h2]
  have hWbExpand : wb' = bytes64 hdrWs' ++ (bytes64 sb'.betaWs ++
      (bytes64 sb'.thetaWs ++ midBs ++ bytes64 postWs)) := by
    dsimp only [wb', preWs]
    rw [bytes64_append, bytes64_append]
    simp only [List.append_assoc]
  have hHdrBytesLen : (bytes64 hdrWs').length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdrL]; rfl
  have hBetaBytesLen : (bytes64 sb'.betaWs).length = 8 * p := by
    rw [bytes64_length_eq, hbL]
  refine ⟨wb', hWbLen, hJoinAll ▸ hm1, ?_, ?_⟩
  · rw [hWbExpand, ← hHdrBytesLen, List.take_left]
  · rw [hWbExpand, ← hHdrBytesLen, List.drop_left, ← hBetaBytesLen, List.take_left]

/-- Exact bidirectional work-slab framing for `bwen_vsolv_solve_and_check_bytes`:
carves `bytes workPtr (bytes64 wws)` into header, `BwenProbMem`, `BwenVsolvCfgMem`,
`BwenVsolvStateMem`, `VsolvWorkArraysMem` (with `VsolvBufsWf`, `screen` as `array (t := i8)`),
and `Rtail`; and provides BOTH raw-array and packed-`VsolvStateMem` reverse rejoining producing
`wb'` of length `wws.length * 8` with exact header and `beta` byte slices! -/
public theorem vsolv_work_slab_split {workPtr : BitVec 64} {wws : List (BitVec 64)} {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hneed : bwenVsolvWorkBytes n p ng ≤ wws.length * 8) (hlen60 : wws.length * 8 < 2 ^ 60) :
    let hdrAndOut := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
    let probPtr := workPtr + BitVec.ofNat 64 hdrAndOut
    let cfgPtr := workPtr + BitVec.ofNat 64 (hdrAndOut + 104)
    let stPtr := workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)
    ∃ (hdrWs0 : List (BitVec 64)) (ps0 : BwenProbStruct) (cfg0 : BwenVsolvCfgStruct)
      (st0 : BwenVsolvStateStruct) (sb0 : VsolvBufs) (Rtail : Mem 64 → Prop),
      hdrWs0.length = 8 ∧
      (∀ st : BwenVsolvStateStruct, VsolvBufsWf n p ng st sb0) ∧
      (∀ m0, bytes workPtr (bytes64 wws) m0 →
        (array64 workPtr hdrWs0 ⋆
          BwenProbMem probPtr ps0 ⋆
          BwenVsolvCfgMem cfgPtr cfg0 ⋆
          BwenVsolvStateMem stPtr st0 ⋆
          VsolvWorkArraysMem workPtr n p ng sb0 ⋆ Rtail) m0) ∧
      (∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
        (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' →
        (array64 workPtr hdrWs' ⋆
          BwenProbMem probPtr ps' ⋆
          BwenVsolvCfgMem cfgPtr cfg' ⋆
          BwenVsolvStateMem stPtr st' ⋆
          VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail) m' →
        ∃ wb' : List UInt8,
          wb'.length = wws.length * 8 ∧
          bytes workPtr wb' m' ∧
          wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
          (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs) ∧
      (∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
        (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' → VsolvPtrsAt workPtr n p ng st' →
        (array64 workPtr hdrWs' ⋆
          BwenProbMem probPtr ps' ⋆
          BwenVsolvCfgMem cfgPtr cfg' ⋆
          VsolvStateMem stPtr st' sb' ⋆ Rtail) m' →
        ∃ wb' : List UInt8,
          wb'.length = wws.length * 8 ∧
          bytes workPtr wb' m' ∧
          wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
          (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs) := by
  intro hdrAndOut probPtr cfgPtr stPtr
  let effNg := if ng == 0 then 1 else ng
  let wScr := bwenAlign8 p / 8
  have hScrMul : wScr * 8 = bwenAlign8 p := bwenAlign8_div8_mul8 p
  have hpLeScr : p ≤ bwenAlign8 p := le_bwenAlign8 p
  let w0 := 8; let w1 := w0 + p; let w2 := w1 + n; let w3 := w2 + wScr
  let w4 := w3 + 13; let w5 := w4 + 4; let w6 := w5 + 21; let w7 := w6 + p
  let w8 := w7 + p; let w9 := w8 + effNg; let w10 := w9 + n; let w11 := w10 + 2 * n
  let w12 := w11 + p; let w13 := w12 + p; let w14 := w13 + n
  have hOffs := vsolv_slab_offs n p ng
  have hWorkEq : bwenVsolvWorkBytes n p ng = 8 * w14 := by
    rw [bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hng]
    dsimp only [w14]; rw [Nat.mul_add, hOffs.2.2.2.2.2.2.2.2.2.2.2.2.2, Nat.mul_comm 8 n]
  have hw14Le : w14 ≤ wws.length :=
    Nat.le_of_mul_le_mul_left (hWorkEq ▸ Nat.mul_comm wws.length 8 ▸ hneed) (by decide)
  let hdrWs0 := wws.take 8; let betaWs0 := (wws.drop w0).take p
  let thetaWs0 := (wws.drop w1).take n; let scrWs0 := (wws.drop w2).take wScr
  let scrAllBs := bytes64 scrWs0; let scrBs0 := (scrAllBs.take p).map UInt8.toBitVec
  let padBs := scrAllBs.drop p; let probWs0 := (wws.drop w3).take 13
  let cfgWs0 := (wws.drop w4).take 4; let stWs0 := (wws.drop w5).take 21
  let cn2Ws0 := (wws.drop w6).take p; let cnhWs0 := (wws.drop w7).take p
  let gfrobWs0 := (wws.drop w8).take effNg; let rWs0 := (wws.drop w9).take n
  let w2nWs0 := (wws.drop w10).take (2 * n); let bPrevWs0 := (wws.drop w11).take p
  let bTmpWs0 := (wws.drop w12).take p; let rTmpWs0 := (wws.drop w13).take n
  let tailWs := wws.drop w14
  have htk : ∀ a b : Nat, a + b ≤ wws.length → ((wws.drop a).take b).length = b := fun a b h => by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (Nat.le_sub_of_add_le' h)
  have hle : ∀ {a b : Nat}, a + b ≤ wws.length → a ≤ wws.length := fun h =>
    Nat.le_trans (Nat.le_add_right _ _) h
  have hw13Le := hle hw14Le; have hw12Le := hle hw13Le; have hw11Le := hle hw12Le
  have hw10Le := hle hw11Le; have hw9Le := hle hw10Le; have hw8Le := hle hw9Le
  have hw7Le := hle hw8Le; have hw6Le := hle hw7Le; have hw5Le := hle hw6Le
  have hw4Le := hle hw5Le; have hw3Le := hle hw4Le; have hw2Le := hle hw3Le
  have hw1Le := hle hw2Le; have hw0Le := hle hw1Le
  have hScrAllLen : scrAllBs.length = bwenAlign8 p := by
    dsimp only [scrAllBs, scrWs0]; rw [bytes64_length_eq, htk w2 wScr hw3Le, Nat.mul_comm, hScrMul]
  have hPadLen : padBs.length = bwenAlign8 p - p := by
    dsimp only [padBs]; rw [List.length_drop, hScrAllLen]
  have hTailLen : tailWs.length = wws.length - w14 := by
    dsimp only [tailWs]; rw [List.length_drop]
  let ps0 := bwenProbOfList probWs0
  let cfg0 := bwenVsolvCfgOfList cfgWs0
  let st0 := bwenVsolvStateOfList stWs0
  let sb0 : VsolvBufs :=
    ⟨betaWs0, thetaWs0, scrBs0, cn2Ws0, cnhWs0, gfrobWs0, rWs0, w2nWs0, bPrevWs0, bTmpWs0, rTmpWs0⟩
  let oScreen := bwenOutHdrBytes + p * 8 + n * 8
  let Rtail : Mem 64 → Prop :=
    bytes (workPtr + BitVec.ofNat 64 (oScreen + p)) padBs ⋆
    array64 (workPtr + BitVec.ofNat 64 (8 * w14)) tailWs
  have hlenEqs :
      hdrWs0.length = 8 ∧ probWs0.length = 13 ∧ cfgWs0.length = 4 ∧ stWs0.length = 21 ∧
      betaWs0.length = p ∧ thetaWs0.length = n ∧ scrBs0.length = p ∧
      cn2Ws0.length = p ∧ cnhWs0.length = p ∧ gfrobWs0.length = effNg ∧
      rWs0.length = n ∧ w2nWs0.length = 2 * n ∧
      bPrevWs0.length = p ∧ bTmpWs0.length = p ∧ rTmpWs0.length = n :=
    ⟨List.length_take_of_le hw0Le, htk _ _ hw4Le, htk _ _ hw5Le, htk _ _ hw6Le,
     htk _ _ hw1Le, htk _ _ hw2Le,
     by dsimp only [scrBs0]; rw [List.length_map, List.length_take_of_le (hScrAllLen ▸ hpLeScr)],
     htk _ _ hw7Le, htk _ _ hw8Le, htk _ _ hw9Le, htk _ _ hw10Le,
     htk _ _ hw11Le, htk _ _ hw12Le, htk _ _ hw13Le, htk _ _ hw14Le⟩
  have hTotLe64 : 8 * wws.length ≤ 2 ^ 64 := by
    rw [Nat.mul_comm]
    exact Nat.le_of_lt (Nat.lt_trans hlen60 (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hScrFit : 8 * scrWs0.length ≤ 2 ^ 64 := by
    rw [htk w2 wScr hw3Le]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_add_left _ _) hw3Le)) hTotLe64
  have hAlLe64 : bwenAlign8 p ≤ 2 ^ 64 := by
    rw [← hScrMul, Nat.mul_comm]; rwa [htk w2 wScr hw3Le] at hScrFit
  have hScrSplit : array64 (workPtr + BitVec.ofNat 64 (8 * w2)) scrWs0 =
      (array (t := i8) (workPtr + BitVec.ofNat 64 (8 * w2)) scrBs0 ⋆
        bytes (workPtr + BitVec.ofNat 64 (8 * w2 + p)) padBs) := by
    rw [array64_eq_bytes _ scrWs0 hScrFit]
    have htkLen : (scrAllBs.take p).length = p := List.length_take_of_le (hScrAllLen ▸ hpLeScr)
    change bytes (workPtr + BitVec.ofNat 64 (8 * w2)) scrAllBs = _
    conv => lhs; rw [(List.take_append_drop p scrAllBs).symm]
    rw [← bytes_join2 (workPtr + BitVec.ofNat 64 (8 * w2)) (scrAllBs.take p) padBs
      (by rw [htkLen, hPadLen, Nat.add_sub_of_le hpLeScr]; exact hAlLe64),
      htkLen, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes_eq_array_i8 _ (scrAllBs.take p) (by rw [htkLen]; exact Nat.le_trans hpLeScr hAlLe64)]
  have hFwd : ∀ m0, bytes workPtr (bytes64 wws) m0 →
      (array64 workPtr hdrWs0 ⋆
        BwenProbMem probPtr ps0 ⋆
        BwenVsolvCfgMem cfgPtr cfg0 ⋆
        BwenVsolvStateMem stPtr st0 ⋆
        VsolvWorkArraysMem workPtr n p ng sb0 ⋆ Rtail) m0 := by
    intro m0 hm0
    rw [← array64_eq_bytes workPtr wws hTotLe64] at hm0
    have hSplit14 : array64 workPtr wws =
        (array64 workPtr hdrWs0 ⋆
          (array64 (workPtr + BitVec.ofNat 64 (8 * w0)) betaWs0 ⋆
            (array64 (workPtr + BitVec.ofNat 64 (8 * w1)) thetaWs0 ⋆
              (array64 (workPtr + BitVec.ofNat 64 (8 * w2)) scrWs0 ⋆
                (array64 (workPtr + BitVec.ofNat 64 (8 * w3)) probWs0 ⋆
                  (array64 (workPtr + BitVec.ofNat 64 (8 * w4)) cfgWs0 ⋆
                    (array64 (workPtr + BitVec.ofNat 64 (8 * w5)) stWs0 ⋆
                      (array64 (workPtr + BitVec.ofNat 64 (8 * w6)) cn2Ws0 ⋆
                        (array64 (workPtr + BitVec.ofNat 64 (8 * w7)) cnhWs0 ⋆
                          (array64 (workPtr + BitVec.ofNat 64 (8 * w8)) gfrobWs0 ⋆
                            (array64 (workPtr + BitVec.ofNat 64 (8 * w9)) rWs0 ⋆
                              (array64 (workPtr + BitVec.ofNat 64 (8 * w10)) w2nWs0 ⋆
                                (array64 (workPtr + BitVec.ofNat 64 (8 * w11)) bPrevWs0 ⋆
                                  (array64 (workPtr + BitVec.ofNat 64 (8 * w12)) bTmpWs0 ⋆
                                    (array64 (workPtr + BitVec.ofNat 64 (8 * w13)) rTmpWs0 ⋆
                                      array64 (workPtr + BitVec.ofNat 64 (8 * w14))
                                        tailWs))))))))))))))) := by
      have hsumLe : 0 + [8, p, n, wScr, 13, 4, 21, p, p, effNg, n, 2 * n, p, p, n].sum ≤
          wws.length := by
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add]
        have heq : 8 + (p + (n + (wScr + (13 + (4 + (21 + (p + (p + (effNg + (n + (2 * n +
            (p + (p + n))))))))))))) = w14 := by
          dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]; ac_rfl
        rwa [heq]
      have hc := array64_split_chain workPtr wws 0
        [8, p, n, wScr, 13, 4, 21, p, p, effNg, n, 2 * n, p, p, n] hsumLe
      simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, BitVec.add_zero,
        List.drop_zero, Nat.zero_add] at hc
      exact hc
    rw [hSplit14, hScrSplit] at hm0
    rw [hOffs.1, hOffs.2.1, hOffs.2.2.1, hOffs.2.2.2.1, hOffs.2.2.2.2.1,
      hOffs.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.1,
      hOffs.2.2.2.2.2.2.2.2.2.2.2.2.1, hOffs.2.2.2.2.2.2.2.2.2.2.2.2.2] at hm0
    unfold BwenProbMem BwenVsolvCfgMem BwenVsolvStateMem VsolvWorkArraysMem
    dsimp only [Rtail, oScreen, sb0, probPtr, cfgPtr, stPtr]
    rw [bwenProbOfList_toWords hlenEqs.2.1, bwenVsolvCfgOfList_toWords hlenEqs.2.2.1,
      bwenVsolvStateOfList_toWords hlenEqs.2.2.2.1]
    exact sep_perm_slab_fwd hm0
  have hRevRaw : ∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
      (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' →
      (array64 workPtr hdrWs' ⋆
        BwenProbMem probPtr ps' ⋆
        BwenVsolvCfgMem cfgPtr cfg' ⋆
        BwenVsolvStateMem stPtr st' ⋆
        VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail) m' →
      ∃ wb' : List UInt8,
        wb'.length = wws.length * 8 ∧
        bytes workPtr wb' m' ∧
        wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
        (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs :=
    fun _ _ _ _ _ _ hhdrL hwf hm' =>
      vsolv_work_slab_rejoin_raw hlen60 hw14Le hPadLen hTailLen hhdrL hwf hm'
  refine ⟨hdrWs0, ps0, cfg0, st0, sb0, Rtail, hlenEqs.1, ?_, hFwd, hRevRaw, ?_⟩
  · intro _
    exact ⟨hlenEqs.2.2.2.2.1, hlenEqs.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.2.2.2.2.2.1, hlenEqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hlenEqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro hdrWs' ps' cfg' st' sb' m' hhdrL hwf hptrs hm'
    rw [vsolvStateMem_eq_of_ptrs hptrs] at hm'
    exact hRevRaw hdrWs' ps' cfg' st' sb' m' hhdrL hwf (sep_cast hm' (by simp only [sep_assoc]))

/-! ## 2. Zero-Clamp & Tier-1 Duality-to-Objective Helpers -/

public theorem bwenZeroClamp_boxFeas {n p : Nat} (B : BwenProblem n p) :
    B.BoxFeas (bwenZeroClamp B) :=
  fun j => ratClamp_mem (B.hbox j)

public theorem ivClamp_finite_eq_ratClamp {xW loW hiW : BitVec 64}
    (hx : f64IsFinite xW = true) (hlo : f64IsFinite loW = true) (hhi : f64IsFinite hiW = true) :
    let w := if fcmpLeaf .lt .d xW loW then loW
             else if fcmpLeaf .gt .d xW hiW then hiW
             else xW
    f64IsFinite w = true ∧
    f64ValRat w = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xW) := by
  dsimp only; unfold ratClamp
  by_cases h1 : fcmpLeaf .lt .d xW loW = true
  · have hlt : f64ValRat xW < f64ValRat loW := (fcmpLeaf_eq_rat_lt hx hlo).mp h1
    rw [ite_eq_left h1, ite_eq_left hlt]; exact ⟨hlo, rfl⟩
  · have hnlt : ¬(f64ValRat xW < f64ValRat loW) := fun h => h1 ((fcmpLeaf_eq_rat_lt hx hlo).mpr h)
    rw [ite_eq_right h1, ite_eq_right hnlt]
    by_cases h2 : fcmpLeaf .gt .d xW hiW = true
    · have hgt : f64ValRat hiW < f64ValRat xW := (fcmpLeaf_eq_rat_gt hx hhi).mp h2
      rw [ite_eq_left h2, ite_eq_left hgt]; exact ⟨hhi, rfl⟩
    · have hngt : ¬(f64ValRat hiW < f64ValRat xW) :=
        fun h => h2 ((fcmpLeaf_eq_rat_gt hx hhi).mpr h)
      rw [ite_eq_right h2, ite_eq_right hngt]; exact ⟨hx, rfl⟩

public theorem ivClamp_zero_eq_bwenZeroClamp {loW hiW : BitVec 64}
    (hlo : f64IsFinite loW = true) (hhi : f64IsFinite hiW = true)
    (hle : f64ValRat loW ≤ f64ValRat hiW) :
    let w := if fcmpLeaf .lt .d 0#64 loW then loW
             else if fcmpLeaf .gt .d 0#64 hiW then hiW
             else 0#64
    f64IsFinite w = true ∧
    f64ValRat w = ratClamp (f64ValRat loW) (f64ValRat hiW) 0 ∧
    f64ValRat loW ≤ f64ValRat w ∧ f64ValRat w ≤ f64ValRat hiW := by
  have ⟨hf, hv⟩ := ivClamp_finite_eq_ratClamp f64IsFinite_zero hlo hhi
  rw [f64ValRat_zero] at hv
  have hmem := ratClamp_mem (x := 0) hle
  exact ⟨hf, hv, hv ▸ hmem.1, hv ▸ hmem.2⟩

public theorem hbwen_of_validated_ng0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hval : ValidatedProb ps pb P) (hng0 : P.ng = 0) :
    ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 :=
  fun g => Or.inl ((hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hng0).2.2 g).1

private theorem exists_normBounds (P : UnifiedProb) (β : RVec P.p) :
    ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ := by
  refine ⟨fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1, fun g => ?_⟩
  let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
  have hnn : 0 ≤ a := rangeSum_nonneg fun j _ _ => ratSq_nonneg (β j)
  refine ⟨Rat.add_nonneg hnn (by decide), ?_⟩
  change a ≤ ratSq (a + 1); unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_one, Rat.one_mul]
  have h2 : a ≤ a + (a + 1) := r_le_add_r (Rat.add_nonneg hnn (by decide))
  have h3 := r_le_add_l (a := a * a) (Rat.mul_nonneg hnn hnn) (b := a + (a + 1))
  rw [Rat.add_assoc (a * a) a, ← Rat.add_assoc (a * a) a]; rw [Rat.add_assoc (a * a) a]
  exact r_tr h2 h3

private theorem tier1_obj_sub_le_of_cert {P : UnifiedProb} {betaWs : List (BitVec 64)}
    {tol Dlo Phi ghi : BitVec 64}
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    {βstar : RVec P.p}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    B.BoxFeas β ∧ B.obj β - B.obj βstar ≤ f64ValRat tol := by
  obtain ⟨_, hβ, hgap, _⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
  have ⟨h1, h2⟩ := hgap βstar hstar
  exact ⟨hw.2.2.2.2.2.2.2.2.2.1, hβ, Rat.le_trans h1 h2⟩

public theorem tier1_obj_sub_le_of_cert_validated {ps : BwenProbStruct} {pb : ProbBufs} {P :
    UnifiedProb}
    {betaWs : List (BitVec 64)} {tol Dlo Phi ghi : BitVec 64}
    (hval : ValidatedProb ps pb P) (hng0 : P.ng = 0)
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    {βstar : RVec P.p}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    B.BoxFeas β ∧ B.obj β - B.obj βstar ≤ f64ValRat tol :=
  tier1_obj_sub_le_of_cert hw loVal hiVal hlo hhi hcurv (hbwen_of_validated_ng0 hval hng0) hstar

public theorem tier1_primal_lower_le_obj {P : UnifiedProb} {pLo : BitVec 64}
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (β : RVec P.p)
    (hPlo : ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ → f64ValRat pLo ≤ P.unifiedObj β sβ) :
    f64ValRat pLo ≤ (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj β := by
  obtain ⟨sβ, hsβ⟩ := exists_normBounds P β
  rw [P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ]
  exact hPlo sβ hsβ

public theorem tier1_obj_le_primal_upper {P : UnifiedProb} {pHi : BitVec 64}
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (β : RVec P.p) (sβ : Fin P.effNg → Rat)
    (hPhi : P.unifiedObj β sβ ≤ f64ValRat pHi) :
    (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj β ≤ f64ValRat pHi := by
  rw [P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ]
  exact hPhi

public theorem unifiedProb_eq_of_fields {P P' : UnifiedProb}
    (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng)
    (hX : ∀ i j, P'.X i j =
      P.X ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩)
    (hY : ∀ i, P'.y i = P.y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩)
    (hC : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.lamNeg j = P.lamNeg ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.rho j = P.rho ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.lo j = P.lo ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.hi j = P.hi ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩)
    (hGp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hGk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
                P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) :
    P' = P := by
  cases P; cases P'
  dsimp only at hn hp hng hX hY hC hGp hGk
  subst hn; subst hp; subst hng
  have hX' : _ = _ := funext fun i => funext fun j => by simpa using hX i j
  have hY' : _ = _ := funext fun i => by simpa using hY i
  have hLp : _ = _ := funext fun j => by simpa using (hC j).1
  have hLn : _ = _ := funext fun j => by simpa using (hC j).2.1
  have hRh : _ = _ := funext fun j => by simpa using (hC j).2.2.1
  have hLo : _ = _ := funext fun j => by simpa using (hC j).2.2.2.1
  have hHi : _ = _ := funext fun j => by simpa using (hC j).2.2.2.2
  have hGp' : _ = _ := funext fun k => by simpa using hGp k
  have hGk' : _ = _ := funext fun g => by simpa using (hGk g).1
  have hGw' : _ = _ := funext fun g => by simpa using (hGk g).2
  subst hX'; subst hY'; subst hLp; subst hLn; subst hRh; subst hLo; subst hHi
  subst hGp'; subst hGk'; subst hGw'
  rfl

/-! ## 3. IEEE-754 Scalar Proximal Step Rounding Bound -/

private theorem ratSoftAsym_mono_sub {lp ln x y : Rat} (hlam : 0 ≤ lp + ln) (hxy : x ≤ y) :
    0 ≤ ratSoftAsym lp ln y - ratSoftAsym lp ln x ∧
    ratSoftAsym lp ln y - ratSoftAsym lp ln x ≤ y - x := by
  have hnl : -ln ≤ lp := by
    have h := r_ar (c := -ln) hlam; rwa [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel,
      Rat.add_zero] at h
  have hsub_eq : ∀ a b : Rat, (a - lp) - (b - lp) = a - b := fun a b => by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show a + -lp + (-b + lp) = a + -b + (-lp + lp) by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
  have hadd_eq : ∀ a b : Rat, (a + ln) - (b + ln) = a - b := fun a b => by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
      show a + ln + (-b + -ln) = a + -b + (ln + -ln) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  unfold ratSoftAsym
  by_cases hx1 : lp < x
  · have hy1 : lp < y := Rat.not_le.mp fun h => Rat.not_le.mpr hx1 (r_tr hxy h)
    rw [ite_eq_left hx1, ite_eq_left hy1, hsub_eq]; exact ⟨r_sub_nn hxy, Rat.le_refl⟩
  · rw [ite_eq_right hx1]
    have hxle : x ≤ lp := Rat.not_lt.mp hx1
    by_cases hx2 : x < -ln
    · rw [ite_eq_left hx2]
      by_cases hy1 : lp < y
      · rw [ite_eq_left hy1]
        have h1 : 0 ≤ (y - lp) - (x + ln) := r_sub_nn (r_tr (r_ar (Rat.le_of_lt hx2) |> fun h =>
          by rwa [Rat.neg_add_cancel] at h) (r_sub_nn (Rat.le_of_lt hy1)))
        have h2 : (y - lp) - (x + ln) ≤ y - x := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg,
            show y + -lp + (-x + -ln) = (y + -x) + -(lp + ln) by rw [Rat.neg_add]; ac_rfl]
          have h := r_al (c := y + -x) (by have := Rat.neg_le_neg hlam; rwa [Rat.neg_zero] at this)
          rwa [Rat.add_zero] at h
        exact ⟨h1, h2⟩
      · rw [ite_eq_right hy1]
        by_cases hy2 : y < -ln
        · rw [ite_eq_left hy2, hadd_eq]; exact ⟨r_sub_nn hxy, Rat.le_refl⟩
        · rw [ite_eq_right hy2]
          have hyle : -ln ≤ y := Rat.not_lt.mp hy2
          have h1 : 0 ≤ 0 - (x + ln) := by
            rw [Rat.sub_eq_add_neg, Rat.zero_add]; exact r_neg_nn (by
              have h := r_ar (c := ln) (Rat.le_of_lt hx2); rwa [Rat.neg_add_cancel] at h)
          have h2 : 0 - (x + ln) ≤ y - x := by
            rw [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_add, Rat.add_comm (-x),
              ← Rat.sub_eq_add_neg]; exact r_sub_le hyle Rat.le_refl
          exact ⟨h1, h2⟩
    · rw [ite_eq_right hx2]
      have hxge : -ln ≤ x := Rat.not_lt.mp hx2
      by_cases hy1 : lp < y
      · rw [ite_eq_left hy1, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
        exact ⟨r_sub_nn (Rat.le_of_lt hy1), r_sub_le Rat.le_refl hxle⟩
      · rw [ite_eq_right hy1, ite_eq_right (Rat.not_lt.mpr (r_tr hxge hxy)), Rat.sub_self]
        exact ⟨Rat.le_refl, r_sub_nn hxy⟩

public theorem ratSoftAsym_lipschitz {lp ln x y : Rat} (hlam : 0 ≤ lp + ln) :
    (ratSoftAsym lp ln x - ratSoftAsym lp ln y).abs ≤ (x - y).abs := by
  rcases Rat.le_total (a := x) (b := y) with hxy | hyx
  · have ⟨h0, hle⟩ := ratSoftAsym_mono_sub hlam hxy
    rw [← rat_abs_neg, r_neg_sub, r_abs_nn h0, ← rat_abs_neg (x - y), r_neg_sub,
      r_abs_nn (r_sub_nn hxy)]
    exact hle
  · have ⟨h0, hle⟩ := ratSoftAsym_mono_sub hlam hyx
    rw [r_abs_nn h0, r_abs_nn (r_sub_nn hyx)]; exact hle

public theorem ratSoftAsym_abs_le {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  have h0 : ratSoftAsym lp ln 0 = 0 := by
    unfold ratSoftAsym
    rw [ite_eq_right (Rat.not_lt.mpr hlp),
      ite_eq_right (Rat.not_lt.mpr (by have := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at this))]
  have h := ratSoftAsym_lipschitz (x := x) (y := 0) (Rat.add_nonneg hlp hln)
  rwa [h0, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.add_zero] at h

private theorem scalar_prox_step_ieee754_err
    {cJ aJ lp ln loJ hiJ numFl quotFl newB : BitVec 64}
    {gEx dEx δc δa : Rat}
    (_hcF : f64IsFinite cJ = true) (haF : f64IsFinite aJ = true)
    (_hlpF : f64IsFinite lp = true) (_hlnF : f64IsFinite ln = true)
    (_hloF : f64IsFinite loJ = true) (_hhiF : f64IsFinite hiJ = true)
    (hlam : 0 ≤ f64ValRat lp + f64ValRat ln) (hbox : f64ValRat loJ ≤ f64ValRat hiJ)
    (haPos : 0 < f64ValRat aJ) (hdPos : 0 < dEx)
    (hδc : (f64ValRat cJ - gEx).abs ≤ δc) (hδa : (f64ValRat aJ - dEx).abs ≤ δa)
    (hnumF : f64IsFinite numFl = true)
    (hnumErr : (f64ValRat numFl - ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)).abs ≤
      u64 * (ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)).abs)
    (hquotF : f64IsFinite quotFl = true)
    (hquotEq : quotFl = f64Div numFl aJ)
    (hnewEq : f64ValRat newB = ratClamp (f64ValRat loJ) (f64ValRat hiJ) (f64ValRat quotFl)) :
    let sC := ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)
    let sEx := ratSoftAsym (f64ValRat lp) (f64ValRat ln) gEx
    (f64ValRat loJ ≤ f64ValRat newB ∧ f64ValRat newB ≤ f64ValRat hiJ) ∧
    (f64ValRat newB - ratClamp (f64ValRat loJ) (f64ValRat hiJ) (sEx / dEx)).abs ≤
      (1 + u64) * u64 * sC.abs / f64ValRat aJ +
      u64 * sC.abs / f64ValRat aJ +
      δc / f64ValRat aJ + sEx.abs * δa / (f64ValRat aJ * dEx) + eta64 := by
  intro sC sEx
  refine ⟨hnewEq ▸ ratClamp_mem hbox, ?_⟩
  rw [hnewEq]
  have hcl := ratClamp_nonexpansive (x := f64ValRat quotFl) (y := sEx / dEx) hbox
  have hdivErr : MixedRnErr u64 eta64 (f64ValRat numFl / f64ValRat aJ) (f64ValRat quotFl) := by
    rw [hquotEq]; exact fdiv_mixedRnErr hnumF haF (Rat.ne_of_gt haPos) (hquotEq ▸ hquotF)
  unfold MixedRnErr at hdivErr
  have hnumAbs : (f64ValRat numFl).abs ≤ (1 + u64) * sC.abs := by
    rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]
    exact r_tr r_abs_le_of_diff (r_ar hnumErr)
  have hdiv1 : (f64ValRat numFl / f64ValRat aJ).abs ≤ (1 + u64) * sC.abs / f64ValRat aJ := by
    rw [r_abs_div_pos haPos]; exact rat_div_le_div_of_nonneg_right hnumAbs haPos
  have hdiv2 : (f64ValRat numFl / f64ValRat aJ - sC / f64ValRat aJ).abs ≤
      u64 * sC.abs / f64ValRat aJ := by
    rw [← r_sub_div, r_abs_div_pos haPos]; exact rat_div_le_div_of_nonneg_right hnumErr haPos
  have hdiv3 : (sC / f64ValRat aJ - sEx / f64ValRat aJ).abs ≤ δc / f64ValRat aJ := by
    rw [← r_sub_div, r_abs_div_pos haPos]
    exact rat_div_le_div_of_nonneg_right (r_tr (ratSoftAsym_lipschitz hlam) hδc) haPos
  have hdiv4 : (sEx / f64ValRat aJ - sEx / dEx).abs ≤ sEx.abs * δa / (f64ValRat aJ * dEx) := by
    have hposProd := rat_mul_pos haPos hdPos
    have heq : sEx / f64ValRat aJ - sEx / dEx =
        (sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx) := by
      have haNe := Rat.ne_of_gt haPos; have hdNe := Rat.ne_of_gt hdPos
      have hm : (sEx / f64ValRat aJ - sEx / dEx) * (f64ValRat aJ * dEx) =
          sEx * (dEx - f64ValRat aJ) := by
        rw [r_sub_mul, show sEx / f64ValRat aJ * (f64ValRat aJ * dEx) =
          (sEx / f64ValRat aJ * f64ValRat aJ) * dEx by ac_rfl, r_div_mul_cancel haNe,
          show sEx / dEx * (f64ValRat aJ * dEx) = (sEx / dEx * dEx) * f64ValRat aJ by ac_rfl,
          r_div_mul_cancel hdNe, r_mul_sub]
      exact (Rat.mul_div_cancel (Rat.ne_of_gt hposProd)).symm.trans (congrArg (· / _) hm)
    rw [heq, r_abs_div_pos hposProd, rat_abs_mul, ← rat_abs_neg (dEx - f64ValRat aJ), r_neg_sub]
    exact rat_div_le_div_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hδa (rat_abs_nonneg _)) hposProd
  have hu : u64 * (f64ValRat numFl / f64ValRat aJ).abs ≤
      (1 + u64) * u64 * sC.abs / f64ValRat aJ := by
    have hm := Rat.mul_le_mul_of_nonneg_left hdiv1 (Rat.le_of_lt u64_pos)
    rwa [Rat.div_def, Rat.div_def,
      show u64 * ((1 + u64) * sC.abs * (f64ValRat aJ)⁻¹) =
        (1 + u64) * u64 * sC.abs * (f64ValRat aJ)⁻¹ by ac_rfl] at hm
  have hqErr : (f64ValRat quotFl - f64ValRat numFl / f64ValRat aJ).abs ≤
      (1 + u64) * u64 * sC.abs / f64ValRat aJ + eta64 := r_tr hdivErr (r_ar hu)
  have h12 : (f64ValRat quotFl - sEx / dEx).abs ≤
      ((1 + u64) * u64 * sC.abs / f64ValRat aJ + eta64) +
      (u64 * sC.abs / f64ValRat aJ + (δc / f64ValRat aJ + sEx.abs * δa / (f64ValRat aJ * dEx))) :=
    r_tr (r_abs_tri (b := f64ValRat numFl / f64ValRat aJ)) (r_add_le hqErr
      (r_tr (r_abs_tri (b := sC / f64ValRat aJ)) (r_add_le hdiv2
        (r_tr (r_abs_tri (b := sEx / f64ValRat aJ)) (r_add_le hdiv3 hdiv4)))))
  rw [show ((1 + u64) * u64 * sC.abs / f64ValRat aJ + eta64) +
      (u64 * sC.abs / f64ValRat aJ + (δc / f64ValRat aJ + sEx.abs * δa / (f64ValRat aJ * dEx))) =
      (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
      δc / f64ValRat aJ + sEx.abs * δa / (f64ValRat aJ * dEx) + eta64 by ac_rfl] at h12
  exact r_tr hcl h12

/-! ## 4. `BwenBoxRegime` Closed-Form No-Overflow & Single-Coordinate CCD Step Discharge -/

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)

private theorem rat_mul_le_mul {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
    (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private theorem pow2Z_lt_of_lt {a b : Int} (h : a < b) : pow2Z a < pow2Z b := by
  have hle : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (Int.add_one_le_of_lt h)
  rw [pow2Z_add_one, r_two_mul] at hle
  have hlt : pow2Z a < pow2Z a + pow2Z a :=
    Rat.not_le.mp fun h1 => Rat.not_le.mpr (pow2Z_pos a) (by
      have h2 := r_ar (c := -pow2Z a) h1
      rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2)
  exact rat_lt_of_lt_of_le hlt hle

private theorem pow2Z_sum_le {x y : Rat} {a b k c : Int}
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (ha : a ≤ k) (hb : b ≤ k) (hc : k + 1 = c) :
    x + y ≤ pow2Z c := by
  have h1 := Rat.le_trans hx (pow2Z_le_of_le ha)
  have h2 := Rat.le_trans hy (pow2Z_le_of_le hb)
  rw [← hc, pow2Z_add_one, r_two_mul]; exact r_add_le h1 h2

private theorem pow2Z_mul_le {x y : Rat} {a b c : Int}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : a + b = c) :
    x * y ≤ pow2Z c := by
  rw [← hc, pow2Z_add]; exact rat_mul_le_mul hx0 hy0 hx hy

private theorem pow2Z_two_mul_le {x : Rat} {a c : Int}
    (hx : x ≤ pow2Z a) (hc : a + 1 = c) : 2 * x ≤ pow2Z c := by
  rw [← hc, pow2Z_add_one]; exact Rat.mul_le_mul_of_nonneg_left hx (by decide)

private theorem u64_le_pow2Z : u64 ≤ pow2Z (-53) := Rat.le_refl
private theorem eta64_le_pow2Z : eta64 ≤ pow2Z (-1075) := Rat.le_refl

private theorem bwenMaxDim_le_pow2Z20 {k : Nat} (hk : k ≤ bwenMaxDim) :
    (k : Rat) ≤ pow2Z 20 := by
  have h20 : pow2Z 20 = ((bwenMaxDim : Nat) : Rat) := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]; rfl
  rw [h20]; exact Rat.natCast_le_natCast.mpr hk

private theorem u64_le_half : u64 ≤ 1 / 2 := by
  unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)

public theorem pow2Z_900_lt_maxFinP : pow2Z 900 < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have h1 : (1 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by decide : 1 ≤ 2 ^ 53 - 1)
  have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos 971))
  rw [Rat.one_mul] at hm
  exact rat_lt_of_lt_of_le (pow2Z_lt_of_lt (by decide : (900 : Int) < 971)) hm

private theorem pow2Z_le_lt_maxFinP {x : Rat} {e : Int} (hx : x ≤ pow2Z e) (he : e ≤ 900) :
    x < f64ValRat ivMaxFinP :=
  rat_lt_of_le_of_lt (Rat.le_trans hx (pow2Z_le_of_le he)) pow2Z_900_lt_maxFinP

private theorem k_mul_u64_le_half {k : Nat} (hk : k ≤ 2 ^ 21) : (k : Rat) * u64 ≤ 1 / 2 := by
  have hkR : (k : Rat) ≤ pow2Z 21 := by
    rw [show (21 : Int) = ((21 : Nat) : Int) from rfl, pow2Z_ofNat_eq 21]
    exact Rat.natCast_le_natCast.mpr hk
  have hm := Rat.mul_le_mul_of_nonneg_right hkR (Rat.le_of_lt u64_pos)
  unfold u64 at hm ⊢; rw [← pow2Z_add] at hm
  have hle := pow2Z_le_of_le (by decide : (21 : Int) + -53 ≤ -1)
  rw [pow2Z_neg_one] at hle
  exact Rat.le_trans hm hle

public theorem ratPow_one_add_u64_sub_one_le {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k - 1 ≤ 2 * (k : Rat) * u64 := by
  have hku := k_mul_u64_le_half hk
  have hlt1 : (k : Rat) * u64 < 1 := rat_lt_of_le_of_lt hku
    (by have h := r_ar (c := (1 / 2 : Rat)) (Rat.le_of_lt r_half_pos)
        rw [Rat.zero_add, r_half_add_half] at h
        exact Rat.not_le.mp fun hle => Rat.not_le.mpr r_half_pos (by
          have h1 := r_sub_le hle (Rat.le_refl (a := (1 / 2 : Rat)))
          rwa [r_one_sub_half, Rat.sub_self] at h1))
  have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) k hlt1
  unfold highamGamma at hgam
  have hhalf_le : 1 / 2 ≤ 1 - (k : Rat) * u64 := by
    rw [← r_one_sub_half]; exact r_sub_le Rat.le_refl hku
  have hden : 0 < 1 - (k : Rat) * u64 := rat_lt_of_lt_of_le r_half_pos hhalf_le
  have hdiv : ((k : Rat) * u64) / (1 - (k : Rat) * u64) ≤ 2 * (k : Rat) * u64 := by
    rw [rat_div_le_iff hden]
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt u64_pos)
    have h1 := Rat.mul_le_mul_of_nonneg_left hhalf_le
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hnn)
    rw [show 2 * ((k : Rat) * u64) * (1 / 2) = (2 * (1 / 2)) * ((k : Rat) * u64) by ac_rfl,
      r_two_mul_half, Rat.one_mul] at h1
    rwa [Rat.mul_assoc 2]
  exact Rat.le_trans hgam hdiv

public theorem ratPow_one_add_u64_le_two {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k ≤ 2 := by
  have h1 := r_ar (c := (1 : Rat)) (ratPow_one_add_u64_sub_one_le hk)
  rw [Rat.sub_add_cancel] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left (k_mul_u64_le_half hk) (by decide : (0 : Rat) ≤ 2)
  rw [r_two_mul_half, ← Rat.mul_assoc] at h2
  have h3 := r_ar (c := (1 : Rat)) h2; rw [← r_two_mul 1, Rat.mul_one] at h3
  exact r_tr h1 h3

public theorem fmaEtaCoeff_u64_le_two_mul {k : Nat} (hk : k ≤ 2 ^ 21) :
    fmaEtaCoeff u64 k ≤ 2 * (k : Rat) := by
  have h1 := fmaEtaCoeff_le (Rat.le_of_lt u64_pos) k
  have h2 := Rat.mul_le_mul_of_nonneg_left (ratPow_one_add_u64_le_two hk)
    (Rat.natCast_nonneg (a := k))
  rw [Rat.mul_comm (k : Rat) 2] at h2; exact r_tr h1 h2

public theorem colSq_dot_bound_of_pow200 {n : Nat} (hn : n ≤ bwenMaxDim) {x : RVec n}
    (hx : ∀ i : Fin n, (x i).abs ≤ pow2Z 200) :
    2 * finSum (fun i : Fin n => (x i * x i).abs) + 2 * (n : Rat) * eta64 < pow2Z 900 := by
  have hsq : finSum (fun i : Fin n => (x i * x i).abs) ≤ (n : Rat) * pow2Z 400 := by
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact pow2Z_mul_le (rat_abs_nonneg _) (rat_abs_nonneg _) (hx i) (hx i) rfl
  have hn20 : (n : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hn
  have h1 : 2 * finSum (fun i : Fin n => (x i * x i).abs) ≤ pow2Z 421 := by
    have hm1 := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt (pow2Z_pos 400))
      hn20 Rat.le_refl (c := 420) rfl
    exact pow2Z_two_mul_le (Rat.le_trans hsq hm1) (c := 421) rfl
  have h2 : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      hn20 eta64_le_pow2Z (c := -1055) rfl
    have h2m := pow2Z_two_mul_le hm (c := -1054) rfl
    rwa [← Rat.mul_assoc] at h2m
  have hsum := pow2Z_sum_le h1 h2 (k := 421) (c := 422) (by decide) (by decide) rfl
  exact rat_lt_of_le_of_lt hsum (pow2Z_lt_of_lt (by decide))

private theorem ccdDriftBound_zero {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    ccdDriftBound R 0 = R.δ_r0 := by
  unfold ccdDriftBound; rw [ratPow_zero]
  change 1 * (R.δ_r0 + (0 : Rat) * _) = R.δ_r0
  rw [Rat.zero_mul, Rat.add_zero, Rat.one_mul]

private theorem ccdDriftBound_mono {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j k : Nat} (hjk : j ≤ k) :
    ccdDriftBound R j ≤ ccdDriftBound R k := by
  unfold ccdDriftBound
  have hAr : 0 ≤ 4 * u64 * R.M_r + eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg) (Rat.le_of_lt eta64_pos)
  have h1u : 1 ≤ 1 + u64 := r_le_add_r (Rat.le_of_lt u64_pos)
  have hpow := ratPow_mono_of_ge_one h1u hjk
  have hlin := r_al (c := R.δ_r0)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hjk) hAr)
  have hnn1 : 0 ≤ ratPow (1 + u64) j := ratPow_nonneg (r_tr (by decide) h1u) j
  have hnn2 : 0 ≤ R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64) :=
    Rat.add_nonneg R.δ_r0_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hAr)
  exact rat_mul_le_mul hnn1 hnn2 hpow hlin

public theorem ccdDriftBound_le_δ_rMax {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j : Nat} (hj : j ≤ p) :
    ccdDriftBound R j ≤ R.δ_rMax := by
  refine Rat.le_trans (ccdDriftBound_mono R hj) ?_
  unfold ccdDriftBound BwenBoxRegime.δ_r0 BwenBoxRegime.δ_rMax
  have hp21 : p ≤ 2 ^ 21 := Nat.le_trans R.hDims.2.2.2 (by decide)
  have hpow := ratPow_one_add_u64_le_two hp21
  have hAr : 0 ≤ 4 * u64 * R.M_r + eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg) (Rat.le_of_lt eta64_pos)
  have hinner : 0 ≤ (2 * (p : Rat) * u64 * R.M_r + 2 * (p : Rat) * eta64) +
      (p : Rat) * (4 * u64 * R.M_r + eta64) :=
    Rat.add_nonneg R.δ_r0_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hAr)
  have hm := Rat.mul_le_mul_of_nonneg_right hpow hinner
  have heq : 2 * ((2 * (p : Rat) * u64 * R.M_r + 2 * (p : Rat) * eta64) +
      (p : Rat) * (4 * u64 * R.M_r + eta64)) =
      12 * (p : Rat) * u64 * R.M_r + 6 * (p : Rat) * eta64 := by
    have h12 : (12 : Rat) = 2 * 2 + 2 * 4 := by
      change ((12 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat) +
        ((2 : Nat) : Rat) * ((4 : Nat) : Rat)
      rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add]
    have h6 : (6 : Rat) = 2 * 2 + 2 := by
      change ((6 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat) + ((2 : Nat) : Rat)
      rw [← Rat.natCast_mul, ← Rat.natCast_add]
    rw [Rat.mul_add (p : Rat), Rat.mul_add 2, Rat.mul_add 2, Rat.mul_add 2, h12, h6]
    simp only [Rat.add_mul]
    rw [show 2 * ((p : Rat) * eta64) = 2 * (p : Rat) * eta64 by ac_rfl]; ac_rfl
  rwa [heq] at hm

private theorem regime_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 421 ∧
    R.δ_rMax ≤ pow2Z 393 ∧
    R.M_rHat ≤ pow2Z 422 ∧
    2 * R.M_r + 2 * (p : Rat) * eta64 < pow2Z 900 ∧
    2 * (n : Rat) * ratSq R.M_X + 2 * (n : Rat) * eta64 < pow2Z 900 ∧
    2 * (n : Rat) * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64 < pow2Z 900 ∧
    R.δ_r0 ≤ R.δ_rMax ∧
    pow2Z 900 < f64ValRat ivMaxFinP := by
  have ⟨hn1, hnM, hp1, hpM⟩ := R.hDims
  have ⟨hMXb, hMyb, hMβb, _, _, _, _⟩ := R.hNoOverflow
  have hn20 : (n : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hnM
  have hp20 : (p : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hpM
  have hMr : R.M_r ≤ pow2Z 421 := by
    unfold BwenBoxRegime.M_r
    have h1 := pow2Z_mul_le (Rat.natCast_nonneg (a := p)) R.hMX hp20 hMXb (c := 220) rfl
    have h2 := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) R.hMX) R.hMβ h1 hMβb
      (c := 420) rfl
    exact pow2Z_sum_le hMyb h2 (k := 420) (c := 421) (by decide) (by decide) rfl
  have hδrMax : R.δ_rMax ≤ pow2Z 393 := by
    unfold BwenBoxRegime.δ_rMax
    have h12 : (12 : Rat) ≤ pow2Z 4 := by
      rw [show (4 : Int) = ((4 : Nat) : Int) from rfl, pow2Z_ofNat_eq 4]; decide
    have h6 : (6 : Rat) ≤ pow2Z 3 := by
      rw [show (3 : Int) = ((3 : Nat) : Int) from rfl, pow2Z_ofNat_eq 3]; decide
    have ha := pow2Z_mul_le (by decide) r_nn h12 hp20 (c := 24) rfl
    have hb := pow2Z_mul_le (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos) ha u64_le_pow2Z
      (c := -29) rfl
    have hc := pow2Z_mul_le (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg hb hMr (c := 392) rfl
    have hd1 := pow2Z_mul_le (by decide) r_nn h6 hp20 (c := 23) rfl
    have hd2 := pow2Z_mul_le (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos) hd1 eta64_le_pow2Z
      (c := -1052) rfl
    exact pow2Z_sum_le hc hd2 (k := 392) (c := 393) (by decide) (by decide) rfl
  have hMrHat : R.M_rHat ≤ pow2Z 422 :=
    pow2Z_sum_le hMr hδrMax (k := 421) (c := 422) (by decide) (by decide) rfl
  have hEtaP : 2 * (p : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le r_nn (Rat.le_of_lt eta64_pos) hp20 eta64_le_pow2Z (c := -1055) rfl
    have h2 := pow2Z_two_mul_le hm (c := -1054) rfl; rwa [← Rat.mul_assoc] at h2
  have hEtaN : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le r_nn (Rat.le_of_lt eta64_pos) hn20 eta64_le_pow2Z (c := -1055) rfl
    have h2 := pow2Z_two_mul_le hm (c := -1054) rfl; rwa [← Rat.mul_assoc] at h2
  have hRef : 2 * R.M_r + 2 * (p : Rat) * eta64 < pow2Z 900 :=
    rat_lt_of_le_of_lt
      (pow2Z_sum_le (pow2Z_two_mul_le hMr (c := 422) rfl) hEtaP (k := 422) (c := 423)
        (by decide) (by decide) rfl)
      (pow2Z_lt_of_lt (by decide))
  have hCol : 2 * (n : Rat) * ratSq R.M_X + 2 * (n : Rat) * eta64 < pow2Z 900 := by
    have hMX2 : ratSq R.M_X ≤ pow2Z 400 := pow2Z_mul_le R.hMX R.hMX hMXb hMXb (c := 400) rfl
    have hm := pow2Z_mul_le r_nn (ratSq_nonneg R.M_X) hn20 hMX2 (c := 420) rfl
    have h1 : 2 * (n : Rat) * ratSq R.M_X ≤ pow2Z 421 := by
      have h2 := pow2Z_two_mul_le hm (c := 421) rfl; rwa [← Rat.mul_assoc] at h2
    exact rat_lt_of_le_of_lt
      (pow2Z_sum_le h1 hEtaN (k := 421) (c := 422) (by decide) (by decide) rfl)
      (pow2Z_lt_of_lt (by decide))
  have h1 := pow2Z_mul_le r_nn R.hMX hn20 hMXb (c := 220) rfl
  have h2 := pow2Z_mul_le (r_mn r_nn R.hMX) R.M_rHat_nonneg h1 hMrHat (c := 642) rfl
  have hCorr : 2 * (n : Rat) * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64 < pow2Z 900 := by
    have hm := pow2Z_two_mul_le h2 (c := 643) rfl
    rw [← Rat.mul_assoc, ← Rat.mul_assoc] at hm
    exact rat_lt_of_le_of_lt
      (pow2Z_sum_le hm hEtaN (k := 643) (c := 644) (by decide) (by decide) rfl)
      (pow2Z_lt_of_lt (by decide))
  exact ⟨hMr, hδrMax, hMrHat, hRef, hCol, hCorr,
    ccdDriftBound_zero R ▸ ccdDriftBound_le_δ_rMax R (Nat.zero_le p), pow2Z_900_lt_maxFinP⟩

public theorem regime_res_abs_le {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) :
    (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r ∧
    (B.res β i).abs ≤ R.M_r := by
  have hsum : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
    rw [Rat.mul_assoc, ← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.boxFeas_abs_le hβ j)
  have h1 : (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r := by
    unfold BwenBoxRegime.M_r; exact r_add_le (R.hy i) hsum
  refine ⟨h1, ?_⟩
  unfold BwenProblem.res vecSub BwenProblem.matVec
  have htri := rat_abs_add_le (B.y i) (-(finSum fun j => B.X i j * β j))
  rw [← Rat.sub_eq_add_neg, rat_abs_neg] at htri
  exact r_tr htri (r_tr (r_al (finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j))) h1)

public theorem regime_refresh_residual_drift {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) :
    0 ≤ R.M_r ∧
    (∀ i : Fin n, (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r) ∧
    2 * R.M_r + 2 * (p : Rat) * eta64 < pow2Z 900 ∧
    (∀ rWs : List (BitVec 64),
      (∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64) - B.res β i).abs ≤
          2 * (p : Rat) * u64 * R.M_r + 2 * (p : Rat) * eta64) →
      ∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64) - B.res β i).abs ≤ ccdDriftBound R 0) := by
  refine ⟨R.M_r_nonneg, fun i => (regime_res_abs_le R hβ i).1, (regime_pow2_bounds R).2.2.2.1,
    fun rWs hr i => ?_⟩
  rw [ccdDriftBound_zero R]
  exact hr i

public theorem regime_dot_precond_corr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) {rVec : RVec n} {δr : Rat}
    (hδr : δr ≤ R.δ_rMax) (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ δr) (j : Fin p) :
    finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤ (n : Rat) * R.M_X * R.M_rHat ∧
    2 * finSum (fun i : Fin n => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64 < pow2Z 900 := by
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ R.M_rHat := fun i => by
    unfold BwenBoxRegime.M_rHat
    rw [Rat.add_comm]
    exact r_tr r_abs_le_of_diff (r_add_le (r_tr (hrDrift i) hδr) (regime_res_abs_le R hβ i).2)
  have habs' : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤ (n : Rat) * R.M_X * R.M_rHat := by
    rw [Rat.mul_assoc, ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrHat i)
  refine ⟨habs', ?_⟩
  have hm := Rat.mul_le_mul_of_nonneg_left habs' (by decide : (0 : Rat) ≤ 2)
  rw [← Rat.mul_assoc, ← Rat.mul_assoc] at hm
  exact rat_lt_of_le_of_lt (r_ar hm) (regime_pow2_bounds R).2.2.2.2.2.1

private theorem fdiv_zero_left_props {aJ : BitVec 64}
    (haF : f64IsFinite aJ = true) (haNe : f64ValRat aJ ≠ 0) :
    f64IsFinite (f64Div 0#64 aJ) = true ∧ f64ValRat (f64Div 0#64 aJ) = 0 := by
  have ⟨_, hno⟩ := fdiv_nearestOrOverflow f64IsFinite_zero haF haNe
  have hval0 : f64ValRat 0#64 / f64ValRat aJ = 0 := by
    rw [f64ValRat_zero, Rat.div_def, Rat.zero_mul]
  rw [hval0] at hno
  have hlt : (0 : Rat).abs < f64ValRat ivMaxFinP := by
    rw [r_abs_nn Rat.le_refl]
    exact rat_lt_of_le_of_lt (Rat.le_of_lt (pow2Z_pos 900)) pow2Z_900_lt_maxFinP
  have hfin : f64IsFinite (f64Div 0#64 aJ) = true := f64IsFinite_of_nearestOrOverflow_lt hno hlt
  have hnear := fdiv_isNearestF64 f64IsFinite_zero haF haNe hfin
  rw [hval0] at hnear
  have h0 := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, Rat.sub_self, r_abs_nn Rat.le_refl,
    Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at h0
  exact ⟨hfin, r_abs_zero_eq (Rat.le_antisymm h0 (rat_abs_nonneg _))⟩

private theorem regime_extra_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    (n : Rat) * ratSq R.M_X ≤ pow2Z 420 ∧
    R.c_max ≤ pow2Z 421 ∧
    R.δ_col ≤ pow2Z 389 ∧
    R.M_g ≤ pow2Z 642 ∧
    R.δ_dot + R.δ_drift + R.δ_diag ≤ pow2Z 615 ∧
    R.δ_c ≤ pow2Z 617 ∧
    R.M_g + R.δ_c ≤ pow2Z 643 := by
  have ⟨_, hnM, _, _⟩ := R.hDims
  have ⟨hMXb, _, hMβb, _, hMρb, _, _⟩ := R.hNoOverflow
  have ⟨hMr421, hδrMax393, hMrHat422, _, _, _, _, _⟩ := regime_pow2_bounds R
  have hn20 : (n : Rat) ≤ pow2Z 20 := bwenMaxDim_le_pow2Z20 hnM
  have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 :=
    pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)) hn20 hn20 (c := 40) rfl
  have hMX2 : ratSq R.M_X ≤ pow2Z 400 := pow2Z_mul_le R.hMX R.hMX hMXb hMXb (c := 400) rfl
  have hnMX2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 :=
    pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X) hn20 hMX2 (c := 420) rfl
  have hcmax : R.c_max ≤ pow2Z 421 :=
    pow2Z_sum_le hnMX2 hMρb (k := 420) (c := 421) (by decide) (by decide) rfl
  have hEtaN : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have hm := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      hn20 eta64_le_pow2Z (c := -1055) rfl
    have h2 := pow2Z_two_mul_le hm (c := -1054) rfl; rwa [← Rat.mul_assoc] at h2
  have h1u : 1 + u64 ≤ pow2Z 1 := by
    rw [show (1 : Int) = 0 + 1 from rfl, pow2Z_add_one, pow2Z_zero, r_two_mul 1]
    exact r_al (r_tr u64_le_half r_half_le_one)
  have h1uNN : 0 ≤ 1 + u64 := Rat.add_nonneg (by decide) (Rat.le_of_lt u64_pos)
  have hδcol : R.δ_col ≤ pow2Z 389 := by
    unfold BwenBoxRegime.δ_col
    have ha := pow2Z_mul_le (r_mn r_nn r_nn) (Rat.le_of_lt u64_pos) hn2 u64_le_pow2Z (c := -13) rfl
    have hb := pow2Z_mul_le (r_mn (r_mn r_nn r_nn) (Rat.le_of_lt u64_pos)) (ratSq_nonneg R.M_X)
      ha hMX2 (c := 387) rfl
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X ≤ pow2Z 388 := by
      have hm := pow2Z_two_mul_le hb (c := 388) rfl
      rwa [show 2 * ((n : Rat) * (n : Rat) * u64 * ratSq R.M_X) =
        2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X by ac_rfl] at hm
    exact pow2Z_sum_le h1 hEtaN (k := 388) (c := 389) (by decide) (by decide) rfl
  have hMg : R.M_g ≤ pow2Z 642 := by
    unfold BwenBoxRegime.M_g
    have h1 := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X))
      R.hMβ hnMX2 hMβb (c := 620) rfl
    have h2a := pow2Z_mul_le (Rat.natCast_nonneg (a := n)) R.hMX hn20 hMXb (c := 220) rfl
    have h2 := pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
      R.M_r_nonneg h2a hMr421 (c := 641) rfl
    exact pow2Z_sum_le h1 h2 (k := 641) (c := 642) (by decide) (by decide) rfl
  have hδdot : R.δ_dot ≤ pow2Z 611 := by
    unfold BwenBoxRegime.δ_dot
    have ha := pow2Z_mul_le (r_mn r_nn r_nn) (Rat.le_of_lt u64_pos) hn2 u64_le_pow2Z (c := -13) rfl
    have hb := pow2Z_mul_le (r_mn (r_mn r_nn r_nn) (Rat.le_of_lt u64_pos)) R.hMX ha hMXb
      (c := 187) rfl
    have hc := pow2Z_mul_le (r_mn (r_mn (r_mn r_nn r_nn) (Rat.le_of_lt u64_pos)) R.hMX)
      R.M_rHat_nonneg hb hMrHat422 (c := 609) rfl
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 610 := by
      have hm := pow2Z_two_mul_le hc (c := 610) rfl
      rwa [show 2 * ((n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat) =
        2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat by ac_rfl] at hm
    exact pow2Z_sum_le h1 hEtaN (k := 610) (c := 611) (by decide) (by decide) rfl
  have hδdr : R.δ_drift ≤ pow2Z 613 := by
    unfold BwenBoxRegime.δ_drift
    exact pow2Z_mul_le (r_mn r_nn R.hMX) R.δ_rMax_nonneg
      (pow2Z_mul_le r_nn R.hMX hn20 hMXb (c := 220) rfl) hδrMax393 (c := 613) rfl
  have hδdg : R.δ_diag ≤ pow2Z 591 := by
    unfold BwenBoxRegime.δ_diag
    have ha := pow2Z_mul_le h1uNN R.δ_col_nonneg h1u hδcol (c := 390) rfl
    have h1 := pow2Z_mul_le (r_mn h1uNN R.δ_col_nonneg) R.hMβ ha hMβb (c := 590) rfl
    have h2a := pow2Z_mul_le (Rat.le_of_lt u64_pos) (r_mn r_nn (ratSq_nonneg R.M_X))
      u64_le_pow2Z hnMX2 (c := 367) rfl
    have h2 : u64 * (n : Rat) * ratSq R.M_X * R.M_β ≤ pow2Z 567 := by
      have h2b := pow2Z_mul_le (r_mn (Rat.le_of_lt u64_pos) (r_mn r_nn (ratSq_nonneg R.M_X)))
        R.hMβ h2a hMβb (c := 567) rfl
      rwa [show u64 * ((n : Rat) * ratSq R.M_X) * R.M_β =
        u64 * (n : Rat) * ratSq R.M_X * R.M_β by ac_rfl] at h2b
    have h23 := pow2Z_sum_le h2 eta64_le_pow2Z (k := 567) (c := 568) (by decide) (by decide) rfl
    have htot := pow2Z_sum_le h1 h23 (k := 590) (c := 591) (by decide) (by decide) rfl
    rwa [← Rat.add_assoc] at htot
  have hδsum : R.δ_dot + R.δ_drift + R.δ_diag ≤ pow2Z 615 :=
    pow2Z_sum_le (pow2Z_sum_le hδdot hδdr (k := 613) (c := 614) (by decide) (by decide) rfl)
      hδdg (k := 614) (c := 615) (by decide) (by decide) rfl
  have hδc : R.δ_c ≤ pow2Z 617 := by
    unfold BwenBoxRegime.δ_c
    have hnn : 0 ≤ R.δ_dot + R.δ_drift + R.δ_diag := Rat.add_nonneg (Rat.add_nonneg
      (Rat.add_nonneg (r_mn (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos))
        R.hMX) R.M_rHat_nonneg) (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos)))
      (r_mn (r_mn r_nn R.hMX) R.δ_rMax_nonneg))
      (Rat.add_nonneg (Rat.add_nonneg (r_mn (r_mn h1uNN R.δ_col_nonneg) R.hMβ)
        (r_mn (r_mn (r_mn (Rat.le_of_lt u64_pos) r_nn) (ratSq_nonneg R.M_X)) R.hMβ))
        (Rat.le_of_lt eta64_pos))
    have h1 := pow2Z_mul_le h1uNN hnn h1u hδsum (c := 616) rfl
    have h2 := pow2Z_mul_le (Rat.le_of_lt u64_pos) R.M_g_nonneg u64_le_pow2Z hMg (c := 589) rfl
    exact pow2Z_sum_le h1 h2 (k := 616) (c := 617) (by decide) (by decide) rfl
  have hMgδc : R.M_g + R.δ_c ≤ pow2Z 643 :=
    pow2Z_sum_le hMg hδc (k := 642) (c := 643) (by decide) (by decide) rfl
  exact ⟨hnMX2, hcmax, hδcol, hMg, hδsum, hδc, hMgδc⟩

private theorem regime_aJ_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {cn2Ws : List (BitVec 64)} {rhoJ : BitVec 64} (j : Fin p)
    (hcn2 : ColNorm2Ok B cn2Ws)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = B.rho j) :
    let cn2J := cn2Ws.getD j.val 0#64
    let aJ := f64Add cn2J rhoJ
    B.colSq j ≤ (n : Rat) * ratSq R.M_X ∧
    (f64ValRat cn2J - B.colSq j).abs ≤ R.δ_col ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d cn2J) (unpackFloat .d rhoJ)).isNaN = false ∧
    f64IsFinite aJ = true ∧
    R.aMin ≤ f64ValRat aJ ∧
    R.cMin / 4 ≤ f64ValRat aJ ∧
    0 < f64ValRat aJ ∧
    (f64ValRat aJ - B.curv j).abs ≤ R.δ_a := by
  intro cn2J aJ
  have ⟨hcn2F, hcn2NN, hcn2Err0⟩ := hcn2.2 j
  have ⟨_, hcmax421, hδcol389, _, _, _, _⟩ := regime_extra_pow2_bounds R
  have hδcolHalf := R.hNoOverflow.2.2.2.2.2.2
  have hcolSq_le : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_nn R.hMX]; exact R.hX i j
  have hcn2Err : (f64ValRat cn2J - B.colSq j).abs ≤ R.δ_col := by
    unfold BwenBoxRegime.δ_col
    have hm := Rat.mul_le_mul_of_nonneg_left hcolSq_le
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_X) =
      2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X by ac_rfl] at hm
    exact r_tr hcn2Err0 (r_ar hm)
  have hcurv_le : B.curv j ≤ R.c_max := by
    unfold BwenProblem.curv BwenBoxRegime.c_max; exact r_add_le hcolSq_le (R.hrhoHi j)
  have hcn2_le : f64ValRat cn2J ≤ B.colSq j + R.δ_col := r_le_of_abs_le hcn2Err
  have haSum_nn : 0 ≤ f64ValRat cn2J + f64ValRat rhoJ := by
    rw [hrhoV]; exact Rat.add_nonneg hcn2NN (B.hrho j)
  have haSum_le : f64ValRat cn2J + f64ValRat rhoJ ≤ R.c_max + R.δ_col := by
    rw [hrhoV]; unfold BwenProblem.curv at hcurv_le
    have h1 := r_ar (c := B.rho j) hcn2_le
    rw [show B.colSq j + R.δ_col + B.rho j = (B.colSq j + B.rho j) + R.δ_col by ac_rfl] at h1
    exact r_tr h1 (r_ar hcurv_le)
  have ⟨haNotNan, haNO⟩ := fadd_nearestOrOverflow hcn2F hrhoF
  have haFin : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haNO ?_
    rw [r_abs_nn haSum_nn]
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans haSum_le
        (pow2Z_sum_le hcmax421 hδcol389 (k := 421) (c := 422) (by decide) (by decide) rfl))
      (by decide)
  have haRelErr := fadd_exact_subnormal_relErr hcn2F hrhoF haFin
  rw [r_abs_nn haSum_nn] at haRelErr
  have haErr : (f64ValRat aJ - B.curv j).abs ≤ R.δ_a := by
    have htri : (f64ValRat aJ - B.curv j).abs ≤
        (f64ValRat aJ - (f64ValRat cn2J + f64ValRat rhoJ)).abs +
        (f64ValRat cn2J - B.colSq j).abs := by
      have h := r_abs_tri (a := f64ValRat aJ) (b := f64ValRat cn2J + f64ValRat rhoJ) (c := B.curv j)
      have heq : f64ValRat cn2J + f64ValRat rhoJ - B.curv j = f64ValRat cn2J - B.colSq j := by
        rw [hrhoV]; unfold BwenProblem.curv
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg,
          show f64ValRat cn2J + B.rho j + (-B.colSq j + -B.rho j) =
            f64ValRat cn2J + -B.colSq j + (B.rho j + -B.rho j) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      rwa [heq] at h
    have hm := Rat.mul_le_mul_of_nonneg_left haSum_le (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_a
    have htot := r_tr htri (r_add_le (r_tr haRelErr hm) hcn2Err)
    rwa [Rat.mul_add, show u64 * R.c_max + u64 * R.δ_col + R.δ_col =
      (1 + u64) * R.δ_col + u64 * R.c_max by rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at htot
  have haLowerHalf : (1 / 2) * (f64ValRat cn2J + f64ValRat rhoJ) ≤ f64ValRat aJ := by
    have hge := r_ge_of_abs_le haRelErr
    have hm := Rat.mul_le_mul_of_nonneg_right u64_le_half haSum_nn
    have h1 : (1 / 2) * (f64ValRat cn2J + f64ValRat rhoJ) =
        (f64ValRat cn2J + f64ValRat rhoJ) - (1 / 2) * (f64ValRat cn2J + f64ValRat rhoJ) := by
      conv => lhs; rw [← r_one_sub_half]
      rw [r_sub_mul, Rat.one_mul]
    rw [h1]; exact r_tr (r_sub_le Rat.le_refl hm) hge
  have haGeCMin4 : R.cMin / 4 ≤ f64ValRat aJ := by
    have hcurvLo := R.hcurvLo j
    have hge_cn2 := r_ge_of_abs_le hcn2Err
    have hge : R.cMin / 2 ≤ f64ValRat cn2J + f64ValRat rhoJ := by
      rw [hrhoV]; unfold BwenProblem.curv at hcurvLo
      have h1 := r_ar (c := B.rho j) hge_cn2
      rw [show B.colSq j - R.δ_col + B.rho j = (B.colSq j + B.rho j) - R.δ_col by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at h1
      have h2 := r_tr (r_sub_le hcurvLo hδcolHalf) h1
      have hhalf : R.cMin - R.cMin / 2 = R.cMin / 2 := by
        rw [← r_half_mul, show R.cMin - (1 / 2) * R.cMin = (1 - 1 / 2) * R.cMin by
          rw [r_sub_mul, Rat.one_mul], r_one_sub_half]
      rwa [hhalf] at h2
    have h4 : (1 / 2) * (R.cMin / 2) = R.cMin / 4 := r_div2_div2 R.cMin
    exact r_tr (h4 ▸ Rat.mul_le_mul_of_nonneg_left hge (Rat.le_of_lt r_half_pos)) haLowerHalf
  have haGeAMin : R.aMin ≤ f64ValRat aJ := by
    unfold BwenBoxRegime.aMin; split
    · have hge : R.ρMin ≤ f64ValRat cn2J + f64ValRat rhoJ := by
        rw [hrhoV]; exact r_tr (R.hrhoLo j) (r_le_add_l hcn2NN)
      have hm := Rat.mul_le_mul_of_nonneg_left hge (Rat.le_of_lt r_half_pos)
      rw [r_half_mul] at hm; exact r_tr hm haLowerHalf
    · exact haGeCMin4
  exact ⟨hcolSq_le, hcn2Err, haNotNan, haFin, haGeAMin, haGeCMin4,
    rat_lt_of_lt_of_le R.aMin_pos haGeAMin, haErr⟩

private theorem regime_cJ_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {cn2Ws betaWs rWs : List (BitVec 64)} {dotJ : BitVec 64} (j : Fin p)
    (hcn2 : ColNorm2Ok B cn2Ws)
    (hcolSq_le : B.colSq j ≤ (n : Rat) * ratSq R.M_X)
    (hcn2Err : (f64ValRat (cn2Ws.getD j.val 0#64) - B.colSq j).abs ≤ R.δ_col)
    (hβFin : ∀ k : Fin p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hβBox : B.BoxFeas (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hrDrift : ∀ i : Fin n,
      (f64ValRat (rWs.getD i.val 0#64) -
        B.res (fun k => f64ValRat (betaWs.getD k.val 0#64)) i).abs ≤ ccdDriftBound R j.val)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (n : Rat) * u64 * finSum (fun i : Fin n =>
          (B.X i j * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (n : Rat) * eta64) :
    let β : RVec p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    let cn2J := cn2Ws.getD j.val 0#64
    let oldB := betaWs.getD j.val 0#64
    let lj2b := f64Mul cn2J oldB
    let cJ := f64Add dotJ lj2b
    let gEx := B.colSq j * β j + B.corr β j
    gEx.abs ≤ R.M_g ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d cn2J) (unpackFloat .d oldB)).isNaN = false ∧
    f64IsFinite lj2b = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
    f64IsFinite cJ = true ∧
    (f64ValRat cJ - gEx).abs ≤ R.δ_c ∧
    (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
  intro β cn2J oldB lj2b cJ gEx
  have ⟨hcn2F, hcn2NN, _⟩ := hcn2.2 j
  have holdBF := hβFin j
  have holdBAbs : (f64ValRat oldB).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have ⟨hnMX2, _, hδcol389, hMg642, hδsum615, _, _⟩ := regime_extra_pow2_bounds R
  have hMβb := R.hNoOverflow.2.2.1
  have hcolSq_nn : 0 ≤ B.colSq j := normSq_nonneg _
  have ⟨hljNotNan, hljNO⟩ := fmul_nearestOrOverflow hcn2F holdBF
  have hcn2_le : f64ValRat cn2J ≤ B.colSq j + R.δ_col := r_le_of_abs_le hcn2Err
  have hcn2_abs_le : (f64ValRat cn2J).abs ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    rw [r_abs_nn hcn2NN]; exact r_tr hcn2_le (r_ar hcolSq_le)
  have hljProdAbs : (f64ValRat cn2J * f64ValRat oldB).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcn2_abs_le holdBAbs
  have hljFin : f64IsFinite lj2b = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hljNO ?_
    have h1 := pow2Z_sum_le hnMX2 hδcol389 (k := 420) (c := 421) (by decide) (by decide) rfl
    have hnn : 0 ≤ (n : Rat) * ratSq R.M_X + R.δ_col :=
      Rat.add_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X))
        R.δ_col_nonneg
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hljProdAbs (pow2Z_mul_le hnn R.hMβ h1 hMβb (c := 621) rfl)) (by decide)
  have hljMix := fmul_mixedRnErr hcn2F holdBF hljFin
  unfold MixedRnErr at hljMix
  have hljErr : (f64ValRat lj2b - B.colSq j * β j).abs ≤ R.δ_diag := by
    have hdiff2 : (f64ValRat cn2J * f64ValRat oldB - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      have heq : f64ValRat cn2J * f64ValRat oldB - B.colSq j * β j =
          (f64ValRat cn2J - B.colSq j) * f64ValRat oldB := by
        dsimp only [β, oldB]; rw [r_sub_mul]
      rw [heq, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcn2Err holdBAbs
    have hm := Rat.mul_le_mul_of_nonneg_left hljProdAbs (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_diag
    have htot := r_tr r_abs_tri (r_add_le (r_tr hljMix (r_ar hm)) hdiff2)
    rwa [Rat.add_mul, Rat.mul_add u64, show
      (u64 * ((n : Rat) * ratSq R.M_X * R.M_β) + u64 * (R.δ_col * R.M_β) + eta64) +
        R.δ_col * R.M_β =
      (1 + u64) * R.δ_col * R.M_β + u64 * (n : Rat) * ratSq R.M_X * R.M_β + eta64 by
        rw [Rat.add_mul 1, Rat.one_mul, Rat.add_mul R.δ_col]; ac_rfl] at htot
  have hδjLe : ccdDriftBound R j.val ≤ R.δ_rMax := ccdDriftBound_le_δ_rMax R (Nat.le_of_lt j.isLt)
  have hdotAbs := (regime_dot_precond_corr R hβBox hδjLe hrDrift j).1
  have hdot1 : (f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
      R.δ_dot := by
    unfold BwenBoxRegime.δ_dot
    have hm := Rat.mul_le_mul_of_nonneg_left hdotAbs
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * R.M_rHat) =
      2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat by ac_rfl] at hm
    exact r_tr hdotErr (r_ar hm)
  have hdriftErr : (dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)) - B.corr β j).abs ≤
      R.δ_drift := by
    unfold BwenProblem.corr dot BwenProblem.col
    rw [← finSum_sub]
    have hc : finSum (fun i : Fin n =>
        B.X i j * f64ValRat (rWs.getD i.val 0#64) - B.X i j * B.res β i) =
        finSum (fun i : Fin n => B.X i j * (f64ValRat (rWs.getD i.val 0#64) - B.res β i)) :=
      finSum_congr fun i => (r_mul_sub ..).symm
    rw [hc]; refine Rat.le_trans (finSum_abs_le_l1 _) ?_
    unfold BwenBoxRegime.δ_drift; rw [Rat.mul_assoc, ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
      (Rat.le_trans (hrDrift i) hδjLe)
  have hdotTotal : (f64ValRat dotJ - B.corr β j).abs ≤ R.δ_dot + R.δ_drift :=
    r_tr r_abs_tri (r_add_le hdot1 hdriftErr)
  have hgExAbs : gEx.abs ≤ R.M_g := by
    dsimp only [gEx]; unfold BwenBoxRegime.M_g
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      rw [rat_abs_mul, r_abs_nn hcolSq_nn]
      exact rat_mul_le_mul hcolSq_nn (rat_abs_nonneg _) hcolSq_le holdBAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col
      refine Rat.le_trans (finSum_abs_le_l1 _) ?_
      rw [Rat.mul_assoc, ← finSum_const (n := n)]
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (regime_res_abs_le R hβBox i).2
    exact r_tr (rat_abs_add_le ..) (r_add_le h1 h2)
  have hcSumErr : (f64ValRat dotJ + f64ValRat lj2b - gEx).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    have heq : (f64ValRat dotJ - B.corr β j) + (f64ValRat lj2b - B.colSq j * β j) =
        f64ValRat dotJ + f64ValRat lj2b - gEx := by
      dsimp only [gEx]; rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
      ac_rfl
    have htri := rat_abs_add_le (f64ValRat dotJ - B.corr β j) (f64ValRat lj2b - B.colSq j * β j)
    rw [heq] at htri; exact r_tr htri (r_add_le hdotTotal hljErr)
  have hcSumAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤
      R.M_g + (R.δ_dot + R.δ_drift + R.δ_diag) := by
    rw [Rat.add_comm R.M_g]
    exact r_tr (r_abs_le_of_diff (b := gEx)) (r_add_le hcSumErr hgExAbs)
  have ⟨hcNotNan, hcNO⟩ := fadd_nearestOrOverflow hdotF hljFin
  have hcFin : f64IsFinite cJ = true :=
    f64IsFinite_of_nearestOrOverflow_lt hcNO (pow2Z_le_lt_maxFinP
      (Rat.le_trans hcSumAbs
        (pow2Z_sum_le hMg642 hδsum615 (k := 642) (c := 643) (by decide) (by decide) rfl))
      (by decide))
  have hcRelErr := fadd_exact_subnormal_relErr hdotF hljFin hcFin
  have hcErr : (f64ValRat cJ - gEx).abs ≤ R.δ_c := by
    have hm := Rat.mul_le_mul_of_nonneg_left hcSumAbs (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_c
    have htot := r_tr r_abs_tri (r_add_le (r_tr hcRelErr hm) hcSumErr)
    rwa [Rat.mul_add u64, show u64 * R.M_g + u64 * (R.δ_dot + R.δ_drift + R.δ_diag) +
        (R.δ_dot + R.δ_drift + R.δ_diag) =
        (1 + u64) * (R.δ_dot + R.δ_drift + R.δ_diag) + u64 * R.M_g by
      rw [Rat.add_mul 1, Rat.one_mul]; ac_rfl] at htot
  have hcAbsLe : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
    rw [Rat.add_comm]; exact r_tr r_abs_le_of_diff (r_add_le hcErr hgExAbs)
  exact ⟨hgExAbs, hljNotNan, hljFin, hcNotNan, hcFin, hcErr, hcAbsLe⟩

private theorem regime_prox_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {cJ aJ lpJ lnJ loJ hiJ : BitVec 64} (j : Fin p)
    (hcFin : f64IsFinite cJ = true) (haFin : f64IsFinite aJ = true)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = B.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = B.lamNeg j)
    (hloF : f64IsFinite loJ = true) (hloV : f64ValRat loJ = B.lo j)
    (hhiF : f64IsFinite hiJ = true) (hhiV : f64ValRat hiJ = B.hi j)
    (hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g)
    (hcErr : (f64ValRat cJ - (B.colSq j * β j + B.corr β j)).abs ≤ R.δ_c)
    (hcAbsLe : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c)
    (haGeAMin : R.aMin ≤ f64ValRat aJ) (haGeCMin4 : R.cMin / 4 ≤ f64ValRat aJ)
    (haPos : 0 < f64ValRat aJ) (haErr : (f64ValRat aJ - B.curv j).abs ≤ R.δ_a) :
    let newB := vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ
    ((f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true) ∧
     (f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true)) ∧
    (f64IsFinite newB = true ∧
      B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j ∧
      (f64ValRat newB - B.coordTarget β j).abs ≤ R.ε_coord) := by
  intro newB
  have hMgδc643 := (regime_extra_pow2_bounds R).2.2.2.2.2.2
  have hcMin200 := R.hNoOverflow.2.2.2.2.2.1
  have haGe202 : pow2Z (-202) ≤ f64ValRat aJ := by
    have h202 : pow2Z (-202) = pow2Z (-200) / 4 := by
      have h1 : pow2Z (-200) = 2 * pow2Z (-201) := by rw [← pow2Z_add_one]; rfl
      have h2 : pow2Z (-201) = 2 * pow2Z (-202) := by rw [← pow2Z_add_one]; rfl
      have hm : pow2Z (-202) * 4 = pow2Z (-200) := by
        rw [h1, h2, show (4 : Rat) = 2 * 2 by
          change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]]
        ac_rfl
      exact (Rat.mul_div_cancel (by decide : (4 : Rat) ≠ 0)).symm.trans (congrArg (· / 4) hm)
    rw [h202]
    exact r_tr (rat_div_le_div_of_nonneg_right hcMin200 (by decide)) haGeCMin4
  have hdivNoOvf : ∀ numFl : BitVec 64, f64IsFinite numFl = true →
      (f64ValRat numFl).abs ≤ pow2Z 644 →
      (UnpackedFloat.div .binary64 (unpackFloat .d numFl) (unpackFloat .d aJ)).isNaN = false ∧
      f64IsFinite (f64Div numFl aJ) = true := by
    intro numFl hnf hnab
    have ⟨hdNotNan, hdNO⟩ := fdiv_nearestOrOverflow hnf haFin (Rat.ne_of_gt haPos)
    refine ⟨hdNotNan, f64IsFinite_of_nearestOrOverflow_lt hdNO ?_⟩
    rw [r_abs_div_pos haPos]
    have hqLe : (f64ValRat numFl).abs / f64ValRat aJ ≤ pow2Z 846 := by
      rw [rat_div_le_iff haPos]
      have h1 := Rat.mul_le_mul_of_nonneg_left haGe202 (Rat.le_of_lt (pow2Z_pos 846))
      rw [← pow2Z_add, show (846 : Int) + -202 = 644 from rfl] at h1
      exact Rat.le_trans hnab h1
    exact pow2Z_le_lt_maxFinP hqLe (by decide)
  have hhalf_le_1 : (1 / 2 : Rat) * pow2Z 643 ≤ pow2Z 643 := by
    have hm := Rat.mul_le_mul_of_nonneg_right r_half_le_one (Rat.le_of_lt (pow2Z_pos 643))
    rwa [Rat.one_mul] at hm
  have hBrPos : f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true := by
    intro hgt
    have ⟨hsNotNan, hsNO⟩ := fsub_nearestOrOverflow hcFin hlpF
    have hdiffAbs : (f64ValRat cJ - f64ValRat lpJ).abs ≤ pow2Z 643 := by
      have hlpNN : 0 ≤ f64ValRat lpJ := hlpV ▸ (R.hlamNN j).1
      have hcNN : 0 ≤ f64ValRat cJ := r_tr hlpNN (Rat.le_of_lt hgt)
      have hle : (f64ValRat cJ - f64ValRat lpJ).abs ≤ (f64ValRat cJ).abs := by
        rw [r_abs_nn (r_sub_nn (Rat.le_of_lt hgt)), r_abs_nn hcNN]
        have h := r_sub_le (Rat.le_refl (a := f64ValRat cJ)) hlpNN
        rwa [Rat.sub_eq_add_neg (f64ValRat cJ) 0, Rat.neg_zero, Rat.add_zero] at h
      exact Rat.le_trans hle (Rat.le_trans hcAbsLe hMgδc643)
    have hsFin : f64IsFinite (f64Sub cJ lpJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hsNO (pow2Z_le_lt_maxFinP hdiffAbs (by decide))
    have hsRel := fsub_exact_subnormal_relErr hcFin hlpF hsFin
    have hsAbs : (f64ValRat (f64Sub cJ lpJ)).abs ≤ pow2Z 644 := by
      have h1 : (f64ValRat (f64Sub cJ lpJ) - (f64ValRat cJ - f64ValRat lpJ)).abs ≤ pow2Z 643 :=
        r_tr hsRel (r_tr (rat_mul_le_mul (Rat.le_of_lt u64_pos) (rat_abs_nonneg _)
          u64_le_half hdiffAbs) hhalf_le_1)
      exact r_tr r_abs_le_of_diff (r_tr (r_add_le h1 hdiffAbs)
        (pow2Z_sum_le Rat.le_refl Rat.le_refl (k := 643) (c := 644) (by decide) (by decide) rfl))
    have ⟨hdNotNan, hdFin⟩ := hdivNoOvf (f64Sub cJ lpJ) hsFin hsAbs
    exact ⟨hsNotNan, hsFin, hdNotNan, hdFin⟩
  have hBrNeg : f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true := by
    intro hlt
    have ⟨hsNotNan, hsNO⟩ := fadd_nearestOrOverflow hcFin hlnF
    have hsumAbs : (f64ValRat cJ + f64ValRat lnJ).abs ≤ pow2Z 643 := by
      have hlnNN : 0 ≤ f64ValRat lnJ := hlnV ▸ (R.hlamNN j).2
      have hsumNP : f64ValRat cJ + f64ValRat lnJ ≤ 0 := by
        have h := r_ar (c := f64ValRat lnJ) (Rat.le_of_lt hlt); rwa [Rat.neg_add_cancel] at h
      have hcNP : f64ValRat cJ ≤ 0 :=
        r_tr (Rat.le_of_lt hlt) (by have h := Rat.neg_le_neg hlnNN; rwa [Rat.neg_zero] at h)
      have hle : (f64ValRat cJ + f64ValRat lnJ).abs ≤ (f64ValRat cJ).abs := by
        rw [r_abs_np hsumNP, r_abs_np hcNP]
        exact Rat.neg_le_neg (r_le_add_r hlnNN)
      exact Rat.le_trans hle (Rat.le_trans hcAbsLe hMgδc643)
    have hsFin : f64IsFinite (f64Add cJ lnJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hsNO (pow2Z_le_lt_maxFinP hsumAbs (by decide))
    have hsRel := fadd_exact_subnormal_relErr hcFin hlnF hsFin
    have hsAbs : (f64ValRat (f64Add cJ lnJ)).abs ≤ pow2Z 644 := by
      have h1 : (f64ValRat (f64Add cJ lnJ) - (f64ValRat cJ + f64ValRat lnJ)).abs ≤ pow2Z 643 :=
        r_tr hsRel (r_tr (rat_mul_le_mul (Rat.le_of_lt u64_pos) (rat_abs_nonneg _)
          u64_le_half hsumAbs) hhalf_le_1)
      exact r_tr r_abs_le_of_diff (r_tr (r_add_le h1 hsumAbs)
        (pow2Z_sum_le Rat.le_refl Rat.le_refl (k := 643) (c := 644) (by decide) (by decide) rfl))
    have ⟨hdNotNan, hdFin⟩ := hdivNoOvf (f64Add cJ lnJ) hsFin hsAbs
    exact ⟨hsNotNan, hsFin, hdNotNan, hdFin⟩
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haFin).mpr haPos
  have hnegLnF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
    rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
  have hnegLnV : f64ValRat (lnJ ^^^ ivSignMask) = -f64ValRat lnJ := by
    rw [ivSignMask, f64ValRat_neg]
  have hnewStep : f64IsFinite newB = true ∧
      ∃ numFl quotFl : BitVec 64,
        f64IsFinite numFl = true ∧
        (f64ValRat numFl - ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat cJ)).abs ≤
          u64 * (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat cJ)).abs ∧
        f64IsFinite quotFl = true ∧
        quotFl = f64Div numFl aJ ∧
        f64ValRat newB = ratClamp (f64ValRat loJ) (f64ValRat hiJ) (f64ValRat quotFl) := by
    dsimp only [newB]; unfold vsolvScalarProxStep
    simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : fcmpLeaf .gt .d cJ lpJ = true
    · have hgt : f64ValRat lpJ < f64ValRat cJ := (fcmpLeaf_eq_rat_gt hcFin hlpF).mp h1
      have ⟨_, hsFin, _, hdFin⟩ := hBrPos hgt
      have ⟨hcf, hcv⟩ := ivClamp_finite_eq_ratClamp hdFin hloF hhiF
      rw [ite_eq_left h1]
      refine ⟨hcf, f64Sub cJ lpJ, f64Div (f64Sub cJ lpJ) aJ, hsFin, ?_, hdFin, rfl, hcv⟩
      unfold ratSoftAsym; rw [ite_eq_left hgt]
      exact fsub_exact_subnormal_relErr hcFin hlpF hsFin
    · have hngt : ¬(f64ValRat lpJ < f64ValRat cJ) :=
        fun h => h1 ((fcmpLeaf_eq_rat_gt hcFin hlpF).mpr h)
      rw [ite_eq_right h1]
      by_cases h2 : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
      · have hlt : f64ValRat cJ < -f64ValRat lnJ := by
          have := (fcmpLeaf_eq_rat_lt hcFin hnegLnF).mp h2; rwa [hnegLnV] at this
        have ⟨_, hsFin, _, hdFin⟩ := hBrNeg hlt
        have ⟨hcf, hcv⟩ := ivClamp_finite_eq_ratClamp hdFin hloF hhiF
        rw [ite_eq_left h2]
        refine ⟨hcf, f64Add cJ lnJ, f64Div (f64Add cJ lnJ) aJ, hsFin, ?_, hdFin, rfl, hcv⟩
        unfold ratSoftAsym; rw [ite_eq_right hngt, ite_eq_left hlt]
        exact fadd_exact_subnormal_relErr hcFin hlnF hsFin
      · have hnlt : ¬(f64ValRat cJ < -f64ValRat lnJ) := fun h =>
          h2 ((fcmpLeaf_eq_rat_lt hcFin hnegLnF).mpr (by rwa [hnegLnV]))
        have ⟨hcf, hcv⟩ := ivClamp_finite_eq_ratClamp f64IsFinite_zero hloF hhiF
        have ⟨h0divF, h0divV⟩ := fdiv_zero_left_props haFin (Rat.ne_of_gt haPos)
        rw [ite_eq_right h2]
        refine ⟨hcf, 0#64, f64Div 0#64 aJ, f64IsFinite_zero, ?_, h0divF, rfl, ?_⟩
        · unfold ratSoftAsym
          rw [ite_eq_right hngt, ite_eq_right hnlt, f64ValRat_zero, Rat.sub_self,
            r_abs_nn Rat.le_refl, Rat.mul_zero]
          exact Rat.le_refl
        · rw [h0divV, ← f64ValRat_zero]; exact hcv
  obtain ⟨hnewF, numFl, quotFl, hnumF, hnumErr, hquotF, hquotEq, hnewClamp⟩ := hnewStep
  have ⟨hnewBox0, hnewErrRaw⟩ := scalar_prox_step_ieee754_err hcFin haFin hlpF hlnF hloF hhiF
    (by rw [hlpV, hlnV]; exact B.hlam j) (by rw [hloV, hhiV]; exact B.hbox j)
    haPos (B.curv_pos j) hcErr haErr hnumF hnumErr hquotF hquotEq hnewClamp
  have hnewBox : B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j := by
    rwa [hloV, hhiV] at hnewBox0
  have hnewErr : (f64ValRat newB - B.coordTarget β j).abs ≤ R.ε_coord := by
    rw [hloV, hhiV, hlpV, hlnV] at hnewErrRaw
    change (f64ValRat newB - B.coordTarget β j).abs ≤ _ at hnewErrRaw
    let sC := ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat cJ)
    let sEx := ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)
    have hsC_le : sC.abs ≤ R.M_g + R.δ_c :=
      Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hcAbsLe
    have hsEx_le : sEx.abs ≤ R.M_g :=
      Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
    have h2uNN : 0 ≤ (2 + u64) * u64 :=
      Rat.mul_nonneg (Rat.add_nonneg (by decide) (Rat.le_of_lt u64_pos)) (Rat.le_of_lt u64_pos)
    have hinvA := rat_one_div_le_one_div R.aMin_pos haGeAMin
    have hnum1 : (2 + u64) * u64 * sC.abs + R.δ_c ≤ (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c :=
      r_ar (Rat.mul_le_mul_of_nonneg_left hsC_le h2uNN)
    have hnum1NN : 0 ≤ (2 + u64) * u64 * sC.abs + R.δ_c :=
      Rat.add_nonneg (Rat.mul_nonneg h2uNN (rat_abs_nonneg sC)) R.δ_c_nonneg
    have hterm1 : ((2 + u64) * u64 * sC.abs + R.δ_c) / f64ValRat aJ ≤
        ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c) / R.aMin := by
      have hm := rat_mul_le_mul hnum1NN (rat_div_nonneg (by decide) haPos) hnum1 hinvA
      rwa [r_mul_one_div, r_mul_one_div] at hm
    have hdenProd : R.aMin * R.cMin ≤ f64ValRat aJ * B.curv j :=
      rat_mul_le_mul (Rat.le_of_lt R.aMin_pos) (Rat.le_of_lt R.hcMinPos) haGeAMin (R.hcurvLo j)
    have hinvAC := rat_one_div_le_one_div (rat_mul_pos R.aMin_pos R.hcMinPos) hdenProd
    have hnum2 : sEx.abs * R.δ_a ≤ R.M_g * R.δ_a :=
      Rat.mul_le_mul_of_nonneg_right hsEx_le R.δ_a_nonneg
    have hterm2 : sEx.abs * R.δ_a / (f64ValRat aJ * B.curv j) ≤
        R.M_g * R.δ_a / (R.aMin * R.cMin) := by
      have hm := rat_mul_le_mul (Rat.mul_nonneg (rat_abs_nonneg sEx) R.δ_a_nonneg)
        (rat_div_nonneg (by decide) (rat_mul_pos haPos (B.curv_pos j))) hnum2 hinvAC
      rwa [r_mul_one_div, r_mul_one_div] at hm
    have hcomb : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
        R.δ_c / f64ValRat aJ = ((2 + u64) * u64 * sC.abs + R.δ_c) / f64ValRat aJ := by
      have hnum : (1 + u64) * u64 * sC.abs + u64 * sC.abs = (2 + u64) * u64 * sC.abs := by
        rw [show (2 : Rat) + u64 = (1 + u64) + 1 by rw [r_two_eq]; ac_rfl,
          Rat.add_mul (1 + u64) 1, Rat.one_mul, Rat.add_mul ((1 + u64) * u64) u64]
      rw [← r_add_div, ← r_add_div, hnum]
    unfold BwenBoxRegime.ε_coord
    rw [hcomb] at hnewErrRaw
    exact r_tr hnewErrRaw (r_ar (r_add_le hterm1 hterm2))
  exact ⟨⟨hBrPos, hBrNeg⟩, ⟨hnewF, hnewBox.1, hnewBox.2, hnewErr⟩⟩

private theorem regime_res_update_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {betaWs rWs : List (BitVec 64)} {newB : BitVec 64} {xCol : Fin n → BitVec 64} (j : Fin p)
    (hβFin : ∀ k : Fin p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hβBox : B.BoxFeas (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hrFin : ∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true)
    (hrDrift : ∀ i : Fin n,
      (f64ValRat (rWs.getD i.val 0#64) -
        B.res (fun k => f64ValRat (betaWs.getD k.val 0#64)) i).abs ≤ ccdDriftBound R j.val)
    (hxCol : ∀ i : Fin n, f64IsFinite (xCol i) = true ∧ f64ValRat (xCol i) = B.X i j)
    (hnewF : f64IsFinite newB = true)
    (hnewBox : B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j) :
    let β : RVec p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    let oldB := betaWs.getD j.val 0#64
    let diff := f64Sub newB oldB
    let β' := setCoord β j (f64ValRat newB)
    ((UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false ∧
      f64IsFinite diff = true ∧ (f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat oldB)) ∧
    (∀ i : Fin n,
      let rNew := if f64ValRat diff = 0 then rWs.getD i.val 0#64
        else f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)
      f64IsFinite rNew = true ∧
      (f64ValRat rNew - B.res β' i).abs ≤ ccdDriftBound R (j.val + 1)) := by
  intro β oldB diff β'
  have hp1 := R.hDims.2.2.1
  have hMXb := R.hNoOverflow.1
  have hMβb := R.hNoOverflow.2.2.1
  have hMrHat422 := (regime_pow2_bounds R).2.2.1
  have holdBF := hβFin j
  have holdBAbs : (f64ValRat oldB).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hnewBox
  have hnewBAbs : (f64ValRat newB).abs ≤ R.M_β := by
    have h := R.boxFeas_abs_le hβ'Box j
    dsimp only [β'] at h; unfold setCoord at h; simpa using h
  have hdiffExAbs : (f64ValRat newB - f64ValRat oldB).abs ≤ 2 * R.M_β := by
    have htri := rat_abs_add_le (f64ValRat newB) (-f64ValRat oldB)
    rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at htri
    rw [r_two_mul]; exact r_tr htri (r_add_le hnewBAbs holdBAbs)
  have ⟨hdiffNotNan, hdiffNO⟩ := fsub_nearestOrOverflow hnewF holdBF
  have hdiffFin : f64IsFinite diff = true :=
    f64IsFinite_of_nearestOrOverflow_lt hdiffNO
      (pow2Z_le_lt_maxFinP (r_tr hdiffExAbs (pow2Z_two_mul_le hMβb (c := 201) rfl)) (by decide))
  have hdiffZeroIff := fsub_eq_zero_iff_valRat_eq hnewF holdBF hdiffFin
  have hdiffRel := fsub_exact_subnormal_relErr hnewF holdBF hdiffFin
  have hδjLe : ccdDriftBound R j.val ≤ R.δ_rMax := ccdDriftBound_le_δ_rMax R (Nat.le_of_lt j.isLt)
  refine ⟨⟨hdiffNotNan, hdiffFin, hdiffZeroIff⟩, fun i => ?_⟩
  by_cases hdz : f64ValRat diff = 0
  · simp only [hdz, ↓reduceIte]
    have hnewEqOld : f64ValRat newB = β j := hdiffZeroIff.mp hdz
    have hβ'Eq : β' = β := by
      funext k; dsimp only [β']; unfold setCoord
      by_cases hk : k = j
      · subst hk; simp [hnewEqOld]
      · simp [hk]
    rw [hβ'Eq]
    exact ⟨hrFin i, Rat.le_trans (hrDrift i) (ccdDriftBound_mono R (Nat.le_succ j.val))⟩
  · simp only [hdz, ↓reduceIte]
    have hndF : f64IsFinite (diff ^^^ ivSignMask) = true := by
      rw [ivSignMask, f64IsFinite_fneg]; exact hdiffFin
    have hndV : f64ValRat (diff ^^^ ivSignMask) = -f64ValRat diff := by
      rw [ivSignMask, f64ValRat_neg]
    have ⟨hxiF, hxiV⟩ := hxCol i
    have hriF := hrFin i
    have ⟨_, hfmaNO⟩ := ffma_nearestOrOverflow hndF hxiF hriF
    let zExact : Rat := f64ValRat (diff ^^^ ivSignMask) * f64ValRat (xCol i) +
      f64ValRat (rWs.getD i.val 0#64)
    have hdiffAbsLe : (f64ValRat diff).abs ≤ 4 * R.M_β := by
      have hm1 := r_tr hdiffRel (Rat.mul_le_mul_of_nonneg_right u64_le_half (rat_abs_nonneg _))
      have h12 : (1 / 2 : Rat) * (2 * R.M_β) = R.M_β := by
        rw [← Rat.mul_assoc, Rat.mul_comm (1 / 2), r_two_mul_half, Rat.one_mul]
      have h3 : (f64ValRat diff).abs ≤ R.M_β + 2 * R.M_β :=
        r_tr r_abs_le_of_diff (r_add_le
          (r_tr hm1 (h12 ▸ Rat.mul_le_mul_of_nonneg_left hdiffExAbs (Rat.le_of_lt r_half_pos)))
          hdiffExAbs)
      have h4 : R.M_β + 2 * R.M_β ≤ 4 * R.M_β := by
        have h4eq : (4 : Rat) * R.M_β = 2 * R.M_β + 2 * R.M_β := by
          rw [← Rat.add_mul, ← r_two_mul 2]
          change ((4 : Nat) : Rat) * R.M_β = ((2 : Nat) : Rat) * ((2 : Nat) : Rat) * R.M_β
          rw [← Rat.natCast_mul]
        rw [h4eq, Rat.add_comm R.M_β]
        exact r_al (by rw [r_two_mul]; exact r_le_add_r R.hMβ)
      exact r_tr h3 h4
    have hriAbsLe : (f64ValRat (rWs.getD i.val 0#64)).abs ≤ R.M_rHat := by
      unfold BwenBoxRegime.M_rHat; rw [Rat.add_comm]
      exact r_tr (r_abs_le_of_diff (b := B.res β i))
        (r_add_le (r_tr (hrDrift i) hδjLe) (regime_res_abs_le R hβBox i).2)
    have hzFin : f64IsFinite (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) =
        true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hfmaNO ?_
      have htri := rat_abs_add_le (f64ValRat (diff ^^^ ivSignMask) * f64ValRat (xCol i))
        (f64ValRat (rWs.getD i.val 0#64))
      rw [rat_abs_mul, hndV, rat_abs_neg, hxiV] at htri
      have h4Mb : 4 * R.M_β ≤ pow2Z 202 := by
        have h2 := pow2Z_two_mul_le (pow2Z_two_mul_le hMβb (c := 201) rfl) (c := 202) rfl
        have h22 : (2 : Rat) * 2 = 4 := by
          change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
        rwa [← Rat.mul_assoc, h22] at h2
      have hprod : (f64ValRat diff).abs * (B.X i j).abs ≤ pow2Z 402 :=
        pow2Z_mul_le (rat_abs_nonneg _) (rat_abs_nonneg _)
          (Rat.le_trans hdiffAbsLe h4Mb) (Rat.le_trans (R.hX i j) hMXb) (c := 402) rfl
      have hsum := pow2Z_sum_le hprod (Rat.le_trans hriAbsLe hMrHat422) (k := 422) (c := 423)
        (by decide) (by decide) rfl
      rw [hndV, hxiV]
      exact pow2Z_le_lt_maxFinP (Rat.le_trans htri hsum) (by decide)
    refine ⟨hzFin, ?_⟩
    have hfmaMix := ffma_mixedRnErr hndF hxiF hriF hzFin
    unfold MixedRnErr at hfmaMix
    have hresId := B.res_setCoord β j (f64ValRat newB) i
    have hzDiff : (zExact - B.res β' i).abs ≤ ccdDriftBound R j.val + 2 * u64 * R.M_X * R.M_β := by
      have heq : zExact - B.res β' i =
          (f64ValRat (rWs.getD i.val 0#64) - B.res β i) +
          -((f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * B.X i j) := by
        dsimp only [zExact, β', oldB]; rw [hndV, hxiV, hresId]
        dsimp only [β]
        simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_add, Rat.neg_neg, Rat.neg_mul]; ac_rfl
      rw [heq]
      have htri := rat_abs_add_le (f64ValRat (rWs.getD i.val 0#64) - B.res β i)
        (-((f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * B.X i j))
      rw [rat_abs_neg, rat_abs_mul] at htri
      have h1 : (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)).abs ≤ 2 * u64 * R.M_β := by
        have hm := Rat.mul_le_mul_of_nonneg_left hdiffExAbs (Rat.le_of_lt u64_pos)
        rw [show u64 * (2 * R.M_β) = 2 * u64 * R.M_β by ac_rfl] at hm; exact r_tr hdiffRel hm
      have h2 : (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)).abs * (B.X i j).abs ≤
          2 * u64 * R.M_X * R.M_β := by
        have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h1 (R.hX i j)
        rwa [show 2 * u64 * R.M_β * R.M_X = 2 * u64 * R.M_X * R.M_β by ac_rfl] at hm
      exact r_tr htri (r_add_le (hrDrift i) h2)
    have hzAbs : zExact.abs ≤ R.M_r + ccdDriftBound R j.val + 2 * u64 * R.M_X * R.M_β := by
      have h := r_tr r_abs_le_of_diff (r_add_le hzDiff (regime_res_abs_le R hβ'Box i).2)
      rwa [show ccdDriftBound R j.val + 2 * u64 * R.M_X * R.M_β + R.M_r =
        R.M_r + ccdDriftBound R j.val + 2 * u64 * R.M_X * R.M_β by ac_rfl] at h
    have hstepTri :
        (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
          B.res β' i).abs ≤
        (1 + u64) * ccdDriftBound R j.val +
          (u64 * R.M_r + (1 + u64) * (2 * u64 * R.M_X * R.M_β) + eta64) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hzAbs (Rat.le_of_lt u64_pos)
      have htot := r_tr (r_abs_tri (b := zExact)) (r_add_le (r_tr hfmaMix (r_ar hm)) hzDiff)
      rwa [Rat.mul_add u64, Rat.mul_add u64, show
        u64 * R.M_r + u64 * ccdDriftBound R j.val + u64 * (2 * u64 * R.M_X * R.M_β) + eta64 +
          (ccdDriftBound R j.val + 2 * u64 * R.M_X * R.M_β) =
        (1 + u64) * ccdDriftBound R j.val +
          (u64 * R.M_r + (1 + u64) * (2 * u64 * R.M_X * R.M_β) + eta64) by
        rw [Rat.add_mul 1, Rat.one_mul, Rat.add_mul 1, Rat.one_mul]; ac_rfl] at htot
    have hMxMbLe : R.M_X * R.M_β ≤ R.M_r := by
      unfold BwenBoxRegime.M_r
      have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
      have hm := Rat.mul_le_mul_of_nonneg_right hp1R (Rat.mul_nonneg R.hMX R.hMβ)
      rw [Rat.one_mul, ← Rat.mul_assoc] at hm; exact r_tr hm (r_le_add_l R.hMy)
    have hArBd : u64 * R.M_r + (1 + u64) * (2 * u64 * R.M_X * R.M_β) + eta64 ≤
        4 * u64 * R.M_r + eta64 := by
      have h1u : (1 + u64) * 2 ≤ 3 := by
        have h := Rat.mul_le_mul_of_nonneg_right (r_al (c := (1 : Rat)) u64_le_half)
          (by decide : (0 : Rat) ≤ 2)
        have h21 : (2 : Rat) + 1 = 3 := by
          change ((2 : Nat) : Rat) + ((1 : Nat) : Rat) = ((3 : Nat) : Rat); rw [← Rat.natCast_add]
        have h3eq : (1 + 1 / 2 : Rat) * 2 = 3 := by
          rw [Rat.add_mul, Rat.one_mul, Rat.mul_comm (1 / 2), r_two_mul_half, h21]
        rwa [h3eq] at h
      have hm1 := Rat.mul_le_mul_of_nonneg_left hMxMbLe (Rat.le_of_lt u64_pos)
      have hm2 := rat_mul_le_mul
        (Rat.mul_nonneg (Rat.add_nonneg (by decide) (Rat.le_of_lt u64_pos)) (by decide))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg R.hMX R.hMβ)) h1u hm1
      rw [show (1 + u64) * 2 * (u64 * (R.M_X * R.M_β)) =
          (1 + u64) * (2 * u64 * R.M_X * R.M_β) by ac_rfl,
        show 3 * (u64 * R.M_r) = 3 * u64 * R.M_r by ac_rfl] at hm2
      have hadd := r_al (c := u64 * R.M_r) hm2
      have h13 : (1 : Rat) + 3 = 4 := by
        change ((1 : Nat) : Rat) + ((3 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_add]
      have h4eq : u64 * R.M_r + 3 * u64 * R.M_r = 4 * u64 * R.M_r := by
        rw [← Rat.one_mul (u64 * R.M_r), Rat.mul_assoc 3, ← Rat.add_mul, h13, Rat.mul_assoc]
      rw [h4eq] at hadd
      exact r_ar hadd
    have hArNN : 0 ≤ 4 * u64 * R.M_r + eta64 :=
      Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
        R.M_r_nonneg) (Rat.le_of_lt eta64_pos)
    have hpowGe1 : 1 ≤ ratPow (1 + u64) (j.val + 1) := by
      have h := ratPow_mono_of_ge_one (r_le_add_r (Rat.le_of_lt u64_pos)) (Nat.zero_le (j.val + 1))
      rwa [ratPow_zero] at h
    have hArMul := Rat.mul_le_mul_of_nonneg_right hpowGe1 hArNN
    rw [Rat.one_mul] at hArMul
    have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    unfold ccdDriftBound at hstepTri ⊢
    rw [ratPow_succ, hcast, Rat.add_mul (j.val : Rat) 1, Rat.one_mul]
    rw [show (1 + u64) * ratPow (1 + u64) j.val *
        (R.δ_r0 + ((j.val : Rat) * (4 * u64 * R.M_r + eta64) + (4 * u64 * R.M_r + eta64))) =
        (1 + u64) * (ratPow (1 + u64) j.val *
          (R.δ_r0 + (j.val : Rat) * (4 * u64 * R.M_r + eta64))) +
        ratPow (1 + u64) (j.val + 1) * (4 * u64 * R.M_r + eta64) by
      rw [ratPow_succ, ← Rat.add_assoc R.δ_r0, Rat.mul_add]; ac_rfl]
    exact r_tr hstepTri (r_al (r_tr hArBd hArMul))

/-- Master single-coordinate IEEE-754 CCD step discharge for `BwenBoxRegime`:
discharges NO-OVERFLOW (`isNaN = false`, `f64IsFinite = true`), curvature bounds, gradient bounds,
scalar proximal error `≤ R.ε_coord`, exact zero-difference detection, and residual drift propagation
`ccdDriftBound R j → ccdDriftBound R (j + 1)` across BOTH `diff == 0` and `diff != 0` branches! -/
public theorem regime_ccd_coord_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {cn2Ws betaWs rWs : List (BitVec 64)} {rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    {xCol : Fin n → BitVec 64} (j : Fin p)
    (hcn2 : ColNorm2Ok B cn2Ws)
    (hβFin : ∀ k : Fin p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hβBox : B.BoxFeas (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hrFin : ∀ i : Fin n, f64IsFinite (rWs.getD i.val 0#64) = true)
    (hrDrift : ∀ i : Fin n,
      (f64ValRat (rWs.getD i.val 0#64) -
        B.res (fun k => f64ValRat (betaWs.getD k.val 0#64)) i).abs ≤ ccdDriftBound R j.val)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = B.rho j)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = B.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = B.lamNeg j)
    (hloF : f64IsFinite loJ = true) (hloV : f64ValRat loJ = B.lo j)
    (hhiF : f64IsFinite hiJ = true) (hhiV : f64ValRat hiJ = B.hi j)
    (hxCol : ∀ i : Fin n, f64IsFinite (xCol i) = true ∧ f64ValRat (xCol i) = B.X i j)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (B.col j) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (n : Rat) * u64 * finSum (fun i : Fin n =>
          (B.X i j * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (n : Rat) * eta64) :
    let β : RVec p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    let cn2J := cn2Ws.getD j.val 0#64
    let oldB := betaWs.getD j.val 0#64
    let aJ := f64Add cn2J rhoJ
    let lj2b := f64Mul cn2J oldB
    let cJ := f64Add dotJ lj2b
    let newB := vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ
    let diff := f64Sub newB oldB
    let β' := setCoord β j (f64ValRat newB)
    ((UnpackedFloat.add .binary64 (unpackFloat .d cn2J) (unpackFloat .d rhoJ)).isNaN = false ∧
      f64IsFinite aJ = true ∧ R.aMin ≤ f64ValRat aJ ∧ 0 < f64ValRat aJ ∧
      (f64ValRat aJ - B.curv j).abs ≤ R.δ_a) ∧
    ((UnpackedFloat.mul .binary64 (unpackFloat .d cn2J) (unpackFloat .d oldB)).isNaN = false ∧
      f64IsFinite lj2b = true) ∧
    ((UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
      f64IsFinite cJ = true ∧
      (f64ValRat cJ - (B.colSq j * β j + B.corr β j)).abs ≤ R.δ_c) ∧
    ((f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true) ∧
     (f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true)) ∧
    (f64IsFinite newB = true ∧
      B.lo j ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi j ∧
      (f64ValRat newB - B.coordTarget β j).abs ≤ R.ε_coord) ∧
    ((UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false ∧
      f64IsFinite diff = true ∧ (f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat oldB)) ∧
    (∀ i : Fin n,
      let rNew := if f64ValRat diff = 0 then rWs.getD i.val 0#64
        else f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)
      f64IsFinite rNew = true ∧
      (f64ValRat rNew - B.res β' i).abs ≤ ccdDriftBound R (j.val + 1)) := by
  intro β cn2J oldB aJ lj2b cJ newB diff β'
  have hA := regime_aJ_step R j hcn2 hrhoF hrhoV
  have hC := regime_cJ_step R j hcn2 hA.1 hA.2.1 hβFin hβBox hrDrift hdotF hdotErr
  have hP := regime_prox_step R (β := β) (cJ := cJ) (aJ := aJ) j
    hC.2.2.2.2.1 hA.2.2.2.1 hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV
    hC.1 hC.2.2.2.2.2.1 hC.2.2.2.2.2.2
    hA.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2
  have hR := regime_res_update_step R (newB := newB) j hβFin hβBox hrFin hrDrift hxCol
    hP.2.1 ⟨hP.2.2.1, hP.2.2.2.1⟩
  exact ⟨⟨hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2⟩,
    ⟨hC.2.1, hC.2.2.1⟩, ⟨hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1⟩,
    hP.1, hP.2, hR.1, hR.2⟩

/-! ## 5. Full-Cycle Convergence Bridge (`Tier1CycleProgress` from Step List) -/

public theorem approxCycle_boxFeas {n p : Nat} {B : BwenProblem n p}
    (steps : List (ApproxStep p)) {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, st.accepted = true →
      B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord) :
    B.BoxFeas (approxCycle steps β0) := by
  induction steps generalizing β0 with
  | nil => exact hβ0
  | cons st rest ih =>
    apply ih
    · unfold applyApproxStep; split
      · rename_i ha
        exact B.setCoord_boxFeas hβ0 st.coord (hstepBox st List.mem_cons_self ha)
      · exact hβ0
    · intro s hs ha; exact hstepBox s (List.mem_cons_of_mem st hs) ha

private theorem approxCycle_snoc {p : Nat} (steps : List (ApproxStep p)) (st : ApproxStep p)
    (β0 : RVec p) :
    approxCycle (steps ++ [st]) β0 = applyApproxStep (approxCycle steps β0) st := by
  rw [approxCycle_append]; rfl

public theorem approxCycle_snoc_accepted {p : Nat} (steps : List (ApproxStep p)) (j : Fin p)
    (v : Rat) (β0 : RVec p) :
    approxCycle (steps ++ [⟨j, v, true⟩]) β0 = setCoord (approxCycle steps β0) j v := by
  rw [approxCycle_snoc]; rfl

public theorem finRange_take_succ {p j : Nat} (hj : j < p) :
    (List.finRange p).take (j + 1) = (List.finRange p).take j ++ [⟨j, hj⟩] := by
  have hjLen : j < (List.finRange p).length := by simp [hj]
  rw [List.take_succ_eq_append_getElem hjLen]
  simp only [List.getElem_finRange]
  rfl

public theorem list_split_of_snoc {α : Type} :
    ∀ {xs pre suf : List α} {xNew x : α},
      xs ++ [xNew] = pre ++ x :: suf →
      (pre = xs ∧ x = xNew ∧ suf = []) ∨
      (∃ suf', suf = suf' ++ [xNew] ∧ xs = pre ++ x :: suf')
  | xs, [], suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
    | cons a rest =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      exact Or.inr ⟨rest, hrest.symm, rfl⟩
  | xs, a :: pre, suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hlen := congrArg List.length h.2
      simp at hlen
    | cons b rest =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases list_split_of_snoc hrest with ⟨rfl, rfl, rfl⟩ | ⟨suf', rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨suf', rfl, rfl⟩

public theorem setCoord_of_getD_update {p : Nat} (betaWs : List (BitVec 64)) (j : Fin p)
    (newB : BitVec 64) (hlen : betaWs.length = p) :
    (fun k : Fin p => f64ValRat ((betaWs.set j.val newB).getD k.val 0#64)) =
      setCoord (fun k : Fin p => f64ValRat (betaWs.getD k.val 0#64)) j (f64ValRat newB) := by
  funext k; unfold setCoord
  by_cases hkj : k = j
  · subst hkj; rw [ite_eq_left rfl, getD_set_self betaWs k.val newB 0#64 (hlen ▸ k.isLt)]
  · have hne : k.val ≠ j.val := fun hv => hkj (Fin.ext hv)
    rw [ite_eq_right hkj, getD_set_ne betaWs j.val k.val newB 0#64 hne]

/-- **Full-Cycle Tier-1 Convergence Bridge (`<= std3`):**
Directly produces the complete conclusion of `Tier1CycleProgress` (BOTH `ρMin > 0` geometric
contraction AND `ρ = 0` reciprocal step) from a duplicate-free covering step list `steps` with
`steps.map ApproxStep.coord = List.finRange p`, all steps accepted, box-feasible, and within
`R.ε_coord` of `B.coordTarget`! -/
public theorem regime_ccd_cycle_progress {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.ε_coord) :
    let β' := approxCycle steps β0
    B.BoxFeas β' ∧
    ∀ βstar : RVec p, B.BoxFeas βstar →
      (0 < R.ρMin → R.ρMin ≤ R.cMin →
        B.obj β' - B.obj βstar ≤
          bwenCycleFactorQCurv p R.ρMin R.cMin R.L * (B.obj β0 - B.obj βstar) + R.E_cyc_curv) ∧
      (0 < finSum (fun j : Fin p => ratSq (B.hi j - B.lo j)) → 0 < R.L →
        let h0 := B.obj β0 - B.obj βstar
        let h1 := B.obj β' - B.obj βstar
        (R.E_w < h1 → h1 ≤ h0 - R.a_ccd * ratSq (h1 - R.E_w) + R.E_floor_rho0) ∧
        h1 ≤ h0 + R.E_floor_rho0) := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  refine ⟨hfinalBox, fun βstar hstar => ?_⟩
  let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(hlen.symm ▸ j.isLt) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(hlen.symm ▸ j.isLt)).coord = j := by
    intro j
    have hj : j.val < steps.length := hlen.symm ▸ j.isLt
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(hlen.symm ▸ j.isLt),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hcover : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j := fun j =>
    let ⟨pre, suf, st, hs, hc, _⟩ := hbefore j
    ⟨pre, suf, st, hs, hc⟩
  let w : RVec p := fun j => B.coordTarget (before j) j
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ R.ε_coord := by
    intro j
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val
    let st := steps[j.val]'(hlen.symm ▸ j.isLt)
    let suf := steps.drop (j.val + 1)
    have hstC : st.coord = j := hcj
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup
      exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstMem : st ∈ steps := List.getElem_mem (hlen.symm ▸ j.isLt)
    have hstAcc : st.accepted = true := hacc st hstMem
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hstC ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]
      unfold setCoord; rw [hstC, ite_eq_left rfl]
    rw [hβ'j]
    have herr := hstepErr pre st suf hsp
    rw [hstC] at herr
    exact herr
  have hΔ2 : normSq (vecSub β' w) ≤ R.Δ2_bd := by
    unfold normSq vecSub BwenBoxRegime.Δ2_bd
    rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_nn R.ε_coord_nonneg]; exact hfinal_sub_w j
  have hEw : B.obj β' - B.obj w ≤ R.E_w :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.ε_coord_nonneg
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord (B.coordTarget (approxCycle pre β0) st.coord)) ≤
        R.E_step := by
    intro pre st suf hsp _
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ R.ε_coord_nonneg
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  have hPath : actualStepSq steps β0 ≤
      (4 / R.cMin) * (B.obj β0 - B.obj β') + R.E_path := by
    have hp := B.actualStepSq_le_of_step_slack R.hcMinPos R.hcurvLo R.E_step_nonneg steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  constructor
  · intro hρPos _hρLe
    have hcon := B.perturbed_ccd_cycle_contraction_curv hρPos R.hcMinPos R.hrhoLo R.hLip hnodup
      hcover hstar before hbefore hEw hPath
    dsimp only at hcon
    let c := (4 * (p : Rat) * ratSq R.L) / (R.ρMin * R.cMin)
    have hcNN : 0 ≤ c := rat_div_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := p))) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos R.hcMinPos)
    have h1cPos : 0 < 1 + c := rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
    have hcoefNN : 0 ≤ (p : Rat) * ratSq R.L / R.ρMin :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (ratSq_nonneg R.L)) hρPos
    have hnumLe :
        R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * normSq (vecSub β' w)) ≤
        R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * R.Δ2_bd) :=
      r_al (Rat.mul_le_mul_of_nonneg_left
        (r_al (Rat.mul_le_mul_of_nonneg_left hΔ2 (by decide))) hcoefNN)
    have hEcycLe := rat_div_le_div_of_nonneg_right hnumLe h1cPos
    unfold bwenCycleFactorQCurv BwenBoxRegime.E_cyc_curv bwenCycleRatioCCurv
    dsimp only [β', w, c] at hcon hEcycLe ⊢
    exact r_tr hcon (r_al hEcycLe)
  · intro hDboxPos hLpos
    have hrec := B.perturbed_ccd_cycle_reciprocal R.hcMinPos hLpos R.hLip hnodup hstar hDboxPos
      before hbefore hEw hPath
    dsimp only at hrec
    have hflLe : (R.cMin / 4) * (R.E_path + 2 * normSq (vecSub β' w)) ≤ R.E_floor_rho0 := by
      unfold BwenBoxRegime.E_floor_rho0
      exact Rat.mul_le_mul_of_nonneg_left
        (r_al (Rat.mul_le_mul_of_nonneg_left hΔ2 (by decide)))
        (rat_div_nonneg (Rat.le_of_lt R.hcMinPos) (by decide : (0 : Rat) < 4))
    refine ⟨fun hgt => ?_, ?_⟩
    · have h1 := hrec.1 hgt
      unfold BwenBoxRegime.a_ccd BwenBoxRegime.D_box2
      dsimp only [β', w] at h1 hflLe ⊢
      exact r_tr h1 (r_al hflLe)
    · have h2 := hrec.2
      dsimp only [β', w] at h2 hflLe ⊢
      exact r_tr h2 (r_al hflLe)


end LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
