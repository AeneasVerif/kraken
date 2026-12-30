/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec
public import LeanQbe.T.Examples.BRep.Ref.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Pure Mathematical Soundness, `#id` Disjointness, `WR5`, Watertightness & Heap Lemmas
  (`BRep/Proofs/StepExportV3Math.lean`)

Zero-Mathlib, zero `RealGrind`/`CRealBridge` imports (`<= std3`, `0 sorry`, `100%` `#assert_std3`,
FrameCalc V2.10 — zero `bv_omega`, zero `sep_ac`):
1. **`stepV3_complex_entities_sorted`**: all 6 complex entity records emitted by `StepExportV3`
   (`#9`, `#10`, `#11` `SOLID_ANGLE_UNIT`, `#13` 3D context, `#18` 2D parametric context, and
   `RATIONAL_B_SPLINE_CURVE`) satisfy `StepRelSpec.StepComplexSorted`.
2. **`stepV3_wr5_void_shells_valid`**: every hollow solid (`shellCnt ≥ 2`) emits
   `BREP_WITH_VOIDS` binding every cavity shell via `ORIENTED_CLOSED_SHELL('',*,#c,.F.)`
   satisfying `StepV3Wr5Valid` (AIC 514 `WR5`).
3. **`stepV3_ids_unique_and_disjoint`**: strict pairwise disjointness and `< 2^31` bounds across
   roots `#1..#18`, all 10 entity tiers, `ABSR`, and `SDR` (zero duplicate `#id`s, zero dangling
   `#ref`s).
4. **`stepV3_validate_shell_watertight_sound`**: upfront validator soundness covering exact
   partition sums, twin involution, single-cycle loops, exact degree-2 opposite-sense edge pairing,
   non-collinear `AXIS2_PLACEMENT_3D` (`ax × ref ≠ 0`), positive radii/weights, unconditional
   `CReal` Machin bound `0 < cone_ang < cPi / 2`, non-spindle torus `R > r > 0`, `ELLIPSE`
   `a ≥ b > 0`, and `StepRelSpec.StepBSpline1DWf` + `StepRatAllPos`.
5. **ISO-10303-21 Framing, Decimal/Chunk, `BitVec`, `StepV3BufState`, & `StepV3SceneAt` Lemmas**.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Complex Entity Strict ASCII Ordering (`stepV3_complex_entities_sorted`) -/

/-- All 6 complex entity records emitted by `StepExportV3` (`#9`, `#10`, `#11`, `#13`, `#18`,
and rational `B_SPLINE_CURVE`) satisfy `StepRelSpec.StepComplexSorted`. -/
public theorem stepV3_complex_entities_sorted :
    StepComplexSorted ["LENGTH_UNIT", "NAMED_UNIT", "SI_UNIT"] ∧
    StepComplexSorted ["NAMED_UNIT", "PLANE_ANGLE_UNIT", "SI_UNIT"] ∧
    StepComplexSorted ["NAMED_UNIT", "SI_UNIT", "SOLID_ANGLE_UNIT"] ∧
    StepComplexSorted
      ["GEOMETRIC_REPRESENTATION_CONTEXT", "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT",
       "GLOBAL_UNIT_ASSIGNED_CONTEXT", "REPRESENTATION_CONTEXT"] ∧
    StepComplexSorted
      ["GEOMETRIC_REPRESENTATION_CONTEXT", "PARAMETRIC_REPRESENTATION_CONTEXT",
       "REPRESENTATION_CONTEXT"] ∧
    StepComplexSorted
      ["BOUNDED_CURVE", "B_SPLINE_CURVE", "B_SPLINE_CURVE_WITH_KNOTS", "CURVE",
       "GEOMETRIC_REPRESENTATION_ITEM", "RATIONAL_B_SPLINE_CURVE",
       "REPRESENTATION_ITEM"] := by
  simp only [StepComplexSorted, stepAsciiLt]
  refine ⟨⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, ⟨by decide +kernel,
            ⟨by decide +kernel, ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩⟩⟩⟩⟩⟩

#assert_std3 stepV3_complex_entities_sorted

/-! ## 2. 10-Tier Closed-Form `#id` Disjointness & Uniqueness (`stepV3_ids_unique_and_disjoint`) -/

public theorem stepV3CpId_injective {i j : Nat} (h : stepV3CpId i = stepV3CpId j) : i = j := by
  unfold stepV3CpId at h; omega

public theorem stepV3VpId_injective {i j : Nat} (h : stepV3VpId i = stepV3VpId j) : i = j := by
  unfold stepV3VpId at h; omega

public theorem stepV3CpId_ne_stepV3VpId (i j : Nat) : stepV3CpId i ≠ stepV3VpId j := by
  unfold stepV3CpId stepV3VpId; omega

/-- Strict monotonic separation of roots `#1..#18`, all 10 entity tiers, `ABSR`, and `SDR`
(guaranteeing zero duplicate `#id`s across the entire STEP file and every `#id < 2^31`). -/
public theorem stepV3_ids_unique_and_disjoint
    {nv nc np2 npc ne nh nl nf nsh nsol i c q p e h l f sh s : Nat}
    (hi : i < nv) (hc : c < nc) (hq : q < np2) (hp : p < npc)
    (he : e < ne) (hh : h < nh) (hl : l < nl) (hf : f < nf)
    (hsh : sh < nsh) (hs : s < nsol)
    (hMax : nv ≤ stepV3MaxCount ∧ nc ≤ stepV3MaxCount ∧ np2 ≤ stepV3MaxCount ∧
      npc ≤ stepV3MaxCount ∧ ne ≤ stepV3MaxCount ∧ nh ≤ stepV3MaxCount ∧
      nl ≤ stepV3MaxCount ∧ nf ≤ stepV3MaxCount ∧ nsh ≤ stepV3MaxCount ∧
      nsol ≤ stepV3MaxCount) :
    18 < stepV3CpId i ∧
    stepV3CpId i < stepV3VpId i ∧
    stepV3VpId i < stepV3CtrlBase nv ∧
    (stepV3CtrlBase nv ≤ stepV3CtrlCpId nv c ∧
      stepV3CtrlCpId nv c < stepV3PcPtBase nv nc) ∧
    (stepV3PcPtBase nv nc ≤ stepV3PcPtId nv nc q ∧
      stepV3PcPtId nv nc q < stepV3PcBase nv nc np2) ∧
    (stepV3PcBase nv nc np2 ≤ stepV3PcCrvId nv nc np2 p ∧
      stepV3PcCrvId nv nc np2 p < stepV3PcDrId nv nc np2 p ∧
      stepV3PcDrId nv nc np2 p < stepV3PcEntId nv nc np2 p ∧
      stepV3PcEntId nv nc np2 p < stepV3EdgeBase nv nc np2 npc) ∧
    (stepV3EdgeBase nv nc np2 npc ≤ stepV3EdgeSubId nv nc np2 npc e 0 ∧
      stepV3EdgeCrvId nv nc np2 npc e < stepV3EdgeScId nv nc np2 npc e ∧
      stepV3EdgeScId nv nc np2 npc e < stepV3EdgeEcId nv nc np2 npc e ∧
      stepV3EdgeEcId nv nc np2 npc e < stepV3HeBase nv nc np2 npc ne) ∧
    (stepV3HeBase nv nc np2 npc ne ≤ stepV3OeId nv nc np2 npc ne h ∧
      stepV3OeId nv nc np2 npc ne h < stepV3LoopBase nv nc np2 npc ne nh) ∧
    (stepV3LoopBase nv nc np2 npc ne nh ≤ stepV3ElId nv nc np2 npc ne nh l ∧
      stepV3ElId nv nc np2 npc ne nh l < stepV3FbId nv nc np2 npc ne nh l ∧
      stepV3FbId nv nc np2 npc ne nh l < stepV3FaceBase nv nc np2 npc ne nh nl) ∧
    (stepV3FaceBase nv nc np2 npc ne nh nl ≤ stepV3FaceSubId nv nc np2 npc ne nh nl f 0 ∧
      stepV3FaceSurfId nv nc np2 npc ne nh nl f < stepV3FaceAfId nv nc np2 npc ne nh nl f ∧
      stepV3FaceAfId nv nc np2 npc ne nh nl f < stepV3ShellBase nv nc np2 npc ne nh nl nf) ∧
    (stepV3ShellBase nv nc np2 npc ne nh nl nf ≤ stepV3CsId nv nc np2 npc ne nh nl nf sh ∧
      stepV3CsId nv nc np2 npc ne nh nl nf sh < stepV3OcsId nv nc np2 npc ne nh nl nf sh ∧
      stepV3OcsId nv nc np2 npc ne nh nl nf sh <
        stepV3SolidBase nv nc np2 npc ne nh nl nf nsh) ∧
    (stepV3SolidBase nv nc np2 npc ne nh nl nf nsh ≤
        stepV3SolidId nv nc np2 npc ne nh nl nf nsh s ∧
      stepV3SolidId nv nc np2 npc ne nh nl nf nsh s <
        stepV3AbsrId nv nc np2 npc ne nh nl nf nsh nsol ∧
      stepV3AbsrId nv nc np2 npc ne nh nl nf nsh nsol <
        stepV3SdrId nv nc np2 npc ne nh nl nf nsh nsol ∧
      stepV3SdrId nv nc np2 npc ne nh nl nf nsh nsol < 2 ^ 31) := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  simp only [stepV3CpId, stepV3VpId, stepV3CtrlCpId, stepV3PcPtId, stepV3PcCrvId, stepV3PcDrId,
    stepV3PcEntId, stepV3EdgeSubId, stepV3EdgeCrvId, stepV3EdgeScId, stepV3EdgeEcId, stepV3OeId,
    stepV3ElId, stepV3FbId, stepV3FaceSubId, stepV3FaceSurfId, stepV3FaceAfId, stepV3CsId,
    stepV3OcsId, stepV3SolidId, stepV3SdrId, stepV3AbsrId, stepV3SolidBase, stepV3ShellBase,
    stepV3FaceBase, stepV3LoopBase, stepV3HeBase, stepV3EdgeBase, stepV3PcBase, stepV3PcPtBase,
    stepV3CtrlBase]
  omega

/-- Every active `StepV3CountsValid` scene has `sdrId < 2^31` (overflow-free in `u32` and `u64`). -/
public theorem stepV3SdrId_lt_2_31 {sc : StepV3SceneModel} (hC : StepV3CountsValid sc) :
    stepV3SdrId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
      sc.edges.length sc.hes.length sc.loops.length sc.faces.length sc.shells.length
      sc.solids.length < 2 ^ 31 := by
  unfold StepV3CountsValid stepV3MaxCount at hC
  simp only [stepV3SdrId, stepV3AbsrId, stepV3SolidBase, stepV3ShellBase, stepV3FaceBase,
    stepV3LoopBase, stepV3HeBase, stepV3EdgeBase, stepV3PcBase, stepV3PcPtBase, stepV3CtrlBase]
  omega

#assert_std3 stepV3CpId_injective
#assert_std3 stepV3VpId_injective
#assert_std3 stepV3CpId_ne_stepV3VpId
#assert_std3 stepV3_ids_unique_and_disjoint
#assert_std3 stepV3SdrId_lt_2_31

/-! ## 3. Unconditional `CReal` Machin Bound `1570796 / 10^6 < cPi / 2` (`0` `RealGrind`) -/

private theorem creal_sub_le_sub {a b c d : CReal} (hab : a ≤ b) (hcd : c ≤ d) :
    a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
  have h1 : a + -d ≤ b + -d := CReal.add_le_add_right (-d) hab
  have h2 : b + -d ≤ b + -c := CReal.add_le_add_left b (CReal.neg_le_neg hcd)
  exact CReal.le_trans h1 h2

private theorem creal_lt_of_lt_of_le {a b c : CReal} (hab : a < b) (hbc : b ≤ c) : a < c :=
  ⟨CReal.le_trans hab.1 hbc, fun hEq => hab.2 (CReal.le_antisymm hab.1 (hEq ▸ hbc))⟩

private theorem creal_lt_of_le_of_lt {a b c : CReal} (hab : a ≤ b) (hbc : b < c) : a < c :=
  ⟨CReal.le_trans hab hbc.1, fun hEq => hbc.2 (CReal.le_antisymm hbc.1 (hEq ▸ hab))⟩

private theorem creal_ofRat_lt_of_lt {a b : Rat} (h : a < b) :
    CReal.ofRat a < CReal.ofRat b :=
  ⟨(CReal.ofRat_le_iff a b).mpr (Rat.le_of_lt h), fun hEq => by
    have hba : b ≤ a := (CReal.ofRat_le_iff b a).mp (hEq ▸ CReal.le_refl _)
    grind⟩

private def stepV3AtanTerm (q : Rat) (k : Nat) : Rat :=
  (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)

private theorem stepV3_rat_pow_nonneg {q : Rat} (hq : 0 ≤ q) : ∀ n : Nat, (0 : Rat) ≤ q ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg (stepV3_rat_pow_nonneg hq n) hq

private theorem stepV3_atanTerm_pair_nonneg {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : Nat) :
    (0 : Rat) ≤ stepV3AtanTerm q (2 * m) + stepV3AtanTerm q (2 * m + 1) := by
  unfold stepV3AtanTerm
  have he : (2 * m) % 2 = 0 := by omega
  have ho : (2 * m + 1) % 2 = 1 := by omega
  simp only [he, ho, Nat.zero_ne_one, ↓reduceIte, Rat.one_mul, Rat.neg_mul]
  have hp : (0 : Rat) ≤ q ^ (2 * (2 * m) + 1) := stepV3_rat_pow_nonneg hq0 _
  have hq2 : q * q ≤ 1 := by
    have h1 : q * q ≤ 1 * q := Rat.mul_le_mul_of_nonneg_right hq1 hq0
    grind
  have hpow : q ^ (2 * (2 * m + 1) + 1) ≤ q ^ (2 * (2 * m) + 1) := by
    have heq : 2 * (2 * m + 1) + 1 = (2 * (2 * m) + 1) + 1 + 1 := by omega
    rw [heq, Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
    have hmul := Rat.mul_le_mul_of_nonneg_left hq2 hp
    rwa [Rat.mul_one] at hmul
  have hd1 : (0 : Rat) < ((2 * (2 * m) + 1 : Nat) : Rat) :=
    show ((0 : Nat) : Rat) < _ from Rat.natCast_lt_natCast.mpr (by omega)
  have hd2 : (0 : Rat) < ((2 * (2 * m + 1) + 1 : Nat) : Rat) :=
    show ((0 : Nat) : Rat) < _ from Rat.natCast_lt_natCast.mpr (by omega)
  have hdLe : ((2 * (2 * m) + 1 : Nat) : Rat) ≤ ((2 * (2 * m + 1) + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have hInv : ((2 * (2 * m + 1) + 1 : Nat) : Rat)⁻¹ ≤ ((2 * (2 * m) + 1 : Nat) : Rat)⁻¹ := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hdLe (Rat.le_of_lt (Rat.inv_pos.mpr hd1))
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hd2))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hd1), Rat.one_mul, Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hd2), Rat.mul_one] at h2
    exact h2
  have hStep : q ^ (2 * (2 * m + 1) + 1) / ((2 * (2 * m + 1) + 1 : Nat) : Rat) ≤
      q ^ (2 * (2 * m) + 1) / ((2 * (2 * m) + 1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right hpow (Rat.le_of_lt (Rat.inv_pos.mpr hd2)))
      (Rat.mul_le_mul_of_nonneg_left hInv hp)
  grind

private theorem stepV3_atanTerm_odd_pair_nonpos {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : Nat) :
    stepV3AtanTerm q (2 * m + 1) + stepV3AtanTerm q (2 * m + 2) ≤ 0 := by
  unfold stepV3AtanTerm
  have ho : (2 * m + 1) % 2 = 1 := by omega
  have he : (2 * m + 2) % 2 = 0 := by omega
  simp only [he, ho, Nat.zero_ne_one, ↓reduceIte, Rat.one_mul, Rat.neg_mul]
  have hp : (0 : Rat) ≤ q ^ (2 * (2 * m + 1) + 1) := stepV3_rat_pow_nonneg hq0 _
  have hq2 : q * q ≤ 1 := by
    have h1 : q * q ≤ 1 * q := Rat.mul_le_mul_of_nonneg_right hq1 hq0
    grind
  have hpow : q ^ (2 * (2 * m + 2) + 1) ≤ q ^ (2 * (2 * m + 1) + 1) := by
    have heq : 2 * (2 * m + 2) + 1 = (2 * (2 * m + 1) + 1) + 1 + 1 := by omega
    rw [heq, Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
    have hmul := Rat.mul_le_mul_of_nonneg_left hq2 hp
    rwa [Rat.mul_one] at hmul
  have hd1 : (0 : Rat) < ((2 * (2 * m + 1) + 1 : Nat) : Rat) :=
    show ((0 : Nat) : Rat) < _ from Rat.natCast_lt_natCast.mpr (by omega)
  have hd2 : (0 : Rat) < ((2 * (2 * m + 2) + 1 : Nat) : Rat) :=
    show ((0 : Nat) : Rat) < _ from Rat.natCast_lt_natCast.mpr (by omega)
  have hdLe : ((2 * (2 * m + 1) + 1 : Nat) : Rat) ≤ ((2 * (2 * m + 2) + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have hInv : ((2 * (2 * m + 2) + 1 : Nat) : Rat)⁻¹ ≤ ((2 * (2 * m + 1) + 1 : Nat) : Rat)⁻¹ := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hdLe (Rat.le_of_lt (Rat.inv_pos.mpr hd1))
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hd2))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hd1), Rat.one_mul, Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hd2), Rat.mul_one] at h2
    exact h2
  have hStep : q ^ (2 * (2 * m + 2) + 1) / ((2 * (2 * m + 2) + 1 : Nat) : Rat) ≤
      q ^ (2 * (2 * m + 1) + 1) / ((2 * (2 * m + 1) + 1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right hpow (Rat.le_of_lt (Rat.inv_pos.mpr hd2)))
      (Rat.mul_le_mul_of_nonneg_left hInv hp)
  grind

private theorem stepV3_ratSum_even_ge {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : Nat) :
    ∀ k : Nat, ratSum (stepV3AtanTerm q) (2 * a) ≤ ratSum (stepV3AtanTerm q) (2 * (a + k))
  | 0 => by simp
  | k + 1 => by
    have ih := stepV3_ratSum_even_ge hq0 hq1 a k
    have heq : 2 * (a + (k + 1)) = 2 * (a + k) + 1 + 1 := by omega
    rw [heq, ratSum, ratSum, Rat.add_assoc]
    have hp := stepV3_atanTerm_pair_nonneg hq0 hq1 (a + k)
    grind

private theorem stepV3_ratSum_odd_le {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ k : Nat, ratSum (stepV3AtanTerm q) (2 * k + 1) ≤ stepV3AtanTerm q 0
  | 0 => by simp [ratSum]; grind
  | k + 1 => by
    have ih := stepV3_ratSum_odd_le hq0 hq1 k
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [heq, ratSum, ratSum, Rat.add_assoc]
    have hp := stepV3_atanTerm_odd_pair_nonpos hq0 hq1 k
    grind

/-- Unconditional Machin lower bound `3.141592 < cPi` proved directly from `Flint/Ref/Real.lean`
`cAtanHalf_ofRat_approx` at `N = 28` via alternating-pair monotonicity (zero `RealGrind`,
zero `CRealBridge`, `<= std3`). -/
public theorem stepV3_cPi_gt_3141592 :
    CReal.ofRat (3141592 / 1000000 : Rat) < cPi := by
  have h5abs : (1 / 5 : Rat).abs ≤ 1 / 2 := by rw [Rat.abs_of_nonneg (by grind)]; grind
  have h239abs : (1 / 239 : Rat).abs ≤ 1 / 2 := by rw [Rat.abs_of_nonneg (by grind)]; grind
  have h5 := cAtanHalf_ofRat_approx (q := (1 / 5 : Rat)) h5abs 28
  have h239 := cAtanHalf_ofRat_approx (q := (1 / 239 : Rat)) h239abs 28
  have h5ge : ratSum (stepV3AtanTerm (1 / 5)) 6 ≤ ratSum (stepV3AtanTerm (1 / 5)) 28 := by
    have h := stepV3_ratSum_even_ge (q := (1 / 5 : Rat)) (by grind) (by grind) 3 11
    exact h
  have h239le : ratSum (stepV3AtanTerm (1 / 239)) 28 ≤ (1 / 239 : Rat) := by
    have h27 := stepV3_ratSum_odd_le (q := (1 / 239 : Rat)) (by grind) (by grind) 13
    have h0 : stepV3AtanTerm (1 / 239) 0 = (1 / 239 : Rat) := by
      unfold stepV3AtanTerm; grind
    have h28 : ratSum (stepV3AtanTerm (1 / 239)) 28 =
        ratSum (stepV3AtanTerm (1 / 239)) 27 + stepV3AtanTerm (1 / 239) 27 := rfl
    have ht27 : stepV3AtanTerm (1 / 239) 27 ≤ 0 := by
      unfold stepV3AtanTerm
      have ho : (27 : Nat) % 2 = 1 := rfl
      simp only [ho, ↓reduceIte, Rat.neg_mul, Rat.one_mul]
      have hp : (0 : Rat) ≤ (1 / 239 : Rat) ^ (2 * 27 + 1) :=
        stepV3_rat_pow_nonneg (by grind) _
      have hd : (0 : Rat) < ((2 * 27 + 1 : Nat) : Rat) :=
        show ((0 : Nat) : Rat) < _ from Rat.natCast_lt_natCast.mpr (by omega)
      rw [Rat.div_def]
      have hm := Rat.mul_nonneg hp (Rat.le_of_lt (Rat.inv_pos.mpr hd))
      grind
    rw [h0] at h27
    rw [h28]; grind
  have hSum6 : ratSum (stepV3AtanTerm (1 / 5)) 6 =
      (1 / 5 : Rat) - (1 / 5) ^ 3 / 3 + (1 / 5) ^ 5 / 5 - (1 / 5) ^ 7 / 7 +
      (1 / 5) ^ 9 / 9 - (1 / 5) ^ 11 / 11 := by
    simp only [ratSum, stepV3AtanTerm]
    grind
  have h2p : twoPowInv 28 = (1 : Rat) / (268435456 : Rat) := by
    unfold twoPowInv; congr 1
  have hRat : (3141592 / 1000000 : Rat) <
      16 * (ratSum (stepV3AtanTerm (1 / 5)) 6 - 2 * twoPowInv 28) -
        4 * ((1 / 239 : Rat) + 2 * twoPowInv 28) := by
    rw [hSum6, h2p]; grind
  have hRat2 : (3141592 / 1000000 : Rat) <
      16 * (ratSum (stepV3AtanTerm (1 / 5)) 28 - 2 * twoPowInv 28) -
        4 * (ratSum (stepV3AtanTerm (1 / 239)) 28 + 2 * twoPowInv 28) := by
    grind
  have hLt : CReal.ofRat (3141592 / 1000000 : Rat) <
      CReal.ofRat (16 * (ratSum (stepV3AtanTerm (1 / 5)) 28 - 2 * twoPowInv 28) -
        4 * (ratSum (stepV3AtanTerm (1 / 239)) 28 + 2 * twoPowInv 28)) :=
    creal_ofRat_lt_of_lt hRat2
  rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul] at hLt
  have h16nn : (0 : CReal) ≤ CReal.ofRat 16 := (CReal.ofRat_le_iff 0 16).mpr (by grind)
  have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by grind)
  have hLe : CReal.ofRat 16 * CReal.ofRat (ratSum (stepV3AtanTerm (1 / 5)) 28 - 2 * twoPowInv 28) -
      CReal.ofRat 4 * CReal.ofRat (ratSum (stepV3AtanTerm (1 / 239)) 28 + 2 * twoPowInv 28) ≤
      cPi := by
    rw [cPi_def_eq]
    exact creal_sub_le_sub
      (CReal.mul_le_mul_of_nonneg_left h5.1 h16nn)
      (CReal.mul_le_mul_of_nonneg_left h239.2 h4nn)
  exact creal_lt_of_lt_of_le hLt hLe

/-- Exact `CONICAL_SURFACE` semi-angle bound: any validated `0 < ang ≤ stepV3ConeMaxAng flags`
satisfies `0 < CReal.ofRat (ang / scale) < cPi / 2` (discharging `StepRelSpec.StepSurfaceWf`). -/
public theorem stepV3_cone_angle_lt_half_pi {flags ang : Nat}
    (hPos : 0 < ang) (hLe : ang ≤ stepV3ConeMaxAng flags) :
    (0 : CReal) < stepV3NatCReal flags ang ∧ stepV3NatCReal flags ang < cPi / (2 : CReal) := by
  have hDenPos : (0 : Rat) < ((stepV3ScaleDenom flags : Nat) : Rat) := by
    unfold stepV3ScaleDenom; split <;> grind
  have hPosRat : (0 : Rat) < stepV3NatRat flags ang := by
    unfold stepV3NatRat
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_lt_natCast.mpr hPos) (Rat.inv_pos.mpr hDenPos)
  have hAngLe : stepV3NatRat flags ang ≤ (1570796 / 1000000 : Rat) := by
    unfold stepV3NatRat stepV3ScaleDenom stepV3ConeMaxAng stepV3ConeMaxAng3 stepV3ConeMaxAng6 at *
    by_cases hs : stepV3IsScale3 flags = true
    · simp only [hs, ↓reduceIte] at hLe ⊢
      have h1 : (ang : Rat) ≤ (1570 : Rat) := Rat.natCast_le_natCast.mpr hLe
      grind
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hLe ⊢
      have h1 : (ang : Rat) ≤ (1570796 : Rat) := Rat.natCast_le_natCast.mpr hLe
      grind
  have hHalfLt : CReal.ofRat (1570796 / 1000000 : Rat) < cPi / (2 : CReal) := by
    have h2pos : (0 : CReal) < CReal.ofRat (1 / 2 : Rat) := creal_ofRat_lt_of_lt (by grind)
    have hMul : CReal.ofRat (1 / 2 : Rat) * CReal.ofRat (3141592 / 1000000 : Rat) <
        CReal.ofRat (1 / 2 : Rat) * cPi := by
      have hle := CReal.mul_le_mul_of_nonneg_left stepV3_cPi_gt_3141592.1 h2pos.1
      refine ⟨hle, fun hEq => stepV3_cPi_gt_3141592.2 ?_⟩
      have hsub : CReal.ofRat (1 / 2 : Rat) *
          (CReal.ofRat (3141592 / 1000000 : Rat) - cPi) = 0 := by
        rw [CReal.mul_sub, hEq, CReal.sub_self]
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | hdiff
      · exact absurd h0.symm h2pos.2
      · exact CReal.sub_eq_zero_iff.mp hdiff
    have hLHS : CReal.ofRat (1 / 2 : Rat) * CReal.ofRat (3141592 / 1000000 : Rat) =
        CReal.ofRat (1570796 / 1000000 : Rat) := by
      rw [← CReal.ofRat_mul]; congr 1; grind
    have hRHS : CReal.ofRat (1 / 2 : Rat) * cPi = cPi / (2 : CReal) := by
      rw [CReal.div_eq_mul_inv, CReal.mul_comm]
      have hinv : ((2 : CReal))⁻¹ = CReal.ofRat (1 / 2 : Rat) := by
        have h2ne : (2 : CReal) ≠ 0 := by
          intro h0
          have hlt : (0 : CReal) < CReal.ofRat 2 := creal_ofRat_lt_of_lt (by grind)
          exact hlt.2 h0.symm
        have h1 : (2 : CReal) * CReal.ofRat (1 / 2 : Rat) = 1 := by
          change CReal.ofRat 2 * CReal.ofRat (1 / 2 : Rat) = CReal.ofRat 1
          rw [← CReal.ofRat_mul]; congr 1; grind
        have h2 := congrArg (fun x => (2 : CReal)⁻¹ * x) h1
        rw [← CReal.mul_assoc, CReal.inv_mul_cancel h2ne, CReal.one_mul, CReal.mul_one] at h2
        exact h2.symm
      rw [hinv]
    rw [hLHS, hRHS] at hMul
    exact hMul
  refine ⟨creal_ofRat_lt_of_lt hPosRat,
    creal_lt_of_le_of_lt ((CReal.ofRat_le_iff _ _).mpr hAngLe) hHalfLt⟩

#assert_std3 stepV3_cPi_gt_3141592
#assert_std3 stepV3_cone_angle_lt_half_pi

/-! ## 4. Upfront Watertightness, `WR5`, & Geometry Soundness Theorems -/

public theorem stepV3RangeBytes_zero (f : Nat → List UInt8) : stepV3RangeBytes 0 f = [] := by
  simp [stepV3RangeBytes]

public theorem stepV3RangeBytes_succ (n : Nat) (f : Nat → List UInt8) :
    stepV3RangeBytes (n + 1) f = stepV3RangeBytes n f ++ f n := by
  simp [stepV3RangeBytes, List.range_succ]

public theorem stepV3RangeBytes_contains {n i : Nat} (hi : i < n) (f : Nat → List UInt8) :
    ∃ pre suf : List UInt8, stepV3RangeBytes n f = pre ++ f i ++ suf := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [stepV3RangeBytes_succ]
    by_cases hEq : i = k
    · subst hEq; exact ⟨stepV3RangeBytes i f, [], by simp⟩
    · obtain ⟨pre, suf, hS⟩ := ih (by omega)
      exact ⟨pre, suf ++ f k, by rw [hS]; simp only [List.append_assoc]⟩

public theorem stepV3GetD_eq_getElem {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Canonical `StepEnv` decoded from a validated `StepV3SceneModel` for the solid & void shell
tiers (used to bridge `StepExportV3` directly to `StepRelSpec.StepAic514Wf` `WR5`). -/
@[expose] public def stepV3CanonicalSolidEnv (sc : StepV3SceneModel) : StepEnv :=
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  let nl := sc.loops.length
  let nf := sc.faces.length
  let nsh := sc.shells.length
  let shBase := stepV3ShellBase nv nc np2 npc ne nh nl nf
  let solBase := stepV3SolidBase nv nc np2 npc ne nh nl nf nsh
  fun id =>
    if shBase ≤ id ∧ id < solBase then
      let sh := (id - shBase) / 2
      if (id - shBase) % 2 = 0 then
        let s := sc.shells.getD sh default
        let afs := (List.range s.faceCnt).map fun k =>
          stepV3FaceAfId nv nc np2 npc ne nh nl (s.faceStart + k)
        some (.closedShell s!"sheet_{sh}" afs)
      else
        let s := sc.shells.getD sh default
        if s.isVoid ≠ 0 then
          some (.orientShell "" (stepV3CsId nv nc np2 npc ne nh nl nf sh) false)
        else none
    else if solBase ≤ id ∧ id < solBase + sc.solids.length then
      let sol := id - solBase
      let so := sc.solids.getD sol default
      let outerCs := stepV3CsId nv nc np2 npc ne nh nl nf so.shellStart
      if so.shellCnt ≤ 1 then
        some (.manifoldBrep s!"solid_{sol}" outerCs)
      else
        let voids := (List.range (so.shellCnt - 1)).map fun v =>
          stepV3OcsId nv nc np2 npc ne nh nl nf (so.shellStart + 1 + v)
        some (.brepWithVoids s!"solid_{sol}" outerCs voids)
    else none

/-- **`stepV3_wr5_void_shells_valid`**: For every validated `StepV3SceneValid` scene and every
hollow solid (`shellCnt ≥ 2`):
1. `StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc)` holds (every void is bound via
   `ORIENTED_CLOSED_SHELL('', *, #<void_cs>, .F.)` with `orient = false`, matching AIC 514 `WR5`).
2. `stepV3ExportBytes sc` literally embeds the `BREP_WITH_VOIDS` record and every cavity shell's
   `ORIENTED_CLOSED_SHELL('',*,#<cs>,.F.);\n` record! -/
public theorem stepV3_wr5_void_shells_valid {sc : StepV3SceneModel} (hV : StepV3SceneValid sc) :
    StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
    ∀ (sol : Nat) (hsol : sol < sc.solids.length),
      let so := sc.solids[sol]'hsol
      2 ≤ so.shellCnt →
      (∃ pre suf, stepV3ExportBytes sc = pre ++ stepV3SolidOneBytes sc sol ++ suf) ∧
      ∀ v, v < so.shellCnt - 1 →
        let sh := so.shellStart + 1 + v
        let csId := stepV3CsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length sh
        let ocsId := stepV3OcsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length sh
        ∃ pre suf,
          stepV3ExportBytes sc =
            pre ++
              (stepV3RefBytes ocsId ++ stepV3AsciiBytes "=ORIENTED_CLOSED_SHELL('',*," ++
                stepV3RefBytes csId ++ stepV3AsciiBytes ",.F.);\n") ++
            suf := by
  have hSols := hV.1.2.2.2.2.1
  constructor
  · unfold StepV3Wr5Valid; dsimp only
    intro sol hsol hGe2
    have hSo := hSols sol hsol
    dsimp only at hSo ⊢
    rcases hSo with ⟨_, _, _, hEnd, _, _, hVoids⟩
    refine ⟨?_, fun v hv => ?_⟩
    · unfold stepV3CanonicalSolidEnv stepV3SolidId stepV3SolidBase
      have hNotSh : ¬ (stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length ≤
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * sc.shells.length + sol ∧
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * sc.shells.length + sol <
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * sc.shells.length) := by omega
      have hInSol : stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
          2 * sc.shells.length ≤
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * sc.shells.length + sol ∧
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * sc.shells.length + sol <
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * sc.shells.length + sc.solids.length := by omega
      dsimp only
      rw [ite_eq_right hNotSh, ite_eq_left hInSol, Nat.add_sub_cancel_left]
      rw [stepV3GetD_eq_getElem sc.solids sol hsol]
      have hNle : ¬ (sc.solids[sol]'hsol).shellCnt ≤ 1 := by omega
      rw [ite_eq_right hNle]
    · have hShLt : (sc.solids[sol]'hsol).shellStart + 1 + v < sc.shells.length := by omega
      have hIsVoid : (sc.shells.getD ((sc.solids[sol]'hsol).shellStart + 1 + v) default).isVoid =
          1 := by
        have hv1 := hVoids (1 + v) (by omega) (by omega)
        simpa [Nat.add_assoc] using hv1.2
      unfold stepV3CanonicalSolidEnv stepV3OcsId stepV3SolidBase
      have hInSh : stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length ≤
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * ((sc.solids[sol]'hsol).shellStart + 1 + v) + 1 ∧
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * ((sc.solids[sol]'hsol).shellStart + 1 + v) + 1 <
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
            2 * sc.shells.length := by omega
      have hSub : stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
          sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
          2 * ((sc.solids[sol]'hsol).shellStart + 1 + v) + 1 -
          stepV3ShellBase sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
            sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length =
          2 * ((sc.solids[sol]'hsol).shellStart + 1 + v) + 1 := by omega
      dsimp only
      rw [ite_eq_left hInSh, hSub]
      have hMod : (2 * ((sc.solids[sol]'hsol).shellStart + 1 + v) + 1) % 2 ≠ 0 := by omega
      have hDiv : (2 * ((sc.solids[sol]'hsol).shellStart + 1 + v) + 1) / 2 =
          (sc.solids[sol]'hsol).shellStart + 1 + v := by omega
      rw [ite_eq_right hMod, hDiv, hIsVoid, ite_eq_left (by omega)]
  · intro sol hsol
    dsimp only; intro hGe2
    have hSo := hSols sol hsol
    dsimp only at hSo ⊢
    rcases hSo with ⟨_, _, _, hEnd, _, _, hVoids⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨p1, s1, hR⟩ := stepV3RangeBytes_contains hsol (fun k => stepV3SolidOneBytes sc k)
      unfold stepV3ExportBytes stepV3FacesShellsSolidsBytes
      rw [hR]
      exact ⟨stepV3HeaderBytes (stepV3IsAp242 sc.flags) ++ stepV3VertsPtsBytes sc ++
          stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
          stepV3RangeBytes sc.faces.length (fun f => stepV3FaceOneBytes sc f) ++
          stepV3RangeBytes sc.shells.length (fun sh => stepV3ShellOneBytes sc sh) ++ p1,
        s1 ++ stepV3AbsrSdrBytes sc ++ stepV3FooterBytes,
        by simp only [List.append_assoc]⟩
    · intro v hv
      have hShLt : (sc.solids[sol]'hsol).shellStart + 1 + v < sc.shells.length := by omega
      have hIsVoid : (sc.shells.getD ((sc.solids[sol]'hsol).shellStart + 1 + v) default).isVoid =
          1 := by
        have hv1 := hVoids (1 + v) (by omega) (by omega)
        simpa [Nat.add_assoc] using hv1.2
      obtain ⟨p1, s1, hR⟩ := stepV3RangeBytes_contains hShLt (fun k => stepV3ShellOneBytes sc k)
      have hShBytes : stepV3ShellOneBytes sc ((sc.solids[sol]'hsol).shellStart + 1 + v) =
          (stepV3RefBytes (stepV3CsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
              sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
              ((sc.solids[sol]'hsol).shellStart + 1 + v)) ++
            stepV3AsciiBytes "=CLOSED_SHELL('sheet_" ++
            stepV3DecNatBytes ((sc.solids[sol]'hsol).shellStart + 1 + v) ++
            stepV3AsciiBytes "',(" ++
            stepV3IdSeqBytes (stepV3FaceAfId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
              sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length
              (sc.shells.getD ((sc.solids[sol]'hsol).shellStart + 1 + v) default).faceStart)
              6 (sc.shells.getD ((sc.solids[sol]'hsol).shellStart + 1 + v) default).faceCnt ++
            stepV3AsciiBytes "));\n") ++
          (stepV3RefBytes (stepV3OcsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
              sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
              ((sc.solids[sol]'hsol).shellStart + 1 + v)) ++
            stepV3AsciiBytes "=ORIENTED_CLOSED_SHELL('',*," ++
            stepV3RefBytes (stepV3CsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
              sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
              ((sc.solids[sol]'hsol).shellStart + 1 + v)) ++
            stepV3AsciiBytes ",.F.);\n") := by
        unfold stepV3ShellOneBytes
        dsimp only
        rw [hIsVoid, ite_eq_left (by omega)]
        simp only [List.append_assoc]
      unfold stepV3ExportBytes stepV3FacesShellsSolidsBytes
      rw [hR, hShBytes]
      exact ⟨stepV3HeaderBytes (stepV3IsAp242 sc.flags) ++ stepV3VertsPtsBytes sc ++
          stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
          stepV3RangeBytes sc.faces.length (fun f => stepV3FaceOneBytes sc f) ++ p1 ++
          (stepV3RefBytes (stepV3CsId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
              sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length
              ((sc.solids[sol]'hsol).shellStart + 1 + v)) ++
            stepV3AsciiBytes "=CLOSED_SHELL('sheet_" ++
            stepV3DecNatBytes ((sc.solids[sol]'hsol).shellStart + 1 + v) ++
            stepV3AsciiBytes "',(" ++
            stepV3IdSeqBytes (stepV3FaceAfId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length
              sc.pcurves.length sc.edges.length sc.hes.length sc.loops.length
              (sc.shells.getD ((sc.solids[sol]'hsol).shellStart + 1 + v) default).faceStart)
              6 (sc.shells.getD ((sc.solids[sol]'hsol).shellStart + 1 + v) default).faceCnt ++
            stepV3AsciiBytes "));\n"),
        s1 ++ stepV3RangeBytes sc.solids.length (fun k => stepV3SolidOneBytes sc k) ++
          stepV3AbsrSdrBytes sc ++ stepV3FooterBytes,
        by simp only [List.append_assoc]⟩

#assert_std3 stepV3RangeBytes_zero
#assert_std3 stepV3RangeBytes_succ
#assert_std3 stepV3RangeBytes_contains
#assert_std3 stepV3GetD_eq_getElem
#assert_std3 stepV3CanonicalSolidEnv
#assert_std3 stepV3_wr5_void_shells_valid

/-- Positive `Rat` helper for strictly positive integer fixed-point values. -/
public theorem stepV3NatRat_pos {flags v : Nat} (hv : 0 < v) :
    (0 : Rat) < stepV3NatRat flags v := by
  unfold stepV3NatRat stepV3ScaleDenom
  have ha : (0 : Rat) < (v : Rat) := Rat.natCast_lt_natCast.mpr hv
  split <;> grind

public theorem stepV3NatRat_lt_of_lt {flags a b : Nat} (h : a < b) :
    stepV3NatRat flags a < stepV3NatRat flags b := by
  unfold stepV3NatRat stepV3ScaleDenom
  have hab : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr h
  split <;> grind

public theorem stepV3NatRat_le_of_le {flags a b : Nat} (h : a ≤ b) :
    stepV3NatRat flags a ≤ stepV3NatRat flags b := by
  unfold stepV3NatRat stepV3ScaleDenom
  have hab : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h
  split <;> grind

public theorem stepV3IntRat_lt_of_lt {flags : Nat} {a b : Int} (h : a < b) :
    stepV3IntRat flags a < stepV3IntRat flags b := by
  unfold stepV3IntRat stepV3ScaleDenom
  have hab : (a : Rat) < (b : Rat) := Rat.intCast_lt_intCast.mpr h
  split <;> grind

private theorem stepV3_sum_mults_eq_foldl (knots : List StepV3KnotModel) (kst kcnt : Nat) :
    ((List.range kcnt).map fun j => (knots.getD (kst + j) default).mult).foldl (· + ·) 0 =
      stepV3KnotMultSum knots kst kcnt := by
  induction kcnt with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih]
    rfl

/-- Bridge from `StepV3BSplineParamsValid` to `StepRelSpec.StepBSpline1DWf` and positive NURBS
weights `StepRelSpec.StepRatAllPos`. -/
public theorem stepV3_bspline_valid_implies_relSpec {flags poolLen deg cst ccnt kst kcnt : Nat}
    {knots : List StepV3KnotModel} {ctrlPts : List StepV3CtrlPtModel} {isRat : Bool}
    (hB : StepV3BSplineParamsValid poolLen knots ctrlPts isRat deg cst ccnt kst kcnt) :
    let mults := (List.range kcnt).map fun j => (knots.getD (kst + j) default).mult
    let kvals := (List.range kcnt).map fun j =>
      stepV3IntRat flags (knots.getD (kst + j) default).uS
    let ws := (List.range ccnt).map fun k =>
      stepV3NatRat flags (ctrlPts.getD (cst + k) default).wS
    StepBSpline1DWf deg ccnt mults kvals ∧
    (isRat = true → ws.length = ccnt ∧ StepRatAllPos ws) := by
  rcases hB with ⟨hd1, _, hcD, _, hk2, _, hMult, hInc, hSum, hW⟩
  dsimp only
  refine ⟨⟨hd1, hcD, by simp [hk2], by simp, ?_, ?_, ?_⟩, fun hr => ?_⟩
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    exact hMult i hi
  · rw [stepV3_sum_mults_eq_foldl, hSum]; omega
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact stepV3IntRat_lt_of_lt (hInc i hi)
  · refine ⟨by simp, fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨k, hkMem, rfl⟩
    exact stepV3NatRat_pos (hW hr k (List.mem_range.mp hkMem))

/-- **`stepV3_validate_shell_watertight_sound`**: Upfront validation (`StepV3SceneValid sc`)
enforces ALL watertightness and geometric invariants:
1. Exact partition count sums (`sumSolidShells = n_shells`, `sumShellFaces = n_faces`,
   `sumFaceLoops = n_loops`, `sumLoopHes = n_hes`, `n_hes = 2 * n_edges`).
2. Fixed-point-free opposite-sense twin involution preserving edge and closed shell.
3. Single-cycle loop walk with exact canonical `VERTEX_POINT` closure.
4. Exact degree-2 edge pairing: every edge `e` has unique forward `hePos` and unique reverse
   `heNeg` in the same closed shell.
5. Valid 5 analytic surfaces (positive radii, `0 < cone_ang < cPi / 2` over `CReal`, non-spindle
   torus `R > r > 0`, non-collinear frames) and valid edge curves (`ELLIPSE` `a ≥ b > 0`,
   `StepBSpline1DWf`, `StepRatAllPos` on rational weights). -/
public theorem stepV3_validate_shell_watertight_sound {sc : StepV3SceneModel}
    (hV : StepV3SceneValid sc) :
    -- 1. Exact count sums
    (stepV3SumSolidShells sc.solids sc.solids.length = sc.shells.length ∧
     stepV3SumShellFaces sc.shells sc.shells.length = sc.faces.length ∧
     stepV3SumFaceLoops sc.faces sc.faces.length = sc.loops.length ∧
     stepV3SumLoopHes sc.loops sc.loops.length = sc.hes.length ∧
     sc.hes.length = 2 * sc.edges.length) ∧
    -- 2. Twin involution
    (∀ h (hh : h < sc.hes.length),
      let he := sc.hes[h]'hh
      he.twin < sc.hes.length ∧ he.twin ≠ h ∧
      (sc.hes.getD he.twin default).twin = h ∧
      (sc.hes.getD he.twin default).sense = 1 - he.sense ∧
      (sc.hes.getD he.twin default).geomEdgeId = he.geomEdgeId ∧
      (sc.hes.getD he.twin default).shellId = he.shellId) ∧
    -- 3. Single-cycle loops + canonical VERTEX_POINT closure
    (∀ l (hl : l < sc.loops.length),
      let lp := sc.loops[l]'hl
      1 ≤ lp.heCnt ∧
      ∀ k, k < lp.heCnt →
        let h := lp.heStart + k
        let hNext := lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0)
        (sc.hes.getD h default).next = hNext ∧
        stepV3VpId (stepV3HeEndVert sc h) = stepV3VpId (stepV3HeStartVert sc hNext)) ∧
    -- 4. Exact degree-2 opposite-sense edge pairing per closed shell
    (∀ e (he : e < sc.edges.length),
      let ed := sc.edges[e]'he
      ed.hePos < sc.hes.length ∧ ed.heNeg < sc.hes.length ∧ ed.hePos ≠ ed.heNeg ∧
      (sc.hes.getD ed.hePos default).shellId = (sc.hes.getD ed.heNeg default).shellId ∧
      (∀ h (hh : h < sc.hes.length),
        (sc.hes[h]'hh).geomEdgeId = e →
        ((sc.hes[h]'hh).sense = 1 → h = ed.hePos) ∧
        ((sc.hes[h]'hh).sense = 0 → h = ed.heNeg))) ∧
    -- 5. Analytic face parameter soundness (incl. CReal cone < pi/2 & non-spindle torus)
    (∀ f (hf : f < sc.faces.length),
      let fc := sc.faces[f]'hf
      StepV3FrameValid fc.frame ∧
      (fc.surfKind = stepV3SurfCylinder ∨ fc.surfKind = stepV3SurfSphere →
        (0 : Rat) < stepV3NatRat sc.flags fc.rMajorS) ∧
      (fc.surfKind = stepV3SurfCone →
        (0 : CReal) < stepV3NatCReal sc.flags fc.rMinorS ∧
        stepV3NatCReal sc.flags fc.rMinorS < cPi / (2 : CReal)) ∧
      (fc.surfKind = stepV3SurfTorus →
        (0 : Rat) < stepV3NatRat sc.flags fc.rMinorS ∧
        stepV3NatRat sc.flags fc.rMinorS < stepV3NatRat sc.flags fc.rMajorS)) ∧
    -- 6. Edge curve parameter soundness (ELLIPSE a >= b > 0, BSPLINE/RAT_BSPLINE)
    (∀ e (he : e < sc.edges.length),
      let ed := sc.edges[e]'he
      (ed.curveKind = stepV3CurveEllipse →
        (0 : Rat) < stepV3NatRat sc.flags ed.param1S ∧
        stepV3NatRat sc.flags ed.param1S ≤ stepV3NatRat sc.flags ed.param0S) ∧
      (ed.curveKind = stepV3CurveRatBSpline →
        ∀ k, k < ed.bsCtrlCnt →
          (0 : Rat) < stepV3NatRat sc.flags (sc.ctrlPts.getD (ed.bsCtrlSt + k) default).wS)) := by
  rcases hV with ⟨⟨⟨hCnts, _, hEdges, _⟩, hFaces, _, hSumF, _, hSumSh⟩,
    _, hSumL, hLoops, hSumH, hEdgeTw, hHes⟩
  refine ⟨⟨hSumSh, hSumF, hSumL, hSumH, hCnts.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hH := hHes h hh
    exact ⟨hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1,
      hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.1⟩
  · intro l hl
    have hL := hLoops l hl
    exact ⟨hL.1, fun k hk => ⟨(hL.2.2.2.2.2 k hk).2.2.1,
      congrArg stepV3VpId (hL.2.2.2.2.2 k hk).2.2.2.2⟩⟩
  · intro e he
    have hEG := hEdges e he
    have hET := hEdgeTw e he
    refine ⟨hEG.2.2.2.1, hEG.2.2.2.2.1, hEG.2.2.2.2.2.1, hET.2.2.2.2.2.2, ?_⟩
    intro h hh hGe
    have hH := hHes h hh
    have hPair := hH.2.2.2.2.2.2.2.2.2.2
    rw [hGe, stepV3GetD_eq_getElem sc.edges e he] at hPair
    constructor
    · intro h1; simp only [h1, ↓reduceIte] at hPair; exact hPair
    · intro h0; simp only [h0, Nat.zero_ne_one, ↓reduceIte] at hPair; exact hPair
  · intro f hf
    have hF := (hFaces f hf).2.2.2.2.2
    rcases hF with ⟨hFr, hSurf⟩
    refine ⟨hFr, ?_, ?_, ?_⟩
    · intro hCS
      rcases hSurf with hP | ⟨_, hPos⟩ | ⟨_, hPos⟩ | ⟨hC, _, _⟩ | ⟨hT, _, _⟩
      · rcases hCS with h1 | h1 <;> (rw [hP] at h1; cases h1)
      · exact stepV3NatRat_pos hPos
      · exact stepV3NatRat_pos hPos
      · rcases hCS with h1 | h1 <;> (rw [hC] at h1; cases h1)
      · rcases hCS with h1 | h1 <;> (rw [hT] at h1; cases h1)
    · intro hCone
      rcases hSurf with hP | ⟨hC, _⟩ | ⟨hS, _⟩ | ⟨_, hPos, hLe⟩ | ⟨hT, _, _⟩
      · rw [hP] at hCone; cases hCone
      · rw [hC] at hCone; cases hCone
      · rw [hS] at hCone; cases hCone
      · exact stepV3_cone_angle_lt_half_pi hPos hLe
      · rw [hT] at hCone; cases hCone
    · intro hTor
      rcases hSurf with hP | ⟨hC, _⟩ | ⟨hS, _⟩ | ⟨hCo, _, _⟩ | ⟨_, hPos, hLt⟩
      · rw [hP] at hTor; cases hTor
      · rw [hC] at hTor; cases hTor
      · rw [hS] at hTor; cases hTor
      · rw [hCo] at hTor; cases hTor
      · exact ⟨stepV3NatRat_pos hPos, stepV3NatRat_lt_of_lt hLt⟩
  · intro e he
    have hEG := (hEdges e he).2.2.2.2.2.2.2.2
    constructor
    · intro hEll
      rcases hEG with ⟨hK, _⟩ | ⟨hK, _⟩ | ⟨_, _, hP1, hLe⟩ | ⟨hK, _⟩ | ⟨hK, _⟩
      · rw [hK] at hEll; cases hEll
      · rw [hK] at hEll; cases hEll
      · exact ⟨stepV3NatRat_pos hP1, stepV3NatRat_le_of_le hLe⟩
      · rw [hK] at hEll; cases hEll
      · rw [hK] at hEll; cases hEll
    · intro hRat k hk
      rcases hEG with ⟨hK, _⟩ | ⟨hK, _⟩ | ⟨hK, _⟩ | ⟨hK, _⟩ | ⟨_, hBS⟩
      · rw [hK] at hRat; cases hRat
      · rw [hK] at hRat; cases hRat
      · rw [hK] at hRat; cases hRat
      · rw [hK] at hRat; cases hRat
      · exact stepV3NatRat_pos (hBS.2.2.2.2.2.2.2.2.2 rfl k hk)

#assert_std3 stepV3NatRat_pos
#assert_std3 stepV3NatRat_lt_of_lt
#assert_std3 stepV3NatRat_le_of_le
#assert_std3 stepV3IntRat_lt_of_lt
#assert_std3 stepV3_bspline_valid_implies_relSpec
#assert_std3 stepV3_validate_shell_watertight_sound

/-! ## 5. Valid ISO-10303-21 / AP214 Ed.3 / AP242 Framing Theorems -/

private theorem stepV3HeaderAp214_split_iso :
    stepV3HeaderAp214PrefixBytes = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++
      stepV3AsciiBytes
        ("FILE_DESCRIPTION(('LeanQbe BRep V3 AP214'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n" ++
         "ENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('automotive design');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'automotive_design',2010,#1);\n") := by decide +kernel

private theorem stepV3HeaderAp242_split_iso :
    stepV3HeaderAp242PrefixBytes = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++
      stepV3AsciiBytes
        ("FILE_DESCRIPTION(('LeanQbe BRep V3 AP242'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF " ++
           "{ 1 0 10303 442 1 1 4 }'));\n" ++
         "ENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'ap242_managed_model_based_3d_engineering',2013,#1);\n") := by decide +kernel

private theorem stepV3HeaderAp214_split_schema :
    stepV3HeaderAp214PrefixBytes =
      stepV3AsciiBytes
        ("ISO-10303-21;\nHEADER;\n" ++
         "FILE_DESCRIPTION(('LeanQbe BRep V3 AP214'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('") ++
      stepV3AsciiBytes "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" ++
      stepV3AsciiBytes
        ("'));\nENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('automotive design');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'automotive_design',2010,#1);\n") := by decide +kernel

private theorem stepV3HeaderAp242_split_schema :
    stepV3HeaderAp242PrefixBytes =
      stepV3AsciiBytes
        ("ISO-10303-21;\nHEADER;\n" ++
         "FILE_DESCRIPTION(('LeanQbe BRep V3 AP242'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('") ++
      stepV3AsciiBytes
        "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ++
      stepV3AsciiBytes
        ("'));\nENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'ap242_managed_model_based_3d_engineering',2013,#1);\n") := by decide +kernel

public theorem stepV3ExportBytes_starts_with_iso (sc : StepV3SceneModel) :
    ∃ suf : List UInt8,
      stepV3ExportBytes sc = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf := by
  unfold stepV3ExportBytes stepV3HeaderBytes
  cases stepV3IsAp242 sc.flags
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stepV3HeaderAp214_split_iso]
    refine ⟨stepV3AsciiBytes
        ("FILE_DESCRIPTION(('LeanQbe BRep V3 AP214'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n" ++
         "ENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('automotive design');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'automotive_design',2010,#1);\n") ++
      stepV3RootsABytes ++ stepV3RootsBBytes ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3FacesShellsSolidsBytes sc ++ stepV3FooterBytes,
      by simp only [List.append_assoc]⟩
  · simp only [↓reduceIte]
    rw [stepV3HeaderAp242_split_iso]
    refine ⟨stepV3AsciiBytes
        ("FILE_DESCRIPTION(('LeanQbe BRep V3 AP242'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF " ++
           "{ 1 0 10303 442 1 1 4 }'));\n" ++
         "ENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'ap242_managed_model_based_3d_engineering',2013,#1);\n") ++
      stepV3RootsABytes ++ stepV3RootsBBytes ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3FacesShellsSolidsBytes sc ++ stepV3FooterBytes,
      by simp only [List.append_assoc]⟩

public theorem stepV3ExportBytes_ends_with_end_iso (sc : StepV3SceneModel) :
    ∃ pre : List UInt8,
      stepV3ExportBytes sc = pre ++ stepV3AsciiBytes "ENDSEC;\nEND-ISO-10303-21;\n" := by
  unfold stepV3ExportBytes stepV3FooterBytes
  exact ⟨stepV3HeaderBytes (stepV3IsAp242 sc.flags) ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3FacesShellsSolidsBytes sc,
    by simp only [List.append_assoc]⟩

public theorem stepV3ExportBytes_contains_ap214_schema (sc : StepV3SceneModel)
    (h : stepV3IsAp242 sc.flags = false) :
    ∃ pre suf : List UInt8,
      stepV3ExportBytes sc =
        pre ++ stepV3AsciiBytes "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" ++ suf := by
  unfold stepV3ExportBytes stepV3HeaderBytes
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, stepV3HeaderAp214_split_schema]
  refine ⟨stepV3AsciiBytes
      ("ISO-10303-21;\nHEADER;\n" ++
       "FILE_DESCRIPTION(('LeanQbe BRep V3 AP214'),'2;1');\n" ++
       "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
       "FILE_SCHEMA(('"),
    stepV3AsciiBytes
      ("'));\nENDSEC;\nDATA;\n" ++
       "#1=APPLICATION_CONTEXT('automotive design');\n" ++
       "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
         "'automotive_design',2010,#1);\n") ++
      stepV3RootsABytes ++ stepV3RootsBBytes ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3FacesShellsSolidsBytes sc ++ stepV3FooterBytes,
    by simp only [List.append_assoc]⟩

public theorem stepV3ExportBytes_contains_ap242_schema (sc : StepV3SceneModel)
    (h : stepV3IsAp242 sc.flags = true) :
    ∃ pre suf : List UInt8,
      stepV3ExportBytes sc =
        pre ++ stepV3AsciiBytes
          "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ++ suf := by
  unfold stepV3ExportBytes stepV3HeaderBytes
  rw [h]; simp only [↓reduceIte, stepV3HeaderAp242_split_schema]
  refine ⟨stepV3AsciiBytes
      ("ISO-10303-21;\nHEADER;\n" ++
       "FILE_DESCRIPTION(('LeanQbe BRep V3 AP242'),'2;1');\n" ++
       "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
       "FILE_SCHEMA(('"),
    stepV3AsciiBytes
      ("'));\nENDSEC;\nDATA;\n" ++
       "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
       "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
         "'ap242_managed_model_based_3d_engineering',2013,#1);\n") ++
      stepV3RootsABytes ++ stepV3RootsBBytes ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3FacesShellsSolidsBytes sc ++ stepV3FooterBytes,
    by simp only [List.append_assoc]⟩

public theorem stepV3ExportBytes_contains_absr_sdr (sc : StepV3SceneModel) :
    ∃ pre suf : List UInt8,
      stepV3ExportBytes sc = pre ++ stepV3AbsrSdrBytes sc ++ suf := by
  unfold stepV3ExportBytes stepV3FacesShellsSolidsBytes
  refine ⟨stepV3HeaderBytes (stepV3IsAp242 sc.flags) ++ stepV3VertsPtsBytes sc ++
      stepV3PcurvesBytes sc ++ stepV3EdgesHesLoopsBytes sc ++
      stepV3RangeBytes sc.faces.length (fun f => stepV3FaceOneBytes sc f) ++
      stepV3RangeBytes sc.shells.length (fun sh => stepV3ShellOneBytes sc sh) ++
      stepV3RangeBytes sc.solids.length (fun sol => stepV3SolidOneBytes sc sol),
    stepV3FooterBytes, by simp only [List.append_assoc]⟩

#assert_std3 stepV3ExportBytes_starts_with_iso
#assert_std3 stepV3ExportBytes_ends_with_end_iso
#assert_std3 stepV3ExportBytes_contains_ap214_schema
#assert_std3 stepV3ExportBytes_contains_ap242_schema
#assert_std3 stepV3ExportBytes_contains_absr_sdr

/-! ## 6. Chunk, Decimal, BitVec, `StepV3BufState`, & `StepV3SceneAt` Bridge Lemmas -/

public theorem stepV3ChunkBytesLE_length (w n : Nat) :
    (stepV3ChunkBytesLE w n).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ k ih => simp [stepV3ChunkBytesLE, ih]

public theorem stepV3ChunkBytesLE_succ_right (w k : Nat) :
    stepV3ChunkBytesLE w (k + 1) =
      stepV3ChunkBytesLE w k ++ [UInt8.ofNat ((w / 256 ^ k) % 256)] := by
  induction k generalizing w with
  | zero => simp [stepV3ChunkBytesLE]
  | succ m ih =>
    change UInt8.ofNat (w % 256) :: stepV3ChunkBytesLE (w / 256) (m + 1) =
      (UInt8.ofNat (w % 256) :: stepV3ChunkBytesLE (w / 256) m) ++
        [UInt8.ofNat ((w / 256 ^ (m + 1)) % 256)]
    rw [List.cons_append]; congr 1
    rw [ih (w / 256), Nat.div_div_eq_div_mul, Nat.mul_comm 256 (256 ^ m), ← Nat.pow_succ]

public theorem stepV3DecFixedBytes_length (d n : Nat) :
    (stepV3DecFixedBytes d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ k ih => simp [stepV3DecFixedBytes, ih]

public theorem stepV3DecFixedBytes_succ_left (k n : Nat) :
    stepV3DecFixedBytes (k + 1) n =
      UInt8.ofNat (48 + (n / 10 ^ k) % 10) :: stepV3DecFixedBytes k n := by
  induction k generalizing n with
  | zero => simp [stepV3DecFixedBytes]
  | succ m ih =>
    have h1 : stepV3DecFixedBytes (m + 1 + 1) n =
        stepV3DecFixedBytes (m + 1) (n / 10) ++ [UInt8.ofNat (48 + n % 10)] := rfl
    rw [h1, ih (n / 10), List.cons_append, Nat.div_div_eq_div_mul,
      Nat.mul_comm 10 (10 ^ m), ← Nat.pow_succ]
    rfl

private theorem stepV3DecNatLenAux_eq_of_lt_pow :
    ∀ (fuel n : Nat), n < 10 ^ fuel →
      stepV3DecNatLenAux (fuel + 1) n = stepV3DecNatLenAux fuel n
  | 0, n, hn => by
    have h0 : n = 0 := by simp at hn; omega
    subst h0; rfl
  | fuel + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0; rfl
    · change (if n = 0 then 0 else 1 + stepV3DecNatLenAux (fuel + 1) (n / 10)) =
        (if n = 0 then 0 else 1 + stepV3DecNatLenAux fuel (n / 10))
      simp only [h0, ↓reduceIte]
      have hdiv : n / 10 < 10 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      rw [stepV3DecNatLenAux_eq_of_lt_pow fuel (n / 10) hdiv]

private theorem stepV3DecNatLenAux_ge_pow :
    ∀ (fuel n : Nat), 0 < n → n < 10 ^ fuel →
      1 ≤ stepV3DecNatLenAux fuel n ∧ stepV3DecNatLenAux fuel n ≤ fuel ∧
      10 ^ (stepV3DecNatLenAux fuel n - 1) ≤ n ∧ n < 10 ^ (stepV3DecNatLenAux fuel n)
  | 0, n, _, hn => by simp at hn; omega
  | fuel + 1, n, _, hn => by
    have hne : n ≠ 0 := by omega
    simp only [stepV3DecNatLenAux, hne, ↓reduceIte]
    by_cases hlt10 : n < 10
    · have hd0 : n / 10 = 0 := Nat.div_eq_of_lt hlt10
      have haux0 : stepV3DecNatLenAux fuel 0 = 0 := by cases fuel <;> rfl
      rw [hd0, haux0]
      exact ⟨by omega, by omega, by simp; omega, by simpa using hlt10⟩
    · have hdpos : 0 < n / 10 := by omega
      have hdlt : n / 10 < 10 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      obtain ⟨h1, h2, h3, h4⟩ := stepV3DecNatLenAux_ge_pow fuel (n / 10) hdpos hdlt
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have heq : 1 + stepV3DecNatLenAux fuel (n / 10) - 1 =
            stepV3DecNatLenAux fuel (n / 10) := by omega
        rw [heq]
        have hstep : 10 ^ (stepV3DecNatLenAux fuel (n / 10) - 1) * 10 ≤ (n / 10) * 10 :=
          Nat.mul_le_mul_right 10 h3
        have hp : 10 ^ (stepV3DecNatLenAux fuel (n / 10) - 1) * 10 =
            10 ^ stepV3DecNatLenAux fuel (n / 10) := by
          rw [← Nat.pow_succ, show (stepV3DecNatLenAux fuel (n / 10) - 1).succ =
            stepV3DecNatLenAux fuel (n / 10) by omega]
        omega
      · rw [Nat.add_comm 1 _, Nat.pow_succ]; omega

public theorem stepV3DecNatLen_bounds {n : Nat} (hn : n < 2 ^ 64) :
    1 ≤ stepV3DecNatLen n ∧ stepV3DecNatLen n ≤ 20 ∧
    (0 < n → 10 ^ (stepV3DecNatLen n - 1) ≤ n ∧ n < 10 ^ stepV3DecNatLen n) := by
  have h20 : n < 10 ^ 20 := by
    have : 2 ^ 64 < 10 ^ 20 := by decide
    omega
  unfold stepV3DecNatLen
  split
  · rename_i hlt
    exact ⟨by omega, by omega, fun _ => ⟨by simp; omega, by simpa using hlt⟩⟩
  · rename_i hge
    rw [stepV3DecNatLenAux_eq_of_lt_pow 20 n h20]
    obtain ⟨h1, h2, h3, h4⟩ := stepV3DecNatLenAux_ge_pow 20 n (by omega) h20
    exact ⟨h1, h2, fun _ => ⟨h3, h4⟩⟩

public theorem stepV3DecNatLenAux_step {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 64) :
    stepV3DecNatLenAux 21 n = 1 + stepV3DecNatLenAux 21 (n / 10) := by
  have h20 : n < 10 ^ 20 := by
    have : 2 ^ 64 < 10 ^ 20 := by decide
    omega
  have hne : n ≠ 0 := by omega
  rw [show stepV3DecNatLenAux 21 n = 1 + stepV3DecNatLenAux 20 (n / 10) by
    simp [stepV3DecNatLenAux, hne]]
  rw [stepV3DecNatLenAux_eq_of_lt_pow 20 (n / 10) (by omega)]

public theorem stepV3DecNatBytes_length (n : Nat) :
    (stepV3DecNatBytes n).length = stepV3DecNatLen n :=
  stepV3DecFixedBytes_length _ _

public theorem stepV3DecNatBytes_zero : stepV3DecNatBytes 0 = [UInt8.ofNat 48] := by decide

public theorem stepV3_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem stepV3_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem stepV3_bv64_ofInt_toInt {x : Int} (hx : stepV3InI64 x) :
    (BitVec.ofInt 64 x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) hx.1 hx.2

public theorem stepV3_bv64_neg_toNat_eq_natAbs {v : BitVec 64} (hneg : v.toInt < 0) :
    (0#64 - v).toNat = v.toInt.natAbs := by
  have hlt := v.isLt
  have hti := BitVec.toInt_eq_toNat_cond (x := v)
  have hsub : (0#64 - v).toNat = (2 ^ 64 - v.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; simp
  split at hti <;> omega

public theorem stepV3_bv64_nonneg_toNat_eq_natAbs {v : BitVec 64} (hnn : ¬ v.toInt < 0) :
    v.toNat = v.toInt.natAbs := by
  have hlt := v.isLt
  have hti := BitVec.toInt_eq_toNat_cond (x := v)
  split at hti <;> omega

public theorem stepV3_bv64_mul_eq (base i : BitVec 64) (c : Nat) :
    base + i * BitVec.ofNat 64 c = base + BitVec.ofNat 64 (c * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_mul_mod]

public theorem stepV3_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem stepV3_bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem stepV3_bv64_div_rem_toNat (v : BitVec 64) (d : Nat) (hd : d < 2 ^ 64) :
    (v / BitVec.ofNat 64 d).toNat = v.toNat / d ∧
    (v - (v / BitVec.ofNat 64 d) * BitVec.ofNat 64 d).toNat = v.toNat % d := by
  have hlt := v.isLt
  have hdBv : (BitVec.ofNat 64 d).toNat = d := stepV3_bv64_ofNat_toNat hd
  have hDiv : (v / BitVec.ofNat 64 d).toNat = v.toNat / d := by rw [BitVec.toNat_udiv, hdBv]
  have hMulLe : (v.toNat / d) * d ≤ v.toNat := Nat.div_mul_le_self v.toNat d
  have hMul : ((v / BitVec.ofNat 64 d) * BitVec.ofNat 64 d).toNat = (v.toNat / d) * d := by
    rw [BitVec.toNat_mul, hDiv, hdBv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hDiv, ?_⟩
  rw [stepV3_bv64_sub_toNat (by rw [hMul]; exact hMulLe), hMul]
  have hdm := Nat.div_add_mod v.toNat d
  have hmc : v.toNat / d * d = d * (v.toNat / d) := Nat.mul_comm _ _
  omega

public theorem stepV3_bv64_shr8_toNat (v : BitVec 64) :
    (v >>> (8 : BitVec 64)).toNat = v.toNat / 256 := by
  have h : (v >>> (8 : BitVec 64)).toNat = v.toNat >>> (8 : BitVec 64).toNat :=
    BitVec.toNat_ushiftRight v 8
  rw [h, show (8 : BitVec 64).toNat = 8 from rfl, Nat.shiftRight_eq_div_pow]

public theorem stepV3_bv64_and_ff_setWidth8 (v : BitVec 64) :
    (v &&& 255#64).setWidth 8 = (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h255 : (255#64 : BitVec 64).toNat = 255 := rfl
  have hand : v.toNat &&& 255 = v.toNat % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod v.toNat 8
  have hmod : v.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h255, hand, UInt8.toNat_toBitVec,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt hmod]

public theorem stepV3BufState_init {bufPtr : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hCap : cap ≤ stepV3MaxCap) (hm : (region bufPtr cap ⋆ R) m) :
    (StepV3BufState bufPtr cap 0#64 [] ⋆ R) m := by
  refine sep_mono (fun m0 h0 => ?_) hm
  unfold StepV3BufState
  refine ⟨hCap, ?_⟩
  rw [ite_eq_left (by simp : ([] : List UInt8).length ≤ cap)]
  refine ⟨rfl, ?_⟩
  have hnil : bytes bufPtr [] = emp := by
    rw [← byteArr_eq_bytes bufPtr [] (by decide), byteArr_nil]
  rw [hnil, List.length_nil, ptr_add_zero, Nat.sub_zero]
  fperm h0

public theorem stepV3BufState_ovf_append {bufPtr : BitVec 64} {cap : Nat} {bs xs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepV3BufState bufPtr cap stepV3Ovf bs ⋆ R) m) :
    (StepV3BufState bufPtr cap stepV3Ovf (bs ++ xs) ⋆ R) m := by
  refine sep_mono (fun m0 h0 => ?_) hm
  unfold StepV3BufState at h0 ⊢
  rcases h0 with ⟨hCap, hBody⟩
  refine ⟨hCap, ?_⟩
  split at hBody
  · exfalso
    have h1 := congrArg BitVec.toNat hBody.1
    have hMax : stepV3MaxCap = 0x0FFFFFFFFFFFFFFF := rfl
    have hOvf : stepV3Ovf.toNat = 0xFFFFFFFFFFFFFFFF := rfl
    rw [hOvf, stepV3_bv64_ofNat_toNat (by omega)] at h1; omega
  · rename_i hGt
    rw [ite_eq_right (by simp; omega)]
    exact hBody

public theorem stepV3BufState_to_ovf {bufPtr : BitVec 64} {cap : Nat} {pos : BitVec 64}
    {bs xs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hGt : cap < (bs ++ xs).length)
    (hm : (StepV3BufState bufPtr cap pos bs ⋆ R) m) :
    (StepV3BufState bufPtr cap stepV3Ovf (bs ++ xs) ⋆ R) m := by
  refine sep_mono (fun m0 h0 => ?_) hm
  unfold StepV3BufState at h0 ⊢
  rcases h0 with ⟨hCap, hBody⟩
  refine ⟨hCap, ?_⟩
  rw [ite_eq_right (by omega)]
  refine ⟨rfl, ?_⟩
  split at hBody
  · rename_i hLe
    have h1 : (region bufPtr bs.length ⋆
        region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) m0 :=
      sep_mono (fun _ hx => bytes_to_region hx) hBody.2
    have hMax : stepV3MaxCap = 0x0FFFFFFFFFFFFFFF := rfl
    rwa [region_merge_of_sum (n := cap) rfl (by omega) (by omega)] at h1
  · exact hBody.2

public theorem stepV3BufState_active_elim {bufPtr : BitVec 64} {cap : Nat} {pos : BitVec 64}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hNe : pos ≠ stepV3Ovf)
    (hm : (StepV3BufState bufPtr cap pos bs ⋆ R) m) :
    cap ≤ stepV3MaxCap ∧ bs.length ≤ cap ∧ pos = BitVec.ofNat 64 bs.length ∧
    (bytes bufPtr bs ⋆
      region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hCap, hBody⟩, hR⟩
  split at hBody
  · rename_i hLe
    refine ⟨hCap, hLe, hBody.1, ?_⟩
    have hFull : ((bytes bufPtr bs ⋆
        region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hBody.2, hR⟩
    fperm hFull
  · exfalso; exact hNe hBody.1

public theorem stepV3BufState_active_intro {bufPtr : BitVec 64} {cap : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : cap ≤ stepV3MaxCap) (hLe : bs.length ≤ cap)
    (hm : (bytes bufPtr bs ⋆
      region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆ R) m) :
    (StepV3BufState bufPtr cap (BitVec.ofNat 64 bs.length) bs ⋆ R) m := by
  have h1 : ((bytes bufPtr bs ⋆
      region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⋆ R) m := by fperm hm
  refine sep_mono (fun m0 h0 => ?_) h1
  unfold StepV3BufState
  exact ⟨hCap, by rw [ite_eq_left hLe]; exact ⟨rfl, h0⟩⟩

public theorem stepV3BufState_extract_ovf {bufPtr : BitVec 64} {cap : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepV3BufState bufPtr cap stepV3Ovf bs ⋆ R) m) :
    cap < bs.length ∧ (region bufPtr cap ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hCap, hBody⟩, hR⟩
  split at hBody
  · exfalso
    have h1 := congrArg BitVec.toNat hBody.1
    have hMax : stepV3MaxCap = 0x0FFFFFFFFFFFFFFF := rfl
    have hOvf : stepV3Ovf.toNat = 0xFFFFFFFFFFFFFFFF := rfl
    rw [hOvf, stepV3_bv64_ofNat_toNat (by omega)] at h1; omega
  · rename_i hGt
    exact ⟨by omega, sep_iff.mpr ⟨m1, m2, hu, hd, hBody.2, hR⟩⟩

public theorem stepV3_wp_store_u8_region_front {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {a : BitVec 64} {n : Nat} {b : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hFit : n + 1 ≤ 2 ^ 64)
    (hm : (region a (n + 1) ⋆ R) m)
    (hk : ∀ m', (bytes a [b] ⋆ region (a + 1#64) n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i8) (Arg.var b.toBitVec) (Arg.var a) k) m := by
  have hsp : (region a 1 ⋆ (region (a + 1#64) n ⋆ R)) m := by
    have h1 : ((region a 1 ⋆ region (a + 1#64) n) ⋆ R) m := by
      have heq := region_split (a := a) (n1 := 1) (n2 := n) (by omega)
      rw [show 1 + n = n + 1 by omega] at heq; rw [← heq]; exact hm
    fperm h1
  obtain ⟨bs1, hbs1Len, hbs1⟩ := region_to_byteArr_frame (by decide) hsp
  rcases bs1 with _ | ⟨oldB, _ | _⟩ <;> try (simp at hbs1Len; done)
  rw [byteArr_cons, byteArr_nil] at hbs1
  have hcell : (cell (t := i8) a oldB.toBitVec ⋆ (region (a + 1#64) n ⋆ R)) m := by fperm hbs1
  have hst := store_cell (t := i8) (a := a) (v0 := oldB.toBitVec) (v := b.toBitVec)
    (by decide) hcell
  refine ⟨hst.1, ?_⟩
  dsimp only [Arg.val]
  apply hk
  have h1 : (byteArr a [b] ⋆ (region (a + 1#64) n ⋆ R)) (storeMem m i8 a b.toBitVec) := by
    rw [byteArr_cons, byteArr_nil]; have hst2 := hst.2; fperm hst2
  have h2 := byteArr_to_bytes_frame (by simp) h1; fperm h2

public theorem stepV3_wp_store_u8_region_back {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {a : BitVec 64} {n : Nat} {b : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hFit : n + 1 ≤ 2 ^ 64)
    (hm : (region a (n + 1) ⋆ R) m)
    (hk : ∀ m', (region a n ⋆ bytes (a + BitVec.ofNat 64 n) [b] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i8) (Arg.var b.toBitVec)
      (Arg.var (a + BitVec.ofNat 64 n)) k) m := by
  have hsp : (region (a + BitVec.ofNat 64 n) 1 ⋆ (region a n ⋆ R)) m := by
    have h1 : ((region a n ⋆ region (a + BitVec.ofNat 64 n) 1) ⋆ R) m := by
      rw [← region_split (a := a) (n1 := n) (n2 := 1) hFit]; exact hm
    fperm h1
  obtain ⟨bs1, hbs1Len, hbs1⟩ := region_to_byteArr_frame (by decide) hsp
  rcases bs1 with _ | ⟨oldB, _ | _⟩ <;> try (simp at hbs1Len; done)
  rw [byteArr_cons, byteArr_nil] at hbs1
  have hcell : (cell (t := i8) (a + BitVec.ofNat 64 n) oldB.toBitVec ⋆
      (region a n ⋆ R)) m := by fperm hbs1
  have hst := store_cell (t := i8) (a := a + BitVec.ofNat 64 n) (v0 := oldB.toBitVec)
    (v := b.toBitVec) (by decide) hcell
  refine ⟨hst.1, ?_⟩
  dsimp only [Arg.val]
  apply hk
  have h1 : (byteArr (a + BitVec.ofNat 64 n) [b] ⋆ (region a n ⋆ R))
      (storeMem m i8 (a + BitVec.ofNat 64 n) b.toBitVec) := by
    rw [byteArr_cons, byteArr_nil]; have hst2 := hst.2; fperm hst2
  have h2 := byteArr_to_bytes_frame (by simp) h1; fperm h2

public theorem stepV3_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem stepV3_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem stepV3_loadVal_in_frame {P R : Mem 64 → Prop} {m : Mem 64} {t : Ty}
    {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ R) m) (h : ∀ m0, P m0 → loadVal m0 t a = some v) :
    loadVal m t a = some v := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact loadVal_frame (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩) (h m1 h1)

public theorem stepV3Vec3At_in_frame {p : BitVec 64} {v : StepV3Vec3Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (StepV3Vec3At p v ⋆ R) m) :
    StepV3Vec3At p v m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hx, hy, hz, lx, ly, lz⟩, h2⟩
  have hEq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩
  exact ⟨hx, hy, hz, loadVal_frame hEq lx, loadVal_frame hEq ly, loadVal_frame hEq lz⟩

public theorem stepV3FrameAt_in_frame {p : BitVec 64} {fr : StepV3FrameModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (StepV3FrameAt p fr ⋆ R) m) :
    StepV3FrameAt p fr m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨ho, ha, hr⟩, h2⟩
  have hEq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩
  have liftV : ∀ {q : BitVec 64} {v : StepV3Vec3Model},
      StepV3Vec3At q v m1 → StepV3Vec3At q v m := fun h =>
    ⟨h.1, h.2.1, h.2.2.1, loadVal_frame hEq h.2.2.2.1,
      loadVal_frame hEq h.2.2.2.2.1, loadVal_frame hEq h.2.2.2.2.2⟩
  exact ⟨liftV ho, liftV ha, liftV hr⟩

public theorem stepV3SceneAt_in_frame {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (StepV3SceneAt descPtr sc ⋆ R) m) :
    StepV3SceneAt descPtr sc m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hSc, h2⟩
  have hEq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩
  rcases hSc with ⟨hFl, hVl, hCl, hKl, hP2l, hPcl, hEl, hHl, hLl, hFcl, hShl, hSoll,
    vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    lvP, lnv, lcP, lnc, lkP, lnk, lp2P, lnp2, lpcP, lnpc, leP, lne,
    lhP, lnh, llP, lnl, lfP, lnf, lshP, lnsh, lsolP, lnsol, lfl,
    hVa, hCa, hKa, hP2a, hPca, hEa, hHa, hLa, hFa, hSha, hSola⟩
  have liftL : ∀ {t : Ty} {a : BitVec 64} {v : Val t},
      loadVal m1 t a = some v → loadVal m t a = some v :=
    fun h => loadVal_frame hEq h
  have liftV : ∀ {q : BitVec 64} {v : StepV3Vec3Model},
      StepV3Vec3At q v m1 → StepV3Vec3At q v m := fun h =>
    ⟨h.1, h.2.1, h.2.2.1, liftL h.2.2.2.1, liftL h.2.2.2.2.1, liftL h.2.2.2.2.2⟩
  have liftF : ∀ {q : BitVec 64} {fr : StepV3FrameModel},
      StepV3FrameAt q fr m1 → StepV3FrameAt q fr m := fun h =>
    ⟨liftV h.1, liftV h.2.1, liftV h.2.2⟩
  refine ⟨hFl, hVl, hCl, hKl, hP2l, hPcl, hEl, hHl, hLl, hFcl, hShl, hSoll,
    vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    liftL lvP, liftL lnv, liftL lcP, liftL lnc, liftL lkP, liftL lnk,
    liftL lp2P, liftL lnp2, liftL lpcP, liftL lnpc, liftL leP, liftL lne,
    liftL lhP, liftL lnh, liftL llP, liftL lnl, liftL lfP, liftL lnf,
    liftL lshP, liftL lnsh, liftL lsolP, liftL lnsol, liftL lfl,
    fun hne => ⟨(hVa hne).1, fun i hi => by
      have h := (hVa hne).2 i hi; exact ⟨h.1, liftL h.2.1, liftV h.2.2⟩⟩,
    fun hne => ⟨(hCa hne).1, fun i hi => by
      have h := (hCa hne).2 i hi; exact ⟨h.1, liftV h.2.1, liftL h.2.2⟩⟩,
    fun hne => ⟨(hKa hne).1, fun i hi => by
      have h := (hKa hne).2 i hi; exact ⟨h.1, h.2.1, liftL h.2.2.1, liftL h.2.2.2⟩⟩,
    fun hne => ⟨(hP2a hne).1, fun i hi => by
      have h := (hP2a hne).2 i hi; exact ⟨h.1, h.2.1, liftL h.2.2.1, liftL h.2.2.2⟩⟩,
    fun hne => ⟨(hPca hne).1, fun i hi => by
      have h := (hPca hne).2 i hi
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    fun hne => ⟨(hEa hne).1, fun i hi => by
      have h := (hEa hne).2 i hi
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftF h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    fun hne => ⟨(hHa hne).1, fun i hi => by
      have h := (hHa hne).2 i hi
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    fun hne => ⟨(hLa hne).1, fun i hi => by
      have h := (hLa hne).2 i hi
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, liftL h.2.2.2.2.1, liftL h.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2⟩⟩,
    fun hne => ⟨(hFa hne).1, fun i hi => by
      have h := (hFa hne).2 i hi
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftF h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    fun hne => ⟨(hSha hne).1, fun i hi => by
      have h := (hSha hne).2 i hi
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        liftL h.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.1,
        liftL h.2.2.2.2.2.2.2.2.1, liftL h.2.2.2.2.2.2.2.2.2⟩⟩,
    fun hne => ⟨(hSola hne).1, fun i hi => by
      have h := (hSola hne).2 i hi
      exact ⟨h.1, h.2.1, h.2.2.1, liftL h.2.2.2.1, liftL h.2.2.2.2.1, liftL h.2.2.2.2.2⟩⟩⟩

public theorem stepV3ScenePtrsOk_in_frame {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (StepV3ScenePtrsOk descPtr sc ⋆ R) m) :
    StepV3ScenePtrsOk descPtr sc m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hP, h2⟩
  have hEq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩
  rcases hP with ⟨vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    lv, hv, lc, hc, lk, hk, lp2, hp2, lpc, hpc, le, he,
    lh, hh, ll, hl, lf, hf, lsh, hsh, lsol, hsol⟩
  have liftL : ∀ {t : Ty} {a : BitVec 64} {v : Val t},
      loadVal m1 t a = some v → loadVal m t a = some v :=
    fun h => loadVal_frame hEq h
  exact ⟨vP, cP, kP, p2P, pcP, eP, hP, lP, fP, shP, solP,
    liftL lv, hv, liftL lc, hc, liftL lk, hk, liftL lp2, hp2, liftL lpc, hpc,
    liftL le, he, liftL lh, hh, liftL ll, hl, liftL lf, hf, liftL lsh, hsh, liftL lsol, hsol⟩

public theorem stepV3SceneLiveAt_in_frame {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m) :
    StepV3SceneLiveAt descPtr sc m :=
  ⟨stepV3SceneAt_in_frame (sep_mono (fun _ h => h.1) hm),
   stepV3ScenePtrsOk_in_frame (sep_mono (fun _ h => h.2) hm)⟩

public theorem stepV3SceneLiveAt_to_sceneAt {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m) :
    (StepV3SceneAt descPtr sc ⋆ R) m :=
  sep_mono (fun _ h => h.1) hm

/-- Freeze/thaw helpers for read-only `StepV3SceneLiveAt` across buffer mutations. -/
public theorem stepV3Scene_freeze {P R : Mem 64 → Prop} {descPtr : BitVec 64}
    {sc : StepV3SceneModel} {m : Mem 64} (hm : (P ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m) :
    ∃ mSc : Mem 64, StepV3SceneLiveAt descPtr sc mSc ∧ (P ⋆ (Eq mSc ⋆ R)) m := by
  have h1 : (StepV3SceneLiveAt descPtr sc ⋆ (P ⋆ R)) m := by fperm hm
  obtain ⟨mSc, hmSc, hEq⟩ := sep_extract_eq2 h1
  exact ⟨mSc, hmSc, by fperm hEq⟩

public theorem stepV3Scene_thaw {P R : Mem 64 → Prop} {descPtr : BitVec 64}
    {sc : StepV3SceneModel} {mSc m : Mem 64} (hmSc : StepV3SceneLiveAt descPtr sc mSc)
    (hm : (P ⋆ (Eq mSc ⋆ R)) m) : (P ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m := by
  have h1 : (Eq mSc ⋆ (P ⋆ R)) m := by fperm hm
  have h2 : (StepV3SceneLiveAt descPtr sc ⋆ (P ⋆ R)) m := sep_eq_subst hmSc h1
  fperm h2

public theorem stepV3_load_from_frozen {P R : Mem 64 → Prop} {mSc m : Mem 64} {t : Ty}
    {a : BitVec 64} {v : Val t} (hm : (P ⋆ (Eq mSc ⋆ R)) m) (h : loadVal mSc t a = some v) :
    loadVal m t a = some v :=
  loadVal_frame (by fperm hm : (Eq mSc ⋆ (P ⋆ R)) m) h

public theorem stepV3RangeBytes_prefix_exists {i n : Nat} (hle : i ≤ n)
    (f : Nat → List UInt8) :
    ∃ rest : List UInt8, stepV3RangeBytes n f = stepV3RangeBytes i f ++ rest := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact ⟨[], by simp [stepV3RangeBytes]⟩
  | succ k ih =>
    by_cases hEq : i = k + 1
    · subst hEq; exact ⟨[], by simp⟩
    · obtain ⟨rest, hR⟩ := ih (by omega)
      rw [stepV3RangeBytes_succ, hR, List.append_assoc]
      exact ⟨rest ++ f k, rfl⟩

public theorem stepV3BufState_ovf_range {bufPtr : BitVec 64} {cap i n : Nat}
    {emitted : List UInt8} {f : Nat → List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    (hle : i ≤ n)
    (hm : (StepV3BufState bufPtr cap stepV3Ovf (emitted ++ stepV3RangeBytes i f) ⋆ P ⋆ R) m) :
    (StepV3BufState bufPtr cap stepV3Ovf (emitted ++ stepV3RangeBytes n f) ⋆ P ⋆ R) m := by
  obtain ⟨rest, hEq⟩ := stepV3RangeBytes_prefix_exists hle f
  rw [hEq, ← List.append_assoc]
  have h1 : (StepV3BufState bufPtr cap stepV3Ovf
      (emitted ++ stepV3RangeBytes i f) ⋆ (P ⋆ R)) m := by
    fperm hm
  have h2 := stepV3BufState_ovf_append (xs := rest) h1
  fperm h2

#assert_std3 stepV3ChunkBytesLE_length
#assert_std3 stepV3ChunkBytesLE_succ_right
#assert_std3 stepV3DecFixedBytes_length
#assert_std3 stepV3DecFixedBytes_succ_left
#assert_std3 stepV3DecNatLen_bounds
#assert_std3 stepV3DecNatLenAux_step
#assert_std3 stepV3DecNatBytes_length
#assert_std3 stepV3DecNatBytes_zero
#assert_std3 stepV3_bv32_zext64_toNat
#assert_std3 stepV3_bv64_ofNat_toNat
#assert_std3 stepV3_bv64_ofInt_toInt
#assert_std3 stepV3_bv64_neg_toNat_eq_natAbs
#assert_std3 stepV3_bv64_nonneg_toNat_eq_natAbs
#assert_std3 stepV3_bv64_mul_eq
#assert_std3 stepV3_bv64_add_toNat
#assert_std3 stepV3_bv64_sub_toNat
#assert_std3 stepV3_bv64_div_rem_toNat
#assert_std3 stepV3_bv64_shr8_toNat
#assert_std3 stepV3_bv64_and_ff_setWidth8
#assert_std3 stepV3BufState_init
#assert_std3 stepV3BufState_ovf_append
#assert_std3 stepV3BufState_to_ovf
#assert_std3 stepV3BufState_active_elim
#assert_std3 stepV3BufState_active_intro
#assert_std3 stepV3BufState_extract_ovf
#assert_std3 stepV3_wp_store_u8_region_front
#assert_std3 stepV3_wp_store_u8_region_back
#assert_std3 stepV3_wp_load64
#assert_std3 stepV3_wp_load32
#assert_std3 stepV3_loadVal_in_frame
#assert_std3 stepV3Vec3At_in_frame
#assert_std3 stepV3FrameAt_in_frame
#assert_std3 stepV3SceneAt_in_frame
#assert_std3 stepV3ScenePtrsOk_in_frame
#assert_std3 stepV3SceneLiveAt_in_frame
#assert_std3 stepV3SceneLiveAt_to_sceneAt
#assert_std3 stepV3Scene_freeze
#assert_std3 stepV3Scene_thaw
#assert_std3 stepV3_load_from_frozen
#assert_std3 stepV3RangeBytes_prefix_exists
#assert_std3 stepV3BufState_ovf_range

end LeanQbe.T.Examples.BRep.Proofs
