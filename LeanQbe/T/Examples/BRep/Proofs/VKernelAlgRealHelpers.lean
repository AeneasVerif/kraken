/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Grind
import Init.Grind.Ordered.Rat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Helper Combinators & Math Bridges for Layer 2 `VkAlgReal` WPs (`VKernelAlgRealHelpers.lean`)

Split from `VKernelAlgRealWp.lean` to keep every module well below the 2,500 LOC ceiling.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Src.VKernelAlg LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Mathematical Bridges for Bisection, Refinement, & Comparison -/

section VkRlCRealMath

private noncomputable def vkRlPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkRlPowNC x n

private noncomputable def vkRlZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkRlPowNC x n
  | .negSucc n => (vkRlPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkRlPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkRlZPowNC⟩

private theorem vkRl_zpow_neg (a : CReal) (n : Int) :
    vkRlZPowNC a (-n) = (vkRlZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkRlPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkRlPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkRlPowNC a n)
  zpow_neg := vkRl_zpow_neg

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where
  lt_iff := vkAlg_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

public theorem vkReal_rat_valid {st : VkAlgArenaState} {q : VkAlgRatModel}
    (hIn : VkAlgRatInArena st q) : (q.toRat st.limbs).Valid := by
  unfold VkAlgRatModel.toRat VkAlgRat.Valid
  exact (vkAlgNumVal_gt_zero_iff hIn.2.1.2).mpr ⟨hIn.2.2.1, hIn.2.2.2⟩

public theorem vkReal_rat_zeroPad (limbs : List Nat) (q : VkAlgRatModel) :
    (⟨{ q.num with pad := 0 }, { q.den with pad := 0 }⟩ : VkAlgRatModel).toRat limbs =
      q.toRat limbs := by
  unfold VkAlgRatModel.toRat; rw [vkAlgNumVal_zeroPad, vkAlgNumVal_zeroPad]

public theorem vkReal_rat_extends {st st' : VkAlgArenaState} {q : VkAlgRatModel}
    (hWf : st.Wf) (hWf' : st'.Wf) (hExt : st.Extends st') (hIn : VkAlgRatInArena st q) :
    q.toRat st'.limbs = q.toRat st.limbs := by
  unfold VkAlgRatModel.toRat
  rw [(vkAlgNumInArena_extends hWf hWf' hExt hIn.1).2,
    (vkAlgNumInArena_extends hWf hWf' hExt hIn.2.1).2]

public theorem vkReal_bv_ofInt_inj {a b : Int}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

public theorem vkReal_bv_ofInt_slt0 {c : Int} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    (BitVec.ofInt 64 c).slt 0#64 ↔ c < 0 := by
  rcases hc with rfl | rfl | rfl <;> decide

public theorem vkReal_bv_ofInt_sgt0 {c : Int} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    (0#64 : BitVec 64).slt (BitVec.ofInt 64 c) ↔ 0 < c := by
  rcases hc with rfl | rfl | rfl <;> decide

public theorem vkReal_ratCmp_real {ra rb : VkAlgRat} (ha : ra.Valid) (hb : rb.Valid) :
    vkAlgRatCmp ra rb = vkAlgRealSign (vkAlgRatToReal ra - vkAlgRatToReal rb) := by
  have hda : (0 : CReal) < CReal.ofRat (ra.den : Rat) := vkAlg_ofInt_pos ha
  have hdb : (0 : CReal) < CReal.ofRat (rb.den : Rat) := vkAlg_ofInt_pos hb
  have hdaNe : CReal.ofRat (ra.den : Rat) ≠ 0 := hda.2.symm
  have hdbNe : CReal.ofRat (rb.den : Rat) ≠ 0 := hdb.2.symm
  have hinvP : (0 : CReal) < (CReal.ofRat (ra.den : Rat))⁻¹ * (CReal.ofRat (rb.den : Rat))⁻¹ := by
    have := vkAlg_mul_lt_of_pos_right (vkAlg_inv_pos hda) (vkAlg_inv_pos hdb)
    rwa [CReal.zero_mul] at this
  have hdiffEq : vkAlgRatToReal ra - vkAlgRatToReal rb =
      CReal.ofRat ((ra.num * rb.den - rb.num * ra.den : Int) : Rat) *
        ((CReal.ofRat (ra.den : Rat))⁻¹ * (CReal.ofRat (rb.den : Rat))⁻¹) := by
    unfold vkAlgRatToReal
    rw [vkAlg_ofInt_sub, vkAlg_ofInt_mul, vkAlg_ofInt_mul]
    grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdaNe, CReal.mul_inv_cancel hdbNe]
  unfold vkAlgRatCmp vkAlgIntSign vkAlgRealSign
  rw [hdiffEq]
  by_cases hneg : ra.num * rb.den - rb.num * ra.den < 0
  · have h1 : CReal.ofRat ((ra.num * rb.den - rb.num * ra.den : Int) : Rat) < 0 := by
      have hp := vkAlg_ofInt_pos (z := -(ra.num * rb.den - rb.num * ra.den)) (by omega)
      have hs := vkAlg_ofInt_sub 0 (ra.num * rb.den - rb.num * ra.den)
      simp only [Int.zero_sub] at hs; rw [hs] at hp; change (0 : CReal) < (0 : CReal) - _ at hp
      grind
    have hmul := vkAlg_mul_lt_of_pos_right h1 hinvP; rw [CReal.zero_mul] at hmul
    have hng : ¬ ((0 : CReal) <
        CReal.ofRat ((ra.num * rb.den - rb.num * ra.den : Int) : Rat) *
          ((CReal.ofRat (ra.den : Rat))⁻¹ * (CReal.ofRat (rb.den : Rat))⁻¹)) :=
      fun h => hmul.2 (CReal.le_antisymm hmul.1 h.1)
    rw [ite_eq_left hneg, ite_eq_right hng, ite_eq_left hmul]
  · by_cases hpos : 0 < ra.num * rb.den - rb.num * ra.den
    · have hmul := vkAlg_mul_lt_of_pos_right (vkAlg_ofInt_pos hpos) hinvP
      rw [CReal.zero_mul] at hmul
      rw [ite_eq_right hneg, ite_eq_left hpos, ite_eq_left hmul]
    · have hz : ra.num * rb.den - rb.num * ra.den = 0 := by omega
      rw [ite_eq_right hneg, ite_eq_right hpos, hz]
      have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
      have h00 : ¬ ((0 : CReal) < (0 : CReal)) := fun h => h.2 rfl
      rw [h0, CReal.zero_mul, ite_eq_right h00, ite_eq_right h00]

public theorem vkReal_eval_sgn_real (p : List Int) {q : VkAlgRat} (hq : q.Valid) :
    vkAlgIntSign (vkAlgEvalPoly1Hom p q.num q.den) =
      vkAlgRealSign (vkAlgEvalPoly1Real p (vkAlgRatToReal q)) := by
  rcases vkAlg_poly1_eval_rat_sgn_exact p q hq with ⟨hs, hp⟩ | ⟨hs, hn⟩ | ⟨hs, hz⟩
  · rw [hs]; unfold vkAlgRealSign; simp [hp]
  · rw [hs]; unfold vkAlgRealSign
    have hng : ¬ ((0 : CReal) < vkAlgEvalPoly1Real p (vkAlgRatToReal q)) := fun h =>
      hn.2 (CReal.le_antisymm hn.1 h.1)
    simp [hng, hn]
  · rw [hs]; unfold vkAlgRealSign; rw [hz]
    simp [show ¬ ((0 : CReal) < 0) by intro h; exact h.2 rfl]

public theorem vkReal_rat_scale_eq {n d k : Int} (hd : 0 < d) (hk : 0 < k) :
    vkAlgRatToReal ⟨n * k, d * k⟩ = vkAlgRatToReal ⟨n, d⟩ := by
  unfold vkAlgRatToReal
  have hdNe : CReal.ofRat (d : Rat) ≠ 0 := (vkAlg_ofInt_pos hd).2.symm
  have hkNe : CReal.ofRat (k : Rat) ≠ 0 := (vkAlg_ofInt_pos hk).2.symm
  have hdkNe : CReal.ofRat (d : Rat) * CReal.ofRat (k : Rat) ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hdNe hkNe
  rw [vkAlg_ofInt_mul, vkAlg_ofInt_mul]
  grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdNe, CReal.mul_inv_cancel hkNe,
    CReal.mul_inv_cancel hdkNe]

public theorem vkReal_rat_dbl_eq {n d : Int} (hd : 0 < d) :
    vkAlgRatToReal ⟨n + n, d + d⟩ = vkAlgRatToReal ⟨n, d⟩ := by
  have h1 : n + n = n * 2 := by omega
  have h2 : d + d = d * 2 := by omega
  rw [h1, h2]; exact vkReal_rat_scale_eq hd (by omega)

public theorem vkReal_mid_val {n1 n2 d : Int} (hd : 0 < d) :
    vkAlgRatToReal ⟨n1 + n2, d + d⟩ =
      (vkAlgRatToReal ⟨n1, d⟩ + vkAlgRatToReal ⟨n2, d⟩) / (2 : CReal) := by
  unfold vkAlgRatToReal
  have hdNe : CReal.ofRat (d : Rat) ≠ 0 := (vkAlg_ofInt_pos hd).2.symm
  have h2Ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have h2d : d + d = d * 2 := by omega
  have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  have hd2Ne : CReal.ofRat (d : Rat) * (2 : CReal) ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hdNe h2Ne
  rw [h2d, vkAlg_ofInt_add, vkAlg_ofInt_mul, h2c]
  grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdNe, CReal.mul_inv_cancel h2Ne,
    CReal.mul_inv_cancel hd2Ne]

public theorem vkReal_realSign_eq_iff {x : CReal} :
    (vkAlgRealSign x = -1 ↔ x < 0) ∧ (vkAlgRealSign x = 0 ↔ x = 0) ∧
    (vkAlgRealSign x = 1 ↔ (0 : CReal) < x) := by
  unfold vkAlgRealSign
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · split at h; · omega
    · split at h; · assumption
      · omega
  · have hng : ¬ ((0 : CReal) < x) := fun hp => h.2 (CReal.le_antisymm h.1 hp.1)
    simp [hng, h]
  · split at h; · omega
    · split at h; · omega
      · rcases CReal.le_total x 0 with hle | hge
        · exact Classical.byContradiction fun hne => by rename_i h1 h2; exact h2 ⟨hle, hne⟩
        · exact Classical.byContradiction fun hne => by
            rename_i h1 h2; exact h1 ⟨hge, Ne.symm hne⟩
  · subst h; simp [show ¬ ((0 : CReal) < 0) by intro h; exact h.2 rfl]
  · split at h; · assumption
    · split at h <;> omega
  · simp [h]

public theorem vkReal_pow2_pos (n : Nat) : (0 : CReal) < vkAlgRealPow (2 : CReal) n :=
  vkAlg_realPow_pos vkAlg_zero_lt_two n

public theorem vkReal_pow2_mono {a b : Nat} (hle : a ≤ b) :
    vkAlgRealPow (2 : CReal) a ≤ vkAlgRealPow (2 : CReal) b := by
  induction hle with
  | refl => exact CReal.le_refl _
  | @step m _ ih =>
    have h1 : (1 : CReal) ≤ (2 : CReal) := by
      have h12 : (1 : CReal) + (1 : CReal) = (2 : CReal) := (vkAlg_ofInt_add 1 1).symm
      have h01 : (0 : CReal) < (1 : CReal) := vkAlg_ofInt_pos (z := 1) (by omega)
      have h := CReal.add_le_add_right (1 : CReal) h01.1
      rwa [CReal.zero_add, h12] at h
    have hp := vkReal_pow2_pos m
    have h2 : vkAlgRealPow (2 : CReal) m ≤ (2 : CReal) * vkAlgRealPow (2 : CReal) m := by
      have := CReal.mul_le_mul_of_nonneg_right h1 hp.1; rwa [CReal.one_mul] at this
    exact CReal.le_trans ih h2

public theorem vkReal_div_pow2_mono {d : CReal} {a b : Nat} (hd : 0 ≤ d) (hle : a ≤ b) :
    d / vkAlgRealPow (2 : CReal) b ≤ d / vkAlgRealPow (2 : CReal) a := by
  have ha := vkReal_pow2_pos a; have hb := vkReal_pow2_pos b
  have haNe := ha.2.symm; have hbNe := hb.2.symm
  have h1 := CReal.mul_le_mul_of_nonneg_left (vkReal_pow2_mono hle) hd
  have hinv := vkAlg_mul_lt_of_pos_right (vkAlg_inv_pos ha) (vkAlg_inv_pos hb)
  rw [CReal.zero_mul] at hinv
  have h2 := CReal.mul_le_mul_of_nonneg_right h1 hinv.1
  grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel haNe, CReal.mul_inv_cancel hbNe]

public theorem vkReal_div_pow2_succ (d : CReal) (k : Nat) :
    (d / vkAlgRealPow (2 : CReal) k) / (2 : CReal) = d / vkAlgRealPow (2 : CReal) (k + 1) := by
  have h2Ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have hkNe : vkAlgRealPow (2 : CReal) k ≠ 0 := (vkReal_pow2_pos k).2.symm
  have hskNe : (2 : CReal) * vkAlgRealPow (2 : CReal) k ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim h2Ne hkNe
  change (d / vkAlgRealPow (2 : CReal) k) / (2 : CReal) =
    d / ((2 : CReal) * vkAlgRealPow (2 : CReal) k)
  grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne, CReal.mul_inv_cancel hkNe,
    CReal.mul_inv_cancel hskNe]

@[expose] public def VkRealRefineInv (p : List Int) (lo0 hi0 lo hi : VkAlgRat) (slo : Int)
    (it : Nat) : Prop :=
  (vkAlgRatToReal lo < vkAlgRatToReal hi →
    slo = vkAlgRealSign (vkAlgEvalPoly1Real p (vkAlgRatToReal lo))) ∧
  ∀ α : CReal, vkAlgIsoBracket p lo0 hi0 α →
    vkAlgIsoBracket p lo hi α ∧
    vkAlgRatToReal lo0 ≤ vkAlgRatToReal lo ∧
    vkAlgRatToReal hi ≤ vkAlgRatToReal hi0 ∧
    vkAlgRatToReal hi - vkAlgRatToReal lo ≤
      (vkAlgRatToReal hi0 - vkAlgRatToReal lo0) / vkAlgRealPow (2 : CReal) it

public theorem vkReal_refine_inv_init {p : List Int} {lo0 hi0 : VkAlgRat} {slo : Int}
    (hslo : slo = vkAlgRealSign (vkAlgEvalPoly1Real p (vkAlgRatToReal lo0))) :
    VkRealRefineInv p lo0 hi0 lo0 hi0 slo 0 :=
  ⟨fun _ => hslo, fun _ hiso =>
    ⟨hiso, CReal.le_refl _, CReal.le_refl _, by
      change _ ≤ (vkAlgRatToReal hi0 - vkAlgRatToReal lo0) / (1 : CReal)
      rw [CReal.div_eq_mul_inv, show (1 : CReal)⁻¹ = (1 : CReal) by
        grind [CReal.mul_inv_cancel CReal.one_ne_zero], CReal.mul_one]
      exact CReal.le_refl _⟩⟩

public theorem vkReal_refine_inv_step {p : List Int} {lo0 hi0 lo hi lo' hi' : VkAlgRat}
    {slo : Int} {it : Nat}
    (hloV : lo.Valid) (hhiV : hi.Valid) (hlo'V : lo'.Valid) (hhi'V : hi'.Valid)
    (hLt : vkAlgRatToReal lo < vkAlgRatToReal hi)
    (hPrev : VkRealRefineInv p lo0 hi0 lo hi slo it)
    (hStep : vkAlgBisectStepVal p lo hi slo lo' hi') :
    VkRealRefineInv p lo0 hi0 lo' hi' slo (it + 1) := by
  have hSloEq : slo = vkAlgRealSign (vkAlgEvalPoly1Real p (vkAlgRatToReal lo)) := hPrev.1 hLt
  refine ⟨fun hLt' => ?_, fun α hiso0 => ?_⟩
  · have hst := hStep; dsimp only [vkAlgBisectStepVal] at hst
    let midR := (vkAlgRatToReal lo + vkAlgRatToReal hi) / (2 : CReal)
    by_cases hsm0 : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = 0
    · obtain ⟨h1, h2⟩ := hst.1 hsm0; rw [h1, h2] at hLt'; exact absurd rfl hLt'.2
    · by_cases hsmS : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = slo
      · obtain ⟨h1, _⟩ := hst.2.1 hsm0 hsmS; rw [h1]; exact hsmS.symm
      · obtain ⟨h1, _⟩ := hst.2.2 hsm0 hsmS; rw [h1]; exact hSloEq
  · obtain ⟨hiso, hlo0Le, hhiLe0, hwidth⟩ := hPrev.2 α hiso0
    obtain ⟨hiso', hloLe', hhi'Le, hhalf⟩ :=
      vkAlg_bisectStepVal_preserves_iso hloV hhiV hlo'V hhi'V hiso hSloEq hStep
    have h2pos := vkAlg_inv_pos vkAlg_zero_lt_two
    have hdivLe : (vkAlgRatToReal hi - vkAlgRatToReal lo) / (2 : CReal) ≤
        (vkAlgRatToReal hi0 - vkAlgRatToReal lo0) / vkAlgRealPow (2 : CReal) (it + 1) := by
      rw [← vkReal_div_pow2_succ]
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      exact CReal.mul_le_mul_of_nonneg_right hwidth h2pos.1
    exact ⟨hiso', CReal.le_trans hlo0Le hloLe', CReal.le_trans hhi'Le hhiLe0,
      CReal.le_trans hhalf hdivLe⟩

public theorem vkReal_refine_early_eq {p : List Int} {lo0 hi0 lo hi : VkAlgRat} {slo : Int}
    {it steps : Nat} (hEq : vkAlgRatToReal lo = vkAlgRatToReal hi)
    (hInv : VkRealRefineInv p lo0 hi0 lo hi slo it) :
    ∀ α : CReal, vkAlgIsoBracket p lo0 hi0 α →
      vkAlgIsoBracket p lo hi α ∧
      vkAlgRatToReal lo0 ≤ vkAlgRatToReal lo ∧ vkAlgRatToReal hi ≤ vkAlgRatToReal hi0 ∧
      vkAlgRatToReal hi - vkAlgRatToReal lo ≤
        (vkAlgRatToReal hi0 - vkAlgRatToReal lo0) / vkAlgRealPow (2 : CReal) steps := by
  intro α hiso0
  obtain ⟨hiso, h1, h2, _⟩ := hInv.2 α hiso0
  have h0Le : (0 : CReal) ≤ vkAlgRatToReal hi0 - vkAlgRatToReal lo0 := by
    have := CReal.le_trans hiso0.2.2.1 hiso0.2.2.2.1; grind
  have hdivNonneg : (0 : CReal) ≤
      (vkAlgRatToReal hi0 - vkAlgRatToReal lo0) / vkAlgRealPow (2 : CReal) steps := by
    rw [CReal.div_eq_mul_inv]
    have := CReal.mul_le_mul_of_nonneg_right h0Le (vkAlg_inv_pos (vkReal_pow2_pos steps)).1
    rwa [CReal.zero_mul] at this
  exact ⟨hiso, h1, h2, by rw [hEq, CReal.sub_self]; exact hdivNonneg⟩

public theorem vkReal_refine_early_slo0 {p : List Int} {lo0 hi0 lo hi : VkAlgRat}
    {it steps : Nat} (hLt : vkAlgRatToReal lo < vkAlgRatToReal hi)
    (hInv : VkRealRefineInv p lo0 hi0 lo hi 0 it) :
    ∀ α : CReal, vkAlgIsoBracket p lo0 hi0 α →
      vkAlgIsoBracket p lo lo α ∧
      vkAlgRatToReal lo0 ≤ vkAlgRatToReal lo ∧ vkAlgRatToReal lo ≤ vkAlgRatToReal hi0 ∧
      vkAlgRatToReal lo - vkAlgRatToReal lo ≤
        (vkAlgRatToReal hi0 - vkAlgRatToReal lo0) / vkAlgRealPow (2 : CReal) steps := by
  have hSlo0 : vkAlgEvalPoly1Real p (vkAlgRatToReal lo) = 0 :=
    vkReal_realSign_eq_iff.2.1.mp (hInv.1 hLt).symm
  intro α hiso0
  obtain ⟨hiso, h1, h2, _⟩ := hInv.2 α hiso0
  have hαEq : vkAlgRatToReal lo = α :=
    hiso.2.2.2.2.2.1 (vkAlgRatToReal lo) (CReal.le_refl _) hLt.1 hSlo0
  have hIsoLo : vkAlgIsoBracket p lo lo α :=
    ⟨hiso.1, hiso.1, hαEq ▸ CReal.le_refl _, hαEq ▸ CReal.le_refl _, hiso.2.2.2.2.1,
      fun r hr1 hr2 _ => by rw [← hαEq]; exact CReal.le_antisymm hr2 hr1, Or.inl rfl⟩
  have h0Le : (0 : CReal) ≤ vkAlgRatToReal hi0 - vkAlgRatToReal lo0 := by
    have := CReal.le_trans hiso0.2.2.1 hiso0.2.2.2.1; grind
  have hdivNonneg : (0 : CReal) ≤
      (vkAlgRatToReal hi0 - vkAlgRatToReal lo0) / vkAlgRealPow (2 : CReal) steps := by
    rw [CReal.div_eq_mul_inv]
    have := CReal.mul_le_mul_of_nonneg_right h0Le (vkAlg_inv_pos (vkReal_pow2_pos steps)).1
    rwa [CReal.zero_mul] at this
  exact ⟨hIsoLo, h1, CReal.le_trans hLt.1 h2, by rw [CReal.sub_self]; exact hdivNonneg⟩

public theorem vkReal_cmp_lt_of_sep {pa pb : List Int} {alo ahi blo bhi : VkAlgRat}
    (hSep : vkAlgRatToReal ahi < vkAlgRatToReal blo) :
    ∀ α β : CReal, vkAlgIsoBracket pa alo ahi α → vkAlgIsoBracket pb blo bhi β →
      (-1 : Int) = vkAlgRealSign (α - β) := by
  intro α β hA hB
  have hlt : α - β < 0 := by
    have h1 := hA.2.2.2.1; have h2 := hB.2.2.1; grind
  exact (vkReal_realSign_eq_iff.1.mpr hlt).symm

public theorem vkReal_cmp_gt_of_sep {pa pb : List Int} {alo ahi blo bhi : VkAlgRat}
    (hSep : vkAlgRatToReal bhi < vkAlgRatToReal alo) :
    ∀ α β : CReal, vkAlgIsoBracket pa alo ahi α → vkAlgIsoBracket pb blo bhi β →
      (1 : Int) = vkAlgRealSign (α - β) := by
  intro α β hA hB
  have hgt : (0 : CReal) < α - β := by
    have h1 := hB.2.2.2.1; have h2 := hA.2.2.1; grind
  exact (vkReal_realSign_eq_iff.2.2.mpr hgt).symm

public theorem vkReal_cmp_eq_of_common_root {pa pb : List Int} {alo ahi blo bhi : VkAlgRat}
    {r : CReal} (hA1 : vkAlgRatToReal alo ≤ r) (hA2 : r ≤ vkAlgRatToReal ahi)
    (hB1 : vkAlgRatToReal blo ≤ r) (hB2 : r ≤ vkAlgRatToReal bhi)
    (hPa0 : vkAlgEvalPoly1Real pa r = 0) (hPb0 : vkAlgEvalPoly1Real pb r = 0) :
    ∀ α β : CReal, vkAlgIsoBracket pa alo ahi α → vkAlgIsoBracket pb blo bhi β →
      (0 : Int) = vkAlgRealSign (α - β) := by
  intro α β hA hB
  have hα := hA.2.2.2.2.2.1 r hA1 hA2 hPa0
  have hβ := hB.2.2.2.2.2.1 r hB1 hB2 hPb0
  rw [← hα, ← hβ, CReal.sub_self]; exact (vkReal_realSign_eq_iff.2.1.mpr rfl).symm

public theorem vkReal_cmp_of_points {pa pb : List Int} {alo ahi blo bhi : VkAlgRat}
    (hAloV : alo.Valid) (hBloV : blo.Valid)
    (hEqA : vkAlgRatToReal alo = vkAlgRatToReal ahi)
    (hEqB : vkAlgRatToReal blo = vkAlgRatToReal bhi) :
    ∀ α β : CReal, vkAlgIsoBracket pa alo ahi α → vkAlgIsoBracket pb blo bhi β →
      vkAlgRatCmp alo blo = vkAlgRealSign (α - β) := by
  intro α β hA hB
  have hα : α = vkAlgRatToReal alo := CReal.le_antisymm (hEqA ▸ hA.2.2.2.1) hA.2.2.1
  have hβ : β = vkAlgRatToReal blo := CReal.le_antisymm (hEqB ▸ hB.2.2.2.1) hB.2.2.1
  rw [hα, hβ]; exact vkReal_ratCmp_real hAloV hBloV

public theorem vkReal_ratCmp_lt_real {ra rb : VkAlgRat} (ha : ra.Valid) (hb : rb.Valid)
    (h : vkAlgRatCmp ra rb = -1) : vkAlgRatToReal ra < vkAlgRatToReal rb := by
  have hn := vkReal_realSign_eq_iff.1.mp ((vkReal_ratCmp_real ha hb).symm.trans h); grind

public theorem vkReal_ratCmp_eq_real {ra rb : VkAlgRat} (ha : ra.Valid) (hb : rb.Valid)
    (h : vkAlgRatCmp ra rb = 0) : vkAlgRatToReal ra = vkAlgRatToReal rb := by
  have h0 := vkReal_realSign_eq_iff.2.1.mp ((vkReal_ratCmp_real ha hb).symm.trans h); grind

public theorem vkReal_ratCmp_gt_real {ra rb : VkAlgRat} (ha : ra.Valid) (hb : rb.Valid)
    (h : vkAlgRatCmp ra rb = 1) : vkAlgRatToReal rb < vkAlgRatToReal ra := by
  have hp := vkReal_realSign_eq_iff.2.2.mp ((vkReal_ratCmp_real ha hb).symm.trans h); grind

end VkRlCRealMath

/-! ## 2. Stack-Slot, Positive-Denominator, & Call-Combinator Helpers -/

@[expose] public def VkSlot8 (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ v : BitVec 64, cell64 p v m

public theorem vk_slot8_of_cell {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkSlot8 p ⋆ R) m := sep_mono (fun _ h => ⟨v, h⟩) hm

public theorem vk_slot8_2 {p1 p2 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ R) m) : (VkSlot8 p1 ⋆ VkSlot8 p2 ⋆ R) m :=
  fperm% (vk_slot8_of_cell (fperm% (vk_slot8_of_cell (fperm% hm : (cell64 p1 v1 ⋆ _) m)) :
    (cell64 p2 v2 ⋆ _) m))

public theorem vk_sep_split_eq {P R : Mem 64 → Prop} {mF : Mem 64} (hmF : (P ⋆ R) mF) :
    ∃ mR, R mR ∧ (P ⋆ Eq mR) mF := by
  obtain ⟨mL, mR, hu, hdj, hL, hR⟩ := sep_iff.mp hmF
  exact ⟨mR, hR, sep_iff.mpr ⟨mL, mR, hu, hdj, hL, rfl⟩⟩

public theorem vk_stack8_of_eq_bytes0 {p : BitVec 64} {P : Mem 64 → Prop} {m m' : Mem 64}
    (hm : P m) (hEq : (Eq m ⋆ bytes p (Int.toBytes 8 (0#64).toInt)) m') :
    (cell64 p 0#64 ⋆ P) m' := by
  obtain ⟨m1, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hEq
  have hc : cell64 p 0#64 m2 := by rw [cell64_eq_cell]; exact hbs
  exact fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hc⟩)

public theorem vk_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp (fperm% hm : (P ⋆ cell64 p v) m_out)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl,
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)⟩,
    hQ m1 hP⟩

public theorem vk_stack8_exit_slot {p : BitVec 64} {P Q : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (VkSlot8 p ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, ⟨v, hv⟩, hP⟩ := sep_iff.mp hm
  exact vk_stack8_exit (sep_iff.mpr ⟨m1, m2, hu, hdj, hv, hP⟩) hQ

public theorem vk_prefix12_to_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm; exact fperm% hm

public theorem vk_limbs_to_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt; exact fperm% hm

public theorem vk_pos_mul {limbs : List Nat} {a b c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hb : VkAlgNumWf limbs b) (hc : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len ∧ c.neg = 0 :=
  (vkAlgNumVal_gt_zero_iff hc).mp (by
    rw [hVal]; exact Int.mul_pos ((vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩)
      ((vkAlgNumVal_gt_zero_iff hb).mpr ⟨hbP, hbN⟩))

public theorem vk_pos_dbl {limbs : List Nat} {a c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hc : VkAlgNumWf limbs c) (haP : 0 < a.len) (haN : a.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a + vkAlgNumVal limbs a) :
    0 < c.len ∧ c.neg = 0 := by
  have hva := (vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩
  exact (vkAlgNumVal_gt_zero_iff hc).mp (by rw [hVal]; omega)

public theorem vk_intSign_cases (z : Int) :
    vkAlgIntSign z = -1 ∨ vkAlgIntSign z = 0 ∨ vkAlgIntSign z = 1 := by
  unfold vkAlgIntSign; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

public theorem vk_ratAt_open {p : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatAt p q ⋆ R) m) : (VkAlgNumAt p q.num ⋆ VkAlgNumAt (p + 32#64) q.den ⋆ R) m := by
  unfold VkAlgRatAt at hm; exact fperm% hm

public theorem vk_ratAt_close {p : BitVec 64} {n d : VkAlgNumModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ VkAlgNumAt (p + 32#64) d ⋆ R) m) :
    (VkAlgRatAt p ⟨n, d⟩ ⋆ R) m := by unfold VkAlgRatAt; exact fperm% hm

public abbrev VkTmp4 (tp : BitVec 64) : Mem 64 → Prop :=
  VkAlgNumSlot (tp + 384#64) ⋆ VkAlgNumSlot (tp + 416#64) ⋆
  VkAlgNumSlot (tp + 448#64) ⋆ VkAlgNumSlot (tp + 480#64)

public theorem vk_p16_wf {ap lp tp : BitVec 64} {st : VkAlgArenaState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgArenaPrefixAt ap lp tp st 16 ⋆ R) m) : st.Wf :=
  (vkAlgArenaLimbsAt_open (fperm% (vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12 hm) :
    (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1

public theorem vk_call_bi_mul_ret_chk {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hValRes, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hValRes hm'

public theorem vk_call_bi_add_chk {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kOk : Tup Val [i64] → Expr Val Cont rs}
    {hc : _} (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      wp Γ Q X (kErr (5#64, ())) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 0#64, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hValRes, hm'⟩ := h1Ok h1
      simp only [show (0#64).toNat % 2 = 1 ↔ False by decide, ↓reduceIte] at hValRes
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hValRes hm'

public theorem vk_call_copy_num {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dstPtr srcPtr : BitVec 64} {n : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (VkAlgNumSlot dstPtr ⋆ R) m) (hRoR : ∀ mR, R mR → VkAlgNumRoAt srcPtr n mR)
    (hk : ∀ m', (VkAlgNumAt dstPtr { n with pad := 0 } ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var dstPtr, Arg.var srcPtr, ()) k) m := by
  apply wp_call_of_spec; apply hCopy
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]; exact ⟨n, R, hm, hRoR, hk⟩

public theorem vk_call_copy_rat {Γ : Env}
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    {dstPtr srcPtr : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (VkAlgRatSlot dstPtr ⋆ R) m) (hRoR : ∀ mR, R mR → VkAlgRatRoAt srcPtr q mR)
    (hk : ∀ m', (VkAlgRatAt dstPtr ⟨{ q.num with pad := 0 }, { q.den with pad := 0 }⟩ ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
      (Arg.var dstPtr, Arg.var srcPtr, ()) k) m := by
  apply wp_call_of_spec; apply hCopyRat
  dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]; exact ⟨q, R, hm, hRoR, hk⟩

public theorem vk_cmp_rat_cmp_p16 {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 outPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hk : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        let c := vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs)
        (c = -1 ∨ c = 0 ∨ c = 1) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         cell64 outPtr (BitVec.ofInt 64 c) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 outPtr oldV ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) k) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply wp_call_of_spec; apply hRatCmp; dsimp only [vals, Arg.val, brepVkAlgRatCmpSpec]
  refine ⟨limbsPtr, tmpPtr, st, qa, qb, oldV, VkTmp4 tmpPtr ⋆ R,
    hInA.1, hInA.2.1, hInB.1, hInB.2.1, fperm% hm12, fun mF hmF => by
      obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkTmp4 tmpPtr ⋆ R) mF)
      have ⟨hA, hB⟩ := hRoR mR hR; exact ⟨vkAlgRatRoAt_lift hmEq hA, vkAlgRatRoAt_lift hmEq hB⟩,
    fun rc st' m' hRc hWf' hExt' hOk hErr => hk rc st' m' (vkAlg_statusOk_of_135 hRc) hWf' hExt'
      (fun h1 => let ⟨_, _, _, _, hm'⟩ := hOk h1
        ⟨vk_intSign_cases _, fperm% (vkAlg_prefix16_close12 (fperm% hm'))⟩)
      (fun hne => fperm% (vkAlg_prefix16_close12 (fperm% (hErr hne))))⟩

public theorem vk_call_rat_cmp_p16_chk {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kOk : Tup Val [i64] → Expr Val Cont rs}
    {hc : _} (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 outPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 outPtr oldV ⋆ R) m' →
      wp Γ Q X (kErr (rc, ())) m')
    (hOk : ∀ (st' : VkAlgArenaState) (m' : Mem 64),
      (vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs) = -1 ∨
       vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs) = 0 ∨
       vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs) = 1) →
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 outPtr (BitVec.ofInt 64 (vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs))) ⋆
       R) m' → wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  apply vk_cmp_rat_cmp_p16 hRatCmp hInA hInB hm hRoR; intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic => have hNe : rc ≠ 1#64 := by assumption
                 exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic => have h1 : rc = 1#64 := by assumption
                 obtain ⟨hC, hm'⟩ := h1Ok h1; rw [h1]; exact hOk st' m' hC hWf' hExt' hm'

public theorem vk_call_eval_p16_chk {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr pPtr xPtr outPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {x : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {kErr kOk : Tup Val [i64] → Expr Val Cont rs} {hc : _}
    (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n) (hInX : VkAlgRatInArena st x)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 outPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR ∧ VkAlgRatRoAt xPtr x mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 outPtr oldV ⋆ R) m' →
      wp Γ Q X (kErr (rc, ())) m')
    (hOk : ∀ (st' : VkAlgArenaState) (m' : Mem 64),
      (vkAlgRealSign (vkAlgEvalPoly1Real (poly.toIntList st.limbs)
         (vkAlgRatToReal (x.toRat st.limbs))) = -1 ∨
       vkAlgRealSign (vkAlgEvalPoly1Real (poly.toIntList st.limbs)
         (vkAlgRatToReal (x.toRat st.limbs))) = 0 ∨
       vkAlgRealSign (vkAlgEvalPoly1Real (poly.toIntList st.limbs)
         (vkAlgRatToReal (x.toRat st.limbs))) = 1) →
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 outPtr (BitVec.ofInt 64 (vkAlgRealSign (vkAlgEvalPoly1Real
         (poly.toIntList st.limbs) (vkAlgRatToReal (x.toRat st.limbs))))) ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_eval_rat_sgn"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var xPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ xPtr = 0#64 ∨ outPtr = 0#64
  · left
    refine ⟨hN, ?_⟩; sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide)
      (vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m))
      (vkAlgArenaExtends_refl st) hm
  · right
    refine ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)),
      fun h => hN (Or.inr (Or.inr (Or.inl h))), fun h => hN (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, st, poly, x, oldV, _, hPolyIn, hInX.1, hInX.2.1, fperm% hm12,
      fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkTmp4 tmpPtr ⋆ R) mF)
        have ⟨hP, hX⟩ := hRoR mR hR; exact ⟨vkAlgPoly1RoAt_lift hmEq hP, vkAlgRatRoAt_lift hmEq hX⟩,
      fun rc st' m' hRc hWf' hExt' h1Ok h1Err => by
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hNe : rc ≠ 1#64 := by assumption
            exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
              (fperm% (vkAlg_prefix16_close12 (fperm% (h1Err hNe))))
          · ftactic =>
            have h1 : rc = 1#64 := by assumption
            obtain ⟨_, _, hm'⟩ := h1Ok h1; rw [h1]
            have hSgn := vkReal_eval_sgn_real (poly.toIntList st.limbs) (vkReal_rat_valid hInX)
            unfold VkAlgRatModel.toRat at hSgn; dsimp only at hSgn
            have hC := vk_intSign_cases (vkAlgEvalPoly1Hom (poly.toIntList st.limbs)
              (vkAlgNumVal st.limbs x.num) (vkAlgNumVal st.limbs x.den))
            rw [hSgn] at hC hm'
            exact hOk st' m' hC hWf' hExt'
              (fperm% (vkAlg_prefix16_close12 (fperm% hm')))⟩

public theorem vk_call_bisect_chk {Γ : Env}
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec)
    {arenaPtr pPtr loPtr hiPtr sloBv midPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {lo hi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {kErr kOk : Tup Val [i64] → Expr Val Cont rs} {hc : _}
    (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hInLo : VkAlgRatInArena st lo) (hInHi : VkAlgRatInArena st hi)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgRatAt loPtr lo ⋆ VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatSlot loPtr ⋆
       VkAlgRatSlot hiPtr ⋆ VkAlgRatSlot midPtr ⋆ R) m' → wp Γ Q X (kErr (rc, ())) m')
    (hOk : ∀ (st' : VkAlgArenaState) (lo' hi' : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' lo' → VkAlgRatInArena st' hi' →
      vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs) (hi.toRat st.limbs)
        sloBv.toInt (lo'.toRat st'.limbs) (hi'.toRat st'.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatAt loPtr lo' ⋆
       VkAlgRatAt hiPtr hi' ⋆ VkAlgRatSlot midPtr ⋆ R) m' → wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_bisect_rat_step" (Arg.var arenaPtr, Arg.var pPtr, Arg.var loPtr, Arg.var hiPtr,
       Arg.var sloBv, Arg.var midPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  apply wp_call_of_spec; apply hBisect; dsimp only [vals, Arg.val, brepVkAlgBisectRatStepSpec]
  refine ⟨limbsPtr, tmpPtr, st, poly, lo, hi, R, hPolyIn, hInLo, hInHi, hm, hRoR, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic => have hNe : rc ≠ 1#64 := by assumption
                 exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic => have h1 : rc = 1#64 := by assumption
                 obtain ⟨lo', hi', hLo', hHi', hStep, hm'⟩ := h1Ok h1
                 rw [h1]; exact hOk st' lo' hi' m' hWf' hExt' hLo' hHi' hStep hm'

public theorem vk_bisect_close_err_rats {arenaPtr limbsPtr tmpPtr loPtr hiPtr midPtr : BitVec 64}
    {st' : VkAlgArenaState} {lo hi : VkAlgRatModel} {mR m' : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkTmp4 tmpPtr ⋆ VkAlgRatAt loPtr lo ⋆ VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
     VkAlgRatSlot loPtr ⋆ VkAlgRatSlot hiPtr ⋆ VkAlgRatSlot midPtr ⋆ R) m' := by
  have hH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% hm : (VkAlgRatAt loPtr lo ⋆ _) m')) : (VkAlgRatAt hiPtr hi ⋆ _) m')
  have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hH)))
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h16 : (_ ⋆ Eq mR) m'))

public theorem vk_realHdr_to_poly1Ro {xPtr cPtr : BitVec 64} {poly : VkAlgPoly1Model}
    {F : Mem 64 → Prop} {mR m : Mem 64}
    (hLenLe : poly.coeffs.length ≤ poly.cap) (hCapLe : poly.cap ≤ vkAlgMaxPoly1Len)
    (hPadLt : poly.pad < 2 ^ 64) (hArrR : VkAlgNumRoArrayAt cPtr poly.coeffs mR)
    (hm : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ F ⋆ Eq mR) m) :
    VkAlgPoly1RoAt xPtr poly m := by
  have hHdr : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ _) m := fperm% hm
  refine ⟨cPtr, hLenLe, hCapLe, hPadLt,
    by simpa using loadVal_array64 (i := 0) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 1) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 2) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 3) (by simp) hHdr,
    hArrR.1, fun i hi => vkAlgNumRoAt_lift (fperm% hm : (_ ⋆ Eq mR) m) (hArrR.2 i hi)⟩

public theorem vk_real_to_slots20 {xPtr cPtr : BitVec 64} {poly : VkAlgPoly1Model}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆
      F) m) : (VkAlgWordSlots xPtr 20 ⋆ F) m := by
  have h4 : (VkAlgWordSlots xPtr 4 ⋆
      (VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆ F)) m := by
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp (fperm% hm : (array64 xPtr _ ⋆
      (VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆ F)) m)
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨_, rfl, hA⟩, hB⟩
  have h12 := vkAlgWordSlots_join_sep (base := xPtr) (n := 12) 4 (by decide) (by
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 12 - 4 = 8 by decide]
    unfold VkAlgRatSlot at h4; exact fperm% h4)
  exact vkAlgWordSlots_join_sep (base := xPtr) (n := 20) 12 (by decide) (by
    rw [show BitVec.ofNat 64 (8 * 12) = 96#64 from rfl, show 20 - 12 = 8 by decide]
    exact fperm% h12)

public theorem vk_realAt_close {xPtr cPtr : BitVec 64} {st : VkAlgArenaState}
    {poly : VkAlgPoly1Model} {lo hi : VkAlgRatModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hLo : VkAlgRatInArena st lo) (hHi : VkAlgRatInArena st hi)
    (hPIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hLenLe : poly.coeffs.length ≤ poly.cap) (hCapLe : poly.cap ≤ vkAlgMaxPoly1Len)
    (hPadLt : poly.pad < 2 ^ 64)
    (hm : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ VkAlgRatAt (xPtr + 32#64) lo ⋆ VkAlgRatAt (xPtr + 96#64) hi ⋆
      F) m) : (VkAlgRealAt xPtr cPtr st poly lo hi ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp (fperm% hm :
    ((array64 xPtr _ ⋆ VkAlgRatAt (xPtr + 32#64) lo ⋆ VkAlgRatAt (xPtr + 96#64) hi) ⋆ F) m)
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hLo, hHi, hPIn, hLenLe, hCapLe, hPadLt, hA⟩, hB⟩

/-! ## 3. Scratch Partition, `VkCmpRet`, & Call-Chk Helpers for `algreal_cmp` -/

@[expose] public def VkCmpScrG (numsPtr polysPtr ratsPtr : BitVec 64) : Mem 64 → Prop :=
  VkAlgWordSlots numsPtr (4 * 396) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgWordSlots (polysPtr + 384#64) 4 ⋆
  VkAlgRatSlot (ratsPtr + 256#64) ⋆ VkAlgRatSlot (ratsPtr + 320#64)

@[expose] public def VkCmpScrLoop (ratsPtr : BitVec 64) : Mem 64 → Prop :=
  VkAlgRatSlot ratsPtr ⋆ VkAlgRatSlot (ratsPtr + 384#64) ⋆
  VkAlgRatSlot (ratsPtr + 448#64) ⋆ VkAlgRatSlot (ratsPtr + 512#64) ⋆
  VkAlgRatSlot (ratsPtr + 576#64)

private def VkCmpScrTail (scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
    (nCap pCap bCap rCap : Nat) : Mem 64 → Prop :=
  array64 scrPtr
    [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
    , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 429)) (4 * (nCap - 429)) ⋆
  VkAlgWordSlots (polysPtr + 416#64) (4 * (pCap - 13)) ⋆
  VkAlgWordSlots bivsPtr (4 * bCap) ⋆ VkAlgWordSlots (ratsPtr + 64#64) 24 ⋆
  VkAlgWordSlots (ratsPtr + 640#64) (8 * (rCap - 10))

private theorem vk_ws_split8_a (p k c : BitVec 64) {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : 8 ≤ n) (hc : k + 64#64 = c) (hm : (VkAlgWordSlots (p + k) n ⋆ F) m) :
    (VkAlgRatSlot (p + k) ⋆ VkAlgWordSlots (p + c) (n - 8) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := n) 8 hn hm
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, BitVec.add_assoc, hc] at h
  unfold VkAlgRatSlot; exact fperm% h

private theorem vk_ws_join8_a (k c : BitVec 64) {p : BitVec 64} {n m' : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hn : m' + 8 = n) (hc : k + 64#64 = c)
    (hm : (VkAlgRatSlot (p + k) ⋆ VkAlgWordSlots (p + c) m' ⋆ F) m) :
    (VkAlgWordSlots (p + k) n ⋆ F) m := by
  unfold VkAlgRatSlot at hm
  exact vkAlgWordSlots_join_sep (base := p + k) (n := n) 8 (by omega)
    (by rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, BitVec.add_assoc, hc,
      show n - 8 = m' by omega]; exact fperm% hm)

private theorem vk_cmp_scr_open {scrPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgScratchAt scrPtr ⋆ R) m) :
    ∃ (numsPtr polysPtr bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap : Nat),
      3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧ 32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧ 16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆
       VkCmpScrTail scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆ R) m := by
  obtain ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8, hA⟩ :=
    vkAlgScratchAt_open hm
  have hn1 := vkAlgWordSlots_split_sep (n := 4 * nc) (4 * 396) (by omega)
    (fperm% hA : (VkAlgWordSlots np (4 * nc) ⋆ _) m)
  rw [show 8 * (4 * 396) = 32 * 396 by decide,
    show 4 * nc - 4 * 396 = 4 * (nc - 396) by omega] at hn1
  have hn2 := vkAlgWordSlots_split_sep (n := 4 * (nc - 396)) (4 * 33) (by omega)
    (fperm% hn1 : (VkAlgWordSlots (np + BitVec.ofNat 64 (32 * 396)) (4 * (nc - 396)) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 396 + 8 * (4 * 33) = 32 * 429 by decide,
    show 4 * (nc - 396) - 4 * 33 = 4 * (nc - 429) by omega] at hn2
  have hp1 := vkAlgWordSlots_split_sep (n := 4 * pc) (4 * 12) (by omega)
    (fperm% hn2 : (VkAlgWordSlots pp (4 * pc) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 12)) = 384#64 from rfl,
    show 4 * pc - 4 * 12 = 4 * (pc - 12) by omega] at hp1
  have hp2 := vkAlgWordSlots_split_sep (n := 4 * (pc - 12)) 4 (by omega)
    (fperm% hp1 : (VkAlgWordSlots (pp + 384#64) (4 * (pc - 12)) ⋆ _) m)
  rw [show pp + 384#64 + BitVec.ofNat 64 (8 * 4) = pp + 416#64 by rw [BitVec.add_assoc]; rfl,
    show 4 * (pc - 12) - 4 = 4 * (pc - 13) by omega] at hp2
  have hr0 := vkAlgWordSlots_split_sep (n := 8 * rc) 8 (by omega)
    (fperm% hp2 : (VkAlgWordSlots rp (8 * rc) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl] at hr0
  have hr13 := vkAlgWordSlots_split_sep (n := 8 * rc - 8) 24 (by omega)
    (fperm% hr0 : (VkAlgWordSlots (rp + 64#64) (8 * rc - 8) ⋆ _) m)
  rw [show rp + 64#64 + BitVec.ofNat 64 (8 * 24) = rp + 256#64 by
    rw [BitVec.add_assoc]; rfl] at hr13
  have hr4 := vk_ws_split8_a rp 256#64 320#64 (by omega) rfl (fperm% hr13)
  have hr5 := vk_ws_split8_a rp 320#64 384#64 (by omega) rfl (fperm% hr4)
  have hr6 := vk_ws_split8_a rp 384#64 448#64 (by omega) rfl (fperm% hr5)
  have hr7 := vk_ws_split8_a rp 448#64 512#64 (by omega) rfl (fperm% hr6)
  have hr8 := vk_ws_split8_a rp 512#64 576#64 (by omega) rfl (fperm% hr7)
  have hr9 := vk_ws_split8_a rp 576#64 640#64 (by omega) rfl (fperm% hr8)
  rw [show 8 * rc - 8 - 24 - 8 - 8 - 8 - 8 - 8 - 8 = 8 * (rc - 10) by omega] at hr9
  refine ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  unfold VkCmpScrG VkCmpScrLoop VkCmpScrTail; exact fperm% [VkAlgRatSlot] hr9

private theorem vk_cmp_scr_close {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : 3584 ≤ nCap) (h2 : nCap ≤ vkAlgMaxCount) (h3 : 32 ≤ pCap) (h4 : pCap ≤ vkAlgMaxCount)
    (h5 : 8 ≤ bCap) (h6 : bCap ≤ vkAlgMaxCount) (h7 : 16 ≤ rCap) (h8 : rCap ≤ vkAlgMaxCount)
    (hm : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆
           VkCmpScrTail scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆ R) m) :
    (VkAlgScratchAt scrPtr ⋆ R) m := by
  unfold VkCmpScrG VkCmpScrLoop VkCmpScrTail at hm
  have jn2 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 396))
    (n := 4 * (nCap - 396)) (4 * 33) (by omega) (by
      rw [vkAlg_bv64_add_ofNat, show 32 * 396 + 8 * (4 * 33) = 32 * 429 by decide,
        show 4 * (nCap - 396) - 4 * 33 = 4 * (nCap - 429) by omega]; exact fperm% hm)
  have jn1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * nCap) (4 * 396) (by omega) (by
    rw [show 8 * (4 * 396) = 32 * 396 by decide,
      show 4 * nCap - 4 * 396 = 4 * (nCap - 396) by omega]; exact fperm% jn2)
  have jp2 := vkAlgWordSlots_join_sep (base := polysPtr + 384#64) (n := 4 * (pCap - 12)) 4
    (by omega) (by
      rw [show polysPtr + 384#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 416#64 by
        rw [BitVec.add_assoc]; rfl, show 4 * (pCap - 12) - 4 = 4 * (pCap - 13) by omega]
      exact fperm% jn1)
  have jp1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * pCap) (4 * 12) (by omega) (by
    rw [show BitVec.ofNat 64 (8 * (4 * 12)) = 384#64 from rfl,
      show 4 * pCap - 4 * 12 = 4 * (pCap - 12) by omega]; exact fperm% jp2)
  have jr9 := vk_ws_join8_a 576#64 640#64 (n := 8 * (rCap - 9)) (by omega) rfl (fperm% jp1)
  have jr8 := vk_ws_join8_a 512#64 576#64 (n := 8 * (rCap - 8)) (by omega) rfl (fperm% jr9)
  have jr7 := vk_ws_join8_a 448#64 512#64 (n := 8 * (rCap - 7)) (by omega) rfl (fperm% jr8)
  have jr6 := vk_ws_join8_a 384#64 448#64 (n := 8 * (rCap - 6)) (by omega) rfl (fperm% jr7)
  have jr5 := vk_ws_join8_a 320#64 384#64 (n := 8 * (rCap - 5)) (by omega) rfl (fperm% jr6)
  have jr4 := vk_ws_join8_a 256#64 320#64 (n := 8 * (rCap - 4)) (by omega) rfl (fperm% jr5)
  have jr13 := vkAlgWordSlots_join_sep (base := ratsPtr + 64#64) (n := 8 * (rCap - 1)) 24 (by omega)
    (by rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 24) = ratsPtr + 256#64 by
          rw [BitVec.add_assoc]; rfl, show 8 * (rCap - 1) - 24 = 8 * (rCap - 4) by omega]
        exact fperm% jr4)
  have jr0 := vkAlgWordSlots_join_sep (base := ratsPtr) (n := 8 * rCap) 8 (by omega) (by
    rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, show 8 * rCap - 8 = 8 * (rCap - 1) by omega]
    unfold VkAlgRatSlot at jr13; exact fperm% jr13)
  exact vkAlgScratchAt_close h1 h2 h3 h4 h5 h6 h7 h8 (fperm% jr0)

public theorem vk_cmp_scrG_open {numsPtr polysPtr ratsPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgWordSlots (polysPtr + 384#64) 4 ⋆
     VkAlgRatSlot (ratsPtr + 256#64) ⋆ VkAlgRatSlot (ratsPtr + 320#64) ⋆ R) m := by
  unfold VkCmpScrG at hm; exact fperm% hm

public theorem vk_cmp_scrG_close {numsPtr polysPtr ratsPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgWordSlots (polysPtr + 384#64) 4 ⋆
      VkAlgRatSlot (ratsPtr + 256#64) ⋆ VkAlgRatSlot (ratsPtr + 320#64) ⋆ R) m) :
    (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m := by unfold VkCmpScrG; exact fperm% hm

public theorem vk_cmp_scrG_close_at {numsPtr polysPtr ratsPtr : BitVec 64}
    {st : VkAlgArenaState} {gCs : List VkAlgNumModel} {ovLo ovHi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgPoly1BufAt (polysPtr + 384#64) (numsPtr + BitVec.ofNat 64 (32 * 396)) 33 st gCs ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆
      VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ R) m) : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m := by
  have h1 := vkAlgPoly1BufAt_to_words
    (fperm% hm : (VkAlgPoly1BufAt (polysPtr + 384#64) _ 33 st gCs ⋆ _) m)
  exact vk_cmp_scrG_close (fperm% (vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% h1 : (VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ _) m)))

public theorem vk_cmp_scrG_close_slot {numsPtr polysPtr ratsPtr : BitVec 64}
    {ovLo ovHi : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgPoly1BufSlot (polysPtr + 384#64) (numsPtr + BitVec.ofNat 64 (32 * 396)) 33 ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆
      VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ R) m) : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m := by
  have h1 := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + 384#64) _ 33 ⋆ _) m)
  exact vk_cmp_scrG_close (fperm% (vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% h1 : (VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ _) m)))

public theorem vk_cmp_scrLoop_open {ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCmpScrLoop ratsPtr ⋆ R) m) :
    (VkAlgRatSlot ratsPtr ⋆ VkAlgRatSlot (ratsPtr + 384#64) ⋆ VkAlgRatSlot (ratsPtr + 448#64) ⋆
     VkAlgRatSlot (ratsPtr + 512#64) ⋆ VkAlgRatSlot (ratsPtr + 576#64) ⋆ R) m := by
  unfold VkCmpScrLoop at hm; exact fperm% hm

public theorem vk_cmp_scrLoop_close {ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot ratsPtr ⋆ VkAlgRatSlot (ratsPtr + 384#64) ⋆
      VkAlgRatSlot (ratsPtr + 448#64) ⋆ VkAlgRatSlot (ratsPtr + 512#64) ⋆
      VkAlgRatSlot (ratsPtr + 576#64) ⋆ R) m) :
    (VkCmpScrLoop ratsPtr ⋆ R) m := by unfold VkCmpScrLoop; exact fperm% hm

public theorem vk_cmp_scrLoop_close_at {ratsPtr : BitVec 64} {alo ahi blo bhi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgRatSlot ratsPtr ⋆
      VkAlgRatAt (ratsPtr + 384#64) alo ⋆ VkAlgRatAt (ratsPtr + 448#64) ahi ⋆
      VkAlgRatAt (ratsPtr + 512#64) blo ⋆ VkAlgRatAt (ratsPtr + 576#64) bhi ⋆ R) m) :
    (VkCmpScrLoop ratsPtr ⋆ R) m := by
  have s7 := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% hm : (VkAlgRatAt (ratsPtr + 384#64) alo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 448#64) ahi ⋆ _) m)
  exact vk_cmp_scrLoop_close (fperm% (vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% s7 : (VkAlgRatAt (ratsPtr + 512#64) blo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 576#64) bhi ⋆ _) m)))

public theorem vk_poly1BufAt_inArena {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {cs : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ F) m) : ∀ n ∈ cs, VkAlgNumInArena st n := by
  obtain ⟨_, _, _, _, ⟨_, _, hIn, _⟩, _⟩ := sep_iff.mp hm; exact hIn

public theorem vk_cmp_gcd_p16 {Γ : Env}
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr aPtr bPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
      ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat}
    {st : VkAlgArenaState} {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hPaIn : ∀ n ∈ pa.coeffs, VkAlgNumInArena st n)
    (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hk : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
        vkAlgPoly1IsGcdQ (pa.toIntList st.limbs) (pb.toIntList st.limbs)
          (outCs.map (vkAlgNumVal st'.limbs)) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_gcd_prs"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ()) k) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  have hn := vkAlgWordSlots_split_sep (n := 4 * 396) (4 * 165) (by decide)
    (fperm% hm12 : (VkAlgWordSlots numsPtr (4 * 396) ⋆ _) m)
  rw [show 8 * (4 * 165) = 32 * 165 by decide, show 4 * 396 - 4 * 165 = 4 * 231 by decide] at hn
  have hp := vkAlgWordSlots_split_sep (n := 4 * 12) (4 * 5) (by decide)
    (fperm% hn : (VkAlgWordSlots polysPtr (4 * 12) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 5)) = 160#64 from rfl,
    show 4 * 12 - 4 * 5 = 4 * 7 by decide] at hp
  apply wp_call_of_spec; apply hGcd; dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
  by_cases hN : arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · left
    exact ⟨hN, hk 3#64 st m vkAlg_statusOk_3
      (vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)) (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm)⟩
  · right
    refine ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)),
      fun h => hN (Or.inr (Or.inr (Or.inl h))), fun h => hN (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hN (Or.inr (Or.inr (Or.inr (Or.inr h)))), limbsPtr, tmpPtr, outCPtr, numsPtr,
      polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, st, pa, pb, _, hPaIn, hPbIn,
      fperm% hp, fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((VkTmp4 tmpPtr ⋆ VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 231) ⋆
            VkAlgWordSlots (polysPtr + 160#64) (4 * 7)) ⋆ R) mF)
        have ⟨hA, hB, hS⟩ := hRoR mR hR
        exact ⟨vkAlgPoly1RoAt_lift hmEq hA, vkAlgPoly1RoAt_lift hmEq hB,
          vkAlgScratchHdrRoAt_lift hmEq hS⟩,
      fun rc st' m' hRc hWf' hExt' hOk hErr => by
        have hJoinB : ∀ {F : Mem 64 → Prop}, (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkTmp4 tmpPtr ⋆ VkAlgWordSlots numsPtr (4 * 165) ⋆
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 231) ⋆
            VkAlgWordSlots polysPtr (4 * 5) ⋆ VkAlgWordSlots (polysPtr + 160#64) (4 * 7) ⋆ F) m' →
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
             VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ F) m' :=
          fun hmB => by
            have jn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 396) (4 * 165)
              (by decide) (by rw [show 8 * (4 * 165) = 32 * 165 by decide,
                show 4 * 396 - 4 * 165 = 4 * 231 by decide]; exact fperm% hmB)
            have jp := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 12) (4 * 5)
              (by decide) (by rw [show BitVec.ofNat 64 (8 * (4 * 5)) = 160#64 from rfl,
                show 4 * 12 - 4 * 5 = 4 * 7 by decide]; exact fperm% jn)
            exact fperm% (vkAlg_prefix16_close12 (fperm% jp))
        exact hk rc st' m' hRc hWf' hExt'
          (fun h1 => let ⟨cs, hG, _, hm'⟩ := hOk h1; ⟨cs, hG, fperm% (hJoinB (fperm% hm'))⟩)
          (fun hne => fperm% (hJoinB (fperm% (hErr hne))))⟩

public theorem vk_cmp_sturm_p16 {Γ : Env}
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    {arenaPtr pPtr aPtr bPtr cntOutPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr
      ratsPtr oldCnt : BitVec 64} {nCap pCap bCap rCap : Nat}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {qa qb : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hABNe : aPtr ≠ bPtr)
    (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR ∧
      VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hk : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → cnt < 2 ^ 64 ∧
        vkAlgRealRootsIn (poly.toIntList st.limbs)
          (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs)) cnt ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 → (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 cntOutPtr oldCnt ⋆
        VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_sturm_count" (Arg.var arenaPtr, Arg.var pPtr, Arg.var aPtr, Arg.var bPtr,
       Arg.var cntOutPtr, Arg.var scrPtr, ()) k) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ cntOutPtr = 0#64 ∨ scrPtr = 0#64
  · left
    exact ⟨hN, hk 3#64 0 st m vkAlg_statusOk_3
      (vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)) (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm)⟩
  · right
    refine ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)),
      fun h => hN (Or.inr (Or.inr (Or.inl h))), fun h => hN (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, st, poly,
      qa, qb, oldCnt, _, hPolyIn, fperm% hm12, fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkTmp4 tmpPtr ⋆ R) mF)
        have ⟨hP, hS, hA, hB⟩ := hRoR mR hR
        exact ⟨vkAlgPoly1RoAt_lift hmEq hP, vkAlgScratchHdrRoAt_lift hmEq hS, fun _ _ =>
          ⟨hInA.1, hInA.2.1, hInB.1, hInB.2.1,
            vkAlgRatRoAt_lift hmEq hA, vkAlgRatRoAt_lift hmEq hB⟩⟩,
      fun rc cnt st' m' hRc hWf' hExt' hOk hErr => hk rc cnt st' m' hRc hWf' hExt'
        (fun h1 => let ⟨hLt, hPtrs, _, hBnd, hm'⟩ := hOk h1
          let ⟨hANe, hBNe⟩ := hPtrs.elim (fun ⟨hA, hB⟩ => absurd (hA.trans hB.symm) hABNe) id
          ⟨hLt, (hBnd hANe hBNe).2.2.2, fperm% (vkAlg_prefix16_close12 (fperm% hm'))⟩)
        (fun hne => fperm% (vkAlg_prefix16_close12 (fperm% (hErr hne))))⟩

@[expose] public def VkCmpRet (arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr : BitVec 64) (st : VkAlgArenaState) (ra rb : VkAlgRealModel) (mS : Mem 64)
    (S : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (c : Int) (st' : VkAlgArenaState) (m' : Mem 64),
    vkAlgStatusOk rc → st'.Wf → st.Extends st' →
    (rc = 1#64 → (c = -1 ∨ c = 0 ∨ c = 1) ∧
      (∀ α β : CReal,
        vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
          (ra.hi.toRat st.limbs) α →
        vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
          (rb.hi.toRat st.limbs) β →
        c = vkAlgRealSign (α - β)) ∧
      (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆
       VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m') →
    (rc ≠ 1#64 →
      (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cmpOutPtr oldCmp ⋆
       VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m') →
    Q (rc, ()) m'

public theorem vk_cmpRet_push {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr p : BitVec 64} {st : VkAlgArenaState} {ra rb : VkAlgRealModel} {mS : Mem 64}
    {S : Mem 64 → Prop} {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st ra rb
      mS S Q) :
    VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st ra rb mS
      (VkSlot8 p ⋆ S) (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q r m') := by
  intro rc c st' m' hRc hWf' hExt' hOk hErr
  by_cases h1 : rc = 1#64
  · subst h1; obtain ⟨hC, hVal, hm'⟩ := hOk rfl
    exact vk_stack8_exit_slot (fperm% hm' : (VkSlot8 p ⋆ _) m') fun m1 hm1 =>
      hRet 1#64 c st' m1 hRc hWf' hExt' (fun _ => ⟨hC, hVal, fperm% hm1⟩) (fun h => absurd rfl h)
  · exact vk_stack8_exit_slot (fperm% (hErr h1) : (VkSlot8 p ⋆ _) m') fun m1 hm1 =>
      hRet rc c st' m1 hRc hWf' hExt' (fun h => absurd h h1) (fun _ => fperm% hm1)

public theorem vk_cmpRet_err {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr rc : BitVec 64} {st st' : VkAlgArenaState} {ra rb : VkAlgRealModel} {mS m' : Mem 64}
    {S : Mem 64 → Prop} {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st ra rb
      mS S Q)
    (hRc : vkAlgStatusOk rc) (hNe : rc ≠ 1#64) (hWf' : st'.Wf) (hExt' : st.Extends st')
    (hm' : (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m') : Q (rc, ()) m' :=
  hRet rc 0 st' m' hRc hWf' hExt' (fun h => absurd h hNe) (fun _ => hm')

public theorem vk_cmpRet_ok {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr : BitVec 64} {c : Int} {st st' : VkAlgArenaState} {ra rb : VkAlgRealModel}
    {mS m' : Mem 64} {S : Mem 64 → Prop} {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st ra rb
      mS S Q)
    (hC : c = -1 ∨ c = 0 ∨ c = 1)
    (hVal : ∀ α β : CReal,
      vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
        (ra.hi.toRat st.limbs) α →
      vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
        (rb.hi.toRat st.limbs) β →
      c = vkAlgRealSign (α - β))
    (hWf' : st'.Wf) (hExt' : st.Extends st')
    (hm' : (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
      cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆ VkCmpScrG numsPtr polysPtr ratsPtr ⋆
      VkCmpScrLoop ratsPtr ⋆ Eq mS) m') : Q (1#64, ()) m' :=
  hRet 1#64 c st' m' vkAlg_statusOk_1 hWf' hExt' (fun _ => ⟨hC, hVal, hm'⟩) (fun h => absurd rfl h)

public theorem vk_cmp_open0 {arenaPtr aPtr bPtr cmpOutPtr scrPtr oldCmp : BitVec 64}
    {st : VkAlgArenaState} {ra rb : VkAlgRealModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hm0 : (VkAlgArenaAt arenaPtr st ⋆ cell64 cmpOutPtr oldCmp ⋆ VkAlgScratchAt scrPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRealRoAt aPtr ra mR ∧ VkAlgRealRoAt bPtr rb mR)
    (hQ : ∀ (rc : BitVec 64) (c : Int) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → (c = -1 ∨ c = 0 ∨ c = 1) ∧
        (∀ α β : CReal,
          vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
            (ra.hi.toRat st.limbs) α →
          vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
            (rb.hi.toRat st.limbs) β →
          c = vkAlgRealSign (α - β)) ∧
        (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆
         VkAlgScratchAt scrPtr ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr oldCmp ⋆
         VkAlgScratchAt scrPtr ⋆ R) m') → Q (rc, ()) m') :
    ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap : Nat) (mS : Mem 64),
      st.Wf ∧ 3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧ 32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧ 16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mS ∧
      VkAlgRealRoAt aPtr ra mS ∧ VkAlgRealRoAt bPtr rb mS ∧
      (emp ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
       VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m ∧
      VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st ra rb mS
        emp Q := by
  obtain ⟨lp, tp, hmA0⟩ := vkAlgArenaAt_open (fperm% hm0 : (VkAlgArenaAt arenaPtr st ⋆ _) m)
  obtain ⟨np, pp, bp, rp, nc, pc, bc, rc, hN1, hN2, hP1, hP2, hB1, hB2, hR1, hR2, hmS0⟩ :=
    vk_cmp_scr_open (fperm% hmA0 : (VkAlgScratchAt scrPtr ⋆ _) m)
  obtain ⟨mL0, mS, hu0, hdj0, hOwn0, hSm⟩ := sep_iff.mp (fperm% hmS0 :
    ((VkAlgArenaPrefixAt arenaPtr lp tp st 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp) ⋆
     (VkCmpScrTail scrPtr np pp bp rp nc pc bc rc ⋆ R)) m)
  have hmEq0 : (emp ⋆ VkAlgArenaPrefixAt arenaPtr lp tp st 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) m := by
    rw [emp_sep]; exact fperm% (sep_iff.mpr ⟨mL0, mS, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨mT, mR, huS, hdjS, hTail, hRm⟩ := sep_iff.mp hSm
  have hScrRoS : VkAlgScratchHdrRoAt scrPtr np pp bp rp nc pc bc rc mS := by
    unfold VkCmpScrTail at hSm
    exact vkAlgScratchHdr_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hSm)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hEqR : (VkCmpScrTail scrPtr np pp bp rp nc pc bc rc ⋆ Eq mR) mS :=
    sep_iff.mpr ⟨mT, mR, huS, hdjS, hTail, rfl⟩
  have hWf : st.Wf := vk_p16_wf (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  refine ⟨lp, tp, np, pp, bp, rp, nc, pc, bc, rc, mS, hWf, hN1, hN2, hP1, hP2, hB1, hB2, hR1, hR2,
    hScrRoS, vkAlgRealRoAt_lift hEqR hARoR, vkAlgRealRoAt_lift hEqR hBRoR, hmEq0, ?_⟩
  intro rc' c st' m' hRc hWf' hExt' hOk hErr
  have hPack : ∀ {cv : BitVec 64} {m1 : Mem 64},
      (emp ⋆ VkAlgArenaPrefixAt arenaPtr lp tp st' 16 ⋆ cell64 cmpOutPtr cv ⋆
       VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) m1 →
      (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr cv ⋆ VkAlgScratchAt scrPtr ⋆ R) m1 :=
    fun hm1 => by
      rw [emp_sep] at hm1
      have h2 := vk_cmp_scr_close hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2
        (fperm% (vkAlg_sep_eq_to_pred hSm (fperm% hm1 : (_ ⋆ Eq mS) _)))
      exact fperm% (vkAlgArenaAt_close (fperm% h2 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _))
  exact hQ rc' c st' m' hRc hWf' hExt'
    (fun h1 => let ⟨hC, hV, hm1⟩ := hOk h1; ⟨hC, hV, hPack hm1⟩) (fun hne => hPack (hErr hne))

public theorem vk_scr_loads {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr ∧
    loadVal m i64 (scrPtr + 8#64) = some (BitVec.ofNat 64 nCap) ∧
    loadVal m i64 (scrPtr + 16#64) = some polysPtr ∧
    loadVal m i64 (scrPtr + 24#64) = some (BitVec.ofNat 64 pCap) ∧
    loadVal m i64 (scrPtr + 48#64) = some ratsPtr ∧
    loadVal m i64 (scrPtr + 56#64) = some (BitVec.ofNat 64 rCap) :=
  ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

public theorem vk_cmpRet_done {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr p : BitVec 64} {st : VkAlgArenaState} {ra rb : VkAlgRealModel} {mS : Mem 64}
    {S : Mem 64 → Prop} {Outer done : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st ra rb mS
      (VkSlot8 p ⋆ S) (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Outer r m'))
    (hDone : ∀ res m_out, (∃ m', (Eq m' ⋆ region p 8) m_out ∧ Outer res m') → done res m_out) :
    VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st ra rb mS
      (VkSlot8 p ⋆ S) done := fun rc c st' m' hRc hWf' hExt' hOk hErr =>
  hDone (rc, ()) m' (hRet rc c st' m' hRc hWf' hExt' hOk hErr)

public theorem vk_cmp_early_rat_chk {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr p1 p2 cPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {q1 q2 : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kNeg kCont : Tup Val [i64] → Expr Val Cont rs}
    {hc1 hc2 : _} (hIn1 : VkAlgRatInArena st q1) (hIn2 : VkAlgRatInArena st q2)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt p1 q1 mR ∧ VkAlgRatRoAt p2 q2 mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 cPtr oldV ⋆ R) m' →
      wp Γ Q X (kErr (rc, ())) m')
    (hNeg : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      vkAlgRatToReal (q1.toRat st.limbs) < vkAlgRatToReal (q2.toRat st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cPtr (BitVec.ofInt 64 (vkAlgRatCmp (q1.toRat st.limbs) (q2.toRat st.limbs))) ⋆
       R) m' → wp Γ Q X (kNeg (1#64, ())) m')
    (hCont : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      vkAlgRatToReal (q2.toRat st.limbs) ≤ vkAlgRatToReal (q1.toRat st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cPtr (BitVec.ofInt 64 (vkAlgRatCmp (q1.toRat st.limbs) (q2.toRat st.limbs))) ⋆
       R) m' → wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var p1, Arg.var p2, Arg.var cPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1#64))
        fun b1 => Expr.jnz (Arg.var b1.fst) (kErr rc) (Expr.load i64 (Arg.var cPtr) fun ld =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc2) (Arg.var ld) (Arg.imm 0#64))
          fun b2 => Expr.jnz (Arg.var b2.fst) (kNeg rc) (kCont rc))) m := by
  apply vk_call_rat_cmp_p16_chk hRatCmp hIn1 hIn2 hm hRoR hErr
  intro st' m' hC hWf' hExt' hm'
  apply vkAlg_wp_load64 (loadVal_cell64 (fperm% hm' : (cell64 cPtr _ ⋆ _) m')); sym =>
    fsteps_nogrp
    · ftactic =>
      have hLt0 : vkAlgRatCmp (q1.toRat st.limbs) (q2.toRat st.limbs) < 0 :=
        (vkReal_bv_ofInt_slt0 hC).mp (by assumption)
      have hNeg1 : vkAlgRatCmp (q1.toRat st.limbs) (q2.toRat st.limbs) = -1 := by
        rcases hC with h | h | h <;> omega
      exact hNeg st' m' hWf' hExt'
        (vkReal_ratCmp_lt_real (vkReal_rat_valid hIn1) (vkReal_rat_valid hIn2) hNeg1) hm'
    · ftactic =>
      have hF : (BitVec.ofInt 64 (vkAlgRatCmp (q1.toRat st.limbs) (q2.toRat st.limbs))).slt 0#64 =
          false := by assumption
      have hGe0 : ¬ (vkAlgRatCmp (q1.toRat st.limbs) (q2.toRat st.limbs) < 0) := fun h => by
        have ht := (vkReal_bv_ofInt_slt0 hC).mpr h; rw [ht] at hF; exact Bool.noConfusion hF
      have hGeR : vkAlgRatToReal (q2.toRat st.limbs) ≤ vkAlgRatToReal (q1.toRat st.limbs) := by
        rcases hC with h | h | h
        · omega
        · rw [vkReal_ratCmp_eq_real (vkReal_rat_valid hIn1) (vkReal_rat_valid hIn2) h]
          exact CReal.le_refl _
        · exact (vkReal_ratCmp_gt_real (vkReal_rat_valid hIn1) (vkReal_rat_valid hIn2) h).1
      exact hCont st' m' hWf' hExt' hGeR hm'

public theorem vk_cmp_ov_minmax {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    {arenaPtr aBase bBase off dstPtr cPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {done : Cont [i64]} {kCont : Expr Val Cont rs}
    {cmpOp : CmpOp} {hc1 hc2 : _} (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cPtr 0#64 ⋆
      VkAlgRatSlot dstPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt (aBase + off) qa mR ∧ VkAlgRatRoAt (bBase + off) qb mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr ⋆
       VkAlgRatSlot dstPtr ⋆ R) m' → done (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (ov : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' ov →
      (cmpOp = .sge →
        vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (ov.toRat st'.limbs) ∧
        vkAlgRatToReal (qb.toRat st.limbs) ≤ vkAlgRatToReal (ov.toRat st'.limbs) ∧
        (vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qa.toRat st.limbs) ∨
         vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qb.toRat st.limbs))) →
      (cmpOp = .sle →
        vkAlgRatToReal (ov.toRat st'.limbs) ≤ vkAlgRatToReal (qa.toRat st.limbs) ∧
        vkAlgRatToReal (ov.toRat st'.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
        (vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qa.toRat st.limbs) ∨
         vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qb.toRat st.limbs))) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr ⋆
       VkAlgRatAt dstPtr ov ⋆ R) m' → wp Γ Q X kCont m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var (aBase + off), Arg.var (bBase + off), Arg.var cPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1#64))
        fun b1 => Expr.jnz (Arg.var b1.fst) (Expr.jump done (Arg.var rc.fst, ()))
        (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kCont) Blocks.nil) fun Js =>
         Expr.load i64 (Arg.var cPtr) fun ld =>
         Expr.let_ (op2 (OpCode.cmp cmpOp i64 Ty.bool hc2) (Arg.var ld) (Arg.imm 0#64)) fun b2 =>
         Expr.jnz (Arg.var b2.fst)
           (Expr.let_ (op2 (OpCode.add i64) (Arg.var aBase) (Arg.imm off)) fun pa =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
              (Arg.var dstPtr, Arg.var pa.fst, ()) fun _ => Expr.jump Js.fst ())
           (Expr.let_ (op2 (OpCode.add i64) (Arg.var bBase) (Arg.imm off)) fun pb =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
              (Arg.var dstPtr, Arg.var pb.fst, ()) fun _ => Expr.jump Js.fst ()))) m := by
  have hWf := vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply vk_call_rat_cmp_p16_chk hRatCmp hInA hInB (fperm% hm)
  · intro mF hmF
    obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkAlgRatSlot dstPtr ⋆ R) mF)
    have ⟨hA, hB⟩ := hRoR mR hR; exact ⟨vkAlgRatRoAt_lift hmEq hA, vkAlgRatRoAt_lift hmEq hB⟩
  · intro rc st' m' hRc hNe hWf' hExt' hm'
    exact hErr rc st' m' hRc hNe hWf' hExt'
      (fperm% (vk_slot8_of_cell (fperm% hm' : (cell64 cPtr 0#64 ⋆ _) m')))
  · intro st' m' hC hWf' hExt' hm'
    let cv := vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs)
    have hCmpR := vkReal_ratCmp_real (vkReal_rat_valid hInA) (vkReal_rat_valid hInB)
    have hLd : loadVal m' i64 cPtr = some (BitVec.ofInt 64 cv) :=
      loadVal_cell64 (fperm% hm' : (cell64 cPtr _ ⋆ _) m')
    have hInA' := (vkAlgRatInArena_extends hWf hWf' hExt' hInA).1
    have hInB' := (vkAlgRatInArena_extends hWf hWf' hExt' hInB).1
    have hAExt := vkReal_rat_extends hWf hWf' hExt' hInA
    have hBExt := vkReal_rat_extends hWf hWf' hExt' hInB
    have hmHide : VkAlgHide _ := ⟨vk_slot8_of_cell (fperm% hm' : (cell64 cPtr _ ⋆ _) m')⟩; clear hm'
    apply wp_join_group (ts := []) (P := fun () mOv => ∃ ov : VkAlgRatModel,
      VkAlgRatInArena st' ov ∧
      (cmpOp = .sge →
        vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (ov.toRat st'.limbs) ∧
        vkAlgRatToReal (qb.toRat st.limbs) ≤ vkAlgRatToReal (ov.toRat st'.limbs) ∧
        (vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qa.toRat st.limbs) ∨
         vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qb.toRat st.limbs))) ∧
      (cmpOp = .sle →
        vkAlgRatToReal (ov.toRat st'.limbs) ≤ vkAlgRatToReal (qa.toRat st.limbs) ∧
        vkAlgRatToReal (ov.toRat st'.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
        (vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qa.toRat st.limbs) ∨
         vkAlgRatToReal (ov.toRat st'.limbs) = vkAlgRatToReal (qb.toRat st.limbs))) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
        VkSlot8 cPtr ⋆ VkAlgRatAt dstPtr ov ⋆ R) mOv)
    · rintro _J ⟨⟩ mOv ⟨ov, hOv, hGt, hLt, hmOv⟩; exact hOk st' ov mOv hWf' hExt' hOv hGt hLt hmOv
    intro J hJ; apply vkAlg_wp_load64 hLd; rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    have hSgeIff : (0#64 : BitVec 64).sle (BitVec.ofInt 64 cv) = true ↔ 0 ≤ cv := by
      dsimp only [cv]; rcases hC with h | h | h <;> (rw [h]; decide)
    have hSleIff : (BitVec.ofInt 64 cv).sle 0#64 = true ↔ cv ≤ 0 := by
      dsimp only [cv]; rcases hC with h | h | h <;> (rw [h]; decide)
    constructor
    · intro hT; sym => fsteps_nogrp; ftactic =>
      apply vk_call_copy_rat hCopyRat (fperm% hmHide.val) (fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr) ⋆ R) mF)
        exact vkAlgRatRoAt_lift hmEq (hRoR mR hR).1)
      intro mC hmC
      refine hJ () mC ⟨_, vkAlgRatInArena_zeroPad hInA', fun hOp => ?_, fun hOp => ?_, fperm% hmC⟩
      · subst hOp; rw [vkReal_rat_zeroPad, hAExt]
        have hGe0 : 0 ≤ cv := hSgeIff.mp (by
          dsimp only [Arg.val, liftCmp] at hT; rwa [evalBits_sge_eq] at hT)
        have hGeR : vkAlgRatToReal (qb.toRat st.limbs) ≤ vkAlgRatToReal (qa.toRat st.limbs) := by
          rcases hC with h | h | h
          · omega
          · rw [vkReal_ratCmp_eq_real (vkReal_rat_valid hInA) (vkReal_rat_valid hInB) h]
            exact CReal.le_refl _
          · exact (vkReal_ratCmp_gt_real (vkReal_rat_valid hInA) (vkReal_rat_valid hInB) h).1
        exact ⟨CReal.le_refl _, hGeR, Or.inl rfl⟩
      · subst hOp; rw [vkReal_rat_zeroPad, hAExt]
        have hLe0 : cv ≤ 0 := hSleIff.mp (by
          dsimp only [Arg.val, liftCmp] at hT; rwa [evalBits_sle_eq] at hT)
        have hLeR : vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) := by
          rcases hC with h | h | h
          · exact (vkReal_ratCmp_lt_real (vkReal_rat_valid hInA) (vkReal_rat_valid hInB) h).1
          · rw [vkReal_ratCmp_eq_real (vkReal_rat_valid hInA) (vkReal_rat_valid hInB) h]
            exact CReal.le_refl _
          · omega
        exact ⟨CReal.le_refl _, hLeR, Or.inl rfl⟩
    · intro hF; sym => fsteps_nogrp; ftactic =>
      apply vk_call_copy_rat hCopyRat (fperm% hmHide.val) (fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr) ⋆ R) mF)
        exact vkAlgRatRoAt_lift hmEq (hRoR mR hR).2)
      intro mC hmC
      refine hJ () mC ⟨_, vkAlgRatInArena_zeroPad hInB', fun hOp => ?_, fun hOp => ?_, fperm% hmC⟩
      · subst hOp; rw [vkReal_rat_zeroPad, hBExt]
        have hLt0 : ¬ (0 ≤ cv) := fun h => by
          have hs := hSgeIff.mpr h
          dsimp only [Arg.val, liftCmp] at hF
          rw [evalBits_sge_eq, hs] at hF; exact Bool.noConfusion hF
        have h1 : cv = -1 := by rcases hC with h | h | h <;> omega
        exact ⟨(vkReal_ratCmp_lt_real (vkReal_rat_valid hInA) (vkReal_rat_valid hInB) h1).1,
          CReal.le_refl _, Or.inr rfl⟩
      · subst hOp; rw [vkReal_rat_zeroPad, hBExt]
        have hGt0 : ¬ (cv ≤ 0) := fun h => by
          have hs := hSleIff.mpr h
          dsimp only [Arg.val, liftCmp] at hF
          rw [evalBits_sle_eq, hs] at hF; exact Bool.noConfusion hF
        have h1 : cv = 1 := by rcases hC with h | h | h <;> omega
        exact ⟨(vkReal_ratCmp_gt_real (vkReal_rat_valid hInA) (vkReal_rat_valid hInB) h1).1,
          CReal.le_refl _, Or.inr rfl⟩

public theorem vk_store_cmp_imm (v : BitVec 64) {p oldV : BitVec 64} {c : Int}
    {R : Mem 64 → Prop} {m : Mem 64} (hv : v = BitVec.ofInt 64 c)
    (hm : (cell64 p oldV ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p (BitVec.ofInt 64 c) ⋆ R) (storeMem m i64 p v) := by
  obtain ⟨ok, hm'⟩ := store_cell64 v hm
  exact ⟨ok, sep_mono (P' := cell64 p (BitVec.ofInt 64 c)) (fun _ h => by rwa [← hv]) hm'⟩

public theorem vk_cmp_close_s4_slots (rp c1Ptr c2Ptr saloPtr sbloPtr : BitVec 64)
    {v1 v2 v3 v4 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot rp ⋆ VkAlgRatSlot (rp + 384#64) ⋆ VkAlgRatSlot (rp + 448#64) ⋆
      VkAlgRatSlot (rp + 512#64) ⋆ VkAlgRatSlot (rp + 576#64) ⋆ cell64 c1Ptr v1 ⋆
      cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ F) m) :
    (VkCmpScrLoop rp ⋆ VkSlot8 c1Ptr ⋆ VkSlot8 c2Ptr ⋆ VkSlot8 saloPtr ⋆ VkSlot8 sbloPtr ⋆ F) m :=
  fperm% (vk_slot8_2 (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrLoop_close (fperm% hm)) :
    (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m)) : (cell64 saloPtr _ ⋆ cell64 sbloPtr _ ⋆ _) m))

public theorem vk_cmp_close_s4 (rp c1Ptr c2Ptr saloPtr sbloPtr : BitVec 64)
    {v1 v2 v3 v4 : BitVec 64} {alo ahi blo bhi : VkAlgRatModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) alo ⋆ VkAlgRatAt (rp + 448#64) ahi ⋆
      VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆ cell64 c1Ptr v1 ⋆
      cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ F) m) :
    (VkCmpScrLoop rp ⋆ VkSlot8 c1Ptr ⋆ VkSlot8 c2Ptr ⋆ VkSlot8 saloPtr ⋆ VkSlot8 sbloPtr ⋆ F) m :=
  fperm% (vk_slot8_2 (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrLoop_close_at (fperm% hm)) :
    (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m)) : (cell64 saloPtr _ ⋆ cell64 sbloPtr _ ⋆ _) m))

public theorem vk_cmpRet_err_s4 {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr
    saloPtr sbloPtr rcE v1 v2 v3 v4 : BitVec 64} {st stE : VkAlgArenaState}
    {ra rb : VkAlgRealModel} {alo ahi blo bhi : VkAlgRatModel} {mS mE : Mem 64} {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆
        (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))))) Q)
    (hRc : vkAlgStatusOk rcE) (hNe : rcE ≠ 1#64) (hWf : stE.Wf) (hExt : st.Extends stE)
    (hm : (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆
      VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) alo ⋆ VkAlgRatAt (rp + 448#64) ahi ⋆
      VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆ cell64 c1Ptr v1 ⋆
      cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆
      Eq mS) mE) : Q (rcE, ()) mE :=
  vk_cmpRet_err hRet hRc hNe hWf hExt
    (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr (fperm% hm)))

public theorem vk_cmpRet_ok_s4 {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr
    saloPtr sbloPtr v1 v2 v3 v4 : BitVec 64} {c : Int} {st stE : VkAlgArenaState}
    {ra rb : VkAlgRealModel} {alo ahi blo bhi : VkAlgRatModel} {mS mE : Mem 64} {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆
        (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))))) Q)
    (hC : c = -1 ∨ c = 0 ∨ c = 1)
    (hVal : ∀ α β : CReal,
      vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
        (ra.hi.toRat st.limbs) α →
      vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
        (rb.hi.toRat st.limbs) β →
      c = vkAlgRealSign (α - β))
    (hWf : stE.Wf) (hExt : st.Extends stE)
    (hm : (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆
      VkCmpScrG np pp rp ⋆ VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) alo ⋆
      VkAlgRatAt (rp + 448#64) ahi ⋆ VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆
      cell64 c1Ptr v1 ⋆ cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ VkSlot8 chPtr ⋆
      VkSlot8 clPtr ⋆ Eq mS) mE) : Q (1#64, ()) mE :=
  vk_cmpRet_ok hRet hC hVal hWf hExt
    (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr (fperm% hm)))

public theorem vk_poly1BufAt_eq_ro {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ R) m) :
    ∃ (mG : Mem 64) (pad : Nat),
      VkAlgPoly1BufAt p cPtr cap st cs mG ∧ VkAlgPoly1RoAt p ⟨cs, cap, pad⟩ mG ∧
      (Eq mG ⋆ R) m := by
  obtain ⟨mG, mR, hu, hdj, hG, hR⟩ := sep_iff.mp hm
  obtain ⟨pad, hRo⟩ := vkAlgPoly1BufAt_to_ro (R := emp) (by rw [sep_emp]; exact hG)
  exact ⟨mG, pad, hG, hRo, sep_iff.mpr ⟨mG, mR, hu, hdj, rfl, hR⟩⟩

public theorem vk_cmp_g_branch_wp {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    {arenaPtr cmpOutPtr oldCmp scrPtr lp tp np pp bp rp c1Ptr c2Ptr clPtr chPtr
      c1v c2v rc5 : BitVec 64} {nc pc bc rcC : Nat}
    {st st5 : VkAlgArenaState} {ra rb : VkAlgRealModel} {gCs : List VkAlgNumModel}
    {ovLo ovHi : VkAlgRatModel} {mS m5 : Mem 64} {Q_H : Post [i64]} {X_H : XPost}
    {doneH : Cont [i64]} {Jg : Cont [i64]}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 : _}
    (hWf5 : st5.Wf) (hExt05 : st.Extends st5)
    (hInOvLo5 : VkAlgRatInArena st5 ovLo) (hInOvHi5 : VkAlgRatInArena st5 ovHi)
    (hGcd5 : vkAlgPoly1IsGcdQ (ra.poly.toIntList st.limbs) (rb.poly.toIntList st.limbs)
      (gCs.map (vkAlgNumVal st5.limbs)))
    (hOvLoGe : vkAlgRatToReal (ra.lo.toRat st.limbs) ≤ vkAlgRatToReal (ovLo.toRat st5.limbs) ∧
      vkAlgRatToReal (rb.lo.toRat st.limbs) ≤ vkAlgRatToReal (ovLo.toRat st5.limbs) ∧
      (vkAlgRatToReal (ovLo.toRat st5.limbs) = vkAlgRatToReal (ra.lo.toRat st.limbs) ∨
       vkAlgRatToReal (ovLo.toRat st5.limbs) = vkAlgRatToReal (rb.lo.toRat st.limbs)))
    (hOvHiLe : vkAlgRatToReal (ovHi.toRat st5.limbs) ≤ vkAlgRatToReal (ra.hi.toRat st.limbs) ∧
      vkAlgRatToReal (ovHi.toRat st5.limbs) ≤ vkAlgRatToReal (rb.hi.toRat st.limbs) ∧
      (vkAlgRatToReal (ovHi.toRat st5.limbs) = vkAlgRatToReal (ra.hi.toRat st.limbs) ∨
       vkAlgRatToReal (ovHi.toRat st5.limbs) = vkAlgRatToReal (rb.hi.toRat st.limbs)))
    (hNotSep1 : vkAlgRatToReal (rb.lo.toRat st.limbs) ≤ vkAlgRatToReal (ra.hi.toRat st.limbs))
    (hNotSep2 : vkAlgRatToReal (ra.lo.toRat st.limbs) ≤ vkAlgRatToReal (rb.hi.toRat st.limbs))
    (hScrS : VkAlgScratchHdrRoAt scrPtr np pp bp rp nc pc bc rcC mS)
    (hDoneRetH : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))) doneH)
    (hJg : ∀ (rc' : BitVec 64) (stJ : VkAlgArenaState) (mJ : Mem 64),
      stJ.Wf → st.Extends stJ →
      (VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr c2v ⋆ cell64 c1Ptr c1v ⋆ emp ⋆
       VkAlgArenaPrefixAt arenaPtr lp tp stJ 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
       VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) mJ → Jg (rc', ()) mJ)
    (hm5 : (VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr c2v ⋆ cell64 c1Ptr c1v ⋆ emp ⋆
      VkAlgArenaPrefixAt arenaPtr lp tp st5 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkAlgWordSlots np (4 * 396) ⋆
      VkAlgPoly1BufAt (pp + 384#64) (np + BitVec.ofNat 64 (32 * 396)) 33 st5 gCs ⋆
      VkAlgWordSlots pp (4 * 12) ⋆ VkAlgRatAt (rp + 256#64) ovLo ⋆
      VkAlgRatAt (rp + 320#64) ovHi ⋆ VkCmpScrLoop rp ⋆ Eq mS) m5) :
    wp Γ Q_H X_H (Expr.let_ (op2 (OpCode.add i64) (Arg.var (pp + 384#64)) (Arg.imm 8#64)) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun glen =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool hc1) (Arg.var glen) (Arg.imm 2#64)) fun b =>
      Expr.jnz (Arg.var b.fst) (Expr.stackalloc 8 8 (ts := [i32, i64, i64]) (fun gloPtr doneG =>
        Expr.store (t := i64) (Arg.imm 0#64) (Arg.var gloPtr) (Expr.call
          (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_eval_rat_sgn"
          (Arg.var arenaPtr, Arg.var (pp + 384#64), Arg.var (rp + 256#64), Arg.var gloPtr, ())
          fun rc6 => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc6.fst)
            (Arg.imm 1#64)) fun b2 => Expr.jnz (Arg.var b2.fst)
            (Expr.jump doneG (Arg.imm 1000#32, Arg.var rc5, Arg.var rc6.fst, ()))
            (Expr.load i64 (Arg.var gloPtr) fun gloV => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64
              Ty.bool hc3) (Arg.var gloV) (Arg.imm 0#64)) fun b3 => Expr.jnz (Arg.var b3.fst)
              (Expr.store (t := i64) (Arg.imm 0#64) (Arg.var cmpOutPtr)
                (Expr.jump doneG (Arg.imm 1000#32, Arg.var rc5, Arg.imm 1#64, ())))
              (Expr.stackalloc 8 8 (ts := [i32, i64, i64]) (fun ovCPtr doneO =>
                Expr.store (t := i64) (Arg.imm 0#64) (Arg.var ovCPtr) (Expr.call
                  (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
                  (Arg.var arenaPtr, Arg.var (rp + 256#64), Arg.var (rp + 320#64),
                   Arg.var ovCPtr, ())
                  fun rc7 => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc4) (Arg.var rc7.fst)
                    (Arg.imm 1#64)) fun b4 => Expr.jnz (Arg.var b4.fst)
                    (Expr.jump doneO (Arg.imm 1000#32, Arg.var rc6.fst, Arg.var rc7.fst, ()))
                    (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                        Expr.jump doneO (Arg.imm 0#32, Arg.var p.fst, Arg.imm 0#64, ()))
                      Blocks.nil) fun Jo => Expr.load i64 (Arg.var ovCPtr) fun ovV =>
                      Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc5) (Arg.var ovV)
                        (Arg.imm 0#64)) fun b5 => Expr.jnz (Arg.var b5.fst)
                        (Expr.stackalloc 8 8 (ts := [i32, i64, i64]) (fun cntPtr doneN =>
                          Expr.store (t := i64) (Arg.imm 0#64) (Arg.var cntPtr) (Expr.call
                            (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                            "brep_vkalg_poly1_sturm_count" (Arg.var arenaPtr, Arg.var (pp + 384#64),
                             Arg.var (rp + 256#64), Arg.var (rp + 320#64), Arg.var cntPtr,
                             Arg.var scrPtr, ()) fun rc8 => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64
                              Ty.bool hc6) (Arg.var rc8.fst) (Arg.imm 1#64)) fun b6 =>
                            Expr.jnz (Arg.var b6.fst) (Expr.jump doneN (Arg.imm 1000#32,
                              Arg.var rc7.fst, Arg.var rc8.fst, ()))
                              (Expr.load i64 (Arg.var cntPtr) fun cntV => Expr.let_ (op2
                                (OpCode.cmp CmpOp.ugt i64 Ty.bool hc7) (Arg.var cntV)
                                (Arg.imm 0#64))
                                fun b7 => Expr.jnz (Arg.var b7.fst) (Expr.store (t := i64)
                                  (Arg.imm 0#64) (Arg.var cmpOutPtr) (Expr.jump doneN
                                    (Arg.imm 1000#32, Arg.var rc7.fst, Arg.imm 1#64, ())))
                                  (Expr.jump doneN (Arg.imm 0#32, Arg.var rc8.fst,
                                    Arg.imm 0#64, ())))))
                          (fun p => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc8)
                            (Arg.var p.fst) (Arg.imm 0#32)) fun eq0 => Expr.jnz (Arg.var eq0.fst)
                            (Expr.jump Jo.fst (Arg.var p.snd.fst, ()))
                            (Expr.jump doneO (Arg.imm 1000#32, Arg.var rc6.fst,
                              Arg.var p.snd.snd.fst, ()))))
                        (Expr.jump Jo.fst (Arg.var rc7.fst, ())))))
                (fun p => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc9) (Arg.var p.fst)
                  (Arg.imm 0#32)) fun eq0 => Expr.jnz (Arg.var eq0.fst)
                  (Expr.jump doneG (Arg.imm 0#32, Arg.var p.snd.fst, Arg.imm 0#64, ()))
                  (Expr.jump doneG (Arg.imm 1000#32, Arg.var rc5, Arg.var p.snd.snd.fst, ())))))))
        (fun p => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc10) (Arg.var p.fst)
          (Arg.imm 0#32)) fun eq0 => Expr.jnz (Arg.var eq0.fst)
          (Expr.jump Jg (Arg.var p.snd.fst, ())) (Expr.jump doneH (Arg.var p.snd.snd.fst, ()))))
        (Expr.jump Jg (Arg.var rc5, ()))) m5 := by
  have hGIn5 := vk_poly1BufAt_inArena
    (fperm% hm5 : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) m5)
  obtain ⟨mG, gPad, hG5, hGRoG, hm5Eq⟩ := vk_poly1BufAt_eq_ro
    (fperm% hm5 : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) m5)
  obtain ⟨_, _, _, _, _, hLdGLen, _, _, _, _⟩ :=
    vkAlgPoly1RoAt_lift (fperm% hm5Eq : (_ ⋆ Eq mG) m5) hGRoG
  have hm5Hide : VkAlgHide _ := ⟨hm5Eq⟩
  have hGcd5H : VkAlgHide _ := ⟨hGcd5⟩
  clear hm5 hm5Eq
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdGLen; sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i gloPtr bsG _ _ _ _ doneG hDoneG mG1 hmG1Eq
      have hRetG := vk_cmpRet_push (p := gloPtr) hDoneRetH
      have hDoneRetG : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
          (VkSlot8 gloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆
            (VkSlot8 c1Ptr ⋆ emp))))) (fun r mOut => doneG (1000#32, rc5, r.fst, ()) mOut) :=
        fun rc c st' m0 hRc hWf' hExt' hOk hErr => by
          obtain ⟨m', hSep, hD⟩ := hRetG rc c st' m0 hRc hWf' hExt' hOk hErr
          exact hDoneG (1000#32, rc5, rc, ()) m0
            ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
      have hmG1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm5Hide.val hmG1Eq⟩
      (try dsimp only)
      apply vk_call_eval_p16_chk (hEval := hEval) (poly := ⟨gCs, 33, gPad⟩)
        (hPolyIn := hGIn5) (hInX := hInOvLo5)
      · exact fperm% hmG1Hide.val
      · exact fun mF hmF => ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mG) mF) hGRoG,
          vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) mF)⟩
      · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
        have hmE' := vkAlgPoly1BufAt_extends hWf5 hWfE hExtE
          (fperm% (vkAlg_sep_eq_to_pred hG5 (fperm% hmE : (_ ⋆ Eq mG) mE)) :
            (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) mE)
        have sG := vk_slot8_of_cell (fperm% (vk_slot8_2 (fperm%
          (vk_cmp_scrG_close_at (fperm% hmE')) : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) mE)) :
          (cell64 gloPtr _ ⋆ _) mE)
        obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetG hRcE hNeE hWfE
          (vkAlgArenaExtends_trans hExt05 hExtE) (fperm% sG)
        exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
      · intro st6 m6 hGloC hWf6 hExt6 hm6
        have hExt06 := vkAlgArenaExtends_trans hExt05 hExt6
        let gloV := vkAlgRealSign (vkAlgEvalPoly1Real (gCs.map (vkAlgNumVal st5.limbs))
          (vkAlgRatToReal (ovLo.toRat st5.limbs)))
        have hLdGlo : loadVal m6 i64 gloPtr = some (BitVec.ofInt 64 gloV) :=
          loadVal_cell64 (fperm% hm6 : (cell64 gloPtr _ ⋆ _) m6)
        have hm6Hide : VkAlgHide _ := ⟨vkAlgPoly1BufAt_extends hWf5 hWf6 hExt6
          (fperm% (vkAlg_sep_eq_to_pred hG5 (fperm% (vk_slot8_of_cell
            (fperm% hm6 : (cell64 gloPtr _ ⋆ _) m6)) : (_ ⋆ Eq mG) m6)) :
            (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) m6)⟩; clear hm6
        apply vkAlg_wp_load64 hLdGlo; sym =>
          fsteps_nogrp
          · ftactic =>
            have hGlo0 : gloV = 0 :=
              (vkReal_bv_ofInt_inj hGloC (Or.inr (Or.inl rfl))).mp (by assumption)
            have hGRoot : vkAlgEvalPoly1Real (gCs.map (vkAlgNumVal st5.limbs))
                (vkAlgRatToReal (ovLo.toRat st5.limbs)) = 0 :=
              vkReal_realSign_eq_iff.2.1.mp hGlo0
            have ⟨hPaR, hPbR⟩ := ((vkAlgPoly1IsGcdQ_common_roots hGcd5H.val).2.2 _).mp hGRoot
            have hEq0 : ∀ α β : CReal,
                vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
                  (ra.hi.toRat st.limbs) α →
                vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
                  (rb.hi.toRat st.limbs) β → (0 : Int) = vkAlgRealSign (α - β) := by
              intro α β hA hB
              have hOvLeA : vkAlgRatToReal (ovLo.toRat st5.limbs) ≤
                  vkAlgRatToReal (ra.hi.toRat st.limbs) :=
                hOvLoGe.2.2.elim (fun h => h ▸ CReal.le_trans hA.2.2.1 hA.2.2.2.1)
                  (fun h => h ▸ hNotSep1)
              have hOvLeB : vkAlgRatToReal (ovLo.toRat st5.limbs) ≤
                  vkAlgRatToReal (rb.hi.toRat st.limbs) :=
                hOvLoGe.2.2.elim (fun h => h ▸ hNotSep2)
                  (fun h => h ▸ CReal.le_trans hB.2.2.1 hB.2.2.2.1)
              exact vkReal_cmp_eq_of_common_root hOvLoGe.1 hOvLeA hOvLoGe.2.1 hOvLeB hPaR hPbR
                α β hA hB
            obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 0#64 (c := 0) (by decide)
              (fperm% hm6Hide.val : (cell64 cmpOutPtr oldCmp ⋆ _) m6)
            have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmW
            apply vkAlg_wp_store64_imm okW; sym => fsteps_nogrp; ftactic =>
            have s12 := vk_slot8_2 (fperm% (vk_cmp_scrG_close_at (fperm% hmWHide.val)) :
              (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) _)
            obtain ⟨m', hSep, hD⟩ :=
              vk_cmpRet_ok hRetG (Or.inr (Or.inl rfl)) hEq0 hWf6 hExt06 (fperm% s12)
            exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
          · ftactic =>
            rename_i ovCPtr bsO _ _ _ _ doneO hDoneO mO1 hmO1Eq
            have hRetO := vk_cmpRet_push (p := ovCPtr) hDoneRetG
            have hDoneRetO : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
                (VkSlot8 ovCPtr ⋆ (VkSlot8 gloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆
                  (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp))))))
                (fun r mOut => doneO (1000#32, 1#64, r.fst, ()) mOut) :=
              fun rc c st' m0 hRc hWf' hExt' hOk hErr => by
                obtain ⟨m', hSep, hD⟩ := hRetO rc c st' m0 hRc hWf' hExt' hOk hErr
                exact hDoneO (1000#32, 1#64, rc, ()) m0
                  ⟨m', hSep, by clear hDoneG; sym => fsteps_nogrp⟩
            have hmO1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm6Hide.val hmO1Eq⟩
            have hInOvLo6 := (vkAlgRatInArena_extends hWf5 hWf6 hExt6 hInOvLo5).1
            have hInOvHi6 := (vkAlgRatInArena_extends hWf5 hWf6 hExt6 hInOvHi5).1
            (try dsimp only)
            apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp) (hInA := hInOvLo6) (hInB := hInOvHi6)
            · exact fperm% hmO1Hide.val
            · exact fun mF hmF =>
                ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) mF),
                 vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 320#64) ovHi ⋆ _) mF)⟩
            · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
              have sO := vk_slot8_of_cell (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrG_close_at
                (fperm% (vkAlgPoly1BufAt_extends hWf6 hWfE hExtE
                  (fperm% hmE : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st6 gCs ⋆ _) mE)))) :
                (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) mE)) : (cell64 ovCPtr _ ⋆ _) mE)
              obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetO hRcE hNeE hWfE
                (vkAlgArenaExtends_trans hExt06 hExtE) (fperm% sO)
              exact ⟨m', hSep, by clear hDoneG; sym => fsteps_nogrp⟩
            · intro st7 m7 _ hWf7 hExt7 hm7
              have hExt07 := vkAlgArenaExtends_trans hExt06 hExt7
              have hExt57 := vkAlgArenaExtends_trans hExt6 hExt7
              have hLdOvC : loadVal m7 i64 ovCPtr = some (BitVec.ofInt 64
                  (vkAlgRatCmp (ovLo.toRat st6.limbs) (ovHi.toRat st6.limbs))) :=
                loadVal_cell64 (fperm% hm7 : (cell64 ovCPtr _ ⋆ _) m7)
              have hm7E := vkAlgPoly1BufAt_extends hWf6 hWf7 hExt7 (fperm% (vk_slot8_of_cell
                (fperm% hm7 : (cell64 ovCPtr _ ⋆ _) m7)) :
                (VkAlgPoly1BufAt (pp + 384#64) _ 33 st6 gCs ⋆ _) m7)
              have hGIn7 := vk_poly1BufAt_inArena
                (fperm% hm7E : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m7)
              obtain ⟨mG7, gPad7, hG7, hGRoG7, hm7Eq⟩ := vk_poly1BufAt_eq_ro
                (fperm% hm7E : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m7)
              have hm7Hide : VkAlgHide _ := ⟨hm7Eq⟩; clear hm7 hm7E hm7Eq
              apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJo =>
                ∃ stJo : VkAlgArenaState, stJo.Wf ∧ st.Extends stJo ∧
                  (VkSlot8 ovCPtr ⋆ VkSlot8 gloPtr ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆
                   cell64 c2Ptr c2v ⋆ cell64 c1Ptr c1v ⋆ emp ⋆
                   VkAlgArenaPrefixAt arenaPtr lp tp stJo 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
                   VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) mJo)
              · rintro _Jo ⟨_, ⟨⟩⟩ mJo ⟨stJo, hWfJo, hExtJo, hmJo⟩
                sym => fsteps_nogrp; ftactic =>
                exact vk_stack8_exit_slot (fperm% hmJo : (VkSlot8 ovCPtr ⋆ _) mJo) fun m1 hm1 => by
                  sym => fsteps_nogrp; ftactic =>
                  exact vk_stack8_exit_slot (fperm% hm1 : (VkSlot8 gloPtr ⋆ _) m1) fun m2 hm2 => by
                    sym => fsteps_nogrp; ftactic => exact hJg _ stJo m2 hWfJo hExtJo (fperm% hm2)
              intro Jo hJo; apply vkAlg_wp_load64 hLdOvC; sym =>
                fsteps_nogrp
                · ftactic =>
                  rename_i cntPtr bsN _ _ _ _ doneN hDoneN mN1 hmN1Eq
                  have hRetN := vk_cmpRet_push (p := cntPtr) hDoneRetO
                  have hmN1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm7Hide.val hmN1Eq⟩
                  have hRpNe : rp + 256#64 ≠ rp + 320#64 := fun h => by
                    have h2 := congrArg (fun x => x - rp) h
                    simp at h2
                  (try dsimp only)
                  apply vk_cmp_sturm_p16 (hSturm := hSturm) (poly := ⟨gCs, 33, gPad7⟩)
                    hRpNe (hPolyIn := hGIn7)
                    (hInA := (vkAlgRatInArena_extends hWf6 hWf7 hExt7 hInOvLo6).1)
                    (hInB := (vkAlgRatInArena_extends hWf6 hWf7 hExt7 hInOvHi6).1)
                  · exact fperm% hmN1Hide.val
                  · exact fun mF hmF =>
                      ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mG7) mF) hGRoG7,
                       vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hScrS,
                       vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) mF),
                       vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 320#64) ovHi ⋆ _) mF)⟩
                  intro rc8 cnt8 st8 m8 hRc8 hWf8 hExt8 h8Ok h8Err
                  have hExt08 := vkAlgArenaExtends_trans hExt07 hExt8
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hNe8 : rc8 ≠ 1#64 := by assumption
                      have sN := vk_slot8_of_cell (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrG_close_at
                        (fperm% (vkAlgPoly1BufAt_extends hWf7 hWf8 hExt8 (fperm%
                          (vkAlg_sep_eq_to_pred hG7 (fperm% (h8Err hNe8) : (_ ⋆ Eq mG7) m8)) :
                          (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m8)))) :
                        (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m8)) : (cell64 cntPtr _ ⋆ _) m8)
                      obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetN hRc8 hNe8 hWf8 hExt08 (fperm% sN)
                      exact ⟨m', hSep, by clear hDoneO hDoneG; sym => fsteps_nogrp⟩
                    · ftactic =>
                      obtain ⟨hCntLt, hRoots8, hm8⟩ := h8Ok (by assumption)
                      have hLdCnt : loadVal m8 i64 cntPtr = some (BitVec.ofNat 64 cnt8) :=
                        loadVal_cell64 (fperm% hm8 : (cell64 cntPtr _ ⋆ _) m8)
                      have hm8Hide : VkAlgHide _ := ⟨vk_cmp_scrG_close_at (fperm%
                        (vkAlgPoly1BufAt_extends hWf7 hWf8 hExt8 (fperm% (vkAlg_sep_eq_to_pred hG7
                          (fperm% (vk_slot8_of_cell (fperm% hm8 : (cell64 cntPtr _ ⋆ _) m8)) :
                            (_ ⋆ Eq mG7) m8)) :
                          (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m8)))⟩; clear hm8
                      apply vkAlg_wp_load64 hLdCnt; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hCntPos : 0 < cnt8 := by
                            have hM := Nat.mod_eq_of_lt (a := cnt8) (b := 2 ^ 64) hCntLt
                            have : (0 : BitVec 64).toNat = 0 := rfl; omega
                          have hGExt := vkAlgNumVal_map_extends hWf5 hWf7 hExt57 hGIn5
                          have hLoExt := vkReal_rat_extends hWf5 hWf7 hExt57 hInOvLo5
                          have hHiExt := vkReal_rat_extends hWf5 hWf7 hExt57 hInOvHi5
                          have hGNe : vkAlgPoly1Norm (gCs.map (vkAlgNumVal st7.limbs)) ≠ [] :=
                            fun h0 => by have := hRoots8.1 h0; omega
                          obtain ⟨rs, _, hrsLen, hrsIff⟩ := hRoots8.2 hGNe
                          have hRsNe : rs ≠ [] := by intro h0; subst h0; simp at hrsLen; omega
                          obtain ⟨r, rest, rfl⟩ := List.exists_cons_of_ne_nil hRsNe
                          have ⟨hR1, hR2, hGR0⟩ := (hrsIff r).mp (List.mem_cons_self ..)
                          rw [hLoExt] at hR1; rw [hHiExt] at hR2
                          change vkAlgEvalPoly1Real (gCs.map (vkAlgNumVal st7.limbs)) r = 0 at hGR0
                          rw [hGExt] at hGR0
                          have ⟨hPaR, hPbR⟩ :=
                            ((vkAlgPoly1IsGcdQ_common_roots hGcd5H.val).2.2 r).mp hGR0
                          have hEq0 := vkReal_cmp_eq_of_common_root
                            (CReal.le_trans hOvLoGe.1 hR1.1) (CReal.le_trans hR2 hOvHiLe.1)
                            (CReal.le_trans hOvLoGe.2.1 hR1.1) (CReal.le_trans hR2 hOvHiLe.2.1)
                            hPaR hPbR
                          obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 0#64 (c := 0) (by decide)
                            (fperm% hm8Hide.val : (cell64 cmpOutPtr oldCmp ⋆ _) m8)
                          have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmW
                          apply vkAlg_wp_store64_imm okW; sym => fsteps_nogrp; ftactic =>
                          obtain ⟨m', hSep, hD⟩ := vk_cmpRet_ok hRetN (Or.inr (Or.inl rfl)) hEq0
                            hWf8 hExt08 (fperm% (vk_slot8_2 (fperm% hmWHide.val :
                              (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) _)))
                          exact ⟨m', hSep, by clear hDoneO hDoneG; sym => fsteps_nogrp⟩
                        · ftactic =>
                          exact vk_stack8_exit_slot (fperm% hm8Hide.val : (VkSlot8 cntPtr ⋆ _) m8)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic => exact ⟨st8, hWf8, hExt08, fperm% hm1⟩
                · ftactic =>
                  exact ⟨st7, hWf7, hExt07, fperm% (vk_cmp_scrG_close_at
                    (fperm% (vkAlg_sep_eq_to_pred hG7 (fperm% hm7Hide.val : (_ ⋆ Eq mG7) m7))))⟩
    · ftactic =>
      exact hJg _ st5 m5 hWf5 hExt05 (fperm% (vk_cmp_scrG_close_at
        (fperm% (vkAlg_sep_eq_to_pred hG5 (fperm% hm5Hide.val : (_ ⋆ Eq mG) m5)))))

public theorem vk_cmp_bisect_if_wp {Γ : Env}
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec)
    {arenaPtr polyPtr loPtr hiPtr sloPtr midPtr cPtr lp tp : BitVec 64}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {lo hi : VkAlgRatModel}
    {cVal sloVal : Int} {rcPrev : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kCont : Tup Val [i64] → Expr Val Cont rs}
    {hc1 hc2 : _} (hWf : st.Wf) (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hInLo : VkAlgRatInArena st lo) (hInHi : VkAlgRatInArena st hi)
    (hCV : cVal = -1 ∨ cVal = 0 ∨ cVal = 1) (hSloV : sloVal = -1 ∨ sloVal = 0 ∨ sloVal = 1)
    (hm : (VkAlgArenaPrefixAt arenaPtr lp tp st 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
      cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatAt loPtr lo ⋆ VkAlgRatAt hiPtr hi ⋆
      VkAlgRatSlot midPtr ⋆ R) m) (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt polyPtr poly mR)
    (hErr : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64),
      vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
      (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
       cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatSlot loPtr ⋆ VkAlgRatSlot hiPtr ⋆
       VkAlgRatSlot midPtr ⋆ R) mE → wp Γ Q X (kErr (rcE, ())) mE)
    (hCont : ∀ (rc' : BitVec 64) (st' : VkAlgArenaState) (lo' hi' : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' lo' → VkAlgRatInArena st' hi' →
      (cVal < 0 → vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs)
        (hi.toRat st.limbs) sloVal (lo'.toRat st'.limbs) (hi'.toRat st'.limbs)) →
      (¬ cVal < 0 → lo'.toRat st'.limbs = lo.toRat st.limbs ∧
        hi'.toRat st'.limbs = hi.toRat st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr lp tp st' 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
       cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatAt loPtr lo' ⋆ VkAlgRatAt hiPtr hi' ⋆
       VkAlgRatSlot midPtr ⋆ R) m' → wp Γ Q X (kCont (rc', ())) m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons kCont Blocks.nil) fun Js =>
      Expr.load i64 (Arg.var cPtr) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc1) (Arg.var ld) (Arg.imm 0#64)) fun b1 =>
      Expr.jnz (Arg.var b1.fst) (Expr.load i64 (Arg.var sloPtr) fun sv =>
        Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
          "brep_vkalg_bisect_rat_step" (Arg.var arenaPtr, Arg.var polyPtr, Arg.var loPtr,
           Arg.var hiPtr, Arg.var sv, Arg.var midPtr, ()) fun rc =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc.fst) (Arg.imm 1#64))
          fun b2 => Expr.jnz (Arg.var b2.fst) (kErr rc) (Expr.jump Js.fst (Arg.var rc.fst, ())))
        (Expr.jump Js.fst (Arg.var rcPrev, ()))) m := by
  have hLdC : loadVal m i64 cPtr = some (BitVec.ofInt 64 cVal) :=
    loadVal_cell64 (fperm% hm : (cell64 cPtr _ ⋆ _) m)
  have hLdSlo : loadVal m i64 sloPtr = some (BitVec.ofInt 64 sloVal) :=
    loadVal_cell64 (fperm% hm : (cell64 sloPtr _ ⋆ _) m)
  have hSloInt : (BitVec.ofInt 64 sloVal).toInt = sloVal := by
    rcases hSloV with rfl | rfl | rfl <;> decide
  have hmHide : VkAlgHide _ := ⟨hm⟩; clear hm
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
    ∃ (stJ : VkAlgArenaState) (loJ hiJ : VkAlgRatModel), stJ.Wf ∧ st.Extends stJ ∧
      VkAlgRatInArena stJ loJ ∧ VkAlgRatInArena stJ hiJ ∧
      (cVal < 0 → vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs)
        (hi.toRat st.limbs) sloVal (loJ.toRat stJ.limbs) (hiJ.toRat stJ.limbs)) ∧
      (¬ cVal < 0 → loJ.toRat stJ.limbs = lo.toRat st.limbs ∧
        hiJ.toRat stJ.limbs = hi.toRat st.limbs) ∧
      (VkAlgArenaPrefixAt arenaPtr lp tp stJ 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
       cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatAt loPtr loJ ⋆ VkAlgRatAt hiPtr hiJ ⋆
       VkAlgRatSlot midPtr ⋆ R) mJ)
  · rintro _J ⟨rc', ⟨⟩⟩ mJ ⟨stJ, loJ, hiJ, hWfJ, hExtJ, hLoJ, hHiJ, hStp, hNo, hmJ⟩
    exact hCont rc' stJ loJ hiJ mJ hWfJ hExtJ hLoJ hHiJ hStp hNo hmJ
  intro J hJ; apply vkAlg_wp_load64 hLdC; sym =>
    fsteps_nogrp
    · ftactic =>
      have hLt0 : cVal < 0 := (vkReal_bv_ofInt_slt0 hCV).mp (by assumption)
      apply vkAlg_wp_load64 hLdSlo
      apply vk_call_bisect_chk hBisect hPolyIn hInLo hInHi (fperm% hmHide.val)
      · intro mF hmF
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((cell64 cPtr (BitVec.ofInt 64 cVal) ⋆ cell64 sloPtr (BitVec.ofInt 64 sloVal)) ⋆ R) mF)
        exact vkAlgPoly1RoAt_lift hmEq (hRoR mR hR)
      · exact fun rcE stE mE hRcE hNeE hWfE hExtE hmE =>
          hErr rcE stE mE hRcE hNeE hWfE hExtE (fperm% hmE)
      · exact fun st' lo' hi' m' hWf' hExt' hLo' hHi' hStp hm' =>
          hJ (1#64, ()) m' ⟨st', lo', hi', hWf', hExt', hLo', hHi',
            fun _ => hSloInt ▸ hStp, fun hn => absurd hLt0 hn, fperm% hm'⟩
    · ftactic =>
      have hF : (BitVec.ofInt 64 cVal).slt 0#64 = false := by assumption
      have hGe0 : ¬ cVal < 0 := fun h => by
        have ht := (vkReal_bv_ofInt_slt0 hCV).mpr h; rw [ht] at hF; exact Bool.noConfusion hF
      exact ⟨st, lo, hi, hWf, vkAlgArenaExtends_refl st, hInLo, hInHi,
        fun h => absurd h hGe0, fun _ => ⟨rfl, rfl⟩, hmHide.val⟩

public theorem vk_cmp_cb_eq_wp {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec)
    {arenaPtr bPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr saloPtr sbloPtr
      caPtr : BitVec 64} {c1N c2N saloV sbloV caV : Int} {rcJA it : BitVec 64}
    {st stJA : VkAlgArenaState} {ra rb : VkAlgRealModel} {aloJA ahiJA bloL bhiL : VkAlgRatModel}
    {mS mJA : Mem 64} {Q_Ca : Post [i64]} {X_Ca : XPost} {doneCa : Cont [i32, i64, i64, i64]}
    {hc1 hc2 hc3 hc4 hc5 hc6 : _} (hWf : st.Wf) (hWfJA : stJA.Wf) (hExt0JA : st.Extends stJA)
    (hCaC : caV = -1 ∨ caV = 0 ∨ caV = 1) (hSbloC : sbloV = -1 ∨ sbloV = 0 ∨ sbloV = 1)
    (hCa0Eq : caV = 0 → vkAlgRatToReal (aloJA.toRat stJA.limbs) =
      vkAlgRatToReal (ahiJA.toRat stJA.limbs))
    (hIsoA : ∀ α : CReal,
      vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
        (ra.hi.toRat st.limbs) α →
      vkAlgIsoBracket (ra.poly.toIntList st.limbs) (aloJA.toRat stJA.limbs)
        (ahiJA.toRat stJA.limbs) α)
    (hIsoB : ∀ β : CReal,
      vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
        (rb.hi.toRat st.limbs) β →
      vkAlgIsoBracket (rb.poly.toIntList st.limbs) (bloL.toRat stJA.limbs)
        (bhiL.toRat stJA.limbs) β)
    (hSbloInv : vkAlgRatToReal (bloL.toRat stJA.limbs) < vkAlgRatToReal (bhiL.toRat stJA.limbs) →
      sbloV = vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st.limbs)
        (vkAlgRatToReal (bloL.toRat stJA.limbs))))
    (hRbPIn : ∀ n ∈ rb.poly.coeffs, VkAlgNumInArena st n)
    (hInALoJ : VkAlgRatInArena stJA aloJA) (hInAHiJ : VkAlgRatInArena stJA ahiJA)
    (hInBLoJ : VkAlgRatInArena stJA bloL) (hInBHiJ : VkAlgRatInArena stJA bhiL)
    (hBS : VkAlgRealRoAt bPtr rb mS)
    (hDoneRetCa : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 caPtr ⋆ (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆
        (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))))))
      (fun r mOut => doneCa (1000#32, 1#64, it, r.fst, ()) mOut))
    (hmJA : (VkAlgArenaPrefixAt arenaPtr lp tp stJA 16 ⋆ cell64 caPtr (BitVec.ofInt 64 caV) ⋆
      cell64 saloPtr (BitVec.ofInt 64 saloV) ⋆ cell64 sbloPtr (BitVec.ofInt 64 sbloV) ⋆
      VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr (BitVec.ofInt 64 c2N) ⋆
      cell64 c1Ptr (BitVec.ofInt 64 c1N) ⋆ emp ⋆ cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆
      VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) aloJA ⋆ VkAlgRatAt (rp + 448#64) ahiJA ⋆
      VkAlgRatAt (rp + 512#64) bloL ⋆ VkAlgRatAt (rp + 576#64) bhiL ⋆ Eq mS) mJA)
    (hNextIt : ∀ (rcN : BitVec 64) (stN : VkAlgArenaState)
      (aloN ahiN bloN bhiN : VkAlgRatModel) (mN : Mem 64), stN.Wf → st.Extends stN →
      VkAlgRatInArena stN aloN → VkAlgRatInArena stN ahiN →
      VkAlgRatInArena stN bloN → VkAlgRatInArena stN bhiN →
      (∀ α : CReal, vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
        (ra.hi.toRat st.limbs) α →
        vkAlgIsoBracket (ra.poly.toIntList st.limbs) (aloN.toRat stN.limbs)
          (ahiN.toRat stN.limbs) α) →
      (∀ β : CReal, vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
        (rb.hi.toRat st.limbs) β →
        vkAlgIsoBracket (rb.poly.toIntList st.limbs) (bloN.toRat stN.limbs)
          (bhiN.toRat stN.limbs) β) →
      (vkAlgRatToReal (bloN.toRat stN.limbs) < vkAlgRatToReal (bhiN.toRat stN.limbs) →
        sbloV = vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st.limbs)
          (vkAlgRatToReal (bloN.toRat stN.limbs)))) →
      aloN.toRat stN.limbs = aloJA.toRat stJA.limbs →
      ahiN.toRat stN.limbs = ahiJA.toRat stJA.limbs →
      (cell64 caPtr (BitVec.ofInt 64 caV) ⋆ (cell64 sbloPtr (BitVec.ofInt 64 sbloV) ⋆
        cell64 saloPtr (BitVec.ofInt 64 saloV) ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆
        cell64 c2Ptr (BitVec.ofInt 64 c2N) ⋆ cell64 c1Ptr (BitVec.ofInt 64 c1N) ⋆ emp ⋆
        VkAlgArenaPrefixAt arenaPtr lp tp stN 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
        VkCmpScrG np pp rp ⋆ VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) aloN ⋆
        VkAlgRatAt (rp + 448#64) ahiN ⋆ VkAlgRatAt (rp + 512#64) bloN ⋆
        VkAlgRatAt (rp + 576#64) bhiN ⋆ Eq mS)) mN →
      doneCa (0#32, rcN, it + 1#64, 0#64, ()) mN) :
    wp Γ Q_Ca X_Ca (Expr.stackalloc 8 8 (ts := [i32, i64, i64, i64]) (fun cbPtr doneCb =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var cbPtr)
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
          (Arg.var arenaPtr, Arg.var (rp + 512#64), Arg.var (rp + 576#64), Arg.var cbPtr, ())
          fun rcD =>
         Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rcD.fst) (Arg.imm 1#64))
           fun b1 => Expr.jnz (Arg.var b1.fst)
           (Expr.jump doneCb (Arg.imm 1000#32, Arg.var rcJA, Arg.var it, Arg.var rcD.fst, ()))
           (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun rcB =>
             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               Expr.let_ (op2 (OpCode.add i64) (Arg.var it) (Arg.imm 1#64)) fun it1 =>
               Expr.jump doneCb (Arg.imm 0#32, Arg.var rcB.fst, Arg.var it1.fst,
                 Arg.imm 0#64, ())) Blocks.nil) fun Jskip =>
             Expr.load i64 (Arg.var caPtr) fun cav =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc4) (Arg.var cav) (Arg.imm 0#64))
               fun bca => Expr.jnz (Arg.var bca.fst)
               (Expr.load i64 (Arg.var cbPtr) fun cbv =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc5) (Arg.var cbv) (Arg.imm 0#64))
                  fun bcb => Expr.jnz (Arg.var bcb.fst)
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
                    (Arg.var arenaPtr, Arg.var (rp + 384#64), Arg.var (rp + 512#64),
                     Arg.var cmpOutPtr, ()) fun rcF =>
                   Expr.jump doneCb (Arg.imm 1000#32, Arg.var rcJA, Arg.var it,
                     Arg.var rcF.fst, ()))
                  (Expr.jump Jskip.fst ())) (Expr.jump Jskip.fst ())) Blocks.nil) fun Jcb =>
             Expr.load i64 (Arg.var cbPtr) fun ld =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc2) (Arg.var ld) (Arg.imm 0#64))
               fun b2 => Expr.jnz (Arg.var b2.fst)
               (Expr.load i64 (Arg.var sbloPtr) fun sv =>
                Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                  "brep_vkalg_bisect_rat_step" (Arg.var arenaPtr, Arg.var bPtr,
                   Arg.var (rp + 512#64), Arg.var (rp + 576#64), Arg.var sv, Arg.var rp, ())
                  fun rcE =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var rcE.fst)
                  (Arg.imm 1#64)) fun b3 => Expr.jnz (Arg.var b3.fst)
                  (Expr.jump doneCb (Arg.imm 1000#32, Arg.var rcJA, Arg.var it,
                    Arg.var rcE.fst, ()))
                  (Expr.jump Jcb.fst (Arg.var rcE.fst, ())))
               (Expr.jump Jcb.fst (Arg.var rcD.fst, ()))))) (fun p =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc6) (Arg.var p.fst) (Arg.imm 0#32))
        fun eq0 => Expr.jnz (Arg.var eq0.fst)
        (Expr.jump doneCa (Arg.imm 0#32, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
          Arg.imm 0#64, ()))
        (Expr.jump doneCa (Arg.imm 1000#32, Arg.var 1#64, Arg.var it,
          Arg.var p.snd.snd.snd.fst, ())))) mJA := by
  have hmJAHide : VkAlgHide _ := ⟨hmJA⟩; clear hmJA
  sym => fsteps_nogrp; ftactic =>
  rename_i cbPtr bsCb _ _ _ _ doneCb hDoneCb mCb hmCbEq
  have hRetCb := vk_cmpRet_push (p := cbPtr) hDoneRetCa
  have hmCbHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmJAHide.val hmCbEq⟩
  (try dsimp only)
  apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp) (hInA := hInBLoJ) (hInB := hInBHiJ)
  · exact fperm% hmCbHide.val
  · exact fun mF hmF =>
      ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 512#64) bloL ⋆ _) mF),
       vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 576#64) bhiL ⋆ _) mF)⟩
  · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
    have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr (fperm% hmE)) :
      (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mE)
    obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCb hRcE hNeE hWfE
      (vkAlgArenaExtends_trans hExt0JA hExtE) (fperm% sCab)
    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
  · intro stD mD hCbC hWfD hExtD hmD
    let cbV := vkAlgRatCmp (bloL.toRat stJA.limbs) (bhiL.toRat stJA.limbs)
    have hExt0D := vkAlgArenaExtends_trans hExt0JA hExtD
    have hInBLoD := (vkAlgRatInArena_extends hWfJA hWfD hExtD hInBLoJ).1
    have hInBHiD := (vkAlgRatInArena_extends hWfJA hWfD hExtD hInBHiJ).1
    apply vk_cmp_bisect_if_wp (hBisect := hBisect) (hWf := hWfD)
      (hPolyIn := (vkAlgListNumInArena_extends hWf hWfD hExt0D hRbPIn).1)
      (hInLo := hInBLoD) (hInHi := hInBHiD) hCbC hSbloC
    · exact fperm% hmD
    · exact fun mF hmF => (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).1
    · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
      have s7 := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
        (fperm% hmE : (VkAlgRatAt (rp + 384#64) aloJA ⋆ _) mE)) :
        (VkAlgRatAt (rp + 448#64) ahiJA ⋆ _) mE)
      have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4_slots rp c1Ptr c2Ptr saloPtr sbloPtr
        (fperm% s7)) : (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mE)
      obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCb hRcE hNeE hWfE
        (vkAlgArenaExtends_trans hExt0D hExtE) (fperm% sCab)
      exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
    · intro rcB stJB bloJB bhiJB mJB hWfJB hExtJB hInBLoJB hInBHiJB hBStep hBNo hmJB
      have hExt0JB := vkAlgArenaExtends_trans hExt0D hExtJB
      have hExtJAJB := vkAlgArenaExtends_trans hExtD hExtJB
      have hInALoJB := (vkAlgRatInArena_extends hWfJA hWfJB hExtJAJB hInALoJ).1
      have hALoExt := vkReal_rat_extends hWfJA hWfJB hExtJAJB hInALoJ
      have hAHiExt := vkReal_rat_extends hWfJA hWfJB hExtJAJB hInAHiJ
      have hBLoExt := vkReal_rat_extends hWfJA hWfD hExtD hInBLoJ
      have hBHiExt := vkReal_rat_extends hWfJA hWfD hExtD hInBHiJ
      have hRbExtD := vkAlgNumVal_map_extends hWf hWfD hExt0D hRbPIn
      have hIsoAJB : ∀ α : CReal,
          vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
            (ra.hi.toRat st.limbs) α →
          vkAlgIsoBracket (ra.poly.toIntList st.limbs) (aloJA.toRat stJB.limbs)
            (ahiJA.toRat stJB.limbs) α := fun α h => by
        rw [hALoExt, hAHiExt]; exact hIsoA α h
      have hIsoBJB : ∀ β : CReal,
          vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
            (rb.hi.toRat st.limbs) β →
          vkAlgIsoBracket (rb.poly.toIntList st.limbs) (bloJB.toRat stJB.limbs)
            (bhiJB.toRat stJB.limbs) β := by
        intro β hB
        by_cases hlt : cbV < 0
        · have hltR : vkAlgRatToReal (bloL.toRat stJA.limbs) <
              vkAlgRatToReal (bhiL.toRat stJA.limbs) :=
            vkReal_ratCmp_lt_real (vkReal_rat_valid hInBLoJ) (vkReal_rat_valid hInBHiJ)
              (by rcases hCbC with h | h | h <;> omega)
          have hStp := hBStep hlt
          unfold VkAlgPoly1Model.toIntList at hStp
          rw [hRbExtD, hBLoExt, hBHiExt] at hStp
          exact (vkAlg_bisectStepVal_preserves_iso (vkReal_rat_valid hInBLoJ)
            (vkReal_rat_valid hInBHiJ) (vkReal_rat_valid hInBLoJB) (vkReal_rat_valid hInBHiJB)
            (hIsoB β hB) (hSbloInv hltR) hStp).1
        · obtain ⟨h1, h2⟩ := hBNo hlt
          rw [h1, h2, hBLoExt, hBHiExt]; exact hIsoB β hB
      have hSbloJB : vkAlgRatToReal (bloJB.toRat stJB.limbs) <
          vkAlgRatToReal (bhiJB.toRat stJB.limbs) →
          sbloV = vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st.limbs)
            (vkAlgRatToReal (bloJB.toRat stJB.limbs))) := by
        intro hlt'
        by_cases hlt : cbV < 0
        · have hltR : vkAlgRatToReal (bloL.toRat stJA.limbs) <
              vkAlgRatToReal (bhiL.toRat stJA.limbs) :=
            vkReal_ratCmp_lt_real (vkReal_rat_valid hInBLoJ) (vkReal_rat_valid hInBHiJ)
              (by rcases hCbC with h | h | h <;> omega)
          have hStp := hBStep hlt
          unfold VkAlgPoly1Model.toIntList at hStp
          rw [hRbExtD, hBLoExt, hBHiExt] at hStp
          dsimp only [vkAlgBisectStepVal] at hStp
          let midR := (vkAlgRatToReal (bloL.toRat stJA.limbs) +
            vkAlgRatToReal (bhiL.toRat stJA.limbs)) / (2 : CReal)
          by_cases hsm0 : vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st.limbs) midR) = 0
          · obtain ⟨h1, h2⟩ := hStp.1 hsm0; rw [h1, h2] at hlt'; exact absurd rfl hlt'.2
          · by_cases hsmS :
                vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st.limbs) midR) = sbloV
            · obtain ⟨h1, _⟩ := hStp.2.1 hsm0 hsmS; rw [h1]; exact hsmS.symm
            · obtain ⟨h1, _⟩ := hStp.2.2 hsm0 hsmS; rw [h1]; exact hSbloInv hltR
        · obtain ⟨h1, h2⟩ := hBNo hlt
          rw [h1, h2, hBLoExt, hBHiExt] at hlt'; rw [h1, hBLoExt]; exact hSbloInv hlt'
      have hLdCaJB : loadVal mJB i64 caPtr = some (BitVec.ofInt 64 caV) :=
        loadVal_cell64 (fperm% hmJB : (cell64 caPtr _ ⋆ _) mJB)
      have hLdCbJB : loadVal mJB i64 cbPtr = some (BitVec.ofInt 64 cbV) :=
        loadVal_cell64 (fperm% hmJB : (cell64 cbPtr _ ⋆ _) mJB)
      have hmJBHide : VkAlgHide _ := ⟨hmJB⟩; clear hmJB
      apply wp_join_group (ts := []) (P := fun () mS0 => mJB = mS0)
      · rintro _Js ⟨⟩ mS0 rfl; sym => fsteps_nogrp; ftactic =>
        exact vk_stack8_exit (fperm% hmJBHide.val : (cell64 cbPtr _ ⋆ _) mJB) fun m1 hm1 => by
          sym => fsteps_nogrp; ftactic =>
          exact hNextIt rcB stJB aloJA ahiJA bloJB bhiJB m1 hWfJB hExt0JB hInALoJB
            (vkAlgRatInArena_extends hWfJA hWfJB hExtJAJB hInAHiJ).1
            hInBLoJB hInBHiJB hIsoAJB hIsoBJB hSbloJB hALoExt hAHiExt (fperm% hm1)
      intro Js hJs
      apply vkAlg_wp_load64 hLdCaJB; sym =>
        fsteps_nogrp
        · ftactic =>
          have hCa0 : caV = 0 :=
            (vkReal_bv_ofInt_inj hCaC (Or.inr (Or.inl rfl))).mp (by assumption)
          apply vkAlg_wp_load64 hLdCbJB; sym =>
            fsteps_nogrp
            · ftactic =>
              have hCb0 : cbV = 0 :=
                (vkReal_bv_ofInt_inj hCbC (Or.inr (Or.inl rfl))).mp (by assumption)
              have hEqA : vkAlgRatToReal (aloJA.toRat stJB.limbs) =
                  vkAlgRatToReal (ahiJA.toRat stJB.limbs) := by
                rw [hALoExt, hAHiExt]; exact hCa0Eq hCa0
              have hEqB : vkAlgRatToReal (bloJB.toRat stJB.limbs) =
                  vkAlgRatToReal (bhiJB.toRat stJB.limbs) := by
                obtain ⟨h1, h2⟩ := hBNo (by omega)
                rw [h1, h2, hBLoExt, hBHiExt]
                exact vkReal_ratCmp_eq_real (vkReal_rat_valid hInBLoJ) (vkReal_rat_valid hInBHiJ)
                  hCb0
              (try dsimp only)
              apply vk_cmp_rat_cmp_p16 (hRatCmp := hRatCmp) (hInA := hInALoJB) (hInB := hInBLoJB)
              · exact fperm% hmJBHide.val
              · exact fun mF hmF =>
                  ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 384#64) aloJA ⋆ _) mF),
                   vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 512#64) bloJB ⋆ _) mF)⟩
              intro rcF stF mF hRcF hWfF hExtF hFOk hFErr
              have hExt0F := vkAlgArenaExtends_trans hExt0JB hExtF
              sym => fsteps_nogrp; ftactic =>
              by_cases h1 : rcF = 1#64
              · subst h1; obtain ⟨hCF, hmF⟩ := hFOk rfl
                have hCmpVal : ∀ α β : CReal,
                    vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
                      (ra.hi.toRat st.limbs) α →
                    vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
                      (rb.hi.toRat st.limbs) β →
                    vkAlgRatCmp (aloJA.toRat stJB.limbs) (bloJB.toRat stJB.limbs) =
                      vkAlgRealSign (α - β) := fun α β hA hB =>
                  vkReal_cmp_of_points (vkReal_rat_valid hInALoJB) (vkReal_rat_valid hInBLoJB)
                    hEqA hEqB α β (hIsoAJB α hA) (hIsoBJB β hB)
                have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr
                  (fperm% hmF)) : (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mF)
                obtain ⟨m', hSep, hD⟩ := vk_cmpRet_ok hRetCb hCF hCmpVal hWfF hExt0F (fperm% sCab)
                exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
              · have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr
                  (fperm% (hFErr h1))) : (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mF)
                obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCb hRcF h1 hWfF hExt0F (fperm% sCab)
                exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
            · ftactic => exact rfl
        · ftactic => exact rfl

#assert_std3 vkReal_rat_valid
#assert_std3 vkReal_rat_zeroPad
#assert_std3 vkReal_rat_extends
#assert_std3 vkReal_bv_ofInt_inj
#assert_std3 vkReal_bv_ofInt_slt0
#assert_std3 vkReal_bv_ofInt_sgt0
#assert_std3 vkReal_ratCmp_real
#assert_std3 vkReal_eval_sgn_real
#assert_std3 vkReal_rat_scale_eq
#assert_std3 vkReal_rat_dbl_eq
#assert_std3 vkReal_mid_val
#assert_std3 vkReal_realSign_eq_iff
#assert_std3 vkReal_pow2_pos
#assert_std3 vkReal_pow2_mono
#assert_std3 vkReal_div_pow2_mono
#assert_std3 vkReal_div_pow2_succ
#assert_std3 vkReal_refine_inv_init
#assert_std3 vkReal_refine_inv_step
#assert_std3 vkReal_refine_early_eq
#assert_std3 vkReal_refine_early_slo0
#assert_std3 vkReal_cmp_lt_of_sep
#assert_std3 vkReal_cmp_gt_of_sep
#assert_std3 vkReal_cmp_eq_of_common_root
#assert_std3 vkReal_cmp_of_points
#assert_std3 vkReal_ratCmp_lt_real
#assert_std3 vkReal_ratCmp_eq_real
#assert_std3 vkReal_ratCmp_gt_real
#assert_std3 vk_slot8_of_cell
#assert_std3 vk_slot8_2
#assert_std3 vk_sep_split_eq
#assert_std3 vk_stack8_of_eq_bytes0
#assert_std3 vk_stack8_exit
#assert_std3 vk_stack8_exit_slot
#assert_std3 vk_prefix12_to_limbs
#assert_std3 vk_limbs_to_prefix12
#assert_std3 vk_pos_mul
#assert_std3 vk_pos_dbl
#assert_std3 vk_intSign_cases
#assert_std3 vk_ratAt_open
#assert_std3 vk_ratAt_close
#assert_std3 vk_p16_wf
#assert_std3 vk_call_bi_mul_ret_chk
#assert_std3 vk_call_bi_add_chk
#assert_std3 vk_call_copy_num
#assert_std3 vk_call_copy_rat
#assert_std3 vk_cmp_rat_cmp_p16
#assert_std3 vk_call_rat_cmp_p16_chk
#assert_std3 vk_call_eval_p16_chk
#assert_std3 vk_call_bisect_chk
#assert_std3 vk_bisect_close_err_rats
#assert_std3 vk_realHdr_to_poly1Ro
#assert_std3 vk_real_to_slots20
#assert_std3 vk_realAt_close
#assert_std3 vk_cmp_scrG_open
#assert_std3 vk_cmp_scrG_close
#assert_std3 vk_cmp_scrG_close_at
#assert_std3 vk_cmp_scrG_close_slot
#assert_std3 vk_cmp_scrLoop_open
#assert_std3 vk_cmp_scrLoop_close
#assert_std3 vk_cmp_scrLoop_close_at
#assert_std3 vk_poly1BufAt_inArena
#assert_std3 vk_cmp_gcd_p16
#assert_std3 vk_cmp_sturm_p16
#assert_std3 vk_cmpRet_push
#assert_std3 vk_cmpRet_err
#assert_std3 vk_cmpRet_ok
#assert_std3 vk_cmp_open0
#assert_std3 vk_scr_loads
#assert_std3 vk_cmpRet_done
#assert_std3 vk_cmp_early_rat_chk
#assert_std3 vk_cmp_ov_minmax
#assert_std3 vk_store_cmp_imm
#assert_std3 vk_cmp_close_s4_slots
#assert_std3 vk_cmp_close_s4
#assert_std3 vk_cmpRet_err_s4
#assert_std3 vk_cmpRet_ok_s4
#assert_std3 vk_poly1BufAt_eq_ro
#assert_std3 vk_cmp_g_branch_wp
#assert_std3 vk_cmp_bisect_if_wp
#assert_std3 vk_cmp_cb_eq_wp

end LeanQbe.T.Examples.BRep.Proofs
