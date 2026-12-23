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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealHelpers
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Grind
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
# Layer 3 Curve Fiber Certification Core WPs (`BRep/Proofs/VKernelAlgCertCoreWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`) WP proofs:
1. `brep_vkalg_check_fiber_side_wp` (fn 22a)
2. `brep_vkalg_cert_curve_fibers_wp` (fn 22b)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 0. Pure Mathematical Helpers for Fiber-Side & Curve-Fiber Certification -/

section VkCcCRealMath

private noncomputable def vk_cc_powNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vk_cc_powNC x n

private noncomputable def vk_cc_zpowNC (x : CReal) : Int → CReal
  | .ofNat n => vk_cc_powNC x n
  | .negSucc n => (vk_cc_powNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vk_cc_powNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vk_cc_zpowNC⟩

private theorem vk_cc_zpow_neg (a : CReal) (n : Int) :
    vk_cc_zpowNC a (-n) = (vk_cc_zpowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vk_cc_powNC a (j + 1))).symm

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
  pow_succ a n := CReal.mul_comm a (vk_cc_powNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vk_cc_powNC a n)
  zpow_neg := vk_cc_zpow_neg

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

private theorem vk_cc_rat_den1 (z : Int) :
    vkAlgRatToReal ⟨z, 1⟩ = CReal.ofRat (z : Rat) := by
  unfold vkAlgRatToReal
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  rw [h1]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel CReal.one_ne_zero]

private theorem vk_cc_rat_den1_neg (z : Int) :
    vkAlgRatToReal ⟨-z, 1⟩ = -CReal.ofRat (z : Rat) := by
  rw [vk_cc_rat_den1, vkAlg_ofInt_neg]

private theorem vk_cc_umid_real {u0 u1 : VkAlgRat} {un ud : Int}
    (h0 : u0.Valid) (h1 : u1.Valid)
    (hN : un = u0.num * u1.den + u1.num * u0.den)
    (hD : ud = u0.den * u1.den + u0.den * u1.den) :
    vkAlgRatToReal ⟨un, ud⟩ = (vkAlgRatToReal u0 + vkAlgRatToReal u1) / (2 : CReal) := by
  have hd01 : 0 < u0.den * u1.den := Int.mul_pos h0 h1
  rw [hN, hD, vkReal_mid_val hd01, vkReal_rat_scale_eq h0 h1,
    show u0.den * u1.den = u1.den * u0.den by rw [Int.mul_comm],
    vkReal_rat_scale_eq h1 h0]

private theorem vk_cc_vcut_real {aI bI cI p q : Int} {vcut : VkAlgRat}
    (hq : 0 < q) (hb : bI ≠ 0)
    (hV : vcut = ⟨aI * p + cI * q, -(bI * q)⟩ ∨ vcut = ⟨-(aI * p + cI * q), bI * q⟩) :
    vkAlgRatToReal vcut =
      -(CReal.ofRat (aI : Rat) * vkAlgRatToReal ⟨p, q⟩ + CReal.ofRat (cI : Rat)) /
        CReal.ofRat (bI : Rat) := by
  have hqNe : CReal.ofRat (q : Rat) ≠ 0 := (vkAlg_ofInt_pos hq).2.symm
  have hbNe : CReal.ofRat (bI : Rat) ≠ 0 := vkAlg_ofInt_ne_zero hb
  have hbqNe : CReal.ofRat (bI : Rat) * CReal.ofRat (q : Rat) ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hbNe hqNe
  have hnbqNe : -(CReal.ofRat (bI : Rat) * CReal.ofRat (q : Rat)) ≠ 0 := fun h0 =>
    hbqNe (by grind)
  rcases hV with rfl | rfl <;>
    (unfold vkAlgRatToReal
     rw [vkAlg_ofInt_neg, vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkAlg_ofInt_mul]
     grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hqNe, CReal.mul_inv_cancel hbNe,
       CReal.mul_inv_cancel hbqNe, CReal.mul_inv_cancel hnbqNe])

private theorem vk_cc_fiber_ok_of_side {fsfP : VkAlgPoly2} {lu lv bNeg mode : Nat}
    {uq : VkAlgRat} {aI bI cI : Int} {pfInt : List Int} {vCutR : CReal} {isMid : Bool}
    (hFsfLen : fsfP.length = lv) (hRowLen : ∀ row ∈ fsfP, row.length = lu)
    (hUqV : uq.Valid)
    (hBSign : (bNeg = 0 → 0 < bI) ∧ (bNeg = 1 → bI < 0) ∧ (bNeg = 0 ∨ bNeg = 1))
    (hMode : (bNeg = 0 → isMid = true → mode = 0) ∧ (bNeg = 0 → isMid = false → mode = 1) ∧
      (bNeg = 1 → isMid = true → mode = 2) ∧ (bNeg = 1 → isMid = false → mode = 3))
    (hVcut : vCutR = -(CReal.ofRat (aI : Rat) * vkAlgRatToReal uq + CReal.ofRat (cI : Rat)) /
      CReal.ofRat (bI : Rat))
    (hPfEq : 0 < lu → 0 < lv →
      pfInt = vkAlgPoly1Norm (vkAlgPoly2EvalURat fsfP (lu - 1) uq.num uq.den))
    (hSide : vkAlgPoly1Norm pfInt ≠ [] → vkAlgFiberSideOk pfInt vCutR mode)
    (hlu : 0 < lu) (hlv : 0 < lv)
    (hlcNe : vkAlgEvalPoly1Real (vkAlgPoly2LcV fsfP) (vkAlgRatToReal uq) ≠ (0 : CReal)) :
    ∀ v : CReal, vkAlgEvalPoly2Real fsfP (vkAlgRatToReal uq) v = (0 : CReal) →
      if isMid then
        (0 : CReal) < CReal.ofRat (aI : Rat) * vkAlgRatToReal uq +
          CReal.ofRat (bI : Rat) * v + CReal.ofRat (cI : Rat)
      else
        (0 : CReal) ≤ CReal.ofRat (aI : Rat) * vkAlgRatToReal uq +
          CReal.ofRat (bI : Rat) * v + CReal.ofRat (cI : Rat) := by
  have hPfNe : vkAlgPoly1Norm pfInt ≠ [] := by
    rw [hPfEq hlu hlv, vkAlgPoly1Norm_idemp]
    intro hNil
    have hAt := congrArg (fun l => l.getD (lv - 1) 0) hNil
    rw [vkAlgPoly1Norm_getD, List.getD_nil] at hAt
    have hIdx : lv - 1 < fsfP.length := by omega
    have hLast : fsfP.getLastD [] = fsfP[lv - 1]'hIdx := by
      have hne : fsfP ≠ [] := by intro h0; rw [h0] at hFsfLen; simp at hFsfLen; omega
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
        List.getLast_eq_getElem]; congr 1; rw [hFsfLen]
    have hRowL : (fsfP[lv - 1]'hIdx).length = lu := hRowLen _ (List.getElem_mem hIdx)
    have hEvalAt : (vkAlgPoly2EvalURat fsfP (lu - 1) uq.num uq.den).getD (lv - 1) 0 =
        vkAlgEvalPoly1Hom (fsfP.getLastD []) uq.num uq.den := by
      unfold vkAlgPoly2EvalURat
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hIdx]), Option.getD_some,
        List.getElem_map, hRowL, show lu - 1 + 1 - lu = 0 by omega, List.replicate_zero,
        List.append_nil, hLast]
    rw [hEvalAt] at hAt
    have hSgn := vkReal_eval_sgn_real (fsfP.getLastD []) hUqV
    rw [hAt, show vkAlgIntSign 0 = 0 by rfl] at hSgn
    have hR0 := vkReal_realSign_eq_iff.2.1.mp hSgn.symm
    exact hlcNe (by unfold vkAlgPoly2LcV; rw [vkAlgEvalPoly1Real_norm]; exact hR0)
  have hOk := hSide hPfNe
  intro v hv0
  have hPfV0 : vkAlgEvalPoly1Real pfInt v = 0 := by
    rw [hPfEq hlu hlv, vkAlgEvalPoly1Real_norm,
      vkAlgPoly2EvalURat_exact fsfP (lu - 1) uq hUqV
        (fun r hr => by rw [hRowLen r hr]; omega) v, hv0, CReal.mul_zero]
  rcases hBSign.2.2 with rfl | rfl
  · have hbPos : (0 : CReal) < CReal.ofRat (bI : Rat) := vkAlg_ofInt_pos (hBSign.1 rfl)
    have hbNe : CReal.ofRat (bI : Rat) ≠ 0 := hbPos.2.symm
    have hDiv : CReal.ofRat (bI : Rat) *
        (-(CReal.ofRat (aI : Rat) * vkAlgRatToReal uq + CReal.ofRat (cI : Rat)) /
          CReal.ofRat (bI : Rat)) =
        -(CReal.ofRat (aI : Rat) * vkAlgRatToReal uq + CReal.ofRat (cI : Rat)) := by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hbNe]
    cases isMid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hm1 := hMode.2.1 rfl rfl
      rw [hm1] at hOk; unfold vkAlgFiberSideOk at hOk; simp only [show (1 = 0) = False by decide,
        ↓reduceIte] at hOk
      have hle := CReal.mul_le_mul_of_nonneg_left (hOk v hPfV0) hbPos.1
      rw [hVcut, hDiv] at hle; grind
    · simp only [↓reduceIte]
      have hm0 := hMode.1 rfl rfl
      rw [hm0] at hOk; unfold vkAlgFiberSideOk at hOk; simp only [↓reduceIte] at hOk
      have hlt := vkAlg_mul_lt_of_pos_left (hOk v hPfV0) hbPos
      rw [hVcut, hDiv] at hlt; grind
  · have hbNeg : CReal.ofRat (bI : Rat) < 0 := by
      have hp := vkAlg_ofInt_pos (z := -bI) (by have := hBSign.2.1 rfl; omega)
      rw [vkAlg_ofInt_neg] at hp; grind
    have hnbPos : (0 : CReal) < -CReal.ofRat (bI : Rat) := by grind
    have hbNe : CReal.ofRat (bI : Rat) ≠ 0 := hbNeg.2
    have hDiv : (-CReal.ofRat (bI : Rat)) *
        (-(CReal.ofRat (aI : Rat) * vkAlgRatToReal uq + CReal.ofRat (cI : Rat)) /
          CReal.ofRat (bI : Rat)) =
        CReal.ofRat (aI : Rat) * vkAlgRatToReal uq + CReal.ofRat (cI : Rat) := by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hbNe]
    cases isMid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hm3 := hMode.2.2.2 rfl rfl
      rw [hm3] at hOk; unfold vkAlgFiberSideOk at hOk
      simp only [show (3 = 0) = False by decide, show (3 = 1) = False by decide,
        show (3 = 2) = False by decide, ↓reduceIte] at hOk
      have hle := CReal.mul_le_mul_of_nonneg_left (hOk v hPfV0) hnbPos.1
      rw [hVcut, hDiv, CReal.neg_mul] at hle; grind
    · simp only [↓reduceIte]
      have hm2 := hMode.2.2.1 rfl rfl
      rw [hm2] at hOk; unfold vkAlgFiberSideOk at hOk
      simp only [show (2 = 0) = False by decide, show (2 = 1) = False by decide, ↓reduceIte] at hOk
      have hlt := vkAlg_mul_lt_of_pos_left (hOk v hPfV0) hnbPos
      rw [hVcut, hDiv, CReal.neg_mul] at hlt; grind

end VkCcCRealMath

private theorem vk_cc_numVal_natAbs (limbs : List Nat) (n : VkAlgNumModel) :
    (vkAlgNumVal limbs n).natAbs = vkAlgLimbsVal (vkAlgNumSlice limbs n) := by
  unfold vkAlgNumVal; split <;> simp

private theorem vk_cc_numVal_set_neg0 (limbs : List Nat) (n : VkAlgNumModel) :
    vkAlgNumVal limbs { n with neg := 0 } = ((vkAlgNumVal limbs n).natAbs : Int) := by
  unfold vkAlgNumVal; simp only [show (0 = 1) = False by decide, ↓reduceIte, vkAlgNumSlice]
  split <;> simp

private theorem vk_cc_numVal_set_neg1 (limbs : List Nat) (n : VkAlgNumModel) (hn0 : n.neg = 0) :
    vkAlgNumVal limbs { n with neg := 1 } = -vkAlgNumVal limbs n := by
  unfold vkAlgNumVal; simp [hn0, vkAlgNumSlice]

private theorem vk_cc_numVal_neg0_of_neg1 (limbs : List Nat) (n : VkAlgNumModel) (hn1 : n.neg = 1) :
    vkAlgNumVal limbs { n with neg := 0 } = -vkAlgNumVal limbs n := by
  unfold vkAlgNumVal; simp [hn1, vkAlgNumSlice]

private theorem vk_cc_numVal_flip_neg (limbs : List Nat) (n : VkAlgNumModel)
    (hWf : VkAlgNumWf limbs n) :
    (0 < n.len → vkAlgNumVal limbs { n with neg := 1 - n.neg } = -vkAlgNumVal limbs n) ∧
    (n.len = 0 → vkAlgNumVal limbs n = 0) := by
  refine ⟨fun _ => ?_, fun h0 => ?_⟩
  · have hle := hWf.2.2.1; unfold vkAlgNumVal; simp only [vkAlgNumSlice]
    rcases (show n.neg = 0 ∨ n.neg = 1 by omega) with h | h <;> simp [h]
  · unfold vkAlgNumVal vkAlgNumSlice; simp [h0, hWf.2.2.2.1 h0, vkAlgLimbsVal]

private theorem vk_cc_numAt_ne_ro {p1 p2 : BitVec 64} {n1 n2 : VkAlgNumModel}
    {F : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkAlgNumAt p1 n1 ⋆ Eq mR ⋆ F) m) (hRo : VkAlgNumRoAt p2 n2 mR) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨mA, mB, hu, hdj, ⟨_, _, _, _, hArr⟩, hB⟩ :=
    sep_iff.mp (fperm% hm : (VkAlgNumAt p1 n1 ⋆ (Eq mR ⋆ F)) m)
  unfold vkAlgNumWords at hArr; rw [vkAlg_array64_four_eq] at hArr
  have hc : (cell64 p1 (BitVec.ofNat 64 n1.off) ⋆ (_ ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hB⟩)
  let v2 := BitVec.ofNat 64 n2.off
  obtain ⟨_, hm'⟩ := store_cell64 (v2 + 1#64) hc
  have h1 := loadVal_cell64 hm'
  have h2 := loadVal_frame (fperm% hm' : (Eq mR ⋆ _) _) hRo.2.2.2.2.1
  rw [h1] at h2
  have h3 := congrArg (· - v2) (Option.some.inj h2)
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at h3
  exact absurd h3 (by decide)

private theorem vk_cc_fiber_side_ok_len_le1 {p : List Int} {vCut : CReal} {sideMode : Nat}
    (hle : p.length ≤ 1) (hne : vkAlgPoly1Norm p ≠ []) :
    vkAlgFiberSideOk p vCut sideMode := by
  cases p with
  | nil => exact absurd rfl hne
  | cons c0 tail =>
    cases tail with
    | nil =>
      have hc0 : c0 ≠ 0 := by intro h0; subst h0; exact hne rfl
      have hno : ∀ v : CReal, vkAlgEvalPoly1Real [c0] v ≠ (0 : CReal) := fun v h0 => by
        simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero] at h0
        exact vkAlg_ofInt_ne_zero hc0 h0
      unfold vkAlgFiberSideOk; split
      · exact fun v hv => absurd hv (hno v)
      · split
        · exact fun v hv => absurd hv (hno v)
        · split
          · exact fun v hv => absurd hv (hno v)
          · exact fun v hv => absurd hv (hno v)
    | cons _ _ => simp at hle

private theorem vk_cc_rootsIn_lt_len {p : List Int} {a b : CReal} {cnt : Nat}
    (hpNe : vkAlgPoly1Norm p ≠ []) (hR : vkAlgRealRootsIn p a b cnt) : cnt < p.length := by
  obtain ⟨rs, hpw, hlen, hiff⟩ := hR.2 hpNe
  have hne : PairwiseNe rs := by
    clear hlen hiff; induction hpw with
    | nil => trivial
    | @cons x xs hx _ ih => exact ⟨fun y hy => (hx y hy).2, ih⟩
  apply Classical.byContradiction; intro hge
  let pn := vkAlgPoly1Norm p
  have hle : pn.length ≤ rs.length := Nat.le_trans (vkAlgPoly1Norm_length_le p) (by omega)
  let rp : List CReal := pn.map fun (c : Int) => CReal.ofRat (c : Rat)
  have hall0 := vkEvalRealPoly_eq_zero_of_too_many_roots rp rs hne (by simp [rp, hle])
    (fun r hr => by
      rw [← vkAlg_eval_eq_evalRealPoly, vkAlgEvalPoly1Real_norm]; exact ((hiff r).mp hr).2.2)
  exact vkAlg_ofInt_ne_zero (vkAlgPoly1Norm_last_ne hpNe)
    (hall0 _ (List.mem_map.mpr ⟨pn.getLast hpNe, List.getLast_mem hpNe, rfl⟩))

private theorem vk_cc_side_branch_le1 {pv : List Int} {vCut : VkAlgRat}
    {mode M cnt0 : Nat} {cntI : BitVec 64}
    (hModeLe : mode ≤ 1) (hvcV : vCut.Valid) (hM : ∀ c ∈ pv, c.natAbs ≤ M)
    (hCntLt : cnt0 < 2 ^ 64)
    (hRoots : vkAlgRealRootsIn pv
      (-CReal.ofRat (((M + vCut.num.natAbs + 2 : Nat) : Int) : Rat))
      (vkAlgRatToReal vCut) cnt0)
    (hCntI : (mode = 1 → vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0 →
        cntI = BitVec.ofNat 64 (cnt0 - 1)) ∧
      ((mode ≠ 1 ∨ vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) ≠ 0) →
        cntI = BitVec.ofNat 64 cnt0)) :
    vkAlgPoly1Norm pv ≠ [] → (cntI = 0#64 ↔ vkAlgFiberSideOk pv (vkAlgRatToReal vCut) mode) := by
  intro hpvNe
  by_cases hm0 : mode = 0
  · subst hm0
    rw [hCntI.2 (Or.inl (by omega)),
      show (BitVec.ofNat 64 cnt0 = 0#64 ↔ cnt0 = 0) from
        ⟨vkAlg_bv64_eq0_nat hCntLt, fun h => by rw [h]⟩]
    exact vkAlg_check_fiber_side_exact hpvNe hvcV hM
      ⟨fun _ => hRoots, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · have hm1 : mode = 1 := by omega
    subst hm1
    by_cases h0 : vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0
    · rw [hCntI.1 rfl h0,
        show (BitVec.ofNat 64 (cnt0 - 1) = 0#64 ↔ cnt0 - 1 = 0) from
          ⟨vkAlg_bv64_eq0_nat (by omega), fun h => by rw [h]⟩]
      exact vkAlg_check_fiber_side_exact hpvNe hvcV hM
        ⟨fun h => by omega, fun _ => ⟨cnt0, hRoots, fun _ => rfl, fun hn => absurd h0 hn⟩,
         fun h => by omega, fun h => by omega⟩
    · rw [hCntI.2 (Or.inr h0),
        show (BitVec.ofNat 64 cnt0 = 0#64 ↔ cnt0 = 0) from
          ⟨vkAlg_bv64_eq0_nat hCntLt, fun h => by rw [h]⟩]
      exact vkAlg_check_fiber_side_exact hpvNe hvcV hM
        ⟨fun h => by omega, fun _ => ⟨cnt0, hRoots, fun he => absurd he h0, fun _ => rfl⟩,
         fun h => by omega, fun h => by omega⟩

private theorem vk_cc_side_branch_gt1 {pv : List Int} {vCut : VkAlgRat}
    {mode M cnt0 : Nat} {cntI : BitVec 64}
    (hModeGe : 2 ≤ mode) (hvcV : vCut.Valid) (hM : ∀ c ∈ pv, c.natAbs ≤ M)
    (hLenLe : pv.length ≤ 33) (hCntLt : cnt0 < 2 ^ 64)
    (hRoots : vkAlgRealRootsIn pv (vkAlgRatToReal vCut)
      (CReal.ofRat (((M + vCut.num.natAbs + 2 : Nat) : Int) : Rat)) cnt0)
    (hCntI : (mode = 2 → vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0 →
        cntI = BitVec.ofNat 64 cnt0 + 1#64) ∧
      ((mode ≠ 2 ∨ vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) ≠ 0) →
        cntI = BitVec.ofNat 64 cnt0)) :
    vkAlgPoly1Norm pv ≠ [] → (cntI = 0#64 ↔ vkAlgFiberSideOk pv (vkAlgRatToReal vCut) mode) := by
  intro hpvNe
  have hCntSmall : cnt0 < pv.length := vk_cc_rootsIn_lt_len hpvNe hRoots
  by_cases hm2 : mode = 2
  · subst hm2
    by_cases h0 : vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0
    · have hAdd : BitVec.ofNat 64 cnt0 + 1#64 = BitVec.ofNat 64 (cnt0 + 1) :=
        BitVec.eq_of_toNat_eq (by
          rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat hCntLt]; omega),
            vkAlg_bv64_ofNat_toNat hCntLt, vkAlg_bv64_ofNat_toNat (by omega)])
      rw [hCntI.1 rfl h0, hAdd,
        show (BitVec.ofNat 64 (cnt0 + 1) = 0#64 ↔ cnt0 + 1 = 0) from
          ⟨vkAlg_bv64_eq0_nat (by omega), fun h => by rw [h]⟩]
      exact vkAlg_check_fiber_side_exact hpvNe hvcV hM
        ⟨fun h => by omega, fun h => by omega,
         fun _ => ⟨cnt0, hRoots, fun _ => rfl, fun hn => absurd h0 hn⟩, fun h => by omega⟩
    · rw [hCntI.2 (Or.inr h0),
        show (BitVec.ofNat 64 cnt0 = 0#64 ↔ cnt0 = 0) from
          ⟨vkAlg_bv64_eq0_nat hCntLt, fun h => by rw [h]⟩]
      exact vkAlg_check_fiber_side_exact hpvNe hvcV hM
        ⟨fun h => by omega, fun h => by omega,
         fun _ => ⟨cnt0, hRoots, fun he => absurd he h0, fun _ => rfl⟩, fun h => by omega⟩
  · rw [hCntI.2 (Or.inl hm2),
      show (BitVec.ofNat 64 cnt0 = 0#64 ↔ cnt0 = 0) from
        ⟨vkAlg_bv64_eq0_nat hCntLt, fun h => by rw [h]⟩]
    exact vkAlg_check_fiber_side_exact hpvNe hvcV hM
      ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hRoots⟩

/-! ## 1. Private Stack-Slot, `VkAlgNum`, & `VkAlgRat` Helpers -/

private theorem vk_stack8_enter0 {p : BitVec 64} {bs : List UInt8} {P : Mem 64 → Prop}
    {m m_all : Mem 64} (hlen : bs.length = 8)
    (hm : P m) (hall : (Eq m ⋆ bytes p bs) m_all) :
    storeOk m_all i64 p ∧ (cell64 p 0#64 ⋆ P) (storeMem m_all i64 p 0#64) := by
  obtain ⟨_, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hall
  obtain ⟨xs, hxsLen, hArr⟩ := region_to_array64 1 (by decide) ⟨bs, hlen, hbs.symm⟩
  match xs, hxsLen with
  | [v0], _ =>
    rw [array64_cons, array64_nil, sep_emp] at hArr
    have h1 : (cell64 p v0 ⋆ P) m_all := fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hArr⟩)
    exact store_cell64 0#64 h1

private theorem vk_numSlot_store_eqR {p : BitVec 64} (n : VkAlgNumModel)
    (hoff : n.off < 2 ^ 64) (hlen : n.len < 2 ^ 64)
    (hneg : n.neg < 2 ^ 64) (hpad : n.pad < 2 ^ 64)
    {F : Mem 64 → Prop} {mR m : Mem 64} (hm : (VkAlgNumSlot p ⋆ (F ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ P1, (P1 ⋆ Eq mR) m1) ∧ (∃ P2, (P2 ⋆ Eq mR) m2) ∧
    (VkAlgNumAt p n ⋆ F ⋆ Eq mR) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ (F ⋆ Eq mR)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ⟨_, fperm% m1⟩, ⟨_, fperm% m2⟩, ?_⟩
    have hmA : (array64 p (vkAlgNumWords n) ⋆ (F ⋆ Eq mR))
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      unfold vkAlgNumWords; rw [vkAlg_array64_four_eq]; exact fperm% m4
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    have hRes : (VkAlgNumAt p n ⋆ (F ⋆ Eq mR)) _ :=
      sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hoff, hlen, hneg, hpad, hA'⟩, hB'⟩
    exact fperm% hRes

private theorem vk_numAt_store_neg {p : BitVec 64} {n : VkAlgNumModel} {newNeg : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hNegLt : newNeg < 2 ^ 64)
    (hm : (VkAlgNumAt p n ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (VkAlgNumAt p { n with neg := newNeg } ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 newNeg)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨h0, h1, _, h3, hArr⟩, hR⟩ := sep_iff.mp hm
  have hmA : (array64 p (vkAlgNumWords n) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hR⟩
  obtain ⟨ok, hm'⟩ := store_array64 (BitVec.ofNat 64 newNeg) (i := 2) (by simp [vkAlgNumWords]) hmA
  simp only [vkAlgNumWords, List.set_cons_succ, List.set_cons_zero] at ok hm'
  obtain ⟨m1', m2', hu', hdj', hArr', hR'⟩ := sep_iff.mp hm'
  exact ⟨ok, sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨h0, h1, hNegLt, h3, hArr'⟩, hR'⟩⟩

private theorem vk_numInArena_zero {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hOff : off ≤ st.len) :
    VkAlgNumInArena st ⟨off, 0, 0, 0⟩ := by
  have h1 := hWf.1; have h3 := hWf.2.2.1
  exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
    fun _ => rfl, fun k hk => by dsimp at hk; omega, fun h => by dsimp at h; omega⟩

private theorem vk_numInArena_set_neg0 {st : VkAlgArenaState} {n : VkAlgNumModel}
    (hIn : VkAlgNumInArena st n) :
    VkAlgNumInArena st { n with neg := 0 } :=
  ⟨hIn.1, hIn.2.1, hIn.2.2.1, by dsimp; omega, fun _ => rfl,
    hIn.2.2.2.2.2.1, hIn.2.2.2.2.2.2⟩

private theorem vk_numInArena_set_neg {st : VkAlgArenaState} {n : VkAlgNumModel} {neg' : Nat}
    (hIn : VkAlgNumInArena st n) (hPos : 0 < n.len) (hLe1 : neg' ≤ 1) :
    VkAlgNumInArena st { n with neg := neg' } :=
  ⟨hIn.1, hIn.2.1, hIn.2.2.1, hLe1, fun h0 => by dsimp at h0; omega,
    hIn.2.2.2.2.2.1, hIn.2.2.2.2.2.2⟩

private theorem vk_numVal_nonneg_of_neg0 {limbs : List Nat} {n : VkAlgNumModel}
    (hNeg : n.neg = 0) : 0 ≤ vkAlgNumVal limbs n := by
  unfold vkAlgNumVal; simp only [hNeg, show (0 = 1) = False by decide, ↓reduceIte]
  exact Int.natCast_nonneg _

private theorem vk_numLen_pos_of_val_pos {limbs : List Nat} {n : VkAlgNumModel}
    (hWf : VkAlgNumWf limbs n) (hPos : 0 < vkAlgNumVal limbs n) :
    0 < n.len ∧ n.neg = 0 :=
  (vkAlgNumVal_gt_zero_iff hWf).mp hPos

private theorem vk_add0_eq {a b : Int} :
    (if (0 : BitVec 64).toNat % 2 = 1 then a - b else a + b) = a + b := by
  split
  · rename_i h; exact absurd h (by decide)
  · rfl

private theorem vk_fit_of_bv_ge {st : VkAlgArenaState} {need : Nat} (hWf : st.Wf)
    (hGe : need ≤ (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat) :
    need ≤ st.cap - st.len := by
  have h1 := hWf.1; have h2 := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  rw [BitVec.toNat_sub, vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
    show 2 ^ 64 - st.len + st.cap = (st.cap - st.len) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hGe
  exact hGe

/-! ## 2. Function 22a: `brep_vkalg_check_fiber_side_wp` -/

private theorem vk_cfs_store_lit_steps {arenaPtr limbsPtr tmpPtr dstPtr : BitVec 64}
    {st : VkAlgArenaState} {v : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hvPos : 0 < v) (hvLt : v < 2 ^ 32)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot dstPtr ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
    let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64))
      (BitVec.ofNat 64 v)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 dstPtr (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (dstPtr + 8#64) 1#64
    let m5 := storeMem m4 i64 (dstPtr + 16#64) 0#64
    let m6 := storeMem m5 i64 (dstPtr + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧ vkAlgNumVal st1.limbs rv = (v : Int) ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 dstPtr ∧
    storeOk m3 i64 (dstPtr + 8#64) ∧ storeOk m4 i64 (dstPtr + 16#64) ∧
    storeOk m5 i64 (dstPtr + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ VkAlgNumAt dstPtr rv ⋆ F) m6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨hWf1, hExt1, hInV, hAdd1, okL, okLen, hm2⟩ :=
    vkAlg_arena_store1_steps hWf hFit hvPos hvLt (fperm% hm)
  obtain ⟨_, _, _, hValV⟩ := vkAlg_store_u64_1_wf hWf hFit hvPos hvLt
  let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
  obtain ⟨o0, o1, o2, o3, hm6⟩ := vkAlgNumSlot_store rv (by dsimp [rv]; omega)
    (by dsimp [rv]; decide) (by dsimp [rv]; decide) (by dsimp [rv]; decide)
    (fperm% hm2 : (VkAlgNumSlot dstPtr ⋆ _) _)
  refine ⟨hWf1, hExt1, hInV, ?_, hAdd1, okL, okLen, o0, o1, o2, o3, fperm% hm6⟩
  unfold vkAlgNumVal; simp [hValV]

private theorem vk_cfs_close_err
    {arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {oldOk : BitVec 64} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 okOutPtr oldOk ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have h16 := vkAlg_prefix16_close12 (fperm% hm)
  exact fperm% [VkAlgRatSlot] (vkAlg_sep_eq_to_pred hRm (fperm% h16 : (_ ⋆ Eq mR) m'))

private theorem vk_cfs_rat_unsplit {p : BitVec 64} {a b : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p a ⋆ VkAlgNumAt (p + 32#64) b ⋆ F) m) :
    (VkAlgRatSlot p ⋆ F) m := by
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt p a ⋆ _) m)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (p + 32#64) b ⋆ _) m)
  exact vkAlgRatSlot_join (fperm% s2)

private theorem vk_cc_cmp_mag_gt {limbs : List Nat} {a b : VkAlgNumModel}
    (haO : (BitVec.ofNat 64 a.off).toNat = a.off) (haL : (BitVec.ofNat 64 a.len).toNat = a.len)
    (hbO : (BitVec.ofNat 64 b.off).toNat = b.off) (hbL : (BitVec.ofNat 64 b.len).toNat = b.len)
    (hGt : (0#64).slt (BitVec.ofInt 64 (vkAlgIntSign
      ((vkAlgLimbsVal (vkAlgNumSlice limbs ⟨(BitVec.ofNat 64 a.off).toNat,
          (BitVec.ofNat 64 a.len).toNat, 0, 0⟩) : Int) -
       (vkAlgLimbsVal (vkAlgNumSlice limbs ⟨(BitVec.ofNat 64 b.off).toNat,
          (BitVec.ofNat 64 b.len).toNat, 0, 0⟩) : Int)))) = true) :
    (vkAlgNumVal limbs b).natAbs < (vkAlgNumVal limbs a).natAbs := by
  have hpos := (vkReal_bv_ofInt_sgt0 (vk_intSign_cases _)).mp hGt
  rw [vk_cc_numVal_natAbs, vk_cc_numVal_natAbs]
  simp only [vkAlgNumSlice, haO, haL, hbO, hbL] at hpos ⊢
  unfold vkAlgIntSign at hpos; split at hpos; · omega
  · split at hpos <;> omega

private theorem vk_cc_cmp_mag_le {limbs : List Nat} {a b : VkAlgNumModel}
    (haO : (BitVec.ofNat 64 a.off).toNat = a.off) (haL : (BitVec.ofNat 64 a.len).toNat = a.len)
    (hbO : (BitVec.ofNat 64 b.off).toNat = b.off) (hbL : (BitVec.ofNat 64 b.len).toNat = b.len)
    (hLe : (0#64).slt (BitVec.ofInt 64 (vkAlgIntSign
      ((vkAlgLimbsVal (vkAlgNumSlice limbs ⟨(BitVec.ofNat 64 a.off).toNat,
          (BitVec.ofNat 64 a.len).toNat, 0, 0⟩) : Int) -
       (vkAlgLimbsVal (vkAlgNumSlice limbs ⟨(BitVec.ofNat 64 b.off).toNat,
          (BitVec.ofNat 64 b.len).toNat, 0, 0⟩) : Int)))) = false) :
    (vkAlgNumVal limbs a).natAbs ≤ (vkAlgNumVal limbs b).natAbs := by
  have hnp : ¬ (0 < vkAlgIntSign _) := fun h => by
    have ht := (vkReal_bv_ofInt_sgt0 (vk_intSign_cases _)).mpr h
    rw [hLe] at ht; cases ht
  rw [vk_cc_numVal_natAbs, vk_cc_numVal_natAbs]
  simp only [vkAlgNumSlice, haO, haL, hbO, hbL] at hnp ⊢
  unfold vkAlgIntSign at hnp; split at hnp; · omega
  · split at hnp <;> omega

private theorem vk_cc_bv64_sub1_ofNat {n : Nat} (hLt : n < 2 ^ 64)
    (hPos : (0#64 : BitVec 64) < BitVec.ofNat 64 n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.lt_def] at hPos
    rw [vkAlg_bv64_sub1_toNat hPos, vkAlg_bv64_ofNat_toNat hLt, vkAlg_bv64_ofNat_toNat (by omega)])

private abbrev VkCcCfsLoopHeap (arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr
    ratsPtr oldOk : BitVec 64) (st : VkAlgArenaState) (t12 : VkAlgNumModel) (mR : Mem 64) :
    Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
  VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
  cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ Eq mR

private abbrev VkCcCfsCntHeap (arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr
    ratsPtr sCutPtr cntPtr oldOk sCutV cntV : BitVec 64) (st : VkAlgArenaState) (mR : Mem 64) :
    Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
  VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
  cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
  cell64 sCutPtr sCutV ⋆ cell64 cntPtr cntV ⋆ Eq mR

private theorem vk_cc_cfs_roots_neg {st st5 : VkAlgArenaState} {pv : VkAlgPoly1Model}
    {vc : VkAlgRatModel} {bndN bndD : VkAlgNumModel} {M cnt0 : Nat}
    (hWf : st.Wf) (hWf5 : st5.Wf) (hExt05 : st.Extends st5) (hVcIn : VkAlgRatInArena st vc)
    (hNeg0 : bndN.neg = 0)
    (hBndV : vkAlgNumVal st5.limbs bndN = ((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) ∧
      vkAlgNumVal st5.limbs bndD = 1)
    (hR : vkAlgRealRootsIn (pv.toIntList st.limbs)
      (vkAlgRatToReal ((⟨{ bndN with neg := 1 }, bndD⟩ : VkAlgRatModel).toRat st5.limbs))
      (vkAlgRatToReal (vc.toRat st5.limbs)) cnt0) :
    vkAlgRealRootsIn (pv.toIntList st.limbs)
      (-CReal.ofRat (((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) : Rat))
      (vkAlgRatToReal (vc.toRat st.limbs)) cnt0 := by
  have hB : vkAlgRatToReal ((⟨{ bndN with neg := 1 }, bndD⟩ : VkAlgRatModel).toRat st5.limbs) =
      -CReal.ofRat (((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) : Rat) := by
    unfold VkAlgRatModel.toRat
    rw [vk_cc_numVal_set_neg1 _ _ hNeg0, hBndV.1, hBndV.2]; exact vk_cc_rat_den1_neg _
  rwa [hB, vkReal_rat_extends hWf hWf5 hExt05 hVcIn] at hR

private theorem vk_cc_cfs_roots_pos {st st5 : VkAlgArenaState} {pv : VkAlgPoly1Model}
    {vc : VkAlgRatModel} {bndN bndD : VkAlgNumModel} {M cnt0 : Nat}
    (hWf : st.Wf) (hWf5 : st5.Wf) (hExt05 : st.Extends st5) (hVcIn : VkAlgRatInArena st vc)
    (hNeg0 : bndN.neg = 0)
    (hBndV : vkAlgNumVal st5.limbs bndN = ((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) ∧
      vkAlgNumVal st5.limbs bndD = 1)
    (hR : vkAlgRealRootsIn (pv.toIntList st.limbs)
      (vkAlgRatToReal (vc.toRat st5.limbs))
      (vkAlgRatToReal ((⟨{ bndN with neg := 0 }, bndD⟩ : VkAlgRatModel).toRat st5.limbs)) cnt0) :
    vkAlgRealRootsIn (pv.toIntList st.limbs) (vkAlgRatToReal (vc.toRat st.limbs))
      (CReal.ofRat (((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) : Rat)) cnt0 := by
  have hB : vkAlgRatToReal ((⟨{ bndN with neg := 0 }, bndD⟩ : VkAlgRatModel).toRat st5.limbs) =
      CReal.ofRat (((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) : Rat) := by
    unfold VkAlgRatModel.toRat
    have h0 : { bndN with neg := 0 } = bndN := by cases bndN; simp_all
    rw [h0, hBndV.1, hBndV.2]; exact vk_cc_rat_den1 _
  rwa [hB, vkReal_rat_extends hWf hWf5 hExt05 hVcIn] at hR

private theorem vk_cc_call_bi_add_ret_chk {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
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
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 0#64, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m :=
  vk_call_bi_add_chk hAdd hInA hInB hm hRo (fun st' m' h1 h2 hm' => by
    fsteps_straight; exact hErr st' m' h1 h2 hm') hOk

private theorem vk_cfs_sturm_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr pvPtr vcPtr okOutPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr
      sCutPtr cntPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {st st5 : VkAlgArenaState}
    {pv : VkAlgPoly1Model} {vc : VkAlgRatModel} {bndN bndD : VkAlgNumModel}
    {qa qb : VkAlgRatModel} {oldOk sCutV : BitVec 64} {mR m5 : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hPvIn : ∀ x ∈ pv.coeffs, VkAlgNumInArena st x)
    (hVcIn : VkAlgRatInArena st vc) (hWf : st.Wf) (hWf5 : st5.Wf) (hExt05 : st.Extends st5)
    (hBndNIn : VkAlgNumInArena st5 bndN) (hBndDIn : VkAlgNumInArena st5 bndD)
    (hPvRoR : VkAlgPoly1RoAt pvPtr pv mR) (hVcRoR : VkAlgRatRoAt vcPtr vc mR)
    (hScrRoR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (aPtr bPtr : BitVec 64)
    (hArgs : (aPtr = ratsPtr + 896#64 ∧ bPtr = vcPtr ∧ qa = ⟨bndN, bndD⟩ ∧ qb = vc) ∨
      (aPtr = vcPtr ∧ bPtr = ratsPtr + 896#64 ∧ qa = vc ∧ qb = ⟨bndN, bndD⟩))
    (hm5 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
            VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
            VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
            cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆
            cell64 sCutPtr sCutV ⋆ cell64 cntPtr 0#64 ⋆ Eq mR) m5)
    (hCont : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr sCutV ⋆ cell64 cntPtr 0#64 ⋆ Eq mR) m') →
      (rc = 1#64 → cnt < 2 ^ 64 ∧
        vkAlgRealRootsIn (pv.toIntList st.limbs)
          (vkAlgRatToReal (qa.toRat st5.limbs))
          (vkAlgRatToReal (qb.toRat st5.limbs)) cnt ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr sCutV ⋆ cell64 cntPtr (BitVec.ofNat 64 cnt) ⋆ Eq mR) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) "brep_vkalg_poly1_sturm_count"
        (Arg.var arenaPtr, Arg.var pvPtr, Arg.var aPtr, Arg.var bPtr,
         Arg.var cntPtr, Arg.var scrPtr, ()) k) m5 := by
  have hBndNeVc : ratsPtr + 896#64 ≠ vcPtr := vk_cc_numAt_ne_ro (fperm% hm5) hVcRoR.1
  have hABNe : aPtr ≠ bPtr := by
    rcases hArgs with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
    · exact hBndNeVc
    · exact hBndNeVc.symm
  apply wp_call_of_spec; apply hSturm
  dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hNull : arenaPtr = 0#64 ∨ pvPtr = 0#64 ∨ cntPtr = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNull, hCont 3#64 0 st5 m5 vkAlg_statusOk_3 hWf5 hExt05 (fun _ => ?_)
      (fun h => absurd h (by decide))⟩
    exact fperm% (vk_cfs_rat_unsplit
      (fperm% hm5 : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆
        VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m5))
  · obtain ⟨hPvIn5, _⟩ := vkAlgListNumInArena_extends hWf hWf5 hExt05 hPvIn
    obtain ⟨hVcIn5, _⟩ := vkAlgRatInArena_extends hWf hWf5 hExt05 hVcIn
    refine Or.inr ⟨fun h => hNull (Or.inl h), fun h => hNull (Or.inr (Or.inl h)),
      fun h => hNull (Or.inr (Or.inr (Or.inl h))), fun h => hNull (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      st5, pv, qa, qb, 0#64, _, hPvIn5, fperm% hm5, fun mF hmF => ?_, ?_⟩
    · refine ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPvRoR,
        vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrRoR, fun _ _ => ?_⟩
      have hBndRo : VkAlgRatRoAt (ratsPtr + 896#64) ⟨bndN, bndD⟩ mF :=
        ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) mF),
         vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) mF)⟩
      have hVcRoF := vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hVcRoR
      rcases hArgs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨hBndNIn, hBndDIn, hVcIn5.1, hVcIn5.2.1, hBndRo, hVcRoF⟩
      · exact ⟨hVcIn5.1, hVcIn5.2.1, hBndNIn, hBndDIn, hVcRoF, hBndRo⟩
    · intro rc cnt st6 m6 hRc6 hWf6 hExt6 h6Ok h6Err
      by_cases hOk : rc = 1#64
      · obtain ⟨hCntLt, hPtrs, _, hBnd, hm6⟩ := h6Ok hOk
        have ⟨hANe, hBNe⟩ := hPtrs.elim (fun ⟨hA, hB⟩ => absurd (hA.trans hB.symm) hABNe) id
        have hRoots := (hBnd hANe hBNe).2.2.2
        have hPvEq : pv.toIntList st5.limbs = pv.toIntList st.limbs :=
          vkAlgNumVal_map_extends hWf hWf5 hExt05 hPvIn
        rw [hPvEq] at hRoots
        have hmU := vk_cfs_rat_unsplit (fperm% hm6 :
          (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m6)
        exact hCont rc cnt st6 m6 hRc6 hWf6 (vkAlgArenaExtends_trans hExt05 hExt6)
          (fun h => absurd hOk h) (fun _ => ⟨hCntLt, hRoots, fperm% hmU⟩)
      · have hm6 := h6Err hOk
        have hmU := vk_cfs_rat_unsplit (fperm% hm6 :
          (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m6)
        exact hCont rc 0 st6 m6 hRc6 hWf6
          (vkAlgArenaExtends_trans hExt05 hExt6) (fun _ => fperm% hmU) (fun h => absurd h hOk)

private theorem vk_cfs_eval_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr pvPtr vcPtr okOutPtr limbsPtr tmpPtr numsPtr polysPtr ratsPtr sCutPtr : BitVec 64}
    {st st4 : VkAlgArenaState} {pv : VkAlgPoly1Model} {vc : VkAlgRatModel}
    {bndN bndD : VkAlgNumModel} {oldOk : BitVec 64} {mR mS : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hPvIn : ∀ x ∈ pv.coeffs, VkAlgNumInArena st x)
    (hVcIn : VkAlgRatInArena st vc) (hWf : st.Wf) (hWf4 : st4.Wf) (hExt04 : st.Extends st4)
    (hPvRoR : VkAlgPoly1RoAt pvPtr pv mR) (hVcRoR : VkAlgRatRoAt vcPtr vc mR)
    (hmS : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st4 12 ⋆
            VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
            VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
            cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆
            cell64 sCutPtr 0#64 ⋆ Eq mR) mS)
    (hCont : ∀ (rc : BitVec 64) (sCutV : BitVec 64) (st5 : VkAlgArenaState) (m5 : Mem 64),
      vkAlgStatusOk rc → st5.Wf → st4.Extends st5 →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr 0#64 ⋆ Eq mR) m5) →
      (rc = 1#64 →
        sCutV = BitVec.ofInt 64 (vkAlgRealSign (vkAlgEvalPoly1Real (pv.toIntList st.limbs)
          (vkAlgRatToReal (vc.toRat st.limbs)))) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆
         cell64 sCutPtr sCutV ⋆ Eq mR) m5) →
      wp Γ Q X (k (rc, ())) m5) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) "brep_vkalg_poly1_eval_rat_sgn"
        (Arg.var arenaPtr, Arg.var pvPtr, Arg.var vcPtr, Arg.var sCutPtr, ()) k) mS := by
  apply wp_call_of_spec; apply hEval
  dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hNull : arenaPtr = 0#64 ∨ pvPtr = 0#64 ∨ vcPtr = 0#64 ∨ sCutPtr = 0#64
  · refine Or.inl ⟨hNull, hCont 3#64 0#64 st4 mS vkAlg_statusOk_3 hWf4
      (vkAlgArenaExtends_refl st4) (fun _ => ?_) (fun h => absurd h (by decide))⟩
    exact fperm% (vk_cfs_rat_unsplit (fperm% hmS :
      (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) mS))
  · obtain ⟨hPvIn4, _⟩ := vkAlgListNumInArena_extends hWf hWf4 hExt04 hPvIn
    obtain ⟨hVcIn4, _⟩ := vkAlgRatInArena_extends hWf hWf4 hExt04 hVcIn
    refine Or.inr ⟨fun h => hNull (Or.inl h), fun h => hNull (Or.inr (Or.inl h)),
      fun h => hNull (Or.inr (Or.inr (Or.inl h))), fun h => hNull (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, st4, pv, vc, 0#64, _, hPvIn4, hVcIn4.1, hVcIn4.2.1, fperm% hmS,
      fun mF hmF => ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPvRoR,
        vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hVcRoR⟩, ?_⟩
    intro rc5 st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
    by_cases hOk : rc5 = 1#64
    · obtain ⟨_, _, hm5⟩ := h5Ok hOk
      have hPvEq : pv.toIntList st4.limbs = pv.toIntList st.limbs :=
        vkAlgNumVal_map_extends hWf hWf4 hExt04 hPvIn
      have hVcEq := vkReal_rat_extends hWf hWf4 hExt04 hVcIn
      have hSgn := vkReal_eval_sgn_real (pv.toIntList st.limbs) (vkReal_rat_valid hVcIn)
      unfold VkAlgRatModel.toRat at hSgn hVcEq
      have hVN : vkAlgNumVal st4.limbs vc.num = vkAlgNumVal st.limbs vc.num :=
        (vkAlgNumInArena_extends hWf hWf4 hExt04 hVcIn.1).2
      have hVD : vkAlgNumVal st4.limbs vc.den = vkAlgNumVal st.limbs vc.den :=
        (vkAlgNumInArena_extends hWf hWf4 hExt04 hVcIn.2.1).2
      rw [hPvEq, hVN, hVD, hSgn] at hm5
      exact hCont rc5 _ st5 m5 (vkAlg_statusOk_of_1356 hRc5) hWf5 hExt5
        (fun h => absurd hOk h) (fun _ => ⟨rfl, fperm% hm5⟩)
    · have hm5 := h5Err hOk
      exact hCont rc5 0#64 st5 m5 (vkAlg_statusOk_of_1356 hRc5) hWf5 hExt5
        (fun _ => fperm% (vk_cfs_rat_unsplit (fperm% hm5 :
          (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆
           VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m5)))
        (fun h => absurd h hOk)

private theorem vk_cfs_err_exit2 {arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr
    sCutPtr cntPtr modeBv : BitVec 64} {st st' : VkAlgArenaState}
    {pv : VkAlgPoly1Model} {vc : VkAlgRatModel}
    {rc oldOk sCutV cntV : BitVec 64} {mR m6 : Mem 64} {R : Mem 64 → Prop} {Q : Cont [i64]}
    {doneS : Cont [i64]} (hRm : R mR) (hRc : vkAlgStatusOk rc) (hNe : rc ≠ 1#64)
    (hWf' : st'.Wf) (hExt : st.Extends st')
    (hdoneS : ∀ res m_out, (∃ m', (Eq m' ⋆ region sCutPtr 8) m_out ∧ Q res m') → doneS res m_out)
    (hQ : ∀ (rc : BitVec 64) (okV : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → okV ≤ 1 ∧
        (vkAlgPoly1Norm (pv.toIntList st.limbs) ≠ [] →
          (okV = 1 ↔ vkAlgFiberSideOk (pv.toIntList st.limbs)
            (vkAlgRatToReal (vc.toRat st.limbs)) modeBv.toNat)) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         cell64 okOutPtr (BitVec.ofNat 64 okV) ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 okOutPtr oldOk ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m') →
      Q (rc, ()) m')
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
           cell64 sCutPtr sCutV ⋆ cell64 cntPtr cntV ⋆ Eq mR) m6) :
    ∃ m', (Eq m' ⋆ region cntPtr 8) m6 ∧ doneS (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 cntPtr cntV ⋆ _) m6) fun m' hm' =>
    hdoneS (rc, ()) m' (vk_stack8_exit (fperm% hm' : (cell64 sCutPtr sCutV ⋆ _) m') fun m'' hm'' =>
      hQ rc 0 st' m'' hRc hWf' hExt (fun h => absurd h hNe)
        (fun _ => vk_cfs_close_err hRm (fperm% hm'')))

public theorem brep_vkalg_check_fiber_side_wp (Γ : Env)
    (hCmpMag : Γ.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec) :
    ∀ xs m Q X, brepVkAlgCheckFiberSideSpec xs m Q X →
      Func.wp Γ brep_vkalg_check_fiber_side.body xs m Q X := by
  dsimp [brep_vkalg_check_fiber_side]
  rintro ⟨arenaPtr, pvPtr, vcPtr, modeBv, okOutPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      st, pv, vc, oldOk, R, hPvIn, hVcIn, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 okOutPtr oldOk ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 okOutPtr oldOk ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ Eq mR) m :=
    fperm% [VkAlgRatSlot] (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hPvRoR, hVcRoR, hScrRoR⟩ := hRoR mR hRm
  have hPvRo := vkAlgPoly1RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPvRoR
  rcases hPvRo with ⟨pvCPtr, hPvLenLe, hPvCapLe, _, hLdPvC, hLdPvLen, _, _, _, _⟩
  have hP12 := vkAlg_prefix16_open12 (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  have hLimbs0 := vk_prefix12_to_limbs (fperm% hP12 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp0⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hPvLen64 := vkAlg_bv64_ofNat_toNat (n := pv.coeffs.length) (by omega)
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hR14 := vkAlg_bv64_idx64_k (k := 14#64) (c := 896#64)
  have hmEqHide : VkAlgHide _ := ⟨hmEq0⟩; have hP12Hide : VkAlgHide _ := ⟨hP12⟩
  clear hm0 hmEq0 hP12 hLimbs0 hmAr0
  unfold Func.wp brep_vkalg_check_fiber_side_body
  fsteps_straight; apply vkAlg_wp_load64 hLdPvLen; fguard => hPvLe1 _
  · obtain ⟨okSt, hmSt⟩ := store_cell64 1#64 (fperm% hmEqHide.val : (cell64 okOutPtr oldOk ⋆ _) m)
    have hLenLe1 : (pv.toIntList st.limbs).length ≤ 1 := by
      simp [VkAlgPoly1Model.toIntList]; omega
    fsteps_straight; apply vkAlg_wp_store64_imm okSt; fsteps_straight
    exact hQ 1#64 1 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨Nat.le_refl 1,
        fun hne => ⟨fun _ => vk_cc_fiber_side_ok_len_le1 hLenLe1 hne, fun _ => rfl⟩,
        fperm% [VkAlgRatSlot] (vkAlg_sep_eq_to_pred hRm (fperm% hmSt : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)
  fsteps_straight; apply vkAlg_wp_load64 hLdTmp0; fsteps_straight
  obtain ⟨ot0, ot1, ot2, ot3, hmT12⟩ := vkAlgNumSlot_store ⟨0, 0, 0, 0⟩
    (by decide) (by decide) (by decide) (by decide)
    (fperm% hP12Hide.val : (VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) m)
  have hmT12Hide : VkAlgHide _ := ⟨hmT12⟩; clear hmT12
  rw [hI12]; apply vkAlg_wp_store64_imm ot0; fsteps_straight; rw [hI12]
  apply vkAlg_wp_store64_imm ot1; fsteps_straight; rw [hI12]; apply vkAlg_wp_store64_imm ot2
  fsteps_straight; rw [hI12]; apply vkAlg_wp_store64_imm ot3; fsteps_straight
  floop_inv
    (inv := fun (k, ()) ml =>
      k.toNat ≤ pv.coeffs.length ∧ ∃ t12 : VkAlgNumModel, VkAlgNumInArena st t12 ∧ t12.neg = 0 ∧
        VkAlgHide (∀ j, j < k.toNat →
          (vkAlgNumVal st.limbs (pv.coeffs.getD j default)).natAbs ≤
            (vkAlgNumVal st.limbs t12).natAbs) ∧
        VkCcCfsLoopHeap arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr oldOk st t12
          mR ml)
    (μ := fun (k, ()) => pv.coeffs.length - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, ⟨0, 0, 0, 0⟩, vk_numInArena_zero hWf (Nat.zero_le _), rfl,
      ⟨fun _ hj => by simp at hj⟩, fperm% hmT12Hide.val⟩
  rename_i ml ih hKLe t12 hT12In hT12Neg hMaxK hmL
  have hPvRoL := vkAlgPoly1RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hPvRoR
  rcases hPvRoL with ⟨pvCPtrL, _, _, _, hLdPvCL, hLdPvLenL, _, _, _, _⟩
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_straight; apply vkAlg_wp_load64 hLdPvLenL; fguard => hKLtBv _
  · have hKLt : k.toNat < pv.coeffs.length := by omega
    have hLimbsL := vk_prefix12_to_limbs
      (fperm% hmLHide.val : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) ml)
    obtain ⟨_, hmArL⟩ := vkAlgArenaLimbsAt_open
      (fperm% hLimbsL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) ml)
    obtain ⟨hLdLPL, _, _, _⟩ := vkAlg_arena_hdr_loads (fperm% hmArL : (array64 arenaPtr _ ⋆ _) ml)
    have hCapSt := hWf.2.1; have hLLenSt := hWf.2.2.1
    have hArrRoL := vkAlgU64ArrayAt_to_ro (by omega)
      (fperm% hmArL : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) ml)
    have hT12Ro := vkAlgNumAt_to_ro (fperm% hmLHide.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) ml)
    let ck := pv.coeffs[k.toNat]'hKLt
    have hCkRo :=
      vkAlg_poly1Ro_elem_at hKLt hPvRoR (fperm% hmLHide.val) hLdPvCL (fperm% hmLHide.val)
    have hCkIn := hPvIn ck (List.getElem_mem hKLt)
    have hCkOff : loadVal ml i64 (pvCPtrL + k * (32 : BitVec 64)) =
        some (BitVec.ofNat 64 ck.off) := by rw [vkAlg_bv64_mul32]; exact hCkRo.2.2.2.2.1
    have hCkLen : loadVal ml i64 (pvCPtrL + k * (32 : BitVec 64) + 8#64) =
        some (BitVec.ofNat 64 ck.len) := by rw [vkAlg_bv64_mul32]; exact hCkRo.2.2.2.2.2.1
    clear hLimbsL hmArL
    fsteps_straight; apply vkAlg_wp_load64 hLdLPL; fsteps_straight; apply vkAlg_wp_load64 hLdPvCL
    fsteps_straight; apply vkAlg_wp_load64 hCkOff; fsteps_straight; apply vkAlg_wp_load64 hLdPvCL
    fsteps_straight; apply vkAlg_wp_load64 hCkLen; fsteps_straight; rw [hI12]
    apply vkAlg_wp_load64 hT12Ro.2.2.2.2.1; fsteps_straight; rw [hI12]
    apply vkAlg_wp_load64 hT12Ro.2.2.2.2.2.1; fsteps_straight; apply wp_call_of_spec; apply hCmpMag
    dsimp only [vals, Arg.val, brepVkAlgBiCmpMagSpec]
    have hCkOff64 := vkAlg_bv64_ofNat_toNat hCkRo.1
    have hCkLen64 := vkAlg_bv64_ofNat_toNat hCkRo.2.1
    have hT12Off64 := vkAlg_bv64_ofNat_toNat hT12Ro.1
    have hT12Len64 := vkAlg_bv64_ofNat_toNat hT12Ro.2.1
    refine ⟨st.limbs, hArrRoL, ?_, ?_, ?_⟩
    · rw [hCkOff64, hCkLen64]
      exact ⟨hCkIn.2.1, hCkIn.2.2.1, Nat.zero_le _, fun _ => rfl, hCkIn.2.2.2.2.2.1,
        hCkIn.2.2.2.2.2.2⟩
    · rw [hT12Off64, hT12Len64]
      exact ⟨hT12In.2.1, hT12In.2.2.1, Nat.zero_le _, fun _ => rfl, hT12In.2.2.2.2.2.1,
        hT12In.2.2.2.2.2.2⟩
    have hK1 : (k + 1#64).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    apply wp_join_group (ts := []) (P := fun () mJ =>
      ∃ t12' : VkAlgNumModel, VkAlgNumInArena st t12' ∧ t12'.neg = 0 ∧
        VkAlgHide (∀ j, j < k.toNat + 1 →
          (vkAlgNumVal st.limbs (pv.coeffs.getD j default)).natAbs ≤
            (vkAlgNumVal st.limbs t12').natAbs) ∧
        VkCcCfsLoopHeap arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr oldOk st t12'
          mR mJ)
    · rintro _J ⟨⟩ mJ ⟨t12', hT12'In, hT12'Neg, hMaxK', hmJ⟩
      fsteps_straight
      exact ih (k + 1#64, ()) mJ (by change pv.coeffs.length - (k + 1#64).toNat < _; omega)
        ⟨by change (k + 1#64).toNat ≤ _; omega, t12', hT12'In, hT12'Neg,
         ⟨fun j hj => hMaxK'.val j (by dsimp only at hj; rw [hK1] at hj; exact hj)⟩, hmJ⟩
    intro J hJ
    have hGetK : pv.coeffs.getD k.toNat default = ck := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hKLt, Option.getD_some]
    fguard => hGt0 hLe0
    · have hCmpGt := vk_cc_cmp_mag_gt hCkOff64 hCkLen64 hT12Off64 hT12Len64 hGt0
      have hmSl := vkAlgNumAt_to_slot_sep
        (fperm% hmLHide.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) ml)
      let ck0 : VkAlgNumModel := ⟨ck.off, ck.len, 0, 0⟩
      obtain ⟨oc0, oc1, oc2, oc3, ⟨_, hEq1⟩, _, hmCk⟩ := vk_numSlot_store_eqR
        (p := tmpPtr + 384#64) ck0 hCkRo.1 hCkRo.2.1 (by dsimp [ck0]; decide)
        (by dsimp [ck0]; decide) (fperm% hmSl : (VkAlgNumSlot (tmpPtr + 384#64) ⋆ (_ ⋆ Eq mR)) ml)
      have hPvRo1 := vkAlgPoly1RoAt_lift hEq1 hPvRoR
      rcases hPvRo1 with ⟨pvCPtr1, _, _, _, hLdPvC1, _, _, _, _, _⟩
      have hCkRo1 := vkAlg_poly1Ro_elem_at hKLt hPvRoR (fperm% hmLHide.val) hLdPvCL hEq1
      have hEqC1 : pvCPtr1 = pvCPtrL := by
        rcases hPvRoR with ⟨c0, _, _, _, l0, _⟩
        have ha := loadVal_frame (fperm% hmLHide.val : (Eq mR ⋆ _) ml) l0
        have hb := loadVal_frame (fperm% hEq1 : (Eq mR ⋆ _) _) l0
        rw [hLdPvCL] at ha; cases ha; rw [hLdPvC1] at hb; cases hb; rfl
      have hCkLen1 := hCkRo1.2.2.2.2.2.1; rw [← vkAlg_bv64_mul32, ← hEqC1] at hCkLen1
      have hmCkHide : VkAlgHide _ := ⟨hmCk⟩; clear hmSl hmCk hEq1
      fsteps_straight; apply vkAlg_wp_load64 hLdPvCL; fsteps_straight; apply vkAlg_wp_load64 hCkOff
      fsteps_straight; rw [hI12]; apply vkAlg_wp_store64 oc0; fsteps_straight
      apply vkAlg_wp_load64 hLdPvC1; fsteps_straight; apply vkAlg_wp_load64 hCkLen1
      fsteps_straight; rw [hI12]; apply vkAlg_wp_store64 oc1; fsteps_straight
      rw [hI12]; apply vkAlg_wp_store64_imm oc2; fsteps_straight; rw [hI12]
      apply vkAlg_wp_store64_imm oc3; fsteps_straight; apply hJ
      refine ⟨ck0, vk_numInArena_set_neg0 (vkAlgNumInArena_zeroPad hCkIn), rfl, ⟨fun j hj => ?_⟩,
        fperm% hmCkHide.val⟩
      rw [show (vkAlgNumVal st.limbs ck0).natAbs = (vkAlgNumVal st.limbs ck).natAbs by
        rw [vk_cc_numVal_natAbs, vk_cc_numVal_natAbs]; rfl]
      by_cases hjk : j < k.toNat
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hMaxK.val j hjk) hCmpGt)
      · rw [show j = k.toNat by omega, hGetK]; exact Nat.le_refl _
    · have hCmpLe := vk_cc_cmp_mag_le hCkOff64 hCkLen64 hT12Off64 hT12Len64 hLe0
      fsteps_straight; apply hJ
      refine ⟨t12, hT12In, hT12Neg, ⟨fun j hj => ?_⟩, hmLHide.val⟩
      by_cases hjk : j < k.toNat
      · exact hMaxK.val j hjk
      · rw [show j = k.toNat by omega, hGetK]; exact hCmpLe
  let M : Nat := (vkAlgNumVal st.limbs t12).natAbs
  have hM : VkAlgHide (∀ c ∈ pv.toIntList st.limbs, c.natAbs ≤ M) := ⟨fun c hc => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have h1 := hMaxK.val j (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h1⟩
  have hT12Val : vkAlgNumVal st.limbs t12 = (M : Int) := by
    have hnn := vk_numVal_nonneg_of_neg0 (limbs := st.limbs) hT12Neg; dsimp [M]; omega
  have hVcRoL := vkAlgRatRoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hVcRoR
  let vc0 : VkAlgNumModel := ⟨vc.num.off, vc.num.len, 0, 0⟩
  have hVc0In : VkAlgNumInArena st vc0 := vk_numInArena_set_neg0 (vkAlgNumInArena_zeroPad hVcIn.1)
  have hVc0Val : vkAlgNumVal st.limbs vc0 = ((vc.toRat st.limbs).num.natAbs : Int) :=
    (vkAlgNumVal_zeroPad st.limbs { vc.num with neg := 0 }).trans (vk_cc_numVal_set_neg0 ..)
  obtain ⟨ov0, ov1, ov2, ov3, ⟨_, hEqV1⟩, _, hmV⟩ := vk_numSlot_store_eqR
    (p := tmpPtr + 416#64) vc0 hVcRoL.1.1 hVcRoL.1.2.1 (by dsimp [vc0]; decide)
    (by dsimp [vc0]; decide)
    (fperm% hmLHide.val : (VkAlgNumSlot (tmpPtr + 416#64) ⋆ (_ ⋆ Eq mR)) ml)
  have hVcRo1 := vkAlgRatRoAt_lift hEqV1 hVcRoR
  have hmVHide : VkAlgHide _ := ⟨hmV⟩; clear hmV hEqV1 hmLHide
  fsteps_straight; apply vkAlg_wp_load64 hVcRoL.1.2.2.2.2.1; fsteps_straight; rw [hI13]
  apply vkAlg_wp_store64 ov0; fsteps_straight; apply vkAlg_wp_load64 hVcRo1.1.2.2.2.2.2.1
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64 ov1; fsteps_straight; rw [hI13]
  apply vkAlg_wp_store64_imm ov2; fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm ov3
  fsteps_straight; rw [hI12, hI13, hI14]
  have hLimbsV := vk_prefix12_to_limbs (fperm% hmVHide.val : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) _)
  apply vk_cc_call_bi_add_ret_chk hAdd hT12In hVc0In
  · exact fperm% hLimbsV
  · intro mF hmF
    exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) vc0 ⋆ _) mF)⟩
  · intro st1 m1 hWf1 hExt1 hm1
    have s1 := vkAlgNumAt_to_slot_sep
      (fperm% (vk_limbs_to_prefix12 (fperm% hm1)) : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m1)
    have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) vc0 ⋆ _) m1)
    exact hQ 5#64 0 st1 m1 vkAlg_statusOk_5 hWf1 hExt1 (fun h => absurd h (by decide))
      (fun _ => vk_cfs_close_err hRm (fperm% s2))
  intro st1 t14 m1 hWf1 hExt1 hInT14 hValT14 hm1
  have hT14Eq : vkAlgNumVal st1.limbs t14 = ((M + (vc.toRat st.limbs).num.natAbs : Nat) : Int) := by
    rw [hValT14, hT12Val, hVc0Val]; push_cast; rfl
  have hm1' := vkAlgNumAt_to_slot_sep (fperm% hm1 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m1)
  have hm1'' := vkAlgNumAt_to_slot_sep (fperm% hm1' : (VkAlgNumAt (tmpPtr + 416#64) vc0 ⋆ _) m1)
  obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
    (fperm% hm1'' : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ _) m1)
  obtain ⟨hLdLP1, hLdLen1, hLdCap1, _⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) m1)
  have hm1Hide : VkAlgHide _ := ⟨hm1''⟩; clear hm1 hm1' hm1'' hmAr1
  fsteps_straight; apply vkAlg_wp_load64 hLdLen1; fsteps_straight; apply vkAlg_wp_load64 hLdCap1
  fguard => _ hNotUlt1
  · fsteps_straight
    have s3 := vkAlgNumAt_to_slot_sep (fperm% (vk_limbs_to_prefix12 (fperm% hm1Hide.val)) :
      (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m1)
    exact hQ 5#64 0 st1 m1 vkAlg_statusOk_5 hWf1 hExt1 (fun h => absurd h (by decide))
      (fun _ => vk_cfs_close_err hRm (fperm% s3))
  have hFit1 := vk_fit_of_bv_ge hWf1 hNotUlt1
  obtain ⟨hWf2, hExt2, hInTwo, hValTwo, hAdd2, okL2, okLen2, o20, o21, o22, o23, hm2⟩ :=
    vk_cfs_store_lit_steps (v := 2) hWf1 hFit1 (by decide) (by decide)
      (fperm% hm1Hide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
        VkAlgNumSlot (tmpPtr + 416#64) ⋆ _) m1)
  have hScrRo2 := vkAlgScratchHdrRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hScrRoR
  have hSpR2 := vkAlgRatSlot_split
    (fperm% hm2 : (VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ _) _)
  have hm2Hide : VkAlgHide _ := ⟨hSpR2⟩; clear hm2 hSpR2 hm1Hide
  fsteps_straight; apply vkAlg_wp_load64 hLdLP1; fsteps_straight; apply vkAlg_wp_store64_imm okL2
  fsteps_straight; rw [hAdd2]; apply vkAlg_wp_store64 okLen2; fsteps_straight; rw [hI13]
  apply vkAlg_wp_store64 o20; fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm o21
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm o22; fsteps_straight; rw [hI13]
  apply vkAlg_wp_store64_imm o23; fsteps_straight
  apply vkAlg_wp_load64 hScrRo2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; fsteps_straight
  rw [hI14, hI13, hR14]
  obtain ⟨hInT14_2, hVT14_2⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInT14
  have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
  apply vk_cc_call_bi_add_ret_chk hAdd hInT14_2 hInTwo
  · exact fperm% hm2Hide.val
  · intro mF hmF; exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) mF)⟩
  · intro st3 m3 hWf3 hExt3 hm3
    have s1 := vkAlgNumAt_to_slot_sep
      (fperm% (vk_limbs_to_prefix12 (fperm% hm3)) : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m3)
    have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m3)
    have jR := vkAlgRatSlot_join (fperm% s2 :
      (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m3)
    exact hQ 5#64 0 st3 m3 vkAlg_statusOk_5 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3)
      (fun h => absurd h (by decide)) (fun _ => vk_cfs_close_err hRm (fperm% jR))
  intro st3 bndN m3 hWf3 hExt3 hInBndN hValBndN hm3
  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
  have hBndNEq3 : vkAlgNumVal st3.limbs bndN =
      ((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) := by
    rw [hValBndN, hVT14_2, hT14Eq, hValTwo]; push_cast; rfl
  have hBndNPos : 0 < bndN.len ∧ bndN.neg = 0 :=
    vk_numLen_pos_of_val_pos hInBndN.2 (by rw [hBndNEq3]; omega)
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m3)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m3)
  obtain ⟨_, hmAr3⟩ := vkAlgArenaLimbsAt_open
    (fperm% s2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st3 ⋆ _) m3)
  obtain ⟨hLdLP3, hLdLen3, hLdCap3, _⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr3 : (array64 arenaPtr _ ⋆ _) m3)
  have hm3Hide : VkAlgHide _ := ⟨s2⟩; clear hm3 s1 s2 hmAr3
  fsteps_straight; apply vkAlg_wp_load64 hLdLen3; fsteps_straight; apply vkAlg_wp_load64 hLdCap3
  fguard => _ hNotUlt3
  · fsteps_straight
    have sB := vkAlgNumAt_to_slot_sep (fperm% (vk_limbs_to_prefix12 (fperm% hm3Hide.val)) :
      (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) m3)
    have jR := vkAlgRatSlot_join (fperm% sB :
      (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m3)
    exact hQ 5#64 0 st3 m3 vkAlg_statusOk_5 hWf3 hExt03 (fun h => absurd h (by decide))
      (fun _ => vk_cfs_close_err hRm (fperm% jR))
  obtain ⟨hWf4, hExt4, hInOne, hValOne, hAdd4, okL4, okLen4, o40, o41, o42, o43, hm4⟩ :=
    vk_cfs_store_lit_steps (v := 1) hWf3 (vk_fit_of_bv_ge hWf3 hNotUlt3) (by decide) (by decide)
      (fperm% hm3Hide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st3 ⋆
        VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m3)
  have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
  obtain ⟨hInBndN4, hVBndN4⟩ := vkAlgNumInArena_extends hWf3 hWf4 hExt4 hInBndN
  have hm4Hide : VkAlgHide _ := ⟨vk_limbs_to_prefix12 (fperm% hm4)⟩; clear hm4 hm3Hide
  fsteps_straight; apply vkAlg_wp_load64 hLdLP3; fsteps_straight; apply vkAlg_wp_store64_imm okL4
  fsteps_straight; rw [hAdd4]; apply vkAlg_wp_store64 okLen4; fsteps_straight
  apply vkAlg_wp_store64 o40; fsteps_straight; apply vkAlg_wp_store64_imm_add o41; fsteps_straight
  apply vkAlg_wp_store64_imm_add o42; fsteps_straight; apply vkAlg_wp_store64_imm_add o43
  fsteps_straight
  rename_i sCutPtr bsS _ hLenS mS0 hmS0 doneS hdoneS
  obtain ⟨okSC0, hmSC⟩ := vk_stack8_enter0 hLenS hm4Hide.val hmS0
  have hmSCHide : VkAlgHide _ := ⟨hmSC⟩; clear hmSC hmS0 hm4Hide
  apply vkAlg_wp_store64_imm okSC0; fsteps_straight
  apply vk_cfs_eval_call (okOutPtr := okOutPtr) (oldOk := oldOk)
    hEval hPvIn hVcIn hWf hWf4 hExt04 hPvRoR hVcRoR (fperm% hmSCHide.val)
  intro rc5 sCutV st5 m5 hRc5 hWf5 hExt5 h5Err h5Ok
  have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
  fguard => hNe5 hEq5
  · fsteps_straight
    exact vk_stack8_exit (fperm% (h5Err hNe5) : (cell64 sCutPtr 0#64 ⋆ _) m5) fun m' hm' =>
      hQ rc5 0 st5 m' hRc5 hWf5 hExt05 (fun h => absurd h hNe5)
        (fun _ => vk_cfs_close_err hRm (fperm% hm'))
  fsteps_straight
  rename_i cntPtr bsC _ hLenC mC0 hmC0 doneC hdoneC
  obtain ⟨hSCutEq, hm5⟩ := h5Ok hEq5
  obtain ⟨hInBndN5, hVBndN5⟩ := vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInBndN4
  obtain ⟨hInOne5, hVOne5⟩ := vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInOne
  have hBndVal5 : VkAlgHide (vkAlgNumVal st5.limbs bndN =
      ((M + (vc.toRat st.limbs).num.natAbs + 2 : Nat) : Int) ∧
      vkAlgNumVal st5.limbs ⟨st3.len, 1, 0, 0⟩ = 1) :=
    ⟨⟨hVBndN5.trans (hVBndN4.trans hBndNEq3), hVOne5.trans hValOne⟩⟩
  have hSCutZero : VkAlgHide (sCutV = 0#64 ↔
      vkAlgEvalPoly1Real (pv.toIntList st.limbs) (vkAlgRatToReal (vc.toRat st.limbs)) = 0) :=
    ⟨by rw [hSCutEq]
        have hSgn := vkReal_eval_sgn_real (pv.toIntList st.limbs) (vkReal_rat_valid hVcIn)
        have h3 := vk_intSign_cases (vkAlgEvalPoly1Hom (pv.toIntList st.limbs)
          (vc.toRat st.limbs).num (vc.toRat st.limbs).den)
        rw [hSgn] at h3
        exact (vkReal_bv_ofInt_inj h3 (Or.inr (Or.inl rfl))).trans vkReal_realSign_eq_iff.2.1⟩
  obtain ⟨okC0, hmC'⟩ := vk_stack8_enter0 hLenC hm5 hmC0
  have hmCHide : VkAlgHide _ := ⟨hmC'⟩; clear hmC' hmC0 hm5
  apply vkAlg_wp_store64_imm okC0; fsteps_straight
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
    ∃ (stJ : VkAlgArenaState) (cntV : BitVec 64), stJ.Wf ∧ st.Extends stJ ∧
      VkAlgHide (vkAlgPoly1Norm (pv.toIntList st.limbs) ≠ [] →
        (cntV = 0#64 ↔ vkAlgFiberSideOk (pv.toIntList st.limbs)
          (vkAlgRatToReal (vc.toRat st.limbs)) modeBv.toNat)) ∧
      VkCcCfsCntHeap arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr
        sCutPtr cntPtr oldOk sCutV cntV stJ mR mJ)
  · rintro _J ⟨_, ⟨⟩⟩ mJ ⟨stJ, cntV, hWfJ, hExtJ, hOkIff, hmJ⟩
    have hLdCnt := loadVal_cell64 (fperm% hmJ : (cell64 cntPtr cntV ⋆ _) mJ)
    have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
    apply wp_join_group (ts := [i64]) (P := fun (okBv, ()) mT =>
      mT = mJ ∧ ∃ okV : Nat, okV ≤ 1 ∧ okBv = BitVec.ofNat 64 okV ∧ (okV = 1 ↔ cntV = 0#64))
    · rintro _Jt ⟨okBv, ⟨⟩⟩ mT ⟨rfl, okV, hOkLe, rfl, hOkEq⟩
      obtain ⟨okO, hmO⟩ := store_cell64 (BitVec.ofNat 64 okV)
        (fperm% hmJHide.val : (cell64 okOutPtr oldOk ⋆ _) _)
      fsteps_straight; apply vkAlg_wp_store64 okO; fsteps_straight
      exact vk_stack8_exit (fperm% hmO : (cell64 cntPtr cntV ⋆ _) _) fun m' hm' =>
        hdoneS (1#64, ()) m' (vk_stack8_exit (fperm% hm' : (cell64 sCutPtr sCutV ⋆ _) m')
          fun m'' hm'' => hQ 1#64 okV stJ m'' vkAlg_statusOk_1 hWfJ hExtJ
            (fun _ => ⟨hOkLe, fun hne => hOkEq.trans (hOkIff.val hne),
              vk_cfs_close_err hRm (fperm% hm'')⟩) (fun h => absurd rfl h))
    intro Jt hJt
    fsteps_straight; apply vkAlg_wp_load64 hLdCnt; fguard => hC0 hCNe
    · fsteps_straight
      exact hJt (1#64, ()) mJ ⟨rfl, 1, Nat.le_refl 1, rfl, ⟨fun _ => hC0, fun _ => rfl⟩⟩
    · fsteps_straight; exact hJt (0#64, ()) mJ ⟨rfl, 0, Nat.zero_le 1, rfl,
        ⟨fun h => absurd h (by decide), fun h => absurd h hCNe⟩⟩
  intro J hJ
  fguard => hModeLe1 hModeGt1
  · obtain ⟨okN, hmN⟩ := vk_numAt_store_neg (newNeg := 1) (by decide)
      (fperm% hmCHide.val : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) _)
    have hmNHide : VkAlgHide _ := ⟨hmN⟩; clear hmN
    fsteps_straight; apply vkAlg_wp_store64_imm okN; fsteps_straight
    apply vk_cfs_sturm_call (okOutPtr := okOutPtr) (sCutPtr := sCutPtr) (oldOk := oldOk)
      (sCutV := sCutV) (qa := ⟨{ bndN with neg := 1 }, ⟨st3.len, 1, 0, 0⟩⟩) (qb := vc)
      hSturm hPvIn hVcIn hWf hWf5 hExt05
      (vk_numInArena_set_neg hInBndN5 hBndNPos.1 (Nat.le_refl 1)) hInOne5 hPvRoR hVcRoR hScrRoR
      (ratsPtr + 896#64) vcPtr (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (fperm% hmNHide.val)
    intro rc6 cnt0 st6 m6 hRc6 hWf6 hExt06 h6Err h6Ok
    fguard => hNe6 hEq6
    · fsteps_straight; exact vk_cfs_err_exit2 hRm hRc6 hNe6 hWf6 hExt06 hdoneS hQ (h6Err hNe6)
    obtain ⟨hCntLt, hRoots, hm6⟩ := h6Ok hEq6
    have hRootsNeg : VkAlgHide _ :=
      ⟨vk_cc_cfs_roots_neg hWf hWf5 hExt05 hVcIn hBndNPos.2 hBndVal5.val hRoots⟩
    have hLdS := loadVal_cell64 (fperm% hm6 : (cell64 sCutPtr sCutV ⋆ _) m6)
    have hLdC := loadVal_cell64 (fperm% hm6 : (cell64 cntPtr (BitVec.ofNat 64 cnt0) ⋆ _) m6)
    have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6; fsteps_straight
    apply wp_join_group (ts := []) (P := fun () mI =>
      ∃ cntI : BitVec 64,
        VkAlgHide ((modeBv.toNat = 1 →
            vkAlgEvalPoly1Real (pv.toIntList st.limbs) (vkAlgRatToReal (vc.toRat st.limbs)) = 0 →
            cntI = BitVec.ofNat 64 (cnt0 - 1)) ∧
          ((modeBv.toNat ≠ 1 ∨
            vkAlgEvalPoly1Real (pv.toIntList st.limbs) (vkAlgRatToReal (vc.toRat st.limbs)) ≠ 0) →
            cntI = BitVec.ofNat 64 cnt0)) ∧
        VkCcCfsCntHeap arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr
          sCutPtr cntPtr oldOk sCutV cntI st6 mR mI)
    · rintro _Ji ⟨⟩ mI ⟨cntI, hCntI, hmI⟩
      exact hJ (rc6, ()) mI ⟨st6, cntI, hWf6, hExt06,
        ⟨vk_cc_side_branch_le1 (by have : (1#64 : BitVec 64).toNat = 1 := rfl; omega)
          (vkReal_rat_valid hVcIn) hM.val hCntLt hRootsNeg.val hCntI.val⟩, hmI⟩
    intro Ji hJi
    fguard => hM1 hMNe1
    · fsteps_straight; apply vkAlg_wp_load64 hLdS; fguard => hS0 hSNe0
      · fsteps_straight; apply vkAlg_wp_load64 hLdC; fguard => hCGt0 hCEq0
        · fsteps_straight; apply vkAlg_wp_load64 hLdC; fsteps_straight
          obtain ⟨okCm, hmCm⟩ := store_cell64 (BitVec.ofNat 64 cnt0 - 1#64)
            (fperm% hm6Hide.val : (cell64 cntPtr (BitVec.ofNat 64 cnt0) ⋆ _) m6)
          apply vkAlg_wp_store64 okCm; fsteps_straight
          exact hJi () _ ⟨BitVec.ofNat 64 cnt0 - 1#64,
            ⟨fun _ _ => vk_cc_bv64_sub1_ofNat hCntLt hCGt0,
             fun h => h.elim (fun h1 => absurd (congrArg BitVec.toNat hM1) h1)
               (fun h2 => absurd (hSCutZero.val.mp hS0) h2)⟩, fperm% hmCm⟩
        · have hc0 : cnt0 = 0 := by
            have := vkAlg_bv64_ofNat_toNat hCntLt
            have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
          fsteps_straight; exact hJi () m6 ⟨BitVec.ofNat 64 cnt0,
            ⟨fun _ _ => by simp [hc0], fun _ => rfl⟩, hm6Hide.val⟩
      · fsteps_straight; exact hJi () m6 ⟨BitVec.ofNat 64 cnt0,
          ⟨fun _ h0 => absurd (hSCutZero.val.mpr h0) hSNe0, fun _ => rfl⟩, hm6Hide.val⟩
    · fsteps_straight; exact hJi () m6 ⟨BitVec.ofNat 64 cnt0,
        ⟨fun h1 _ => absurd (BitVec.eq_of_toNat_eq (by exact h1)) hMNe1, fun _ => rfl⟩, hm6Hide.val⟩
  · obtain ⟨okN, hmN⟩ := vk_numAt_store_neg (newNeg := 0) (by decide)
      (fperm% hmCHide.val : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) _)
    have hmNHide : VkAlgHide _ := ⟨hmN⟩; clear hmN
    fsteps_straight; apply vkAlg_wp_store64_imm okN; fsteps_straight
    apply vk_cfs_sturm_call (okOutPtr := okOutPtr) (sCutPtr := sCutPtr) (oldOk := oldOk)
      (sCutV := sCutV) (qa := vc) (qb := ⟨{ bndN with neg := 0 }, ⟨st3.len, 1, 0, 0⟩⟩)
      hSturm hPvIn hVcIn hWf hWf5 hExt05
      (vk_numInArena_set_neg0 hInBndN5) hInOne5 hPvRoR hVcRoR hScrRoR
      vcPtr (ratsPtr + 896#64) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (fperm% hmNHide.val)
    intro rc6 cnt0 st6 m6 hRc6 hWf6 hExt06 h6Err h6Ok
    fguard => hNe6 hEq6
    · fsteps_straight; exact vk_cfs_err_exit2 hRm hRc6 hNe6 hWf6 hExt06 hdoneS hQ (h6Err hNe6)
    obtain ⟨hCntLt, hRoots, hm6⟩ := h6Ok hEq6
    have hRootsPos : VkAlgHide _ :=
      ⟨vk_cc_cfs_roots_pos hWf hWf5 hExt05 hVcIn hBndNPos.2 hBndVal5.val hRoots⟩
    have hLdS := loadVal_cell64 (fperm% hm6 : (cell64 sCutPtr sCutV ⋆ _) m6)
    have hLdC := loadVal_cell64 (fperm% hm6 : (cell64 cntPtr (BitVec.ofNat 64 cnt0) ⋆ _) m6)
    have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6; fsteps_straight
    apply wp_join_group (ts := []) (P := fun () mI =>
      ∃ cntI : BitVec 64,
        VkAlgHide ((modeBv.toNat = 2 →
            vkAlgEvalPoly1Real (pv.toIntList st.limbs) (vkAlgRatToReal (vc.toRat st.limbs)) = 0 →
            cntI = BitVec.ofNat 64 cnt0 + 1#64) ∧
          ((modeBv.toNat ≠ 2 ∨
            vkAlgEvalPoly1Real (pv.toIntList st.limbs) (vkAlgRatToReal (vc.toRat st.limbs)) ≠ 0) →
            cntI = BitVec.ofNat 64 cnt0)) ∧
        VkCcCfsCntHeap arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr
          sCutPtr cntPtr oldOk sCutV cntI st6 mR mI)
    · rintro _Ji ⟨⟩ mI ⟨cntI, hCntI, hmI⟩
      exact hJ (rc6, ()) mI ⟨st6, cntI, hWf6, hExt06,
        ⟨vk_cc_side_branch_gt1 (by have : (1#64 : BitVec 64).toNat = 1 := rfl; omega)
          (vkReal_rat_valid hVcIn) hM.val (by simp [VkAlgPoly1Model.toIntList]; omega)
          hCntLt hRootsPos.val hCntI.val⟩, hmI⟩
    intro Ji hJi
    fguard => hM2 hMNe2
    · fsteps_straight; apply vkAlg_wp_load64 hLdS; fguard => hS0 hSNe0
      · fsteps_straight; apply vkAlg_wp_load64 hLdC; fsteps_straight
        obtain ⟨okCp, hmCp⟩ := store_cell64 (BitVec.ofNat 64 cnt0 + 1#64)
          (fperm% hm6Hide.val : (cell64 cntPtr (BitVec.ofNat 64 cnt0) ⋆ _) m6)
        apply vkAlg_wp_store64 okCp; fsteps_straight
        exact hJi () _ ⟨BitVec.ofNat 64 cnt0 + 1#64,
          ⟨fun _ _ => rfl, fun h => h.elim (fun h1 => absurd (congrArg BitVec.toNat hM2) h1)
            (fun h2 => absurd (hSCutZero.val.mp hS0) h2)⟩, fperm% hmCp⟩
      · fsteps_straight; exact hJi () m6 ⟨BitVec.ofNat 64 cnt0,
          ⟨fun _ h0 => absurd (hSCutZero.val.mpr h0) hSNe0, fun _ => rfl⟩, hm6Hide.val⟩
    · fsteps_straight; exact hJi () m6 ⟨BitVec.ofNat 64 cnt0,
        ⟨fun h2 _ => absurd (BitVec.eq_of_toNat_eq (by exact h2)) hMNe2, fun _ => rfl⟩, hm6Hide.val⟩

#assert_std3 brep_vkalg_check_fiber_side_wp

/-! ## 3. Function 22b: `brep_vkalg_cert_curve_fibers_wp` -/

private theorem vk_fib_pos_mul_pos {limbs : List Nat} {a b c : VkAlgNumModel}
    (haWf : VkAlgNumWf limbs a) (hbWf : VkAlgNumWf limbs b) (hcWf : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len ∧ c.neg = 0 := by
  have ha := (vkAlgNumVal_gt_zero_iff haWf).mpr ⟨haP, haN⟩
  have hb := (vkAlgNumVal_gt_zero_iff hbWf).mpr ⟨hbP, hbN⟩
  exact (vkAlgNumVal_gt_zero_iff hcWf).mp (by rw [hVal]; exact Int.mul_pos ha hb)

private theorem vk_fib_neg_mul_pos {limbs : List Nat} {a b c : VkAlgNumModel}
    (haWf : VkAlgNumWf limbs a) (hbWf : VkAlgNumWf limbs b) (hcWf : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 1) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len := by
  have ha := (vkAlgNumVal_lt_zero_iff haWf).mpr ⟨haP, haN⟩
  have hb := (vkAlgNumVal_gt_zero_iff hbWf).mpr ⟨hbP, hbN⟩
  have hlt : vkAlgNumVal limbs c < 0 := by
    rw [hVal]
    have h1 : 0 < (-vkAlgNumVal limbs a) * vkAlgNumVal limbs b := Int.mul_pos (by omega) hb
    rw [Int.neg_mul] at h1; omega
  exact ((vkAlgNumVal_lt_zero_iff hcWf).mp hlt).1

private theorem vk_fib_double_pos {st st' : VkAlgArenaState} {a b : VkAlgNumModel}
    (haWf : VkAlgNumWf st.limbs a) (hbWf : VkAlgNumWf st'.limbs b)
    (haP : 0 < a.len) (haN : a.neg = 0)
    (hVal : vkAlgNumVal st'.limbs b =
      if (0 : BitVec 64).toNat % 2 = 1 then vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs a
      else vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs a) :
    0 < b.len ∧ b.neg = 0 := by
  rw [vk_add0_eq] at hVal
  have ha := (vkAlgNumVal_gt_zero_iff haWf).mpr ⟨haP, haN⟩
  exact (vkAlgNumVal_gt_zero_iff hbWf).mp (by omega)

private theorem vk_fib_xor1_eq {n : Nat} (hle : n ≤ 1) :
    BitVec.ofNat 64 n ^^^ (1 : BitVec 64) = BitVec.ofNat 64 (1 - n) ∧ 1 - n ≤ 1 := by
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem vk_ratAt_join {p : BitVec 64} {n d : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ VkAlgNumAt (p + 32#64) d ⋆ F) m) :
    (VkAlgRatAt p ⟨n, d⟩ ⋆ F) m := by
  unfold VkAlgRatAt; exact fperm% hm

private theorem vk_poly1BufAt_open {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ R) m) :
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧ (∀ n ∈ cs, VkAlgNumInArena st n) ∧
    (∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    ∃ pad : BitVec 64,
      (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
       VkAlgNumArrayAt cPtr cs ⋆
       VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨h1, h2, h3, h4, pad, hB⟩, hR⟩ := sep_iff.mp hm
  exact ⟨h1, h2, h3, h4, pad, fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hB, hR⟩)⟩

private theorem vk_poly1Buf_parts_to_ro {p cPtr pad : BitVec 64} {cap : Nat}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
           VkAlgNumArrayAt cPtr cs ⋆ R) m) :
    VkAlgPoly1RoAt p ⟨cs, cap, pad.toNat⟩ m := by
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hHdr : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
      (VkAlgNumArrayAt cPtr cs ⋆ R)) m := by fperm hm
  refine ⟨cPtr, hLen, hCap, pad.isLt,
    by simpa using loadVal_array64 (i := 0) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 1) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 2) (by simp) hHdr,
    by have h3 := loadVal_array64 (i := 3) (by simp) hHdr; simpa [BitVec.ofNat_toNat] using h3,
    vkAlgNumArrayAt_to_ro (by dsimp; omega) (fperm% hm : (VkAlgNumArrayAt cPtr cs ⋆ _) m)⟩

private theorem vk_poly1Buf_parts_to_slot {p cPtr pad : BitVec 64} {cap : Nat}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
           VkAlgNumArrayAt cPtr cs ⋆
           VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length))
             (4 * (cap - cs.length)) ⋆ R) m) :
    (VkAlgPoly1BufSlot p cPtr cap ⋆ R) m := by
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt cPtr cs ⋆ _) m)
  have h2 : (VkAlgWordSlots cPtr (4 * cs.length) ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (8 * (4 * cs.length))) (4 * cap - 4 * cs.length) ⋆
      (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆ R)) m := by
    rw [show 8 * (4 * cs.length) = 32 * cs.length by omega,
      show 4 * cap - 4 * cs.length = 4 * (cap - cs.length) by omega]
    exact fperm% h1
  have h3 := vkAlgWordSlots_join_sep (n := 4 * cap) (4 * cs.length) (by omega) h2
  obtain ⟨mL, mR, hu, hdj, hB, hR⟩ := sep_iff.mp
    (fperm% h3 : ((array64 p _ ⋆ VkAlgWordSlots cPtr (4 * cap)) ⋆ R) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hCap, BitVec.ofNat 64 cs.length, pad, hB⟩, hR⟩

private theorem vk_fib_close_all
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {certV : BitVec 64} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
           VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have hJ := vkAlgWordSlots_join_sep (base := ratsPtr + 640#64) (n := 16) 8 (by decide)
    (by rw [show ratsPtr + 640#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 704#64 by
          rw [BitVec.add_assoc]; rfl, show 16 - 8 = 8 by decide]
        exact fperm% [VkAlgRatSlot] hm)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hJ : (_ ⋆ Eq mR) m'))

private theorem vk_fib_close_loop
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {certV : BitVec 64} {umid : VkAlgRatModel} {mR m' : Mem 64}
    {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have hP := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆ _) m')
  have hU := vkAlgRatAt_to_slot_sep (fperm% hP : (VkAlgRatAt (ratsPtr + 640#64) umid ⋆ _) m')
  exact vk_fib_close_all hRm (fperm% hU)

private theorem vk_cc_fib_grid_rowLen (limbs : List Nat) (lu lv su : Nat)
    (grid : List VkAlgNumModel) :
    ∀ row ∈ vkAlgGridToPoly2 limbs lu lv su grid, row.length = lu := by
  intro row hrow; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow; simp

private def VkCcFibGoal (fsfP : VkAlgPoly2) (lu lv : Nat) (u0R u1R aR bR cR : CReal) (fi : Nat) :
    Prop :=
  let uMid := (u0R + u1R) / (2 : CReal)
  (1 ≤ fi → 0 < lu → 0 < lv → vkAlgEvalPoly1Real (vkAlgPoly2LcV fsfP) uMid ≠ (0 : CReal) →
    ∀ v : CReal, vkAlgEvalPoly2Real fsfP uMid v = (0 : CReal) →
      (0 : CReal) < aR * uMid + bR * v + cR) ∧
  (2 ≤ fi → 0 < lu → 0 < lv → vkAlgEvalPoly1Real (vkAlgPoly2LcV fsfP) u0R ≠ (0 : CReal) →
    ∀ v : CReal, vkAlgEvalPoly2Real fsfP u0R v = (0 : CReal) →
      (0 : CReal) ≤ aR * u0R + bR * v + cR) ∧
  (3 ≤ fi → 0 < lu → 0 < lv → vkAlgEvalPoly1Real (vkAlgPoly2LcV fsfP) u1R ≠ (0 : CReal) →
    ∀ v : CReal, vkAlgEvalPoly2Real fsfP u1R v = (0 : CReal) →
      (0 : CReal) ≤ aR * u1R + bR * v + cR)

private theorem vk_cc_fib_goal_step {fsfP : VkAlgPoly2} {lu lv fi bNeg mode : Nat}
    {u0R u1R vCutR : CReal} {uq : VkAlgRat} {aI bI cI : Int} {pfInt : List Int}
    (hPrev : VkCcFibGoal fsfP lu lv u0R u1R (CReal.ofRat (aI : Rat))
      (CReal.ofRat (bI : Rat)) (CReal.ofRat (cI : Rat)) fi)
    (hFiLt : fi < 3) (hFsfLen : fsfP.length = lv) (hRowLen : ∀ row ∈ fsfP, row.length = lu)
    (hUqV : uq.Valid)
    (hUqR : (fi = 0 → vkAlgRatToReal uq = (u0R + u1R) / (2 : CReal)) ∧
      (fi = 1 → vkAlgRatToReal uq = u0R) ∧ (fi = 2 → vkAlgRatToReal uq = u1R))
    (hBSign : (bNeg = 0 → 0 < bI) ∧ (bNeg = 1 → bI < 0) ∧ (bNeg = 0 ∨ bNeg = 1))
    (hMode : (bNeg = 0 → fi = 0 → mode = 0) ∧ (bNeg = 0 → fi ≠ 0 → mode = 1) ∧
      (bNeg = 1 → fi = 0 → mode = 2) ∧ (bNeg = 1 → fi ≠ 0 → mode = 3))
    (hVcut : vCutR = -(CReal.ofRat (aI : Rat) * vkAlgRatToReal uq + CReal.ofRat (cI : Rat)) /
      CReal.ofRat (bI : Rat))
    (hPfEq : 0 < lu → 0 < lv →
      pfInt = vkAlgPoly1Norm (vkAlgPoly2EvalURat fsfP (lu - 1) uq.num uq.den))
    (hSide : vkAlgPoly1Norm pfInt ≠ [] → vkAlgFiberSideOk pfInt vCutR mode) :
    VkCcFibGoal fsfP lu lv u0R u1R (CReal.ofRat (aI : Rat))
      (CReal.ofRat (bI : Rat)) (CReal.ofRat (cI : Rat)) (fi + 1) := by
  have hStep := vk_cc_fiber_ok_of_side (isMid := decide (fi = 0)) hFsfLen hRowLen hUqV hBSign
    ⟨fun hb hm => hMode.1 hb (of_decide_eq_true hm),
     fun hb hm => hMode.2.1 hb (of_decide_eq_false hm),
     fun hb hm => hMode.2.2.1 hb (of_decide_eq_true hm),
     fun hb hm => hMode.2.2.2 hb (of_decide_eq_false hm)⟩ hVcut hPfEq hSide
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · by_cases hf0 : fi = 0
    · subst hf0; simp only [decide_true, ↓reduceIte] at hStep
      rw [hUqR.1 rfl] at hStep; exact hStep
    · exact hPrev.1 (by omega)
  · by_cases hf1 : fi = 1
    · subst hf1; simp only [show decide (1 = 0) = false by decide, Bool.false_eq_true,
        ↓reduceIte] at hStep
      rw [hUqR.2.1 rfl] at hStep; exact hStep
    · exact hPrev.2.1 (by omega)
  · have hf2 : fi = 2 := by omega
    subst hf2; simp only [show decide (2 = 0) = false by decide, Bool.false_eq_true,
      ↓reduceIte] at hStep
    rw [hUqR.2.2 rfl] at hStep; exact hStep

private theorem vk_cc_fib_side_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr certOutPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr
      sidePtr modeBv oldCert : BitVec 64}
    {nCap pCap bCap rCap : Nat} {stD : VkAlgArenaState}
    {pfCs : List VkAlgNumModel} {umid vcut : VkAlgRatModel} {mR mS : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSide : Γ.Has "brep_vkalg_check_fiber_side" brepVkAlgCheckFiberSideSpec)
    (hVcInD : VkAlgRatInArena stD vcut)
    (hScrRoR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hmS : (cell64 sidePtr 0#64 ⋆
            VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stD 16 ⋆ cell64 certOutPtr oldCert ⋆
            VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stD pfCs ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatAt (ratsPtr + 704#64) vcut ⋆
            VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mS)
    (hCont : ∀ (rcS : BitVec 64) (okV : Nat) (stS : VkAlgArenaState) (mS' : Mem 64),
      vkAlgStatusOk rcS → stS.Wf → stD.Extends stS →
      (rcS ≠ 1#64 →
        (cell64 sidePtr 0#64 ⋆
         VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stS 16 ⋆ cell64 certOutPtr oldCert ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mS') →
      (rcS = 1#64 → okV ≤ 1 ∧
        (vkAlgPoly1Norm (pfCs.map (vkAlgNumVal stD.limbs)) ≠ [] →
          (okV = 1 ↔ vkAlgFiberSideOk (pfCs.map (vkAlgNumVal stD.limbs))
            (vkAlgRatToReal (vcut.toRat stD.limbs)) modeBv.toNat)) ∧
        (cell64 sidePtr (BitVec.ofNat 64 okV) ⋆
         VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stS 16 ⋆ cell64 certOutPtr oldCert ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mS') →
      wp Γ Q X (k (rcS, ())) mS') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) "brep_vkalg_check_fiber_side"
        (Arg.var arenaPtr, Arg.var (polysPtr + 736#64), Arg.var (ratsPtr + 704#64),
         Arg.var modeBv, Arg.var sidePtr, Arg.var scrPtr, ()) k) mS := by
  obtain ⟨hPfLenLe, hPfCapLe, hPfIn, _, pfPad, hmSOpen⟩ := vk_poly1BufAt_open
    (fperm% hmS : (VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stD pfCs ⋆ _) mS)
  apply wp_call_of_spec; apply hSide; dsimp only [vals, Arg.val, brepVkAlgCheckFiberSideSpec]
  refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    stD, ⟨pfCs, 33, pfPad.toNat⟩, vcut, 0#64, _, hPfIn, hVcInD, fperm% hmSOpen,
    fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hPfLenLe hPfCapLe (fperm% hmF),
      vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) vcut ⋆ _) mF),
      vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrRoR⟩, ?_⟩
  intro rcS okV stS mS' hRcS hWfS hExtDS hSOk hSErr
  exact hCont rcS okV stS mS' hRcS hWfS hExtDS
    (fun hNe => by
      have hS1 := vk_poly1Buf_parts_to_slot hPfLenLe hPfCapLe (fperm% (hSErr hNe))
      have hV1 := vkAlgRatAt_to_slot_sep
        (fperm% hS1 : (VkAlgRatAt (ratsPtr + 704#64) vcut ⋆ _) mS')
      exact fperm% hV1)
    (fun hEq => by
      obtain ⟨hLe, hIff, hm'⟩ := hSOk hEq
      have hS1 := vk_poly1Buf_parts_to_slot hPfLenLe hPfCapLe (fperm% hm')
      have hV1 := vkAlgRatAt_to_slot_sep (fperm% hS1 : (VkAlgRatAt (ratsPtr + 704#64) vcut ⋆ _) mS')
      exact ⟨hLe, hIff, fperm% hV1⟩)

private theorem vk_fib_evalU_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr fsfPtr segPtr certOutPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr ratsPtr
      uqPtr : BitVec 64}
    {lu lv su : Nat} {st stL : VkAlgArenaState} {gridF : List VkAlgNumModel}
    {u0 u1 umid uq : VkAlgRatModel} {oldCert : BitVec 64} {mR ml : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hFsfIn : VkAlgPoly2GridInArena st lu lv su gridF)
    (hWf : st.Wf) (hWfL : stL.Wf) (hExtL : st.Extends stL) (hUqIn : VkAlgRatInArena stL uq)
    (hFsfRoR : VkAlgPoly2RoAt fsfPtr lu lv su gridF mR)
    (hU0RoR : VkAlgRatRoAt (segPtr + 32#64) u0 mR)
    (hU1RoR : VkAlgRatRoAt (segPtr + 96#64) u1 mR)
    (hUqCase : (uq = umid ∧ uqPtr = ratsPtr + 640#64) ∨
               (uq = u0 ∧ uqPtr = segPtr + 32#64) ∨
               (uq = u1 ∧ uqPtr = segPtr + 96#64))
    (hmL : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 16 ⋆ cell64 certOutPtr oldCert ⋆
            VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
            VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) ml)
    (hCont : ∀ (rc : BitVec 64) (st1 : VkAlgArenaState) (m1 : Mem 64),
      vkAlgStatusOk rc → st1.Wf → stL.Extends st1 →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 16 ⋆ cell64 certOutPtr oldCert ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m1) →
      (rc = 1#64 → ∃ pfCs : List VkAlgNumModel,
        (0 < lu → 0 < lv → pfCs.map (vkAlgNumVal st1.limbs) =
          vkAlgPoly1Norm (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st.limbs lu lv su gridF)
            (lu - 1) (vkAlgNumVal stL.limbs uq.num) (vkAlgNumVal stL.limbs uq.den))) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 certOutPtr oldCert ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 st1 pfCs ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m1) →
      wp Γ Q X (k (rc, ())) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) "brep_vkalg_poly2_eval_u_rat"
        (Arg.var arenaPtr, Arg.var fsfPtr, Arg.var uqPtr,
         Arg.var (polysPtr + 736#64), Arg.var scrPtr, ()) k) ml := by
  apply wp_call_of_spec; apply hEvalU
  dsimp only [vals, Arg.val, brepVkAlgPoly2EvalURatSpec]
  by_cases hNull : arenaPtr = 0#64 ∨ fsfPtr = 0#64 ∨ uqPtr = 0#64 ∨
      polysPtr + 736#64 = 0#64 ∨ scrPtr = 0#64
  · exact Or.inl ⟨hNull, hCont 3#64 stL ml vkAlg_statusOk_3 hWfL (vkAlgArenaExtends_refl stL)
      (fun _ => hmL) (fun h => absurd h (by decide))⟩
  · have hmP12 := vkAlg_prefix16_open12 (fperm% hmL : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) ml)
    have hFsfInL := vkAlgPoly2GridInArena_extends hWf hWfL hExtL hFsfIn
    refine Or.inr ⟨fun h => hNull (Or.inl h), fun h => hNull (Or.inr (Or.inl h)),
      fun h => hNull (Or.inr (Or.inr (Or.inl h))),
      fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h)))),
      limbsPtr, tmpPtr, numsPtr + 87040#64, stL, lu, lv, su, 33, gridF, uq, _,
      hFsfInL, hUqIn.1, hUqIn.2.1, fperm% hmP12, fun mF hmF => ⟨
        vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFsfRoR, ?_⟩, ?_⟩
    · rcases hUqCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) uq ⋆ _) mF)
      · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU0RoR
      · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU1RoR
    · intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
      by_cases hOk : rc1 = 1#64
      · obtain ⟨pfCs, _, _, hPfEq, hm1⟩ := h1Ok hOk
        rcases hFsfRoR with ⟨_, hLuSu, _, _, hGLen, _⟩
        have hGridEq := vkAlgGridToPoly2_extends hWf hWfL hExtL hLuSu hGLen hFsfIn
        exact hCont rc1 st1 m1 hRc1 hWf1 hExt1 (fun h => absurd hOk h)
          (fun _ => ⟨pfCs, fun hlu hlv => by
            rw [hPfEq, ite_eq_right (by omega), hGridEq], fperm% hm1⟩)
      · have h16 := vkAlg_prefix16_close12 (fperm% (h1Err hOk))
        exact hCont rc1 st1 m1 hRc1 hWf1 hExt1 (fun _ => fperm% h16) (fun h => absurd h hOk)

private theorem vk_fib_uq_ro {segPtr ratsPtr : BitVec 64} {u0 u1 umid uq : VkAlgRatModel}
    {uqPtr : BitVec 64} {mR mF : Mem 64} {P : Mem 64 → Prop}
    (hU0RoR : VkAlgRatRoAt (segPtr + 32#64) u0 mR)
    (hU1RoR : VkAlgRatRoAt (segPtr + 96#64) u1 mR)
    (hUqCase : (uq = umid ∧ uqPtr = ratsPtr + 640#64) ∨
               (uq = u0 ∧ uqPtr = segPtr + 32#64) ∨
               (uq = u1 ∧ uqPtr = segPtr + 96#64))
    (hmF : (VkAlgRatAt (ratsPtr + 640#64) umid ⋆ Eq mR ⋆ P) mF) :
    VkAlgRatRoAt uqPtr uq mF := by
  rcases hUqCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) uq ⋆ _) mF)
  · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU0RoR
  · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU1RoR

private theorem vk_fib_rat_ro_err
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {oldCert : BitVec 64} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 48 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           cell64 certOutPtr oldCert ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
           VkAlgNumSlot (ratsPtr + 640#64) ⋆ VkAlgNumSlot (ratsPtr + 640#64 + 32#64) ⋆
           VkAlgRatSlot (ratsPtr + 704#64) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr oldCert ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm)))
  have hU := vkAlgRatSlot_join (fperm% h16 :
    (VkAlgNumSlot (ratsPtr + 640#64) ⋆ VkAlgNumSlot (ratsPtr + 640#64 + 32#64) ⋆ _) _)
  exact vk_fib_close_all hRm (fperm% hU)

private theorem vk_fib_mid_err
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {stE stM : VkAlgArenaState} {oldCert : BitVec 64} {pfCs : List VkAlgNumModel}
    {umid : VkAlgRatModel} {mR mM : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hmM : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stM ⋆ VkAlgWordSlots tmpPtr 48 ⋆
            VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
            VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
            cell64 certOutPtr oldCert ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stE pfCs ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgRatAt (ratsPtr + 640#64) umid ⋆
            VkAlgNumSlot (ratsPtr + 704#64) ⋆ VkAlgNumSlot (ratsPtr + 704#64 + 32#64) ⋆
            VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mM) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stM 16 ⋆ cell64 certOutPtr oldCert ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) mM := by
  have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hmM)))
  have hS := vkAlgPoly1BufAt_to_slot_sep
    (fperm% h16 : (VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stE pfCs ⋆ _) _)
  have hV := vkAlgRatSlot_join (fperm% hS :
    (VkAlgNumSlot (ratsPtr + 704#64) ⋆ VkAlgNumSlot (ratsPtr + 704#64 + 32#64) ⋆ _) _)
  exact vk_fib_close_loop hRm (fperm% hV)

private abbrev VkCcFibVcutHeap (arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr
    ratsPtr oldCert : BitVec 64) (stD : VkAlgArenaState) (pfCs : List VkAlgNumModel)
    (umid vcut : VkAlgRatModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stD 16 ⋆ cell64 certOutPtr oldCert ⋆
  VkAlgWordSlots numsPtr (4 * 396) ⋆
  VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stD pfCs ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆
  VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatAt (ratsPtr + 704#64) vcut ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR

private theorem vk_cc_fib_b_ne0 {limbs : List Nat} {b : VkAlgNumModel}
    (hWf : VkAlgNumWf limbs b) (hPos : 0 < b.len) : vkAlgNumVal limbs b ≠ 0 := fun h0 => by
  rcases (show b.neg = 0 ∨ b.neg = 1 by have := hWf.2.2.1; omega) with h | h
  · exact absurd h0 (Int.ne_of_gt ((vkAlgNumVal_gt_zero_iff hWf).mpr ⟨hPos, h⟩))
  · exact absurd h0 (Int.ne_of_lt ((vkAlgNumVal_lt_zero_iff hWf).mpr ⟨hPos, h⟩))

private theorem vk_cc_fib_vcd_neg1 {limbs limbsL limbsD : List Nat} {b uD vcD : VkAlgNumModel}
    (hbWf : VkAlgNumWf limbs b) (hbPos : 0 < b.len) (hb1 : b.neg = 1)
    (hUDPos : 0 < vkAlgNumVal limbsL uD) (hVcDWf : VkAlgNumWf limbsD vcD)
    (hVal : vkAlgNumVal limbsD vcD = vkAlgNumVal limbs b * vkAlgNumVal limbsL uD) :
    vcD.neg = 1 := by
  have hbLt := (vkAlgNumVal_lt_zero_iff hbWf).mpr ⟨hbPos, hb1⟩
  have hlt : vkAlgNumVal limbsD vcD < 0 := by
    rw [hVal]
    have := Int.mul_pos (show 0 < -vkAlgNumVal limbs b by omega) hUDPos
    rw [Int.neg_mul] at this; omega
  exact ((vkAlgNumVal_lt_zero_iff hVcDWf).mp hlt).2

public theorem brep_vkalg_cert_curve_fibers_wp (Γ : Env)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hSide : Γ.Has "brep_vkalg_check_fiber_side" brepVkAlgCheckFiberSideSpec) :
    ∀ xs m Q X, brepVkAlgCertCurveFibersSpec xs m Q X →
      Func.wp Γ brep_vkalg_cert_curve_fibers.body xs m Q X := by
  dsimp [brep_vkalg_cert_curve_fibers]
  rintro ⟨arenaPtr, fsfPtr, segPtr, linPtr, certOutPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      lu, lv, su, luS, lvS, suS, st, gridF, gridS, u0, u1, lin, oldCert, R,
      hFsfIn, hU0In, hU1In, hLinAIn, hLinBIn, hLinCIn, hLinBPos, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
      VkAlgWordSlots (ratsPtr + 640#64) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hFsfRoR, hSegRoR, hLinRoR, hScrRoR⟩ := hRoR mR hRm
  have hSpR := vkAlgWordSlots_split_sep (base := ratsPtr + 640#64) (n := 16) 8 (by decide)
    (fperm% hmEq0 : (VkAlgWordSlots (ratsPtr + 640#64) 16 ⋆ _) m)
  rw [show ratsPtr + 640#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 704#64 by
    rw [BitVec.add_assoc]; rfl, show 16 - 8 = 8 by decide] at hSpR
  have hSpUmid :=
    vkAlgRatSlot_split (fperm% [VkAlgRatSlot] hSpR : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ _) m)
  have hP12 := vkAlg_prefix16_open12 (fperm% hSpUmid : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  have hLimbs0 := vk_prefix12_to_limbs (fperm% hP12 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp0⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hScrRo0 := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrRoR
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hR10 := vkAlg_bv64_idx64_k (k := 10#64) (c := 640#64)
  have hR11 := vkAlg_bv64_idx64_k (k := 11#64) (c := 704#64)
  have hP23 := vkAlg_bv64_idx32_k (k := 23#64) (c := 736#64)
  have hN2720 := vkAlg_bv64_idx32_k (k := 2720#64) (c := 87040#64)
  have hSeg64 : segPtr + (64 : BitVec 64) = segPtr + 32#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hSeg128 : segPtr + (128 : BitVec 64) = segPtr + 96#64 + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have hLimbsHide : VkAlgHide _ := ⟨hLimbs0⟩
  clear hm0 hmEq0 hSpR hSpUmid hP12 hLimbs0 hmAr0
  unfold Func.wp brep_vkalg_cert_curve_fibers_body
  fsteps_straight; apply vkAlg_wp_load64 hLdTmp0
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hI12, hSeg128]
  apply vk_call_bi_mul_ret_chk hMul hU0In.1 hU1In.2.1
  · exact fperm% hLimbsHide.val
  · intro mF hmF
    exact ⟨(vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1).1,
      (vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2).2⟩
  · intro st1 m1 hWf1 hExt1 hm1
    exact hQ 5#64 oldCert st1 m1 vkAlg_statusOk_5 hWf1 hExt1 (Or.inl rfl)
      (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] hm1))
  intro st1 t12 m1 hWf1 hExt1 hInT12 hValT12 hm1
  obtain ⟨hU0In1, _⟩ := vkAlgRatInArena_extends hWf hWf1 hExt1 hU0In
  obtain ⟨hU1In1, _⟩ := vkAlgRatInArena_extends hWf hWf1 hExt1 hU1In
  fsteps_straight; rw [hI13, hSeg64]
  apply vk_call_bi_mul_ret_chk hMul hU1In1.1 hU0In1.2.1; · exact fperm% hm1
  · intro mF hmF; exact ⟨(vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2).1,
      (vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1).2⟩
  · intro st2 m2 hWf2 hExt2 hm2
    exact hQ 5#64 oldCert st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2)
      (Or.inl rfl) (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] (vkAlgNumAt_to_slot_sep
        (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m2))))
  intro st2 t13 m2 hWf2 hExt2 hInT13 hValT13 hm2
  have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
  obtain ⟨hInT12_2, hVT12_2⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInT12
  fsteps_straight; rw [hI12, hI13, hR10]
  apply vk_cc_call_bi_add_ret_chk hAdd hInT12_2 hInT13; · exact fperm% hm2
  · intro mF hmF; exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF)⟩
  · intro st3 m3 hWf3 hExt3 hm3
    have s1 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m3)
    have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m3)
    exact hQ 5#64 oldCert st3 m3 vkAlg_statusOk_5 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3)
      (Or.inl rfl) (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] s2))
  intro st3 umidN m3 hWf3 hExt3 hInUmidN hValUmidN hm3
  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m3)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m3)
  obtain ⟨hU0In3, _⟩ := vkAlgRatInArena_extends hWf hWf3 hExt03 hU0In
  obtain ⟨hU1In3, _⟩ := vkAlgRatInArena_extends hWf hWf3 hExt03 hU1In
  fsteps_straight; rw [hSeg64, hSeg128, hI14]
  apply vk_call_bi_mul_ret_chk hMul hU0In3.2.1 hU1In3.2.1; · exact fperm% s2
  · intro mF hmF; exact ⟨(vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1).2,
      (vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2).2⟩
  · intro st4 m4 hWf4 hExt4 hm4
    exact hQ 5#64 oldCert st4 m4 vkAlg_statusOk_5 hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
      (Or.inl rfl) (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] (vkAlgNumAt_to_slot_sep
        (fperm% hm4 : (VkAlgNumAt (ratsPtr + 640#64) umidN ⋆ _) m4))))
  intro st4 t14 m4 hWf4 hExt4 hInT14 hValT14 hm4
  have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
  obtain ⟨hU0In4, _⟩ := vkAlgRatInArena_extends hWf3 hWf4 hExt4 hU0In3
  obtain ⟨hU1In4, _⟩ := vkAlgRatInArena_extends hWf3 hWf4 hExt4 hU1In3
  have hT14Pos : 0 < t14.len ∧ t14.neg = 0 :=
    vk_fib_pos_mul_pos hU0In4.2.1.2 hU1In4.2.1.2 hInT14.2 hU0In4.2.2.1 hU0In4.2.2.2
      hU1In4.2.2.1 hU1In4.2.2.2 (by
        rw [hValT14, (vkAlgNumInArena_extends hWf3 hWf4 hExt4 hU0In3.2.1).2,
          (vkAlgNumInArena_extends hWf3 hWf4 hExt4 hU1In3.2.1).2])
  fsteps_straight; rw [hI14]
  apply vk_cc_call_bi_add_ret_chk hAdd hInT14 hInT14; · exact fperm% hm4
  · intro mF hmF; exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF)⟩
  · intro st5 m5 hWf5 hExt5 hm5
    have s1 := vkAlgNumAt_to_slot_sep (fperm% hm5 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m5)
    have sU := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (ratsPtr + 640#64) umidN ⋆ _) m5)
    exact hQ 5#64 oldCert st5 m5 vkAlg_statusOk_5 hWf5 (vkAlgArenaExtends_trans hExt04 hExt5)
      (Or.inl rfl) (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] sU))
  intro st5 umidD m5 hWf5 hExt5 hInUmidD hValUmidD hm5
  have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
  obtain ⟨hInT14_5, hVT14_5⟩ := vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInT14
  obtain ⟨hUmidDPos, hUmidDNeg⟩ := vk_pos_dbl hInT14_5.2 hInUmidD.2 hT14Pos.1 hT14Pos.2
    (by rw [hValUmidD, hVT14_5])
  obtain ⟨hInUmidN5, hVUmidN5⟩ :=
    vkAlgNumInArena_extends hWf3 hWf5 (vkAlgArenaExtends_trans hExt4 hExt5) hInUmidN
  let umid : VkAlgRatModel := ⟨umidN, umidD⟩
  have hUmidIn5 : VkAlgRatInArena st5 umid := ⟨hInUmidN5, hInUmidD, hUmidDPos, hUmidDNeg⟩
  have hUmidReal : VkAlgHide (vkAlgRatToReal (umid.toRat st5.limbs) =
      (vkAlgRatToReal (u0.toRat st.limbs) + vkAlgRatToReal (u1.toRat st.limbs)) / (2 : CReal)) :=
    ⟨vk_cc_umid_real (vkReal_rat_valid hU0In) (vkReal_rat_valid hU1In) (by
      rw [hVUmidN5, hValUmidN, hVT12_2, hValT12, hValT13,
        (vkAlgNumInArena_extends hWf hWf1 hExt1 hU1In.1).2,
        (vkAlgNumInArena_extends hWf hWf1 hExt1 hU0In.2.1).2]; rfl) (by
      rw [hValUmidD, hValT14, (vkAlgNumInArena_extends hWf hWf3 hExt03 hU0In.2.1).2,
        (vkAlgNumInArena_extends hWf hWf3 hExt03 hU1In.2.1).2]; rfl)⟩
  let fsfP := vkAlgGridToPoly2 st.limbs lu lv su gridF
  let u0R := vkAlgRatToReal (u0.toRat st.limbs); let u1R := vkAlgRatToReal (u1.toRat st.limbs)
  let aR := CReal.ofRat (vkAlgNumVal st.limbs lin.a : Rat)
  let bR := CReal.ofRat (vkAlgNumVal st.limbs lin.b : Rat)
  let cR := CReal.ofRat (vkAlgNumVal st.limbs lin.c : Rat)
  have hm5Umid := vk_ratAt_join (fperm% (vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12
    (fperm% (vkAlgNumAt_to_slot_sep (fperm% hm5 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m5)))))) :
    (VkAlgNumAt (ratsPtr + 640#64) umidN ⋆ VkAlgNumAt (ratsPtr + 640#64 + 32#64) umidD ⋆ _) m5)
  obtain ⟨op0, op2, op1, hmPfib⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 736#64)
    (bufPtr := numsPtr + 87040#64) (cap := 33) (by decide)
    (fperm% hm5Umid : (VkAlgWordSlots (polysPtr + 736#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 87040#64) (4 * 33) ⋆ _) m5)
  have hScrRo5 := vkAlgScratchHdrRoAt_lift (fperm% hm5Umid : (_ ⋆ Eq mR) m5) hScrRoR
  have hScrRoP := vkAlgScratchHdrRoAt_lift (fperm% hmPfib : (_ ⋆ Eq mR) _) hScrRoR
  have hLinRoP := vkAlgLinHalfRoAt_lift (fperm% hmPfib : (_ ⋆ Eq mR) _) hLinRoR
  have hmPfibHide : VkAlgHide _ := ⟨hmPfib⟩; clear hm5 hm5Umid hmPfib
  fsteps_straight; apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.2.2.1; fsteps_straight
  apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.1; fsteps_straight; rw [hP23, hN2720]
  apply vkAlg_wp_store64 op0; fsteps_straight; apply vkAlg_wp_store64_imm op2; fsteps_straight
  apply vkAlg_wp_store64_imm op1; fsteps_straight
  apply vkAlg_wp_load64 hScrRoP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; fsteps_straight
  apply vkAlg_wp_load64_add hLinRoP.2.1.2.2.2.2.2.2.1; fsteps_straight; rw [hR11]
  floop_inv
    (inv := fun (_, fi, ()) ml =>
      fi.toNat ≤ 3 ∧ ∃ stL : VkAlgArenaState, stL.Wf ∧ st5.Extends stL ∧
        VkAlgHide (VkCcFibGoal fsfP lu lv u0R u1R aR bR cR fi.toNat) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 16 ⋆ cell64 certOutPtr oldCert ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) ml)
    (μ := fun (_, fi, ()) => 3 - fi.toNat)
  · fjump
    exact ⟨Nat.zero_le _, st5, hWf5, vkAlgArenaExtends_refl st5,
      ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩,
      fperm% [VkAlgRatSlot] hmPfibHide.val⟩
  rename_i ml ih hFiLe stL hWfL hExt5L hGoalL hmL
  have hExtL := vkAlgArenaExtends_trans hExt05 hExt5L
  obtain ⟨hUmidInL, _⟩ := vkAlgRatInArena_extends hWf5 hWfL hExt5L hUmidIn5
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fguard => hFiLtBv _
  · have hFiLt : fi.toNat < 3 := by omega
    apply wp_join_group (ts := [i64]) (P := fun (uqPtr, ()) mU =>
      mU = ml ∧ ∃ uq : VkAlgRatModel, VkAlgRatInArena stL uq ∧
        VkAlgHide ((fi.toNat = 0 →
            vkAlgRatToReal (uq.toRat stL.limbs) = (u0R + u1R) / (2 : CReal)) ∧
          (fi.toNat = 1 → vkAlgRatToReal (uq.toRat stL.limbs) = u0R) ∧
          (fi.toNat = 2 → vkAlgRatToReal (uq.toRat stL.limbs) = u1R)) ∧
        ((uq = umid ∧ uqPtr = ratsPtr + 640#64) ∨
         (uq = u0 ∧ uqPtr = segPtr + 32#64) ∨
         (uq = u1 ∧ uqPtr = segPtr + 96#64)))
    · rintro _Ju ⟨uqPtr, ⟨⟩⟩ mU ⟨rfl, uq, hUqInL, hUqR, hUqCase⟩
      fsteps_straight
      apply vk_fib_evalU_call (certOutPtr := certOutPtr) (oldCert := oldCert)
        hEvalU hFsfIn hWf hWfL hExtL hUqInL hFsfRoR hSegRoR.2.1 hSegRoR.2.2 hUqCase hmLHide.val
      intro rcE stE mE hRcE hWfE hExtLE hEErr hEOk
      have hExt0E := vkAlgArenaExtends_trans hExtL hExtLE
      fguard => hNeE hEqE
      · fsteps_straight
        exact hQ rcE oldCert stE mE hRcE hWfE hExt0E (Or.inl rfl)
          (vk_fib_close_loop hRm (hEErr hNeE))
      obtain ⟨pfCs, hPfEqE, hmE⟩ := hEOk hEqE
      obtain ⟨hLinAInE, hVLinAE⟩ := vkAlgNumInArena_extends hWf hWfE hExt0E hLinAIn
      obtain ⟨hLinBInE, hVLinBE⟩ := vkAlgNumInArena_extends hWf hWfE hExt0E hLinBIn
      obtain ⟨hLinCInE, hVLinCE⟩ := vkAlgNumInArena_extends hWf hWfE hExt0E hLinCIn
      obtain ⟨hUqInE, _⟩ := vkAlgRatInArena_extends hWfL hWfE hExtLE hUqInL
      have hmE_L := vk_prefix12_to_limbs (fperm% hmE : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) mE)
      have hmE_V := vkAlgRatSlot_split (fperm% hmE_L : (VkAlgRatSlot (ratsPtr + 704#64) ⋆ _) mE)
      fsteps_straight; rw [hI12]
      apply vk_call_bi_mul_ret_chk hMul hLinAInE hUqInE.1; · exact fperm% hmE_V
      · intro mF hmF; exact ⟨(vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).1,
          (vk_fib_uq_ro hSegRoR.2.1 hSegRoR.2.2 hUqCase (fperm% hmF)).1⟩
      · intro stA mA hWfA hExtEA hmA
        exact hQ 5#64 oldCert stA mA vkAlg_statusOk_5 hWfA (vkAlgArenaExtends_trans hExt0E hExtEA)
          (Or.inl rfl) (vk_fib_mid_err hRm (fperm% hmA))
      intro stA ta mA hWfA hExtEA hInTa hValTa hmA
      have hExt0A := vkAlgArenaExtends_trans hExt0E hExtEA
      obtain ⟨hLinCInA, _⟩ := vkAlgNumInArena_extends hWfE hWfA hExtEA hLinCInE
      obtain ⟨hUqInA, _⟩ := vkAlgRatInArena_extends hWfE hWfA hExtEA hUqInE
      fsteps_straight; rw [hI13]
      apply vk_call_bi_mul_ret_chk hMul hLinCInA hUqInA.2.1; · exact fperm% hmA
      · intro mF hmF; exact ⟨(vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.2,
          (vk_fib_uq_ro hSegRoR.2.1 hSegRoR.2.2 hUqCase (fperm% hmF)).2⟩
      · intro stB mB hWfB hExtAB hmB
        exact hQ 5#64 oldCert stB mB vkAlg_statusOk_5 hWfB (vkAlgArenaExtends_trans hExt0A hExtAB)
          (Or.inl rfl) (vk_fib_mid_err hRm (fperm% (vkAlgNumAt_to_slot_sep
            (fperm% hmB : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mB))))
      intro stB tb mB hWfB hExtAB hInTb hValTb hmB
      have hExt0B := vkAlgArenaExtends_trans hExt0A hExtAB
      obtain ⟨hInTaB, hVTaB⟩ := vkAlgNumInArena_extends hWfA hWfB hExtAB hInTa
      fsteps_straight; rw [hI12, hI13]
      apply vk_cc_call_bi_add_ret_chk hAdd hInTaB hInTb; · exact fperm% hmB
      · intro mF hmF
        exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mF),
          vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mF)⟩
      · intro stC mC hWfC hExtBC hmC
        have sA := vkAlgNumAt_to_slot_sep (fperm% hmC : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mC)
        have sB := vkAlgNumAt_to_slot_sep (fperm% sA : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mC)
        exact hQ 5#64 oldCert stC mC vkAlg_statusOk_5 hWfC (vkAlgArenaExtends_trans hExt0B hExtBC)
          (Or.inl rfl) (vk_fib_mid_err hRm (fperm% sB))
      intro stC vcN mC hWfC hExtBC hInVcN hValVcN hmC
      have hExt0C := vkAlgArenaExtends_trans hExt0B hExtBC
      have sA := vkAlgNumAt_to_slot_sep (fperm% hmC : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mC)
      have sB := vkAlgNumAt_to_slot_sep (fperm% sA : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mC)
      obtain ⟨hLinBInC, _⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hLinBIn
      have hExtEC := vkAlgArenaExtends_trans hExtEA (vkAlgArenaExtends_trans hExtAB hExtBC)
      obtain ⟨hUqInC, _⟩ := vkAlgRatInArena_extends hWfE hWfC hExtEC hUqInE
      fsteps_straight
      apply vk_call_bi_mul_ret_chk hMul hLinBInC hUqInC.2.1; · exact fperm% sB
      · intro mF hmF; exact ⟨(vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.1,
          (vk_fib_uq_ro hSegRoR.2.1 hSegRoR.2.2 hUqCase (fperm% hmF)).2⟩
      · intro stD mD hWfD hExtCD hmD
        exact hQ 5#64 oldCert stD mD vkAlg_statusOk_5 hWfD (vkAlgArenaExtends_trans hExt0C hExtCD)
          (Or.inl rfl) (vk_fib_mid_err hRm (fperm% (vkAlgNumAt_to_slot_sep
            (fperm% hmD : (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆ _) mD))))
      intro stD vcD mD hWfD hExtCD hInVcD hValVcD hmD
      have hExt0D := vkAlgArenaExtends_trans hExt0C hExtCD
      have hExtED := vkAlgArenaExtends_trans hExtEC hExtCD
      obtain ⟨hInVcND, hVVcND⟩ := vkAlgNumInArena_extends hWfC hWfD hExtCD hInVcN
      obtain ⟨hLinBInD, hVLinBD⟩ := vkAlgNumInArena_extends hWfC hWfD hExtCD hLinBInC
      obtain ⟨hUqInD, _⟩ := vkAlgRatInArena_extends hWfC hWfD hExtCD hUqInC
      have hValVcD' : vkAlgNumVal stD.limbs vcD =
          vkAlgNumVal stD.limbs lin.b * vkAlgNumVal stD.limbs uq.den := by
        rw [hValVcD, hVLinBD, (vkAlgNumInArena_extends hWfC hWfD hExtCD hUqInC.2.1).2]
      have hVcVals : VkAlgHide (vkAlgNumVal stD.limbs vcN =
          vkAlgNumVal st.limbs lin.a * vkAlgNumVal stL.limbs uq.num +
            vkAlgNumVal st.limbs lin.c * vkAlgNumVal stL.limbs uq.den ∧
          vkAlgNumVal stD.limbs vcD =
            vkAlgNumVal st.limbs lin.b * vkAlgNumVal stL.limbs uq.den) := ⟨⟨by
        rw [hVVcND, hValVcN, hVTaB, hValTa, hValTb, hVLinAE,
          (vkAlgNumInArena_extends hWf hWfA hExt0A hLinCIn).2,
          (vkAlgNumInArena_extends hWfL hWfE hExtLE hUqInL.1).2,
          (vkAlgNumInArena_extends hWfL hWfA (vkAlgArenaExtends_trans hExtLE hExtEA)
            hUqInL.2.1).2], by
        rw [hValVcD', (vkAlgNumInArena_extends hWf hWfD hExt0D hLinBIn).2,
          (vkAlgNumInArena_extends hWfL hWfD (vkAlgArenaExtends_trans hExtLE hExtED)
            hUqInL.2.1).2]⟩⟩
      have hmD16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hmD)))
      have hmDPf := vkAlgPoly1BufAt_extends hWfE hWfD hExtED
        (fperm% hmD16 :
          (VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stE pfCs ⋆ _) mD)
      have hPfEqD : VkAlgHide (0 < lu → 0 < lv → pfCs.map (vkAlgNumVal stD.limbs) =
          vkAlgPoly1Norm (vkAlgPoly2EvalURat fsfP (lu - 1)
            (vkAlgNumVal stL.limbs uq.num) (vkAlgNumVal stL.limbs uq.den))) := ⟨fun hlu hlv => by
        obtain ⟨_, _, hPfInE, _, _, _⟩ := vk_poly1BufAt_open
          (fperm% hmD16 : (VkAlgPoly1BufAt (polysPtr + 736#64) _ 33 stE pfCs ⋆ _) mD)
        rw [vkAlgNumVal_map_extends hWfE hWfD hExtED hPfInE]; exact hPfEqE hlu hlv⟩
      have hmDHide : VkAlgHide _ := ⟨hmDPf⟩; clear hmD hmD16 hmDPf
      fsteps_straight
      apply wp_join_group (ts := []) (P := fun () mV =>
        ∃ vcut : VkAlgRatModel, VkAlgRatInArena stD vcut ∧
          VkAlgHide (vkAlgRatToReal (vcut.toRat stD.limbs) =
            -(aR * vkAlgRatToReal (uq.toRat stL.limbs) + cR) / bR) ∧
          VkCcFibVcutHeap arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr oldCert
            stD pfCs umid vcut mR mV)
      · rintro _Jv ⟨⟩ mV ⟨vcut, hVcInD, hVcReal, hmV⟩
        have hmVHide : VkAlgHide _ := ⟨hmV⟩; clear hmV; fsteps_straight
        apply wp_join_group (ts := [i64]) (P := fun (modeBv, ()) mM => mM = mV ∧
          VkAlgHide ((lin.b.neg = 0 → fi.toNat = 0 → modeBv.toNat = 0) ∧
            (lin.b.neg = 0 → fi.toNat ≠ 0 → modeBv.toNat = 1) ∧
            (lin.b.neg = 1 → fi.toNat = 0 → modeBv.toNat = 2) ∧
            (lin.b.neg = 1 → fi.toNat ≠ 0 → modeBv.toNat = 3)))
        · rintro _Jm ⟨modeBv, ⟨⟩⟩ mM ⟨rfl, hMode⟩
          fsteps_straight; rename_i sidePtr bsS _ hLenS mS0 hmS0 doneS hdoneS
          obtain ⟨okS0, hmS⟩ := vk_stack8_enter0 hLenS hmVHide.val hmS0
          apply vkAlg_wp_store64_imm okS0; fsteps_straight
          apply vk_cc_fib_side_call hSide hVcInD hScrRoR (fperm% hmS)
          intro rcS okV stS mS hRcS hWfS hExtDS hSErr hSOk
          have hExt0S := vkAlgArenaExtends_trans hExt0D hExtDS
          fguard => hNeS hEqS
          · fsteps_straight
            exact vk_stack8_exit (fperm% (hSErr hNeS) : (cell64 sidePtr 0#64 ⋆ _) mS) fun m' hm' =>
              hQ rcS oldCert stS m' hRcS hWfS hExt0S (Or.inl rfl)
                (vk_fib_close_loop hRm (fperm% hm'))
          obtain ⟨hOkLe, hSideIff, hmS'⟩ := hSOk hEqS
          have hLdSide := loadVal_cell64
            (fperm% hmS' : (cell64 sidePtr (BitVec.ofNat 64 okV) ⋆ _) mS)
          fsteps_straight; apply vkAlg_wp_load64 hLdSide; fguard => _ hOkNe0
          · fsteps_straight
            exact vk_stack8_exit (fperm% hmS' : (cell64 sidePtr (BitVec.ofNat 64 okV) ⋆ _) mS)
              fun m' hm' => hQ 1#64 oldCert stS m' vkAlg_statusOk_1 hWfS hExt0S (Or.inl rfl)
                (vk_fib_close_loop hRm (fperm% hm'))
          · have hOk1 : okV = 1 := by have := vkAlg_bv64_ne0_pos hOkNe0; omega
            have hGoalNext : VkAlgHide (VkCcFibGoal fsfP lu lv u0R u1R aR bR cR (fi.toNat + 1)) :=
              ⟨vk_cc_fib_goal_step hGoalL.val hFiLt (vkAlgGridToPoly2_length ..)
                (vk_cc_fib_grid_rowLen st.limbs lu lv su gridF) (vkReal_rat_valid hUqInL) hUqR.val
                ⟨fun h0 => (vkAlgNumVal_gt_zero_iff hLinBIn.2).mpr ⟨hLinBPos, h0⟩,
                 fun h1 => (vkAlgNumVal_lt_zero_iff hLinBIn.2).mpr ⟨hLinBPos, h1⟩,
                 by have := hLinBIn.2.2.2.1; omega⟩
                hMode.val hVcReal.val hPfEqD.val (fun hne => (hSideIff hne).mp hOk1)⟩
            fsteps_straight
            exact vk_stack8_exit (fperm% hmS' : (cell64 sidePtr (BitVec.ofNat 64 okV) ⋆ _) mS)
              fun m' hm' => by
              have hExt5S := vkAlgArenaExtends_trans hExt5L
                (vkAlgArenaExtends_trans hExtLE (vkAlgArenaExtends_trans hExtED hExtDS))
              have hFi1 : (fi + 1#64).toNat = fi.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
              fsteps_straight
              exact ih (rcS, fi + 1#64, ()) m' (by change 3 - (fi + 1#64).toNat < _; omega)
                ⟨by change (fi + 1#64).toNat ≤ 3; omega, stS, hWfS, hExt5S,
                 ⟨by rw [hFi1]; exact hGoalNext.val⟩, fperm% hm'⟩
        intro Jm hJm; fguard => hB0Bv hBNe0Bv
        · have hB0 := vkAlg_bv64_eq0_nat hLinRoP.2.1.2.2.1 hB0Bv
          apply wp_join_group (ts := [i64]) (P := fun (v1, ()) m1 => m1 = mV ∧
            VkAlgHide ((fi.toNat = 0 → v1.toNat = 0) ∧ (fi.toNat ≠ 0 → v1.toNat = 1)))
          · rintro _J1 ⟨v1, ⟨⟩⟩ m1 ⟨rfl, hv1⟩; fsteps_straight
            exact hJm (v1, ()) m1 ⟨rfl, ⟨fun _ => hv1.val.1, fun _ => hv1.val.2,
              fun h => by omega, fun h => by omega⟩⟩
          intro J1 hJ1; fguard => hF0 hFNe0
          · fsteps_straight; exact hJ1 (0#64, ()) mV
              ⟨rfl, ⟨fun _ => rfl, fun hn => absurd (congrArg BitVec.toNat hF0) hn⟩⟩
          · fsteps_straight; exact hJ1 (1#64, ()) mV
              ⟨rfl, ⟨fun h0 => absurd (BitVec.eq_of_toNat_eq (by exact h0)) hFNe0, fun _ => rfl⟩⟩
        · have hB1 : lin.b.neg = 1 := by
            have := vkAlg_bv64_ne0_pos hBNe0Bv; have := hLinBIn.2.2.2.1; omega
          apply wp_join_group (ts := [i64]) (P := fun (v2, ()) m1 => m1 = mV ∧
            VkAlgHide ((fi.toNat = 0 → v2.toNat = 2) ∧ (fi.toNat ≠ 0 → v2.toNat = 3)))
          · rintro _J2 ⟨v2, ⟨⟩⟩ m1 ⟨rfl, hv2⟩; fsteps_straight
            exact hJm (v2, ()) m1 ⟨rfl, ⟨fun h => by omega, fun h => by omega,
              fun _ => hv2.val.1, fun _ => hv2.val.2⟩⟩
          intro J2 hJ2; fguard => hF0 hFNe0
          · fsteps_straight; exact hJ2 (2#64, ()) mV
              ⟨rfl, ⟨fun _ => rfl, fun hn => absurd (congrArg BitVec.toNat hF0) hn⟩⟩
          · fsteps_straight; exact hJ2 (3#64, ()) mV
              ⟨rfl, ⟨fun h0 => absurd (BitVec.eq_of_toNat_eq (by exact h0)) hFNe0, fun _ => rfl⟩⟩
      intro Jv hJv; have hBNe0 := vk_cc_fib_b_ne0 hLinBIn.2 hLinBPos; fguard => hBNeg1 hBNegNe1
      · have hB1 := vkAlg_bv64_eq1_nat hLinRoP.2.1.2.2.1 hBNeg1
        have hVcDPos := vk_fib_neg_mul_pos hLinBInD.2 hUqInD.2.1.2 hInVcD.2
          hLinBPos hB1 hUqInD.2.2.1 hUqInD.2.2.2 hValVcD'
        have hVcDNeg1 := vk_cc_fib_vcd_neg1 hLinBIn.2 hLinBPos hB1 (vkReal_rat_valid hUqInL)
          hInVcD.2 hVcVals.val.2
        obtain ⟨okD, hmD'⟩ := vk_numAt_store_neg (newNeg := 0) (by decide)
          (fperm% hmDHide.val : (VkAlgNumAt (ratsPtr + 704#64 + 32#64) vcD ⋆ _) mD)
        fsteps_straight; apply vkAlg_wp_store64_imm_add okD; fsteps_straight
        exact hJv () _ ⟨⟨vcN, { vcD with neg := 0 }⟩,
          ⟨hInVcND, vk_numInArena_set_neg0 hInVcD, hVcDPos, rfl⟩,
          ⟨vk_cc_vcut_real (vkReal_rat_valid hUqInL) hBNe0 (Or.inl (by
            unfold VkAlgRatModel.toRat; rw [hVcVals.val.1,
              vk_cc_numVal_neg0_of_neg1 _ _ hVcDNeg1, hVcVals.val.2]))⟩,
          fperm% (vk_ratAt_join (fperm% hmD' : (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆
            VkAlgNumAt (ratsPtr + 704#64 + 32#64) { vcD with neg := 0 } ⋆ _) _))⟩
      · have hB0 := vkAlg_bv64_ne1_zero_of_le1 hLinBInD.2.2.2.1 hBNegNe1
        obtain ⟨hVcDPos, hVcDNeg⟩ := vk_fib_pos_mul_pos hLinBInD.2 hUqInD.2.1.2 hInVcD.2
          hLinBPos hB0 hUqInD.2.2.1 hUqInD.2.2.2 hValVcD'
        have hVcNRo := vkAlgNumAt_to_ro
          (fperm% hmDHide.val : (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆ _) mD)
        apply wp_join_group (ts := []) (P := fun () mV =>
          ∃ vcut : VkAlgRatModel, VkAlgRatInArena stD vcut ∧
            VkAlgHide (vkAlgRatToReal (vcut.toRat stD.limbs) =
              -(aR * vkAlgRatToReal (uq.toRat stL.limbs) + cR) / bR) ∧
            VkCcFibVcutHeap arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr oldCert
              stD pfCs umid vcut mR mV)
        · rintro _Ji ⟨⟩ mI hI; exact hJv () mI hI
        intro Ji hJi; fsteps_straight; apply vkAlg_wp_load64 hVcNRo.2.2.2.2.2.1
        fguard => hPosN hZeroN
        · have hVcNPos : 0 < vcN.len := by have := vkAlg_bv64_ofNat_toNat hVcNRo.2.1; omega
          obtain ⟨hXor, hNegLe⟩ := vk_fib_xor1_eq hInVcND.2.2.2.1
          obtain ⟨okN, hmN'⟩ := vk_numAt_store_neg (newNeg := 1 - vcN.neg) (by omega)
            (fperm% hmDHide.val : (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆ _) mD)
          fsteps_straight; apply vkAlg_wp_load64 hVcNRo.2.2.2.2.2.2.1; fsteps_straight
          rw [hXor]; apply vkAlg_wp_store64 okN; fsteps_straight
          exact hJi () _ ⟨⟨{ vcN with neg := 1 - vcN.neg }, vcD⟩,
            ⟨vk_numInArena_set_neg hInVcND hVcNPos hNegLe, hInVcD, hVcDPos, hVcDNeg⟩,
            ⟨vk_cc_vcut_real (vkReal_rat_valid hUqInL) hBNe0 (Or.inr (by
              unfold VkAlgRatModel.toRat; rw [(vk_cc_numVal_flip_neg _ _ hInVcND.2).1 hVcNPos,
                hVcVals.val.1, hVcVals.val.2]))⟩,
            fperm% (vk_ratAt_join (fperm% hmN' :
              (VkAlgNumAt (ratsPtr + 704#64) { vcN with neg := 1 - vcN.neg } ⋆
               VkAlgNumAt (ratsPtr + 704#64 + 32#64) vcD ⋆ _) _))⟩
        · have hVcN0 : vcN.len = 0 := by
            have := vkAlg_bv64_ofNat_toNat hVcNRo.2.1
            have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
          have h0 := (vk_cc_numVal_flip_neg _ _ hInVcND.2).2 hVcN0
          fsteps_straight
          exact hJi () mD ⟨⟨vcN, vcD⟩, ⟨hInVcND, hInVcD, hVcDPos, hVcDNeg⟩,
            ⟨vk_cc_vcut_real (vkReal_rat_valid hUqInL) hBNe0 (Or.inr (by
              unfold VkAlgRatModel.toRat; rw [hVcVals.val.2]; congr 1
              rw [h0, ← hVcVals.val.1, h0]; rfl))⟩,
            fperm% (vk_ratAt_join (fperm% hmDHide.val :
              (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆
               VkAlgNumAt (ratsPtr + 704#64 + 32#64) vcD ⋆ _) mD))⟩
    intro Ju hJu; fguard => hFi0 hFiNe0
    · fsteps_straight; exact hJu (ratsPtr + 640#64, ()) ml ⟨rfl, umid, hUmidInL, ⟨fun _ => by
        rw [vkReal_rat_extends hWf5 hWfL hExt5L hUmidIn5]; exact hUmidReal.val,
        fun h1 => by rw [hFi0] at h1; simp at h1,
        fun h2 => by rw [hFi0] at h2; simp at h2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · apply wp_join_group (ts := [i64]) (P := fun (uqPtr, ()) mU =>
        mU = ml ∧ ∃ uq : VkAlgRatModel, VkAlgRatInArena stL uq ∧
          VkAlgHide ((fi.toNat = 1 → vkAlgRatToReal (uq.toRat stL.limbs) = u0R) ∧
            (fi.toNat = 2 → vkAlgRatToReal (uq.toRat stL.limbs) = u1R)) ∧
          ((uq = u0 ∧ uqPtr = segPtr + 32#64) ∨ (uq = u1 ∧ uqPtr = segPtr + 96#64)))
      · rintro _J1 ⟨uqPtr, ⟨⟩⟩ mU ⟨rfl, uq, hIn, hR12, hC⟩; fsteps_straight
        exact hJu (uqPtr, ()) mU ⟨rfl, uq, hIn,
          ⟨fun h0 => absurd (BitVec.eq_of_toNat_eq (by exact h0)) hFiNe0,
           hR12.val.1, hR12.val.2⟩, Or.inr hC⟩
      intro J1 hJ1; fguard => hFi1 hFiNe1
      · obtain ⟨hU0L, _⟩ := vkAlgRatInArena_extends hWf hWfL hExtL hU0In; fsteps_straight
        exact hJ1 (segPtr + 32#64, ()) ml ⟨rfl, u0, hU0L,
          ⟨fun _ => by rw [vkReal_rat_extends hWf hWfL hExtL hU0In],
           fun h2 => by rw [hFi1] at h2; simp at h2⟩, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨hU1L, _⟩ := vkAlgRatInArena_extends hWf hWfL hExtL hU1In; fsteps_straight
        exact hJ1 (segPtr + 96#64, ()) ml ⟨rfl, u1, hU1L,
          ⟨fun h1 => absurd (BitVec.eq_of_toNat_eq (by exact h1)) hFiNe1,
           fun _ => by rw [vkReal_rat_extends hWf hWfL hExtL hU1In]⟩, Or.inr ⟨rfl, rfl⟩⟩
  · have hFi3 : fi.toNat = 3 := by have : (3#64 : BitVec 64).toNat = 3 := rfl; omega
    obtain ⟨okC, hmC⟩ := store_cell64 1#64 (fperm% hmLHide.val : (cell64 certOutPtr oldCert ⋆ _) ml)
    fsteps_straight; apply vkAlg_wp_store64_imm okC; fsteps_straight
    exact hQ 1#64 1#64 stL _ vkAlg_statusOk_1 hWfL hExtL
      (Or.inr ⟨rfl, rfl, hGoalL.val.1 (by omega), hGoalL.val.2.1 (by omega),
        hGoalL.val.2.2 (by omega)⟩) (vk_fib_close_loop hRm (fperm% hmC))

#assert_std3 brep_vkalg_cert_curve_fibers_wp

end LeanQbe.T.Examples.BRep.Proofs
