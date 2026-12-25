module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DWitnessMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Autonomous 3D Collins CAD Pipeline Total Correctness (`VKernelCad3DAutonomousMath`)

Unconditional total-correctness proofs for the self-contained autonomous 3D Collins CAD
pipeline (`vkCad3dBuildComplexAuto` / `vkCad3dBuildAutonomous`), built directly on
`VKernelCad3DAutonomousCoreMath`:
1. `vkCad3d_autonomous_pipeline_total_and_sound`: for ANY valid planar CSG solid pair
   `VkCad3dAutoPlanarPairValid solA solB` and ANY Boolean op `op ≤ 2`, with ZERO
   caller-supplied `fibers`, `zStacks`, `VkCad3dFiberGeomWitness`, or `VkCad3dDelineable`
   hypotheses, the autonomous pipeline SUCCEEDS (`= some res`) and produces a regularized
   3D solid equal (`SetEq3`) to `RegOp op (vkabSolidSet3 solA) (vkabSolidSet3 solB)` with
   exact 2-chain flux conservation across all separating sheets.
2. `vkCad3d_autonomous_box_diff_valid`: concrete non-vacuity proof for `[0,4]^3 \ [1,3]^3`.
3. `vkCad3d_autonomous_curved_spheres_succeeds`: concrete curved quadric autonomous CAD
   witness for concentric spheres `Sphere(5)` vs `Sphere(3)` across `UNION`, `INTER`, `DIFF`.

All proofs are zero-Mathlib (`<= std3`, `0 sorry`), `100% #assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `CReal` Ordered-Field Plumbing -/

private noncomputable def vkAutoPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkAutoPowNC x n

private noncomputable def vkAutoZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkAutoPowNC x n
  | .negSucc n => (vkAutoPowNC x (n + 1))⁻¹

private theorem vca_lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · intro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (CReal.le_antisymm hle hba)⟩
  · intro ⟨hle, hnba⟩; exact ⟨hle, fun heq => hnba (heq ▸ CReal.le_refl a)⟩

public theorem vca_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

public theorem vca_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vca_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vca_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vca_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vca_zpow_neg (a : CReal) (n : Int) :
    vkAutoZPowNC a (-n) = (vkAutoZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vca_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vca_inv_inv (vkAutoPowNC a (j + 1))).symm

public theorem vca_mul_lt_left {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left hab.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact hab.2 (CReal.sub_eq_zero_iff.mp hba0).symm

public theorem vca_mul_lt_right {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vca_mul_lt_left hab hc

private noncomputable local instance : Pow CReal Nat := ⟨vkAutoPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkAutoZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkAutoPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkAutoPowNC a n)
  zpow_neg := vca_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vca_lt_iff _ _

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vca_zero_lt_one
  mul_lt_mul_of_pos_left := vca_mul_lt_left
  mul_lt_mul_of_pos_right := vca_mul_lt_right

/-! ## 1. Reusable Planar Helpers (Nonzero, Witness, Base Regions, Lift, Bounds) -/

private theorem vca_axis_plane_no_zero (s : VkabSurfModel) (hAx : VkCad3dAxisPlane s) (p : Pt3)
    (hnx : s.wx ≠ 0 → p.1 ≠ CReal.ofRat (s.cx : Rat))
    (hny : s.wy ≠ 0 → p.2.1 ≠ CReal.ofRat (s.cy : Rat))
    (hnz : s.wz ≠ 0 → p.2.2 ≠ CReal.ofRat (s.cz : Rat)) :
    vkabSurfEvalReal s p ≠ (0 : CReal) := by
  unfold vkabSurfEvalReal; simp only [hAx.2.1, ↓reduceIte]
  have h0R : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  rcases hAx.2.2.2.2.2.2.2.2.2 with ⟨hwy, hwz, hwx⟩ | ⟨hwx, hwz, hwy⟩ | ⟨hwx, hwy, hwz⟩
  · simp only [hwy, hwz, h0R, CReal.mul_zero, CReal.add_zero]; intro h0
    have hwR : CReal.ofRat (s.wx : Rat) ≠ (0 : CReal) := fun h =>
      hwx (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h))
    exact hnx hwx (CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp h0).resolve_right hwR))
  · simp only [hwx, hwz, h0R, CReal.mul_zero, CReal.zero_add, CReal.add_zero]; intro h0
    have hwR : CReal.ofRat (s.wy : Rat) ≠ (0 : CReal) := fun h =>
      hwy (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h))
    exact hny hwy (CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp h0).resolve_right hwR))
  · simp only [hwx, hwy, h0R, CReal.mul_zero, CReal.zero_add, CReal.add_zero]; intro h0
    have hwR : CReal.ofRat (s.wz : Rat) ≠ (0 : CReal) := fun h =>
      hwz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h))
    exact hnz hwz (CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp h0).resolve_right hwR))

private theorem vca_csg_nonzero_of_surfs_nonzero {sol : VkabSolidDescModel}
    (hValS : VkCad3dSolidDescValid sol)
    (hNoSl : ∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0)
    {pt : VkCad3dRatPt3Model} (hPt : vkCad3dRatPt3Valid pt)
    (hAllNz : ∀ s ∈ sol.surfs, vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) ≠ (0 : CReal)) :
    vkCad3dClassifyCsgQ sol pt ≠ 0 := by
  have hEval : ∀ (nodes : List VkabCsgNodeModel) (acc : List Int),
      (∀ i (hi : i < acc.length), acc[i]'hi ≠ 0) →
      (∀ nd ∈ nodes, nd.op = vkabCsgLeaf → nd.leftIdx < sol.surfs.length ∧ nd.hasSlab = 0) →
      ∀ i (hi : i < (vkCad3dEvalCsgAuxQ sol.surfs pt nodes acc).length),
        (vkCad3dEvalCsgAuxQ sol.surfs pt nodes acc)[i]'hi ≠ 0 := by
    intro nodes; induction nodes with
    | nil => intro acc hAcc _ i hi; exact hAcc i hi
    | cons nd rest ih =>
      intro acc hAcc hNds; unfold vkCad3dEvalCsgAuxQ
      refine ih (acc ++ [vkCad3dEvalCsgNodeStepQ sol.surfs pt acc nd]) ?_
        (fun x hx => hNds x (List.mem_cons_of_mem nd hx))
      intro i hi
      by_cases hlt : i < acc.length
      · rw [List.getElem_append_left hlt]; exact hAcc i hlt
      · have hie : i = acc.length := by simp at hi; omega
        subst hie
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        unfold vkCad3dEvalCsgNodeStepQ
        by_cases hopL : nd.op = vkabCsgLeaf
        · have hnd := hNds nd (List.mem_cons_self ..) hopL
          simp only [hopL, ↓reduceIte, hnd.2]
          have hgetS : sol.surfs.getD nd.leftIdx default = sol.surfs[nd.leftIdx]'hnd.1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnd.1]; rfl
          rw [hgetS]
          have hSnd := (vkCad3d_surf_eval_sign_q_exact_set3 (s := sol.surfs[nd.leftIdx]'hnd.1)
            (pt := pt) hPt.1).2.1
          have hRawNz : vkCad3dSurfEvalRawQ (sol.surfs[nd.leftIdx]'hnd.1)
              pt.xQ pt.yQ pt.zQ pt.q ≠ 0 :=
            fun h0 => hAllNz _ (List.getElem_mem hnd.1) (hSnd.mp h0)
          have hSgnNz : vkCad3dIntSign (vkCad3dSurfEvalRawQ (sol.surfs[nd.leftIdx]'hnd.1)
              pt.xQ pt.yQ pt.zQ pt.q) ≠ 0 := by
            unfold vkCad3dIntSign
            by_cases hlt : vkCad3dSurfEvalRawQ (sol.surfs[nd.leftIdx]'hnd.1) pt.xQ pt.yQ pt.zQ pt.q
              < 0
            · simp [hlt]
            · by_cases hgt :
                0 < vkCad3dSurfEvalRawQ (sol.surfs[nd.leftIdx]'hnd.1) pt.xQ pt.yQ pt.zQ pt.q
              · simp [hlt, hgt]
              · omega
          unfold vkCad3dSurfEvalSignQ
          by_cases hin : nd.rightIdx = 0 <;> simp [hin] <;> omega
        · simp only [hopL, ↓reduceIte]
          have hGetNz : ∀ idx, acc.getD idx 1 ≠ 0 := fun idx => by
            by_cases hi' : idx < acc.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact hAcc idx hi'
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
          split
          · have := hGetNz nd.leftIdx; have := hGetNz nd.rightIdx; split <;> omega
          · split
            · have := hGetNz nd.leftIdx; have := hGetNz nd.rightIdx; split <;> omega
            · split
              · have := hGetNz nd.leftIdx; have := hGetNz nd.rightIdx; split <;> omega
              · have := hGetNz nd.leftIdx; omega
  have hLenAux : ∀ (nodes : List VkabCsgNodeModel) (acc : List Int),
      (vkCad3dEvalCsgAuxQ sol.surfs pt nodes acc).length = acc.length + nodes.length := by
    intro nodes; induction nodes with
    | nil => intro acc; simp [vkCad3dEvalCsgAuxQ]
    | cons nd rest ih => intro acc; unfold vkCad3dEvalCsgAuxQ; rw [ih]; simp; omega
  unfold vkCad3dClassifyCsgQ
  have hPos : sol.nodes.length - 1 < (vkCad3dEvalCsgAuxQ sol.surfs pt sol.nodes []).length := by
    rw [hLenAux]; simp; have := hValS.2.2.1; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPos]
  refine hEval sol.nodes [] (fun _ hi => by simp at hi) (fun nd hnd hopL => ?_) _ hPos
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hnd
  have hnv := (hValS.2.2.2.2 idx hidx).1
  unfold VkCad3dCsgNodeValid at hnv; simp only [hopL, ↓reduceIte] at hnv
  exact ⟨hnv.1, hNoSl _ (List.getElem_mem hidx) hopL⟩

private theorem vca_base2d_lengths (fs : List VkCad3dFiber2DInModel) (fi bs : Nat) :
    (vkCad3dBuildBase2DAux fs fi bs).1.length = (vkCad3dBuildBase2DAux fs fi bs).2.length := by
  induction fs generalizing fi bs with
  | nil => rfl
  | cons a r ih => simp [vkCad3dBuildBase2DAux, ih]

public theorem vca_buildBase2D_len_eq (fs : List VkCad3dFiber2DInModel) :
    (vkCad3dBuildBase2D fs).1.length = (vkCad3dBuildBase2D fs).2.length :=
  vca_base2d_lengths fs 0 0

public theorem vca_lift_stack_len (solA solB : VkabSolidDescModel)
    (sm : VkCad3dBaseSample2DModel) (rs : List VkCad3dZRootModel) (b cur : Nat) :
    ∀ (rm k : Nat) (out : List AtotalCadCell3Model),
      vkCad3dLiftOneStackAux solA solB sm rs b cur k rm = some out → out.length = rm
  | 0, _, _, ho => by simp [vkCad3dLiftOneStackAux] at ho; subst ho; rfl
  | m + 1, k, out, ho => by
    unfold vkCad3dLiftOneStackAux at ho
    cases hc : vkCad3dLiftOneCell solA solB sm rs b cur k with
    | none => rw [hc] at ho; cases ho
    | some c =>
      rw [hc] at ho
      cases hr : vkCad3dLiftOneStackAux solA solB sm rs b cur (k + 1) m with
      | none => rw [hr] at ho; cases ho
      | some tl =>
        rw [hr] at ho; simp only [Option.some.injEq] at ho; subst ho
        simp [vca_lift_stack_len solA solB sm rs b cur m (k + 1) tl hr]

private noncomputable def vcaPlanarWitnessCore {solA solB : VkabSolidDescModel}
    (xInts yInts : List Int) (zRoots : List VkCad3dZRootModel)
    (fibers : List VkCad3dFiber2DInModel) (zStacks : List VkCad3dZStackInModel)
    (hFLen : fibers.length = 2 * xInts.length + 1)
    (hXInc : ∀ i j (hi : i < xInts.length) (hj : j < xInts.length), i < j →
      xInts[i]'hi < xInts[j]'hj)
    (hYEq : ∀ f (hf : f < fibers.length), (fibers[f]'hf).yVals = if f % 2 = 1 then [] else yInts)
    (hYInc : ∀ i j (hi : i < yInts.length) (hj : j < yInts.length), i < j →
      yInts[i]'hi < yInts[j]'hj)
    (hZAt : ∀ b (hb : b < zStacks.length),
      (zStacks[b]'hb).roots =
        if ((vkCad3dBuildBase2D fibers).2.getD b default).dim2 < 2 then [] else zRoots)
    (hZInc : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length),
      i < j → (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal) :
    VkCad3dFiberGeomWitness solA solB fibers zStacks :=
  let samps := (vkCad3dBuildBase2D fibers).2
  let xEvR : List CReal := xInts.map fun (v : Int) => CReal.ofRat (v : Rat)
  let ySecR : Nat → List (CReal → CReal) := fun f =>
    if f % 2 = 1 then [] else yInts.map fun (v : Int) (_ : CReal) => CReal.ofRat (v : Rat)
  let zSecR : Nat → List (CReal × CReal → CReal) := fun b =>
    if (samps.getD b default).dim2 < 2 then []
    else zRoots.map fun (r : VkCad3dZRootModel) (_ : CReal × CReal) => CReal.ofRat (r.zVal : Rat)
  { xEv := xEvR
    ySec := ySecR
    zSec := zSecR
    hxLen := by rw [List.length_map]; exact hFLen
    hxInc := fun i j hi hj hij => by
      simp only [xEvR, List.getElem_map]
      exact (vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
        (hXInc i j (by simpa [xEvR] using hi) (by simpa [xEvR] using hj) hij))
    hyLen := fun f hf => by
      dsimp only [ySecR]; rw [hYEq f hf]
      by_cases ho : f % 2 = 1
      · simp only [ho, ↓reduceIte]
        rfl
      · simp only [ho, ↓reduceIte, List.length_map]
    hyCont := fun f j _ hfe hj x _ ε hε =>
      ⟨(1 : CReal), vca_zero_lt_one, fun x' _ _ => by
        have hne1 : f % 2 ≠ 1 := by omega
        have hYeq : ySecR f = yInts.map fun (v : Int) (_ : CReal) => CReal.ofRat (v : Rat) := by
          dsimp only [ySecR]; simp only [hne1, ↓reduceIte]
        have hj' : j < yInts.length := by have h1 := hj; rw [hYeq, List.length_map] at h1; exact h1
        have hGet : ∀ {α : Type} {l1 l2 : List α} (h : l1 = l2) (i : Nat)
            (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2 :=
          fun h _ _ _ => by subst h; rfl
        have hVal : ∀ z : CReal, ((ySecR f)[j]'hj) z = CReal.ofRat ((yInts[j]'hj') : Rat) :=
          fun _ => by
          rw [hGet hYeq j hj (by rw [List.length_map]; exact hj'), List.getElem_map]
        rw [hVal x', hVal x, CReal.sub_self, CReal.mul_zero]
        have := vca_mul_lt_left hε hε; rwa [CReal.mul_zero] at this⟩
    hyInc := fun f i j _ hfe hi hj x _ hij => by
      have hne1 : f % 2 ≠ 1 := by omega
      have hYeq : ySecR f = yInts.map fun (v : Int) (_ : CReal) => CReal.ofRat (v : Rat) := by
        dsimp only [ySecR]; simp only [hne1, ↓reduceIte]
      have hi' : i < yInts.length := by have h1 := hi; rw [hYeq, List.length_map] at h1; exact h1
      have hj' : j < yInts.length := by have h1 := hj; rw [hYeq, List.length_map] at h1; exact h1
      have hGet : ∀ {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
          (h1 : k < l1.length) (h2 : k < l2.length), l1[k]'h1 = l2[k]'h2 :=
        fun h _ _ _ => by subst h; rfl
      rw [hGet hYeq i hi (by rw [List.length_map]; exact hi'),
          hGet hYeq j hj (by rw [List.length_map]; exact hj'),
          List.getElem_map, List.getElem_map]
      exact (vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr (hYInc i j hi' hj' hij))
    hzLen := fun b hb => by
      dsimp only [zSecR, samps]; rw [hZAt b hb]
      by_cases hd : ((vkCad3dBuildBase2D fibers).2.getD b default).dim2 < 2
      · simp only [hd, ↓reduceIte, List.length_nil]
      · simp only [hd, ↓reduceIte, List.length_map]
    hzCont := fun b k _ hk x y hdim _ ε hε =>
      ⟨(1 : CReal), vca_zero_lt_one, fun x' y' _ _ => by
        have hge2 : ¬ (samps.getD b default).dim2 < 2 := by
          have hd2 : (samps.getD b default).dim2 = 2 := hdim; omega
        have hZeq : zSecR b = zRoots.map fun (r : VkCad3dZRootModel) (_ : CReal × CReal) =>
            CReal.ofRat (r.zVal : Rat) := by
          dsimp only [zSecR]; simp only [hge2, ↓reduceIte]
        have hk' : k < zRoots.length := by have h1 := hk; rw [hZeq, List.length_map] at h1; exact h1
        have hGet : ∀ {α : Type} {l1 l2 : List α} (h : l1 = l2) (i : Nat)
            (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2 :=
          fun h _ _ _ => by subst h; rfl
        have hVal : ∀ pt : CReal × CReal, ((zSecR b)[k]'hk) pt =
            CReal.ofRat ((zRoots[k]'hk').zVal : Rat) := fun _ => by
          rw [hGet hZeq k hk (by rw [List.length_map]; exact hk'), List.getElem_map]
        rw [hVal (x', y'), hVal (x, y), CReal.sub_self, CReal.mul_zero]
        have := vca_mul_lt_left hε hε; rwa [CReal.mul_zero] at this⟩
    hzInc := fun b i j _ hi hj x y hdim _ hij => by
      have hge2 : ¬ (samps.getD b default).dim2 < 2 := by
        have hd2 : (samps.getD b default).dim2 = 2 := hdim; omega
      have hZeq : zSecR b = zRoots.map fun (r : VkCad3dZRootModel) (_ : CReal × CReal) =>
          CReal.ofRat (r.zVal : Rat) := by
        dsimp only [zSecR]; simp only [hge2, ↓reduceIte]
      have hi' : i < zRoots.length := by have h1 := hi; rw [hZeq, List.length_map] at h1; exact h1
      have hj' : j < zRoots.length := by have h1 := hj; rw [hZeq, List.length_map] at h1; exact h1
      have hGet : ∀ {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
          (h1 : k < l1.length) (h2 : k < l2.length), l1[k]'h1 = l2[k]'h2 :=
        fun h _ _ _ => by subst h; rfl
      rw [hGet hZeq i hi (by rw [List.length_map]; exact hi'),
          hGet hZeq j hj (by rw [List.length_map]; exact hj'),
          List.getElem_map, List.getElem_map]
      exact (vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr (hZInc i j hi' hj' hij)) }

public noncomputable def vcaPlanarWitness {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    VkCad3dFiberGeomWitness solA solB fibers zStacks :=
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
  let yInts := vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  let zRoots :=
    vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  vcaPlanarWitnessCore xInts yInts zRoots fibers zStacks
    hFibAll.2.1
    (vkCad3d_sort_dedup_i64_strict _).2.2.2
    hFibAll.2.2.2.1
    (vkCad3d_sort_dedup_i64_strict _).2.2.2
    (fun b hb => by
      have hbs : b < samps.length := by simpa only [zStacks, List.length_map] using hb
      have hget : samps.getD b default = samps[b]'hbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbs]; rfl
      simp only [zStacks, List.getElem_map]
      rw [hget]; unfold vkCad3dSolveZStackAuto; split
      · rfl
      · rw [vkCad3d_collect_cell_z_indep hPair.2.2.2.2.1 hPair.2.2.2.2.2.2.1 _ _ 0 0,
          vkCad3d_collect_cell_z_indep hPair.2.2.2.2.2.1 hPair.2.2.2.2.2.2.2.1 _ _ 0 0])
    (vkCad3d_sort_dedup_zroots_strict _).2.2.2

private theorem vca_autoFibers_getElem_sxQ (solA solB : VkabSolidDescModel)
    (evs : List VkCad3dRatEventModel) (f : Nat)
    (hf : f < (vkCad3dBuildAutonomousFibers solA solB evs).length) :
    ((vkCad3dBuildAutonomousFibers solA solB evs)[f]'hf).sxQ =
      vkCad3dAutoFiberSxQ (vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)) f := by
  unfold vkCad3dBuildAutonomousFibers at hf ⊢
  generalize hx : vkCad3dSortDedupI64 (vkCad3dExtractXInts evs) = xInts at hf ⊢
  cases hne : xInts.isEmpty with
  | true => simp [hne] at hf
  | false => simp only [hne, Bool.false_eq_true, ↓reduceIte, List.getElem_map, List.getElem_range]

private theorem vca_getElem_zero_add {α : Type} (l : List α) (i : Nat)
    (h1 : 0 + i < l.length) (h2 : i < l.length) : l[0 + i]'h1 = l[i]'h2 := by
  congr 1; omega

public theorem vca_planarWitness_xEv {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    (vcaPlanarWitness hPair).xEv =
      (vkCad3dSortDedupI64 (vkCad3dExtractXInts
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).map
        fun (v : Int) => CReal.ofRat (v : Rat) := by
  unfold vcaPlanarWitness vcaPlanarWitnessCore; rfl

public theorem vca_planarWitness_ySec {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) (f : Nat) :
    (vcaPlanarWitness hPair).ySec f =
      if f % 2 = 1 then []
      else (vkCad3dSortDedupI64
        (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)).map
        fun (v : Int) (_ : CReal) => CReal.ofRat (v : Rat) := by
  unfold vcaPlanarWitness vcaPlanarWitnessCore; rfl

private theorem vca_planarWitnessCore_zSec
    {solA solB : VkabSolidDescModel}
    (xInts yInts : List Int) (zRoots : List VkCad3dZRootModel)
    (fibers : List VkCad3dFiber2DInModel) (zStacks : List VkCad3dZStackInModel)
    (h1 : fibers.length = 2 * xInts.length + 1)
    (h2 : ∀ i j (hi : i < xInts.length) (hj : j < xInts.length), i < j → xInts[i]'hi < xInts[j]'hj)
    (h3 : ∀ f (hf : f < fibers.length), (fibers[f]'hf).yVals = if f % 2 = 1 then [] else yInts)
    (h4 : ∀ i j (hi : i < yInts.length) (hj : j < yInts.length), i < j → yInts[i]'hi < yInts[j]'hj)
    (h5 : ∀ b (hb : b < zStacks.length), (zStacks[b]'hb).roots =
      if ((vkCad3dBuildBase2D fibers).2.getD b default).dim2 < 2 then [] else zRoots)
    (h6 : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length),
      i < j → (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal)
    (b : Nat) :
    (vcaPlanarWitnessCore (solA := solA) (solB := solB) xInts yInts zRoots fibers zStacks
      h1 h2 h3 h4 h5 h6).zSec b =
      if ((vkCad3dBuildBase2D fibers).2.getD b default).dim2 < 2 then []
      else zRoots.map fun (r : VkCad3dZRootModel) (_ : CReal × CReal) =>
        CReal.ofRat (r.zVal : Rat) := rfl

public theorem vca_planarWitness_zSec {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) (b : Nat) :
    (vcaPlanarWitness hPair).zSec b =
      if ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.getD b default).dim2 < 2
      then []
      else (vkCad3dSortDedupZRoots
        (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)).map
        fun (r : VkCad3dZRootModel) (_ : CReal × CReal) => CReal.ofRat (r.zVal : Rat) := by
  unfold vcaPlanarWitness
  exact vca_planarWitnessCore_zSec _ _ _ _ _ _ _ _ _ _ _ b

public theorem vca_sub_sign_iff {a b c : CReal}
    (h : (a < c ↔ b < c) ∧ (c < a ↔ c < b)) :
    (a - c < (0 : CReal) ↔ b - c < (0 : CReal)) ∧
    ((0 : CReal) < a - c ↔ (0 : CReal) < b - c) := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; grind

public theorem vca_getElem_map_eq {α β : Type} {l1 : List β} {l2 : List α} {f : α → β}
    (h : l1 = l2.map f) (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) :
    l1[i]'h1 = f (l2[i]'h2) := by subst h; exact List.getElem_map _

public theorem vca_getElem_congr {α : Type} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

public theorem vca_getD_eq_getElem {α : Type} [Inhabited α]
    (l : List α) (i : Nat) (h : i < l.length) :
    l.getD i default = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

public theorem vca_dim2_from_meta
    {base0 base1 : List AtotalBaseCell2DModel} {samps : List VkCad3dBaseSample2DModel}
    (hB0S0 : ∀ j (h1 : j < base0.length) (h2 : j < samps.length),
      (base0[j]'h1).dim2 = (samps[j]'h2).dim2)
    (hMeta1 : ∀ j (hj : j < base1.length) (hbj : 0 + j < base0.length),
      (base1[j]'hj).dim2 = (base0[0 + j]'hbj).dim2)
    (b0 : Nat) (hb0' : b0 < base1.length) (hb00 : b0 < base0.length) (hbs0 : b0 < samps.length)
    (h1 : (base1[b0]'hb0').dim2 = 2) : (samps[b0]'hbs0).dim2 = 2 := by
  have h2 := hMeta1 b0 hb0' (by omega)
  have hEq : base0[0 + b0]'(by omega) = base0[b0]'hb00 := by congr 1; omega
  rw [hEq] at h2
  exact (hB0S0 b0 hb00 hbs0).symm.trans (h2.symm.trans h1)

public theorem vca_half_between (a b : Int) (hab : a < b) :
    CReal.ofRat (a : Rat) < CReal.ofRat ((a + b : Int) : Rat) / (2 : CReal) ∧
    CReal.ofRat ((a + b : Int) : Rat) / (2 : CReal) < CReal.ofRat (b : Rat) := by
  have h2p : (0 : CReal) < (2 : CReal) := (vca_ofRat_lt_iff 0 2).mpr (by decide)
  have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2p.2.symm
  have hR : CReal.ofRat (a : Rat) < CReal.ofRat (b : Rat) :=
    (vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr hab)
  rw [Rat.intCast_add, CReal.ofRat_add, CReal.div_eq_mul_inv]; grind

private theorem vca_sub_two_half_lt (a : Int) :
    CReal.ofRat ((2 * a - 2 : Int) : Rat) / (2 : CReal) < CReal.ofRat (a : Rat) := by
  have h2p : (0 : CReal) < (2 : CReal) := (vca_ofRat_lt_iff 0 2).mpr (by decide)
  have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2p.2.symm
  have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  rw [Rat.intCast_sub, Rat.intCast_mul, CReal.ofRat_sub, CReal.ofRat_mul,
    CReal.div_eq_mul_inv, h2c]; grind

private theorem vca_lt_add_two_half (a : Int) :
    CReal.ofRat (a : Rat) < CReal.ofRat ((2 * a + 2 : Int) : Rat) / (2 : CReal) := by
  have h2p : (0 : CReal) < (2 : CReal) := (vca_ofRat_lt_iff 0 2).mpr (by decide)
  have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2p.2.symm
  have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  rw [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul,
    CReal.div_eq_mul_inv, h2c]; grind

private theorem vca_base2d_samps_bounds (fs : List VkCad3dFiber2DInModel) (yLen : Nat)
    (hfs : ∀ f (hf : f < fs.length), (fs[f]'hf).dimX ≤ 1 ∧ (fs[f]'hf).yVals.length ≤ yLen) :
    ∀ sm ∈ (vkCad3dBuildBase2D fs).2,
      sm.dim2 ≤ 2 ∧ sm.fiberIdx < fs.length ∧ sm.yPos < 2 * yLen + 1 := by
  have hAux : ∀ (l : List VkCad3dFiber2DInModel) (fi bs : Nat),
      (∀ f (hf : f < l.length), fi + f < fs.length ∧ (l[f]'hf).dimX ≤ 1 ∧
        (l[f]'hf).yVals.length ≤ yLen) →
      ∀ sm ∈ (vkCad3dBuildBase2DAux l fi bs).2,
        sm.dim2 ≤ 2 ∧ sm.fiberIdx < fs.length ∧ sm.yPos < 2 * yLen + 1 := by
    intro l; induction l with
    | nil => intro _ _ _ _ h; simp [vkCad3dBuildBase2DAux] at h
    | cons a r ih =>
      intro fi bs ha sm hsm
      simp only [vkCad3dBuildBase2DAux, List.mem_append, List.mem_map, List.mem_range] at hsm
      rcases hsm with ⟨j, hj, rfl⟩ | h2
      · have h0 := ha 0 (Nat.zero_lt_succ _)
        have h0f : fi < fs.length := by have := h0.1; omega
        have h0d : a.dimX ≤ 1 := h0.2.1
        have h0y : a.yVals.length ≤ yLen := h0.2.2
        dsimp only; exact ⟨by omega, h0f, by omega⟩
      · exact ih _ _ (fun f hf => by
          have := ha (f + 1) (Nat.succ_lt_succ hf); exact ⟨by omega, this.2.1, this.2.2⟩) sm h2
  exact hAux fs 0 0 (fun f hf => ⟨by simpa using hf, (hfs f hf).1, (hfs f hf).2⟩)

public theorem vca_planar_base_samples_in_region {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let w := vcaPlanarWitness hPair
    ∀ (b : Nat) (hbs : b < samps.length),
      let sm := samps[b]'hbs
      sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
      -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 ∧
      (sm.dim2 = 2 →
        vkCad3dOpenBaseRegion w.xEv w.ySec sm.fiberIdx sm.yPos
          (CReal.ofRat (sm.sxQ : Rat) / (2 : CReal))
          (CReal.ofRat (sm.syQ : Rat) / (2 : CReal))) := by
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  have hPair0 := hPair
  let w := vcaPlanarWitness hPair0
  obtain ⟨_, _, _, _, _, _, _, _, hxPos, hyPos, _, _, _, _, _, _, _, _, _, _⟩ := hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
  let yInts := vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  have hXStrict := vkCad3d_sort_dedup_i64_strict (vkCad3dExtractXInts evs)
  have hYStrict := vkCad3d_sort_dedup_i64_strict
    (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  have hFibV := hFibAll.1; have hFLen := hFibAll.2.1; have hYEq := hFibAll.2.2.2.1
  have h2p : (0 : CReal) < (2 : CReal) := (vca_ofRat_lt_iff 0 2).mpr (by decide)
  have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2p.2.symm
  have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  have hAux : ∀ (fs : List VkCad3dFiber2DInModel) (fIdx bStart : Nat),
      (∀ f (hf : f < fs.length),
        ∃ hlt : fIdx + f < fibers.length, fs[f]'hf = fibers[fIdx + f]'hlt) →
      ∀ (idx : Nat) (hi : idx < (vkCad3dBuildBase2DAux fs fIdx bStart).2.length),
        let sm := (vkCad3dBuildBase2DAux fs fIdx bStart).2[idx]'hi
        sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
        -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 ∧
        (sm.dim2 = 2 →
          vkCad3dOpenBaseRegion w.xEv w.ySec sm.fiberIdx sm.yPos
            (CReal.ofRat (sm.sxQ : Rat) / (2 : CReal))
            (CReal.ofRat (sm.syQ : Rat) / (2 : CReal))) := by
    intro fs; induction fs with
    | nil => intro _ _ _ _ hi; simp [vkCad3dBuildBase2DAux] at hi
    | cons fi rest ih =>
      intro fIdx bStart hMatch idx hi
      obtain ⟨hfiLt0, hfiEq⟩ := hMatch 0 (Nat.zero_lt_succ _)
      have hfiLt : fIdx < fibers.length := by simpa using hfiLt0
      have hfiEq' : fi = fibers[fIdx]'hfiLt := by simpa using hfiEq
      dsimp only [vkCad3dBuildBase2DAux] at hi ⊢
      by_cases hlt : idx < 2 * fi.yVals.length + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
        dsimp only
        have hfv : -(32768 : Int) ≤ fi.sxQ ∧ fi.sxQ ≤ 32768 ∧ fi.dimX = 1 - fIdx % 2 ∧
            (∀ (hp : 0 < fIdx), (fibers[fIdx - 1]'(by omega)).sxQ < fi.sxQ) ∧
            fi.yVals.length ≤ vkCad3dMaxYPerFiber ∧
            ∀ (k : Nat) (hk : k < fi.yVals.length),
              vkCad3dInZRoot (fi.yVals[k]'hk) ∧ (0 < k →
                fi.yVals[k - 1]'(by omega) < fi.yVals[k]'hk) := by
          rw [hfiEq']; exact hFibV.2.2.2.2 fIdx hfiLt
        have hSyBnd : -(32768 : Int) ≤ vkCad3dFiberSampleY fi.yVals idx ∧
            vkCad3dFiberSampleY fi.yVals idx ≤ 32768 := by
          unfold vkCad3dFiberSampleY; dsimp only
          split
          · omega
          · split
            · have h0y := (hfv.2.2.2.2.2 0 (by omega)).1
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              unfold vkCad3dInZRoot vkCad3dZRootBound at h0y; omega
            · split
              · have hny := (hfv.2.2.2.2.2 (fi.yVals.length - 1) (by omega)).1
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                  Option.getD_some]
                unfold vkCad3dInZRoot vkCad3dZRootBound at hny; omega
              · split
                · have hky := (hfv.2.2.2.2.2 (idx / 2) (by omega)).1
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some]
                  unfold vkCad3dInZRoot vkCad3dZRootBound at hky; omega
                · have h1y := (hfv.2.2.2.2.2 (idx / 2 - 1) (by omega)).1
                  have h2y := (hfv.2.2.2.2.2 (idx / 2) (by omega)).1
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                      Option.getD_some]
                  unfold vkCad3dInZRoot vkCad3dZRootBound at h1y h2y; omega
        refine ⟨rfl, hfv.1, hfv.2.1, hSyBnd.1, hSyBnd.2, fun hdim2 => ?_⟩
        have hfEven : fIdx % 2 = 0 := by have := hfv.2.2.1; omega
        have hjEven : idx % 2 = 0 := by have := hfv.2.2.1; omega
        have hfiY : fi.yVals = yInts := by
          rw [hfiEq', hYEq fIdx hfiLt]; simp only [show fIdx % 2 ≠ 1 by omega, ↓reduceIte]; rfl
        have hxPos' : 0 < xInts.length := hxPos
        have hXne : xInts.isEmpty = false := by
          cases hx : xInts with | nil => rw [hx] at hxPos'; simp at hxPos' | cons _ _ => rfl
        have hfiSx : fi.sxQ = vkCad3dAutoFiberSxQ xInts fIdx := by
          rw [hfiEq']; exact vca_autoFibers_getElem_sxQ solA solB evs fIdx hfiLt
        have hWX : w.xEv = xInts.map fun (v : Int) => CReal.ofRat (v : Rat) :=
          vca_planarWitness_xEv hPair0
        have hGetW : ∀ (k : Nat) (h1 : k < w.xEv.length) (h2 : k < xInts.length),
            w.xEv[k]'h1 = CReal.ofRat ((xInts[k]'h2) : Rat) := by
          intro k h1 h2
          have hG : ∀ {l1 l2 : List CReal} (h : l1 = l2) (i : Nat)
              (ha : i < l1.length) (hb : i < l2.length), l1[i]'ha = l2[i]'hb :=
            fun h _ _ _ => by subst h; rfl
          rw [hG hWX k h1 (by rw [List.length_map]; exact h2), List.getElem_map]
        refine ⟨hfEven, hjEven, ?_, ?_, ?_⟩
        · rw [hfiSx]; unfold vkCad3dOpenXInterval vkCad3dAutoFiberSxQ
          have hfiLtX : fIdx < 2 * xInts.length + 1 := hFLen ▸ hfiLt
          have hne0 : xInts.length ≠ 0 := by omega
          have hAtX : ∀ k (hk : k < xInts.length), xInts.getD k 0 = xInts[k]'hk := fun k hk => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
          simp only [hne0, ↓reduceIte]
          by_cases hf0 : fIdx = 0
          · subst hf0
            simp only [↓reduceIte, hAtX 0 hxPos', Nat.zero_div]
            refine ⟨fun h0 _ => absurd h0 (Nat.not_lt_zero _), fun hhi => ?_⟩
            rw [hGetW 0 hhi hxPos']; exact vca_sub_two_half_lt _
          · by_cases hfL : fIdx + 1 = 2 * xInts.length + 1
            · simp only [hf0, hfL, ↓reduceIte, hAtX (xInts.length - 1) (by omega)]
              refine ⟨fun _ hlt' => ?_, fun hhi => by
                have hLenW : w.xEv.length = xInts.length := by rw [hWX, List.length_map]
                omega⟩
              rw [hGetW (fIdx / 2 - 1) hlt' (by omega),
                vca_getElem_congr xInts (i := fIdx / 2 - 1) (j := xInts.length - 1)
                  (by omega) (by omega) (by omega)]
              exact vca_lt_add_two_half _
            · have hne1 : fIdx % 2 ≠ 1 := by omega
              have hfm1 : fIdx / 2 - 1 < xInts.length := by omega
              have hfm2 : fIdx / 2 < xInts.length := by omega
              simp only [hf0, hfL, hne1, ↓reduceIte, hAtX (fIdx / 2 - 1) hfm1, hAtX (fIdx / 2) hfm2]
              have hB :=
                vca_half_between _ _ (hXStrict.2.2.2 (fIdx / 2 - 1) (fIdx / 2) hfm1 hfm2 (by omega))
              exact ⟨fun _ hlt' => by rw [hGetW (fIdx / 2 - 1) hlt' hfm1]; exact hB.1,
                fun hhi => by rw [hGetW (fIdx / 2) hhi hfm2]; exact hB.2⟩
        · intro hrPos hlt'; have hne1 : fIdx % 2 ≠ 1 := by omega
          have hWY : w.ySec fIdx = yInts.map fun (v : Int) (_ : CReal) => CReal.ofRat (v : Rat) :=
            by
            rw [vca_planarWitness_ySec hPair0 fIdx]; simp only [hne1, ↓reduceIte]; rfl
          have hYLen : (w.ySec fIdx).length = yInts.length := by rw [hWY, List.length_map]
          have hltY : idx / 2 - 1 < yInts.length := by omega
          have hGetY : ((w.ySec fIdx)[idx / 2 - 1]'hlt') (CReal.ofRat (fi.sxQ : Rat) / (2 : CReal))
            =
              CReal.ofRat ((yInts[idx / 2 - 1]'hltY) : Rat) := by
            have hG : ∀ {l1 l2 : List (CReal → CReal)} (h : l1 = l2) (i : Nat)
                (ha : i < l1.length) (hb : i < l2.length), l1[i]'ha = l2[i]'hb :=
              fun h _ _ _ => by subst h; rfl
            rw [hG hWY (idx / 2 - 1) hlt' (by rw [List.length_map]; exact hltY), List.getElem_map]
          rw [hGetY, hfiY]; unfold vkCad3dFiberSampleY; dsimp only
          have hIdxY : idx < 2 * yInts.length + 1 := by rw [← hfiY]; exact hlt
          have hne0 : yInts.length ≠ 0 := by omega
          have hj0 : idx ≠ 0 := by omega
          have hAtY : ∀ k (hk : k < yInts.length), yInts.getD k 0 = yInts[k]'hk := fun k hk => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
          simp only [hne0, hj0, ↓reduceIte]
          by_cases hjL : idx + 1 = 2 * yInts.length + 1
          · simp only [hjL, ↓reduceIte, hAtY (yInts.length - 1) (by omega)]
            rw [vca_getElem_congr yInts (i := idx / 2 - 1) (j := yInts.length - 1)
              hltY (by omega) (by omega)]
            exact vca_lt_add_two_half _
          · have hje1 : idx % 2 ≠ 1 := by omega
            have hltY1 : idx / 2 - 1 < yInts.length := by omega
            have hltY2 : idx / 2 < yInts.length := by omega
            simp only [hjL, hje1, ↓reduceIte, hAtY (idx / 2 - 1) hltY1, hAtY (idx / 2) hltY2]
            exact (vca_half_between _ _
              (hYStrict.2.2.2 (idx / 2 - 1) (idx / 2) hltY1 hltY2 (by omega))).1
        · intro hhi; have hne1 : fIdx % 2 ≠ 1 := by omega
          have hWY : w.ySec fIdx = yInts.map fun (v : Int) (_ : CReal) => CReal.ofRat (v : Rat) :=
            by
            rw [vca_planarWitness_ySec hPair0 fIdx]; simp only [hne1, ↓reduceIte]; rfl
          have hYLen : (w.ySec fIdx).length = yInts.length := by rw [hWY, List.length_map]
          have hhiY : idx / 2 < yInts.length := by omega
          have hGetY : ((w.ySec fIdx)[idx / 2]'hhi) (CReal.ofRat (fi.sxQ : Rat) / (2 : CReal)) =
              CReal.ofRat ((yInts[idx / 2]'hhiY) : Rat) := by
            have hG : ∀ {l1 l2 : List (CReal → CReal)} (h : l1 = l2) (i : Nat)
                (ha : i < l1.length) (hb : i < l2.length), l1[i]'ha = l2[i]'hb :=
              fun h _ _ _ => by subst h; rfl
            rw [hG hWY (idx / 2) hhi (by rw [List.length_map]; exact hhiY), List.getElem_map]
          rw [hGetY, hfiY]; unfold vkCad3dFiberSampleY; dsimp only
          have hIdxY : idx < 2 * yInts.length + 1 := by rw [← hfiY]; exact hlt
          have hne0 : yInts.length ≠ 0 := by omega
          have hjL : idx + 1 ≠ 2 * yInts.length + 1 := by omega
          have hAtY : ∀ k (hk : k < yInts.length), yInts.getD k 0 = yInts[k]'hk := fun k hk => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
          simp only [hne0, ↓reduceIte]
          by_cases hj0 : idx = 0
          · subst hj0
            have hyPos' : 0 < yInts.length := hyPos
            simp only [↓reduceIte, hAtY 0 hyPos']
            rw [vca_getElem_congr yInts (i := 0 / 2) (j := 0) hhiY hyPos' rfl]
            exact vca_sub_two_half_lt _
          · have hje1 : idx % 2 ≠ 1 := by omega
            have hltY1 : idx / 2 - 1 < yInts.length := by omega
            have hltY2 : idx / 2 < yInts.length := by omega
            simp only [hj0, hjL, hje1, ↓reduceIte, hAtY (idx / 2 - 1) hltY1, hAtY (idx / 2) hltY2]
            exact (vca_half_between _ _
              (hYStrict.2.2.2 (idx / 2 - 1) (idx / 2) hltY1 hltY2 (by omega))).2
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        exact ih (fIdx + 1) (bStart + (2 * fi.yVals.length + 1)) (fun f hf => by
          obtain ⟨hltM, hEqM⟩ := hMatch (f + 1) (Nat.succ_lt_succ hf)
          exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 f] using hEqM⟩)
          (idx - (2 * fi.yVals.length + 1)) (by simp at hi; omega)
  dsimp only
  intro b hbs
  exact hAux fibers 0 0 (fun f hf => ⟨by simpa using hf, by simp⟩) b hbs

public theorem vca_planar_open_box_no_zero {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB)
    (f j m : Nat) (p : Pt3) :
    let w := vcaPlanarWitness hPair
    let zRoots := vkCad3dSortDedupZRoots
      (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
    f / 2 ≤ w.xEv.length →
    j / 2 ≤ (w.ySec f).length →
    m ≤ zRoots.length →
    vkCad3dOpenBaseRegion w.xEv w.ySec f j p.1 p.2.1 →
    (∀ (_ : 0 < m) (hlt : m - 1 < zRoots.length),
      CReal.ofRat ((zRoots[m - 1]'hlt).zVal : Rat) < p.2.2) →
    (∀ (hhi : m < zRoots.length), p.2.2 < CReal.ofRat ((zRoots[m]'hhi).zVal : Rat)) →
    ∀ s ∈ solA.surfs ++ solB.surfs, vkabSurfEvalReal s p ≠ (0 : CReal) := by
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  have hPair0 := hPair
  let w := vcaPlanarWitness hPair0
  obtain ⟨_, _, _, _, hPlA, hPlB, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
  let yInts := vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  let zRoots :=
    vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  have hYStrict := vkCad3d_sort_dedup_i64_strict
    (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  have hZStrict := vkCad3d_sort_dedup_zroots_strict
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  have hZMem : ∀ s ∈ solA.surfs ++ solB.surfs, s.wz ≠ 0 → ∃ r ∈ zRoots, r.zVal = s.cz := by
    intro s hs hwz; refine (hZStrict.2.2.1 s.cz).mpr ?_
    have hAx : VkCad3dAxisPlane s := (List.mem_append.mp hs).elim (hPlA s) (hPlB s)
    have hInS := (vkCad3d_quad_z_roots_sound_and_complete (sxQ := 0) (syQ :=
      0) hAx.1 (by omega) (by omega)).1 hAx hwz |>.2
    rcases List.mem_append.mp hs with hsA | hsB
    · exact ⟨{ zVal := s.cz, surfId := s.surfId },
        List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hsA, hInS⟩)), rfl⟩
    · exact ⟨{ zVal := s.cz, surfId := s.surfId },
        List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hsB, hInS⟩)), rfl⟩
  have hWX : w.xEv = xInts.map fun (v : Int) => CReal.ofRat (v : Rat) :=
    vca_planarWitness_xEv hPair0
  have hLW : w.xEv.length = xInts.length := by rw [hWX, List.length_map]
  dsimp only
  intro hfLe hjLe hmLe hBase hzLo hzHi s hs
  have hAx : VkCad3dAxisPlane s := (List.mem_append.mp hs).elim (hPlA s) (hPlB s)
  have hfLeW : f / 2 ≤ w.xEv.length := hfLe
  have hfLe' : f / 2 ≤ xInts.length := by omega
  have hBase' : vkCad3dOpenBaseRegion w.xEv w.ySec f j p.1 p.2.1 := hBase
  refine vca_axis_plane_no_zero s hAx p ?_ ?_ ?_
  · intro _ hEq
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp (hFibAll.2.2.1 s hs)
    have hkX : k < xInts.length := hk
    have hkx : k < w.xEv.length := by omega
    have hEvk : w.xEv[k]'hkx = CReal.ofRat (s.cx : Rat) := by
      have hG : ∀ {l1 l2 : List CReal} (h : l1 = l2) (i : Nat)
          (ha : i < l1.length) (hb : i < l2.length), l1[i]'ha = l2[i]'hb :=
        fun h _ _ _ => by subst h; rfl
      rw [hG hWX k hkx (by rw [List.length_map]; exact hkX), List.getElem_map, hxk]
    rcases Nat.lt_or_ge k (f / 2) with hlt | hge
    · have h1 := hBase'.2.2.1.1 (by omega) (by omega)
      have hle : w.xEv[k]'hkx ≤ w.xEv[f / 2 - 1]'(by omega) := by
        by_cases he : k = f / 2 - 1
        · subst he; exact CReal.le_refl _
        · exact (w.hxInc k (f / 2 - 1) hkx (by omega) (by omega)).1
      rw [hEvk] at hle; grind
    · have h1 := hBase'.2.2.1.2 (by omega)
      have hle : w.xEv[f / 2]'(by omega) ≤ w.xEv[k]'hkx := by
        by_cases he : f / 2 = k
        · subst he; exact CReal.le_refl _
        · exact (w.hxInc (f / 2) k (by omega) hkx (by omega)).1
      rw [hEvk] at hle; grind
  · intro hwy hEq
    obtain ⟨k, hk, hyk⟩ := List.mem_iff_getElem.mp (hFibAll.2.2.2.2 s hs hwy)
    have hkY : k < yInts.length := hk
    have hne1 : f % 2 ≠ 1 := by have := hBase'.1; omega
    have hWY : w.ySec f = yInts.map fun (v : Int) (_ : CReal) => CReal.ofRat (v : Rat) := by
      rw [vca_planarWitness_ySec hPair0 f]; simp only [hne1, ↓reduceIte]; rfl
    have hYLW : (w.ySec f).length = yInts.length := by rw [hWY, List.length_map]
    have hjLeW : j / 2 ≤ (w.ySec f).length := hjLe
    have hjLe' : j / 2 ≤ yInts.length := by omega
    have hky : k < (w.ySec f).length := by omega
    have hYGet : ∀ (idx : Nat) (h1 : idx < (w.ySec f).length) (h2 : idx < yInts.length),
        ((w.ySec f)[idx]'h1) p.1 = CReal.ofRat ((yInts[idx]'h2) : Rat) := by
      intro idx h1 h2
      have hG : ∀ {l1 l2 : List (CReal → CReal)} (h : l1 = l2) (i : Nat)
          (ha : i < l1.length) (hb : i < l2.length), l1[i]'ha = l2[i]'hb :=
        fun h _ _ _ => by subst h; rfl
      rw [hG hWY idx h1 (by rw [List.length_map]; exact h2), List.getElem_map]
    have hEvk : ((w.ySec f)[k]'hky) p.1 = CReal.ofRat (s.cy : Rat) := by
      rw [hYGet k hky hkY, hyk]
    rcases Nat.lt_or_ge k (j / 2) with hlt | hge
    · have hj1W : j / 2 - 1 < (w.ySec f).length := by omega
      have hj1Y : j / 2 - 1 < yInts.length := by omega
      have h1 := hBase'.2.2.2.1 (by omega) hj1W
      have hle : ((w.ySec f)[k]'hky) p.1 ≤ ((w.ySec f)[j / 2 - 1]'hj1W) p.1 := by
        by_cases he : k = j / 2 - 1
        · subst he; exact CReal.le_refl _
        · rw [hYGet k hky hkY, hYGet (j / 2 - 1) hj1W hj1Y]
          exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
            (hYStrict.2.2.2 k (j / 2 - 1) hkY hj1Y (by omega)))).1
      rw [hEvk] at hle; grind
    · have hj2W : j / 2 < (w.ySec f).length := by omega
      have hj2Y : j / 2 < yInts.length := by omega
      have h1 := hBase'.2.2.2.2 hj2W
      have hle : ((w.ySec f)[j / 2]'hj2W) p.1 ≤ ((w.ySec f)[k]'hky) p.1 := by
        by_cases he : j / 2 = k
        · subst he; exact CReal.le_refl _
        · rw [hYGet (j / 2) hj2W hj2Y, hYGet k hky hkY]
          exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
            (hYStrict.2.2.2 (j / 2) k hj2Y hkY (by omega)))).1
      rw [hEvk] at hle; grind
  · intro hwz hEq
    obtain ⟨r, hr, hrz⟩ := hZMem s hs hwz
    obtain ⟨k, hk, hrk⟩ := List.mem_iff_getElem.mp hr
    have hzk : (zRoots[k]'hk).zVal = s.cz := by rw [hrk]; exact hrz
    have hzLo' : ∀ (_ : 0 < m) (hlt : m - 1 < zRoots.length),
        CReal.ofRat ((zRoots[m - 1]'hlt).zVal : Rat) < p.2.2 := hzLo
    have hzHi' : ∀ (hhi : m < zRoots.length),
        p.2.2 < CReal.ofRat ((zRoots[m]'hhi).zVal : Rat) := hzHi
    have hmLe' : m ≤ zRoots.length := hmLe
    rcases Nat.lt_or_ge k m with hlt | hge
    · have hm1Z : m - 1 < zRoots.length := by omega
      have h1 := hzLo' (by omega) hm1Z
      have hle : CReal.ofRat ((zRoots[k]'hk).zVal : Rat) ≤
          CReal.ofRat ((zRoots[m - 1]'hm1Z).zVal : Rat) := by
        by_cases he : k = m - 1
        · subst he; exact CReal.le_refl _
        · exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
            (hZStrict.2.2.2 k (m - 1) hk hm1Z (by omega)))).1
      rw [hzk] at hle; grind
    · have hm2Z : m < zRoots.length := by omega
      have h1 := hzHi' hm2Z
      have hle : CReal.ofRat ((zRoots[m]'hm2Z).zVal : Rat) ≤
          CReal.ofRat ((zRoots[k]'hk).zVal : Rat) := by
        by_cases he : m = k
        · subst he; exact CReal.le_refl _
        · exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
            (hZStrict.2.2.2 m k hm2Z hk (by omega)))).1
      rw [hzk] at hle; grind

private theorem vca_zstack_valid_of_roots (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel) (zRoots : List VkCad3dZRootModel)
    (hLen : zStacks.length = samps.length)
    (hAt : ∀ b (hb : b < zStacks.length),
      (zStacks[b]'hb).roots = if (samps[b]'(by omega)).dim2 < 2 then [] else zRoots)
    (hMax : zRoots.length ≤ vkCad3dMaxZRoots)
    (hProps : ∀ i (hi : i < zRoots.length),
      vkCad3dInZRoot (zRoots[i]'hi).zVal ∧ (zRoots[i]'hi).surfId < 2 ^ 32 ∧
      (0 < i → (zRoots[i - 1]'(by omega)).zVal < (zRoots[i]'hi).zVal)) :
    ∀ b (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb) := by
  intro b hb
  have hR := hAt b hb
  by_cases hd2 : (samps[b]'(by omega)).dim2 < 2
  · have hR0 : (zStacks[b]'hb).roots = [] := by rw [hR]; simp only [hd2, ↓reduceIte]
    exact ⟨by rw [hR0]; simp, fun i hi => by rw [hR0] at hi; simp at hi⟩
  · have hRz : (zStacks[b]'hb).roots = zRoots := by rw [hR]; simp only [hd2, ↓reduceIte]
    have hGetEq : ∀ {l1 l2 : List VkCad3dZRootModel} (h : l1 = l2) (i : Nat)
        (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2 :=
      fun h _ _ _ => by subst h; rfl
    refine ⟨by rw [hRz]; exact hMax, fun i hi => ?_⟩
    have hi' : i < zRoots.length := by rw [← hRz]; exact hi
    rw [hGetEq hRz i hi hi']
    have hp := hProps i hi'
    refine ⟨hp.1, hp.2.1, fun hpos => ?_⟩
    have hip : i - 1 < (zStacks[b]'hb).roots.length := by omega
    have hip' : i - 1 < zRoots.length := by rw [← hRz]; exact hip
    rw [hGetEq hRz (i - 1) hip hip']
    exact hp.2.2 hpos

private theorem vca_lift_one_cell_some {solA solB : VkabSolidDescModel}
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hNoSlA : ∀ n ∈ solA.nodes, n.op = vkabCsgLeaf → n.hasSlab = 0)
    (hNoSlB : ∀ n ∈ solB.nodes, n.op = vkabCsgLeaf → n.hasSlab = 0)
    (sm : VkCad3dBaseSample2DModel) (zs : VkCad3dZStackInModel)
    (zRoots : List VkCad3dZRootModel) (b cur k : Nat)
    (hRAt : zs.roots = if sm.dim2 < 2 then [] else zRoots)
    (hDimLe2 : sm.dim2 ≤ 2)
    (hZVal : VkCad3dZStackValid zs)
    (_hZInc : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length), i < j →
      (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal)
    (hBI : sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
      -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768)
    (hAllNz : sm.dim2 = 2 → ∀ (m : Nat) (hm1 : m - 1 < zRoots.length) (hm2 : m < zRoots.length),
      0 < m →
      let pt : VkCad3dRatPt3Model :=
        { xQ := sm.sxQ, yQ := sm.syQ,
          zQ := (zRoots[m - 1]'hm1).zVal + (zRoots[m]'hm2).zVal, q := sm.q }
      ∀ s ∈ solA.surfs ++ solB.surfs, vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) ≠ (0 : CReal))
    (hk : k < 2 * zs.roots.length + 1) :
    ∃ c, vkCad3dLiftOneCell solA solB sm zs.roots b cur k = some c := by
  unfold vkCad3dLiftOneCell; dsimp only
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; exact ⟨_, rfl⟩
  · by_cases hkL : k + 1 = 2 * zs.roots.length + 1
    · simp only [hk0, hkL, ↓reduceIte]; exact ⟨_, rfl⟩
    · by_cases hsec : k % 2 = 1
      · simp only [hk0, hkL, hsec, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hk0, hkL, hsec, ↓reduceIte]
        have hRlen : 0 < zs.roots.length := by omega
        have hDimGe2 : ¬ sm.dim2 < 2 := by
          intro hlt; rw [hRAt] at hRlen; simp only [hlt, ↓reduceIte, List.length_nil] at hRlen
          omega
        have hDim2 : sm.dim2 = 2 := by omega
        have hREq : zs.roots = zRoots := by rw [hRAt]; simp only [hDimGe2, ↓reduceIte]
        let r0 := zs.roots.getD (k / 2 - 1) default
        let r1 := zs.roots.getD (k / 2) default
        have hlt1 : k / 2 - 1 < zRoots.length := by rw [← hREq]; omega
        have hlt2 : k / 2 < zRoots.length := by rw [← hREq]; omega
        have hr0Eq : r0 = zRoots[k / 2 - 1]'hlt1 := by
          dsimp only [r0]; rw [hREq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]; rfl
        have hr1Eq : r1 = zRoots[k / 2]'hlt2 := by
          dsimp only [r1]; rw [hREq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]; rfl
        let pt : VkCad3dRatPt3Model :=
          { xQ := sm.sxQ, yQ := sm.syQ, zQ := r0.zVal + r1.zVal, q := 2 }
        have hPtVal : vkCad3dRatPt3Valid pt := by
          have hGetEq : ∀ {l1 l2 : List VkCad3dZRootModel} (h : l1 = l2) (i : Nat)
              (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2 :=
            fun h _ _ _ => by subst h; rfl
          have h0B : vkCad3dInZRoot (zRoots[k / 2 - 1]'hlt1).zVal := by
            have := (hZVal.2 (k / 2 - 1) (by rw [hREq]; exact hlt1)).1
            rwa [hGetEq hREq (k / 2 - 1) (by rw [hREq]; exact hlt1) hlt1] at this
          have h1B : vkCad3dInZRoot (zRoots[k / 2]'hlt2).zVal := by
            have := (hZVal.2 (k / 2) (by rw [hREq]; exact hlt2)).1
            rwa [hGetEq hREq (k / 2) (by rw [hREq]; exact hlt2) hlt2] at this
          unfold vkCad3dInZRoot vkCad3dZRootBound at h0B h1B
          have hbi1 := hBI.1; have hbi2 := hBI.2.1; have hbi3 := hBI.2.2.1
          have hbi4 := hBI.2.2.2.1; have hbi5 := hBI.2.2.2.2
          unfold vkCad3dRatPt3Valid vkCad3dMaxQ vkCad3dInScaledQ vkCad3dCoordBound
          dsimp only [pt]; rw [hr0Eq, hr1Eq]
          exact ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
            by omega⟩⟩
        have hNz : ∀ s ∈ solA.surfs ++ solB.surfs,
            vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) ≠ (0 : CReal) := by
          have hAllNz' := hAllNz hDim2 (k / 2) hlt1 hlt2 (by omega)
          dsimp only [pt]; rw [hr0Eq, hr1Eq]
          rwa [hBI.1] at hAllNz'
        have hSaNz := vca_csg_nonzero_of_surfs_nonzero hSolA hNoSlA hPtVal
          (fun s hs => hNz s (List.mem_append_left _ hs))
        have hSbNz := vca_csg_nonzero_of_surfs_nonzero hSolB hNoSlB hPtVal
          (fun s hs => hNz s (List.mem_append_right _ hs))
        have hNotOr : ¬ (vkCad3dClassifyCsgQ solA pt = 0 ∨ vkCad3dClassifyCsgQ solB pt = 0) :=
          fun h => h.elim hSaNz hSbNz
        split
        · rename_i hOr; exact absurd hOr hNotOr
        · exact ⟨_, rfl⟩

private theorem vca_lift_all_some_gen {solA solB : VkabSolidDescModel}
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hNoSlA : ∀ n ∈ solA.nodes, n.op = vkabCsgLeaf → n.hasSlab = 0)
    (hNoSlB : ∀ n ∈ solB.nodes, n.op = vkabCsgLeaf → n.hasSlab = 0)
    (base0 : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel) (zRoots : List VkCad3dZRootModel)
    (hLenS : base0.length = samps.length)
    (hLenZ : zStacks.length = samps.length)
    (hRAt : ∀ (b : Nat), b < samps.length →
      (zStacks.getD b default).roots = if (samps.getD b default).dim2 < 2 then [] else zRoots)
    (hDimLe2 : ∀ (b : Nat) (hb : b < samps.length), (samps[b]'hb).dim2 ≤ 2)
    (hZValid : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb))
    (hZInc : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length), i < j →
      (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal)
    (hBIAll : ∀ (b : Nat) (hb : b < samps.length),
      let sm := samps[b]'hb
      sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
      -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768)
    (hAllNz : ∀ (b : Nat) (hb : b < samps.length),
      let sm := samps[b]'hb
      sm.dim2 = 2 → ∀ (m : Nat) (hm1 : m - 1 < zRoots.length) (hm2 : m < zRoots.length),
      0 < m →
      let pt : VkCad3dRatPt3Model :=
        { xQ := sm.sxQ, yQ := sm.syQ,
          zQ := (zRoots[m - 1]'hm1).zVal + (zRoots[m]'hm2).zVal, q := sm.q }
      ∀ s ∈ solA.surfs ++ solB.surfs, vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) ≠ (0 : CReal)) :
    ∃ base1 cells, vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (base1, cells) := by
  have hOneOk : ∀ (b : Nat) (hb : b < base0.length) (cur : Nat),
      ∃ cs, vkCad3dLiftOneStack solA solB (samps.getD b default)
        (zStacks.getD b default) b cur = some cs := by
    intro b hb cur
    have hbs : b < samps.length := by omega
    have hbz : b < zStacks.length := by omega
    have hSmEq : samps.getD b default = samps[b]'hbs := vca_getD_eq_getElem samps b hbs
    have hZsEq : zStacks.getD b default = zStacks[b]'hbz := vca_getD_eq_getElem zStacks b hbz
    have hCellSome : ∀ (k : Nat), k < 2 * (zStacks.getD b default).roots.length + 1 →
        ∃ c, vkCad3dLiftOneCell solA solB (samps.getD b default)
          (zStacks.getD b default).roots b cur k = some c := by
      intro k hk
      refine vca_lift_one_cell_some hSolA hSolB hNoSlA hNoSlB
        (samps.getD b default) (zStacks.getD b default) zRoots b cur k
        (hRAt b hbs) (by rw [hSmEq]; exact hDimLe2 b hbs)
        (by rw [hZsEq]; exact hZValid b hbz) hZInc
        (by rw [hSmEq]; exact hBIAll b hbs)
        (by rw [hSmEq]; exact hAllNz b hbs) hk
    have hAuxS : ∀ (rem k : Nat), k + rem = 2 * (zStacks.getD b default).roots.length + 1 →
        ∃ cs, vkCad3dLiftOneStackAux solA solB (samps.getD b default)
          (zStacks.getD b default).roots b cur k rem = some cs := by
      intro rem; induction rem with
      | zero => intro _ _; exact ⟨[], rfl⟩
      | succ r ih =>
        intro k hkr
        obtain ⟨c, hc⟩ := hCellSome k (by omega)
        obtain ⟨cs, hcs⟩ := ih (k + 1) (by omega)
        exact ⟨c :: cs, by unfold vkCad3dLiftOneStackAux; rw [hc, hcs]⟩
    exact hAuxS (2 * (zStacks.getD b default).roots.length + 1) 0 (Nat.zero_add _)
  have hAuxA : ∀ (rem b cur : Nat), b + rem = base0.length →
      ∃ b1 c1, vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b cur rem = some (b1, c1) := by
    intro rem; induction rem with
    | zero => intro _ _ _; exact ⟨[], [], rfl⟩
    | succ r ih =>
      intro b cur hbr
      obtain ⟨cs, hcs⟩ := hOneOk b (by omega) cur
      obtain ⟨b1, c1, hrec⟩ := ih (b + 1) (cur + cs.length) (by omega)
      exact ⟨{ base0.getD b default with stackFirst := cur, stackLen := cs.length } :: b1,
        cs ++ c1, by unfold vkCad3dLiftAllStacksAux; dsimp only; rw [hcs]; dsimp only; rw [hrec]⟩
  exact hAuxA base0.length 0 0 (Nat.zero_add _)

public theorem vca_map_getD_eq {α β : Type} [Inhabited α] [Inhabited β]
    (l : List α) (f : α → β) (b : Nat) (hb : b < l.length) :
    (l.map f).getD b default = f (l.getD b default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hb),
      List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl

public theorem vca_div2_le (x n : Nat) (h : x < 2 * n + 1) : x / 2 ≤ n := by omega

public theorem vca_mid_idx_lt (sp n : Nat) (h1 : 0 < sp) (h2 : sp % 2 = 0)
    (h3 : sp + 1 < 2 * n + 1) : sp / 2 - 1 < n ∧ sp / 2 < n ∧ sp / 2 - 1 < sp / 2 := by
  omega

public theorem vca_ratPt3_q2 (xQ yQ zQ : Int) (q : Nat) (hq : q = 2) :
    vkCad3dRatPt3ToPt3 { xQ := xQ, yQ := yQ, zQ := zQ, q := q } =
      (CReal.ofRat (xQ : Rat) / (2 : CReal),
       CReal.ofRat (yQ : Rat) / (2 : CReal),
       CReal.ofRat (zQ : Rat) / (2 : CReal)) := by
  subst hq; rfl

public theorem vca_planar_samp_bounds {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let w := vcaPlanarWitness hPair
    ∀ (b : Nat) (hbs : b < samps.length),
      let sm := samps[b]'hbs
      sm.dim2 ≤ 2 ∧ sm.fiberIdx / 2 ≤ w.xEv.length ∧
      (sm.fiberIdx % 2 = 0 → sm.yPos / 2 ≤ (w.ySec sm.fiberIdx).length) := by
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let samps := (vkCad3dBuildBase2D fibers).2
  have hAll := vca_base2d_samps_bounds fibers
    (vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)).length
    (fun f hf => by
      have hdx : (fibers[f]'hf).dimX = 1 - f % 2 := (hFibAll.1.2.2.2.2 f hf).2.2.1
      have hyl : (fibers[f]'hf).yVals.length ≤ (vkCad3dSortDedupI64
          (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)).length := by
        rw [hFibAll.2.2.2.1 f hf]
        by_cases hodd : f % 2 = 1
        · simp only [hodd, ↓reduceIte, List.length_nil, Nat.zero_le]
        · simp only [hodd, ↓reduceIte]; exact Nat.le_refl _
      exact ⟨by omega, hyl⟩)
  have hWXLen : (vcaPlanarWitness hPair).xEv.length =
      (vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)).length := by
    rw [vca_planarWitness_xEv hPair, List.length_map]
  dsimp only; intro b hbs
  have hSmB := hAll (samps[b]'hbs) (List.getElem_mem hbs)
  have hFLe : (samps[b]'hbs).fiberIdx / 2 ≤ (vcaPlanarWitness hPair).xEv.length := by
    have h1 : fibers.length = 2 * (vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)).length + 1 :=
      hFibAll.2.1
    rw [hWXLen]; exact vca_div2_le _ _ (h1 ▸ hSmB.2.1)
  refine ⟨hSmB.1, hFLe, fun hEvF => ?_⟩
  have hne1 : (samps[b]'hbs).fiberIdx % 2 ≠ 1 := fun h => by rw [hEvF] at h; cases h
  have hYL : ((vcaPlanarWitness hPair).ySec (samps[b]'hbs).fiberIdx).length =
      (vkCad3dSortDedupI64
        (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)).length := by
    rw [vca_planarWitness_ySec hPair]; simp only [hne1, ↓reduceIte, List.length_map]
  rw [hYL]; exact vca_div2_le _ _ hSmB.2.2

private theorem vca_planar_cell_mid_nonzero {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB)
    (b : Nat)
    (hbs : b < (vkCad3dBuildBase2D
      (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.length)
    (hDim2 : ((vkCad3dBuildBase2D
      (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2[b]'hbs).dim2 = 2)
    (m : Nat)
    (hm1 : m - 1 < (vkCad3dSortDedupZRoots
      (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)).length)
    (hm2 : m < (vkCad3dSortDedupZRoots
      (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)).length)
    (hmPos : 0 < m) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zRoots := vkCad3dSortDedupZRoots
      (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
    let sm := samps[b]'hbs
    let pt : VkCad3dRatPt3Model :=
      { xQ := sm.sxQ, yQ := sm.syQ,
        zQ := (zRoots[m - 1]'hm1).zVal + (zRoots[m]'hm2).zVal, q := sm.q }
    ∀ s ∈ solA.surfs ++ solB.surfs, vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) ≠ (0 : CReal) := by
  have hBI := vca_planar_base_samples_in_region hPair b hbs
  have hSB := vca_planar_samp_bounds hPair b hbs
  have hReg := hBI.2.2.2.2.2 hDim2
  have hZStrict := vkCad3d_sort_dedup_zroots_strict
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  have hMidZ :=
    vca_half_between _ _ (hZStrict.2.2.2 (m - 1) m hm1 hm2 (Nat.sub_lt hmPos Nat.zero_lt_one))
  dsimp only
  rw [vca_ratPt3_q2 _ _ _ _ hBI.1]
  exact vca_planar_open_box_no_zero hPair _ _ m _ hSB.2.1 (hSB.2.2 hReg.1) (Nat.le_of_lt hm2) hReg
    (fun _ _ => hMidZ.1) (fun _ => hMidZ.2)

public theorem vca_planar_lift_all_some {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let base0 := (vkCad3dBuildBase2D fibers).1
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    (∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb)) ∧
    ∃ base1 cells,
      vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (base1, cells) := by
  have hPair0 := hPair
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair0
  have hBaseInfo := vca_planar_base_samples_in_region hPair0
  obtain ⟨hSolA, hSolB, _, _, hPlA, hPlB, hNoSlA, hNoSlB, _, _, _, _, _, hMaxZ, _, _, _, _, _, _⟩ :=
    hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let zRoots :=
    vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  have hZStrict := vkCad3d_sort_dedup_zroots_strict
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  have hZAt : ∀ sm : VkCad3dBaseSample2DModel,
      (vkCad3dSolveZStackAuto solA solB sm).roots = if sm.dim2 < 2 then [] else zRoots := by
    intro sm; unfold vkCad3dSolveZStackAuto; split
    · rfl
    · rw [vkCad3d_collect_cell_z_indep hPlA hNoSlA sm.sxQ sm.syQ 0 0,
        vkCad3d_collect_cell_z_indep hPlB hNoSlB sm.sxQ sm.syQ 0 0]
  have hZValid : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb) :=
    vca_zstack_valid_of_roots samps zStacks zRoots (List.length_map _)
      (fun b hb => by simp only [zStacks, List.getElem_map]; exact hZAt _)
      hMaxZ
      (fun i hi => by
        have hProps : vkCad3dInZRoot (zRoots[i]'hi).zVal ∧ (zRoots[i]'hi).surfId < 2 ^ 32 :=
          (List.mem_append.mp (hZStrict.2.1 (zRoots[i]'hi) (List.getElem_mem hi))).elim
            (vkCad3d_collect_cell_z_props hPlA hNoSlA 0 0 _)
            (vkCad3d_collect_cell_z_props hPlB hNoSlB 0 0 _)
        exact ⟨hProps.1, hProps.2, fun hp =>
          hZStrict.2.2.2 (i - 1) i (Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hi) hi
            (Nat.sub_lt hp Nat.zero_lt_one)⟩)
  have hDimLe2All := vca_base2d_samps_bounds fibers
    (vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)).length
    (fun f hf => by
      have hdx : (fibers[f]'hf).dimX = 1 - f % 2 := (hFibAll.1.2.2.2.2 f hf).2.2.1
      have hyl : (fibers[f]'hf).yVals.length ≤ (vkCad3dSortDedupI64
          (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)).length := by
        rw [hFibAll.2.2.2.1 f hf]
        by_cases hodd : f % 2 = 1
        · simp only [hodd, ↓reduceIte, List.length_nil, Nat.zero_le]
        · simp only [hodd, ↓reduceIte]; exact Nat.le_refl _
      exact ⟨by omega, hyl⟩)
  refine ⟨hZValid, vca_lift_all_some_gen hSolA hSolB hNoSlA hNoSlB base0 samps zStacks zRoots
    (vca_buildBase2D_len_eq fibers) (List.length_map _)
    (fun b hbs => by
      rw [vca_map_getD_eq samps (vkCad3dSolveZStackAuto solA solB) b hbs]; exact hZAt _)
    (fun b hbs => (hDimLe2All _ (List.getElem_mem hbs)).1)
    hZValid hZStrict.2.2.2
    (fun b hbs => by
      have hBI := hBaseInfo b hbs
      exact ⟨hBI.1, hBI.2.1, hBI.2.2.1, hBI.2.2.2.1, hBI.2.2.2.2.1⟩)
    (fun b hbs hDim2 m hm1 hm2 hmPos =>
      vca_planar_cell_mid_nonzero hPair0 b hbs hDim2 m hm1 hm2 hmPos)⟩

private theorem vca_lift_all_bounds (solA solB : VkabSolidDescModel)
    (base0 : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel) (zMax : Nat)
    (hRle : ∀ b, b < base0.length → (zStacks.getD b default).roots.length ≤ zMax) :
    ∀ (rem b cur : Nat) (b1 : List AtotalBaseCell2DModel) (c1 : List AtotalCadCell3Model),
      b + rem = base0.length →
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b cur rem = some (b1, c1) →
      c1.length ≤ rem * (2 * zMax + 1) ∧
      b1.map (·.dim2) = (base0.drop b).map (·.dim2) ∧
      (∀ x ∈ b1, x.stackLen / 2 ≤ zMax)
  | 0, b, _, b1, c1, hbr, h => by
    unfold vkCad3dLiftAllStacksAux at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.zero_le _, by rw [List.drop_of_length_le (by omega : base0.length ≤ b)],
      fun _ hx => by simp at hx⟩
  | r + 1, b, cur, b1, c1, hbr, h => by
    unfold vkCad3dLiftAllStacksAux at h; dsimp only at h
    cases h1 : vkCad3dLiftOneStack solA solB (samps.getD b default)
        (zStacks.getD b default) b cur with
    | none => rw [h1] at h; cases h
    | some cs =>
      rw [h1] at h; dsimp only at h
      cases h2 : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
          (b + 1) (cur + cs.length) r with
      | none => rw [h2] at h; cases h
      | some pr =>
        rw [h2] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hCsLen := vca_lift_stack_len solA solB (samps.getD b default)
          (zStacks.getD b default).roots b cur _ 0 cs h1
        have hRb := hRle b (by omega)
        have hrec := vca_lift_all_bounds solA solB base0 samps zStacks zMax hRle
          r (b + 1) (cur + cs.length) pr.1 pr.2 (by omega) h2
        refine ⟨?_, ?_, ?_⟩
        · rw [List.length_append, hCsLen]
          have : (r + 1) * (2 * zMax + 1) = (2 * zMax + 1) + r * (2 * zMax + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
        · have hLtB : b < base0.length := by omega
          rw [List.drop_eq_getElem_cons hLtB, List.map_cons, List.map_cons]
          congr 1
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLtB]; rfl
          · exact hrec.2.1
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
          · dsimp only; omega
          · exact hrec.2.2 x hxr

public theorem vca_planar_complex_bounds {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB)
    {base1 : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    (hLiftEq :
      let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
      let fibers := vkCad3dBuildAutonomousFibers solA solB evs
      let base0 := (vkCad3dBuildBase2D fibers).1
      let samps := (vkCad3dBuildBase2D fibers).2
      let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
      vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (base1, cells)) :
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
    cells.length ≤ atotalMaxCells ∧
    adjs.length ≤ atotalMaxAdjs ∧
    sheets.length ≤ atotalMaxSheets := by
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  obtain ⟨_, _, _, _, hPlA, hPlB, hNoSlA, hNoSlB, hxPos, _, _, _, _, _,
    _, hMaxC, hMaxA, hMaxS, _, _⟩ := hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
  let yInts := vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  let zRoots :=
    vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  have hLenS : base0.length = samps.length := vca_base2d_lengths fibers 0 0
  have hZLen : zStacks.length = base0.length := by simp [zStacks, hLenS]
  have hZAt : ∀ sm : VkCad3dBaseSample2DModel,
      (vkCad3dSolveZStackAuto solA solB sm).roots = if sm.dim2 < 2 then [] else zRoots := by
    intro sm; unfold vkCad3dSolveZStackAuto; split
    · rfl
    · rw [vkCad3d_collect_cell_z_indep hPlA hNoSlA sm.sxQ sm.syQ 0 0,
        vkCad3d_collect_cell_z_indep hPlB hNoSlB sm.sxQ sm.syQ 0 0]
  have hRle : ∀ b, b < base0.length → (zStacks.getD b default).roots.length ≤ zRoots.length := by
    intro b hb
    have hbz : b < zStacks.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbz]
    simp only [Option.getD_some, zStacks, List.getElem_map, hZAt]
    by_cases hd : (samps[b]'(by omega)).dim2 < 2
    · simp only [hd, ↓reduceIte, List.length_nil, Nat.zero_le]
    · simp only [hd, ↓reduceIte]; exact Nat.le_refl _
  have hLP := vca_lift_all_bounds solA solB base0 samps zStacks zRoots.length hRle
    base0.length 0 0 base1 cells (Nat.zero_add _) hLiftEq
  have hBaseLe : base0.length ≤ (2 * xInts.length + 1) * (2 * yInts.length + 1) := by
    have hAuxB : ∀ (fs : List VkCad3dFiber2DInModel) (fi bs : Nat),
        (∀ f ∈ fs, f.yVals.length ≤ yInts.length) →
        (vkCad3dBuildBase2DAux fs fi bs).1.length ≤ fs.length * (2 * yInts.length + 1) := by
      intro fs; induction fs with
      | nil => intro _ _ _; simp [vkCad3dBuildBase2DAux]
      | cons a r ih =>
        intro fi bs hAll
        simp only [vkCad3dBuildBase2DAux, List.length_append, List.length_map, List.length_range,
          List.length_cons]
        have h1 := ih (fi + 1) (bs + (2 * a.yVals.length + 1))
          (fun f hf => hAll f (List.mem_cons_of_mem a hf))
        have h2 := hAll a (List.mem_cons_self ..)
        have h3 : (r.length + 1) * (2 * yInts.length + 1) =
            (2 * yInts.length + 1) + r.length * (2 * yInts.length + 1) := by grind
        omega
    have := hAuxB fibers 0 0 (fun fi hfi => by
      obtain ⟨f, hf, rfl⟩ := List.mem_iff_getElem.mp hfi
      rw [hFibAll.2.2.2.1 f hf]
      by_cases ho : f % 2 = 1
      · simp [ho]
      · simp only [ho, ↓reduceIte]; exact Nat.le_refl _)
    rwa [hFibAll.2.1] at this
  have hMaxC' : (2 * xInts.length + 1) * (2 * yInts.length + 1) * (2 * zRoots.length + 1) ≤
      atotalMaxCells := hMaxC
  have hMaxA' : 2 * ((xInts.length + 1) * (yInts.length + 1) * zRoots.length) ≤
      atotalMaxAdjs := hMaxA
  have hMaxS' : (xInts.length + 1) * (yInts.length + 1) * zRoots.length ≤
      atotalMaxSheets := hMaxS
  have hCellsB : cells.length ≤ atotalMaxCells :=
    Nat.le_trans hLP.1 (Nat.le_trans (Nat.mul_le_mul_right _ hBaseLe) hMaxC')
  have hCountDim2 : (base1.filter fun bc => decide (bc.dim2 = 2)).length ≤
      (xInts.length + 1) * (yInts.length + 1) := by
    have hF : ∀ (l1 l2 : List AtotalBaseCell2DModel), l1.map (·.dim2) = l2.map (·.dim2) →
        (l1.filter fun bc => decide (bc.dim2 = 2)).length =
          (l2.filter fun bc => decide (bc.dim2 = 2)).length := by
      intro l1; induction l1 with
      | nil => intro l2 hm; cases l2; rfl; simp at hm
      | cons a r ih =>
        intro l2 hm; cases l2 with
        | nil => simp at hm
        | cons b s =>
          simp only [List.map_cons, List.cons.injEq] at hm
          simp only [List.filter_cons, hm.1]; split <;> simp [ih s hm.2]
    rw [hF base1 base0 (by simpa using hLP.2.1)]
    have hEven : ∀ n : Nat,
        ((List.range n).filter fun j => decide (1 - j % 2 = 1)).length ≤ (n + 1) / 2 := by
      intro n; induction n with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.filter_append, List.length_append]
        simp only [List.filter_cons, List.filter_nil]
        by_cases h1 : 1 - m % 2 = 1
        · simp only [h1, decide_true, ↓reduceIte, List.length_cons, List.length_nil]
          have hmEven : m % 2 = 0 := by omega
          omega
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
          omega
    have hCountB0 : ∀ (fs : List VkCad3dFiber2DInModel) (fi bs : Nat),
        (∀ f ∈ fs, f.dimX ≤ 1 ∧ f.yVals.length ≤ yInts.length) →
        ((vkCad3dBuildBase2DAux fs fi bs).1.filter fun bc => decide (bc.dim2 = 2)).length ≤
          (fs.filter fun f => decide (f.dimX = 1)).length * (yInts.length + 1) := by
      intro fs; induction fs with
      | nil => intro _ _ _; simp [vkCad3dBuildBase2DAux]
      | cons a r ih =>
        intro fi bs ha; have ha0 := ha a (List.mem_cons_self ..)
        simp only [vkCad3dBuildBase2DAux, List.filter_append, List.length_append, List.filter_cons]
        have hrec := ih (fi + 1) (bs + (2 * a.yVals.length + 1))
          (fun f hf => ha f (List.mem_cons_of_mem a hf))
        by_cases hdx : a.dimX = 1
        · simp only [hdx, decide_true, ↓reduceIte, List.length_cons]
          have hRange : (((List.range (2 * a.yVals.length + 1)).map fun j =>
              ({ baseId := bs + j, dim2 := 1 + (1 - j % 2), stackFirst := 0, stackLen := 1,
                 cad2dCell := bs + j, flags := atotalFlagActive, pad := 0 :
                 AtotalBaseCell2DModel })).filter fun bc => decide (bc.dim2 = 2)).length ≤
              a.yVals.length + 1 := by
            rw [List.filter_map]; simp only [Function.comp_def, List.length_map]
            have hEq : ((List.range (2 * a.yVals.length + 1)).filter fun j =>
                decide (1 + (1 - j % 2) = 2)) =
                ((List.range (2 * a.yVals.length + 1)).filter fun j =>
                  decide (1 - j % 2 = 1)) := by
              congr 1; funext j; by_cases hj : j % 2 = 0
              · simp [hj]
              · have : j % 2 = 1 := by omega
                simp [this]
            rw [hEq]; have := hEven (2 * a.yVals.length + 1); omega
          have : ((r.filter fun f => decide (f.dimX = 1)).length + 1) * (yInts.length + 1) =
              (yInts.length + 1) +
              (r.filter fun f => decide (f.dimX = 1)).length * (yInts.length + 1) := by grind
          omega
        · have hdx0 : a.dimX = 0 := by omega
          simp only [hdx0, show decide ((0 : Nat) = 1) =
            false from rfl, Bool.false_eq_true, ↓reduceIte]
          have hZero : (((List.range (2 * a.yVals.length + 1)).map fun j =>
              ({ baseId := bs + j, dim2 := 0 + (1 - j % 2), stackFirst := 0, stackLen := 1,
                 cad2dCell := bs + j, flags := atotalFlagActive, pad := 0 :
                 AtotalBaseCell2DModel })).filter fun bc => decide (bc.dim2 = 2)).length = 0 := by
            rw [List.filter_map]; simp only [Function.comp_def, List.length_map]
            rw [List.filter_eq_nil_iff.mpr (fun j _ => by simp only [decide_eq_true_eq]; omega)]
            rfl
          rw [hZero, Nat.zero_add]; exact hrec
    have hFibC : (fibers.filter fun f => decide (f.dimX = 1)).length ≤ xInts.length + 1 := by
      have hxPos' : 0 < xInts.length := hxPos
      have hXne : xInts.isEmpty = false := by
        cases hx : xInts with | nil => rw [hx] at hxPos'; simp at hxPos' | cons _ _ => rfl
      have hFibDef : fibers = (List.range (2 * xInts.length + 1)).map fun f =>
          ({ sxQ := vkCad3dAutoFiberSxQ xInts f, dimX := 1 - f % 2,
             yVals := if f % 2 = 1 then []
               else vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA (vkCad3dAutoFiberSxQ xInts f) ++
                 vkCad3dCollectFiberY solB (vkCad3dAutoFiberSxQ xInts f)) } :
             VkCad3dFiber2DInModel) := by
        unfold fibers vkCad3dBuildAutonomousFibers; dsimp only; rw [hXne]; rfl
      rw [hFibDef, List.filter_map]; simp only [Function.comp_def, List.length_map]
      have := hEven (2 * xInts.length + 1); omega
    exact Nat.le_trans (hCountB0 fibers 0 0 (fun f hf => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
      refine ⟨by have hdx := (hFibAll.1.2.2.2.2 i hi).2.2.1; rw [hdx]; omega, ?_⟩
      rw [hFibAll.2.2.2.1 i hi]
      by_cases ho : i % 2 = 1
      · simp [ho]
      · simp only [ho, ↓reduceIte]; exact Nat.le_refl _))
      (Nat.mul_le_mul_right _ hFibC)
  have hAdjsLe : (base1.flatMap vkCad3dSecAdjsForBase).length ≤
      2 * ((base1.filter fun bc => decide (bc.dim2 = 2)).length * zRoots.length) := by
    have hG : ∀ l : List AtotalBaseCell2DModel, (∀ bc ∈ l, bc.stackLen / 2 ≤ zRoots.length) →
        (l.flatMap vkCad3dSecAdjsForBase).length ≤
          2 * ((l.filter fun bc => decide (bc.dim2 = 2)).length * zRoots.length) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a r ih =>
        intro ha; simp only [List.flatMap_cons, List.length_append, List.filter_cons]
        have hrec := ih (fun bc hbc => ha bc (List.mem_cons_of_mem a hbc))
        have ha0 := ha a (List.mem_cons_self ..)
        by_cases hd2 : a.dim2 = 2
        · have hSecLen : (vkCad3dSecAdjsForBase a).length = 2 * (a.stackLen / 2) := by
            unfold vkCad3dSecAdjsForBase; simp only [hd2, ↓reduceIte, List.length_flatMap,
              List.length_cons, List.length_nil]
            have hSum2 : ∀ n : Nat, ((List.range n).map fun _ => 0 + 1 + 1).sum = 2 * n := by
              intro n; induction n with
              | zero => simp
              | succ m ihm =>
                rw [List.range_succ, List.map_append, List.sum_append]; simp [ihm]; omega
            exact hSum2 _
          simp only [hd2, decide_true, ↓reduceIte, List.length_cons]
          rw [hSecLen]
          have hMul : ((r.filter fun bc => decide (bc.dim2 = 2)).length + 1) * zRoots.length =
              zRoots.length + (r.filter fun bc => decide (bc.dim2 = 2)).length * zRoots.length := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hMul2 : 2 * (zRoots.length + (r.filter fun bc => decide (bc.dim2 =
            2)).length * zRoots.length) =
              2 * zRoots.length + 2 * ((r.filter fun bc => decide (bc.dim2 =
                2)).length * zRoots.length) :=
            Nat.mul_add ..
          rw [hMul, hMul2]; exact Nat.add_le_add (Nat.mul_le_mul_left 2 ha0) hrec
        · have hSecLen : (vkCad3dSecAdjsForBase a).length = 0 := by
            unfold vkCad3dSecAdjsForBase; simp only [hd2, ↓reduceIte, List.length_nil]
          simp only [hd2, decide_false, Bool.false_eq_true, ↓reduceIte, hSecLen, Nat.zero_add]
          exact hrec
    exact hG base1 hLP.2.2
  have hSheetsLe : (vkCad3dBuildSecSheetsAux cells base1 0).length ≤
      (base1.filter fun bc => decide (bc.dim2 = 2)).length * zRoots.length := by
    have hG : ∀ (l : List AtotalBaseCell2DModel) (st : Nat),
        (∀ bc ∈ l, bc.stackLen / 2 ≤ zRoots.length) →
        (vkCad3dBuildSecSheetsAux cells l st).length ≤
          (l.filter fun bc => decide (bc.dim2 = 2)).length * zRoots.length := by
      intro l; induction l with
      | nil => intro _ _; simp [vkCad3dBuildSecSheetsAux]
      | cons a r ih =>
        intro st ha; simp only [vkCad3dBuildSecSheetsAux, List.length_append, List.filter_cons]
        have hrec := ih (st + (vkCad3dSecSheetsForBase cells a st).length)
          (fun bc hbc => ha bc (List.mem_cons_of_mem a hbc))
        have ha0 := ha a (List.mem_cons_self ..)
        by_cases hd2 : a.dim2 = 2
        · have hSecLen : (vkCad3dSecSheetsForBase cells a st).length = a.stackLen / 2 := by
            unfold vkCad3dSecSheetsForBase
            simp only [hd2, ↓reduceIte, List.length_map, List.length_range]
          simp only [hd2, decide_true, ↓reduceIte, List.length_cons]
          have hMul : ((r.filter fun bc => decide (bc.dim2 = 2)).length + 1) * zRoots.length =
              zRoots.length + (r.filter fun bc => decide (bc.dim2 = 2)).length * zRoots.length := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [hMul]; exact Nat.add_le_add (hSecLen ▸ ha0) hrec
        · have hSecLen : (vkCad3dSecSheetsForBase cells a st).length = 0 := by
            unfold vkCad3dSecSheetsForBase; simp only [hd2, ↓reduceIte, List.length_nil]
          simp only [hd2, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hSecLen, Nat.zero_add]; simpa only [hSecLen] using hrec
    exact hG base1 0 hLP.2.2
  unfold vkCad3dBuildAdjsAndSheets; dsimp only
  simp only [List.map_nil, List.append_nil, List.length_nil, List.range_zero]
  exact ⟨hCellsB,
    Nat.le_trans hAdjsLe (Nat.le_trans (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ hCountDim2)) hMaxA'),
    Nat.le_trans hSheetsLe (Nat.le_trans (Nat.mul_le_mul_right _ hCountDim2) hMaxS')⟩


/-! ## 2. `#assert_std3` Guards on Exported Planar Helpers -/

#assert_std3 vca_ofRat_lt_iff
#assert_std3 vca_zero_lt_one
#assert_std3 vca_mul_lt_left
#assert_std3 vca_mul_lt_right
#assert_std3 vca_buildBase2D_len_eq
#assert_std3 vca_lift_stack_len
#assert_std3 vcaPlanarWitness
#assert_std3 vca_planarWitness_xEv
#assert_std3 vca_planarWitness_ySec
#assert_std3 vca_planarWitness_zSec
#assert_std3 vca_sub_sign_iff
#assert_std3 vca_getElem_map_eq
#assert_std3 vca_getElem_congr
#assert_std3 vca_getD_eq_getElem
#assert_std3 vca_dim2_from_meta
#assert_std3 vca_half_between
#assert_std3 vca_planar_base_samples_in_region
#assert_std3 vca_planar_open_box_no_zero
#assert_std3 vca_map_getD_eq
#assert_std3 vca_div2_le
#assert_std3 vca_mid_idx_lt
#assert_std3 vca_ratPt3_q2
#assert_std3 vca_planar_samp_bounds
#assert_std3 vca_planar_lift_all_some
#assert_std3 vca_planar_complex_bounds

end LeanQbe.T.Examples.BRep.Proofs
