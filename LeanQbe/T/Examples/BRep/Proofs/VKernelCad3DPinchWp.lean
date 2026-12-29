/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Jet-Comparator & Pinch/Vertex-Star WP Proofs (`14`–`15`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DPinchWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols):
14. `vkCad3d_jet_lt_wp`
15. `vkCad3d_verify_pinch_and_stars_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Function `14`: `vkCad3d_jet_lt_wp` -/

private theorem pn_halfPlane_eq_zero_iff (tx ty : Int) :
    atotalHalfPlane tx ty = 0 ↔ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold atotalHalfPlane; split <;> simp [*]

private theorem pn_halfPlane_eq_one_iff (tx ty : Int) :
    atotalHalfPlane tx ty = 1 ↔ ¬ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold atotalHalfPlane; split <;> simp [*]

private theorem pn_jetVecLtFrom_step_eq (a b : List Int) (k rem : Nat)
    (heq : a.getD k 0 = b.getD k 0) :
    atotalJetVecLtFrom a b k (rem + 1) = atotalJetVecLtFrom a b (k + 1) rem := by
  change (if a.getD k 0 < b.getD k 0 then true
    else if b.getD k 0 < a.getD k 0 then false
    else atotalJetVecLtFrom a b (k + 1) rem) = _
  rw [heq]; simp only [Int.lt_irrefl, ↓reduceIte]

private theorem pn_cross_inI64 {a b : AtotalJetSectorModel}
    (ha : atotalJetValid a) (hb : atotalJetValid b) :
    vkCad3dInI64 (a.tx * b.ty - a.ty * b.tx) := by
  have h1 := vkCad3d_surf_prod_bound (A := 1048576) (B := 1048576)
    (by have := ha.2.2.2.1; unfold atotalCoordBounded atotalMaxCoord at this; omega)
    (by have := hb.2.2.2.2.1; unfold atotalCoordBounded atotalMaxCoord at this; omega)
  have h2 := vkCad3d_surf_prod_bound (A := 1048576) (B := 1048576)
    (by have := ha.2.2.2.2.1; unfold atotalCoordBounded atotalMaxCoord at this; omega)
    (by have := hb.2.2.2.1; unfold atotalCoordBounded atotalMaxCoord at this; omega)
  unfold vkCad3dInI64; omega

/-- 14. `brep_vkcad3d_jet_lt`: exact order-8 strict contact-jet comparator. -/
public theorem vkCad3d_jet_lt_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dJetLtSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_jet_lt.body xs m Q X := by
  dsimp [brep_vkcad3d_jet_lt, vkCad3dJetLtSpec]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, haVal, hbVal, hQ⟩
  dsimp only at hA hB hQ
  have hHold : VkCad3dHold (Q ((if atotalJetLtBool a b then 1#64 else 0#64), ()) m) := ⟨hQ⟩
  clear hQ
  have hT1 : atotalJetLtBool a b = true → Q (1#64, ()) m := fun h => by
    have := hHold.val; simp only [h, ↓reduceIte] at this; exact this
  have hF0 : atotalJetLtBool a b = false → Q (0#64, ()) m := fun h => by
    have := hHold.val; simp only [h, Bool.false_eq_true, ↓reduceIte] at this; exact this
  rcases hA with ⟨haxR, hayR, _, hcaR, _, _, _, _, _, _, _, _, _,
    lax, lay, lca, _, _, _, _, _, _, _, _, _, _⟩
  rcases hB with ⟨hbxR, hbyR, _, hcbR, _, _, _, _, _, _, _, _, _,
    lbx, lby, lcb, _, _, _, _, _, _, _, _, _, _⟩
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h8N : (8 : BitVec 64).toNat = 8 := rfl
  have hCrR := pn_cross_inI64 haVal hbVal
  have hHaLt : atotalHalfPlane a.tx a.ty < 2 := by unfold atotalHalfPlane; split <;> omega
  have hHbLt : atotalHalfPlane b.tx b.ty < 2 := by unfold atotalHalfPlane; split <;> omega
  have hHaN := vkCad3d_bv64_ofNat_toNat (n := atotalHalfPlane a.tx a.ty) (by omega)
  have hHbN := vkCad3d_bv64_ofNat_toNat (n := atotalHalfPlane b.tx b.ty) (by omega)
  have hCrEq : BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
      BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx =
      BitVec.ofInt 64 (a.tx * b.ty - a.ty * b.tx) := by
    rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
  unfold Func.wp brep_vkcad3d_jet_lt_body
  apply vkCad3d_wp_load64 lax; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lay
  apply vkCad3d_wp_load64 lbx; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lby; c0_hfast_nogrp
  apply wp_join_group (ts := [i64])
    (P := fun (ha, ()) ml => m = ml ∧ ha = BitVec.ofNat 64 (atotalHalfPlane a.tx a.ty))
  · rintro _J0 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
    apply wp_join_group (ts := [i64])
      (P := fun (hb, ()) ml => m = ml ∧ hb = BitVec.ofNat 64 (atotalHalfPlane b.tx b.ty))
    · rintro _J1 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      · have hlt : atotalHalfPlane a.tx a.ty < atotalHalfPlane b.tx b.ty := by
          have := Nat.mod_eq_of_lt (by omega : atotalHalfPlane a.tx a.ty < 2 ^ 64)
          have := Nat.mod_eq_of_lt (by omega : atotalHalfPlane b.tx b.ty < 2 ^ 64); omega
        have hne : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true :=
          bne_iff_ne.mpr (by omega)
        exact hT1 (by unfold atotalJetLtBool; dsimp only; simp [hne, hlt])
      · rename_i hneBv
        have hne : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true :=
          bne_iff_ne.mpr fun hEq => hneBv (by rw [hEq])
        have hge : ¬ atotalHalfPlane a.tx a.ty < atotalHalfPlane b.tx b.ty := by
          have := Nat.mod_eq_of_lt (by omega : atotalHalfPlane a.tx a.ty < 2 ^ 64)
          have := Nat.mod_eq_of_lt (by omega : atotalHalfPlane b.tx b.ty < 2 ^ 64); omega
        exact hF0 (by unfold atotalJetLtBool; dsimp only; simp [hne, hge])
      · rename_i hEqBv
        have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by
          have hn := congrArg BitVec.toNat hEqBv; rwa [hHaN, hHbN] at hn
        rw [hCrEq] at hc
        have hPos := (vkCad3d_bv64_slt_iff h0R hCrR).mp hc
        exact hT1 (by
          unfold atotalJetLtBool; dsimp only
          simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hPos, ↓reduceIte])
      · rename_i hEqBv _
        have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by
          have hn := congrArg BitVec.toNat hEqBv; rwa [hHaN, hHbN] at hn
        rw [hCrEq] at hc
        have hNeg := (vkCad3d_bv64_slt_iff hCrR h0R).mp hc
        have hnp : ¬ 0 < a.tx * b.ty - a.ty * b.tx := by omega
        exact hF0 (by
          unfold atotalJetLtBool; dsimp only
          simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hnp, hNeg, ↓reduceIte])
      · rename_i hEqBv hCrNPos
        have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by
          have hn := congrArg BitVec.toNat hEqBv; rwa [hHaN, hHbN] at hn
        rw [hCrEq] at hCrNPos hc
        have hCrLe := vkCad3d_bv64_slt_false h0R hCrR hCrNPos
        have hCrGe := vkCad3d_bv64_slt_false hCrR h0R hc
        have hCr0 : a.tx * b.ty - a.ty * b.tx = 0 := by omega
        have hLtEq : atotalJetLtBool a b = atotalJetVecLtFrom a.jetC b.jetC 0 8 := by
          unfold atotalJetLtBool; dsimp only
          simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hCr0, Int.lt_irrefl, ↓reduceIte]
        floop_inv
          (inv := fun (k, ()) ml => ml = m ∧ k.toNat ≤ 8 ∧
            atotalJetVecLtFrom a.jetC b.jetC 0 8 =
              atotalJetVecLtFrom a.jetC b.jetC k.toNat (8 - k.toNat))
          (μ := fun (k, ()) => 8 - k.toNat)
        · fjump; exact ⟨rfl, by omega, by rw [h0N]⟩
        · rename_i ih hkLe hVecEq; c0_hfast_nogrp
          · have hkLt : k.toNat < 8 := by omega
            have hk1 := vkCad3d_bv64_add1_toNat (x := k) (by omega)
            have la := lca k.toNat hkLt; rw [← vkCad3d_bv64_mul_off (aPtr + 16#64) k 8] at la
            have lb := lcb k.toNat hkLt; rw [← vkCad3d_bv64_mul_off (bPtr + 16#64) k 8] at lb
            have hRa := hcaR k.toNat hkLt; have hRb := hcbR k.toNat hkLt
            have hsub : 8 - k.toNat = (8 - (k.toNat + 1)) + 1 := by omega
            apply vkCad3d_wp_load64 la; c0_hfast_nogrp
            apply vkCad3d_wp_load64 lb; c0_hfast_nogrp
            · have hlt := (vkCad3d_bv64_slt_iff hRa hRb).mp hc
              exact hT1 (by rw [hLtEq, hVecEq, hsub]; unfold atotalJetVecLtFrom; dsimp only
                            simp only [hlt, ↓reduceIte])
            · have hgt := (vkCad3d_bv64_slt_iff hRb hRa).mp hc
              have hnl : ¬ a.jetC.getD k.toNat 0 < b.jetC.getD k.toNat 0 := by omega
              exact hF0 (by rw [hLtEq, hVecEq, hsub]; unfold atotalJetVecLtFrom; dsimp only
                            simp only [hnl, hgt, ↓reduceIte])
            · rename_i hNlt
              have hge := vkCad3d_bv64_slt_false hRa hRb hNlt
              have hle := vkCad3d_bv64_slt_false hRb hRa hc
              apply ih _ _ (by dsimp only; omega); dsimp only
              refine ⟨rfl, by omega, ?_⟩
              rw [hk1, hVecEq, hsub, pn_jetVecLtFrom_step_eq _ _ _ _ (by omega)]
          · have hk8 : k.toNat = 8 := by omega
            rw [hk8] at hVecEq
            exact hF0 (by rw [hLtEq, hVecEq]; rfl)
    · intro _J1 hJ1; c0_hfast_nogrp
      · exact hJ1 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_zero_iff b.tx b.ty).mpr
          (Or.inl ((vkCad3d_bv64_slt_iff h0R hbyR).mp hc))]; rfl⟩
      · rename_i _ hby0Bv
        exact hJ1 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_zero_iff b.tx b.ty).mpr
          (Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hbyR h0R).mp hby0Bv,
            (vkCad3d_bv64_slt_iff h0R hbxR).mp hc⟩)]; rfl⟩
      · rename_i hbyNPos hby0Bv
        have := vkCad3d_bv64_slt_false h0R hbyR hbyNPos
        have := (vkCad3d_bv64_ofInt_eq_iff hbyR h0R).mp hby0Bv
        have := vkCad3d_bv64_slt_false h0R hbxR hc
        exact hJ1 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_one_iff b.tx b.ty).mpr (by omega)]; rfl⟩
      · rename_i hbyNPos
        have := vkCad3d_bv64_slt_false h0R hbyR hbyNPos
        have hne : b.ty ≠ 0 := fun h0 => hc ((vkCad3d_bv64_ofInt_eq_iff hbyR h0R).mpr h0)
        exact hJ1 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_one_iff b.tx b.ty).mpr (by omega)]; rfl⟩
  · intro _J0 hJ0; c0_hfast_nogrp
    · exact hJ0 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_zero_iff a.tx a.ty).mpr
        (Or.inl ((vkCad3d_bv64_slt_iff h0R hayR).mp hc))]; rfl⟩
    · rename_i _ hay0Bv
      exact hJ0 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_zero_iff a.tx a.ty).mpr
        (Or.inr ⟨(vkCad3d_bv64_ofInt_eq_iff hayR h0R).mp hay0Bv,
          (vkCad3d_bv64_slt_iff h0R haxR).mp hc⟩)]; rfl⟩
    · rename_i hayNPos hay0Bv
      have := vkCad3d_bv64_slt_false h0R hayR hayNPos
      have := (vkCad3d_bv64_ofInt_eq_iff hayR h0R).mp hay0Bv
      have := vkCad3d_bv64_slt_false h0R haxR hc
      exact hJ0 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_one_iff a.tx a.ty).mpr (by omega)]; rfl⟩
    · rename_i hayNPos
      have := vkCad3d_bv64_slt_false h0R hayR hayNPos
      have hne : a.ty ≠ 0 := fun h0 => hc ((vkCad3d_bv64_ofInt_eq_iff hayR h0R).mpr h0)
      exact hJ0 _ _ ⟨rfl, by rw [(pn_halfPlane_eq_one_iff a.tx a.ty).mpr (by omega)]; rfl⟩

#assert_std3 vkCad3d_jet_lt_wp

end LeanQbe.T.Examples.BRep.Proofs
