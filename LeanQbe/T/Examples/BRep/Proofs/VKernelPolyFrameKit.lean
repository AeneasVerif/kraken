/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWfWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 ProfileProd & XformProd Bridge WP Proofs (`14`–`20`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `14`–`20`:
* `14`: `brep_vk_prof_copy_vs_wp`
* `15`: `brep_vk_prof_fill_topo_wp`
* `16`: `brep_vk_from_profile_prod_wp`
* `17`: `brep_vk_to_xform_in_wp`
* `18`: `brep_vk_xform_copy_vp_wp`
* `19`: `brep_vk_xform_copy_topo_wp`
* `20`: `brep_vk_from_xform_out_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Reusable `Eq mR` Framing & `vkPolyDec*` List-Set Helpers -/

public theorem vkPoly_sep_eq_weaken {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨mA, mB, hu, hdj, hA, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mA, mR, hu, hdj, hA, hRm⟩

public theorem vkPoly_load_eq {A : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64}
    (hm : (A ⋆ Eq mR) m) (hl : loadVal mR i64 a = some v) : loadVal m i64 a = some v :=
  loadVal_frame (by fperm hm : (Eq mR ⋆ A) m) hl

public theorem vkPoly_vertRo_frame {A : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {v : VkPolyVertModel}
    (hm : (A ⋆ Eq mR) m) (h : VkPolyVertRoAt p v mR) : VkPolyVertRoAt p v m := by
  rcases h with ⟨h1, h2, h3, h4, l1, l2, l3, l4⟩
  exact ⟨h1, h2, h3, h4, vkPoly_load_eq hm l1, vkPoly_load_eq hm l2,
    vkPoly_load_eq hm l3, vkPoly_load_eq hm l4⟩

public theorem vkPoly_shellRo_frame {A : Mem 64 → Prop} {mR m : Mem 64}
    {hdrPtr bufsPtr : BitVec 64} {sh : VkPolyShellModel} {caps : VkPolyCaps}
    (hm : (A ⋆ Eq mR) m) (h : VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) :
    VkPolyShellRoAt hdrPtr bufsPtr sh caps m := by
  rcases h with ⟨vP, sP, fP, lP, hP, hHdr, c1, c2, c3, c4, c5,
    lb0, lb1, lb2, lb3, lb4, lb5, lb6, lb7, lb8, lb9,
    lv, ls, lf, ll, lh, hV, hS, hF, hL, hH⟩
  rcases hHdr with ⟨u0, u1, u2, u3, u4, u5, u6, u7, k0, k1, k2, k3, k4, k5, k6, k7⟩
  refine ⟨vP, sP, fP, lP, hP,
    ⟨u0, u1, u2, u3, u4, u5, u6, u7, vkPoly_load_eq hm k0, vkPoly_load_eq hm k1,
      vkPoly_load_eq hm k2, vkPoly_load_eq hm k3, vkPoly_load_eq hm k4, vkPoly_load_eq hm k5,
      vkPoly_load_eq hm k6, vkPoly_load_eq hm k7⟩,
    c1, c2, c3, c4, c5, vkPoly_load_eq hm lb0, vkPoly_load_eq hm lb1, vkPoly_load_eq hm lb2,
    vkPoly_load_eq hm lb3, vkPoly_load_eq hm lb4, vkPoly_load_eq hm lb5, vkPoly_load_eq hm lb6,
    vkPoly_load_eq hm lb7, vkPoly_load_eq hm lb8, vkPoly_load_eq hm lb9,
    lv, ls, lf, ll, lh, fun i hi => vkPoly_vertRo_frame hm (hV i hi), ?_, ?_, ?_, ?_⟩
  · intro i hi; rcases hS i hi with ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, vkPoly_load_eq hm b0, vkPoly_load_eq hm b1,
      vkPoly_load_eq hm b2, vkPoly_load_eq hm b3, vkPoly_load_eq hm b4, vkPoly_load_eq hm b5,
      vkPoly_load_eq hm b6, vkPoly_load_eq hm b7⟩
  · intro i hi; rcases hF i hi with ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩
    exact ⟨a0, a1, a2, a3, vkPoly_load_eq hm b0, vkPoly_load_eq hm b1,
      vkPoly_load_eq hm b2, vkPoly_load_eq hm b3⟩
  · intro i hi; rcases hL i hi with ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩
    exact ⟨a0, a1, a2, a3, vkPoly_load_eq hm b0, vkPoly_load_eq hm b1,
      vkPoly_load_eq hm b2, vkPoly_load_eq hm b3⟩
  · intro i hi; rcases hH i hi with ⟨a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5⟩
    exact ⟨a0, a1, a2, a3, a4, a5, vkPoly_load_eq hm b0, vkPoly_load_eq hm b1,
      vkPoly_load_eq hm b2, vkPoly_load_eq hm b3, vkPoly_load_eq hm b4, vkPoly_load_eq hm b5⟩

public theorem vkPoly_getD_set_self (ws : List (BitVec 64)) {i : Nat} (hi : i < ws.length)
    (v : BitVec 64) : (ws.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_set_self]

public theorem vkPoly_getD_set_ne (ws : List (BitVec 64)) {i j : Nat} (hne : i ≠ j)
    (v : BitVec 64) : (ws.set i v).getD j 0#64 = ws.getD j 0#64 := by
  by_cases hj : j < ws.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hj,
        Option.getD_some, Option.getD_some, List.getElem_set_ne hne]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

public theorem vkPoly_decVert_set4 (ws : List (BitVec 64)) {i : Nat} (hi : 4 * i + 3 < ws.length)
    (w0 w1 w2 w3 : BitVec 64) :
    let ws' := (((ws.set (4 * i) w0).set (4 * i + 1) w1).set (4 * i + 2) w2).set (4 * i + 3) w3
    vkPolyDecVert ws' i = ⟨w0.toInt, w1.toInt, w2.toInt, w3.toInt⟩ ∧
    ∀ k, k ≠ i → vkPolyDecVert ws' k = vkPolyDecVert ws k := by
  refine ⟨?_, fun k hne => ?_⟩
  · unfold vkPolyDecVert
    simp only [vkPoly_getD_set_self, vkPoly_getD_set_ne, List.length_set,
      show 4 * i + 3 ≠ 4 * i by omega, show 4 * i + 2 ≠ 4 * i by omega,
      show 4 * i + 1 ≠ 4 * i by omega, show 4 * i + 3 ≠ 4 * i + 1 by omega,
      show 4 * i + 2 ≠ 4 * i + 1 by omega, show 4 * i + 3 ≠ 4 * i + 2 by omega,
      show 4 * i < ws.length by omega, show 4 * i + 1 < ws.length by omega,
      show 4 * i + 2 < ws.length by omega, hi, ne_eq, not_false_eq_true]
  · unfold vkPolyDecVert
    simp only [vkPoly_getD_set_ne, show 4 * i + 3 ≠ 4 * k by omega,
      show 4 * i + 2 ≠ 4 * k by omega, show 4 * i + 1 ≠ 4 * k by omega,
      show 4 * i ≠ 4 * k by omega, show 4 * i + 3 ≠ 4 * k + 1 by omega,
      show 4 * i + 2 ≠ 4 * k + 1 by omega, show 4 * i + 1 ≠ 4 * k + 1 by omega,
      show 4 * i ≠ 4 * k + 1 by omega, show 4 * i + 3 ≠ 4 * k + 2 by omega,
      show 4 * i + 2 ≠ 4 * k + 2 by omega, show 4 * i + 1 ≠ 4 * k + 2 by omega,
      show 4 * i ≠ 4 * k + 2 by omega, show 4 * i + 3 ≠ 4 * k + 3 by omega,
      show 4 * i + 2 ≠ 4 * k + 3 by omega, show 4 * i + 1 ≠ 4 * k + 3 by omega,
      show 4 * i ≠ 4 * k + 3 by omega, ne_eq, not_false_eq_true]

public theorem vkPoly_decFace_set4 (ws : List (BitVec 64)) {i : Nat} (hi : 4 * i + 3 < ws.length)
    (w0 w1 w2 w3 : BitVec 64) :
    let ws' := (((ws.set (4 * i) w0).set (4 * i + 1) w1).set (4 * i + 2) w2).set (4 * i + 3) w3
    vkPolyDecFace ws' i = ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat⟩ ∧
    ∀ k, k ≠ i → vkPolyDecFace ws' k = vkPolyDecFace ws k := by
  refine ⟨?_, fun k hne => ?_⟩
  · unfold vkPolyDecFace
    simp only [vkPoly_getD_set_self, vkPoly_getD_set_ne, List.length_set,
      show 4 * i + 3 ≠ 4 * i by omega, show 4 * i + 2 ≠ 4 * i by omega,
      show 4 * i + 1 ≠ 4 * i by omega, show 4 * i + 3 ≠ 4 * i + 1 by omega,
      show 4 * i + 2 ≠ 4 * i + 1 by omega, show 4 * i + 3 ≠ 4 * i + 2 by omega,
      show 4 * i < ws.length by omega, show 4 * i + 1 < ws.length by omega,
      show 4 * i + 2 < ws.length by omega, hi, ne_eq, not_false_eq_true]
  · unfold vkPolyDecFace
    simp only [vkPoly_getD_set_ne, show 4 * i + 3 ≠ 4 * k by omega,
      show 4 * i + 2 ≠ 4 * k by omega, show 4 * i + 1 ≠ 4 * k by omega,
      show 4 * i ≠ 4 * k by omega, show 4 * i + 3 ≠ 4 * k + 1 by omega,
      show 4 * i + 2 ≠ 4 * k + 1 by omega, show 4 * i + 1 ≠ 4 * k + 1 by omega,
      show 4 * i ≠ 4 * k + 1 by omega, show 4 * i + 3 ≠ 4 * k + 2 by omega,
      show 4 * i + 2 ≠ 4 * k + 2 by omega, show 4 * i + 1 ≠ 4 * k + 2 by omega,
      show 4 * i ≠ 4 * k + 2 by omega, show 4 * i + 3 ≠ 4 * k + 3 by omega,
      show 4 * i + 2 ≠ 4 * k + 3 by omega, show 4 * i + 1 ≠ 4 * k + 3 by omega,
      show 4 * i ≠ 4 * k + 3 by omega, ne_eq, not_false_eq_true]

public theorem vkPoly_decLoop_set4 (ws : List (BitVec 64)) {i : Nat} (hi : 4 * i + 3 < ws.length)
    (w0 w1 w2 w3 : BitVec 64) :
    let ws' := (((ws.set (4 * i) w0).set (4 * i + 1) w1).set (4 * i + 2) w2).set (4 * i + 3) w3
    vkPolyDecLoop ws' i = ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat⟩ ∧
    ∀ k, k ≠ i → vkPolyDecLoop ws' k = vkPolyDecLoop ws k := by
  refine ⟨?_, fun k hne => ?_⟩
  · unfold vkPolyDecLoop
    simp only [vkPoly_getD_set_self, vkPoly_getD_set_ne, List.length_set,
      show 4 * i + 3 ≠ 4 * i by omega, show 4 * i + 2 ≠ 4 * i by omega,
      show 4 * i + 1 ≠ 4 * i by omega, show 4 * i + 3 ≠ 4 * i + 1 by omega,
      show 4 * i + 2 ≠ 4 * i + 1 by omega, show 4 * i + 3 ≠ 4 * i + 2 by omega,
      show 4 * i < ws.length by omega, show 4 * i + 1 < ws.length by omega,
      show 4 * i + 2 < ws.length by omega, hi, ne_eq, not_false_eq_true]
  · unfold vkPolyDecLoop
    simp only [vkPoly_getD_set_ne, show 4 * i + 3 ≠ 4 * k by omega,
      show 4 * i + 2 ≠ 4 * k by omega, show 4 * i + 1 ≠ 4 * k by omega,
      show 4 * i ≠ 4 * k by omega, show 4 * i + 3 ≠ 4 * k + 1 by omega,
      show 4 * i + 2 ≠ 4 * k + 1 by omega, show 4 * i + 1 ≠ 4 * k + 1 by omega,
      show 4 * i ≠ 4 * k + 1 by omega, show 4 * i + 3 ≠ 4 * k + 2 by omega,
      show 4 * i + 2 ≠ 4 * k + 2 by omega, show 4 * i + 1 ≠ 4 * k + 2 by omega,
      show 4 * i ≠ 4 * k + 2 by omega, show 4 * i + 3 ≠ 4 * k + 3 by omega,
      show 4 * i + 2 ≠ 4 * k + 3 by omega, show 4 * i + 1 ≠ 4 * k + 3 by omega,
      show 4 * i ≠ 4 * k + 3 by omega, ne_eq, not_false_eq_true]

public theorem vkPoly_decHe_set6 (ws : List (BitVec 64)) {i : Nat} (hi : 6 * i + 5 < ws.length)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    let ws' := (((((ws.set (6 * i) w0).set (6 * i + 1) w1).set (6 * i + 2) w2).set
      (6 * i + 3) w3).set (6 * i + 4) w4).set (6 * i + 5) w5
    vkPolyDecHe ws' i = ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat, w5.toNat⟩ ∧
    ∀ k, k ≠ i → vkPolyDecHe ws' k = vkPolyDecHe ws k := by
  refine ⟨?_, fun k hne => ?_⟩
  · unfold vkPolyDecHe
    simp only [vkPoly_getD_set_self, vkPoly_getD_set_ne, List.length_set,
      show 6 * i + 5 ≠ 6 * i by omega, show 6 * i + 4 ≠ 6 * i by omega,
      show 6 * i + 3 ≠ 6 * i by omega, show 6 * i + 2 ≠ 6 * i by omega,
      show 6 * i + 1 ≠ 6 * i by omega, show 6 * i + 5 ≠ 6 * i + 1 by omega,
      show 6 * i + 4 ≠ 6 * i + 1 by omega, show 6 * i + 3 ≠ 6 * i + 1 by omega,
      show 6 * i + 2 ≠ 6 * i + 1 by omega, show 6 * i + 5 ≠ 6 * i + 2 by omega,
      show 6 * i + 4 ≠ 6 * i + 2 by omega, show 6 * i + 3 ≠ 6 * i + 2 by omega,
      show 6 * i + 5 ≠ 6 * i + 3 by omega, show 6 * i + 4 ≠ 6 * i + 3 by omega,
      show 6 * i + 5 ≠ 6 * i + 4 by omega,
      show 6 * i < ws.length by omega, show 6 * i + 1 < ws.length by omega,
      show 6 * i + 2 < ws.length by omega, show 6 * i + 3 < ws.length by omega,
      show 6 * i + 4 < ws.length by omega, hi, ne_eq, not_false_eq_true]
  · unfold vkPolyDecHe
    have hneq : ∀ a b, a < 6 → b < 6 → 6 * i + a ≠ 6 * k + b := fun a b ha hb => by omega
    simp only [vkPoly_getD_set_ne, show 6 * i ≠ 6 * k by omega,
      show 6 * i + 1 ≠ 6 * k by omega, show 6 * i + 2 ≠ 6 * k by omega,
      show 6 * i + 3 ≠ 6 * k by omega, show 6 * i + 4 ≠ 6 * k by omega,
      show 6 * i + 5 ≠ 6 * k by omega,
      hneq 5 1 (by omega) (by omega), hneq 4 1 (by omega) (by omega),
      hneq 3 1 (by omega) (by omega), hneq 2 1 (by omega) (by omega),
      hneq 1 1 (by omega) (by omega), show 6 * i ≠ 6 * k + 1 by omega,
      hneq 5 2 (by omega) (by omega), hneq 4 2 (by omega) (by omega),
      hneq 3 2 (by omega) (by omega), hneq 2 2 (by omega) (by omega),
      hneq 1 2 (by omega) (by omega), show 6 * i ≠ 6 * k + 2 by omega,
      hneq 5 3 (by omega) (by omega), hneq 4 3 (by omega) (by omega),
      hneq 3 3 (by omega) (by omega), hneq 2 3 (by omega) (by omega),
      hneq 1 3 (by omega) (by omega), show 6 * i ≠ 6 * k + 3 by omega,
      hneq 5 4 (by omega) (by omega), hneq 4 4 (by omega) (by omega),
      hneq 3 4 (by omega) (by omega), hneq 2 4 (by omega) (by omega),
      hneq 1 4 (by omega) (by omega), show 6 * i ≠ 6 * k + 4 by omega,
      hneq 5 5 (by omega) (by omega), hneq 4 5 (by omega) (by omega),
      hneq 3 5 (by omega) (by omega), hneq 2 5 (by omega) (by omega),
      hneq 1 5 (by omega) (by omega), show 6 * i ≠ 6 * k + 5 by omega,
      ne_eq, not_false_eq_true]

public theorem vkPoly_decSurf_set8 (ws : List (BitVec 64)) {i : Nat} (hi : 8 * i + 7 < ws.length)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    let ws' := (((((((ws.set (8 * i) w0).set (8 * i + 1) w1).set (8 * i + 2) w2).set
      (8 * i + 3) w3).set (8 * i + 4) w4).set (8 * i + 5) w5).set
      (8 * i + 6) w6).set (8 * i + 7) w7
    vkPolyDecSurf ws' i =
      ⟨w0.toNat, w1.toInt, w2.toInt, w3.toInt, w4.toInt, w5.toInt, w6.toNat, w7.toNat⟩ ∧
    ∀ k, k ≠ i → vkPolyDecSurf ws' k = vkPolyDecSurf ws k := by
  have hneq : ∀ a b, a < 8 → b < 8 → a ≠ b → 8 * i + a ≠ 8 * i + b := fun _ _ _ _ h => by omega
  refine ⟨?_, fun k hk => ?_⟩
  · unfold vkPolyDecSurf
    simp only [vkPoly_getD_set_self, vkPoly_getD_set_ne, List.length_set,
      show 8 * i + 7 ≠ 8 * i by omega, show 8 * i + 6 ≠ 8 * i by omega,
      show 8 * i + 5 ≠ 8 * i by omega, show 8 * i + 4 ≠ 8 * i by omega,
      show 8 * i + 3 ≠ 8 * i by omega, show 8 * i + 2 ≠ 8 * i by omega,
      show 8 * i + 1 ≠ 8 * i by omega,
      hneq 7 1 (by omega) (by omega) (by omega), hneq 6 1 (by omega) (by omega) (by omega),
      hneq 5 1 (by omega) (by omega) (by omega), hneq 4 1 (by omega) (by omega) (by omega),
      hneq 3 1 (by omega) (by omega) (by omega), hneq 2 1 (by omega) (by omega) (by omega),
      hneq 7 2 (by omega) (by omega) (by omega), hneq 6 2 (by omega) (by omega) (by omega),
      hneq 5 2 (by omega) (by omega) (by omega), hneq 4 2 (by omega) (by omega) (by omega),
      hneq 3 2 (by omega) (by omega) (by omega),
      hneq 7 3 (by omega) (by omega) (by omega), hneq 6 3 (by omega) (by omega) (by omega),
      hneq 5 3 (by omega) (by omega) (by omega), hneq 4 3 (by omega) (by omega) (by omega),
      hneq 7 4 (by omega) (by omega) (by omega), hneq 6 4 (by omega) (by omega) (by omega),
      hneq 5 4 (by omega) (by omega) (by omega),
      hneq 7 5 (by omega) (by omega) (by omega), hneq 6 5 (by omega) (by omega) (by omega),
      hneq 7 6 (by omega) (by omega) (by omega),
      show 8 * i < ws.length by omega, show 8 * i + 1 < ws.length by omega,
      show 8 * i + 2 < ws.length by omega, show 8 * i + 3 < ws.length by omega,
      show 8 * i + 4 < ws.length by omega, show 8 * i + 5 < ws.length by omega,
      show 8 * i + 6 < ws.length by omega, hi, ne_eq, not_false_eq_true]
  · unfold vkPolyDecSurf
    have h8 : ∀ a b, a < 8 → b < 8 → 8 * i + a ≠ 8 * k + b := fun _ _ _ _ => by omega
    have h0 : ∀ a, a < 8 → 8 * i + a ≠ 8 * k := fun _ _ => by omega
    have h0' : ∀ b, b < 8 → 8 * i ≠ 8 * k + b := fun _ _ => by omega
    simp only [vkPoly_getD_set_ne, show 8 * i ≠ 8 * k by omega,
      h0 7 (by omega), h0 6 (by omega), h0 5 (by omega), h0 4 (by omega),
      h0 3 (by omega), h0 2 (by omega), h0 1 (by omega),
      h8 7 1 (by omega) (by omega), h8 6 1 (by omega) (by omega), h8 5 1 (by omega) (by omega),
      h8 4 1 (by omega) (by omega), h8 3 1 (by omega) (by omega), h8 2 1 (by omega) (by omega),
      h8 1 1 (by omega) (by omega), h0' 1 (by omega),
      h8 7 2 (by omega) (by omega), h8 6 2 (by omega) (by omega), h8 5 2 (by omega) (by omega),
      h8 4 2 (by omega) (by omega), h8 3 2 (by omega) (by omega), h8 2 2 (by omega) (by omega),
      h8 1 2 (by omega) (by omega), h0' 2 (by omega),
      h8 7 3 (by omega) (by omega), h8 6 3 (by omega) (by omega), h8 5 3 (by omega) (by omega),
      h8 4 3 (by omega) (by omega), h8 3 3 (by omega) (by omega), h8 2 3 (by omega) (by omega),
      h8 1 3 (by omega) (by omega), h0' 3 (by omega),
      h8 7 4 (by omega) (by omega), h8 6 4 (by omega) (by omega), h8 5 4 (by omega) (by omega),
      h8 4 4 (by omega) (by omega), h8 3 4 (by omega) (by omega), h8 2 4 (by omega) (by omega),
      h8 1 4 (by omega) (by omega), h0' 4 (by omega),
      h8 7 5 (by omega) (by omega), h8 6 5 (by omega) (by omega), h8 5 5 (by omega) (by omega),
      h8 4 5 (by omega) (by omega), h8 3 5 (by omega) (by omega), h8 2 5 (by omega) (by omega),
      h8 1 5 (by omega) (by omega), h0' 5 (by omega),
      h8 7 6 (by omega) (by omega), h8 6 6 (by omega) (by omega), h8 5 6 (by omega) (by omega),
      h8 4 6 (by omega) (by omega), h8 3 6 (by omega) (by omega), h8 2 6 (by omega) (by omega),
      h8 1 6 (by omega) (by omega), h0' 6 (by omega),
      h8 7 7 (by omega) (by omega), h8 6 7 (by omega) (by omega), h8 5 7 (by omega) (by omega),
      h8 4 7 (by omega) (by omega), h8 3 7 (by omega) (by omega), h8 2 7 (by omega) (by omega),
      h8 1 7 (by omega) (by omega), h0' 7 (by omega), ne_eq, not_false_eq_true]

public theorem vkPoly_decHdr_set8 (ws : List (BitVec 64)) (hLen : ws.length = 8)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    vkPolyDecHdr ((((((((ws.set 0 w0).set 1 w1).set 2 w2).set 3 w3).set
      4 w4).set 5 w5).set 6 w6).set 7 w7) =
    ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat, w5.toInt, w6.toNat, w7.toNat⟩ := by
  unfold vkPolyDecHdr
  simp only [vkPoly_getD_set_self, vkPoly_getD_set_ne, List.length_set, hLen,
    show (7 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (4 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega,
    show (1 : Nat) ≠ 0 by omega, show (7 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega,
    show (5 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega,
    show (2 : Nat) ≠ 1 by omega, show (7 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega,
    show (5 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (3 : Nat) ≠ 2 by omega,
    show (7 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega,
    show (4 : Nat) ≠ 3 by omega, show (7 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega,
    show (5 : Nat) ≠ 4 by omega, show (7 : Nat) ≠ 5 by omega, show (6 : Nat) ≠ 5 by omega,
    show (7 : Nat) ≠ 6 by omega, show (0 : Nat) < 8 by omega, show (1 : Nat) < 8 by omega,
    show (2 : Nat) < 8 by omega, show (3 : Nat) < 8 by omega, show (4 : Nat) < 8 by omega,
    show (5 : Nat) < 8 by omega, show (6 : Nat) < 8 by omega, show (7 : Nat) < 8 by omega,
    ne_eq, not_false_eq_true]

public theorem vkPoly_ld_sep {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {P : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hm : (P ⋆ Eq mR) m) (h : loadVal mR i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m :=
  ⟨v, loadVal_frame (by fperm hm : (Eq mR ⋆ P) m) h, hk⟩

public theorem vkPoly_ld_sep0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {P : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64} {s : Nat} {v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (hm : (P ⋆ Eq mR) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * BitVec.ofNat 64 s)) k) m := by
  rw [vkPoly_bv64_mul_stride base i s hs]
  exact ⟨v, loadVal_frame (by fperm hm : (Eq mR ⋆ P) m) h, hk⟩

public theorem vkPoly_ld_sep_off {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {P : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64} {s off : Nat} {v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (hm : (P ⋆ Eq mR) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat) + BitVec.ofNat 64 off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64
      (Arg.var (base + i * BitVec.ofNat 64 s + BitVec.ofNat 64 off)) k) m := by
  rw [vkPoly_bv64_mul_stride base i s hs]
  exact ⟨v, loadVal_frame (by fperm hm : (Eq mR ⋆ P) m) h, hk⟩

public theorem vkPoly_st_arr0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base i : BitVec 64} {va : Arg Val i64} {ws : List (BitVec 64)}
    {m : Mem 64} {stride : Nat} {k : Expr Val Cont rs}
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat < ws.length)
    (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set (stride * i.toNat) va.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) va
      (Arg.var (base + i * BitVec.ofNat 64 (8 * stride))) k) m := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  have h0 := vkPoly_array64_store_off hm (stride := stride) (i := i.toNat) (off := 0)
    (by omega) va.val
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at h0
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_st_arr_off {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base i : BitVec 64} {va : Arg Val i64} {ws : List (BitVec 64)}
    {m : Mem 64} {stride off : Nat} {k : Expr Val Cont rs}
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat + off < ws.length)
    (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set (stride * i.toNat + off) va.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) va
      (Arg.var (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off))) k) m := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  have h0 := vkPoly_array64_store_off hm (stride := stride) (i := i.toNat) (off := off) hi va.val
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_st_arr_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base : BitVec 64} {va : Arg Val i64} {ws : List (BitVec 64)}
    {m : Mem 64} {idx : Nat} {k : Expr Val Cont rs}
    (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set idx va.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) va (Arg.var (base + BitVec.ofNat 64 (8 * idx))) k) m := by
  have h0 := vkPoly_array64_store hm hi va.val
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_st_arr_base {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base : BitVec 64} {va : Arg Val i64} {ws : List (BitVec 64)}
    {m : Mem 64} {k : Expr Val Cont rs}
    (hi : 0 < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set 0 va.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) va (Arg.var base) k) m := by
  have h0 := vkPoly_array64_store hm hi va.val
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_st_arr_flat {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base i : BitVec 64} {va : Arg Val i64} {ws : List (BitVec 64)}
    {m : Mem 64} {k : Expr Val Cont rs}
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set i.toNat va.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) va (Arg.var (base + i * 8#64)) k) m := by
  rw [vkPoly_bv64_mul_stride base i 8 (by decide)]
  have h0 := vkPoly_array64_store hm hi va.val
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_ld_arr0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base i : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    {stride : Nat} {k : BitVec 64 → Expr Val Cont rs}
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat < ws.length)
    (hm : (array64 base ws ⋆ R) m) (hk : wp Γ Q X (k (ws[stride * i.toNat]'hi)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * BitVec.ofNat 64 (8 * stride))) k) m := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  have h0 := vkPoly_array64_load_off hm (stride := stride) (i := i.toNat) (off := 0) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at h0
  exact ⟨ws[stride * i.toNat]'hi, h0, hk⟩

public theorem vkPoly_ld_arr_off {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base i : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    {stride off : Nat} {k : BitVec 64 → Expr Val Cont rs}
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat + off < ws.length)
    (hm : (array64 base ws ⋆ R) m) (hk : wp Γ Q X (k (ws[stride * i.toNat + off]'hi)) m) :
    wp Γ Q X (Expr.load i64
      (Arg.var (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off))) k) m := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  exact ⟨ws[stride * i.toNat + off]'hi,
    vkPoly_array64_load_off hm (stride := stride) (i := i.toNat) (off := off) hi, hk⟩

public theorem vkPoly_ld_arr_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    {idx : Nat} {k : BitVec 64 → Expr Val Cont rs}
    (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : wp Γ Q X (k (ws[idx]'hi)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + BitVec.ofNat 64 (8 * idx))) k) m :=
  ⟨ws[idx]'hi, vkPoly_array64_load hm hi, hk⟩

public theorem vkPoly_ld_arr_base {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hi : 0 < ws.length) (hm : (array64 base ws ⋆ R) m) (hk : wp Γ Q X (k (ws[0]'hi)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var base) k) m := by
  have h0 := vkPoly_array64_load hm hi
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  exact ⟨ws[0]'hi, h0, hk⟩

public theorem vkPoly_ld_arr_flat {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {R : Mem 64 → Prop} {base i : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : wp Γ Q X (k (ws[i.toNat]'hi)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * 8#64)) k) m := by
  rw [vkPoly_bv64_mul_stride base i 8 (by decide)]
  exact ⟨ws[i.toNat]'hi, vkPoly_array64_load hm hi, hk⟩

public theorem vkPoly_load_eq0 {A : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64}
    {s : Nat} {v : BitVec 64} (hs : s < 2 ^ 64) (hm : (A ⋆ Eq mR) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat)) = some v) :
    loadVal m i64 (base + i * BitVec.ofNat 64 s) = some v := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact vkPoly_load_eq hm h

public theorem vkPoly_load_eq_off {A : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64}
    {s off : Nat} {v : BitVec 64} (hs : s < 2 ^ 64) (hm : (A ⋆ Eq mR) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat) + BitVec.ofNat 64 off) = some v) :
    loadVal m i64 (base + i * BitVec.ofNat 64 s + BitVec.ofNat 64 off) = some v := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact vkPoly_load_eq hm h

public theorem vkPoly_store_step0 {R : Mem 64 → Prop} {base i v : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} {stride : Nat} {P : Mem 64 → Prop}
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat < ws.length)
    (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set (stride * i.toNat) v) ⋆ R) m' → P m') :
    storeOk m i64 (base + i * BitVec.ofNat 64 (8 * stride)) ∧
    P (storeMem m i64 (base + i * BitVec.ofNat 64 (8 * stride)) v) := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  have h0 := vkPoly_array64_store_off hm (stride := stride) (i := i.toNat) (off := 0) (by omega) v
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at h0
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_store_step_off {R : Mem 64 → Prop} {base i v : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} {stride off : Nat} {P : Mem 64 → Prop}
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat + off < ws.length)
    (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set (stride * i.toNat + off) v) ⋆ R) m' → P m') :
    storeOk m i64 (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off)) ∧
    P (storeMem m i64 (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off)) v) := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  have h0 := vkPoly_array64_store_off hm (stride := stride) (i := i.toNat) (off := off) hi v
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_store_step_idx {R : Mem 64 → Prop} {base v : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} {idx : Nat} {P : Mem 64 → Prop}
    (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set idx v) ⋆ R) m' → P m') :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * idx)) ∧
    P (storeMem m i64 (base + BitVec.ofNat 64 (8 * idx)) v) := by
  have h0 := vkPoly_array64_store hm hi v
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_store_step_base {R : Mem 64 → Prop} {base v : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} {P : Mem 64 → Prop}
    (hi : 0 < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set 0 v) ⋆ R) m' → P m') :
    storeOk m i64 base ∧ P (storeMem m i64 base v) := by
  have h0 := vkPoly_array64_store hm hi v
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_store_step_flat {R : Mem 64 → Prop} {base i v : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} {P : Mem 64 → Prop}
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set i.toNat v) ⋆ R) m' → P m') :
    storeOk m i64 (base + i * 8#64) ∧ P (storeMem m i64 (base + i * 8#64) v) := by
  rw [vkPoly_bv64_mul_stride base i 8 (by decide)]
  have h0 := vkPoly_array64_store hm hi v
  exact ⟨h0.1, hk _ h0.2⟩

public theorem vkPoly_st0 {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (i : BitVec 64) (stride : Nat) (v : BitVec 64)
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat < ws.length)
    (hm : (array64 base ws ⋆ R) m) :
    storeOk m i64 (base + i * BitVec.ofNat 64 (8 * stride)) ∧
    (array64 base (ws.set (stride * i.toNat) v) ⋆ R)
      (storeMem m i64 (base + i * BitVec.ofNat 64 (8 * stride)) v) := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  have h0 := vkPoly_array64_store_off hm (stride := stride) (i := i.toNat) (off := 0) (by omega) v
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at h0
  exact h0

public theorem vkPoly_stOff {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (i : BitVec 64) (stride off : Nat) (v : BitVec 64)
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat + off < ws.length)
    (hm : (array64 base ws ⋆ R) m) :
    storeOk m i64 (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off)) ∧
    (array64 base (ws.set (stride * i.toNat + off) v) ⋆ R)
      (storeMem m i64 (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off)) v) := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  exact vkPoly_array64_store_off hm (stride := stride) (i := i.toNat) (off := off) hi v

public theorem vkPoly_stIdx {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (idx : Nat) (v : BitVec 64)
    (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * idx)) ∧
    (array64 base (ws.set idx v) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * idx)) v) :=
  vkPoly_array64_store hm hi v

public theorem vkPoly_stBase {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (v : BitVec 64)
    (hi : 0 < ws.length) (hm : (array64 base ws ⋆ R) m) :
    storeOk m i64 base ∧ (array64 base (ws.set 0 v) ⋆ R) (storeMem m i64 base v) := by
  have h0 := vkPoly_array64_store hm hi v
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  exact h0

public theorem vkPoly_stFlat {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (i : BitVec 64) (v : BitVec 64)
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m) :
    storeOk m i64 (base + i * 8#64) ∧
    (array64 base (ws.set i.toNat v) ⋆ R) (storeMem m i64 (base + i * 8#64) v) := by
  rw [vkPoly_bv64_mul_stride base i 8 (by decide)]
  exact vkPoly_array64_store hm hi v

public theorem vkPoly_ult_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 a b = true) :
    a.toNat < b.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ult, decide_eq_true_eq] using h

public theorem vkPoly_ult_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 a b = false) :
    ¬ a.toNat < b.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not] using h

public theorem vkPoly_ule_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ule.evalBits) CmpOp.ule.evalBool i64 a b = true) :
    a.toNat ≤ b.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] using h

public theorem vkPoly_ule_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ule.evalBits) CmpOp.ule.evalBool i64 a b = false) :
    ¬ a.toNat ≤ b.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ule, decide_eq_false_iff_not] using h

public theorem vkPoly_ugt_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64 a b = true) :
    b.toNat < a.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ult, decide_eq_true_eq] using h

public theorem vkPoly_ugt_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64 a b = false) :
    ¬ b.toNat < a.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not] using h

public theorem vkPoly_uge_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.uge.evalBits) CmpOp.uge.evalBool i64 a b = true) :
    b.toNat ≤ a.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] using h

public theorem vkPoly_uge_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.uge.evalBits) CmpOp.uge.evalBool i64 a b = false) :
    ¬ b.toNat ≤ a.toNat := by
  simpa [liftCmp, CmpOp.evalBits, BitVec.ule, decide_eq_false_iff_not] using h

public theorem vkPoly_eq_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 a b = true) :
    a = b := by
  simpa [liftCmp, CmpOp.evalBits] using h

public theorem vkPoly_eq_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 a b = false) :
    a ≠ b := by
  simpa [liftCmp, CmpOp.evalBits] using h

public theorem vkPoly_ne_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64 a b = true) :
    a ≠ b := by
  simpa [liftCmp, CmpOp.evalBits] using h

public theorem vkPoly_ne_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64 a b = false) :
    a = b := by
  simpa [liftCmp, CmpOp.evalBits] using h

public theorem vkPoly_slt_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.slt.evalBits) CmpOp.slt.evalBool i64 a b = true) :
    a.toInt < b.toInt := by
  have h1 : a.slt b = true := by simpa [liftCmp, CmpOp.evalBits] using h
  rwa [BitVec.slt_iff_toInt_lt] at h1

public theorem vkPoly_slt_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.slt.evalBits) CmpOp.slt.evalBool i64 a b = false) :
    b.toInt ≤ a.toInt := by
  have h1 : a.slt b = false := by simpa [liftCmp, CmpOp.evalBits] using h
  have h2 : ¬ a.toInt < b.toInt := fun hlt => by
    have := (BitVec.slt_iff_toInt_lt (x := a) (y := b)).mpr hlt; rw [this] at h1; cases h1
  omega

public theorem vkPoly_sle_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.sle.evalBits) CmpOp.sle.evalBool i64 a b = true) :
    a.toInt ≤ b.toInt := by
  have h1 : a.sle b = true := by simpa [liftCmp, CmpOp.evalBits] using h
  rwa [BitVec.sle_iff_toInt_le] at h1

public theorem vkPoly_sle_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.sle.evalBits) CmpOp.sle.evalBool i64 a b = false) :
    b.toInt < a.toInt := by
  have h1 : a.sle b = false := by simpa [liftCmp, CmpOp.evalBits] using h
  have h2 : ¬ a.toInt ≤ b.toInt := fun hle => by
    have := (BitVec.sle_iff_toInt_le (x := a) (y := b)).mpr hle; rw [this] at h1; cases h1
  omega

public theorem vkPoly_sgt_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.sgt.evalBits) CmpOp.sgt.evalBool i64 a b = true) :
    b.toInt < a.toInt := by
  have h1 : b.slt a = true := by simpa [liftCmp, CmpOp.evalBits] using h
  rwa [BitVec.slt_iff_toInt_lt] at h1

public theorem vkPoly_sgt_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.sgt.evalBits) CmpOp.sgt.evalBool i64 a b = false) :
    a.toInt ≤ b.toInt := by
  have h1 : b.slt a = false := by simpa [liftCmp, CmpOp.evalBits] using h
  have h2 : ¬ b.toInt < a.toInt := fun hlt => by
    have := (BitVec.slt_iff_toInt_lt (x := b) (y := a)).mpr hlt; rw [this] at h1; cases h1
  omega

public theorem vkPoly_sge_true {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.sge.evalBits) CmpOp.sge.evalBool i64 a b = true) :
    b.toInt ≤ a.toInt := by
  have h1 : b.sle a = true := by simpa [liftCmp, CmpOp.evalBits] using h
  rwa [BitVec.sle_iff_toInt_le] at h1

public theorem vkPoly_sge_false {a b : BitVec 64}
    (h : liftCmp (fun {_n} => CmpOp.sge.evalBits) CmpOp.sge.evalBool i64 a b = false) :
    a.toInt < b.toInt := by
  have h1 : b.sle a = false := by simpa [liftCmp, CmpOp.evalBits] using h
  have h2 : ¬ b.toInt ≤ a.toInt := fun hle => by
    have := (BitVec.sle_iff_toInt_le (x := b) (y := a)).mpr hle; rw [this] at h1; cases h1
  omega

public theorem vkPoly_wp_let {Γ : Env} {rs ts : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    (h : op.wp (fun r => wp Γ Q X (k r) m)) : wp Γ Q X (Expr.let_ op k) m := h

public theorem vkPoly_wp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.jnz c t e) m := ⟨ht, he⟩

public theorem vkPoly_wp_st {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {va : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a va.val)) :
    wp Γ Q X (Expr.store (t := i64) va (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkPoly_load_eq2 {A B : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64}
    (hm : (A ⋆ (B ⋆ Eq mR)) m) (hl : loadVal mR i64 a = some v) : loadVal m i64 a = some v :=
  loadVal_frame (by fperm hm : (Eq mR ⋆ (A ⋆ B)) m) hl

public theorem vkPoly_load_eq2_0 {A B : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64}
    {s : Nat} {v : BitVec 64} (hs : s < 2 ^ 64) (hm : (A ⋆ (B ⋆ Eq mR)) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat)) = some v) :
    loadVal m i64 (base + i * BitVec.ofNat 64 s) = some v := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact vkPoly_load_eq2 hm h

public theorem vkPoly_load_eq2_off {A B : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64}
    {s off : Nat} {v : BitVec 64} (hs : s < 2 ^ 64) (hm : (A ⋆ (B ⋆ Eq mR)) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat) + BitVec.ofNat 64 off) = some v) :
    loadVal m i64 (base + i * BitVec.ofNat 64 s + BitVec.ofNat 64 off) = some v := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact vkPoly_load_eq2 hm h

public theorem vkPoly_ld_sep2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {A B : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hm : (A ⋆ (B ⋆ Eq mR)) m) (h : loadVal mR i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m :=
  ⟨v, vkPoly_load_eq2 hm h, hk⟩

public theorem vkPoly_sep_swap {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by fperm h

public theorem vkPoly_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem vkPoly_bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem vkPoly_bv64_mul_toNat {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

public theorem vkPoly_bv64_shr2_toNat (a : BitVec 64) :
    (a >>> (2#64 : BitVec 64).toNat).toNat = a.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

public theorem vkPoly_load_arr0 {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (i : BitVec 64) (stride : Nat)
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat < ws.length)
    (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + i * BitVec.ofNat 64 (8 * stride)) = some (ws[stride * i.toNat]'hi) := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  have h0 := vkPoly_array64_load_off hm (stride := stride) (i := i.toNat) (off := 0) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at h0; exact h0

public theorem vkPoly_load_arr_off {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (i : BitVec 64) (stride off : Nat)
    (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat + off < ws.length)
    (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off)) =
      some (ws[stride * i.toNat + off]'hi) := by
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs]
  exact vkPoly_array64_load_off hm (stride := stride) (i := i.toNat) (off := off) hi

public theorem vkPoly_load_arr_idx {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (idx : Nat)
    (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some (ws[idx]'hi) :=
  vkPoly_array64_load hm hi

public theorem vkPoly_load_arr_base {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64}
    (hi : 0 < ws.length) (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 base = some (ws[0]'hi) := by
  have h0 := vkPoly_array64_load hm hi
  simp only [Nat.mul_zero, BitVec.add_zero] at h0; exact h0

public theorem vkPoly_load_arr_flat {R : Mem 64 → Prop} {base : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (i : BitVec 64)
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + i * 8#64) = some (ws[i.toNat]'hi) := by
  rw [vkPoly_bv64_mul_stride base i 8 (by decide)]
  exact vkPoly_array64_load hm hi

public theorem vkPoly_xformOut_frame {A : Mem 64 → Prop} {mR m : Mem 64}
    {xoutPtr : BitVec 64} {nv nf nh : Nat}
    (hm : (A ⋆ Eq mR) m) (h : VkPolyXformOutRoAt xoutPtr nv nf nh mR) :
    VkPolyXformOutRoAt xoutPtr nv nf nh m := by
  rcases h with ⟨vP, pP, hP, cv, cf, ch, ne, pad, ds,
    h1, h2, h3, h4, h5, h6, h7, h8, h9,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, hV, hP', hH⟩
  refine ⟨vP, pP, hP, cv, cf, ch, ne, pad, ds, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    vkPoly_load_eq hm l0, vkPoly_load_eq hm l1, vkPoly_load_eq hm l2, vkPoly_load_eq hm l3,
    vkPoly_load_eq hm l4, vkPoly_load_eq hm l5, vkPoly_load_eq hm l6, vkPoly_load_eq hm l7,
    vkPoly_load_eq hm l8, ?_, ?_, ?_⟩
  · intro i hi; obtain ⟨w, hw⟩ := hV i hi; exact ⟨w, vkPoly_load_eq hm hw⟩
  · intro i hi; obtain ⟨w, hw⟩ := hP' i hi; exact ⟨w, vkPoly_load_eq hm hw⟩
  · intro i hi; obtain ⟨w, hw⟩ := hH i hi; exact ⟨w, vkPoly_load_eq hm hw⟩

public theorem vkPoly_profBundle_frame {A : Mem 64 → Prop} {mR m : Mem 64}
    {inpPtr pbufsPtr pcntPtr : BitVec 64}
    {loops : List VkPolyProfLoopModel} {mSegs : Nat}
    {verts : List VkPolyVertModel} {surfs : List VkPolyProfSurfModel}
    {faces : List VkPolyProfFaceModel} {hes : List VkPolyProfHeModel}
    {cnts : VkPolyProfCountsModel}
    (hm : (A ⋆ Eq mR) m)
    (h : VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs
      verts surfs faces hes cnts mR) :
    VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs
      verts surfs faces hes cnts m := by
  have hL : (Eq mR ⋆ A) m := by fperm hm
  rcases h with ⟨lpP, sgP, pvP, psP, pfP, phP, vc, sc, fc, hc,
    u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16,
    hLp, hPv, hPs, hPf, hPh⟩
  refine ⟨lpP, sgP, pvP, psP, pfP, phP, vc, sc, fc, hc,
    u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14,
    loadVal_frame hL k1, loadVal_frame hL k2, loadVal_frame hL k3, loadVal_frame hL k4,
    loadVal_frame hL k5, loadVal_frame hL k6, loadVal_frame hL k7, loadVal_frame hL k8,
    loadVal_frame hL k9, loadVal_frame hL k10, loadVal_frame hL k11, loadVal_frame hL k12,
    loadVal_frame hL k13, loadVal_frame hL k14, loadVal_frame hL k15, loadVal_frame hL k16,
    ?_, fun i hi => vkPoly_vertRo_frame hm (hPv i hi), ?_, ?_, ?_⟩
  · intro i hi; rcases hLp i hi with ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩
    exact ⟨a1, a2, a3, a4, loadVal_frame hL b1, loadVal_frame hL b2,
      loadVal_frame hL b3, loadVal_frame hL b4⟩
  · intro i hi
    rcases hPs i hi with ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, loadVal_frame hL b1, loadVal_frame hL b2,
      loadVal_frame hL b3, loadVal_frame hL b4, loadVal_frame hL b5, loadVal_frame hL b6,
      loadVal_frame hL b7, loadVal_frame hL b8⟩
  · intro i hi; rcases hPf i hi with ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩
    exact ⟨a1, a2, a3, a4, loadVal_frame hL b1, loadVal_frame hL b2,
      loadVal_frame hL b3, loadVal_frame hL b4⟩
  · intro i hi
    rcases hPh i hi with ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, loadVal_frame hL b1, loadVal_frame hL b2,
      loadVal_frame hL b3, loadVal_frame hL b4, loadVal_frame hL b5, loadVal_frame hL b6,
      loadVal_frame hL b7, loadVal_frame hL b8⟩

#assert_std3 vkPoly_profBundle_frame
#assert_std3 vkPoly_sep_eq_weaken
#assert_std3 vkPoly_ld_sep
#assert_std3 vkPoly_ld_sep0
#assert_std3 vkPoly_ld_sep_off
#assert_std3 vkPoly_st_arr0
#assert_std3 vkPoly_st_arr_off
#assert_std3 vkPoly_st_arr_idx
#assert_std3 vkPoly_st_arr_base
#assert_std3 vkPoly_st_arr_flat
#assert_std3 vkPoly_ld_arr0
#assert_std3 vkPoly_ld_arr_off
#assert_std3 vkPoly_ld_arr_idx
#assert_std3 vkPoly_ld_arr_base
#assert_std3 vkPoly_ld_arr_flat
#assert_std3 vkPoly_load_eq0
#assert_std3 vkPoly_load_eq_off
#assert_std3 vkPoly_store_step0
#assert_std3 vkPoly_store_step_off
#assert_std3 vkPoly_store_step_idx
#assert_std3 vkPoly_store_step_base
#assert_std3 vkPoly_store_step_flat
#assert_std3 vkPoly_st0
#assert_std3 vkPoly_stOff
#assert_std3 vkPoly_stIdx
#assert_std3 vkPoly_stBase
#assert_std3 vkPoly_stFlat
#assert_std3 vkPoly_ult_true
#assert_std3 vkPoly_ult_false
#assert_std3 vkPoly_ule_true
#assert_std3 vkPoly_ule_false
#assert_std3 vkPoly_ugt_true
#assert_std3 vkPoly_ugt_false
#assert_std3 vkPoly_uge_true
#assert_std3 vkPoly_uge_false
#assert_std3 vkPoly_eq_true
#assert_std3 vkPoly_eq_false
#assert_std3 vkPoly_ne_true
#assert_std3 vkPoly_ne_false
#assert_std3 vkPoly_slt_true
#assert_std3 vkPoly_slt_false
#assert_std3 vkPoly_sle_true
#assert_std3 vkPoly_sle_false
#assert_std3 vkPoly_sgt_true
#assert_std3 vkPoly_sgt_false
#assert_std3 vkPoly_sge_true
#assert_std3 vkPoly_sge_false
#assert_std3 vkPoly_wp_let
#assert_std3 vkPoly_wp_jnz
#assert_std3 vkPoly_wp_st
#assert_std3 vkPoly_load_eq2
#assert_std3 vkPoly_load_eq2_0
#assert_std3 vkPoly_load_eq2_off
#assert_std3 vkPoly_ld_sep2
#assert_std3 vkPoly_sep_swap
#assert_std3 vkPoly_bv64_add_toNat
#assert_std3 vkPoly_bv64_sub_toNat
#assert_std3 vkPoly_bv64_mul_toNat
#assert_std3 vkPoly_bv64_shr2_toNat
#assert_std3 vkPoly_load_arr0
#assert_std3 vkPoly_load_arr_off
#assert_std3 vkPoly_load_arr_idx
#assert_std3 vkPoly_load_arr_base
#assert_std3 vkPoly_load_arr_flat
#assert_std3 vkPoly_xformOut_frame
#assert_std3 vkPoly_load_eq
#assert_std3 vkPoly_vertRo_frame
#assert_std3 vkPoly_shellRo_frame
#assert_std3 vkPoly_getD_set_self
#assert_std3 vkPoly_getD_set_ne
#assert_std3 vkPoly_decVert_set4
#assert_std3 vkPoly_decFace_set4
#assert_std3 vkPoly_decLoop_set4
#assert_std3 vkPoly_decHe_set6
#assert_std3 vkPoly_decSurf_set8
#assert_std3 vkPoly_decHdr_set8

end LeanQbe.T.Examples.BRep.Proofs
