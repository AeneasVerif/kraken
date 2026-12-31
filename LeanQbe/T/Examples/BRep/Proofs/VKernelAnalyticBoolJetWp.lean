/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolGradWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolClassWp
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
# FrameCalc V2.10 DCEL2D & Order-8 Contact-Jet WP Proofs (`11`, `13`–`15`)
  (`BRep/Proofs/VKernelAnalyticBoolJetWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
11. `vkab_check_trim_dcel2d_wp`
13. `vkab_jet8_lt_wp`
14. `vkab_jet8_valid_wp`
15. `vkab_sort_jet8_sectors_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `u32` / `DCEL2D` / `JetSector` Helpers -/

public theorem vkab_bv64_mod64 {n : Nat} (h : n < 2 ^ 64) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt h

public theorem vkab_bv32_mod32_64 {n : Nat} (h : n < 2 ^ 32) : n % 2 ^ 32 % 2 ^ 64 = n := by
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

public theorem vkab_bv32_zext_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 64) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 b ↔ a = b) := by
  have hz := vkab_bv32_zext64_toNat a ha
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [hz, vkab_bv64_ofNat_toNat hb] at this; exact this
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hz, vkab_bv64_ofNat_toNat hb]; exact h

public theorem vkab_bv32_zext_eq_bv {a : Nat} (ha : a < 2 ^ 32) (b : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat) := by
  have hz := vkab_bv32_zext64_toNat a ha
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [hz] at this; exact this
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hz]; exact h

public theorem vkab_bv32_zext_eq_zext {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.setWidth 64 (BitVec.ofNat 32 b) ↔ a = b) := by
  have hza := vkab_bv32_zext64_toNat a ha; have hzb := vkab_bv32_zext64_toNat b hb
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [hza, hzb] at this; exact this
  · intro h; rw [h]

public theorem vkab_bv64_mul_zext32 (base : BitVec 64) (idx : Nat) (hi : idx < 2 ^ 32)
    (stride : Nat) :
    base + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * idx) := by
  have h1 := vkab_bv64_mul_off base (BitVec.setWidth 64 (BitVec.ofNat 32 idx)) stride
  rw [vkab_bv32_zext64_toNat idx hi] at h1; exact h1

private theorem vkab_dcel_he_getD {hes : List Dcel2DHeModel} {i : Nat} (hi : i < hes.length) :
    hes.getD i default = hes[i]'hi := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD]

private theorem vkab_dcel_cyc_fold_step (cycs : List Dcel2DCycleModel) (c : Nat)
    (hc : c < cycs.length) :
    (cycs.take c).foldl (fun a x => a + x.cycleLen) 0 + (cycs[c]'hc).cycleLen =
      (cycs.take (c + 1)).foldl (fun a x => a + x.cycleLen) 0 := by
  rw [List.take_succ_eq_append_getElem hc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkab_dcel_fold_mono {α : Type} {f : α → Nat} (xs : List α) (a b : Nat) (h : a ≤ b) :
    xs.foldl (fun acc x => acc + f x) a ≤ xs.foldl (fun acc x => acc + f x) b := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x rest ih => exact ih (a + f x) (b + f x) (by omega)

private theorem vkab_dcel_fold_ge_init {α : Type} {f : α → Nat} (xs : List α) (a : Nat) :
    a ≤ xs.foldl (fun acc x => acc + f x) a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x rest ih => exact Nat.le_trans (Nat.le_add_right a (f x)) (ih _)

private theorem vkab_dcel_take_fold_le (cycs : List Dcel2DCycleModel) (k : Nat) :
    (cycs.take k).foldl (fun a x => a + x.cycleLen) 0 ≤
      cycs.foldl (fun a x => a + x.cycleLen) 0 := by
  conv => rhs; rw [← List.take_append_drop k cycs, List.foldl_append]
  exact vkab_dcel_fold_ge_init _ _

private theorem vkab_dcel_walk_lt {hes : List Dcel2DHeModel} {start : Nat}
    (hStart : start < hes.length)
    (hNext : ∀ (h : Nat) (hh : h < hes.length), (hes[h]'hh).next < hes.length) :
    ∀ k : Nat, vkabDcelWalkNext hes start k < hes.length
  | 0 => hStart
  | k + 1 => by
      have ih := vkab_dcel_walk_lt hStart hNext k
      unfold vkabDcelWalkNext; rw [vkab_dcel_he_getD ih]; exact hNext _ ih

private theorem vkab_dcel_div2_eq (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> (1 : Nat)).toNat = n / 2 := by
  rw [BitVec.toNat_ushiftRight, vkab_bv64_ofNat_toNat hn, Nat.shiftRight_eq_div_pow]

private theorem vkab_dcel_even_iff (n : Nat) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n &&& 1#64) = 0#64 ↔ n % 2 = 0) := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, vkab_bv64_ofNat_toNat hn, h1, Nat.and_one_is_mod] at this; exact this
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, vkab_bv64_ofNat_toNat hn, h1, Nat.and_one_is_mod]; exact h

private def VkabDcelHeAllOk (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel) (lim : Nat) : Prop :=
  ∀ (j : Nat) (_hj : j < lim) (hjL : j < hes.length),
    let e := hes[j]'hjL
    e.vFrom < eu.nVerts ∧ e.vTo < eu.nVerts ∧ e.vFrom ≠ e.vTo ∧
    e.twin < eu.nHe ∧ e.twin ≠ j ∧ e.next < eu.nHe ∧ e.prev < eu.nHe ∧ e.faceId < eu.nFaces ∧
    (hes.getD e.twin default).twin = j ∧ (hes.getD e.twin default).vFrom = e.vTo ∧
    (hes.getD e.twin default).vTo = e.vFrom ∧ (hes.getD e.next default).prev = j ∧
    (hes.getD e.next default).vFrom = e.vTo ∧ (hes.getD e.prev default).next = j ∧
    (hes.getD e.next default).faceId = e.faceId

private def VkabDcelCycAllOk (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel)
    (cycs : List Dcel2DCycleModel) (lim : Nat) : Prop :=
  ∀ (j : Nat) (_hj : j < lim) (hjL : j < cycs.length),
    let cy := cycs[j]'hjL
    cy.repHe < eu.nHe ∧ 2 ≤ cy.cycleLen ∧ cy.faceId < eu.nFaces ∧
    (∀ (hp : 0 < j),
      (cycs[j - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hjL)).repHe < cy.repHe) ∧
    vkabDcelWalkNext hes cy.repHe cy.cycleLen = cy.repHe ∧
    ∀ step, step < cy.cycleLen →
      let cur := vkabDcelWalkNext hes cy.repHe step
      (hes.getD cur default).faceId = cy.faceId ∧ (0 < step → cy.repHe < cur)

private theorem vkab_dcel_euler_iff {eu : Dcel2DEulerModel}
    (hNvL : eu.nVerts ≤ vkabMaxCount) (hNhL : eu.nHe ≤ vkabMaxCount)
    (hNfHi : eu.nFaces ≤ vkabMaxCount) (hNcmL : eu.nComponents ≤ eu.nVerts) :
    (BitVec.ofNat 64 eu.nVerts + BitVec.ofNat 64 eu.nFaces =
     (BitVec.ofNat 64 eu.nHe >>> (1 : Nat)) + 1#64 + BitVec.ofNat 64 eu.nComponents) ↔
    eu.nVerts + eu.nFaces = eu.nHe / 2 + 1 + eu.nComponents := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  unfold vkabMaxCount at hNvL hNhL hNfHi
  have hnvN := vkab_bv64_ofNat_toNat (n := eu.nVerts) (by omega)
  have hnfN := vkab_bv64_ofNat_toNat (n := eu.nFaces) (by omega)
  have hncmpN := vkab_bv64_ofNat_toNat (n := eu.nComponents) (by omega)
  have hDiv := vkab_dcel_div2_eq eu.nHe (by omega)
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, hnvN, hnfN, hDiv, h1, hncmpN] at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, hnvN, hnfN, hDiv, h1, hncmpN]; omega

private theorem vkab_dcel_cyc_rel_iff {eu : Dcel2DEulerModel}
    (hNvL : eu.nVerts ≤ vkabMaxCount) (hNfLo : 2 ≤ eu.nFaces)
    (hNfHi : eu.nFaces ≤ vkabMaxCount) (hNcL : eu.nCycles ≤ vkabMaxCount)
    (hNcmL : eu.nComponents ≤ eu.nVerts) :
    (BitVec.ofNat 64 eu.nCycles =
     BitVec.ofNat 64 eu.nFaces - 1#64 + BitVec.ofNat 64 eu.nComponents) ↔
    eu.nCycles = eu.nFaces - 1 + eu.nComponents := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  unfold vkabMaxCount at hNvL hNfHi hNcL
  have hnfN := vkab_bv64_ofNat_toNat (n := eu.nFaces) (by omega)
  have hncN := vkab_bv64_ofNat_toNat (n := eu.nCycles) (by omega)
  have hncmpN := vkab_bv64_ofNat_toNat (n := eu.nComponents) (by omega)
  have hsub : (BitVec.ofNat 64 eu.nFaces - 1#64).toNat = eu.nFaces - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hnfN, h1]; omega)), hnfN]; rfl
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, hncN, hsub, hncmpN] at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, hncN, hsub, hncmpN]; omega

/-! ## 2. Function `11`: `brep_vkab_check_trim_dcel2d_wp` -/

/-- 11. `brep_vkab_check_trim_dcel2d`: capacity-guarded Stage V3 / DCEL2D trim validator. -/
public theorem vkab_check_trim_dcel2d_wp (Γ : Env) :
    ∀ xs m Q X, vkabCheckTrimDcel2DSpec xs m Q X →
      Func.wp Γ brep_vkab_check_trim_dcel2d.body xs m Q X := by
  dsimp [brep_vkab_check_trim_dcel2d, vkabCheckTrimDcel2DSpec]
  rintro ⟨vPtr, ⟨⟩⟩ m Q X
    (⟨rfl, hQ0⟩ | ⟨hVNe, eu, hes, cycs, heCap, cycCap, hView, hQ⟩)
  · unfold Func.wp brep_vkab_check_trim_dcel2d_body; sym => fsteps_nogrp
  dsimp only at hVNe
  let P := VkabTrimDcel2DValid eu hes cycs ∧ eu.nHe ≤ heCap ∧ eu.nCycles ≤ cycCap
  have hHold : VkabHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ P) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF6 : VkabHold (¬ P → Q (6#64, ()) m) :=
    ⟨fun hN => hHold.val 6#64 (Or.inr (Or.inr rfl)) (vkab_fail6_iff hN)⟩
  have hF5 : VkabHold (¬ P → Q (5#64, ()) m) :=
    ⟨fun hN => hHold.val 5#64 (Or.inr (Or.inl rfl)) (vkab_fail5_iff hN)⟩
  rcases hView with ⟨euPtr, hePtr, cycPtr, hEuNe, hHeNe, hCyNe, hHc64, hCc64, hHl58, hCl58,
    hHeLenEq, hCyLenEq, leuP, lheP, lhCap, lcyP, lcCap,
    ⟨hnv64, hnh64, hnf64, hnc64, hncmp64, lnv, lnh, lnf, lnc, lncmp⟩, hHeA, hCyA⟩
  have hnvN := vkab_bv64_ofNat_toNat hnv64; have hnhN := vkab_bv64_ofNat_toNat hnh64
  have hnfN := vkab_bv64_ofNat_toNat hnf64; have hncN := vkab_bv64_ofNat_toNat hnc64
  have hncmpN := vkab_bv64_ofNat_toNat hncmp64
  have hHcN := vkab_bv64_ofNat_toNat hHc64; have hCcN := vkab_bv64_ofNat_toNat hCc64
  have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  unfold Func.wp brep_vkab_check_trim_dcel2d_body
  sym => fsteps_nogrp; ftactic =>
  apply vkab_wp_load64 leuP; sym => fsteps_nogrp; ftactic =>
  apply vkab_wp_load64 lheP; sym => fsteps_nogrp; ftactic =>
  apply vkab_wp_load64 lcyP; sym => fsteps_nogrp; ftactic =>
  apply vkab_wp_load64 leuP; fsteps_straight; apply vkab_wp_load64 lnv
  fsteps_straight; apply vkab_wp_load64 leuP; fsteps_straight; apply vkab_wp_load64 lnh
  fsteps_straight; apply vkab_wp_load64 leuP; fsteps_straight; apply vkab_wp_load64 lnf
  fsteps_straight; apply vkab_wp_load64 leuP; fsteps_straight; apply vkab_wp_load64 lnc
  fsteps_straight; apply vkab_wp_load64 leuP; fsteps_straight; apply vkab_wp_load64 lncmp
  sym =>
  fsteps_nogrp
  · ftactic => exact hF6.val fun h => by
                 have h0 : eu.nVerts = 0 := by have := congrArg BitVec.toNat hc; rwa [hnvN] at this
                 have := h.1.1; omega
  · ftactic => rw [vkab_bv64_mod64 hnv64, h16k] at hc
               exact hF6.val fun h => by have := h.1.2.1; unfold vkabMaxCount at this; omega
  · ftactic => exact hF6.val fun h => by
                 have h0 : eu.nHe = 0 := by have := congrArg BitVec.toNat hc; rwa [hnhN] at this
                 have := h.1.2.2.1; omega
  · ftactic => rw [vkab_bv64_mod64 hnh64, h16k] at hc
               exact hF6.val fun h => by have := h.1.2.2.2.1; unfold vkabMaxCount at this; omega
  · ftactic => exact hF6.val fun h => hc ((vkab_dcel_even_iff eu.nHe hnh64).mpr h.1.2.2.2.2.1)
  · ftactic => rw [vkab_bv64_mod64 hnf64, h2N] at hc
               exact hF6.val fun h => by have := h.1.2.2.2.2.2.1; omega
  · ftactic => rw [vkab_bv64_mod64 hnf64, h16k] at hc
               exact hF6.val fun h => by
                 have := h.1.2.2.2.2.2.2.1; unfold vkabMaxCount at this; omega
  · ftactic => exact hF6.val fun h => by
                 have h0 : eu.nCycles = 0 := by have := congrArg BitVec.toNat hc; rwa [hncN] at this
                 have := h.1.2.2.2.2.2.2.2.1; omega
  · ftactic => rw [vkab_bv64_mod64 hnc64, h16k] at hc
               exact hF6.val fun h => by
                 have := h.1.2.2.2.2.2.2.2.2.1; unfold vkabMaxCount at this; omega
  · ftactic => exact hF6.val fun h => by
                 have h0 : eu.nComponents = 0 := by
                   have := congrArg BitVec.toNat hc; rwa [hncmpN] at this
                 have := h.1.2.2.2.2.2.2.2.2.2.1; omega
  · ftactic => rw [vkab_bv64_mod64 hnv64, vkab_bv64_mod64 hncmp64] at hc
               exact hF6.val fun h => by have := h.1.2.2.2.2.2.2.2.2.2.2.1; omega
  ftactic =>
  rename_i cV cEu cHe cCy hNv0 hNv16 hNh0 hNh16 hNhEv hNf2 hNf16 hNc0 hNc16 hNcm0
  rw [vkab_bv64_mod64 hnv64, h16k] at hNv16; rw [vkab_bv64_mod64 hnh64, h16k] at hNh16
  rw [vkab_bv64_mod64 hnf64, h2N] at hNf2; rw [vkab_bv64_mod64 hnf64, h16k] at hNf16
  rw [vkab_bv64_mod64 hnc64, h16k] at hNc16
  rw [vkab_bv64_mod64 hnv64, vkab_bv64_mod64 hncmp64] at hc
  have hNvP : 0 < eu.nVerts := by have : eu.nVerts ≠ 0 := fun h => hNv0 (by rw [h]; rfl); omega
  have hNhP : 0 < eu.nHe := by have : eu.nHe ≠ 0 := fun h => hNh0 (by rw [h]; rfl); omega
  have hNcP : 0 < eu.nCycles := by have : eu.nCycles ≠ 0 := fun h => hNc0 (by rw [h]; rfl); omega
  have hNcmP : 0 < eu.nComponents := by
    have : eu.nComponents ≠ 0 := fun h => hNcm0 (by rw [h]; rfl); omega
  have hNhE : eu.nHe % 2 = 0 := (vkab_dcel_even_iff eu.nHe hnh64).mp hNhEv
  have ⟨hNvL, hNhL, hNfLo, hNfHi, hNcL, hNcmL⟩ : eu.nVerts ≤ vkabMaxCount ∧
      eu.nHe ≤ vkabMaxCount ∧ 2 ≤ eu.nFaces ∧ eu.nFaces ≤ vkabMaxCount ∧
      eu.nCycles ≤ vkabMaxCount ∧ eu.nComponents ≤ eu.nVerts := by
    unfold vkabMaxCount; omega
  have hEulEq := vkab_dcel_euler_iff hNvL hNhL hNfHi hNcmL
  have hCycEq := vkab_dcel_cyc_rel_iff hNvL hNfLo hNfHi hNcL hNcmL
  clear cV cEu cHe cCy hNv0 hNv16 hNh0 hNh16 hNhEv hNf2 hNf16 hNc0 hNc16 hNcm0 hc
    hVNe hEuNe hHeNe hCyNe lnv lnh lnf lnc lncmp leuP
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lhCap
  fsteps_nogrp
  · ftactic => rw [vkab_bv64_mod64 hHc64, vkab_bv64_mod64 hnh64] at hc
               exact hF5.val fun h => by have := h.2.1; omega
  ftactic =>
  have hCapHe0 := hc; clear hc
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lcCap
  fsteps_nogrp
  · ftactic => rw [vkab_bv64_mod64 hCc64, vkab_bv64_mod64 hnc64] at hc
               exact hF5.val fun h => by have := h.2.2; omega
  · ftactic => exact hF6.val fun h => hc (hEulEq.mpr h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic => exact hF6.val fun h => hc (hCycEq.mpr h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  ftactic =>
  rename_i hCapCy0 hEulBv
  rw [vkab_bv64_mod64 hHc64, vkab_bv64_mod64 hnh64] at hCapHe0
  rw [vkab_bv64_mod64 hCc64, vkab_bv64_mod64 hnc64] at hCapCy0
  have ⟨hHeCapOk, hCyCapOk⟩ : eu.nHe ≤ heCap ∧ eu.nCycles ≤ cycCap := ⟨by omega, by omega⟩
  have ⟨hHeLen, hCyLen⟩ : hes.length = eu.nHe ∧ cycs.length = eu.nCycles :=
    ⟨hHeLenEq hHeCapOk, hCyLenEq hCyCapOk⟩
  have hEuler : eu.nVerts + eu.nFaces = eu.nHe / 2 + 1 + eu.nComponents := hEulEq.mp hEulBv
  have hCycRel : eu.nCycles = (eu.nFaces - 1) + eu.nComponents := hCycEq.mp hc
  clear hCapHe0 hCapCy0 hEulBv hc lhCap lcCap hHeLenEq hCyLenEq hF5 hHc64 hCc64 hHcN hCcN
    hHl58 hCl58 h16k hEulEq hCycEq
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lheP
  fsteps_nogrp; ftactic =>
  clear lheP
  floop_inv
    (inv := fun (h, ()) ml => m = ml ∧ h.toNat ≤ eu.nHe ∧ VkabDcelHeAllOk eu hes h.toNat)
    (μ := fun (h, ()) => eu.nHe - h.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hj _ => by simp at hj⟩
  · rename_i ih hhLe hPrevHe
    sym =>
    fsteps_nogrp
    · ftactic =>
      rw [vkab_bv64_mod64 hnh64] at hc
      have hhLt : h.toNat < eu.nHe := by omega
      have hhL : h.toNat < hes.length := by omega
      have hh1 := vkab_bv64_add1_toNat (x := h) (by omega)
      let e := hes[h.toNat]'hhL
      obtain ⟨hvf32, hvt32, htw32, hnx32, hpv32, hfc32, lvf, lvt, ltw, lnx, lpv, lfc⟩ :=
        hHeA h.toNat hhL
      have hHaddr := vkab_bv64_mul_off hePtr h 32
      rw [← hHaddr] at lvf lvt ltw lnx lpv lfc
      have hBadHe : VkabHold (¬ (e.vFrom < eu.nVerts ∧ e.vTo < eu.nVerts ∧ e.vFrom ≠ e.vTo ∧
          e.twin < eu.nHe ∧ e.twin ≠ h.toNat ∧ e.next < eu.nHe ∧ e.prev < eu.nHe ∧
          e.faceId < eu.nFaces ∧ (hes.getD e.twin default).twin = h.toNat ∧
          (hes.getD e.twin default).vFrom = e.vTo ∧ (hes.getD e.twin default).vTo = e.vFrom ∧
          (hes.getD e.next default).prev = h.toNat ∧ (hes.getD e.next default).vFrom = e.vTo ∧
          (hes.getD e.prev default).next = h.toNat ∧ (hes.getD e.next default).faceId = e.faceId) →
          Q (6#64, ()) m) :=
        ⟨fun hN => hF6.val fun hv => hN (hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.toNat hhL)⟩
      clear hc hHaddr
      fsteps_straight; apply vkab_wp_load32 lvf; fsteps_straight; apply vkab_wp_load32 lvt
      fsteps_straight; apply vkab_wp_load32 ltw; fsteps_straight; apply vkab_wp_load32 lnx
      fsteps_straight; apply vkab_wp_load32 lpv; fsteps_straight; apply vkab_wp_load32 lfc
      sym =>
      fsteps_nogrp
      · ftactic => rw [vkab_bv64_mod64 hnv64, vkab_bv32_mod32_64 hvf32] at hc
                   exact hBadHe.val (by dsimp only [e]; omega)
      · ftactic => rw [vkab_bv64_mod64 hnv64, vkab_bv32_mod32_64 hvt32] at hc
                   exact hBadHe.val (by dsimp only [e]; omega)
      · ftactic => have := (vkab_bv32_zext_eq_zext hvf32 hvt32).mp hc
                   exact hBadHe.val (by dsimp only [e] at this ⊢; omega)
      · ftactic => rw [vkab_bv64_mod64 hnh64, vkab_bv32_mod32_64 htw32] at hc
                   exact hBadHe.val (by dsimp only [e]; omega)
      · ftactic => have := (vkab_bv32_zext_eq_bv htw32 h).mp hc
                   exact hBadHe.val (by dsimp only [e] at this ⊢; omega)
      · ftactic => rw [vkab_bv64_mod64 hnh64, vkab_bv32_mod32_64 hnx32] at hc
                   exact hBadHe.val (by dsimp only [e]; omega)
      · ftactic => rw [vkab_bv64_mod64 hnh64, vkab_bv32_mod32_64 hpv32] at hc
                   exact hBadHe.val (by dsimp only [e]; omega)
      · ftactic => rw [vkab_bv64_mod64 hnf64, vkab_bv32_mod32_64 hfc32] at hc
                   exact hBadHe.val (by dsimp only [e]; omega)
      ftactic =>
      rename_i c1 c2 c3 c4 c5 c6 c7
      rw [vkab_bv64_mod64 hnv64, vkab_bv32_mod32_64 hvf32] at c1
      rw [vkab_bv64_mod64 hnv64, vkab_bv32_mod32_64 hvt32] at c2
      rw [vkab_bv64_mod64 hnh64, vkab_bv32_mod32_64 htw32] at c4
      rw [vkab_bv64_mod64 hnh64, vkab_bv32_mod32_64 hnx32] at c6
      rw [vkab_bv64_mod64 hnh64, vkab_bv32_mod32_64 hpv32] at c7
      rw [vkab_bv64_mod64 hnf64, vkab_bv32_mod32_64 hfc32] at hc
      have hvfLt : e.vFrom < eu.nVerts := by dsimp only [e]; omega
      have hvtLt : e.vTo < eu.nVerts := by dsimp only [e]; omega
      have hvfNe : e.vFrom ≠ e.vTo := fun heq => c3 ((vkab_bv32_zext_eq_zext hvf32 hvt32).mpr heq)
      have htwLt : e.twin < eu.nHe := by dsimp only [e]; omega
      have htwNe : e.twin ≠ h.toNat := fun heq => c5 ((vkab_bv32_zext_eq_bv htw32 h).mpr heq)
      have hnxLt : e.next < eu.nHe := by dsimp only [e]; omega
      have hpvLt : e.prev < eu.nHe := by dsimp only [e]; omega
      have hfcLt : e.faceId < eu.nFaces := by dsimp only [e]; omega
      clear c1 c2 c3 c4 c5 c6 c7 hc lvf lvt ltw lnx lpv lfc
      obtain ⟨htwVf32, htwVt32, htwTw32, _, _, _, ltwVf, ltwVt, ltwTw, _, _, _⟩ :=
        hHeA e.twin (by omega)
      obtain ⟨hnxVf32, _, _, _, hnxPv32, hnxFc32, lnxVf, _, _, _, lnxPv, lnxFc⟩ :=
        hHeA e.next (by omega)
      obtain ⟨_, _, _, hpvNx32, _, _, _, _, _, lpvNx, _, _⟩ := hHeA e.prev (by omega)
      rw [← vkab_bv64_mul_zext32 hePtr e.twin htw32 32] at ltwVf ltwVt ltwTw
      rw [← vkab_bv64_mul_zext32 hePtr e.next hnx32 32] at lnxVf lnxPv lnxFc
      rw [← vkab_bv64_mul_zext32 hePtr e.prev hpv32 32] at lpvNx
      have hGdTw := vkab_dcel_he_getD (by omega : e.twin < hes.length)
      have hGdNx := vkab_dcel_he_getD (by omega : e.next < hes.length)
      have hGdPv := vkab_dcel_he_getD (by omega : e.prev < hes.length)
      fsteps_straight; apply vkab_wp_load32 ltwTw; fsteps_straight; fguard => hc
      · fsteps_straight
        have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[e.twin]'(by omega)).twin) ≠ h := by
          simpa using hc
        exact hBadHe.val fun hv => hNe ((vkab_bv32_zext_eq_bv htwTw32 h).mpr
          (by rw [← hGdTw]; exact hv.2.2.2.2.2.2.2.2.1))
      have hTwTw : (hes.getD e.twin default).twin = h.toNat := by
        rw [hGdTw]; exact (vkab_bv32_zext_eq_bv htwTw32 h).mp (by simpa using hc)
      clear hc ltwTw; fsteps_straight; apply vkab_wp_load32 ltwVf; fsteps_straight; fguard => hc
      · fsteps_straight
        have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[e.twin]'(by omega)).vFrom) ≠
            BitVec.setWidth 64 (BitVec.ofNat 32 e.vTo) := by simpa using hc
        exact hBadHe.val fun hv => hNe ((vkab_bv32_zext_eq_zext htwVf32 hvt32).mpr
          (by rw [← hGdTw]; exact hv.2.2.2.2.2.2.2.2.2.1))
      have hTwVf : (hes.getD e.twin default).vFrom = e.vTo := by
        rw [hGdTw]; exact (vkab_bv32_zext_eq_zext htwVf32 hvt32).mp (by simpa using hc)
      clear hc ltwVf; fsteps_straight; apply vkab_wp_load32 ltwVt; fsteps_straight; fguard => hc
      · fsteps_straight
        have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[e.twin]'(by omega)).vTo) ≠
            BitVec.setWidth 64 (BitVec.ofNat 32 e.vFrom) := by simpa using hc
        exact hBadHe.val fun hv => hNe ((vkab_bv32_zext_eq_zext htwVt32 hvf32).mpr
          (by rw [← hGdTw]; exact hv.2.2.2.2.2.2.2.2.2.2.1))
      have hTwVt : (hes.getD e.twin default).vTo = e.vFrom := by
        rw [hGdTw]; exact (vkab_bv32_zext_eq_zext htwVt32 hvf32).mp (by simpa using hc)
      clear hc ltwVt; fsteps_straight; apply vkab_wp_load32 lnxPv; fsteps_straight; fguard => hc
      · fsteps_straight
        have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[e.next]'(by omega)).prev) ≠ h := by
          simpa using hc
        exact hBadHe.val fun hv => hNe ((vkab_bv32_zext_eq_bv hnxPv32 h).mpr
          (by rw [← hGdNx]; exact hv.2.2.2.2.2.2.2.2.2.2.2.1))
      have hNxPv : (hes.getD e.next default).prev = h.toNat := by
        rw [hGdNx]; exact (vkab_bv32_zext_eq_bv hnxPv32 h).mp (by simpa using hc)
      clear hc lnxPv; fsteps_straight; apply vkab_wp_load32 lnxVf; fsteps_straight; fguard => hc
      · fsteps_straight
        have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[e.next]'(by omega)).vFrom) ≠
            BitVec.setWidth 64 (BitVec.ofNat 32 e.vTo) := by simpa using hc
        exact hBadHe.val fun hv => hNe ((vkab_bv32_zext_eq_zext hnxVf32 hvt32).mpr
          (by rw [← hGdNx]; exact hv.2.2.2.2.2.2.2.2.2.2.2.2.1))
      have hNxVf : (hes.getD e.next default).vFrom = e.vTo := by
        rw [hGdNx]; exact (vkab_bv32_zext_eq_zext hnxVf32 hvt32).mp (by simpa using hc)
      clear hc lnxVf; fsteps_straight; apply vkab_wp_load32 lpvNx; fsteps_straight; fguard => hc
      · fsteps_straight
        have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[e.prev]'(by omega)).next) ≠ h := by
          simpa using hc
        exact hBadHe.val fun hv => hNe ((vkab_bv32_zext_eq_bv hpvNx32 h).mpr
          (by rw [← hGdPv]; exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      have hPvNx : (hes.getD e.prev default).next = h.toNat := by
        rw [hGdPv]; exact (vkab_bv32_zext_eq_bv hpvNx32 h).mp (by simpa using hc)
      clear hc lpvNx; fsteps_straight; apply vkab_wp_load32 lnxFc; fsteps_straight; fguard => hc
      · fsteps_straight
        have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[e.next]'(by omega)).faceId) ≠
            BitVec.setWidth 64 (BitVec.ofNat 32 e.faceId) := by simpa using hc
        exact hBadHe.val fun hv => hNe ((vkab_bv32_zext_eq_zext hnxFc32 hfc32).mpr
          (by rw [← hGdNx]; exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
      have hNxFc : (hes.getD e.next default).faceId = e.faceId := by
        rw [hGdNx]; exact (vkab_bv32_zext_eq_zext hnxFc32 hfc32).mp (by simpa using hc)
      fsteps_straight; fjump
      · omega
      · refine ⟨rfl, by omega, fun j hj hjL => ?_⟩
        by_cases hjh : j = h.toNat
        · subst hjh; exact ⟨hvfLt, hvtLt, hvfNe, htwLt, htwNe, hnxLt, hpvLt, hfcLt,
            hTwTw, hTwVf, hTwVt, hNxPv, hNxVf, hPvNx, hNxFc⟩
        · exact hPrevHe j (by omega) hjL
    · ftactic =>
      rw [vkab_bv64_mod64 hnh64] at hc
      have hhEq : h.toNat = eu.nHe := by omega
      have hAllNext : ∀ (j : Nat) (hj : j < hes.length), (hes[j]'hj).next < hes.length :=
        fun j hj => by have := (hPrevHe j (by omega) hj).2.2.2.2.2.1; omega
      have hRet1 : VkabHold (cycs.foldl (fun a x => a + x.cycleLen) 0 = eu.nHe →
          VkabDcelCycAllOk eu hes cycs eu.nCycles → Q (1#64, ()) m) :=
        ⟨fun hTotEq hCyAll => hHold.val 1#64 (Or.inl rfl)
          ⟨fun _ => ⟨⟨hNvP, hNvL, hNhP, hNhL, hNhE, hNfLo, hNfHi, hNcP, hNcL, hNcmP, hNcmL,
            hHeLen, hCyLen, hEuler, hCycRel, fun j hj => hPrevHe j (by omega) hj, hTotEq,
            fun j hj => hCyAll j (by omega) hj⟩, hHeCapOk, hCyCapOk⟩, fun _ => rfl⟩⟩
      clear hhLe hPrevHe ih hc hnv64 hncmp64 hnvN hnfN hncN hncmpN hNvP hNvL hNhP hNhE
        hNfLo hNfHi hNcP hNcmP hNcmL hHeCapOk hCyCapOk hEuler hCycRel hHold euPtr hhEq
      fsteps_straight; apply vkab_wp_load64 lcyP; fsteps_straight
      clear lcyP
      floop_inv
        (inv := fun (sumLen, prevRep, c, ()) ml =>
          m = ml ∧ c.toNat ≤ eu.nCycles ∧ sumLen.toNat ≤ eu.nHe ∧
          sumLen.toNat = (cycs.take c.toNat).foldl (fun a x => a + x.cycleLen) 0 ∧
          (∀ (_hp : 0 < c.toNat),
            prevRep.toNat = (cycs.getD (c.toNat - 1) default).repHe) ∧
          VkabDcelCycAllOk eu hes cycs c.toNat)
        (μ := fun (_, _, c, ()) => eu.nCycles - c.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun hp => by simp at hp,
          fun _ hj _ => by simp at hj⟩
      · rename_i ih2 hcLe hSumLe hSumEq hPrevRepEq hPrevCy
        fsteps_straight; fguard => hc
        · have hcLt : c.toNat < eu.nCycles := by
            rw [BitVec.toNat_ofNat, vkab_bv64_mod64 hnc64] at hc; exact hc
          have hcL : c.toNat < cycs.length := by omega
          have hc1 := vkab_bv64_add1_toNat (x := c) (by omega)
          let cy := cycs[c.toNat]'hcL
          obtain ⟨hcf32, hcr32, hcl32, lcf, lcr, lcl⟩ := hCyA c.toNat hcL
          have hCaddr := vkab_bv64_mul_off cycPtr c 32
          rw [← hCaddr] at lcf lcr lcl
          have hcrZ := vkab_bv32_zext64_toNat cy.repHe hcr32
          have hclZ := vkab_bv32_zext64_toNat cy.cycleLen hcl32
          have hcfZ := vkab_bv32_zext64_toNat cy.faceId hcf32
          have hSubRem : (BitVec.ofNat 64 eu.nHe - sumLen).toNat = eu.nHe - sumLen.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hnhN]; exact hSumLe)), hnhN]
          clear hc hCaddr
          fsteps_straight; apply vkab_wp_load32 lcr; fsteps_straight; apply vkab_wp_load32 lcl
          fsteps_straight; apply vkab_wp_load32 lcf; fsteps_straight
          fguard => hc1c hc1f
          · fsteps_straight; rw [hcrZ, hnhN] at hc1c
            exact hF6.val fun hv => by
              have := (hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.toNat hcL).1
              dsimp only [cy] at hc1c; omega
          fsteps_straight; fguard => hc2c hc2f
          · fsteps_straight; rw [hclZ] at hc2c
            exact hF6.val fun hv => by
              have := (hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.toNat hcL).2.1
              dsimp only [cy] at hc2c; omega
          fsteps_straight; fguard => hc3c hc3f
          · fsteps_straight; rw [hclZ, hSubRem] at hc3c
            exact hF6.val fun hv => by
              have hTot := hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hLe := vkab_dcel_take_fold_le cycs (c.toNat + 1)
              rw [← vkab_dcel_cyc_fold_step cycs c.toNat hcL] at hLe
              dsimp only [cy] at hc3c; omega
          fsteps_straight; fguard => hc4c hc4f
          · fsteps_straight; rw [hcfZ, BitVec.toNat_ofNat, vkab_bv64_mod64 hnf64] at hc4c
            exact hF6.val fun hv => by
              have := (hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.toNat hcL).2.2.1
              dsimp only [cy] at hc4c; omega
          rw [hcrZ, hnhN] at hc1f; rw [hclZ] at hc2f; rw [hclZ, hSubRem] at hc3f
          rw [hcfZ, BitVec.toNat_ofNat, vkab_bv64_mod64 hnf64] at hc4f
          have hRepLt : cy.repHe < eu.nHe := by dsimp only [cy]; omega
          have hLenLo : 2 ≤ cy.cycleLen := by dsimp only [cy]; omega
          have hLenRem : cy.cycleLen ≤ eu.nHe - sumLen.toNat := by dsimp only [cy]; omega
          have hFidLt : cy.faceId < eu.nFaces := by dsimp only [cy]; omega
          clear hc1f hc2f hc3f hc4f lcf lcr lcl hSubRem hcfZ
          fsteps_straight
          apply wp_join_group (ts := [])
            (P := fun () ml => m = ml ∧
              ∀ (hp : 0 < c.toNat),
                (cycs[c.toNat - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hcL)).repHe <
                  cy.repHe)
          · rintro _Jpr ⟨⟩ _ ⟨rfl, hRepMono⟩
            fsteps_straight
            floop_inv
              (inv := fun (cur, step, ()) ml =>
                m = ml ∧ step.toNat ≤ cy.cycleLen ∧
                cur.toNat = vkabDcelWalkNext hes cy.repHe step.toNat ∧
                ∀ k, k < step.toNat →
                  let ck := vkabDcelWalkNext hes cy.repHe k
                  (hes.getD ck default).faceId = cy.faceId ∧ (0 < k → cy.repHe < ck))
              (μ := fun (_, step, ()) => cy.cycleLen - step.toNat)
            · fjump; exact ⟨rfl, Nat.zero_le _, hcrZ, fun _ hk => by simp at hk⟩
            · rename_i ih3 hStLe hCurEq hPrevSt
              fsteps_straight; fguard => hc
              · have hStLt : step.toNat < cy.cycleLen := by rw [hclZ] at hc; exact hc
                have hSt1 := vkab_bv64_add1_toNat (x := step) (by omega)
                have hCurLt : cur.toNat < hes.length := by
                  rw [hCurEq]; exact vkab_dcel_walk_lt (by omega) hAllNext step.toNat
                obtain ⟨_, _, _, hCurNx32, _, hCurFc32, _, _, _, lCurNx, _, lCurFc⟩ :=
                  hHeA cur.toNat hCurLt
                have hCurAddr := vkab_bv64_mul_off hePtr cur 32
                rw [← hCurAddr] at lCurNx lCurFc
                have hGdCur := vkab_dcel_he_getD hCurLt
                clear hc hCurAddr
                fsteps_straight; apply vkab_wp_load32 lCurFc; fsteps_straight; fguard => hcFc hcFcF
                · fsteps_straight
                  have hNe : BitVec.setWidth 64 (BitVec.ofNat 32 (hes[cur.toNat]'hCurLt).faceId) ≠
                      BitVec.setWidth 64 (BitVec.ofNat 32 cy.faceId) := by simpa using hcFc
                  exact hF6.val fun hv => hNe ((vkab_bv32_zext_eq_zext hCurFc32 hcf32).mpr (by
                    have h1 := ((hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.toNat hcL).2.2.2.2.2
                      step.toNat hStLt).1
                    rw [← hCurEq, hGdCur] at h1; exact h1))
                have hFcEq : (hes.getD (vkabDcelWalkNext hes cy.repHe step.toNat) default).faceId =
                    cy.faceId := by
                  rw [← hCurEq, hGdCur]; exact (vkab_bv32_zext_eq_zext hCurFc32 hcf32).mp
                    (by simpa using hcFcF)
                clear hcFcF lCurFc
                fsteps_straight
                apply wp_join_group (ts := [])
                  (P := fun () ml => m = ml ∧ (0 < step.toNat → cy.repHe < cur.toNat))
                · rintro _Jst ⟨⟩ _ ⟨rfl, hRepGt⟩
                  fsteps_straight; apply vkab_wp_load32 lCurNx
                  fsteps_straight; fjump
                  · omega
                  · refine ⟨rfl, by omega, ?_, fun k hk => ?_⟩
                    · rw [hSt1]; unfold vkabDcelWalkNext
                      rw [← hCurEq, hGdCur, vkab_bv32_zext64_toNat _ hCurNx32]
                    · by_cases hks : k = step.toNat
                      · subst hks; exact ⟨hFcEq, fun hp => by rw [← hCurEq]; exact hRepGt hp⟩
                      · exact hPrevSt k (by omega)
                · intro _Jst _hJst
                  fsteps_straight; fguard => hStPos0 hStPosF
                  · fsteps_straight; fguard => hcRep hcRepF
                    · fsteps_straight; rw [hcrZ] at hcRep
                      exact hF6.val fun hv => by
                        have h1 := ((hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.toNat hcL).2.2.2.2.2
                          step.toNat hStLt).2 hStPos0
                        rw [← hCurEq] at h1; dsimp only [cy] at hcRep; omega
                    · fsteps_straight; apply _hJst; rw [hcrZ] at hcRepF
                      exact ⟨rfl, fun _ => by dsimp only [cy] at hcRepF ⊢; omega⟩
                  · fsteps_straight; apply _hJst; exact ⟨rfl, fun hp => by omega⟩
              · have hStEq : step.toNat = cy.cycleLen := by rw [hclZ] at hc; omega
                rw [hStEq] at hCurEq hPrevSt; clear hc
                fsteps_straight; fguard => hc
                · fsteps_straight
                  have hNe : cur ≠ BitVec.setWidth 64 (BitVec.ofNat 32 cy.repHe) := by
                    simpa using hc
                  exact hF6.val fun hv => hNe (by
                    have h1 := (hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.toNat hcL).2.2.2.2.1
                    apply BitVec.eq_of_toNat_eq; rw [hCurEq, hcrZ]; exact h1)
                · fsteps_straight; fjump
                  · omega
                  · have hEqC : cur = BitVec.setWidth 64 (BitVec.ofNat 32 cy.repHe) := by
                      simpa using hc
                    have hWalkEnd : vkabDcelWalkNext hes cy.repHe cy.cycleLen = cy.repHe := by
                      have := congrArg BitVec.toNat hEqC; rw [hCurEq, hcrZ] at this; exact this
                    have hSumAdd :
                        (sumLen + BitVec.setWidth 64 (BitVec.ofNat 32 cy.cycleLen)).toNat =
                        sumLen.toNat + cy.cycleLen := by
                      rw [BitVec.toNat_add, hclZ, Nat.mod_eq_of_lt (by omega)]
                    refine ⟨rfl, by rw [hc1]; omega, by rw [hSumAdd]; omega, ?_, ?_,
                      fun j hj hjL => ?_⟩
                    · rw [hSumAdd, hSumEq, hc1]; exact vkab_dcel_cyc_fold_step cycs c.toNat hcL
                    · intro _; rw [hcrZ, show (c + 1).toNat = c.toNat + 1 from hc1,
                        Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem hcL]; rfl
                    · by_cases hjc : j = c.toNat
                      · subst hjc; exact ⟨hRepLt, hLenLo, hFidLt, hRepMono, hWalkEnd, hPrevSt⟩
                      · exact hPrevCy j (by omega) hjL
          · intro _Jpr _hJpr
            fsteps_straight; fguard => hcPos hcZero
            · have hPrevIdx : c.toNat - 1 < cycs.length := by omega
              have hPrevGet : (cycs.getD (c.toNat - 1) default).repHe =
                  (cycs[c.toNat - 1]'hPrevIdx).repHe := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPrevIdx]; rfl
              fsteps_straight; fguard => hcLeP hcGtP
              · fsteps_straight; rw [hcrZ, hPrevRepEq hcPos, hPrevGet] at hcLeP
                exact hF6.val fun hv => by
                  have h1 := (hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.toNat hcL).2.2.2.1 hcPos
                  dsimp only [cy] at hcLeP; omega
              · fsteps_straight; apply _hJpr; rw [hcrZ, hPrevRepEq hcPos, hPrevGet] at hcGtP
                exact ⟨rfl, fun _ => by dsimp only [cy] at hcGtP ⊢; omega⟩
            · fsteps_straight; apply _hJpr; exact ⟨rfl, fun hp => by omega⟩
        · have hcEq : c.toNat = eu.nCycles := by
            rw [BitVec.toNat_ofNat, vkab_bv64_mod64 hnc64] at hc; omega
          rw [hcEq, ← hCyLen, List.take_length] at hSumEq; clear hc
          fsteps_straight; fguard => hcSum hcSumF
          · fsteps_straight
            have hNe : sumLen ≠ BitVec.ofNat 64 eu.nHe := by simpa using hcSum
            exact hF6.val fun hv => hNe (by
              apply BitVec.eq_of_toNat_eq; rw [hSumEq, hnhN]
              exact hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · fsteps_straight
            have hEqS : sumLen = BitVec.ofNat 64 eu.nHe := by simpa using hcSumF
            have hTotEq : cycs.foldl (fun a x => a + x.cycleLen) 0 = eu.nHe := by
              have := congrArg BitVec.toNat hEqS; rw [hSumEq, hnhN] at this; exact this
            exact hRet1.val hTotEq (fun j hj hjL => hPrevCy j (by omega) hjL)

#assert_std3 vkab_check_trim_dcel2d_wp

/-! ## 3. Functions `13` & `14`: `vkab_jet8_lt_wp` & `vkab_jet8_valid_wp` -/

private theorem vkab_jet_halfPlane_zero (tx ty : Int) :
    atotalHalfPlane tx ty = 0 ↔ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold atotalHalfPlane; split <;> simp [*]

private theorem vkab_jet_vec_step_eq (a b : List Int) (k rem : Nat)
    (heq : a.getD k 0 = b.getD k 0) :
    atotalJetVecLtFrom a b k (rem + 1) = atotalJetVecLtFrom a b (k + 1) rem := by
  change (if a.getD k 0 < b.getD k 0 then true
    else if b.getD k 0 < a.getD k 0 then false
    else atotalJetVecLtFrom a b (k + 1) rem) = _
  rw [heq]; simp only [Int.lt_irrefl, ↓reduceIte]

private theorem vkab_bv64_slt0_false {v : Int} (hv : vkabInI64 v)
    (h : (BitVec.ofInt 64 v).slt (0 : BitVec 64) = false) : ¬ v < 0 := fun hlt => by
  have h0I : vkabInI64 0 := ⟨by decide, by decide⟩
  change (BitVec.ofInt 64 v).slt (BitVec.ofInt 64 0) = false at h
  rw [(vkab_bv64_slt_iff hv h0I).mpr hlt] at h; cases h

private theorem vkab_bv64_0slt_false {v : Int} (hv : vkabInI64 v)
    (h : (0 : BitVec 64).slt (BitVec.ofInt 64 v) = false) : ¬ 0 < v := fun hlt => by
  have h0I : vkabInI64 0 := ⟨by decide, by decide⟩
  change (BitVec.ofInt 64 0).slt (BitVec.ofInt 64 v) = false at h
  rw [(vkab_bv64_slt_iff h0I hv).mpr hlt] at h; cases h

private theorem vkab_jet_cross_inI64 {a b : AtotalJetSectorModel}
    (ha : atotalJetValid a) (hb : atotalJetValid b) :
    vkabInI64 (a.tx * b.ty - a.ty * b.tx) := by
  have h1 := ha.2.2.2.1; have h2 := ha.2.2.2.2.1
  have h3 := hb.2.2.2.1; have h4 := hb.2.2.2.2.1
  unfold atotalCoordBounded atotalMaxCoord at h1 h2 h3 h4
  have hp1 : -(2 ^ 40 : Int) ≤ a.tx * b.ty ∧ a.tx * b.ty ≤ 2 ^ 40 := by
    have := Int.mul_nonneg (a := 2 ^ 20 - a.tx) (b := 2 ^ 20 - b.ty) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 20 + a.tx) (b := 2 ^ 20 + b.ty) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 20 - a.tx) (b := 2 ^ 20 + b.ty) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 20 + a.tx) (b := 2 ^ 20 - b.ty) (by omega) (by omega)
    constructor <;> grind
  have hp2 : -(2 ^ 40 : Int) ≤ a.ty * b.tx ∧ a.ty * b.tx ≤ 2 ^ 40 := by
    have := Int.mul_nonneg (a := 2 ^ 20 - a.ty) (b := 2 ^ 20 - b.tx) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 20 + a.ty) (b := 2 ^ 20 + b.tx) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 20 - a.ty) (b := 2 ^ 20 + b.tx) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 20 + a.ty) (b := 2 ^ 20 - b.tx) (by omega) (by omega)
    constructor <;> grind
  unfold vkabInI64; omega

/-- 13. `brep_vkab_jet8_lt`: exact order-8 Plücker + Taylor/Puiseux jet strict comparator. -/
public theorem vkab_jet8_lt_wp (Γ : Env) :
    ∀ xs m Q X, vkabJet8LtSpec xs m Q X → Func.wp Γ brep_vkab_jet8_lt.body xs m Q X := by
  dsimp [brep_vkab_jet8_lt, vkabJet8LtSpec]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, haVal, hbVal, hQ⟩
  have hHold : VkabHold (Q (if atotalJetLtBool a b then 1#64 else 0#64, ()) m) := ⟨hQ⟩
  clear hQ
  have hT1 : VkabHold (atotalJetLtBool a b = true → Q (1#64, ()) m) :=
    ⟨fun h => by have := hHold.val; simp only [h, ↓reduceIte] at this; exact this⟩
  have hF0 : VkabHold (atotalJetLtBool a b = false → Q (0#64, ()) m) :=
    ⟨fun h => by
      have := hHold.val; simp only [h, Bool.false_eq_true, ↓reduceIte] at this; exact this⟩
  rcases hA with ⟨⟨haxI, hayI, _, hcaI, _⟩, lax, lay, lca, _⟩
  rcases hB with ⟨⟨hbxI, hbyI, _, hcbI, _⟩, lbx, lby, lcb, _⟩
  have h0I : vkabInI64 0 := ⟨by decide, by decide⟩
  have hCrI := vkab_jet_cross_inI64 haVal hbVal
  have hCrEq : BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
      BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx =
      BitVec.ofInt 64 (a.tx * b.ty - a.ty * b.tx) := by
    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_sub]
  have hHaLt : atotalHalfPlane a.tx a.ty < 2 := by unfold atotalHalfPlane; split <;> omega
  have hHbLt : atotalHalfPlane b.tx b.ty < 2 := by unfold atotalHalfPlane; split <;> omega
  have hHaN := vkab_bv64_ofNat_toNat (n := atotalHalfPlane a.tx a.ty) (by omega)
  have hHbN := vkab_bv64_ofNat_toNat (n := atotalHalfPlane b.tx b.ty) (by omega)
  unfold Func.wp brep_vkab_jet8_lt_body
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lax
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lay
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lbx
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lby
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64])
    (P := fun (ha, ()) ml => m = ml ∧ ha = BitVec.ofNat 64 (atotalHalfPlane a.tx a.ty))
  · rintro _Ja ⟨ha, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    apply wp_join_group (ts := [i64])
      (P := fun (hb, ()) ml => m = ml ∧ hb = BitVec.ofNat 64 (atotalHalfPlane b.tx b.ty))
    · rintro _Jb ⟨hb, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          rw [vkab_bv64_mod64 (by omega), vkab_bv64_mod64 (by omega)] at hc
          have hne : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true :=
            bne_iff_ne.mpr (by omega)
          exact hT1.val (by unfold atotalJetLtBool; dsimp only; simp [hne, hc])
      · ftactic =>
          rw [vkab_bv64_mod64 (by omega), vkab_bv64_mod64 (by omega)] at hc
          have hne : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true :=
            bne_iff_ne.mpr (by omega)
          have hnl : ¬ atotalHalfPlane a.tx a.ty < atotalHalfPlane b.tx b.ty := by omega
          exact hF0.val (by unfold atotalJetLtBool; dsimp only; simp [hne, hnl])
      · ftactic =>
          rename_i hge1 hle1
          rw [vkab_bv64_mod64 (by omega), vkab_bv64_mod64 (by omega)] at hge1 hle1
          have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by omega
          rw [hCrEq] at hc
          have hPos := (vkab_bv64_slt_iff h0I hCrI).mp hc
          exact hT1.val (by
            unfold atotalJetLtBool; dsimp only
            simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hPos, ↓reduceIte])
      · ftactic =>
          rename_i hge1 hle1 hNpos
          rw [vkab_bv64_mod64 (by omega), vkab_bv64_mod64 (by omega)] at hge1 hle1
          have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by omega
          rw [hCrEq] at hNpos hc
          have hNeg := (vkab_bv64_slt_iff hCrI h0I).mp hc
          have hNp : ¬ 0 < a.tx * b.ty - a.ty * b.tx := by omega
          exact hF0.val (by unfold atotalJetLtBool; dsimp only
                            simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hNp, hNeg,
                              ↓reduceIte])
      ftactic =>
      rename_i hge1 hle1 hNpos
      rw [vkab_bv64_mod64 (by omega), vkab_bv64_mod64 (by omega)] at hge1 hle1
      have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by omega
      rw [hCrEq] at hNpos hc
      have hNp : ¬ 0 < a.tx * b.ty - a.ty * b.tx := vkab_bv64_0slt_false hCrI hNpos
      have hNn : ¬ a.tx * b.ty - a.ty * b.tx < 0 := vkab_bv64_slt0_false hCrI hc
      have hBoolEq : atotalJetLtBool a b = atotalJetVecLtFrom a.jetC b.jetC 0 8 := by
        unfold atotalJetLtBool; dsimp only
        simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hNp, hNn, ↓reduceIte]
      clear hge1 hle1 hNpos hc hCrEq lax lay lbx lby haxI hayI hbxI hbyI
      floop_inv
        (inv := fun (k, ()) ml =>
          m = ml ∧ k.toNat ≤ 8 ∧
          atotalJetLtBool a b = atotalJetVecLtFrom a.jetC b.jetC k.toNat (8 - k.toNat))
        (μ := fun (k, ()) => 8 - k.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, hBoolEq⟩
      · rename_i ih hkLe hVecEq
        sym =>
        fsteps_nogrp
        · ftactic =>
            have h8 : (8 : BitVec 64).toNat = 8 := rfl; have hkLt : k.toNat < 8 := by omega
            have hk1 := vkab_bv64_add1_toNat (x := k) (by omega)
            have l1 := lca k.toNat hkLt; rw [← vkab_bv64_mul_off (aPtr + 16#64) k 8] at l1
            have l2 := lcb k.toNat hkLt; rw [← vkab_bv64_mul_off (bPtr + 16#64) k 8] at l2
            have h1I := hcaI k.toNat hkLt; have h2I := hcbI k.toNat hkLt
            have hRem : 8 - k.toNat = (8 - (k.toNat + 1)) + 1 := by omega
            sym =>
            fsteps_nogrp; ftactic => apply vkab_wp_load64 l1
            fsteps_nogrp; ftactic => apply vkab_wp_load64 l2
            fsteps_nogrp
            · ftactic =>
                have hlt := (vkab_bv64_slt_iff h1I h2I).mp hc
                exact hT1.val (by rw [hVecEq, hRem]; unfold atotalJetVecLtFrom
                                  simp only [hlt, ↓reduceIte])
            · ftactic =>
                have hgt := (vkab_bv64_slt_iff h2I h1I).mp hc
                have hnl : ¬ a.jetC.getD k.toNat 0 < b.jetC.getD k.toNat 0 := by omega
                exact hF0.val (by rw [hVecEq, hRem]; unfold atotalJetVecLtFrom
                                  simp only [hnl, hgt, ↓reduceIte])
            · ftactic => omega
            · ftactic =>
                rename_i hNlt
                have h1n : ¬ a.jetC.getD k.toNat 0 < b.jetC.getD k.toNat 0 := fun h => by
                  rw [(vkab_bv64_slt_iff h1I h2I).mpr h] at hNlt; cases hNlt
                have h2n : ¬ b.jetC.getD k.toNat 0 < a.jetC.getD k.toNat 0 := fun h => by
                  rw [(vkab_bv64_slt_iff h2I h1I).mpr h] at hc; cases hc
                have heq : a.jetC.getD k.toNat 0 = b.jetC.getD k.toNat 0 := by omega
                refine ⟨rfl, by omega, ?_⟩
                rw [hVecEq, hRem, vkab_jet_vec_step_eq _ _ _ _ heq, hk1]
        · ftactic =>
            have h8 : (8 : BitVec 64).toNat = 8 := rfl; have hk8 : k.toNat = 8 := by omega
            rw [hk8] at hVecEq; exact hF0.val hVecEq
    · intro _Jb _hJb
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hpos := (vkab_bv64_slt_iff h0I hbyI).mp hc
          exact ⟨rfl, by rw [(vkab_jet_halfPlane_zero b.tx b.ty).mpr (Or.inl hpos)]; rfl⟩
      · ftactic =>
          rename_i _ hy0
          have hy := (vkab_bv64_ofInt_eq_iff hbyI h0I).mp hy0
          have hx := (vkab_bv64_slt_iff h0I hbxI).mp hc
          exact ⟨rfl, by rw [(vkab_jet_halfPlane_zero b.tx b.ty).mpr (Or.inr ⟨hy, hx⟩)]; rfl⟩
      · ftactic =>
          rename_i hny hy0
          have h1 : ¬ 0 < b.ty := vkab_bv64_0slt_false hbyI hny
          have h2 : ¬ 0 < b.tx := vkab_bv64_0slt_false hbxI hc
          have h3 : atotalHalfPlane b.tx b.ty = 1 := by
            unfold atotalHalfPlane; simp only [h1, h2, and_false, or_self, ↓reduceIte]
          exact ⟨rfl, by rw [h3]; rfl⟩
      · ftactic =>
          rename_i hny
          have h1 : ¬ 0 < b.ty := vkab_bv64_0slt_false hbyI hny
          have h2 : b.ty ≠ 0 := fun h => hc ((vkab_bv64_ofInt_eq_iff hbyI h0I).mpr h)
          have h3 : atotalHalfPlane b.tx b.ty = 1 := by
            unfold atotalHalfPlane; simp only [h1, h2, false_and, or_self, ↓reduceIte]
          exact ⟨rfl, by rw [h3]; rfl⟩
  · intro _Ja _hJa
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hpos := (vkab_bv64_slt_iff h0I hayI).mp hc
        exact ⟨rfl, by rw [(vkab_jet_halfPlane_zero a.tx a.ty).mpr (Or.inl hpos)]; rfl⟩
    · ftactic =>
        rename_i _ hy0
        have hy := (vkab_bv64_ofInt_eq_iff hayI h0I).mp hy0
        have hx := (vkab_bv64_slt_iff h0I haxI).mp hc
        exact ⟨rfl, by rw [(vkab_jet_halfPlane_zero a.tx a.ty).mpr (Or.inr ⟨hy, hx⟩)]; rfl⟩
    · ftactic =>
        rename_i hny hy0
        have h1 : ¬ 0 < a.ty := vkab_bv64_0slt_false hayI hny
        have h2 : ¬ 0 < a.tx := vkab_bv64_0slt_false haxI hc
        have h3 : atotalHalfPlane a.tx a.ty = 1 := by
          unfold atotalHalfPlane; simp only [h1, h2, and_false, or_self, ↓reduceIte]
        exact ⟨rfl, by rw [h3]; rfl⟩
    · ftactic =>
        rename_i hny
        have h1 : ¬ 0 < a.ty := vkab_bv64_0slt_false hayI hny
        have h2 : a.ty ≠ 0 := fun h => hc ((vkab_bv64_ofInt_eq_iff hayI h0I).mpr h)
        have h3 : atotalHalfPlane a.tx a.ty = 1 := by
          unfold atotalHalfPlane; simp only [h1, h2, false_and, or_self, ↓reduceIte]
        exact ⟨rfl, by rw [h3]; rfl⟩

#assert_std3 vkab_jet8_lt_wp

/-- 14. `brep_vkab_jet8_valid`: exact order-8 contact-jet sector validity predicate. -/
public theorem vkab_jet8_valid_wp (Γ : Env) :
    ∀ xs m Q X, vkabJet8ValidSpec xs m Q X → Func.wp Γ brep_vkab_jet8_valid.body xs m Q X := by
  dsimp [brep_vkab_jet8_valid, vkabJet8ValidSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X ⟨s, hS, hQ⟩
  have hHold : VkabHold (∀ r : BitVec 64, (r = 1#64 ↔ atotalJetValid s) →
      (r = 0#64 ∨ r = 1#64) → Q (r, ()) m) := ⟨hQ⟩
  clear hQ
  have hF0 : VkabHold (¬ atotalJetValid s → Q (0#64, ()) m) :=
    ⟨fun hN => hHold.val 0#64 ⟨fun h => absurd h (by decide), fun hv => absurd hv hN⟩ (Or.inl rfl)⟩
  rcases hS with ⟨⟨htxI, htyI, hLenC, hcI, hjo32, _⟩, ltx, lty, lc, ljo, _⟩
  have hjoZ := vkab_bv32_zext64_toNat s.jetOrd hjo32
  have h0I : vkabInI64 0 := ⟨by decide, by decide⟩
  have h8N : (8 : BitVec 64).toNat = 8 := rfl
  unfold Func.wp brep_vkab_jet8_valid_body
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load32 ljo
  fsteps_nogrp
  · ftactic =>
      have h0 : s.jetOrd = 0 := by have := congrArg BitVec.toNat hc; rwa [hjoZ] at this
      exact hF0.val fun h => by have := h.2.1; omega
  · ftactic =>
      rw [vkab_bv32_mod32_64 hjo32, h8N] at hc
      exact hF0.val fun h => by have := h.2.2.1; unfold atotalMaxJetOrd at this; omega
  ftactic =>
  rename_i hjoNe0
  rw [vkab_bv32_mod32_64 hjo32, h8N] at hc
  have hjoLo : 1 ≤ s.jetOrd := by
    have : s.jetOrd ≠ 0 := fun h0 => hjoNe0 (by apply BitVec.eq_of_toNat_eq; rw [hjoZ, h0]; rfl)
    omega
  have hjoHi : s.jetOrd ≤ atotalMaxJetOrd := by unfold atotalMaxJetOrd; omega
  clear hjoNe0 hc ljo
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 ltx
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lty
  fsteps_nogrp
  · ftactic => exact hF0.val fun h => by
                 have := vkab_bv64_shift_fail htxI (B := 1048576) (by decide) hc
                 have := h.2.2.2.1; unfold atotalCoordBounded atotalMaxCoord at this; omega
  · ftactic => exact hF0.val fun h => by
                 have := vkab_bv64_shift_fail htyI (B := 1048576) (by decide) hc
                 have := h.2.2.2.2.1; unfold atotalCoordBounded atotalMaxCoord at this; omega
  ftactic =>
  rename_i htxOk
  have htxB : atotalCoordBounded s.tx := by
    have := vkab_bv64_shift_ok htxI (B := 1048576) (by decide) htxOk
    unfold atotalCoordBounded atotalMaxCoord; omega
  have htyB : atotalCoordBounded s.ty := by
    have := vkab_bv64_shift_ok htyI (B := 1048576) (by decide) hc
    unfold atotalCoordBounded atotalMaxCoord; omega
  clear htxOk hc ltx lty
  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ (s.tx ≠ 0 ∨ s.ty ≠ 0))
  · rintro _Jnz ⟨⟩ _ ⟨rfl, hNz⟩
    floop_inv
      (inv := fun (k, ()) ml =>
        m = ml ∧ k.toNat ≤ 8 ∧
        (∀ j, j < k.toNat → atotalCoordBounded (s.jetC.getD j 0)) ∧
        (∀ j, s.jetOrd ≤ j → j < k.toNat → s.jetC.getD j 0 = 0))
      (μ := fun (k, ()) => 8 - k.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hj => by simp at hj, fun _ _ hj => by simp at hj⟩
    · rename_i ih hkLe hBPrev hZPrev
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < 8 := by omega
          have hk1 := vkab_bv64_add1_toNat (x := k) (by omega)
          have lck := lc k.toNat hkLt; rw [← vkab_bv64_mul_off (sPtr + 16#64) k 8] at lck
          have hckI := hcI k.toNat hkLt
          sym =>
          fsteps_nogrp; ftactic => apply vkab_wp_load64 lck
          fsteps_nogrp
          · ftactic => exact hF0.val fun h => by
                         have := vkab_bv64_shift_fail hckI (B := 1048576) (by decide) hc
                         have := h.2.2.2.2.2.2.1 k.toNat hkLt
                         unfold atotalCoordBounded atotalMaxCoord at this; omega
          ftactic =>
          have hckB : atotalCoordBounded (s.jetC.getD k.toNat 0) := by
            have := vkab_bv64_shift_ok hckI (B := 1048576) (by decide) hc
            unfold atotalCoordBounded atotalMaxCoord; omega
          clear hc lck
          apply wp_join_group (ts := [])
            (P := fun () ml => m = ml ∧ (s.jetOrd ≤ k.toNat → s.jetC.getD k.toNat 0 = 0))
          · rintro _Jk ⟨⟩ _ ⟨rfl, hZk⟩
            sym =>
            fsteps_nogrp
            · ftactic => omega
            · ftactic =>
                refine ⟨rfl, by omega, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
                · by_cases hjk : j = k.toNat
                  · subst hjk; exact hckB
                  · exact hBPrev j (by omega)
                · by_cases hjk : j = k.toNat
                  · subst hjk; exact hZk hj1
                  · exact hZPrev j hj1 (by omega)
          · intro _Jk _hJk
            sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hGe0; rw [vkab_bv32_mod32_64 hjo32] at hGe0
                exact hF0.val fun h => hc ((vkab_bv64_ofInt_eq_iff hckI h0I).mpr
                  (h.2.2.2.2.2.2.2 k.toNat hGe0 hkLt))
            · ftactic => exact ⟨rfl, fun _ => (vkab_bv64_ofInt_eq_iff hckI h0I).mp hc⟩
            · ftactic => rw [vkab_bv32_mod32_64 hjo32] at hc; exact ⟨rfl, fun hge => by omega⟩
      · ftactic =>
          have hk8 : k.toNat = 8 := by omega
          rw [hk8] at hBPrev hZPrev
          exact hHold.val 1#64
            ⟨fun _ => ⟨hLenC, hjoLo, hjoHi, htxB, htyB, hNz, hBPrev, hZPrev⟩, fun _ => rfl⟩
            (Or.inr rfl)
  · intro _Jnz _hJnz
    sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hx0
        have h1 := (vkab_bv64_ofInt_eq_iff htxI h0I).mp hx0
        have h2 := (vkab_bv64_ofInt_eq_iff htyI h0I).mp hc
        exact hF0.val fun h => by rcases h.2.2.2.2.2.1 with h | h <;> omega
    · ftactic => exact ⟨rfl, Or.inr fun h0 => hc ((vkab_bv64_ofInt_eq_iff htyI h0I).mpr h0)⟩
    · ftactic => exact ⟨rfl, Or.inl fun h0 => hc ((vkab_bv64_ofInt_eq_iff htxI h0I).mpr h0)⟩

#assert_std3 vkab_jet8_valid_wp

/-! ## 4. Function `15`: `vkab_sort_jet8_sectors_wp` -/

private def vkabInsertDownWeak : List AtotalJetSectorModel → Nat → List AtotalJetSectorModel
  | xs, 0 => xs
  | xs, j + 1 =>
      let prev := xs.getD j default
      let cur := xs.getD (j + 1) default
      if atotalJetLtBool cur prev then vkabInsertDownWeak (atotalSwapAt xs j (j + 1)) j else xs

private def vkabInsertLoopWeak (xs : List AtotalJetSectorModel) :
    Nat → Nat → List AtotalJetSectorModel
  | _, 0 => xs
  | i, rem + 1 => vkabInsertLoopWeak (vkabInsertDownWeak xs i) (i + 1) rem

private theorem vkab_swapAt_len (xs : List AtotalJetSectorModel) (i j : Nat) :
    (atotalSwapAt xs i j).length = xs.length := by unfold atotalSwapAt; simp

private theorem vkab_swapAt_eq_append {xs : List AtotalJetSectorModel} {j : Nat}
    (hj : j + 1 < xs.length) :
    atotalSwapAt xs j (j + 1) =
      xs.take j ++ (xs[j + 1]'hj :: xs[j]'(by omega) :: xs.drop (j + 2)) := by
  have h1 : xs.getD j default = xs[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (j + 1) default = xs[j + 1]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  apply List.ext_getElem
  · rw [vkab_swapAt_len]; simp; omega
  · intro k hk1 hk2
    have htl : (xs.take j).length = j := List.length_take_of_le (by omega)
    rw [vkab_swapAt_len] at hk1
    unfold atotalSwapAt; dsimp only
    by_cases hkj1 : k = j + 1
    · subst hkj1
      simp only [List.getElem_set, ↓reduceIte, h1]
      rw [List.getElem_append_right (by omega)]; simp [htl]
    · by_cases hkj : k = j
      · subst hkj
        simp only [List.getElem_set, show k + 1 ≠ k by omega, ↓reduceIte, h2]
        rw [List.getElem_append_right (by omega)]; simp [htl]
      · simp [show j + 1 ≠ k by omega, show j ≠ k by omega]
        by_cases hklt : k < j
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · rw [List.getElem_append_right (by omega)]
          have hsub : k - (xs.take j).length = (k - j - 2) + 2 := by omega
          have : (xs[j + 1]'hj :: xs[j]'(by omega) :: xs.drop (j + 2))[k - (xs.take j).length]'(by
              simp [htl]; omega) =
              (xs[j + 1]'hj :: xs[j]'(by omega) :: xs.drop (j + 2))[(k - j - 2) + 2]'(by
              simp; omega) := by congr 1
          rw [this, List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega

private theorem vkab_swapAt_perm {xs : List AtotalJetSectorModel} {j : Nat}
    (hj : j + 1 < xs.length) : List.Perm xs (atotalSwapAt xs j (j + 1)) := by
  have hsp : xs = xs.take j ++ (xs[j]'(by omega) :: xs[j + 1]'hj :: xs.drop (j + 2)) := by
    calc xs = xs.take j ++ xs.drop j := (List.take_append_drop j xs).symm
      _ = xs.take j ++ (xs[j]'(by omega) :: xs.drop (j + 1)) := by
            rw [List.drop_eq_getElem_cons (by omega)]
      _ = xs.take j ++ (xs[j]'(by omega) :: xs[j + 1]'hj :: xs.drop (j + 2)) := by
            rw [List.drop_eq_getElem_cons hj]
  rw [vkab_swapAt_eq_append hj]; conv => lhs; rw [hsp]
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

private theorem vkab_insertDownWeak_perm (xs : List AtotalJetSectorModel) (j : Nat)
    (hj : j < xs.length) : List.Perm xs (vkabInsertDownWeak xs j) := by
  induction j generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    unfold vkabInsertDownWeak; dsimp only
    split
    · exact (vkab_swapAt_perm hj).trans (ih _ (by rw [vkab_swapAt_len]; omega))
    · exact List.Perm.refl _

private theorem vkab_insertLoopWeak_perm (xs : List AtotalJetSectorModel) (i rem : Nat)
    (h : i + rem ≤ xs.length) : List.Perm xs (vkabInsertLoopWeak xs i rem) := by
  induction rem generalizing xs i with
  | zero => exact List.Perm.refl _
  | succ r ih =>
    unfold vkabInsertLoopWeak
    have hp := vkab_insertDownWeak_perm xs i (by omega)
    exact hp.trans (ih _ (i + 1) (by rw [← hp.length_eq]; omega))

private theorem vkab_insertDownWeak_eq_some (xs ys : List AtotalJetSectorModel) (j : Nat)
    (h : atotalInsertDown xs j = some ys) : vkabInsertDownWeak xs j = ys := by
  induction j generalizing xs with
  | zero => simp [atotalInsertDown] at h; subst h; rfl
  | succ k ih =>
    unfold atotalInsertDown at h; unfold vkabInsertDownWeak; dsimp only at h ⊢
    by_cases hlt : atotalJetLtBool (List.getD xs k default) (List.getD xs (k + 1) default) = true
    · simp only [hlt] at h; cases h
      have hnl : atotalJetLtBool (List.getD ys (k + 1) default) (List.getD ys k default) = false :=
        Bool.eq_false_iff.mpr fun hrev =>
          (atotal_jet_lt_strict_order.2.1 _ _ hlt) hrev
      simp only [hnl, Bool.false_eq_true, ↓reduceIte]
    · simp only [hlt] at h
      by_cases hgt : atotalJetLtBool (List.getD xs (k + 1) default) (List.getD xs k default) = true
      · simp only [hgt] at h; simp only [hgt, ↓reduceIte]; exact ih _ h
      · simp only [hgt] at h; cases h

private theorem vkab_insertLoopWeak_eq_some {xs ys : List AtotalJetSectorModel} {i rem : Nat}
    (h : atotalInsertLoop xs i rem = some ys) : vkabInsertLoopWeak xs i rem = ys := by
  induction rem generalizing xs i with
  | zero => simp [atotalInsertLoop] at h; subst h; rfl
  | succ r ih =>
    unfold atotalInsertLoop at h; unfold vkabInsertLoopWeak
    cases hd : atotalInsertDown xs i with
    | none => rw [hd] at h; cases h
    | some xs' => rw [hd] at h; rw [vkab_insertDownWeak_eq_some _ _ _ hd]; exact ih h

private theorem vkab_sameJet_bool (a b : AtotalJetSectorModel) :
    let sameB : Bool := decide (atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty) &&
      decide (a.tx * b.ty - a.ty * b.tx = 0) &&
      (List.range 8).all (fun k => decide (a.jetC.getD k 0 = b.jetC.getD k 0))
    sameB = true ↔ atotalSameJet a b := by
  dsimp only; unfold atotalSameJet
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]

private theorem vkab_countP_ge_two_of_pair {α : Type} (p : α → Bool) {xs : List α}
    {a b : Nat} (ha : a < xs.length) (hb : b < xs.length) (hab : a < b)
    (hpa : p (xs[a]'ha) = true) (hpb : p (xs[b]'hb) = true) : 2 ≤ xs.countP p := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.length_cons] at ha hb
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_zero] at hpa
        simp only [List.getElem_cons_succ] at hpb
        have h1 : 1 ≤ rest.countP p := List.countP_pos_iff.mpr ⟨_, List.getElem_mem (by omega), hpb⟩
        rw [List.countP_cons, hpa]; simp only [↓reduceIte]; omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ] at hpa hpb
        have := ih (by omega) (by omega) (by omega) hpa hpb
        rw [List.countP_cons]; split <;> omega

private theorem vkab_pair_of_countP_ge_two {α : Type} (p : α → Bool) {xs : List α}
    (h : 2 ≤ xs.countP p) :
    ∃ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length), a < b ∧
      p (xs[a]'ha) = true ∧ p (xs[b]'hb) = true := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    rw [List.countP_cons] at h
    by_cases hx : p x = true
    · simp only [hx, ↓reduceIte] at h
      have h1 : ∃ y ∈ rest, p y = true := List.countP_pos_iff.mp (by omega)
      obtain ⟨y, hy, hpy⟩ := h1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ⟨0, j + 1, by simp, by simp; omega, by omega, hx, hpy⟩
    · simp only [hx] at h
      obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := ih h
      exact ⟨a + 1, b + 1, by simp; omega, by simp; omega, by omega, hpa, hpb⟩

private theorem vkab_sort_weak_iff {xs cur : List AtotalJetSectorModel}
    (hlo : 2 ≤ xs.length) (hhi : xs.length ≤ atotalMaxSectors)
    (hVal : ∀ (k : Nat) (hk : k < xs.length), atotalJetValid (xs[k]'hk))
    (hCur : cur = vkabInsertLoopWeak xs 1 (xs.length - 1)) :
    (∀ (k : Nat) (hk : k + 1 < cur.length), atotalJetLt (cur[k]'(by omega)) (cur[k + 1]'hk)) ↔
    atotalSortJetSectors xs = some cur := by
  have hPerm : List.Perm xs cur := by
    rw [hCur]; exact vkab_insertLoopWeak_perm xs 1 (xs.length - 1) (by omega)
  have hLen : cur.length = xs.length := hPerm.length_eq.symm
  have hValC : ∀ (k : Nat) (hk : k < cur.length), atotalJetValid (cur[k]'hk) := fun k hk => by
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (hPerm.mem_iff.mpr (List.getElem_mem hk))
    rw [← heq]; exact hVal j hj
  constructor
  · intro hAdj
    have hStrict : AtotalStrictlySorted cur := by
      intro a b ha hb hab
      have hInd : ∀ d, ∀ a, (hb' : a + d + 1 < cur.length) →
          atotalJetLt (cur[a]'(by omega)) (cur[a + d + 1]'hb') := fun d => by
        induction d with
        | zero => intro a hb'; exact hAdj a hb'
        | succ d ih =>
          intro a hb'
          exact atotal_jet_lt_strict_order.2.2.1 _ _ _
            (hValC a (by omega)) (hValC (a + d + 1) (by omega)) (hValC (a + d + 2) hb')
            (ih a (by omega)) (hAdj (a + d + 1) hb')
      have := hInd (b - a - 1) a (by omega)
      have heq : a + (b - a - 1) + 1 = b := by omega
      simpa [heq] using this
    have hNotSameOfLt : ∀ x y, atotalJetLt x y → ¬ atotalSameJet x y := fun x y hlt hSame => by
      unfold atotalJetLt at hlt; unfold atotalSameJet at hSame
      unfold atotalJetLtBool at hlt; dsimp only at hlt
      simp only [hSame.1, bne_self_eq_false, Bool.false_eq_true, hSame.2.1,
        Int.lt_irrefl, ↓reduceIte] at hlt
      have hFalse : ∀ k rem, (∀ j, k ≤ j → j < k + rem → x.jetC.getD j 0 = y.jetC.getD j 0) →
          atotalJetVecLtFrom x.jetC y.jetC k rem = false := by
        intro k rem; induction rem generalizing k with
        | zero => intro _; rfl
        | succ r ihr =>
          intro hEq; unfold atotalJetVecLtFrom; dsimp only
          rw [hEq k (by omega) (by omega)]; simp only [Int.lt_irrefl, ↓reduceIte]
          exact ihr (k + 1) (fun j h1 h2 => hEq j (by omega) (by omega))
      rw [hFalse 0 8 (fun j _ hj => hSame.2.2 j hj)] at hlt; cases hlt
    have hDistX : AtotalJetsDistinct xs := by
      intro a b ha hb hab hSame
      let x0 := xs[a]'ha
      let p : AtotalJetSectorModel → Bool := fun y =>
        decide (atotalHalfPlane x0.tx x0.ty = atotalHalfPlane y.tx y.ty) &&
        decide (x0.tx * y.ty - x0.ty * y.tx = 0) &&
        (List.range 8).all (fun k => decide (x0.jetC.getD k 0 = y.jetC.getD k 0))
      have hpa : p (xs[a]'ha) = true :=
        (vkab_sameJet_bool x0 x0).mpr ⟨rfl, by grind, fun _ _ => rfl⟩
      have hpb : p (xs[b]'hb) = true := (vkab_sameJet_bool x0 (xs[b]'hb)).mpr hSame
      have hge2 : 2 ≤ cur.countP p := by
        rw [← hPerm.countP_eq p]; exact vkab_countP_ge_two_of_pair p ha hb hab hpa hpb
      obtain ⟨ia, ib, hia, hib, hiab, hp1, hp2⟩ := vkab_pair_of_countP_ge_two p hge2
      have hs1 : atotalSameJet x0 (cur[ia]'hia) := (vkab_sameJet_bool x0 _).mp hp1
      have hs2 : atotalSameJet x0 (cur[ib]'hib) := (vkab_sameJet_bool x0 _).mp hp2
      have hs12 : atotalSameJet (cur[ia]'hia) (cur[ib]'hib) := by
        have hnz := (hVal a ha).2.2.2.2.2.1
        have hcr : (cur[ia]'hia).tx * (cur[ib]'hib).ty -
            (cur[ia]'hia).ty * (cur[ib]'hib).tx = 0 := by
          have h1 := hs1.2.1; have h2 := hs2.2.1
          have hidX : x0.tx * ((cur[ia]'hia).tx * (cur[ib]'hib).ty -
              (cur[ia]'hia).ty * (cur[ib]'hib).tx) =
              (cur[ia]'hia).tx * (x0.tx * (cur[ib]'hib).ty - x0.ty * (cur[ib]'hib).tx) -
              (cur[ib]'hib).tx * (x0.tx * (cur[ia]'hia).ty - x0.ty * (cur[ia]'hia).tx) := by grind
          have hidY : x0.ty * ((cur[ia]'hia).tx * (cur[ib]'hib).ty -
              (cur[ia]'hia).ty * (cur[ib]'hib).tx) =
              (cur[ia]'hia).ty * (x0.tx * (cur[ib]'hib).ty - x0.ty * (cur[ib]'hib).tx) -
              (cur[ib]'hib).ty * (x0.tx * (cur[ia]'hia).ty - x0.ty * (cur[ia]'hia).tx) := by grind
          rw [h1, h2] at hidX hidY
          rcases hnz with hx | hy
          · exact (Int.mul_eq_zero.mp (by omega : x0.tx * _ = 0)).resolve_left hx
          · exact (Int.mul_eq_zero.mp (by omega : x0.ty * _ = 0)).resolve_left hy
        exact ⟨hs1.1.symm.trans hs2.1, hcr, fun k hk => (hs1.2.2 k hk).symm.trans (hs2.2.2 k hk)⟩
      exact hNotSameOfLt _ _ (hStrict ia ib hia hib hiab) hs12
    obtain ⟨ys, hSort, _⟩ := atotal_sort_jet_sectors_total hlo hhi hVal hDistX
    have hLoop : atotalInsertLoop xs 1 (xs.length - 1) = some ys := by
      unfold atotalSortJetSectors at hSort
      have hf : (decide (xs.length < 2) || decide (xs.length > atotalMaxSectors)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hSort; exact hSort
    have hEq : cur = ys := by rw [hCur]; exact vkab_insertLoopWeak_eq_some hLoop
    rw [hEq]; exact hSort
  · intro hSort k hk
    obtain ⟨_, _, hSt⟩ := atotal_sort_jet_sectors_sorted_perm hVal hSort
    exact hSt k (k + 1) (by omega) hk (by omega)

public theorem vkab_jetSectorArrayAt_append (base : BitVec 64)
    (xs ys : List AtotalJetSectorModel) :
    VkabJetSectorArrayAt base (xs ++ ys) =
      (VkabJetSectorArrayAt base xs ⋆
       VkabJetSectorArrayAt (base + BitVec.ofNat 64 (128 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabJetSectorArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabJetSectorArrayAt]
    rw [ih (base + 128#64)]
    have hptr : base + 128#64 + BitVec.ofNat 64 (128 * rest.length) =
        base + BitVec.ofNat 64 (128 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_jetSectorAt_to_ro {p : BitVec 64} {s : AtotalJetSectorModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabJetSectorAt p s ⋆ R) m) :
    p ≠ 0#64 ∧ VkabJetSectorRoAt p s m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hpNe, hRng, hCells⟩, hR⟩ := sep_iff.mp hm
  have hEq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hR⟩
  have hL64 : ∀ (a v : BitVec 64) (Q : Mem 64 → Prop), (cell64 a v ⋆ Q) m1 →
      loadVal m i64 a = some v := fun a v Q hc => loadVal_frame hEq (loadVal_cell64 hc)
  have hArr8 : (array64 (p + 16#64) (s.jetC.map (BitVec.ofInt 64)) ⋆
      (cell64 p (BitVec.ofInt 64 s.tx) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 s.ty) ⋆
       array (t := i32) (p + 80#64)
         [BitVec.ofNat 32 s.jetOrd, BitVec.ofNat 32 s.surfId, BitVec.ofNat 32 s.sideFlag,
          BitVec.ofNat 32 s.cellBelow, BitVec.ofNat 32 s.cellAbove, BitVec.ofNat 32 s.faceId,
          BitVec.ofNat 32 s.orientBit, s.flags] ⋆
       cell64 (p + 112#64) (BitVec.ofNat 64 s.branchId) ⋆
       cell64 (p + 120#64) (BitVec.ofNat 64 s.pad))) m1 := by fperm hCells
  have hArr32 : (array (t := i32) (p + 80#64)
      [BitVec.ofNat 32 s.jetOrd, BitVec.ofNat 32 s.surfId, BitVec.ofNat 32 s.sideFlag,
       BitVec.ofNat 32 s.cellBelow, BitVec.ofNat 32 s.cellAbove, BitVec.ofNat 32 s.faceId,
       BitVec.ofNat 32 s.orientBit, s.flags] ⋆
      (cell64 p (BitVec.ofInt 64 s.tx) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 s.ty) ⋆
       array64 (p + 16#64) (s.jetC.map (BitVec.ofInt 64)) ⋆
       cell64 (p + 112#64) (BitVec.ofNat 64 s.branchId) ⋆
       cell64 (p + 120#64) (BitVec.ofNat 64 s.pad))) m1 := by fperm hCells
  simp only [array] at hArr32
  have hi32 : BitVec.ofNat 64 i32.bytes = 4#64 := rfl
  rw [hi32] at hArr32
  have hp84 : p + 80#64 + 4#64 = p + 84#64 := by rw [BitVec.add_assoc]; rfl
  have hp88 : p + 84#64 + 4#64 = p + 88#64 := by rw [BitVec.add_assoc]; rfl
  have hp92 : p + 88#64 + 4#64 = p + 92#64 := by rw [BitVec.add_assoc]; rfl
  have hp96 : p + 92#64 + 4#64 = p + 96#64 := by rw [BitVec.add_assoc]; rfl
  have hp100 : p + 96#64 + 4#64 = p + 100#64 := by rw [BitVec.add_assoc]; rfl
  have hp104 : p + 100#64 + 4#64 = p + 104#64 := by rw [BitVec.add_assoc]; rfl
  have hp108 : p + 104#64 + 4#64 = p + 108#64 := by rw [BitVec.add_assoc]; rfl
  rw [hp84, hp88, hp92, hp96, hp100, hp104, hp108] at hArr32
  have hL32 : ∀ (q : BitVec 64) (v : BitVec 32) (P : Mem 64 → Prop),
      (cell (t := i32) q v ⋆ P) m1 → loadVal m i32 q = some v := fun _ _ _ hm1 =>
    loadVal_frame hEq (vkab_loadVal_cell32 hm1)
  refine ⟨hpNe, hRng,
    hL64 _ _ _ (fperm% hCells : (cell64 p _ ⋆ _) m1),
    hL64 _ _ _ (fperm% hCells : (cell64 (p + 8#64) _ ⋆ _) m1),
    fun k hk => ?_,
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 80#64) _ ⋆ _) m1),
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 84#64) _ ⋆ _) m1),
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 88#64) _ ⋆ _) m1),
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 92#64) _ ⋆ _) m1),
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 96#64) _ ⋆ _) m1),
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 100#64) _ ⋆ _) m1),
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 104#64) _ ⋆ _) m1),
    hL32 _ _ _ (fperm% hArr32 : (cell (t := i32) (p + 108#64) _ ⋆ _) m1),
    hL64 _ _ _ (fperm% hCells : (cell64 (p + 112#64) _ ⋆ _) m1),
    hL64 _ _ _ (fperm% hCells : (cell64 (p + 120#64) _ ⋆ _) m1)⟩
  · have hlt : k < (s.jetC.map (BitVec.ofInt 64)).length := by
      rw [List.length_map, hRng.2.2.1]; exact hk
    have l := loadVal_frame hEq (vkab_array64_load hlt hArr8)
    rw [List.getElem_map] at l
    have hgd : s.jetC.getD k 0 = s.jetC[k]'(by rw [hRng.2.2.1]; exact hk) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hRng.2.2.1]; exact hk)]; rfl
    rw [hgd]; exact l

public theorem vkab_jetSectorArrayAt_to_ro {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabJetSectorArrayAt base xs ⋆ R) m)
    {k : Nat} (hk : k < xs.length) :
    base + BitVec.ofNat 64 (128 * k) ≠ 0#64 ∧
    VkabJetSectorRoAt (base + BitVec.ofNat 64 (128 * k)) (xs[k]'hk) m := by
  have hsp : xs = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by
    calc xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
      _ = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hk]
  rw [hsp, vkab_jetSectorArrayAt_append, List.length_take_of_le (by omega)] at hm
  simp only [VkabJetSectorArrayAt] at hm
  exact vkab_jetSectorAt_to_ro (fperm% hm :
    (VkabJetSectorAt (base + BitVec.ofNat 64 (128 * k)) (xs[k]'hk) ⋆ _) m)

private theorem vkab_array64_store_idx {base : BitVec 64} {ws : List (BitVec 64)} {k : Nat}
    (hk : k < ws.length) (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * k)) ∧
    (array64 base (ws.set k v) ⋆ R) (storeMem m i64 (base + BitVec.ofNat 64 (8 * k)) v) := by
  have hsp : ws = ws.take k ++ (ws[k]'hk :: ws.drop (k + 1)) := by
    calc ws = ws.take k ++ ws.drop k := (List.take_append_drop k ws).symm
      _ = ws.take k ++ (ws[k]'hk :: ws.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hk]
  have hset : ws.set k v = ws.take k ++ (v :: ws.drop (k + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      have htl : (ws.take k).length = k := List.length_take_of_le (by omega)
      simp only [List.length_set] at hj1
      by_cases hjk : j = k
      · subst hjk; rw [List.getElem_set_self, List.getElem_append_right (by omega)]; simp [htl]
      · rw [List.getElem_set_ne (by omega)]
        by_cases hlt : j < k
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · rw [List.getElem_append_right (by omega)]
          have hsub : j - (ws.take k).length = (j - k - 1) + 1 := by omega
          have : (v :: ws.drop (k + 1))[j - (ws.take k).length]'(by simp [htl]; omega) =
              (v :: ws.drop (k + 1))[(j - k - 1) + 1]'(by simp; omega) := by congr 1
          rw [this, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  rw [hsp, vkab_array64_append, List.length_take_of_le (by omega)] at hm
  simp only [array64] at hm
  obtain ⟨stOk, hSt⟩ := store_cell64 v (fperm% hm :
    (cell64 (base + BitVec.ofNat 64 (8 * k)) (ws[k]'hk) ⋆ _) m)
  refine ⟨stOk, ?_⟩
  rw [hset, vkab_array64_append, List.length_take_of_le (by omega)]
  simp only [array64]; fperm hSt

private theorem vkab_jetSectorArrayAt_split2 {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {j : Nat} (hj : j + 1 < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabJetSectorArrayAt base xs ⋆ R) m) :
    (VkabJetSectorAt (base + BitVec.ofNat 64 (128 * j)) (xs[j]'(by omega)) ⋆
     VkabJetSectorAt (base + BitVec.ofNat 64 (128 * (j + 1))) (xs[j + 1]'hj) ⋆
     VkabJetSectorArrayAt base (xs.take j) ⋆
     VkabJetSectorArrayAt (base + BitVec.ofNat 64 (128 * (j + 2))) (xs.drop (j + 2)) ⋆ R) m := by
  have hsp : xs = xs.take j ++ (xs[j]'(by omega) :: xs[j + 1]'hj :: xs.drop (j + 2)) := by
    calc xs = xs.take j ++ xs.drop j := (List.take_append_drop j xs).symm
      _ = xs.take j ++ (xs[j]'(by omega) :: xs.drop (j + 1)) := by
            rw [List.drop_eq_getElem_cons (by omega)]
      _ = xs.take j ++ (xs[j]'(by omega) :: xs[j + 1]'hj :: xs.drop (j + 2)) := by
            rw [List.drop_eq_getElem_cons hj]
  rw [hsp, vkab_jetSectorArrayAt_append, List.length_take_of_le (by omega)] at hm
  simp only [VkabJetSectorArrayAt] at hm
  have hp1 : base + BitVec.ofNat 64 (128 * j) + 128#64 =
      base + BitVec.ofNat 64 (128 * (j + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hp2 : base + BitVec.ofNat 64 (128 * (j + 1)) + 128#64 =
      base + BitVec.ofNat 64 (128 * (j + 2)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hp1, hp2] at hm; fperm hm

private theorem vkab_jetSectorArrayAt_join_swap {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {j : Nat} (hj : j + 1 < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabJetSectorAt (base + BitVec.ofNat 64 (128 * j)) (xs[j + 1]'hj) ⋆
     VkabJetSectorAt (base + BitVec.ofNat 64 (128 * (j + 1))) (xs[j]'(by omega)) ⋆
     VkabJetSectorArrayAt base (xs.take j) ⋆
     VkabJetSectorArrayAt (base + BitVec.ofNat 64 (128 * (j + 2))) (xs.drop (j + 2)) ⋆ R) m) :
    (VkabJetSectorArrayAt base (atotalSwapAt xs j (j + 1)) ⋆ R) m := by
  rw [vkab_swapAt_eq_append hj, vkab_jetSectorArrayAt_append, List.length_take_of_le (by omega)]
  simp only [VkabJetSectorArrayAt]
  have hp1 : base + BitVec.ofNat 64 (128 * j) + 128#64 =
      base + BitVec.ofNat 64 (128 * (j + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hp2 : base + BitVec.ofNat 64 (128 * (j + 1)) + 128#64 =
      base + BitVec.ofNat 64 (128 * (j + 2)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hp1, hp2]; fperm hm

private theorem vkab_swap_cell64_pair {a b va vb : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a va ⋆ cell64 b vb ⋆ R) m) :
    loadVal m i64 a = some va ∧ loadVal m i64 b = some vb ∧
    storeOk m i64 a ∧ storeOk (storeMem m i64 a vb) i64 b ∧
    (cell64 a vb ⋆ cell64 b va ⋆ R) (storeMem (storeMem m i64 a vb) i64 b va) := by
  have l1 := loadVal_cell64 (fperm% hm : (cell64 a va ⋆ _) m)
  have l2 := loadVal_cell64 (fperm% hm : (cell64 b vb ⋆ _) m)
  obtain ⟨st1, hm1⟩ := store_cell64 vb (fperm% hm : (cell64 a va ⋆ (cell64 b vb ⋆ R)) m)
  obtain ⟨st2, hm2⟩ := store_cell64 va (fperm% hm1 : (cell64 b vb ⋆ (cell64 a vb ⋆ R)) _)
  exact ⟨l1, l2, st1, st2, by fperm hm2⟩

private theorem vkab_swap_cell32_pair {a b : BitVec 64} {va vb : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a va ⋆ cell (t := i32) b vb ⋆ R) m) :
    loadVal m i32 a = some va ∧ loadVal m i32 b = some vb ∧
    storeOk m i32 a ∧ storeOk (storeMem m i32 a vb) i32 b ∧
    (cell (t := i32) a vb ⋆ cell (t := i32) b va ⋆ R)
      (storeMem (storeMem m i32 a vb) i32 b va) := by
  have l1 := vkab_loadVal_cell32 (fperm% hm : (cell (t := i32) a va ⋆ _) m)
  have l2 := vkab_loadVal_cell32 (fperm% hm : (cell (t := i32) b vb ⋆ _) m)
  obtain ⟨st1, hm1⟩ := vkab_store_cell32 vb
    (fperm% hm : (cell (t := i32) a va ⋆ (cell (t := i32) b vb ⋆ R)) m)
  obtain ⟨st2, hm2⟩ := vkab_store_cell32 va
    (fperm% hm1 : (cell (t := i32) b vb ⋆ (cell (t := i32) a vb ⋆ R)) _)
  exact ⟨l1, l2, st1, st2, by fperm hm2⟩

private theorem vkab_list_take_drop_set {α : Type} {l1 l2 : List α} {k : Nat}
    (h1 : l1.length = 8) (h2 : l2.length = 8) (hk : k < 8) :
    (l1.take k ++ l2.drop k).set k (l1[k]'(by omega)) = l1.take (k + 1) ++ l2.drop (k + 1) := by
  apply List.ext_getElem
  · simp [h1, h2]; omega
  · intro t ht1 ht2
    by_cases htk : t = k
    · subst htk; rw [List.getElem_set_self, List.getElem_append_left (by simp [h1]; omega),
        List.getElem_take]
    · rw [List.getElem_set_ne (by omega)]
      by_cases htlt : t < k
      · rw [List.getElem_append_left (by simp [h1]; omega),
          List.getElem_append_left (by simp [h1]; omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp [h1]; omega),
          List.getElem_append_right (by simp [h1]; omega), List.getElem_drop, List.getElem_drop]
        congr 1; simp [h1]; omega

private theorem vkab_array32_8_expand (p : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) :
    array (t := i32) (p + 80#64) [v0, v1, v2, v3, v4, v5, v6, v7] =
    (cell (t := i32) (p + 80#64) v0 ⋆ (cell (t := i32) (p + 84#64) v1 ⋆
     (cell (t := i32) (p + 88#64) v2 ⋆ (cell (t := i32) (p + 92#64) v3 ⋆
     (cell (t := i32) (p + 96#64) v4 ⋆ (cell (t := i32) (p + 100#64) v5 ⋆
     (cell (t := i32) (p + 104#64) v6 ⋆ (cell (t := i32) (p + 108#64) v7 ⋆ emp)))))))) := by
  have hi32 : BitVec.ofNat 64 i32.bytes = 4#64 := rfl
  have h1 : p + 80#64 + 4#64 = p + 84#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 84#64 + 4#64 = p + 88#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 88#64 + 4#64 = p + 92#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : p + 92#64 + 4#64 = p + 96#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : p + 96#64 + 4#64 = p + 100#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : p + 100#64 + 4#64 = p + 104#64 := by rw [BitVec.add_assoc]; rfl
  have h7 : p + 104#64 + 4#64 = p + 108#64 := by rw [BitVec.add_assoc]; rfl
  simp only [array]; rw [hi32, h1, h2, h3, h4, h5, h6, h7]

private theorem vkab_jet_rejoin_pair {aPtr bPtr : BitVec 64} {sa sb : AtotalJetSectorModel}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (haNe : aPtr ≠ 0#64) (hbNe : bPtr ≠ 0#64)
    (haRng : VkabJetSectorInRange sa) (hbRng : VkabJetSectorInRange sb)
    (hm : (cell64 aPtr (BitVec.ofInt 64 sb.tx) ⋆ cell64 (aPtr + 8#64) (BitVec.ofInt 64 sb.ty) ⋆
      array64 (aPtr + 16#64) (sb.jetC.map (BitVec.ofInt 64)) ⋆
      cell (t := i32) (aPtr + 80#64) (BitVec.ofNat 32 sb.jetOrd) ⋆
      cell (t := i32) (aPtr + 84#64) (BitVec.ofNat 32 sb.surfId) ⋆
      cell (t := i32) (aPtr + 88#64) (BitVec.ofNat 32 sb.sideFlag) ⋆
      cell (t := i32) (aPtr + 92#64) (BitVec.ofNat 32 sb.cellBelow) ⋆
      cell (t := i32) (aPtr + 96#64) (BitVec.ofNat 32 sb.cellAbove) ⋆
      cell (t := i32) (aPtr + 100#64) (BitVec.ofNat 32 sb.faceId) ⋆
      cell (t := i32) (aPtr + 104#64) (BitVec.ofNat 32 sb.orientBit) ⋆
      cell (t := i32) (aPtr + 108#64) sb.flags ⋆
      cell64 (aPtr + 112#64) (BitVec.ofNat 64 sb.branchId) ⋆
      cell64 (aPtr + 120#64) (BitVec.ofNat 64 sb.pad) ⋆
      cell64 bPtr (BitVec.ofInt 64 sa.tx) ⋆ cell64 (bPtr + 8#64) (BitVec.ofInt 64 sa.ty) ⋆
      array64 (bPtr + 16#64) (sa.jetC.map (BitVec.ofInt 64)) ⋆
      cell (t := i32) (bPtr + 80#64) (BitVec.ofNat 32 sa.jetOrd) ⋆
      cell (t := i32) (bPtr + 84#64) (BitVec.ofNat 32 sa.surfId) ⋆
      cell (t := i32) (bPtr + 88#64) (BitVec.ofNat 32 sa.sideFlag) ⋆
      cell (t := i32) (bPtr + 92#64) (BitVec.ofNat 32 sa.cellBelow) ⋆
      cell (t := i32) (bPtr + 96#64) (BitVec.ofNat 32 sa.cellAbove) ⋆
      cell (t := i32) (bPtr + 100#64) (BitVec.ofNat 32 sa.faceId) ⋆
      cell (t := i32) (bPtr + 104#64) (BitVec.ofNat 32 sa.orientBit) ⋆
      cell (t := i32) (bPtr + 108#64) sa.flags ⋆
      cell64 (bPtr + 112#64) (BitVec.ofNat 64 sa.branchId) ⋆
      cell64 (bPtr + 120#64) (BitVec.ofNat 64 sa.pad) ⋆ Rest) m) :
    (VkabJetSectorAt aPtr sb ⋆ VkabJetSectorAt bPtr sa ⋆ Rest) m := by
  obtain ⟨mA, mBR, h1u, h1d, h1A, hBR⟩ := sep_iff.mp (fperm% hm :
    ((cell64 aPtr (BitVec.ofInt 64 sb.tx) ⋆ cell64 (aPtr + 8#64) (BitVec.ofInt 64 sb.ty) ⋆
      array64 (aPtr + 16#64) (sb.jetC.map (BitVec.ofInt 64)) ⋆
      (cell (t := i32) (aPtr + 80#64) (BitVec.ofNat 32 sb.jetOrd) ⋆
       cell (t := i32) (aPtr + 84#64) (BitVec.ofNat 32 sb.surfId) ⋆
       cell (t := i32) (aPtr + 88#64) (BitVec.ofNat 32 sb.sideFlag) ⋆
       cell (t := i32) (aPtr + 92#64) (BitVec.ofNat 32 sb.cellBelow) ⋆
       cell (t := i32) (aPtr + 96#64) (BitVec.ofNat 32 sb.cellAbove) ⋆
       cell (t := i32) (aPtr + 100#64) (BitVec.ofNat 32 sb.faceId) ⋆
       cell (t := i32) (aPtr + 104#64) (BitVec.ofNat 32 sb.orientBit) ⋆
       cell (t := i32) (aPtr + 108#64) sb.flags) ⋆
      cell64 (aPtr + 112#64) (BitVec.ofNat 64 sb.branchId) ⋆
      cell64 (aPtr + 120#64) (BitVec.ofNat 64 sb.pad)) ⋆
     ((cell64 bPtr (BitVec.ofInt 64 sa.tx) ⋆ cell64 (bPtr + 8#64) (BitVec.ofInt 64 sa.ty) ⋆
       array64 (bPtr + 16#64) (sa.jetC.map (BitVec.ofInt 64)) ⋆
       (cell (t := i32) (bPtr + 80#64) (BitVec.ofNat 32 sa.jetOrd) ⋆
        cell (t := i32) (bPtr + 84#64) (BitVec.ofNat 32 sa.surfId) ⋆
        cell (t := i32) (bPtr + 88#64) (BitVec.ofNat 32 sa.sideFlag) ⋆
        cell (t := i32) (bPtr + 92#64) (BitVec.ofNat 32 sa.cellBelow) ⋆
        cell (t := i32) (bPtr + 96#64) (BitVec.ofNat 32 sa.cellAbove) ⋆
        cell (t := i32) (bPtr + 100#64) (BitVec.ofNat 32 sa.faceId) ⋆
        cell (t := i32) (bPtr + 104#64) (BitVec.ofNat 32 sa.orientBit) ⋆
        cell (t := i32) (bPtr + 108#64) sa.flags) ⋆
       cell64 (bPtr + 112#64) (BitVec.ofNat 64 sa.branchId) ⋆
       cell64 (bPtr + 120#64) (BitVec.ofNat 64 sa.pad)) ⋆ Rest)) m)
  obtain ⟨mB, mRR, h2u, h2d, h2B, hRR⟩ := sep_iff.mp hBR
  have hJA : VkabJetSectorAt aPtr sb mA := by
    refine ⟨haNe, hbRng, ?_⟩; rw [vkab_array32_8_expand]; fperm h1A
  have hJB : VkabJetSectorAt bPtr sa mB := by
    refine ⟨hbNe, haRng, ?_⟩; rw [vkab_array32_8_expand]; fperm h2B
  have hAll := sep_iff.mpr ⟨mA, mBR, h1u, h1d, hJA, sep_iff.mpr ⟨mB, mRR, h2u, h2d, hJB, hRR⟩⟩
  fperm hAll

private theorem vkab_sw32_at (a b : BitVec 64) {va vb : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a va ⋆ cell (t := i32) b vb ⋆ R) m) :
    loadVal m i32 a = some va ∧ loadVal m i32 b = some vb ∧
    storeOk m i32 a ∧ storeOk (storeMem m i32 a vb) i32 b ∧
    (cell (t := i32) a vb ⋆ cell (t := i32) b va ⋆ R)
      (storeMem (storeMem m i32 a vb) i32 b va) :=
  vkab_swap_cell32_pair hm

private theorem vkab_sw64_at (a b : BitVec 64) {va vb : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a va ⋆ cell64 b vb ⋆ R) m) :
    loadVal m i64 a = some va ∧ loadVal m i64 b = some vb ∧
    storeOk m i64 a ∧ storeOk (storeMem m i64 a vb) i64 b ∧
    (cell64 a vb ⋆ cell64 b va ⋆ R) (storeMem (storeMem m i64 a vb) i64 b va) :=
  vkab_swap_cell64_pair hm

local macro "vkab_sw32 " la:ident lb:ident sa:ident sb:ident : tactic =>
  `(tactic| fsteps_straight <;> apply vkab_wp_load32 $la <;> fsteps_straight <;>
    apply vkab_wp_load32 $lb <;> fsteps_straight <;> apply vkab_wp_store32 $sa <;>
    fsteps_straight <;> apply vkab_wp_store32 $sb)

local macro "vkab_sw64 " la:ident lb:ident sa:ident sb:ident : tactic =>
  `(tactic| fsteps_straight <;> apply vkab_wp_load64 $la <;> fsteps_straight <;>
    apply vkab_wp_load64 $lb <;> fsteps_straight <;> apply vkab_wp_store64 $sa <;>
    fsteps_straight <;> apply vkab_wp_store64 $sb)

/-- 15. `brep_vkab_sort_jet8_sectors`: in-place strict order-8 contact-jet insertion sort. -/
public theorem vkab_sort_jet8_sectors_wp (Γ : Env)
    (hVal : Γ.Has "brep_vkab_jet8_valid" vkabJet8ValidSpec)
    (hLt : Γ.Has "brep_vkab_jet8_lt" vkabJet8LtSpec) :
    ∀ xs m Q X, vkabSortJet8SectorsSpec xs m Q X →
      Func.wp Γ brep_vkab_sort_jet8_sectors.body xs m Q X := by
  dsimp [brep_vkab_sort_jet8_sectors, vkabSortJet8SectorsSpec]
  rintro ⟨sPtr, nBv, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hSNe, xs, R, hnEq, hMem0, hQ⟩)
  · unfold Func.wp brep_vkab_sort_jet8_sectors_body; sym => fsteps_nogrp
  dsimp only at hSNe hnEq
  let allV := ∀ (k : Nat) (hk : k < xs.length), atotalJetValid (xs[k]'hk)
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64), (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ 2 ≤ xs.length ∧ xs.length ≤ atotalMaxSectors ∧ allV ∧
        (atotalSortJetSectors xs).isSome = true) →
      (rc = 1#64 → ∃ ys,
        atotalSortJetSectors xs = some ys ∧ (VkabJetSectorArrayAt sPtr ys ⋆ R) m') →
      (rc = 6#64 → ∃ ys, ys.length = xs.length ∧ (VkabJetSectorArrayAt sPtr ys ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF6 : VkabHold (∀ m' ys, ys.length = xs.length → (VkabJetSectorArrayAt sPtr ys ⋆ R) m' →
      ¬ (2 ≤ xs.length ∧ xs.length ≤ atotalMaxSectors ∧ allV ∧
        (atotalSortJetSectors xs).isSome = true) → Q (6#64, ()) m') :=
    ⟨fun m' ys hl hm' hN => hHold.val 6#64 m' (Or.inr rfl) (vkab_fail6_iff hN)
      (fun h => absurd h (by decide)) (fun _ => ⟨ys, hl, hm'⟩)⟩
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
  unfold Func.wp brep_vkab_sort_jet8_sectors_body
  sym =>
  fsteps_nogrp
  · ftactic => exact hF6.val m xs rfl hMem0 fun h => by have := h.1; omega
  · ftactic => exact hF6.val m xs rfl hMem0 fun h => by
                 have := h.2.1; unfold atotalMaxSectors at this; omega
  ftactic =>
  rename_i hcS0 hLo0
  have hLo : 2 ≤ xs.length := by omega
  have hHi : xs.length ≤ atotalMaxSectors := by unfold atotalMaxSectors; omega
  clear hcS0 hLo0 hc h2N h16k hSNe
  floop_inv
    (inv := fun (i, ()) ml =>
      m = ml ∧ i.toNat ≤ xs.length ∧
      ∀ (k : Nat) (hk : k < i.toNat) (hkL : k < xs.length), atotalJetValid (xs[k]'hkL))
    (μ := fun (i, ()) => xs.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk _ => by simp at hk⟩
  · rename_i ih hiLe hPrevV
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hiLt : i.toNat < xs.length := by omega
        have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
        have hRo := (vkab_jetSectorArrayAt_to_ro hMem0 hiLt).2
        rw [← vkab_bv64_mul_off sPtr i 128] at hRo
        apply wp_call_of_spec; apply hVal; dsimp only [vals, Arg.val, vkabJet8ValidSpec]
        refine ⟨xs[i.toNat]'hiLt, hRo, fun rc hIff hRc => ?_⟩
        sym =>
        fsteps_nogrp
        · ftactic => exact hF6.val m xs rfl hMem0 fun h => hc (hIff.mpr (h.2.2.1 i.toNat hiLt))
        · ftactic => omega
        · ftactic =>
            have hVi := hIff.mp hc
            refine ⟨rfl, by omega, fun k hk hkL => ?_⟩
            by_cases hki : k = i.toNat
            · subst hki; exact hVi
            · exact hPrevV k (by omega) hkL
    · ftactic =>
        have hiEq : i.toNat = xs.length := by omega
        have hAllV : allV := fun k hk => hPrevV k (by omega) hk
        clear hiLe hPrevV ih hc
        floop_inv
          (inv := fun (i, ()) ml =>
            1 ≤ i.toNat ∧ i.toNat ≤ xs.length ∧
            ∃ cur : List AtotalJetSectorModel,
              cur.length = xs.length ∧
              (∀ (k : Nat) (hk : k < cur.length), atotalJetValid (cur[k]'hk)) ∧
              vkabInsertLoopWeak cur i.toNat (xs.length - i.toNat) =
                vkabInsertLoopWeak xs 1 (xs.length - 1) ∧
              (VkabJetSectorArrayAt sPtr cur ⋆ R) ml)
          (μ := fun (i, ()) => xs.length - i.toNat)
        · fjump
          have h1N : (1 : BitVec 64).toNat = 1 := rfl
          exact ⟨by omega, by omega, xs, rfl, hAllV, by rw [h1N], hMem0⟩
        · rename_i ml ihO hi1Lo hiLe cur hCurLen hCurV hLoopEq hCurMem
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < xs.length := by omega
              have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
              have hStepL : vkabInsertLoopWeak (vkabInsertDownWeak cur i.toNat) (i.toNat + 1)
                  (xs.length - (i.toNat + 1)) = vkabInsertLoopWeak xs 1 (xs.length - 1) := by
                have hRem : xs.length - i.toNat = (xs.length - (i.toNat + 1)) + 1 := by omega
                rw [hRem] at hLoopEq; exact hLoopEq
              apply wp_join_group (ts := [i64])
                (P := fun (_jb, ()) ml' =>
                  ∃ cur' : List AtotalJetSectorModel,
                    cur'.length = xs.length ∧
                    (∀ (k : Nat) (hk : k < cur'.length), atotalJetValid (cur'[k]'hk)) ∧
                    cur' = vkabInsertDownWeak cur i.toNat ∧
                    (VkabJetSectorArrayAt sPtr cur' ⋆ R) ml')
              · rintro _Jbrk ⟨_jb, ⟨⟩⟩ ml' ⟨cur', hLen', hV', hEq', hMem'⟩
                sym =>
                fsteps_nogrp
                · ftactic => omega
                · ftactic =>
                    refine ⟨by omega, by omega, cur', hLen', hV', ?_, hMem'⟩
                    rw [hi1, hEq']; exact hStepL
              · intro _Jbrk _hJbrk
                floop_inv
                  (inv := fun (j, ()) mlJ =>
                    j.toNat ≤ i.toNat ∧
                    ∃ curJ : List AtotalJetSectorModel,
                      curJ.length = xs.length ∧
                      (∀ (k : Nat) (hk : k < curJ.length), atotalJetValid (curJ[k]'hk)) ∧
                      vkabInsertDownWeak curJ j.toNat = vkabInsertDownWeak cur i.toNat ∧
                      (VkabJetSectorArrayAt sPtr curJ ⋆ R) mlJ)
                  (μ := fun (j, ()) => j.toNat)
                · fjump; exact ⟨Nat.le_refl _, cur, hCurLen, hCurV, rfl, hCurMem⟩
                · rename_i mlJ ihJ hjLe curJ hJLen hJV hDownEq hJMem
                  have h0N : (0 : BitVec 64).toNat = 0 := rfl
                  sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjPos : 0 < j.toNat := by omega
                      have hjLt : j.toNat < curJ.length := by omega
                      have hjSub : (j - 1#64).toNat = j.toNat - 1 := by
                        have h1N : (1#64 : BitVec 64).toNat = 1 := rfl
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; rfl
                      have hRoB := (vkab_jetSectorArrayAt_to_ro hJMem hjLt).2
                      have hRoA :=
                        (vkab_jetSectorArrayAt_to_ro hJMem (by omega : j.toNat - 1 < curJ.length)).2
                      rw [← vkab_bv64_mul_off sPtr j 128] at hRoB
                      have hAddrA := vkab_bv64_mul_off sPtr (j - 1#64) 128
                      rw [hjSub] at hAddrA; rw [← hAddrA] at hRoA
                      apply wp_call_of_spec; apply hLt; dsimp only [vals, Arg.val, vkabJet8LtSpec]
                      refine ⟨curJ[j.toNat]'hjLt, curJ[j.toNat - 1]'(by omega),
                        hRoB, hRoA, hJV j.toNat hjLt, hJV (j.toNat - 1) (by omega), ?_⟩
                      sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hLtT : atotalJetLtBool (curJ[j.toNat]'hjLt)
                              (curJ[j.toNat - 1]'(by omega)) = true := by
                            rcases h : atotalJetLtBool (curJ[j.toNat]'hjLt)
                              (curJ[j.toNat - 1]'(by omega)) with _ | _
                            · simp [h] at hc
                            · rfl
                          have hj1 : (j.toNat - 1) + 1 < curJ.length := by omega
                          have hSplit := vkab_jetSectorArrayAt_split2 hj1 hJMem
                          let aPtr := sPtr + BitVec.ofNat 64 (128 * (j.toNat - 1))
                          let bPtr := sPtr + BitVec.ofNat 64 (128 * ((j.toNat - 1) + 1))
                          have haEq : sPtr + (j - 1) * 128 = aPtr := hAddrA
                          have hbEq : sPtr + j * 128 = bPtr := by
                            dsimp only [bPtr]; rw [show (j.toNat - 1) + 1 = j.toNat by omega]
                            exact vkab_bv64_mul_off sPtr j 128
                          let sa := curJ[j.toNat - 1]'(by omega)
                          let sb := curJ[(j.toNat - 1) + 1]'hj1
                          let Rest := VkabJetSectorArrayAt sPtr (curJ.take (j.toNat - 1)) ⋆
                            VkabJetSectorArrayAt
                              (sPtr + BitVec.ofNat 64 (128 * ((j.toNat - 1) + 2)))
                              (curJ.drop ((j.toNat - 1) + 2)) ⋆ R
                          obtain ⟨ma, mRest1, hua, hdja, ⟨haNe, haRng, haC⟩, hRest1⟩ :=
                            sep_iff.mp (fperm% hSplit :
                              (VkabJetSectorAt aPtr sa ⋆ (VkabJetSectorAt bPtr sb ⋆ Rest)) mlJ)
                          obtain ⟨mb, mRest, hub, hdjb, ⟨hbNe, hbRng, hbC⟩, hRest⟩ :=
                            sep_iff.mp hRest1
                          have hBoth : ((cell64 aPtr (BitVec.ofInt 64 sa.tx) ⋆
                              cell64 (aPtr + 8#64) (BitVec.ofInt 64 sa.ty) ⋆
                              array64 (aPtr + 16#64) (sa.jetC.map (BitVec.ofInt 64)) ⋆
                              array (t := i32) (aPtr + 80#64)
                                [BitVec.ofNat 32 sa.jetOrd, BitVec.ofNat 32 sa.surfId,
                                 BitVec.ofNat 32 sa.sideFlag, BitVec.ofNat 32 sa.cellBelow,
                                 BitVec.ofNat 32 sa.cellAbove, BitVec.ofNat 32 sa.faceId,
                                 BitVec.ofNat 32 sa.orientBit, sa.flags] ⋆
                              cell64 (aPtr + 112#64) (BitVec.ofNat 64 sa.branchId) ⋆
                              cell64 (aPtr + 120#64) (BitVec.ofNat 64 sa.pad)) ⋆
                             ((cell64 bPtr (BitVec.ofInt 64 sb.tx) ⋆
                               cell64 (bPtr + 8#64) (BitVec.ofInt 64 sb.ty) ⋆
                               array64 (bPtr + 16#64) (sb.jetC.map (BitVec.ofInt 64)) ⋆
                               array (t := i32) (bPtr + 80#64)
                                 [BitVec.ofNat 32 sb.jetOrd, BitVec.ofNat 32 sb.surfId,
                                  BitVec.ofNat 32 sb.sideFlag, BitVec.ofNat 32 sb.cellBelow,
                                  BitVec.ofNat 32 sb.cellAbove, BitVec.ofNat 32 sb.faceId,
                                  BitVec.ofNat 32 sb.orientBit, sb.flags] ⋆
                               cell64 (bPtr + 112#64) (BitVec.ofNat 64 sb.branchId) ⋆
                               cell64 (bPtr + 120#64) (BitVec.ofNat 64 sb.pad)) ⋆ Rest)) mlJ :=
                            sep_iff.mpr ⟨ma, mRest1, hua, hdja, by fperm haC,
                              sep_iff.mpr ⟨mb, mRest, hub, hdjb, by fperm hbC, hRest⟩⟩
                          dsimp only; rw [haEq, hbEq]
                          obtain ⟨ltxA, ltxB, stxA, stxB, hM1⟩ :=
                            vkab_swap_cell64_pair (fperm% hBoth :
                              (cell64 aPtr _ ⋆ cell64 bPtr _ ⋆ _) mlJ)
                          obtain ⟨ltyA, ltyB, styA, styB, hM2⟩ :=
                            vkab_swap_cell64_pair (fperm% hM1 :
                              (cell64 (aPtr + 8#64) _ ⋆ cell64 (bPtr + 8#64) _ ⋆ _) _)
                          clear hSplit hBoth hM1 ma mRest1 hua hdja haC hRest1 mb mRest hub hdjb
                            hbC hRest hRoA hRoB hc
                          fsteps_straight; apply vkab_wp_load64 ltxA
                          fsteps_straight; apply vkab_wp_load64 ltxB
                          fsteps_straight; apply vkab_wp_store64 stxA
                          fsteps_straight; apply vkab_wp_store64 stxB
                          fsteps_straight; apply vkab_wp_load64 ltyA
                          fsteps_straight; apply vkab_wp_load64 ltyB
                          fsteps_straight; apply vkab_wp_store64 styA
                          fsteps_straight; apply vkab_wp_store64 styB
                          fsteps_straight
                          let aws := sa.jetC.map (BitVec.ofInt 64)
                          let bws := sb.jetC.map (BitVec.ofInt 64)
                          have hAL8 : aws.length = 8 := by rw [List.length_map, haRng.2.2.1]
                          have hBL8 : bws.length = 8 := by rw [List.length_map, hbRng.2.2.1]
                          floop_inv
                            (inv := fun (_ti, k, ()) mlK =>
                              k.toNat ≤ 8 ∧
                              (array64 (aPtr + 16#64) (bws.take k.toNat ++ aws.drop k.toNat) ⋆
                               array64 (bPtr + 16#64) (aws.take k.toNat ++ bws.drop k.toNat) ⋆
                               cell64 aPtr (BitVec.ofInt 64 sb.tx) ⋆
                               cell64 (aPtr + 8#64) (BitVec.ofInt 64 sb.ty) ⋆
                               cell64 bPtr (BitVec.ofInt 64 sa.tx) ⋆
                               cell64 (bPtr + 8#64) (BitVec.ofInt 64 sa.ty) ⋆
                               array (t := i32) (aPtr + 80#64)
                                 [BitVec.ofNat 32 sa.jetOrd, BitVec.ofNat 32 sa.surfId,
                                  BitVec.ofNat 32 sa.sideFlag, BitVec.ofNat 32 sa.cellBelow,
                                  BitVec.ofNat 32 sa.cellAbove, BitVec.ofNat 32 sa.faceId,
                                  BitVec.ofNat 32 sa.orientBit, sa.flags] ⋆
                               array (t := i32) (bPtr + 80#64)
                                 [BitVec.ofNat 32 sb.jetOrd, BitVec.ofNat 32 sb.surfId,
                                  BitVec.ofNat 32 sb.sideFlag, BitVec.ofNat 32 sb.cellBelow,
                                  BitVec.ofNat 32 sb.cellAbove, BitVec.ofNat 32 sb.faceId,
                                  BitVec.ofNat 32 sb.orientBit, sb.flags] ⋆
                               cell64 (aPtr + 112#64) (BitVec.ofNat 64 sa.branchId) ⋆
                               cell64 (aPtr + 120#64) (BitVec.ofNat 64 sa.pad) ⋆
                               cell64 (bPtr + 112#64) (BitVec.ofNat 64 sb.branchId) ⋆
                               cell64 (bPtr + 120#64) (BitVec.ofNat 64 sb.pad) ⋆ Rest) mlK)
                            (μ := fun (_, k, ()) => 8 - k.toNat)
                          · fjump
                            refine ⟨Nat.zero_le _, ?_⟩
                            have h0k : (0 : BitVec 64).toNat = 0 := rfl
                            simp only [h0k, List.take_zero, List.drop_zero, List.nil_append]
                            fperm hM2
                          · rename_i mlK ihK hkLe hMK
                            have h8N : (8 : BitVec 64).toNat = 8 := rfl
                            fsteps_straight; fguard => hc hcF
                            · have hkLt : k.toNat < 8 := hc
                              have hk1 := vkab_bv64_add1_toNat (x := k) (by omega)
                              let lA := bws.take k.toNat ++ aws.drop k.toNat
                              let lB := aws.take k.toNat ++ bws.drop k.toNat
                              have hlAL : lA.length = 8 := by
                                dsimp only [lA]; simp [hAL8, hBL8]; omega
                              have hlBL : lB.length = 8 := by
                                dsimp only [lB]; simp [hAL8, hBL8]; omega
                              have hGetA : lA[k.toNat]'(by omega) = aws[k.toNat]'(by omega) := by
                                dsimp only [lA]
                                rw [List.getElem_append_right (by simp [hBL8]; omega)]
                                simp [hBL8, Nat.min_eq_left (by omega : k.toNat ≤ 8)]
                              have hGetB : lB[k.toNat]'(by omega) = bws[k.toNat]'(by omega) := by
                                dsimp only [lB]
                                rw [List.getElem_append_right (by simp [hAL8]; omega)]
                                simp [hAL8, Nat.min_eq_left (by omega : k.toNat ≤ 8)]
                              have hldA := vkab_array64_load (by omega : k.toNat < lA.length)
                                (fperm% hMK : (array64 (aPtr + 16#64) lA ⋆ _) mlK)
                              have hldB := vkab_array64_load (by omega : k.toNat < lB.length)
                                (fperm% hMK : (array64 (bPtr + 16#64) lB ⋆ _) mlK)
                              rw [hGetA, ← vkab_bv64_mul_off (aPtr + 16#64) k 8] at hldA
                              rw [hGetB, ← vkab_bv64_mul_off (bPtr + 16#64) k 8] at hldB
                              obtain ⟨stA, hMK1⟩ := vkab_array64_store_idx
                                (by omega : k.toNat < lA.length) (bws[k.toNat]'(by omega))
                                (fperm% hMK : (array64 (aPtr + 16#64) lA ⋆ _) mlK)
                              obtain ⟨stB, hMK2⟩ := vkab_array64_store_idx
                                (by omega : k.toNat < lB.length) (aws[k.toNat]'(by omega))
                                (fperm% hMK1 : (array64 (bPtr + 16#64) lB ⋆ _) _)
                              rw [← vkab_bv64_mul_off (aPtr + 16#64) k 8] at stA stB hMK2
                              rw [← vkab_bv64_mul_off (bPtr + 16#64) k 8] at stB hMK2
                              have hSetA := vkab_list_take_drop_set hBL8 hAL8 hc
                              have hSetB := vkab_list_take_drop_set hAL8 hBL8 hc
                              rw [hSetA, hSetB] at hMK2
                              clear hMK hMK1
                              fsteps_straight; apply vkab_wp_load64 hldA
                              fsteps_straight; apply vkab_wp_load64 hldB
                              fsteps_straight; apply vkab_wp_store64 stA
                              fsteps_straight; apply vkab_wp_store64 stB
                              fsteps_straight; fjump
                              · omega
                              · refine ⟨by omega, ?_⟩; rw [hk1]; fperm hMK2
                            · have hk8 : k.toNat = 8 := by omega
                              clear hcF
                              rw [hk8, List.take_of_length_le (by omega),
                                List.drop_of_length_le (by omega),
                                List.take_of_length_le (by omega),
                                List.drop_of_length_le (by omega),
                                List.append_nil, List.append_nil,
                                vkab_array32_8_expand aPtr, vkab_array32_8_expand bPtr] at hMK
                              let p := aPtr; let q := bPtr
                              obtain ⟨l0a, l0b, s0a, s0b, hS0⟩ :=
                                vkab_sw32_at (p + 80#64) (q + 80#64) (fperm% hMK)
                              obtain ⟨l1a, l1b, s1a, s1b, hS1⟩ :=
                                vkab_sw32_at (p + 84#64) (q + 84#64) (fperm% hS0)
                              obtain ⟨l2a, l2b, s2a, s2b, hS2⟩ :=
                                vkab_sw32_at (p + 88#64) (q + 88#64) (fperm% hS1)
                              obtain ⟨l3a, l3b, s3a, s3b, hS3⟩ :=
                                vkab_sw32_at (p + 92#64) (q + 92#64) (fperm% hS2)
                              obtain ⟨l4a, l4b, s4a, s4b, hS4⟩ :=
                                vkab_sw32_at (p + 96#64) (q + 96#64) (fperm% hS3)
                              obtain ⟨l5a, l5b, s5a, s5b, hS5⟩ :=
                                vkab_sw32_at (p + 100#64) (q + 100#64) (fperm% hS4)
                              obtain ⟨l6a, l6b, s6a, s6b, hS6⟩ :=
                                vkab_sw32_at (p + 104#64) (q + 104#64) (fperm% hS5)
                              obtain ⟨l7a, l7b, s7a, s7b, hS7⟩ :=
                                vkab_sw32_at (p + 108#64) (q + 108#64) (fperm% hS6)
                              obtain ⟨l8a, l8b, s8a, s8b, hS8⟩ :=
                                vkab_sw64_at (p + 112#64) (q + 112#64) (fperm% hS7)
                              obtain ⟨l9a, l9b, s9a, s9b, hS9⟩ :=
                                vkab_sw64_at (p + 120#64) (q + 120#64) (fperm% hS8)
                              clear hMK hS0 hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8
                              vkab_sw32 l0a l0b s0a s0b; vkab_sw32 l1a l1b s1a s1b
                              vkab_sw32 l2a l2b s2a s2b; vkab_sw32 l3a l3b s3a s3b
                              vkab_sw32 l4a l4b s4a s4b; vkab_sw32 l5a l5b s5a s5b
                              vkab_sw32 l6a l6b s6a s6b; vkab_sw32 l7a l7b s7a s7b
                              vkab_sw64 l8a l8b s8a s8b; vkab_sw64 l9a l9b s9a s9b
                              fsteps_straight; fjump
                              · rw [show (j - 1).toNat = j.toNat - 1 from hjSub]; omega
                              · have hRejoin := vkab_jetSectorArrayAt_join_swap hj1
                                  (fperm% (vkab_jet_rejoin_pair haNe hbNe haRng hbRng (fperm% hS9)))
                                have hPsw := vkab_swapAt_perm hj1
                                have hjSub' : (j - 1).toNat = j.toNat - 1 := hjSub
                                refine ⟨by rw [hjSub']; omega,
                                  atotalSwapAt curJ (j.toNat - 1) ((j.toNat - 1) + 1),
                                  by rw [vkab_swapAt_len]; exact hJLen, fun k hk => ?_, ?_, hRejoin⟩
                                · obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp
                                    (hPsw.mem_iff.mpr (List.getElem_mem hk))
                                  rw [← heq]; exact hJV idx hidx
                                · rw [hjSub', ← hDownEq]
                                  have hjS : j.toNat = (j.toNat - 1) + 1 := by omega
                                  conv => rhs; rw [hjS]; unfold vkabInsertDownWeak
                                  dsimp only
                                  have hg1 : curJ.getD (j.toNat - 1) default =
                                      curJ[j.toNat - 1]'(by omega) := by
                                    rw [List.getD_eq_getElem?_getD,
                                      List.getElem?_eq_getElem (by omega)]; rfl
                                  have hg2 : curJ.getD ((j.toNat - 1) + 1) default =
                                      curJ[j.toNat]'hjLt := by
                                    rw [← hjS, List.getD_eq_getElem?_getD,
                                      List.getElem?_eq_getElem hjLt]; rfl
                                  rw [hg1, hg2, hLtT]; simp only [↓reduceIte]
                      · ftactic =>
                          have hLtF : atotalJetLtBool (curJ[j.toNat]'hjLt)
                              (curJ[j.toNat - 1]'(by omega)) = false := by
                            rcases h : atotalJetLtBool (curJ[j.toNat]'hjLt)
                              (curJ[j.toNat - 1]'(by omega)) with _ | _
                            · rfl
                            · simp [h] at hc
                          refine ⟨curJ, hJLen, hJV, ?_, hJMem⟩
                          rw [← hDownEq]
                          have hjS : j.toNat = (j.toNat - 1) + 1 := by omega
                          conv => rhs; rw [hjS]; unfold vkabInsertDownWeak
                          dsimp only
                          have hg1 : curJ.getD (j.toNat - 1) default =
                              curJ[j.toNat - 1]'(by omega) := by
                            rw [List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem (by omega)]; rfl
                          have hg2 : curJ.getD ((j.toNat - 1) + 1) default =
                              curJ[j.toNat]'hjLt := by
                            rw [← hjS, List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem hjLt]; rfl
                          rw [hg1, hg2, hLtF]; simp only [Bool.false_eq_true, ↓reduceIte]
                  · ftactic =>
                      have hj0 : j.toNat = 0 := by omega
                      rw [hj0] at hDownEq
                      exact ⟨curJ, hJLen, hJV, by rw [← hDownEq]; rfl, hJMem⟩
          · ftactic =>
              have hiEq : i.toNat = xs.length := by omega
              rw [hiEq, Nat.sub_self] at hLoopEq
              have hCurEq : cur = vkabInsertLoopWeak xs 1 (xs.length - 1) := hLoopEq
              clear hi1Lo hiLe ihO hc hLoopEq
              floop_inv
                (inv := fun (i, ()) mlV =>
                  ml = mlV ∧ i.toNat + 1 ≤ cur.length ∧
                  ∀ (k : Nat) (hk : k < i.toNat) (hk1 : k + 1 < cur.length),
                    atotalJetLt (cur[k]'(by omega)) (cur[k + 1]'hk1))
                (μ := fun (i, ()) => cur.length - (i.toNat + 1))
              · fjump
                have h0N : (0 : BitVec 64).toNat = 0 := rfl
                exact ⟨rfl, by omega, fun _ hk _ => by simp at hk⟩
              · rename_i ihV hiVLe hPrevAdj
                have h1N : (1 : BitVec 64).toNat = 1 := rfl
                have hMod1 : (i.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 = i.toNat + 1 := by
                  rw [h1N, Nat.mod_eq_of_lt (by omega)]
                sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [hMod1] at hc
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                      vkab_bv64_add1_toNat (x := i) (by omega)
                    have hiVLt : i.toNat + 1 < cur.length := by omega
                    have hRo1 := (vkab_jetSectorArrayAt_to_ro hCurMem
                      (by omega : i.toNat < cur.length)).2
                    have hRo2 := (vkab_jetSectorArrayAt_to_ro hCurMem hiVLt).2
                    rw [← vkab_bv64_mul_off sPtr i 128] at hRo1
                    have hAddr2 := vkab_bv64_mul_off sPtr (i + 1#64) 128
                    rw [hi1] at hAddr2; rw [← hAddr2] at hRo2
                    apply wp_call_of_spec; apply hLt; dsimp only [vals, Arg.val, vkabJet8LtSpec]
                    refine ⟨cur[i.toNat]'(by omega), cur[i.toNat + 1]'hiVLt,
                      hRo1, hRo2, hCurV i.toNat (by omega), hCurV (i.toNat + 1) hiVLt, ?_⟩
                    sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hNlt : ¬ atotalJetLt
                            (cur[i.toNat]'(by omega)) (cur[i.toNat + 1]'hiVLt) :=
                          fun hlt => hc (by unfold atotalJetLt at hlt; simp [hlt])
                        exact hF6.val ml cur hCurLen hCurMem fun h => by
                          rcases Option.isSome_iff_exists.mp h.2.2.2 with ⟨ys, hSort⟩
                          have hEqY : cur = ys := by
                            unfold atotalSortJetSectors at hSort
                            have hf : (decide (xs.length < 2) ||
                                decide (xs.length > atotalMaxSectors)) = false := by
                              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                              unfold atotalMaxSectors; omega
                            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hSort
                            rw [hCurEq]; exact vkab_insertLoopWeak_eq_some hSort
                          rw [← hEqY] at hSort
                          exact hNlt ((vkab_sort_weak_iff hLo hHi hAllV hCurEq).mpr
                            hSort i.toNat hiVLt)
                    · ftactic => rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                    · ftactic =>
                        have hLtOk : atotalJetLt
                            (cur[i.toNat]'(by omega)) (cur[i.toNat + 1]'hiVLt) := by
                          rcases h : atotalJetLtBool
                              (cur[i.toNat]'(by omega)) (cur[i.toNat + 1]'hiVLt) with _ | _
                          · simp [h] at hc
                          · exact h
                        refine ⟨rfl, by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                          fun k hk hk1 => ?_⟩
                        rw [show (i + 1).toNat = i.toNat + 1 from hi1] at hk
                        by_cases hki : k = i.toNat
                        · subst hki; exact hLtOk
                        · exact hPrevAdj k (by omega) hk1
                · ftactic =>
                    rw [hMod1] at hc
                    have hiEnd : i.toNat + 1 = cur.length := by omega
                    have hSort : atotalSortJetSectors xs = some cur :=
                      (vkab_sort_weak_iff hLo hHi hAllV hCurEq).mp
                        (fun k hk => hPrevAdj k (by omega) hk)
                    exact hHold.val 1#64 ml (Or.inl rfl)
                      ⟨fun _ => ⟨hLo, hHi, hAllV, by rw [hSort]; rfl⟩, fun _ => rfl⟩
                      (fun _ => ⟨cur, hSort, hCurMem⟩) (fun h => by cases h)

#assert_std3 vkab_sort_jet8_sectors_wp

end LeanQbe.T.Examples.BRep.Proofs
