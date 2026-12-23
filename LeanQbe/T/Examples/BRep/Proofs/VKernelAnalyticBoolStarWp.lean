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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolJetWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolFastWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCadWp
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
# FrameCalc V2.10 Vertex-Star Balance & Persistent TopoName WP Proofs (`19`–`20`)
  (`BRep/Proofs/VKernelAnalyticBoolStarWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
19. `vkab_check_vertex_stars_wp` — full Tier-1 `iff` `VkabVertStarsOk` (`∂(∂C) = 0`)
20. `vkab_emit_toponames_wp` — persistent `TopoName` emitter with `DIFF`/`WR5` parity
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

/-! ## 1. Function `19`: `brep_vkab_check_vertex_stars_wp` -/

private theorem vkab_star_hdr_contra {cells : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {verts : List AtotalVertStarModel}
    {incids : List AtotalVertIncidModel} {nBr : Nat} {nCells nSheets : BitVec 64}
    (hCLen : cells.length = nCells.toNat) (hSLen : sheets.length = nSheets.toNat)
    (hV64 : verts.length < 2 ^ 64) (hI64 : incids.length < 2 ^ 64) :
    let V := VkabVertStarsOk cells sheets nBr verts incids
    (nCells = 0#64 → ¬ V) ∧ ((16384#64 : BitVec 64).toNat < nCells.toNat → ¬ V) ∧
    (nSheets = 0#64 → ¬ V) ∧ ((16384#64 : BitVec 64).toNat < nSheets.toNat → ¬ V) ∧
    ((4096#64 : BitVec 64).toNat < (BitVec.ofNat 64 verts.length).toNat → ¬ V) ∧
    ((16384#64 : BitVec 64).toNat < (BitVec.ofNat 64 incids.length).toNat → ¬ V) :=
  ⟨fun h0 hV => by rw [h0] at hCLen; change cells.length = 0 at hCLen; have := hV.1; omega,
   fun h0 hV => by
     have := hV.2.1; unfold atotalMaxCells at this; rw [← hCLen] at h0
     change 16384 < _ at h0; omega,
   fun h0 hV => by rw [h0] at hSLen; change sheets.length = 0 at hSLen; have := hV.2.2.1; omega,
   fun h0 hV => by
     have := hV.2.2.2.1; unfold atotalMaxSheets at this; rw [← hSLen] at h0
     change 16384 < _ at h0; omega,
   fun h0 hV => vkab_bv64_lt_contra (by decide) hV64 h0
     (by have := hV.2.2.2.2.1; unfold atotalMaxVerts at this; exact this),
   fun h0 hV => vkab_bv64_lt_contra (by decide) hI64 h0
     (by have := hV.2.2.2.2.2.1; unfold atotalMaxIncids at this; exact this)⟩

private theorem vkab_star_vert_contra {cells : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {verts : List AtotalVertStarModel}
    {incids : List AtotalVertIncidModel} {nBr : Nat} {v sumInc : BitVec 64}
    (hvLt : v.toNat < verts.length) (hI64 : incids.length < 2 ^ 64)
    (hSumLe : sumInc.toNat ≤ incids.length)
    (hSumEq : sumInc.toNat = atotalVertIncPrefix verts v.toNat)
    (hVid32 : (verts[v.toNat]'hvLt).vertId < 2 ^ 32)
    (hVal32 : (verts[v.toNat]'hvLt).surfValence < 2 ^ 32)
    (hIf32 : (verts[v.toNat]'hvLt).incFirst < 2 ^ 32)
    (hIc32 : (verts[v.toNat]'hvLt).incCount < 2 ^ 32) :
    let vt := verts[v.toNat]'hvLt
    let V := VkabVertStarsOk cells sheets nBr verts incids
    (BitVec.setWidth 64 (BitVec.ofNat 32 vt.vertId) ≠ v → ¬ V) ∧
    ((BitVec.setWidth 64 (BitVec.ofNat 32 vt.surfValence)).toNat < (2#64 : BitVec 64).toNat → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) ≠ sumInc → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) = sumInc →
      (BitVec.ofNat 64 incids.length - BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst)).toNat <
        (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incCount)).toNat → ¬ V) := by
  refine ⟨fun h0 hV => h0 ((vkab_bv32_zext_eq_bv hVid32 v).mpr
    (hV.2.2.2.2.2.2.2 v.toNat hvLt).1), fun h0 hV => ?_,
    fun h0 hV => h0 ((vkab_bv32_zext_eq_bv hIf32 sumInc).mpr
      ((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.1.trans hSumEq.symm)), fun hIfE h0 hV => ?_⟩
  · have := (hV.2.2.2.2.2.2.2 v.toNat hvLt).2.1
    rw [vkab_bv32_zext64_toNat _ hVal32] at h0; change _ < 2 at h0; omega
  · have := (hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.1
    have hIfN : (verts[v.toNat]'hvLt).incFirst = sumInc.toNat :=
      (vkab_bv32_zext_eq_bv hIf32 sumInc).mp hIfE
    have hLe : (BitVec.setWidth 64 (BitVec.ofNat 32 (verts[v.toNat]'hvLt).incFirst)).toNat ≤
        (BitVec.ofNat 64 incids.length).toNat := by
      rw [vkab_bv32_zext64_toNat _ hIf32, vkab_bv64_ofNat_toNat hI64]; omega
    rw [vkab_bv64_sub_toNat hLe, vkab_bv64_ofNat_toNat hI64, vkab_bv32_zext64_toNat _ hIf32,
        vkab_bv32_zext64_toNat _ hIc32] at h0; omega

private theorem vkab_star_inc_contra {cells : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {verts : List AtotalVertStarModel}
    {incids : List AtotalVertIncidModel} {nBr : Nat} {v j nCells nSheets : BitVec 64}
    (hvLt : v.toNat < verts.length) (hjLt : j.toNat < (verts[v.toNat]'hvLt).incCount)
    (hIdxLt : (verts[v.toNat]'hvLt).incFirst + j.toNat < incids.length)
    (hCLen : cells.length = nCells.toNat) (hSLen : sheets.length = nSheets.toNat)
    (hNb64 : nBr < 2 ^ 64)
    (hIc32 : (verts[v.toNat]'hvLt).incCount < 2 ^ 32)
    (hIV32 : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).vertId < 2 ^ 32)
    (hIB32 : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).branchId < 2 ^ 32)
    (hIS32 : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).sheetId < 2 ^ 32)
    (hID32 : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).dirIn < 2 ^ 32)
    (hIP32 : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).pairIdx < 2 ^ 32) :
    let vt := verts[v.toNat]'hvLt
    let inc := incids[vt.incFirst + j.toNat]'hIdxLt
    let V := VkabVertStarsOk cells sheets nBr verts incids
    (BitVec.setWidth 64 (BitVec.ofNat 32 inc.vertId) ≠ v → ¬ V) ∧
    ((BitVec.ofNat 64 nBr).toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 inc.branchId)).toNat →
      ¬ V) ∧
    (nSheets.toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 inc.sheetId)).toNat → ¬ V) ∧
    ((1#64 : BitVec 64).toNat < (BitVec.setWidth 64 (BitVec.ofNat 32 inc.dirIn)).toNat → ¬ V) ∧
    ((BitVec.setWidth 64 (BitVec.ofNat 32 vt.incCount)).toNat ≤
      (BitVec.setWidth 64 (BitVec.ofNat 32 inc.pairIdx)).toNat → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 inc.pairIdx) = j → ¬ V) ∧
    (∀ (hShN : inc.sheetId < sheets.length),
      let sh := sheets[inc.sheetId]'hShN
      sh.cellBelow < 2 ^ 32 → sh.cellAbove < 2 ^ 32 →
      (nCells.toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow)).toNat → ¬ V) ∧
      (nCells.toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove)).toNat → ¬ V)) := by
  refine ⟨fun h0 hV => h0 ((vkab_bv32_zext_eq_bv hIV32 v).mpr
    ((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).1),
    fun h0 hV => ?_, fun h0 hV => ?_, fun h0 hV => ?_, fun h0 hV => ?_, fun h0 hV => ?_,
    fun hShN hCb32 hCa32 => ⟨fun h0 hV => ?_, fun h0 hV => ?_⟩⟩
  · have := ((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.1
    rw [vkab_bv32_zext64_toNat _ hIB32, vkab_bv64_ofNat_toNat hNb64] at h0; omega
  · have := ((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.1
    rw [vkab_bv32_zext64_toNat _ hIS32, ← hSLen] at h0; omega
  · have := ((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.1
    rw [vkab_bv32_zext64_toNat _ hID32] at h0; change 1 < _ at h0; omega
  · have := ((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.1
    rw [vkab_bv32_zext64_toNat _ hIP32, vkab_bv32_zext64_toNat _ hIc32] at h0; omega
  · exact ((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.2.1
      ((vkab_bv32_zext_eq_bv hIP32 j).mp h0)
  · have := (((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.2.2 hShN).1
    rw [vkab_bv32_zext64_toNat _ hCb32, ← hCLen] at h0; omega
  · have := (((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.2.2 hShN).2.1
    rw [vkab_bv32_zext64_toNat _ hCa32, ← hCLen] at h0; omega

private theorem vkab_star_pair_contra {cells : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {verts : List AtotalVertStarModel}
    {incids : List AtotalVertIncidModel} {nBr : Nat} {v j : BitVec 64}
    (hvLt : v.toNat < verts.length) (hjLt : j.toNat < (verts[v.toNat]'hvLt).incCount)
    (hIdxLt : (verts[v.toNat]'hvLt).incFirst + j.toNat < incids.length)
    (hShN : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).sheetId < sheets.length)
    (hCbN : (sheets[(incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).sheetId]'hShN
      ).cellBelow < cells.length)
    (hCaN : (sheets[(incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).sheetId]'hShN
      ).cellAbove < cells.length)
    (hPidxLt : (verts[v.toNat]'hvLt).incFirst +
      (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).pairIdx < incids.length)
    (hDiff : (cells[(sheets[(incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).sheetId
      ]'hShN).cellBelow]'hCbN).keep3d ≠
      (cells[(sheets[(incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).sheetId
      ]'hShN).cellAbove]'hCaN).keep3d)
    (hIS32 : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).sheetId < 2 ^ 32)
    (hID1 : (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).dirIn ≤ 1)
    (hPS32 : (incids[(verts[v.toNat]'hvLt).incFirst +
      (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).pairIdx]'hPidxLt).sheetId < 2 ^ 32)
    (hPD32 : (incids[(verts[v.toNat]'hvLt).incFirst +
      (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).pairIdx]'hPidxLt).dirIn < 2 ^ 32)
    (hPP32 : (incids[(verts[v.toNat]'hvLt).incFirst +
      (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).pairIdx]'hPidxLt).pairIdx <
      2 ^ 32) :
    let vt := verts[v.toNat]'hvLt
    let inc := incids[vt.incFirst + j.toNat]'hIdxLt
    let pr := incids[vt.incFirst + inc.pairIdx]'hPidxLt
    let V := VkabVertStarsOk cells sheets nBr verts incids
    (BitVec.setWidth 64 (BitVec.ofNat 32 pr.pairIdx) ≠ j → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 pr.sheetId) ≠
      BitVec.setWidth 64 (BitVec.ofNat 32 inc.sheetId) → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 pr.dirIn) ≠
      1#64 - BitVec.setWidth 64 (BitVec.ofNat 32 inc.dirIn) → ¬ V) := by
  have hGetCb : (cells.getD (sheets[(incids[(verts[v.toNat]'hvLt).incFirst +
      j.toNat]'hIdxLt).sheetId]'hShN).cellBelow default).keep3d =
      (cells[(sheets[(incids[(verts[v.toNat]'hvLt).incFirst +
        j.toNat]'hIdxLt).sheetId]'hShN).cellBelow]'hCbN).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbN]; rfl
  have hGetCa : (cells.getD (sheets[(incids[(verts[v.toNat]'hvLt).incFirst +
      j.toNat]'hIdxLt).sheetId]'hShN).cellAbove default).keep3d =
      (cells[(sheets[(incids[(verts[v.toNat]'hvLt).incFirst +
        j.toNat]'hIdxLt).sheetId]'hShN).cellAbove]'hCaN).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCaN]; rfl
  refine ⟨fun h0 hV => ?_, fun h0 hV => ?_, fun h0 hV => ?_⟩
  · have hP := ((((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.2.2
      hShN).2.2 (by rw [hGetCb, hGetCa]; exact hDiff) hPidxLt).1
    exact h0 ((vkab_bv32_zext_eq_bv hPP32 j).mpr hP)
  · have hP := ((((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.2.2
      hShN).2.2 (by rw [hGetCb, hGetCa]; exact hDiff) hPidxLt).2.1
    exact h0 ((vkab_bv32_zext_eq_zext hPS32 hIS32).mpr hP)
  · have hP := ((((hV.2.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.2.2
      hShN).2.2 (by rw [hGetCb, hGetCa]; exact hDiff) hPidxLt).2.2
    have hID32 :
        (incids[(verts[v.toNat]'hvLt).incFirst + j.toNat]'hIdxLt).dirIn < 2 ^ 32 := by omega
    apply h0; apply BitVec.eq_of_toNat_eq
    rw [vkab_bv32_zext64_toNat _ hPD32,
        vkab_bv64_sub_toNat (by rw [vkab_bv32_zext64_toNat _ hID32]; exact hID1),
        vkab_bv32_zext64_toNat _ hID32]; exact hP

/-- 19. `brep_vkab_check_vertex_stars_wp` (triple/high-valence vertex-star link balance). -/
public theorem vkab_check_vertex_stars_wp (Γ : Env) :
    ∀ xs m Q X, vkabCheckVertexStarsSpec xs m Q X →
      Func.wp Γ brep_vkab_check_vertex_stars.body xs m Q X := by
  dsimp [brep_vkab_check_vertex_stars]
  rintro ⟨cPtr, nCells, shPtr, nSheets, svPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, brep_vkab_check_vertex_stars_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hcNe, hshNe, hsvNe, cells, sheets, verts, incids, nBr, hCLen, hSLen, hCells, hSheets,
     ⟨vPtr, iPtr, hV58, hI58, hNb64, hvNe, hiNe, lvP, lnv, liP, lni, lnb, hVerts, hIncids⟩, hQ⟩
  · rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  have hHold : VkabHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ VkabVertStarsOk cells sheets nBr verts incids) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF6 : VkabHold (¬ VkabVertStarsOk cells sheets nBr verts incids → Q (6#64, ()) m) :=
    ⟨fun hN => hHold.val 6#64 (Or.inr rfl)
      ⟨fun h => (by cases h), fun hV => absurd hV hN⟩⟩
  have hHC := vkab_star_hdr_contra (verts := verts) (incids := incids) (nBr := nBr)
    hCLen hSLen (by omega) (by omega)
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lnv; fsteps_straight; apply vkab_wp_load64 lni
  fsteps_straight; apply vkab_wp_load64 lnb
  fsteps_straight; fguard => h0 hNcPos; · exact hF6.val (hHC.1 h0)
  fsteps_straight; fguard => h0 hNcLe; · exact hF6.val (hHC.2.1 h0)
  fsteps_straight; fguard => h0 hNsPos; · exact hF6.val (hHC.2.2.1 h0)
  fsteps_straight; fguard => h0 hNsLe; · exact hF6.val (hHC.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hNvLe; · exact hF6.val (hHC.2.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hNiLe; · exact hF6.val (hHC.2.2.2.2.2 h0)
  clear hHC
  have hNcBd : 0 < cells.length ∧ cells.length ≤ atotalMaxCells := by
    have h1 : cells.length ≠ 0 := fun h => hNcPos (BitVec.eq_of_toNat_eq (by
      change nCells.toNat = 0; omega))
    change nCells.toNat ≤ 16384 at hNcLe; unfold atotalMaxCells; omega
  have hNsBd : 0 < sheets.length ∧ sheets.length ≤ atotalMaxSheets := by
    have h1 : sheets.length ≠ 0 := fun h => hNsPos (BitVec.eq_of_toNat_eq (by
      change nSheets.toNat = 0; omega))
    change nSheets.toNat ≤ 16384 at hNsLe; unfold atotalMaxSheets; omega
  have hNvBd : verts.length ≤ atotalMaxVerts := vkab_nat_le_of_le (by omega) hNvLe
  have hNiBd : incids.length ≤ atotalMaxIncids := vkab_nat_le_of_le (by omega) hNiLe
  apply wp_join_group (ts := []) (P := fun () mx => m = mx)
  · rintro _J1 ⟨⟩ _ rfl
    apply wp_join_group (ts := []) (P := fun () mx => m = mx)
    · rintro _J2 ⟨⟩ _ rfl
      fsteps_straight; apply vkab_wp_load64 lvP
      fsteps_straight; apply vkab_wp_load64 liP; fsteps_straight
      floop_inv
        (inv := fun (sumInc, v, ()) ml =>
          m = ml ∧ v.toNat ≤ verts.length ∧ sumInc.toNat ≤ incids.length ∧
          sumInc.toNat = atotalVertIncPrefix verts v.toNat ∧
          ∀ (k : Nat) (_ : k < v.toNat) (hkL : k < verts.length),
            let vt := verts[k]'hkL
            vt.vertId = k ∧ 2 ≤ vt.surfValence ∧
            vt.incFirst = atotalVertIncPrefix verts k ∧
            vt.incFirst + vt.incCount ≤ incids.length ∧
            ∀ (j : Nat) (_ : j < vt.incCount) (hidx : vt.incFirst + j < incids.length),
              let inc := incids[vt.incFirst + j]'hidx
              inc.vertId = k ∧ inc.branchId < nBr ∧ inc.sheetId < sheets.length ∧
              inc.dirIn ≤ 1 ∧ inc.pairIdx < vt.incCount ∧ inc.pairIdx ≠ j ∧
              ∀ (hs : inc.sheetId < sheets.length),
                let sh := sheets[inc.sheetId]'hs
                sh.cellBelow < cells.length ∧ sh.cellAbove < cells.length ∧
                ((cells.getD sh.cellBelow default).keep3d ≠
                  (cells.getD sh.cellAbove default).keep3d →
                  ∀ (hp : vt.incFirst + inc.pairIdx < incids.length),
                    let pr := incids[vt.incFirst + inc.pairIdx]'hp
                    pr.pairIdx = j ∧ pr.sheetId = inc.sheetId ∧ pr.dirIn = 1 - inc.dirIn))
        (μ := fun (_, v, ()) => verts.length - v.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ hk _ => by simp at hk⟩
      · rename_i ihV hvLe hSumLe hSumEq hPrevV
        fsteps_straight; fguard => hvLt hvDone
        · rw [vkab_bv64_ofNat_toNat (by omega)] at hvLt
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := vkab_bv64_add1_toNat (by omega)
          rcases hVerts v.toNat hvLt with ⟨hVid32, hVal32, hIf32, hIc32, lVid, lVal, lIf, lIc⟩
          rw [← vkab_bv64_mul_off vPtr v 32] at lVid lVal lIf lIc
          have hVC := vkab_star_vert_contra (cells := cells) (sheets := sheets) (nBr := nBr)
            hvLt (by omega) hSumLe hSumEq hVid32 hVal32 hIf32 hIc32
          fsteps_straight; apply vkab_wp_load32 lIf; fsteps_straight; apply vkab_wp_load32 lIc
          fsteps_straight; apply vkab_wp_load32 lVid
          fsteps_straight; fguard => h0 hVidEq; · exact hF6.val (hVC.1 h0)
          fsteps_straight; apply vkab_wp_load32 lVal
          fsteps_straight; fguard => h0 hValGe; · exact hF6.val (hVC.2.1 h0)
          fsteps_straight; fguard => h0 hIfEq; · exact hF6.val (hVC.2.2.1 h0)
          fsteps_straight; fguard => h0 hIcFit; · exact hF6.val (hVC.2.2.2 hIfEq h0)
          clear hVC
          let ifst := (verts[v.toNat]'hvLt).incFirst; let icnt := (verts[v.toNat]'hvLt).incCount
          have hIfToNat := vkab_bv32_zext64_toNat ifst hIf32
          have hIcToNat := vkab_bv32_zext64_toNat icnt hIc32
          have hVidE : (verts[v.toNat]'hvLt).vertId = v.toNat :=
            (vkab_bv32_zext_eq_bv hVid32 v).mp hVidEq
          have hVal2 : 2 ≤ (verts[v.toNat]'hvLt).surfValence := by
            rw [vkab_bv32_zext64_toNat _ hVal32] at hValGe; change 2 ≤ _ at hValGe; exact hValGe
          have hIfN : ifst = sumInc.toNat := (vkab_bv32_zext_eq_bv hIf32 sumInc).mp hIfEq
          have hIfLeNi : (BitVec.setWidth 64 (BitVec.ofNat 32 ifst)).toNat ≤
              (BitVec.ofNat 64 incids.length).toNat := by
            rw [hIfToNat, vkab_bv64_ofNat_toNat (by omega)]; omega
          have hIcN : icnt ≤ incids.length - ifst := by
            rw [hIcToNat, vkab_bv64_sub_toNat hIfLeNi, vkab_bv64_ofNat_toNat (by omega),
              hIfToNat] at hIcFit; omega
          fsteps_straight
          floop_inv
            (inv := fun (j, ()) ml2 =>
              m = ml2 ∧ j.toNat ≤ icnt ∧
              ∀ (k : Nat) (_ : k < j.toNat) (hidx : ifst + k < incids.length),
                let inc := incids[ifst + k]'hidx
                inc.vertId = v.toNat ∧ inc.branchId < nBr ∧ inc.sheetId < sheets.length ∧
                inc.dirIn ≤ 1 ∧ inc.pairIdx < icnt ∧ inc.pairIdx ≠ k ∧
                ∀ (hs : inc.sheetId < sheets.length),
                  let sh := sheets[inc.sheetId]'hs
                  sh.cellBelow < cells.length ∧ sh.cellAbove < cells.length ∧
                  ((cells.getD sh.cellBelow default).keep3d ≠
                    (cells.getD sh.cellAbove default).keep3d →
                    ∀ (hp : ifst + inc.pairIdx < incids.length),
                      let pr := incids[ifst + inc.pairIdx]'hp
                      pr.pairIdx = k ∧ pr.sheetId = inc.sheetId ∧ pr.dirIn = 1 - inc.dirIn))
            (μ := fun (j, ()) => icnt - j.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk _ => by simp at hk⟩
          · rename_i ihJ hjLe hPrevJ
            fsteps_straight; fguard => hjLt hjDone
            · rw [hIcToNat] at hjLt
              have hj1 : (j + 1#64).toNat = j.toNat + 1 := vkab_bv64_add1_toNat (by omega)
              have hIdxLt : ifst + j.toNat < incids.length := by omega
              have hIdxOff : iPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 ifst) + j) * 32#64 =
                  iPtr + BitVec.ofNat 64 (32 * (ifst + j.toNat)) := by
                rw [vkab_bv64_add_mul_off, hIfToNat]; omega
              rcases hIncids (ifst + j.toNat) hIdxLt with
                ⟨hIV32, hIB32, hSh32, hID32, hPr32, lIVid, lIBr, lISh, lIDir, lIPr⟩
              rw [← hIdxOff] at lIVid lIBr lISh lIDir lIPr
              have hIC := vkab_star_inc_contra hvLt hjLt hIdxLt hCLen hSLen hNb64 hIc32
                hIV32 hIB32 hSh32 hID32 hPr32
              fsteps_straight; apply vkab_wp_load32 lISh; fsteps_straight
              apply vkab_wp_load32 lIBr
              fsteps_straight; apply vkab_wp_load32 lIDir; fsteps_straight
              apply vkab_wp_load32 lIPr
              fsteps_straight; apply vkab_wp_load32 lIVid
              fsteps_straight; fguard => h0 hIVidEq; · exact hF6.val (hIC.1 h0)
              fsteps_straight; fguard => h0 hIBrLt; · exact hF6.val (hIC.2.1 h0)
              fsteps_straight; fguard => h0 hShLt; · exact hF6.val (hIC.2.2.1 h0)
              fsteps_straight; fguard => h0 hIDirLe; · exact hF6.val (hIC.2.2.2.1 h0)
              fsteps_straight; fguard => h0 hPrLt; · exact hF6.val (hIC.2.2.2.2.1 h0)
              fsteps_straight; fguard => h0 hPrNeJ; · exact hF6.val (hIC.2.2.2.2.2.1 h0)
              have hIVidE : (incids[ifst + j.toNat]'hIdxLt).vertId = v.toNat :=
                (vkab_bv32_zext_eq_bv hIV32 v).mp hIVidEq
              have hIBrN : (incids[ifst + j.toNat]'hIdxLt).branchId < nBr := by
                rw [vkab_bv32_zext64_toNat _ hIB32, vkab_bv64_ofNat_toNat hNb64] at hIBrLt
                exact hIBrLt
              have hShN : (incids[ifst + j.toNat]'hIdxLt).sheetId < sheets.length := by
                rw [vkab_bv32_zext64_toNat _ hSh32, ← hSLen] at hShLt; exact hShLt
              have hIDir1 : (incids[ifst + j.toNat]'hIdxLt).dirIn ≤ 1 := by
                rw [vkab_bv32_zext64_toNat _ hID32] at hIDirLe
                change _ ≤ 1 at hIDirLe; exact hIDirLe
              have hPrN : (incids[ifst + j.toNat]'hIdxLt).pairIdx < icnt := by
                rw [vkab_bv32_zext64_toNat _ hPr32, hIcToNat] at hPrLt; exact hPrLt
              have hPrNe : (incids[ifst + j.toNat]'hIdxLt).pairIdx ≠ j.toNat :=
                fun h => hPrNeJ ((vkab_bv32_zext_eq_bv hPr32 j).mpr h)
              rcases hSheets _ hShN with ⟨_, _, hCb32, hCa32, _, _, _, lShCb, lShCa, _⟩
              rw [← vkab_u32_mul_off shPtr _ 32 hSh32] at lShCb lShCa
              have hICsh := hIC.2.2.2.2.2.2 hShN hCb32 hCa32; clear hIC
              fsteps_straight; apply vkab_wp_load32 lShCb; fsteps_straight
              apply vkab_wp_load32 lShCa
              fsteps_straight; fguard => h0 hCbLt; · exact hF6.val (hICsh.1 h0)
              fsteps_straight; fguard => h0 hCaLt; · exact hF6.val (hICsh.2 h0)
              clear hICsh
              have hCbN : (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellBelow <
                  cells.length := by
                rw [vkab_bv32_zext64_toNat _ hCb32, ← hCLen] at hCbLt; exact hCbLt
              have hCaN : (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellAbove <
                  cells.length := by
                rw [vkab_bv32_zext64_toNat _ hCa32, ← hCLen] at hCaLt; exact hCaLt
              rcases hCells _ hCbN with
                ⟨_, _, _, _, _, _, hKb32, _, _, _, _, _, _, _, lCbKp, _, _⟩
              rcases hCells _ hCaN with
                ⟨_, _, _, _, _, _, hKa32, _, _, _, _, _, _, _, lCaKp, _, _⟩
              rw [← vkab_u32_mul_off cPtr _ 64 hCb32] at lCbKp
              rw [← vkab_u32_mul_off cPtr _ 64 hCa32] at lCaKp
              fsteps_straight
              apply wp_join_group (ts := []) (P := fun () mx =>
                m = mx ∧
                ((cells.getD (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellBelow
                    default).keep3d ≠
                  (cells.getD (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellAbove
                    default).keep3d →
                  ∀ (hp : ifst + (incids[ifst + j.toNat]'hIdxLt).pairIdx < incids.length),
                    let pr := incids[ifst + (incids[ifst + j.toNat]'hIdxLt).pairIdx]'hp
                    pr.pairIdx = j.toNat ∧
                    pr.sheetId = (incids[ifst + j.toNat]'hIdxLt).sheetId ∧
                    pr.dirIn = 1 - (incids[ifst + j.toNat]'hIdxLt).dirIn))
              · rintro _Jk ⟨⟩ _ ⟨rfl, hPairOk⟩
                fsteps_straight; fjump
                · rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega
                · rw [show (j + 1).toNat = j.toNat + 1 from hj1]
                  refine ⟨rfl, by omega, fun k hk hidxK => by
                    by_cases hkj : k = j.toNat
                    · subst hkj
                      exact ⟨hIVidE, hIBrN, hShN, hIDir1, hPrN, hPrNe,
                        fun _ => ⟨hCbN, hCaN, hPairOk⟩⟩
                    · exact hPrevJ k (by omega) hidxK⟩
              · intro _Jk _hJk
                have hGetCb :
                    (cells.getD (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellBelow
                      default).keep3d =
                    (cells[(sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellBelow
                      ]'hCbN).keep3d := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbN]; rfl
                have hGetCa :
                    (cells.getD (sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellAbove
                      default).keep3d =
                    (cells[(sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellAbove
                      ]'hCaN).keep3d := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCaN]; rfl
                fsteps_straight; apply vkab_wp_load32 lCbKp
                fsteps_straight; apply vkab_wp_load32 lCaKp; fsteps_straight
                fguard => hDiff hSame
                · have hNeK :
                      (cells[(sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellBelow
                        ]'hCbN).keep3d ≠
                      (cells[(sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellAbove
                        ]'hCaN).keep3d :=
                    fun h => hDiff (congrArg (BitVec.ofNat 32) h)
                  have hPidxLt : ifst + (incids[ifst + j.toNat]'hIdxLt).pairIdx < incids.length :=
                    by omega
                  have hPidxOff : iPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 ifst) +
                        BitVec.setWidth 64 (BitVec.ofNat 32
                          (incids[ifst + j.toNat]'hIdxLt).pairIdx)) * 32#64 =
                      iPtr + BitVec.ofNat 64
                        (32 * (ifst + (incids[ifst + j.toNat]'hIdxLt).pairIdx)) := by
                    rw [vkab_bv64_add_mul_off, hIfToNat, vkab_bv32_zext64_toNat _ hPr32]
                    rw [hIfToNat, vkab_bv32_zext64_toNat _ hPr32]; omega
                  rcases hIncids _ hPidxLt with ⟨_, _, hPS32, hPD32, hPP32, _, _, lPSh, lPDir, lPPr⟩
                  rw [← hPidxOff] at lPSh lPDir lPPr
                  have hPC := vkab_star_pair_contra (nBr := nBr) hvLt hjLt hIdxLt hShN hCbN hCaN
                    hPidxLt hNeK hSh32 hIDir1 hPS32 hPD32 hPP32
                  fsteps_straight; apply vkab_wp_load32 lPPr
                  fsteps_straight; fguard => h0 hPPrEq; · exact hF6.val (hPC.1 h0)
                  fsteps_straight; apply vkab_wp_load32 lPSh
                  fsteps_straight; fguard => h0 hPShEq; · exact hF6.val (hPC.2.1 h0)
                  fsteps_straight; apply vkab_wp_load32 lPDir
                  fsteps_straight; fguard => h0 hPDirEq; · exact hF6.val (hPC.2.2 h0)
                  fsteps_straight; fjump; refine ⟨rfl, fun _ _ => ⟨
                    (vkab_bv32_zext_eq_bv hPP32 j).mp hPPrEq,
                    (vkab_bv32_zext_eq_zext hPS32 hSh32).mp hPShEq, ?_⟩⟩
                  have := congrArg BitVec.toNat hPDirEq
                  rwa [vkab_bv32_zext64_toNat _ hPD32,
                       vkab_bv64_sub_toNat (by rw [vkab_bv32_zext64_toNat _ hID32]; exact hIDir1),
                       vkab_bv32_zext64_toNat _ hID32] at this
                · have hEqK :
                      (cells[(sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellBelow
                        ]'hCbN).keep3d =
                      (cells[(sheets[(incids[ifst + j.toNat]'hIdxLt).sheetId]'hShN).cellAbove
                        ]'hCaN).keep3d := by
                    have := congrArg BitVec.toNat hSame
                    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                         Nat.mod_eq_of_lt hKb32, Nat.mod_eq_of_lt hKa32] at this
                  fsteps_straight; fjump
                  exact ⟨rfl, fun hN => absurd hEqK (by rw [← hGetCb, ← hGetCa]; exact hN)⟩
            · rw [hIcToNat] at hjDone
              have hjEnd : j.toNat = icnt := by omega
              have hSumAdd : (sumInc + BitVec.setWidth 64 (BitVec.ofNat 32 icnt)).toNat =
                  sumInc.toNat + icnt := by
                rw [BitVec.toNat_add, hIcToNat, Nat.mod_eq_of_lt (by omega)]
              have hPrefNext : sumInc.toNat + icnt = atotalVertIncPrefix verts (v.toNat + 1) := by
                simp only [atotalVertIncPrefix, List.getElem?_eq_getElem hvLt, ← hSumEq]; rfl
              fsteps_straight; fjump
              · rw [show (v + 1).toNat = v.toNat + 1 from hv1]; omega
              · rw [show (v + 1).toNat = v.toNat + 1 from hv1, hSumAdd]
                exact ⟨rfl, by omega, by omega, hPrefNext, fun k hk hkL => by
                  by_cases hkv : k = v.toNat
                  · subst hkv
                    exact ⟨hVidE, hVal2, hIfN.trans hSumEq, by omega,
                      fun j' hj' hidx' => hPrevJ j' (by omega) hidx'⟩
                  · exact hPrevV k (by omega) hkL⟩
        · rw [vkab_bv64_ofNat_toNat (by omega)] at hvDone
          have hvEnd : v.toNat = verts.length := by omega
          fsteps_straight; fguard => h0 hEqNi
          · exact hF6.val fun hV => h0 (by
              rw [hvEnd] at hSumEq
              exact vkab_bv64_eq_ofNat (hSumEq.trans hV.2.2.2.2.2.2.1))
          have hSumEnd : sumInc.toNat = incids.length := by
            have := congrArg BitVec.toNat hEqNi; rwa [vkab_bv64_ofNat_toNat (by omega)] at this
          rw [hvEnd] at hSumEq
          have hOk : VkabVertStarsOk cells sheets nBr verts incids :=
            ⟨hNcBd.1, hNcBd.2, hNsBd.1, hNsBd.2, hNvBd, hNiBd, hSumEq.symm.trans hSumEnd,
             fun v hv => hPrevV v (by omega) hv⟩
          exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩
    · intro _J2 _hJ2; fsteps_straight; fguard => hNiPos _
      · have := hiNe (vkab_nat_pos_of_bv_gt0 (by omega) hNiPos)
        fsteps_straight; apply vkab_wp_load64 liP; fsteps_straight; fguard => _ _
        fsteps_straight; fjump; rfl
      · fsteps_straight; fjump; rfl
  · intro _J1 _hJ1; fsteps_straight; fguard => hNvPos _
    · have := hvNe (vkab_nat_pos_of_bv_gt0 (by omega) hNvPos)
      fsteps_straight; apply vkab_wp_load64 lvP; fsteps_straight; fguard => _ _
      fsteps_straight; fjump; rfl
    · fsteps_straight; fjump; rfl

#assert_std3 vkab_check_vertex_stars_wp

/-! ## 2. Function `20`: `brep_vkab_emit_toponames_wp` -/

private theorem vkab_topoNameSlots_append (base : BitVec 64) (a b : Nat) :
    VkabTopoNameSlots base (a + b) =
      (VkabTopoNameSlots base a ⋆ VkabTopoNameSlots (base + BitVec.ofNat 64 (48 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabTopoNameSlots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabTopoNameSlots]
    rw [ih (base + 48#64)]
    have hptr : base + 48#64 + BitVec.ofNat 64 (48 * k) =
        base + BitVec.ofNat 64 (48 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_topoNameArrayAt_append (base : BitVec 64)
    (xs ys : List VkabTopoNameModel) :
    VkabTopoNameArrayAt base (xs ++ ys) =
      (VkabTopoNameArrayAt base xs ⋆
       VkabTopoNameArrayAt (base + BitVec.ofNat 64 (48 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabTopoNameArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabTopoNameArrayAt]
    rw [ih (base + 48#64)]
    have hptr : base + 48#64 + BitVec.ofNat 64 (48 * rest.length) =
        base + BitVec.ofNat 64 (48 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_word64Slots_split6_eq (p : BitVec 64) :
    VkabWord64Slots p 6 =
      (VkabWord64Slots p 1 ⋆ VkabWord64Slots (p + 8#64) 1 ⋆ VkabWord64Slots (p + 16#64) 1 ⋆
       VkabWord64Slots (p + 24#64) 1 ⋆ VkabWord64Slots (p + 32#64) 1 ⋆
       VkabWord64Slots (p + 40#64) 1) := by
  funext m
  simp only [VkabWord64Slots, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_topoName_slot_store6 {p : BitVec 64} (w0 w1 w2 w3 w4 w5 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((fun mx => ∃ ws : List (BitVec 64), ws.length = 6 ∧ array64 p ws mx) ⋆ R) m) :
    let m1 := storeMem m i64 p w0
    let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2
    let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4
    let m6 := storeMem m5 i64 (p + 40#64) w5
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    (array64 p [w0, w1, w2, w3, w4, w5] ⋆ R) m6 := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw6, hArr⟩, hRest⟩ := sep_iff.mp hm
  have hS : (VkabWord64Slots p 6 ⋆ R) m := by
    have := vkab_word64Slots_of_array64 (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
    rwa [hw6] at this
  rw [vkab_word64Slots_split6_eq p] at hS
  obtain ⟨s0, hm1⟩ := vkab_word64Slots_one_store w0 (fperm% hS : (VkabWord64Slots p 1 ⋆ _) m)
  obtain ⟨s1, hm2⟩ :=
    vkab_word64Slots_one_store w1 (fperm% hm1 : (VkabWord64Slots (p + 8#64) 1 ⋆ _) _)
  obtain ⟨s2, hm3⟩ :=
    vkab_word64Slots_one_store w2 (fperm% hm2 : (VkabWord64Slots (p + 16#64) 1 ⋆ _) _)
  obtain ⟨s3, hm4⟩ :=
    vkab_word64Slots_one_store w3 (fperm% hm3 : (VkabWord64Slots (p + 24#64) 1 ⋆ _) _)
  obtain ⟨s4, hm5⟩ :=
    vkab_word64Slots_one_store w4 (fperm% hm4 : (VkabWord64Slots (p + 32#64) 1 ⋆ _) _)
  obtain ⟨s5, hm6⟩ :=
    vkab_word64Slots_one_store w5 (fperm% hm5 : (VkabWord64Slots (p + 40#64) 1 ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, ?_⟩
  simp only [array64, show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl,
    show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
  fperm hm6

private theorem vkab_bv64_xor_bit (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

private theorem vkab_emitTopoNames_step (op : Nat) (srcs : List VkabTopoNameModel)
    (isVoids : List Nat) {i : Nat} (hi : i < srcs.length) :
    let s := srcs[i]'hi
    let iv := isVoids.getD i 0
    let df := if op = 2 ∧ s.srcSolid = 1 then 1 else 0
    (vkabEmitTopoNames op srcs isVoids).take (i + 1) =
      (vkabEmitTopoNames op srcs isVoids).take i ++
        [{ s with orientBit := (s.orientBit ^^^ df) ^^^ iv }] := by
  have hiE : i < (vkabEmitTopoNames op srcs isVoids).length := by
    simp [vkabEmitTopoNames, hi]
  rw [List.take_succ_eq_append_getElem hiE]
  congr 1; simp only [vkabEmitTopoNames, List.getElem_map, List.getElem_range]
  have hgi : srcs.getD i default = srcs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [hgi]

/-- 20. `brep_vkab_emit_toponames_wp` (persistent `TopoName` emitter with `DIFF`/`WR5` parity). -/
public theorem vkab_emit_toponames_wp (Γ : Env) :
    ∀ xs m Q X, vkabEmitTopoNamesSpec xs m Q X →
      Func.wp Γ brep_vkab_emit_toponames.body xs m Q X := by
  dsimp [brep_vkab_emit_toponames]
  rintro ⟨linPtr, op, outPtr, cap, cntPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, brep_vkab_emit_toponames_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hLinNe, hOutNe, hCntNe, srcs, isVoids, R, hLin0, hRLin, hSlots, hQ⟩
  · rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (op.toNat ≤ 2 ∧ srcs.length > cap.toNat ∧ srcs.length ≤ vkabMaxCount →
        rc = 5#64 ∧ m' = m) →
      (op.toNat ≤ 2 ∧ srcs.length ≤ cap.toNat →
        (rc = 1#64 ↔ VkabLineageValid srcs isVoids) ∧
        (rc = 1#64 →
          (VkabTopoNameArrayAt outPtr (vkabEmitTopoNames op.toNat srcs isVoids) ⋆
           cell64 cntPtr (BitVec.ofNat 64 srcs.length) ⋆ R) m')) →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  rcases hLin0 with ⟨sPtr0, vPtr0, hLen57, hVLen, hSVNe, lsP0, lvP0, ln0, hSrcs0⟩
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; fguard => hOpGt hOpLe
  · exact hHold.val 6#64 m (Or.inr (Or.inr rfl))
      (fun h => by have : (2 : BitVec 64).toNat = 2 := rfl; omega)
      (fun h => by have : (2 : BitVec 64).toNat = 2 := rfl; omega)
  have hOp2 : op.toNat ≤ 2 := by have : (2 : BitVec 64).toNat = 2 := rfl; omega
  fsteps_straight; apply vkab_wp_load64 ln0
  fsteps_straight; fguard => hNGt hNLe
  · have hGtMax : vkabMaxCount < srcs.length := by
      rw [vkab_bv64_ofNat_toNat (by omega)] at hNGt
      have : (16384 : BitVec 64).toNat = 16384 := rfl; unfold vkabMaxCount; omega
    exact hHold.val 6#64 m (Or.inr (Or.inr rfl)) (fun h => by omega)
      (fun _ => ⟨⟨(fun h => nomatch h), (fun hv => by have := hv.1; omega)⟩, fun h => nomatch h⟩)
  have hNMax : srcs.length ≤ vkabMaxCount := vkab_nat_le_of_le (by omega) hNLe
  fsteps_straight; fguard => hCapLt hCapGe
  · exact hHold.val 5#64 m (Or.inr (Or.inl rfl)) (fun _ => ⟨rfl, rfl⟩)
      (fun h => by rw [vkab_bv64_ofNat_toNat (by omega)] at hCapLt; omega)
  have hCapOk : srcs.length ≤ cap.toNat := by
    rw [vkab_bv64_ofNat_toNat (by omega)] at hCapGe; omega
  have hMemSl := hSlots hCapOk
  obtain ⟨mO, mR, huR, hdjR, hO, hRm⟩ := sep_iff.mp
    (fperm% hMemSl : ((VkabTopoNameSlots outPtr srcs.length ⋆ VkabWord64Slots cntPtr 1) ⋆ R) m)
  have hMemEq : (VkabTopoNameSlots outPtr srcs.length ⋆ VkabWord64Slots cntPtr 1 ⋆ Eq mR) m := by
    have h1 : ((VkabTopoNameSlots outPtr srcs.length ⋆ VkabWord64Slots cntPtr 1) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mO, mR, huR, hdjR, hO, rfl⟩
    fperm h1
  rcases hRLin mR hRm with ⟨sPtr, vPtr, _, _, hSVNeR, lsP, lvP, _, hSrcs⟩
  have hF6Invalid : VkabHold (∀ mx, ¬ VkabLineageValid srcs isVoids → Q (6#64, ()) mx) :=
    ⟨fun mx hNot => hHold.val 6#64 mx (Or.inr (Or.inr rfl)) (fun h => by omega)
      (fun _ => ⟨⟨(fun h => nomatch h), (fun hv => absurd hv hNot)⟩, fun h => nomatch h⟩)⟩
  apply wp_join_group (ts := []) (P := fun () mx => m = mx)
  · rintro _J0 ⟨⟩ _ rfl
    fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lsP)
    fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lvP)
    fsteps_straight
    let emitted := vkabEmitTopoNames op.toNat srcs isVoids
    floop_inv
      (inv := fun (i, ()) ml =>
        ∃ (hiLe : i.toNat ≤ srcs.length),
          (∀ (k : Nat) (hk : k < i.toNat),
            let hk' : k < srcs.length := Nat.lt_of_lt_of_le hk hiLe
            let sk := srcs[k]'hk'
            sk.srcSolid ≤ 2 ∧ sk.orientBit ≤ 1 ∧ isVoids.getD k 0 ≤ 1 ∧
            ∀ (j : Nat) (hj : j < k),
              let sj := srcs[j]'(Nat.lt_trans hj hk')
              ¬ (sj.srcSolid = sk.srcSolid ∧ sj.srcFace = sk.srcFace ∧ sj.patchId = sk.patchId)) ∧
          (VkabTopoNameArrayAt outPtr (emitted.take i.toNat) ⋆
           VkabTopoNameSlots (outPtr + BitVec.ofNat 64 (48 * i.toNat)) (srcs.length - i.toNat) ⋆
           VkabWord64Slots cntPtr 1 ⋆ Eq mR) ml)
      (μ := fun (i, ()) => srcs.length - i.toNat)
    · fjump
      refine ⟨Nat.zero_le _, fun _ hk => by simp at hk, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkabTopoNameArrayAt,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      fperm hMemEq
    · rename_i ml ihI hiLe hPrevOk hMemI
      fsteps_straight; fguard => hiLt hiDone
      · rw [vkab_bv64_ofNat_toNat (by omega)] at hiLt
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := vkab_bv64_add1_toNat (by omega)
        let si := srcs[i.toNat]'hiLt; let ivi := isVoids.getD i.toNat 0
        rcases hSrcs i.toNat hiLt with
          ⟨⟨hSs64, hSf64, hSp64, hBr64, hPid64, hOb64, lSs, lSf, lSp, lBr, lPid, lOb⟩,
           hIv64, lIv⟩
        have hSOff := vkab_bv64_mul_off sPtr i 48
        have hVOff := vkab_bv64_mul_off vPtr i 8
        have hOOff := vkab_bv64_mul_off outPtr i 48
        rw [← hSOff] at lSs lSf lSp lBr lPid lOb; rw [← hVOff] at lIv
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lSs)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lSf)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lSp)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lBr)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lPid)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lOb)
        fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemI) lIv)
        fsteps_straight; fguard => hSsGt hSsLe
        · exact hF6Invalid.val ml fun hV => by
            have := (hV.2.2 i.toNat hiLt).1; rw [vkab_bv64_ofNat_toNat hSs64] at hSsGt
            have : (2 : BitVec 64).toNat = 2 := rfl; omega
        fsteps_straight; fguard => hObGt hObLe
        · exact hF6Invalid.val ml fun hV => by
            have := (hV.2.2 i.toNat hiLt).2.1; rw [vkab_bv64_ofNat_toNat hOb64] at hObGt
            have : (1 : BitVec 64).toNat = 1 := rfl; omega
        fsteps_straight; fguard => hIvGt hIvLe
        · exact hF6Invalid.val ml fun hV => by
            have := (hV.2.2 i.toNat hiLt).2.2.1; rw [vkab_bv64_ofNat_toNat hIv64] at hIvGt
            have : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hSs2 : si.srcSolid ≤ 2 := vkab_nat_le_of_le hSs64 hSsLe
        have hOb1 : si.orientBit ≤ 1 := vkab_nat_le_of_le hOb64 hObLe
        have hIv1 : ivi ≤ 1 := vkab_nat_le_of_le hIv64 hIvLe
        fsteps_straight
        floop_inv
          (inv := fun (j, ()) ml2 =>
            ml = ml2 ∧ ∃ (hjLe : j.toNat ≤ i.toNat),
              ∀ (k : Nat) (hk : k < j.toNat),
                let sk := srcs[k]'(Nat.lt_trans (Nat.lt_of_lt_of_le hk hjLe) hiLt)
                ¬ (sk.srcSolid = si.srcSolid ∧ sk.srcFace = si.srcFace ∧ sk.patchId = si.patchId))
          (μ := fun (j, ()) => i.toNat - j.toNat)
        · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩
        · rename_i ihJ hjLe hNoDup
          fsteps_straight; fguard => hjLt hjDone
          · have hj1 : (j + 1#64).toNat = j.toNat + 1 := vkab_bv64_add1_toNat (by omega)
            have hjSLt : j.toNat < srcs.length := by omega
            rcases hSrcs j.toNat hjSLt with
              ⟨⟨hJss64, hJsf64, _, _, hJpid64, _, lJss, lJsf, _, _, lJpid, _⟩, _, _⟩
            rw [← vkab_bv64_mul_off sPtr j 48] at lJss lJsf lJpid
            fsteps_straight
            apply wp_join_group (ts := []) (P := fun () mx =>
              ml = mx ∧
              ¬ ((srcs[j.toNat]'hjSLt).srcSolid = si.srcSolid ∧
                 (srcs[j.toNat]'hjSLt).srcFace = si.srcFace ∧
                 (srcs[j.toNat]'hjSLt).patchId = si.patchId))
            · rintro _Jdp ⟨⟩ _ ⟨rfl, hNotEqJ⟩
              fsteps_straight; fjump
              · rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega
              · refine ⟨rfl, by rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega,
                  fun k hk => ?_⟩
                rw [show (j + 1).toNat = j.toNat + 1 from hj1] at hk
                by_cases hkj : k = j.toNat
                · subst hkj; exact hNotEqJ
                · exact hNoDup k (by omega)
            · intro _Jdp _hJdp
              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI) lJss
              fsteps_straight; fguard => hEqSs hNeSs
              · fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI) lJsf
                fsteps_straight; fguard => hEqSf hNeSf
                · fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI) lJpid
                  fsteps_straight; fguard => hEqPid hNePid
                  · have h1 : (srcs[j.toNat]'hjSLt).srcSolid = si.srcSolid := by
                      have := congrArg BitVec.toNat hEqSs
                      rwa [vkab_bv64_ofNat_toNat hJss64, vkab_bv64_ofNat_toNat hSs64] at this
                    have h2 : (srcs[j.toNat]'hjSLt).srcFace = si.srcFace := by
                      have := congrArg BitVec.toNat hEqSf
                      rwa [vkab_bv64_ofNat_toNat hJsf64, vkab_bv64_ofNat_toNat hSf64] at this
                    have h3 : (srcs[j.toNat]'hjSLt).patchId = si.patchId := by
                      have := congrArg BitVec.toNat hEqPid
                      rwa [vkab_bv64_ofNat_toNat hJpid64, vkab_bv64_ofNat_toNat hPid64] at this
                    exact hF6Invalid.val ml fun hV =>
                      (hV.2.2 i.toNat hiLt).2.2.2 j.toNat hjLt ⟨h1, h2, h3⟩
                  · fsteps_straight; fjump; exact ⟨rfl, fun hEq => hNePid (by rw [hEq.2.2])⟩
                · fsteps_straight; fjump; exact ⟨rfl, fun hEq => hNeSf (by rw [hEq.2.1])⟩
              · fsteps_straight; fjump; exact ⟨rfl, fun hEq => hNeSs (by rw [hEq.1])⟩
          · have hjEq : j.toNat = i.toNat := by omega
            let df : Nat := if op.toNat = 2 ∧ si.srcSolid = 1 then 1 else 0
            apply wp_join_group (ts := [i64])
              (P := fun (dfBv, ()) mx => ml = mx ∧ dfBv = BitVec.ofNat 64 df)
            · rintro _Jdf ⟨dfBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              have hRem : srcs.length - i.toNat = 1 + (srcs.length - (i.toNat + 1)) := by omega
              rw [hRem, vkab_topoNameSlots_append] at hMemI
              simp only [VkabTopoNameSlots] at hMemI
              have hNextO : outPtr + BitVec.ofNat 64 (48 * i.toNat) + BitVec.ofNat 64 (48 * 1) =
                  outPtr + BitVec.ofNat 64 (48 * (i.toNat + 1)) := by
                rw [BitVec.add_assoc]; congr 1; wnf_omega
              rw [hNextO] at hMemI
              have hDf1 : df ≤ 1 := by dsimp only [df]; split <;> omega
              have hXor1 : BitVec.ofNat 64 si.orientBit ^^^ BitVec.ofNat 64 df =
                  BitVec.ofNat 64 (si.orientBit ^^^ df) := vkab_bv64_xor_bit _ _ hOb1 hDf1
              have hObDf1 : si.orientBit ^^^ df ≤ 1 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hOb1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDf1 with h2 | h2 <;> simp [h1, h2]
              have hXor2 : BitVec.ofNat 64 si.orientBit ^^^ BitVec.ofNat 64 df ^^^
                  BitVec.ofNat 64 ivi = BitVec.ofNat 64 ((si.orientBit ^^^ df) ^^^ ivi) := by
                rw [hXor1]; exact vkab_bv64_xor_bit _ _ hObDf1 hIv1
              have hObFin1 : (si.orientBit ^^^ df) ^^^ ivi ≤ 1 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hObDf1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hIv1 with h2 | h2 <;> simp [h1, h2]
              obtain ⟨s0, s1, s2, s3, s4, s5, hMemN⟩ :=
                vkab_topoName_slot_store6
                  (BitVec.ofNat 64 si.srcSolid) (BitVec.ofNat 64 si.srcFace)
                  (BitVec.ofNat 64 si.ssiPartner) (BitVec.ofNat 64 si.branchId)
                  (BitVec.ofNat 64 si.patchId)
                  (BitVec.ofNat 64 si.orientBit ^^^ BitVec.ofNat 64 df ^^^ BitVec.ofNat 64 ivi)
                  (fperm% hMemI : ((fun mx => ∃ ws : List (BitVec 64), ws.length = 6 ∧
                    array64 (outPtr + BitVec.ofNat 64 (48 * i.toNat)) ws mx) ⋆ _) ml)
              rw [← hOOff] at s0 s1 s2 s3 s4 s5 hMemN
              fsteps_straight; apply vkab_wp_store64 s0; fsteps_straight; apply vkab_wp_store64 s1
              fsteps_straight; apply vkab_wp_store64 s2; fsteps_straight; apply vkab_wp_store64 s3
              fsteps_straight; apply vkab_wp_store64 s4; fsteps_straight; apply vkab_wp_store64 s5
              fsteps_straight; fjump
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                refine ⟨by omega, fun k hk => ?_, ?_⟩
                · by_cases hki : k = i.toNat
                  · subst hki; exact ⟨hSs2, hOb1, hIv1, fun j' hj' => hNoDup j' (by omega)⟩
                  · exact hPrevOk k (by omega)
                · have hILeEm : i.toNat ≤ emitted.length := by
                    simp [emitted, vkabEmitTopoNames]; omega
                  rw [vkab_emitTopoNames_step op.toNat srcs isVoids hiLt,
                    vkab_topoNameArrayAt_append, List.length_take_of_le hILeEm]
                  simp only [VkabTopoNameArrayAt]
                  have hMemN' := vkab_array64_addr_eq hOOff hMemN
                  obtain ⟨mA, mB, huA, hdjA, hArr6, hRestA⟩ := sep_iff.mp hMemN'
                  rw [hXor2] at hArr6
                  have hOb64' : (si.orientBit ^^^ df) ^^^ ivi < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt hObFin1 (by decide)
                  have hTn : (VkabTopoNameAt (outPtr + BitVec.ofNat 64 (48 * i.toNat))
                      { si with orientBit := (si.orientBit ^^^ df) ^^^ ivi } ⋆ _) _ :=
                    sep_iff.mpr ⟨mA, mB, huA, hdjA,
                      ⟨hSs64, hSf64, hSp64, hBr64, hPid64, hOb64', hArr6⟩, hRestA⟩
                  fperm hTn
            · intro _Jdf _hJdf
              fsteps_straight; fguard => hOpEq2 hOpNe2
              · have ho2 : op.toNat = 2 := congrArg BitVec.toNat hOpEq2
                fsteps_straight; fguard => hSsEq1 hSsNe1
                · have hs1 : si.srcSolid = 1 := by
                    have := congrArg BitVec.toNat hSsEq1
                    rwa [vkab_bv64_ofNat_toNat hSs64] at this
                  fsteps_straight; fjump; exact ⟨rfl, by simp [df, ho2, hs1]⟩
                · have hs1 : si.srcSolid ≠ 1 := fun h => hSsNe1 (by rw [h])
                  fsteps_straight; fjump; exact ⟨rfl, by simp [df, hs1]⟩
              · have ho2 : op.toNat ≠ 2 := fun h => hOpNe2 (vkab_bv64_eq_ofNat h)
                fsteps_straight; fjump; exact ⟨rfl, by simp [df, ho2]⟩
      · rw [vkab_bv64_ofNat_toNat (by omega)] at hiDone
        have hiEnd : i.toNat = srcs.length := by omega
        rw [hiEnd, Nat.sub_self, List.take_of_length_le (by simp [emitted, vkabEmitTopoNames])]
          at hMemI
        simp only [VkabTopoNameSlots] at hMemI
        obtain ⟨stCnt, hMFin⟩ := vkab_word64Slots_one_store (BitVec.ofNat 64 srcs.length)
          (fperm% hMemI : (VkabWord64Slots cntPtr 1 ⋆ _) ml)
        fsteps_straight; apply vkab_wp_store64 stCnt; fsteps_straight
        have hLinValid : VkabLineageValid srcs isVoids :=
          ⟨hNMax, hVLen, fun k hk => hPrevOk k (by omega)⟩
        have hThaw := vkab_thaw_eq hRm (fperm% hMFin :
          ((VkabTopoNameArrayAt outPtr emitted ⋆
            cell64 cntPtr (BitVec.ofNat 64 srcs.length)) ⋆ Eq mR) _)
        exact hHold.val 1#64 _ (Or.inl rfl) (fun h => by omega)
          (fun _ => ⟨⟨fun _ => hLinValid, fun _ => rfl⟩, fun _ => hThaw⟩)
  · intro _J0 _hJ0; fsteps_straight; fguard => hNPos _
    · obtain ⟨hsNe, hvNe⟩ := hSVNeR (vkab_nat_pos_of_bv_gt0 (by omega) hNPos)
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lsP)
      fsteps_straight; fguard => _ _
      fsteps_straight; apply vkab_wp_load64 (vkab_load64_of_eq (fperm% hMemEq) lvP)
      fsteps_straight; fguard => _ _; fsteps_straight; fjump; rfl
    · fsteps_straight; fjump; rfl

#assert_std3 vkab_emit_toponames_wp

end LeanQbe.T.Examples.BRep.Proofs
