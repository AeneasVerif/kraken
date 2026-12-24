/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DRingsWp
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
# VKernelCad3DStarsWp — Tier-1 Functional WP Proof for Function `15` (`verify_pinch_and_stars`)

Proves 100% Tier-1 full functional `wp` for:
- `15`. `brep_vkcad3d_verify_pinch_and_stars` (`vkCad3d_verify_pinch_and_stars_wp`)

Verifies `2k`-sheet branch rings (calling `brep_vkcad3d_jet_lt`), `d ≥ 3` vertex-star
link-sphere balance, and emits exact canonical manifold pinch-twin involutions
(`<= std3`, `0 sorry`).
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


/-! ## 3. Function `15b`: `vkCad3d_check_vert_stars_wp` -/

/-- 15b. Internal `brep_vkcad3d_check_vert_stars`: read-only vertex-star link-balance validator. -/
public theorem vkCad3d_check_vert_stars_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dCheckVertStarsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_check_vert_stars.body xs m Q X := by
  dsimp only [brep_vkcad3d_check_vert_stars, vkCad3dCheckVertStarsSpec]
  rintro ⟨c3Ptr, ncBv, rinPtr, ⟨⟩⟩ m Q X
    ⟨cells, adjs, sheets, branches, sectors, verts, incids, op,
     hNc, hNcPos, hNcMax, hShMax, hBrMax, hVtMax, hInMax, hCellsR, hRegInR, hQ⟩
  dsimp only at hNc hQ
  let ok := AtotalVertStarsOk cells sheets branches.length verts incids
  have hHold : VkCad3dHold (∀ rc : BitVec 64,
      (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ ok) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF6 : VkCad3dHold (¬ ok → Q (6#64, ()) m) :=
    ⟨fun hN => hHold.val 6#64 (Or.inr rfl)
      (vkCad3d_fail_iff (k := 6) (by decide) (by decide) hN)⟩
  have hMfr : (Eq m ⋆ emp) m := by rw [sep_emp]
  rcases hRegInR with ⟨aPtr, sPtr, bPtr, scPtr, vPtr, iPtr,
    _, hSPNe, hBPNe, hScPNe, hVPNe, hIPNe,
    _, hSh58, hBr58, hSc56, hVt58, hIn58, _,
    _, _, lsP, lNsh, lbP, lNbr, lscP, lNsc, lvP, lNvt, liP, lNin, _,
    _, hSheetsR, hBranchesR, hSectorsR, hVertsR, hIncidsR⟩
  have hSh64 : sheets.length < 2 ^ 64 := Nat.lt_trans hSh58 (by decide)
  have hBr64 : branches.length < 2 ^ 64 := Nat.lt_trans hBr58 (by decide)
  have hVt64 : verts.length < 2 ^ 64 := Nat.lt_trans hVt58 (by decide)
  have hIn64 : incids.length < 2 ^ 64 := Nat.lt_trans hIn58 (by decide)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h3N : (3 : BitVec 64).toNat = 3 := rfl
  unfold Func.wp brep_vkcad3d_check_vert_stars_body
  c0_hfast_nogrp
  apply vkCad3d_wp_load64 (loadVal_frame hMfr lNsh); c0_hfast_nogrp
  apply vkCad3d_wp_load64 (loadVal_frame hMfr lNbr); c0_hfast_nogrp
  apply vkCad3d_wp_load64 (loadVal_frame hMfr lNvt); c0_hfast_nogrp
  apply vkCad3d_wp_load64 (loadVal_frame hMfr lNin); c0_hfast_nogrp
  -- Loop 2: verify `verts[0..nvt-1]` & `incids` star link balance
  floop_inv
    (inv := fun (curInc, v, ()) ml => ml = m ∧ v.toNat ≤ verts.length ∧
      curInc.toNat = atotalVertIncPrefix verts v.toNat ∧ curInc.toNat ≤ incids.length ∧
      ∀ (j : Nat) (hj : j < v.toNat) (hjL : j < verts.length),
        let vt := verts[j]'hjL
        vt.incFirst = atotalVertIncPrefix verts j ∧
        AtotalOneVertStarOk cells sheets branches.length vt incids j)
    (μ := fun (_, v, ()) => verts.length - v.toNat)
  · fjump
    exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _, fun _ hj => by simp at hj⟩
  · rename_i ih2 hvLe hCiEq hCiLe hVtPrev; c0_hfast_nogrp
    · have hvLt : v.toNat < verts.length := by rw [Nat.mod_eq_of_lt hVt64] at hc; omega
      have hv1 := vkCad3d_bv64_add1_toNat (x := v) (by unfold atotalMaxVerts at hVtMax; omega)
      let vt := verts[v.toNat]'hvLt
      obtain ⟨hvid32, hsv32, hif32, hic32, hvk32, _, lvid, lsv, lif, lic, lvk, lvfl, _⟩ :=
        hVertsR v.toNat hvLt
      have hVaddr := vkCad3d_bv64_mul_off vPtr v 32
      rw [← hVaddr] at lvid lsv lif lic lvk lvfl
      have hvidZ := vkCad3d_bv32_zext64_toNat vt.vertId hvid32
      have hifZ := vkCad3d_bv32_zext64_toNat vt.incFirst hif32
      have hicZ := vkCad3d_bv32_zext64_toNat vt.incCount hic32
      have hSubIn : (2 ^ 64 - curInc.toNat + incids.length) % 2 ^ 64 =
          incids.length - curInc.toNat := by
        have h1 : 2 ^ 64 - curInc.toNat + incids.length =
            2 ^ 64 + (incids.length - curInc.toNat) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      apply vkCad3d_wp_load64 (loadVal_frame hMfr lvP); c0_hfast_nogrp
      apply vkCad3d_wp_load32 (loadVal_frame hMfr lif); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hMfr lvP); c0_hfast_nogrp
      apply vkCad3d_wp_load32 (loadVal_frame hMfr lic); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hMfr lvP); c0_hfast_nogrp
      apply vkCad3d_wp_load32 (loadVal_frame hMfr lvid); c0_hfast_nogrp
      · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
          rw [hvidZ]; exact (h.2.2.2.2.2.2.1 v.toNat hvLt).2.1))
      apply vkCad3d_wp_load64 (loadVal_frame hMfr lvP); c0_hfast_nogrp
      apply vkCad3d_wp_load32 (loadVal_frame hMfr lsv); c0_hfast_nogrp
      · exact hF6.val fun h => by
          have := (h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.1
          rw [st_mod32_64 hsv32] at hc; omega
      apply vkCad3d_wp_load64 (loadVal_frame hMfr lvP); c0_hfast_nogrp
      apply vkCad3d_wp_load32 (loadVal_frame hMfr lvk); c0_hfast_nogrp
      · exact hF6.val fun h => by
          have := (h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.1
          rw [st_mod32_64 hvk32] at hc; omega
      apply vkCad3d_wp_load64 (loadVal_frame hMfr lvP); c0_hfast_nogrp
      apply vkCad3d_wp_load32 (loadVal_frame hMfr lvfl); c0_hfast_nogrp
      · exact hF6.val fun h => hc (h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.1
      · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
          rw [hifZ, hCiEq]; exact (h.2.2.2.2.2.2.1 v.toNat hvLt).1))
      · exact hF6.val fun h => by
          have h1 := (h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.1
          have h2 := (h.2.2.2.2.2.2.1 v.toNat hvLt).1
          rw [st_mod32_64 hic32, hSubIn] at hc; omega
      rename_i hvidEq hsvGe2' hvkLe3' hvflEq hifEq
      have hvidOk : vt.vertId = v.toNat := by
        have := congrArg BitVec.toNat hvidEq; rw [hvidZ] at this; exact this
      have hsvOk : 2 ≤ vt.surfValence := by
        dsimp only [vt] at hsv32 ⊢; rw [st_mod32_64 hsv32, h2N] at hsvGe2'; omega
      have hvkOk : vt.vertKind ≤ 3 := by
        dsimp only [vt] at hvk32 ⊢; rw [st_mod32_64 hvk32, h3N] at hvkLe3'; omega
      have hifOk : vt.incFirst = atotalVertIncPrefix verts v.toNat := by
        have := congrArg BitVec.toNat hifEq; rw [hifZ, hCiEq] at this; exact this
      have hicFit : vt.incFirst + vt.incCount ≤ incids.length := by
        dsimp only [vt] at hic32 hifOk ⊢; rw [st_mod32_64 hic32, hSubIn] at hc; omega
      -- Inner Loop 2b: verify `incids[inc_f + j]` for `j = 0..inc_c-1`
      floop_inv
        (inv := fun (j, ()) ml => ml = m ∧ j.toNat ≤ vt.incCount ∧
          ∀ (q : Nat) (_ : q < j.toNat) (hidx : vt.incFirst + q < incids.length),
            let inc := incids[vt.incFirst + q]'hidx
            inc.vertId = v.toNat ∧ inc.branchId < branches.length ∧
            inc.sheetId < sheets.length ∧ inc.dirIn ≤ 1 ∧ inc.flags = atotalFlagActive ∧
            ∀ (hs : inc.sheetId < sheets.length),
              let sh := sheets[inc.sheetId]'hs
              sh.cellBelow < cells.length ∧ sh.cellAbove < cells.length ∧
              sh.cellBelow ≠ sh.cellAbove ∧
              let kb := (cells.getD sh.cellBelow default).keep3d
              let ka := (cells.getD sh.cellAbove default).keep3d
              kb ≤ 1 ∧ ka ≤ 1 ∧
              (kb ≠ ka →
                inc.pairIdx < vt.incCount ∧ inc.pairIdx ≠ q ∧
                ∀ (hp : vt.incFirst + inc.pairIdx < incids.length),
                  let pr := incids[vt.incFirst + inc.pairIdx]'hp
                  pr.vertId = v.toNat ∧ pr.sheetId = inc.sheetId ∧
                  pr.dirIn = 1 - inc.dirIn ∧ pr.pairIdx = q))
        (μ := fun (j, ()) => vt.incCount - j.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hq => by simp at hq⟩
      · rename_i ihj hjLe hIncPrev; c0_hfast_nogrp
        · have hjLt : j.toNat < vt.incCount := by rw [st_mod32_64 hic32] at hc; omega
          have hj1 := vkCad3d_bv64_add1_toNat (x := j)
            (by unfold atotalMaxIncids at hInMax; omega)
          have hIdxLt : vt.incFirst + j.toNat < incids.length := by omega
          have hIdxN : (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) + j).toNat =
              vt.incFirst + j.toNat := by
            rw [BitVec.toNat_add, hifZ,
              Nat.mod_eq_of_lt (by unfold atotalMaxIncids at hInMax; omega)]
          let inc := incids[vt.incFirst + j.toNat]'hIdxLt
          obtain ⟨hiv32, hib32, his32, hid32, hip32, _, liv, lib, lis, lid, lip, lifl, _⟩ :=
            hIncidsR (vt.incFirst + j.toNat) hIdxLt
          have hIaddr : iPtr +
              (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) + j) * 32#64 =
              iPtr + BitVec.ofNat 64 (32 * (vt.incFirst + j.toNat)) := by
            rw [vkCad3d_bv64_mul_off, hIdxN]
          rw [← hIaddr] at liv lib lis lid lip lifl
          have hivZ := vkCad3d_bv32_zext64_toNat inc.vertId hiv32
          have hisZ := vkCad3d_bv32_zext64_toNat inc.sheetId his32
          have hidZ := vkCad3d_bv32_zext64_toNat inc.dirIn hid32
          have hipZ := vkCad3d_bv32_zext64_toNat inc.pairIdx hip32
          apply vkCad3d_wp_load64 (loadVal_frame hMfr liP); c0_hfast_nogrp
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lis); c0_hfast_nogrp
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lid); c0_hfast_nogrp
          apply vkCad3d_wp_load32 (loadVal_frame hMfr liv); c0_hfast_nogrp
          · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
              rw [hivZ]
              exact ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2 j.toNat hjLt hIdxLt).1))
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lib); c0_hfast_nogrp
          · exact hF6.val fun h => by
              have h1 := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2 j.toNat hjLt hIdxLt).2.1
              rw [st_mod32_64 hib32, Nat.mod_eq_of_lt hBr64] at hc
              dsimp only [vt] at hc; omega
          · exact hF6.val fun h => by
              have h1 := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2 j.toNat hjLt hIdxLt).2.2.1
              rw [st_mod32_64 his32, Nat.mod_eq_of_lt hSh64] at hc
              dsimp only [vt] at hc; omega
          · exact hF6.val fun h => by
              have h1 := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.1
              rw [st_mod32_64 hid32, h1N] at hc
              dsimp only [vt] at hc; omega
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lifl); c0_hfast_nogrp
          · exact hF6.val fun h =>
              hc ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2 j.toNat hjLt hIdxLt).2.2.2.2.1
          rename_i hivEq hibLt' hisLt' hidLe'
          have hiflEq : inc.flags = atotalFlagActive := hc
          have hivOk : inc.vertId = v.toNat := by
            have := congrArg BitVec.toNat hivEq; rw [hivZ] at this; exact this
          have hibOk : inc.branchId < branches.length := by
            dsimp only [inc]; rw [st_mod32_64 hib32, Nat.mod_eq_of_lt hBr64] at hibLt'; omega
          have hisOk : inc.sheetId < sheets.length := by
            dsimp only [inc]; rw [st_mod32_64 his32, Nat.mod_eq_of_lt hSh64] at hisLt'; omega
          have hidOk : inc.dirIn ≤ 1 := by
            dsimp only [inc]; rw [st_mod32_64 hid32, h1N] at hidLe'; omega
          let sh := sheets[inc.sheetId]'hisOk
          obtain ⟨_, _, _, hscb32, hsca32, _, _, _, _, _, lscb, lsca, _, _, _⟩ :=
            hSheetsR inc.sheetId hisOk
          have hShAddr : sPtr + BitVec.setWidth 64 (BitVec.ofNat 32 inc.sheetId) * 32#64 =
              sPtr + BitVec.ofNat 64 (32 * inc.sheetId) := by
            rw [vkCad3d_bv64_mul_off, hisZ]
          rw [← hShAddr] at lscb lsca
          have hscbZ := vkCad3d_bv32_zext64_toNat sh.cellBelow hscb32
          have hscaZ := vkCad3d_bv32_zext64_toNat sh.cellAbove hsca32
          apply vkCad3d_wp_load64 (loadVal_frame hMfr lsP); c0_hfast_nogrp
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lscb); c0_hfast_nogrp
          apply vkCad3d_wp_load64 (loadVal_frame hMfr lsP); c0_hfast_nogrp
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lsca); c0_hfast_nogrp
          · exact hF6.val fun h => by
              have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
              have h1 := hSh.1
              rw [st_mod32_64 hscb32, hNc] at hc
              dsimp only [inc, vt] at hc; omega
          · exact hF6.val fun h => by
              have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
              have h1 := hSh.2.1
              rw [st_mod32_64 hsca32, hNc] at hc
              dsimp only [inc, vt] at hc; omega
          · exact hF6.val fun h => by
              have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
              have hEq := congrArg BitVec.toNat hc; rw [hscbZ, hscaZ] at hEq
              exact hSh.2.2.1 hEq
          rename_i hscbLt' hscaLt'
          have hscbLt : sh.cellBelow < cells.length := by
            dsimp only [sh] at hscb32 ⊢; rw [st_mod32_64 hscb32, hNc] at hscbLt'; omega
          have hscaLt : sh.cellAbove < cells.length := by
            dsimp only [sh] at hsca32 ⊢; rw [st_mod32_64 hsca32, hNc] at hscaLt'; omega
          have hscbNe : sh.cellBelow ≠ sh.cellAbove := fun hEq =>
            hc (BitVec.eq_of_toNat_eq (by rw [hscbZ, hscaZ, hEq]))
          obtain ⟨hRgCb, _, _, _, _, _, _, _, _, _, _, _, lKb, _, _⟩ := hCellsR sh.cellBelow hscbLt
          obtain ⟨hRgCa, _, _, _, _, _, _, _, _, _, _, _, lKa, _, _⟩ := hCellsR sh.cellAbove hscaLt
          have hCbAddr : c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow) * 64#64 =
              c3Ptr + BitVec.ofNat 64 (64 * sh.cellBelow) := by
            rw [vkCad3d_bv64_mul_off, hscbZ]
          have hCaAddr : c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove) * 64#64 =
              c3Ptr + BitVec.ofNat 64 (64 * sh.cellAbove) := by
            rw [vkCad3d_bv64_mul_off, hscaZ]
          rw [← hCbAddr] at lKb; rw [← hCaAddr] at lKa
          have hKb32 := hRgCb.2.2.2.2.2.2.2.2.2.2.2.1
          have hKa32 := hRgCa.2.2.2.2.2.2.2.2.2.2.2.1
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lKb); c0_hfast_nogrp
          · exact hF6.val fun h => by
              have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
              have := hSh.2.2.2.1; rw [st_getD_eq hscbLt] at this
              rw [st_mod32_64 hKb32] at hc; omega
          apply vkCad3d_wp_load32 (loadVal_frame hMfr lKa); c0_hfast_nogrp
          · exact hF6.val fun h => by
              have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
              have := hSh.2.2.2.2.1; rw [st_getD_eq hscaLt] at this
              rw [st_mod32_64 hKa32] at hc; omega
          rename_i hKbLe'
          have hKbLe : (cells[sh.cellBelow]'hscbLt).keep3d ≤ 1 := by
            rw [st_mod32_64 hKb32] at hKbLe'; omega
          have hKaLe : (cells[sh.cellAbove]'hscaLt).keep3d ≤ 1 := by
            rw [st_mod32_64 hKa32] at hc; omega
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
            (((cells[sh.cellBelow]'hscbLt).keep3d ≠ (cells[sh.cellAbove]'hscaLt).keep3d) →
                inc.pairIdx < vt.incCount ∧ inc.pairIdx ≠ j.toNat ∧
                ∀ (hp : vt.incFirst + inc.pairIdx < incids.length),
                  let pr := incids[vt.incFirst + inc.pairIdx]'hp
                  pr.vertId = v.toNat ∧ pr.sheetId = inc.sheetId ∧
                  pr.dirIn = 1 - inc.dirIn ∧ pr.pairIdx = j.toNat))
          · rintro _Jpr ⟨⟩ _ ⟨rfl, hPrOk⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            apply ihj _ _ (by dsimp only; omega); dsimp only; rw [hj1]
            refine ⟨rfl, by omega, fun q hq hidx => ?_⟩
            by_cases hqe : q = j.toNat
            · subst hqe
              refine ⟨hivOk, hibOk, hisOk, hidOk, hiflEq, fun _ =>
                ⟨hscbLt, hscaLt, hscbNe, by rw [st_getD_eq hscbLt]; exact hKbLe,
                 by rw [st_getD_eq hscaLt]; exact hKaLe,
                 by rw [st_getD_eq hscbLt, st_getD_eq hscaLt]; exact hPrOk⟩⟩
            · exact hIncPrev q (by omega) hidx
          · intro _Jpr hJpr; c0_hfast_nogrp
            apply vkCad3d_wp_load32 (loadVal_frame hMfr lKb); c0_hfast_nogrp
            apply vkCad3d_wp_load32 (loadVal_frame hMfr lKa); c0_hfast_nogrp
            · have hNe : (cells[sh.cellBelow]'hscbLt).keep3d ≠
                  (cells[sh.cellAbove]'hscaLt).keep3d :=
                fun hEq => hc (by rw [hEq])
              apply vkCad3d_wp_load32 (loadVal_frame hMfr lip); c0_hfast_nogrp
              · exact hF6.val fun h => by
                  have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                    j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
                  have hPr := hSh.2.2.2.2.2
                    (by rw [st_getD_eq hscbLt, st_getD_eq hscaLt]; exact hNe)
                  dsimp only [inc, vt] at hip32 hic32 hPr
                  rw [st_mod32_64 hip32, st_mod32_64 hic32] at hc; omega
              · exact hF6.val fun h => by
                  have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                    j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
                  have hPr := hSh.2.2.2.2.2
                    (by rw [st_getD_eq hscbLt, st_getD_eq hscaLt]; exact hNe)
                  have := congrArg BitVec.toNat hc; rw [hipZ] at this; exact hPr.2.1 this
              rename_i hipLt'
              have hipLt : inc.pairIdx < vt.incCount := by
                dsimp only [inc, vt] at hip32 hic32 ⊢
                rw [st_mod32_64 hip32, st_mod32_64 hic32] at hipLt'; omega
              have hipNe : inc.pairIdx ≠ j.toNat := fun hEq =>
                hc (BitVec.eq_of_toNat_eq (by rw [hipZ, hEq]))
              have hPrIdxLt : vt.incFirst + inc.pairIdx < incids.length := by omega
              have hPrIdxN : (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) +
                  BitVec.setWidth 64 (BitVec.ofNat 32 inc.pairIdx)).toNat =
                  vt.incFirst + inc.pairIdx := by
                rw [BitVec.toNat_add, hifZ, hipZ,
                  Nat.mod_eq_of_lt (by unfold atotalMaxIncids at hInMax; omega)]
              let pr := incids[vt.incFirst + inc.pairIdx]'hPrIdxLt
              obtain ⟨hpv32, _, hps32, hpd32, hpp32, _, lpv, _, lps, lpd, lpp, _, _⟩ :=
                hIncidsR (vt.incFirst + inc.pairIdx) hPrIdxLt
              have hPrAddr : iPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) +
                  BitVec.setWidth 64 (BitVec.ofNat 32 inc.pairIdx)) * 32#64 =
                  iPtr + BitVec.ofNat 64 (32 * (vt.incFirst + inc.pairIdx)) := by
                rw [vkCad3d_bv64_mul_off, hPrIdxN]
              rw [← hPrAddr] at lpv lps lpd lpp
              have hpvZ := vkCad3d_bv32_zext64_toNat pr.vertId hpv32
              have hpsZ := vkCad3d_bv32_zext64_toNat pr.sheetId hps32
              have hpdZ := vkCad3d_bv32_zext64_toNat pr.dirIn hpd32
              have hppZ := vkCad3d_bv32_zext64_toNat pr.pairIdx hpp32
              have hSubDir : (1#64 - BitVec.setWidth 64 (BitVec.ofNat 32 inc.dirIn)).toNat =
                  1 - inc.dirIn := by
                have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hidZ, h1Bv]; exact hidOk)),
                  hidZ, h1Bv]
              apply vkCad3d_wp_load64 (loadVal_frame hMfr liP); c0_hfast_nogrp
              apply vkCad3d_wp_load32 (loadVal_frame hMfr lpv); c0_hfast_nogrp
              · exact hF6.val fun h => by
                  have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                    j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
                  have hP := (hSh.2.2.2.2.2
                    (by rw [st_getD_eq hscbLt, st_getD_eq hscaLt]; exact hNe)).2.2 hPrIdxLt
                  exact hc (BitVec.eq_of_toNat_eq (by rw [hpvZ, hP.1]))
              apply vkCad3d_wp_load32 (loadVal_frame hMfr lps); c0_hfast_nogrp
              · exact hF6.val fun h => by
                  have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                    j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
                  have hP := (hSh.2.2.2.2.2
                    (by rw [st_getD_eq hscbLt, st_getD_eq hscaLt]; exact hNe)).2.2 hPrIdxLt
                  exact hc (BitVec.eq_of_toNat_eq (by rw [hpsZ, hisZ, hP.2.1]))
              apply vkCad3d_wp_load32 (loadVal_frame hMfr lpd); c0_hfast_nogrp
              · exact hF6.val fun h => by
                  have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                    j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
                  have hP := (hSh.2.2.2.2.2
                    (by rw [st_getD_eq hscbLt, st_getD_eq hscaLt]; exact hNe)).2.2 hPrIdxLt
                  exact hc (BitVec.eq_of_toNat_eq (by
                    rw [hpdZ, show (1 : BitVec 64) - _ = 1#64 - _ from rfl, hSubDir, hP.2.2.1]))
              apply vkCad3d_wp_load32 (loadVal_frame hMfr lpp); c0_hfast_nogrp
              · exact hF6.val fun h => by
                  have hSh := ((h.2.2.2.2.2.2.1 v.toNat hvLt).2.2.2.2.2.2.2
                    j.toNat hjLt hIdxLt).2.2.2.2.2 hisOk
                  have hP := (hSh.2.2.2.2.2
                    (by rw [st_getD_eq hscbLt, st_getD_eq hscaLt]; exact hNe)).2.2 hPrIdxLt
                  exact hc (BitVec.eq_of_toNat_eq (by rw [hppZ, hP.2.2.2]))
              rename_i hpvEq hpsEq hpdEq
              exact hJpr _ _ ⟨rfl, fun _ => ⟨hipLt, hipNe, fun _ =>
                ⟨by have := congrArg BitVec.toNat hpvEq; rw [hpvZ] at this; exact this,
                 by have := congrArg BitVec.toNat hpsEq; rw [hpsZ, hisZ] at this; exact this,
                 by have := congrArg BitVec.toNat hpdEq
                    rw [hpdZ, show (1 : BitVec 64) - _ = 1#64 - _ from rfl, hSubDir] at this
                    exact this,
                 by have := congrArg BitVec.toNat hc; rw [hppZ] at this; exact this⟩⟩⟩
            · have hEq : (cells[sh.cellBelow]'hscbLt).keep3d =
                  (cells[sh.cellAbove]'hscaLt).keep3d := by
                have := congrArg BitVec.toNat hc
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKb32,
                  Nat.mod_eq_of_lt hKa32] at this; exact this
              exact hJpr _ _ ⟨rfl, fun hNe => absurd hEq hNe⟩
        · -- End of inner Loop 2b: step outer Loop 2
          have hjEq : j.toNat = vt.incCount := by
            dsimp only [vt] at hic32 hjLe ⊢; rw [st_mod32_64 hic32] at hc; omega
          rw [hjEq] at hIncPrev
          have hCiEqF : curInc.toNat = vt.incFirst := by rw [hCiEq, ← hifOk]
          have hCiNext : (curInc + BitVec.setWidth 64 (BitVec.ofNat 32 vt.incCount)).toNat =
              curInc.toNat + vt.incCount := by
            rw [BitVec.toNat_add, hicZ,
              Nat.mod_eq_of_lt (by
                unfold atotalMaxIncids at hInMax
                dsimp only [vt] at hCiEqF hicFit ⊢; omega)]
          apply ih2 _ _ (by dsimp only; omega); dsimp only
          rw [hv1, hCiNext, atotalVertIncPrefix_step verts v.toNat hvLt]
          refine ⟨rfl, by omega, by dsimp only [vt] at hCiEqF ⊢; omega,
            by dsimp only [vt] at hCiEqF hicFit ⊢; omega, fun q hq hqL => ?_⟩
          by_cases hqe : q = v.toNat
          · subst hqe
            exact ⟨hifOk, hvidOk, hsvOk, hvkOk, hvflEq, hicFit, hInMax, hIncPrev⟩
          · exact hVtPrev q (by omega) hqL
    · -- End of Loop 2: `cur_inc != ninc`
      rename_i hVdone
      have hvEq : v.toNat = verts.length := by rw [Nat.mod_eq_of_lt hVt64] at hVdone; omega
      rw [hvEq] at hCiEq
      exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
        rw [hCiEq, vkCad3d_bv64_ofNat_toNat hIn64]; exact h.2.2.2.2.2.2.2))
    · -- End of Loop 2: `cur_inc == ninc`, return 1
      rename_i hVdone
      have hvEq : v.toNat = verts.length := by rw [Nat.mod_eq_of_lt hVt64] at hVdone; omega
      rw [hvEq] at hCiEq
      have hIncTot : atotalVertIncPrefix verts verts.length = incids.length := by
        have := congrArg BitVec.toNat hc
        rw [hCiEq, vkCad3d_bv64_ofNat_toNat hIn64] at this; exact this
      have hVtOk : AtotalVertStarsOk cells sheets branches.length verts incids :=
        ⟨hNcPos, hNcMax, hShMax, hBrMax, hVtMax, hInMax,
         fun j hj => hVtPrev j (by omega) hj, hIncTot⟩
      exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hVtOk, fun _ => rfl⟩

#assert_std3 vkCad3d_check_vert_stars_wp

/-! ## 4. Function `15`: `vkCad3d_verify_pinch_and_stars_wp` -/

private theorem st_pinch_pre_next_le {cells : List AtotalCadCell3Model}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel} {b3 : Nat}
    (hb3Lt : b3 < branches.length) :
    (atotalDecomposeAllPinches cells (branches.take b3) sectors).length +
    (atotalDecomposeBranchPinch cells sectors (branches[b3]'hb3Lt).sectorFirst
      (branches[b3]'hb3Lt).sectorDeg).length ≤
    (atotalDecomposeAllPinches cells branches sectors).length := by
  have hStep := atotalDecomposeAllPinches_take_step cells branches sectors b3 hb3Lt
  have hDrop := List.take_append_drop (b3 + 1) branches
  have hAll : atotalDecomposeAllPinches cells branches sectors =
      atotalDecomposeAllPinches cells (branches.take (b3 + 1)) sectors ++
      atotalDecomposeAllPinches cells (branches.drop (b3 + 1)) sectors := by
    unfold atotalDecomposeAllPinches; rw [← List.flatMap_append, hDrop]
  rw [hAll, List.length_append, hStep, List.length_append]; omega

private theorem st_pinch_loop3b_init {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd fkb : Nat}
    {cur : List AtotalPinchTwinModel}
    (hCurL : cur.length = (atotalBranchSurviving cells sectors sf sd).length)
    (hCurPts : ∀ (q : Nat) (hq : q < cur.length),
      let (i, sc, k0, _) := (atotalBranchSurviving cells sectors sf sd).getD q (0, default, 0, 0)
      let t := cur[q]'hq
      t.branchId = sc.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = i ∧
      t.faceId = sc.faceId ∧ t.orient = (if k0 == 1 then 1 else -1)) :
    let brTw := atotalDecomposeBranchPinch cells sectors sf sd
    ∃ hLen : cur.length = brTw.length,
      ∀ (q : Nat) (hq : q < brTw.length),
        let t := cur[q]'(hLen ▸ hq); let r := brTw[q]'hq
        t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧
        t.sectorIdx = r.sectorIdx ∧ t.faceId = r.faceId ∧ t.orient = r.orient ∧
        (atotalShellPairIdx brTw.length fkb q < 0 → t = r) := by
  have hLen : cur.length = (atotalDecomposeBranchPinch cells sectors sf sd).length := by
    rw [atotalDecomposeBranchPinch_len]; exact hCurL
  refine ⟨hLen, fun q hq => ?_⟩
  have hOld := hCurPts q (hLen ▸ hq)
  have hR := atotalDecomposeBranchPinch_getElem cells sectors sf sd q hq
  dsimp only at hR ⊢; rw [hR]
  exact ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2, fun hlt => by omega⟩

private theorem st_pinch_pair_idx_bv {prBv : BitVec 64} {n : Nat}
    (hPrLt : prBv.toNat < n / 2) (hMax : n ≤ atotalMaxSectors) :
    (prBv * 2#64).toNat = prBv.toNat * 2 ∧
    (prBv * 2#64 + 1#64).toNat = prBv.toNat * 2 + 1 ∧
    (prBv * 2#64 + 1#64 + 1#64).toNat = prBv.toNat * 2 + 2 := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl; have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
  have h0 : (prBv * 2#64).toNat = prBv.toNat * 2 := by
    rw [BitVec.toNat_mul, h2, Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hMax; omega)]
  have h1' : (prBv * 2#64 + 1#64).toNat = prBv.toNat * 2 + 1 := by
    rw [BitVec.toNat_add, h0, h1, Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hMax; omega)]
  exact ⟨h0, h1', by rw [BitVec.toNat_add, h1', h1,
    Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hMax; omega)]⟩

private theorem st_pinch_tw_truncs {pBv k : BitVec 64} {brId curL sf nSc : Nat}
    (hbrId32 : brId < 2 ^ 32) (hpEq : pBv.toNat = curL)
    (hsf32 : sf < 2 ^ 32) (hIdxLt : sf + k.toNat < nSc) (hScMax : nSc ≤ atotalMaxSectors) :
    BitVec.setWidth 32 (BitVec.ofNat 64 brId) = BitVec.ofNat 32 brId ∧
    BitVec.setWidth 32 pBv = BitVec.ofNat 32 curL ∧
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) =
      BitVec.ofNat 32 (sf + k.toNat) := by
  have hsfZ := vkCad3d_bv32_zext64_toNat sf hsf32
  have hIdxN : (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k).toNat = sf + k.toNat := by
    rw [BitVec.toNat_add, hsfZ,
      Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hScMax; omega)]
  refine ⟨BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, vkCad3d_bv64_ofNat_toNat (Nat.lt_trans hbrId32 (by decide)),
        BitVec.toNat_ofNat]),
    by rw [st_setWidth32_eq_ofNat32, hpEq], by rw [st_setWidth32_eq_ofNat32, hIdxN]⟩

/-- 15. `brep_vkcad3d_verify_pinch_and_stars`: exact `2k`-sheet pinches & `d ≥ 3` stars. -/
public theorem vkCad3d_verify_pinch_and_stars_wp (Γ : Env)
    (hRings : Γ.Has "brep_vkcad3d_check_branch_rings" vkCad3dCheckBranchRingsSpec)
    (hStars : Γ.Has "brep_vkcad3d_check_vert_stars" vkCad3dCheckVertStarsSpec) :
    ∀ xs m Q X, vkCad3dVerifyPinchAndStarsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_verify_pinch_and_stars.body xs m Q X := by
  dsimp only [brep_vkcad3d_verify_pinch_and_stars, vkCad3dVerifyPinchAndStarsSpec]
  rintro ⟨c3Ptr, ncBv, rinPtr, routPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hC3Ne, hRiNe, hRoNe, cells, adjs, sheets, branches, sectors, verts, incids,
      bfPtr, twPtr, op, bCap, nBnd, tCap, initNt, nKill, pad, R,
      hNc, hTc58, hTwNe, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_verify_pinch_and_stars_body
    rcases hNull with rfl | rfl | rfl <;> (c0_hfast_nogrp <;> first | exact hQ0 | simp_all)
  · dsimp only at hC3Ne hRiNe hRoNe hNc hTc58 hTwNe hMem hRo hQ
    let twins := atotalDecomposeAllPinches cells branches sectors
    let ok := 1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
      AtotalBranchesWf branches sectors.length verts.length ∧
      VkCad3dAllBranchRingsWf cells branches sectors ∧
      AtotalVertStarsOk cells sheets branches.length verts incids ∧
      tCap ≤ vkCad3dMaxSectors ∧ twins.length ≤ tCap
    have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
      ((VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
        VkCad3dU32x8Slots twPtr tCap) ⋆ R) m)
    have hMemEq : (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
        VkCad3dU32x8Slots twPtr tCap ⋆ Eq mR) m := by
      have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩; fperm h1
    have hRoM := hRo m (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
        VkCad3dU32x8Slots twPtr tCap) (by fperm hMem)
    have hRoR := hRo mR emp (by fperm hRm)
    obtain ⟨hTc64, lTwP, lTc⟩ := st_regOutHdr_loads (fperm% hMemEq :
      (VkCad3dRegOutHdrAt routPtr _ _ _ _ _ _ _ _ ⋆ _) m)
    have hTcN := vkCad3d_bv64_ofNat_toNat hTc64
    unfold Func.wp brep_vkcad3d_verify_pinch_and_stars_body
    c0_hfast_nogrp <;> (try exact absurd hc hC3Ne) <;> (try exact absurd hc hRiNe) <;>
      (try exact absurd hc hRoNe)
    apply vkCad3d_wp_load64 lTc; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lTwP; c0_hfast_nogrp
    apply wp_call_of_spec; apply hRings
    dsimp only [vals, Arg.val, vkCad3dCheckBranchRingsSpec]
    refine ⟨cells, adjs, sheets, branches, sectors, verts, incids, op,
      hNc, by rw [hTcN]; exact hTwNe, hRoM.1, hRoM.2, fun rrc hrrc hIffR => ?_⟩
    c0_hfast_nogrp
    · exact hHold.val rrc m hrrc
        ⟨fun h => absurd h hc, fun h => absurd (hIffR.mpr ⟨h.1, h.2.1, h.2.2.2.2.1.2.2.1,
          h.2.2.2.2.1.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1, by rw [hTcN]; exact h.2.2.2.2.2.1,
          by rw [hTcN]; exact h.2.2.2.2.2.2⟩) hc⟩
        (fun h => absurd h hc) (fun _ => rfl)
    obtain ⟨hNcPos, hNcMax, hShMax, hInMax, hBrWf, hRingsWf, hTcMax', hTwFit'⟩ := hIffR.mp hc
    rw [hTcN] at hTcMax' hTwFit'
    have hTcMax : tCap ≤ vkCad3dMaxSectors := hTcMax'; have hTwFit : twins.length ≤ tCap := hTwFit'
    have hBrMax := hBrWf.1; have hScMax := hBrWf.2.1; have hVtMax := hBrWf.2.2.1
    apply wp_call_of_spec; apply hStars; dsimp only [vals, Arg.val, vkCad3dCheckVertStarsSpec]
    refine ⟨cells, adjs, sheets, branches, sectors, verts, incids, op,
      hNc, hNcPos, hNcMax, hShMax, hBrMax, hVtMax, hInMax, hRoM.1, hRoM.2,
      fun vrc hvrc hIffV => ?_⟩
    c0_hfast_nogrp
    · exact hHold.val vrc m (hvrc.elim Or.inl fun h => Or.inr (Or.inr h))
        ⟨fun h => absurd h hc, fun h => absurd (hIffV.mpr h.2.2.2.2.1) hc⟩
        (fun h => absurd h hc) (fun _ => rfl)
    have hVtOk : AtotalVertStarsOk cells sheets branches.length verts incids := hIffV.mp hc
    rcases hRoR with ⟨hCellsR, aPtr, sPtr, bPtr, scPtr, vPtr, iPtr,
      _, _, _, _, _, _, _, _, hBr58, hSc56, _, _, _, _, _, _, _, lbP, lNbr, lscP, _, _, _, _, _, _,
      _, _, hBranchesR, hSectorsR, _, _⟩
    have hBr64 : branches.length < 2 ^ 64 := Nat.lt_trans hBr58 (by decide)
    have h1N : (1 : BitVec 64).toNat = 1 := rfl
    have hBrAll : ∀ (j : Nat) (hj : j < branches.length),
        let br := branches[j]'hj
        br.branchId = j ∧ br.sectorFirst = atotalBranchSecPrefix branches j ∧
        2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
        br.v0 < verts.length ∧ br.v1 < verts.length ∧
        (br.flags &&& 1#32) = 1#32 ∧ br.flags.toNat ≤ 7 ∧
        AtotalBranchRingWf cells sectors br.sectorFirst br.sectorDeg := fun j hj =>
      let hb := hBrWf.2.2.2.1 j hj; let hr := hRingsWf.2.2.2.2.1 j hj
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
       hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, hr.2.2.2⟩
    have hMfr := (fperm% hMemEq : (Eq mR ⋆ _) m)
    clear hRings hStars hMem hRo hRoM hWm hrrc hIffR hvrc hIffV hc hTcMax' hTwFit'
    apply vkCad3d_wp_load64 (loadVal_frame hMfr lNbr); c0_hfast_nogrp
    apply vkCad3d_wp_load64 lTwP; c0_hfast_nogrp
    -- Loop 3: emit & pair pinch twins for `b = 0..nbr-1`
    floop_inv
      (inv := fun (baseOut, b3, ()) ml3 => b3.toNat ≤ branches.length ∧
        let pre := atotalDecomposeAllPinches cells (branches.take b3.toNat) sectors
        baseOut.toNat = pre.length ∧ pre.length ≤ twins.length ∧
        (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
         VkCad3dPinchTwinArrayAt twPtr pre ⋆
         VkCad3dU32x8Slots (twPtr + BitVec.ofNat 64 (32 * pre.length))
           (tCap - pre.length) ⋆ Eq mR) ml3)
      (μ := fun (_, b3, ()) => branches.length - b3.toNat)
    · fjump
      refine ⟨Nat.zero_le _, by simp [atotalDecomposeAllPinches], Nat.zero_le _, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
        atotalDecomposeAllPinches, List.flatMap_nil, VkCad3dPinchTwinArrayAt,
        List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      fperm hMemEq
    · rename_i ml3 ih3 hb3Le hBoEq hPreLe hm3; c0_hfast_nogrp
      · have hb3Lt : b3.toNat < branches.length := by rw [Nat.mod_eq_of_lt hBr64] at hc; omega
        have hb3_1 := vkCad3d_bv64_add1_toNat (x := b3)
          (by unfold atotalMaxBranches at hBrMax; omega)
        let br := branches[b3.toNat]'hb3Lt
        have hBr3 := hBrAll b3.toNat hb3Lt
        have hRing3 := hBr3.2.2.2.2.2.2.2.2
        obtain ⟨_, hsf32, hsd32, _, _, _, _, lsf, lsd, _, _, _, _⟩ :=
          hBranchesR b3.toNat hb3Lt
        have hBaddr := vkCad3d_bv64_mul_off bPtr b3 32
        rw [← hBaddr] at lsf lsd
        have hsfZ := vkCad3d_bv32_zext64_toNat br.sectorFirst hsf32
        have hsdZ := vkCad3d_bv32_zext64_toNat br.sectorDeg hsd32
        let pre := atotalDecomposeAllPinches cells (branches.take b3.toNat) sectors
        let brTw := atotalDecomposeBranchPinch cells sectors br.sectorFirst br.sectorDeg
        have hPreStep : atotalDecomposeAllPinches cells (branches.take (b3.toNat + 1)) sectors =
            pre ++ brTw := atotalDecomposeAllPinches_take_step cells branches sectors b3.toNat hb3Lt
        have hPreNextLe : pre.length + brTw.length ≤ twins.length := st_pinch_pre_next_le hb3Lt
        have hFr3 := (fperm% hm3 : (Eq mR ⋆ _) ml3)
        apply vkCad3d_wp_load64 (loadVal_frame hFr3 lbP); c0_hfast_nogrp
        apply vkCad3d_wp_load32 (loadVal_frame hFr3 lsf); c0_hfast_nogrp
        apply vkCad3d_wp_load64 (loadVal_frame hFr3 lbP); c0_hfast_nogrp
        apply vkCad3d_wp_load32 (loadVal_frame hFr3 lsd); c0_hfast_nogrp
        -- Inner Loop 3a: emit surviving twins for `k = 0..sd-1`
        floop_inv
          (inv := fun (pBv, fkbBv, k, ()) mlK => k.toNat ≤ br.sectorDeg ∧
            let surv := atotalBranchSurviving cells sectors br.sectorFirst k.toNat
            pBv.toNat = surv.length ∧
            fkbBv.toNat = (match surv[0]? with | some (_, _, kb, _) => kb | none => 0) ∧
            ∃ cur : List AtotalPinchTwinModel, cur.length = surv.length ∧
              (∀ (q : Nat) (hq : q < cur.length),
                let (i, sc, k0, _) := surv.getD q (0, default, 0, 0)
                let t := cur[q]'hq
                t.branchId = sc.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = i ∧
                t.faceId = sc.faceId ∧ t.orient = (if k0 == 1 then 1 else -1)) ∧
              (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
               VkCad3dPinchTwinArrayAt twPtr pre ⋆
               VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * pre.length)) cur ⋆
               VkCad3dU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (pre.length + cur.length)))
                 (tCap - (pre.length + cur.length)) ⋆ Eq mR) mlK)
          (μ := fun (_, _, k, ()) => br.sectorDeg - k.toNat)
        · fjump
          refine ⟨Nat.zero_le _, by simp [atotalBranchSurviving],
            by simp [atotalBranchSurviving], [], rfl, fun _ hq => by simp at hq, ?_⟩
          simp only [VkCad3dPinchTwinArrayAt, List.length_nil, Nat.add_zero]
          fperm hm3
        · rename_i mlK ihK hkLe hpEq hfkbEq cur hCurL hCurPts hmK; c0_hfast_nogrp
          · have hkLt : k.toNat < br.sectorDeg := by
              dsimp only [br] at hsd32 ⊢; rw [st_mod32_64 hsd32] at hc; omega
            have hk1 := vkCad3d_bv64_add1_toNat (x := k)
              (by unfold atotalMaxSectors at hScMax; omega)
            have hIdxLt : br.sectorFirst + k.toNat < sectors.length := by
              have hB := hBr3.2.2.2.1; dsimp only [br] at hB hkLt ⊢; omega
            have hIdxN : (BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorFirst) + k).toNat =
                br.sectorFirst + k.toNat := by
              rw [BitVec.toNat_add, hsfZ,
                Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hScMax; omega)]
            let sc := sectors[br.sectorFirst + k.toNat]'hIdxLt
            have hScOk := hRing3.2.2.2.2.2.1 k.toNat hkLt hIdxLt
            have hcbLt := hScOk.1; have hcaLt := hScOk.2.1
            obtain ⟨_, _, _, _, _, _, _, hcb32, hca32, hfid32, _, hbrId32, _,
              _, _, _, _, _, _, lcb, lca, lfid, _, _, lbrId, _⟩ :=
              hSectorsR (br.sectorFirst + k.toNat) hIdxLt
            have hScAddr : scPtr +
                (BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorFirst) + k) * 128#64 =
                scPtr + BitVec.ofNat 64 (128 * (br.sectorFirst + k.toNat)) := by
              rw [vkCad3d_bv64_mul_off, hIdxN]
            rw [← hScAddr] at lcb lca lfid lbrId
            have hcbZ := vkCad3d_bv32_zext64_toNat sc.cellBelow hcb32
            have hcaZ := vkCad3d_bv32_zext64_toNat sc.cellAbove hca32
            obtain ⟨hRgCb, _, _, _, _, _, _, _, _, _, _, _, lKb, _, _⟩ := hCellsR sc.cellBelow hcbLt
            obtain ⟨hRgCa, _, _, _, _, _, _, _, _, _, _, _, lKa, _, _⟩ := hCellsR sc.cellAbove hcaLt
            have hCbAddr : c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 sc.cellBelow) * 64#64 =
                c3Ptr + BitVec.ofNat 64 (64 * sc.cellBelow) := by
              rw [vkCad3d_bv64_mul_off, hcbZ]
            have hCaAddr : c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 sc.cellAbove) * 64#64 =
                c3Ptr + BitVec.ofNat 64 (64 * sc.cellAbove) := by
              rw [vkCad3d_bv64_mul_off, hcaZ]
            rw [← hCbAddr] at lKb; rw [← hCaAddr] at lKa
            have hKb32 := hRgCb.2.2.2.2.2.2.2.2.2.2.2.1
            have hKa32 := hRgCa.2.2.2.2.2.2.2.2.2.2.2.1
            have hKbZ := vkCad3d_bv32_zext64_toNat (cells[sc.cellBelow]'hcbLt).keep3d hKb32
            have hKaZ := vkCad3d_bv32_zext64_toNat (cells[sc.cellAbove]'hcaLt).keep3d hKa32
            have hFrK := (fperm% hmK : (Eq mR ⋆ _) mlK)
            apply vkCad3d_wp_load64 (loadVal_frame hFrK lscP); c0_hfast_nogrp
            apply vkCad3d_wp_load32 (loadVal_frame hFrK lcb); c0_hfast_nogrp
            apply vkCad3d_wp_load32 (loadVal_frame hFrK lKb); c0_hfast_nogrp
            apply vkCad3d_wp_load64 (loadVal_frame hFrK lscP); c0_hfast_nogrp
            apply vkCad3d_wp_load32 (loadVal_frame hFrK lca); c0_hfast_nogrp
            apply vkCad3d_wp_load32 (loadVal_frame hFrK lKa); c0_hfast_nogrp
            apply wp_join_group (ts := [i64, i64])
              (P := fun (pN, fkbN, ()) mlN =>
                let survN := atotalBranchSurviving cells sectors br.sectorFirst (k.toNat + 1)
                pN.toNat = survN.length ∧
                fkbN.toNat = (match survN[0]? with | some (_, _, kb, _) => kb | none => 0) ∧
                ∃ curN : List AtotalPinchTwinModel, curN.length = survN.length ∧
                  (∀ (q : Nat) (hq : q < curN.length),
                    let (i, sc', k0, _) := survN.getD q (0, default, 0, 0)
                    let t := curN[q]'hq
                    t.branchId = sc'.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = i ∧
                    t.faceId = sc'.faceId ∧ t.orient = (if k0 == 1 then 1 else -1)) ∧
                  (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
                   VkCad3dPinchTwinArrayAt twPtr pre ⋆
                   VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * pre.length)) curN ⋆
                   VkCad3dU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (pre.length + curN.length)))
                     (tCap - (pre.length + curN.length)) ⋆ Eq mR) mlN)
            · rintro _Jkb ⟨pN, fkbN, ⟨⟩⟩ mlN ⟨hpN, hfkbN, curN, hCurNL, hCurNPts, hmN⟩
              dsimp only [Blocks.get_here]; c0_hfast_nogrp
              apply ihK _ _ (by dsimp only; omega); dsimp only; rw [hk1]
              exact ⟨by omega, hpN, hfkbN, curN, hCurNL, hCurNPts, hmN⟩
            · intro _Jkb hJkb; c0_hfast_nogrp
              · -- `kb != ka`: emit one pinch twin slot
                have hNe : (cells[sc.cellBelow]'hcbLt).keep3d ≠
                    (cells[sc.cellAbove]'hcaLt).keep3d := fun hEq =>
                  hc (BitVec.eq_of_toNat_eq (by rw [hKbZ, hKaZ, hEq]))
                have hSurvNext := st_surv_step_ne hIdxLt hcbLt hcaLt hNe
                have hCurLtBr : cur.length < brTw.length := by
                  have hMono := atotalBranchSurviving_mono cells sectors br.sectorFirst
                    (a := k.toNat + 1) (b := br.sectorDeg) (by dsimp only [br] at hkLt ⊢; omega)
                  rw [hSurvNext, List.length_append, List.length_singleton] at hMono
                  dsimp only [brTw]; rw [atotalDecomposeBranchPinch_len]; omega
                have hDstN : (baseOut + pBv).toNat = pre.length + cur.length := by
                  rw [BitVec.toNat_add, hBoEq, hpEq, hCurL,
                    Nat.mod_eq_of_lt (by unfold vkCad3dMaxSectors at hTcMax; omega)]
                have hp1 := vkCad3d_bv64_add1_toNat (x := pBv)
                  (by unfold vkCad3dMaxSectors at hTcMax; omega)
                let kbV := (cells[sc.cellBelow]'hcbLt).keep3d
                let tw : AtotalPinchTwinModel :=
                  { branchId := sc.branchId, slotIdx := cur.length,
                    sectorIdx := br.sectorFirst + k.toNat, faceId := sc.faceId,
                    twinSlot := 0, twinSec := 0, shellPair := 0,
                    orient := if kbV == 1 then 1 else -1 }
                obtain ⟨hTrBr, hTrP, hTrIdx⟩ := st_pinch_tw_truncs hbrId32 (hpEq.trans hCurL.symm)
                  hsf32 hIdxLt hScMax
                have hW := st_pinchTwin_write (twPtr := twPtr) (dstBv := baseOut + pBv)
                  (baseOut := pre.length) (cap := tCap) tw hDstN (by omega)
                  ⟨hbrId32,
                   by dsimp only [tw]; unfold vkCad3dMaxSectors at hTcMax; omega,
                   by dsimp only [tw]; unfold atotalMaxSectors at hScMax
                      dsimp only [br] at hIdxLt ⊢; omega,
                   hfid32,
                   by dsimp only [tw]; omega, by dsimp only [tw]; omega, by dsimp only [tw]; omega,
                   by dsimp only [tw]; split <;> exact ⟨by decide, by decide⟩⟩
                  (fperm% hmK : (VkCad3dPinchTwinArrayAt _ cur ⋆
                    VkCad3dU32x8Slots _ _ ⋆ _) mlK)
                apply wp_join_group (ts := [i64]) (P := fun (fkbN, ()) ml' => mlK = ml' ∧
                  fkbN.toNat = (match (atotalBranchSurviving cells sectors br.sectorFirst
                    (k.toNat + 1))[0]? with | some (_, _, kb, _) => kb | none => 0))
                · rintro _Jfkb ⟨fkbN, ⟨⟩⟩ _ ⟨rfl, hfkbN⟩; dsimp only [Blocks.get_here]
                  c0_hfast_nogrp
                  apply vkCad3d_wp_load64 (loadVal_frame hFrK lscP); c0_hfast_nogrp
                  apply vkCad3d_wp_load64 (loadVal_frame hFrK lbrId); c0_hfast_nogrp
                  rw [hTrBr]; apply vkCad3d_wp_store32 hW.1; c0_hfast_nogrp
                  rw [hTrP]; apply vkCad3d_wp_store32 hW.2.1; c0_hfast_nogrp
                  rw [hTrIdx]; apply vkCad3d_wp_store32 hW.2.2.1; c0_hfast_nogrp
                  obtain ⟨PK2, hPK2⟩ := hW.2.2.2.2.2.2.2.2.1
                  have hFrK2 := (fperm% hPK2 : (Eq mR ⋆ _) _)
                  apply vkCad3d_wp_load64 (loadVal_frame hFrK2 lscP); c0_hfast_nogrp
                  apply vkCad3d_wp_load32 (loadVal_frame hFrK2 lfid)
                  apply vkCad3d_wp_store32 hW.2.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store32_arg hW.2.2.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store32_arg hW.2.2.2.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store32_arg hW.2.2.2.2.2.2.1; c0_hfast_nogrp
                  apply wp_join_group (ts := []) (P := fun () mEnd =>
                    (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * pre.length))
                       (cur ++ [tw]) ⋆
                     VkCad3dU32x8Slots
                       (twPtr + BitVec.ofNat 64 (32 * (pre.length + (cur.length + 1))))
                       (tCap - (pre.length + (cur.length + 1))) ⋆
                     (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
                      VkCad3dPinchTwinArrayAt twPtr pre ⋆ Eq mR)) mEnd)
                  · rintro _Jor ⟨⟩ mEnd hmEnd; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    apply hJkb
                    refine ⟨by rw [hSurvNext, List.length_append, List.length_singleton, hp1, hpEq],
                      hfkbN, cur ++ [tw], by rw [hSurvNext]; simp [hCurL],
                      by rw [hSurvNext]; exact st_pinch_snoc_pts hCurL hCurPts, ?_⟩
                    simp only [List.length_append, List.length_singleton]; fperm hmEnd
                  · intro _Jor hJor; c0_hfast_nogrp
                    · have hKb1 : kbV = 1 := by
                        have := congrArg BitVec.toNat hc; rw [hKbZ, h1N] at this; exact this
                      have hOr1 : BitVec.ofInt 32 tw.orient = (Arg.imm 1 : Arg Val i32).val := by
                        dsimp only [tw, Arg.val]
                        simp only [hKb1, beq_self_eq_true, ↓reduceIte]; rfl
                      apply vkCad3d_wp_store32_arg hW.2.2.2.2.2.2.2.1; c0_hfast_nogrp
                      have hEnd := hW.2.2.2.2.2.2.2.2.2; rw [hOr1] at hEnd
                      exact hJor _ _ (by fperm hEnd)
                    · have hKbNe1 : kbV ≠ 1 := fun h1 =>
                        hc (BitVec.eq_of_toNat_eq (by dsimp only [kbV] at h1; rw [hKbZ, h1, h1N]))
                      have hOrM1 : BitVec.ofInt 32 tw.orient =
                          BitVec.setWidth 32 ((0 : BitVec 64) - 1) := by
                        dsimp only [tw]
                        simp only [beq_eq_false_iff_ne.mpr hKbNe1, Bool.false_eq_true, ↓reduceIte]
                        decide
                      apply vkCad3d_wp_store32 hW.2.2.2.2.2.2.2.1; c0_hfast_nogrp
                      have hEnd := hW.2.2.2.2.2.2.2.2.2; rw [hOrM1] at hEnd
                      exact hJor _ _ (by fperm hEnd)
                · intro _Jfkb hJfkb; c0_hfast_nogrp
                  · have hp0 : pBv.toNat = 0 := by rw [hc]; rfl
                    apply hJfkb; refine ⟨rfl, ?_⟩
                    rw [hSurvNext]
                    cases hP : atotalBranchSurviving cells sectors br.sectorFirst k.toNat with
                    | nil => simp only [List.nil_append, List.getElem?_cons_zero]; exact hKbZ
                    | cons hd tl => rw [hP] at hpEq; simp at hpEq; omega
                  · have hpNe0 : pBv.toNat ≠ 0 :=
                      fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
                    apply hJfkb; refine ⟨rfl, ?_⟩
                    rw [hSurvNext]
                    cases hP : atotalBranchSurviving cells sectors br.sectorFirst k.toNat with
                    | nil => rw [hP] at hpEq; simp at hpEq; omega
                    | cons hd tl =>
                        rw [hP] at hfkbEq
                        simp only [List.cons_append, List.getElem?_cons_zero] at hfkbEq ⊢
                        exact hfkbEq
              · -- `kb == ka`: skip
                have hEq : (cells[sc.cellBelow]'hcbLt).keep3d =
                    (cells[sc.cellAbove]'hcaLt).keep3d := by
                  have := congrArg BitVec.toNat hc; rw [hKbZ, hKaZ] at this; exact this
                apply hJkb
                rw [st_surv_step_eq hIdxLt hcbLt hcaLt hEq]
                exact ⟨hpEq, hfkbEq, cur, hCurL, hCurPts, hmK⟩
          · -- End of Loop 3a: enter Loop 3b (pair emitted twins `pr = 0..half-1`)
            have hkEq : k.toNat = br.sectorDeg := by
              dsimp only [br] at hsd32 hkLe ⊢; rw [st_mod32_64 hsd32] at hc; omega
            rw [hkEq] at hpEq hfkbEq hCurL hCurPts
            have hEvenBr : brTw.length % 2 = 0 := by
              dsimp only [brTw]; rw [atotalDecomposeBranchPinch_len]
              exact (atotal_branch_even_parity hRing3).1
            obtain ⟨hCurBrLen, hInitPts⟩ :=
              st_pinch_loop3b_init (fkb := fkbBv.toNat) hCurL hCurPts
            have hHalfN : (pBv >>> (1 : Nat)).toNat = brTw.length / 2 := by
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpEq, ← hCurL, hCurBrLen]
            floop_inv
              (inv := fun (prBv, ()) mlP => prBv.toNat ≤ brTw.length / 2 ∧
                ∃ (curP : List AtotalPinchTwinModel) (hLenP : curP.length = brTw.length),
                  (∀ (q : Nat) (hq : q < brTw.length),
                    let t := curP[q]'(hLenP ▸ hq); let r := brTw[q]'hq
                    t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧
                    t.sectorIdx = r.sectorIdx ∧ t.faceId = r.faceId ∧
                    t.orient = r.orient ∧
                    (atotalShellPairIdx brTw.length fkbBv.toNat q < prBv.toNat → t = r)) ∧
                  (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
                   VkCad3dPinchTwinArrayAt twPtr pre ⋆
                   VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * pre.length)) curP ⋆
                   VkCad3dU32x8Slots
                     (twPtr + BitVec.ofNat 64 (32 * (pre.length + brTw.length)))
                     (tCap - (pre.length + brTw.length)) ⋆ Eq mR) mlP)
              (μ := fun (prBv, ()) => brTw.length / 2 - prBv.toNat)
            · fjump
              exact ⟨Nat.zero_le _, cur, hCurBrLen, hInitPts, by rw [← hCurBrLen]; exact hmK⟩
            · rename_i mlP ihP hPrLe curP hLenP hPtsP hmP; c0_hfast_nogrp
              · have hPrLt : prBv.toNat < brTw.length / 2 := by
                  rw [show (pBv >>> 1) = (pBv >>> (1 : Nat)) from rfl, hHalfN] at hc; omega
                have hPr1 := vkCad3d_bv64_add1_toNat (x := prBv)
                  (by unfold vkCad3dMaxSectors at hTcMax; have := hPreNextLe; omega)
                have hBrMax' : brTw.length ≤ atotalMaxSectors := by
                  dsimp only [brTw]; rw [atotalDecomposeBranchPinch_len]
                  have h1 := atotalBranchSurviving_le cells sectors br.sectorFirst br.sectorDeg
                  have h2 := hBr3.2.2.2.1; dsimp only [br] at h1 h2 ⊢; omega
                apply wp_join_group (ts := [i64, i64])
                  (P := fun (aBv, bBv, ()) ml' => mlP = ml' ∧
                    aBv.toNat = (if fkbBv.toNat = 0 then prBv.toNat * 2
                                 else prBv.toNat * 2 + 1) ∧
                    bBv.toNat = (if fkbBv.toNat = 0 then prBv.toNat * 2 + 1
                                 else if prBv.toNat * 2 + 2 = brTw.length then 0
                                 else prBv.toNat * 2 + 2))
                · rintro _Jab ⟨aBv, bBv, ⟨⟩⟩ _ ⟨rfl, haEq, hbEq⟩
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  obtain ⟨secA, secB, lSecA, lSecB, sa4, sa5, sa6, sb4, sb5, sb6,
                    cur2, hLen2, hPts2, hm2⟩ :=
                    st_pinch_pair_step_mem hScMax hBr3.2.2.2.1 hLenP hEvenBr hPrLt
                      hfkbEq hBoEq (by unfold vkCad3dMaxSectors at hTcMax; omega)
                      haEq hbEq hPtsP
                      (fperm% hmP : (VkCad3dPinchTwinArrayAt _ curP ⋆ _) mlP)
                  apply vkCad3d_wp_load32 lSecA; c0_hfast_nogrp
                  apply vkCad3d_wp_load32 lSecB; c0_hfast_nogrp
                  apply vkCad3d_wp_store32 sa4; c0_hfast_nogrp
                  apply vkCad3d_wp_store32 sa5; c0_hfast_nogrp
                  apply vkCad3d_wp_store32 sa6; c0_hfast_nogrp
                  apply vkCad3d_wp_store32 sb4; c0_hfast_nogrp
                  apply vkCad3d_wp_store32 sb5; c0_hfast_nogrp
                  apply vkCad3d_wp_store32 sb6; c0_hfast_nogrp
                  apply ihP _ _ (by dsimp only; omega); dsimp only; rw [hPr1]
                  exact ⟨by omega, cur2, hLen2, hPts2, by fperm hm2⟩
                · intro _Jab hJab
                  obtain ⟨hPa0N, hPa1N, hPb1N⟩ := st_pinch_pair_idx_bv hPrLt hBrMax'
                  c0_hfast_nogrp
                  · have hFkNe0 : fkbBv.toNat ≠ 0 := fun h0 =>
                      hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
                    apply wp_join_group (ts := [i64]) (P := fun (bBv, ()) ml' => mlP = ml' ∧
                      bBv.toNat = (if prBv.toNat * 2 + 2 = brTw.length then 0
                                   else prBv.toNat * 2 + 2))
                    · rintro _Jpb ⟨bBv, ⟨⟩⟩ _ ⟨rfl, hBb⟩
                      dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      exact hJab _ _ ⟨rfl,
                        by simp only [hFkNe0, ↓reduceIte]; exact hPa1N,
                        by simp only [hFkNe0, ↓reduceIte]; exact hBb⟩
                    · intro _Jpb hJpb; c0_hfast_nogrp
                      · have hWrap : prBv.toNat * 2 + 2 = brTw.length := by
                          have := congrArg BitVec.toNat hc
                          rw [show prBv * 2 + 1 + 1 = prBv * 2#64 + 1#64 + 1#64 from rfl,
                            hPb1N, hpEq, ← hCurL, hCurBrLen] at this; exact this
                        exact hJpb _ _ ⟨rfl, by simp only [hWrap, ↓reduceIte]; rfl⟩
                      · have hNWrap : prBv.toNat * 2 + 2 ≠ brTw.length := fun hEq =>
                          hc (BitVec.eq_of_toNat_eq (by
                            rw [show prBv * 2 + 1 + 1 = prBv * 2#64 + 1#64 + 1#64 from rfl,
                              hPb1N, hpEq, ← hCurL, hCurBrLen]; exact hEq))
                        exact hJpb _ _ ⟨rfl, by simp only [hNWrap, ↓reduceIte]; exact hPb1N⟩
                  · have hFk0 : fkbBv.toNat = 0 := by rw [hc]; rfl
                    exact hJab _ _ ⟨rfl,
                      by simp only [hFk0, ↓reduceIte]; exact hPa0N,
                      by simp only [hFk0, ↓reduceIte]; exact hPa1N⟩
              · -- End of Loop 3b: `curP = brTw`, append to `pre` & step Loop 3
                have hPrEq : prBv.toNat = brTw.length / 2 := by
                  rw [show (pBv >>> 1) = (pBv >>> (1 : Nat)) from rfl, hHalfN] at hc; omega
                have hCurPEq : curP = brTw := by
                  apply List.ext_getElem hLenP; intro q hq1 hq2
                  exact (hPtsP q hq2).2.2.2.2.2 (by
                    rw [hPrEq]; exact atotalShellPairIdx_lt_half hEvenBr hq2)
                rw [hCurPEq] at hmP
                have hJoin := vkCad3d_gen_arr_append (base := twPtr)
                  (A := VkCad3dPinchTwinAt) (F := VkCad3dPinchTwinArrayAt) (s := 32)
                  (fun _ => rfl) (fun _ _ _ => rfl) pre brTw
                have hBoNext : (baseOut + pBv).toNat = pre.length + brTw.length := by
                  have hSumLe : pre.length + brTw.length ≤ twins.length := hPreNextLe
                  dsimp only [pre, brTw] at hSumLe
                  rw [BitVec.toNat_add, hBoEq, hpEq, ← hCurL, hCurBrLen,
                    Nat.mod_eq_of_lt (by unfold vkCad3dMaxSectors at hTcMax; omega)]
                apply ih3 _ _ (by dsimp only; omega); dsimp only
                rw [hb3_1, hPreStep, List.length_append]
                refine ⟨by omega, hBoNext, hPreNextLe, ?_⟩
                rw [hJoin]; fperm hmP
      · -- End of Loop 3: store `rout->n_twins = base_out` & return `1`!
        have hb3Eq : b3.toNat = branches.length := by rw [Nat.mod_eq_of_lt hBr64] at hc; omega
        rw [hb3Eq, List.take_length] at hBoEq hm3
        have hBoFin : baseOut = BitVec.ofNat 64 twins.length := BitVec.eq_of_toNat_eq
          (by rw [hBoEq, vkCad3d_bv64_ofNat_toNat (by unfold vkCad3dMaxSectors at hTcMax; omega)])
        obtain ⟨stTw, hmFin⟩ := st_regOutHdr_store_nTw (newNTw := twins.length)
          (by unfold vkCad3dMaxSectors at hTcMax; omega)
          (fperm% hm3 : (VkCad3dRegOutHdrAt routPtr _ _ _ _ _ _ _ _ ⋆ _) ml3)
        rw [hBoFin]; apply vkCad3d_wp_store64 stTw; c0_hfast_nogrp
        have hFinR := vkCad3d_sep_eq_weaken (fperm% hmFin :
          ((VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap twins.length nKill pad ⋆
            VkCad3dPinchTwinArrayAt twPtr twins ⋆ VkCad3dU32x8Slots
              (twPtr + BitVec.ofNat 64 (32 * twins.length)) (tCap - twins.length)) ⋆ Eq mR) _) hRm
        exact hHold.val 1#64 _ (Or.inl rfl)
          ⟨fun _ => ⟨hNcPos, hNcMax, hBrWf, hRingsWf, hVtOk, hTcMax, hTwFit⟩, fun _ => rfl⟩
          (fun _ => by fperm hFinR) (fun h => absurd rfl h)

#assert_std3 vkCad3d_verify_pinch_and_stars_wp

end LeanQbe.T.Examples.BRep.Proofs
