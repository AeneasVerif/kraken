/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExport
public import LeanQbe.T.Examples.BRep.Spec.StepExport
public import LeanQbe.T.Examples.BRep.Proofs.StepExportMath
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
# FrameCalc V2.8 WP Proofs — Topology & Closed-Loop Validators (`StepExportValidateWp.lean`)

Verifies functions `13`–`15` of `BRep/Src/StepExport.lean` (`<= std3`, `0 sorry`, `#assert_std3`,
FrameCalc V2.8 — zero `bv_omega`, zero `sep_ac`):
* `brep_step_validate_verts_edges_wp` (`13`)
* `brep_step_validate_topo_wp` (`14`)
* `brep_step_validate_loops_wp` (`15`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExport
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem bv64_ne_zero_pos {x : Nat} (hx : x < 2 ^ 64)
    (hne : BitVec.ofNat 64 x ≠ 0#64) : 0 < x :=
  Classical.byContradiction fun h0 => by
    apply hne; apply BitVec.eq_of_toNat_eq
    rw [bv64_ofNat_toNat_st hx]; change x = 0; omega

private theorem bv64_not_gt_maxCount {x : Nat} (hx : x < 2 ^ 64)
    (hng : ¬ (0x0FFFFFFF : BitVec 64).toNat < x % 2 ^ 64) :
    x ≤ stepMaxCount := by
  rw [Nat.mod_eq_of_lt hx] at hng
  have hm : (0x0FFFFFFF : BitVec 64).toNat = stepMaxCount := rfl
  omega

/-- 13. `brep_step_validate_verts_edges_wp`. -/
public theorem brep_step_validate_verts_edges_wp (Γ : Env) :
    ∀ xs m Q X, brepStepValidateVertsEdgesSpec xs m Q X →
      Func.wp Γ brep_step_validate_verts_edges.body xs m Q X := by
  dsimp [brep_step_validate_verts_edges]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hm, hQ⟩
  have hSc := stepSceneAt_in_frame hm
  rcases hSc with ⟨hNs64, _hFl64, vPtr, ePtr, _hPtr, _lPtr, _fPtr,
    lVp, lNv, lEp, lNe, _lHp, lNh, _lLp, lNl, _lFp, lNf, lNs, _lFl,
    ⟨hVl, hVa⟩, ⟨hEl, hEa⟩, ⟨hHl, _hHa⟩, ⟨hLl, _hLa⟩, ⟨hFl, _hFa⟩⟩
  unfold Func.wp brep_step_validate_verts_edges_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNv; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNe; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNh; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNl; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNf; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNs
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first
      | exact Or.inr rfl
      | (intro h; exact absurd h (by decide))
      | (intro _ hV
         rcases hV.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
         have hm : (0x0FFFFFFF : BitVec 64).toNat = stepMaxCount := rfl
         first
         | omega
         | (have hc : BitVec.ofNat 64 sc.verts.length = 0 := by assumption
            have h1 := congrArg BitVec.toNat hc
            rw [bv64_ofNat_toNat_st (by omega)] at h1; change sc.verts.length = 0 at h1; omega)
         | (have hc : BitVec.ofNat 64 sc.edges.length = 0 := by assumption
            have h1 := congrArg BitVec.toNat hc
            rw [bv64_ofNat_toNat_st (by omega)] at h1; change sc.edges.length = 0 at h1; omega)
         | (have hc : BitVec.ofNat 64 sc.hes.length = 0 := by assumption
            have h1 := congrArg BitVec.toNat hc
            rw [bv64_ofNat_toNat_st (by omega)] at h1; change sc.hes.length = 0 at h1; omega)
         | (have hc : BitVec.ofNat 64 sc.loops.length = 0 := by assumption
            have h1 := congrArg BitVec.toNat hc
            rw [bv64_ofNat_toNat_st (by omega)] at h1; change sc.loops.length = 0 at h1; omega)
         | (have hc : BitVec.ofNat 64 sc.faces.length = 0 := by assumption
            have h1 := congrArg BitVec.toNat hc
            rw [bv64_ofNat_toNat_st (by omega)] at h1; change sc.faces.length = 0 at h1; omega)
         | (have hc : BitVec.ofNat 64 sc.nSheets = 0 := by assumption
            have h1 := congrArg BitVec.toNat hc
            rw [bv64_ofNat_toNat_st hNs64] at h1; change sc.nSheets = 0 at h1; omega)))
    · ftactic =>
        have hCnts : StepCountsValid sc :=
          ⟨bv64_ne_zero_pos (by omega) (by assumption),
           bv64_not_gt_maxCount (by omega) (by assumption),
           bv64_ne_zero_pos (by omega) (by assumption),
           bv64_not_gt_maxCount (by omega) (by assumption),
           bv64_ne_zero_pos (by omega) (by assumption),
           bv64_not_gt_maxCount (by omega) (by assumption),
           bv64_ne_zero_pos (by omega) (by assumption),
           bv64_not_gt_maxCount (by omega) (by assumption),
           bv64_ne_zero_pos (by omega) (by assumption),
           bv64_not_gt_maxCount (by omega) (by assumption),
           bv64_ne_zero_pos hNs64 (by assumption),
           bv64_not_gt_maxCount hNs64 (by assumption)⟩
        apply wp_load64_st lVp
        sym =>
          fsteps_nogrp
          ftactic =>
            floop_inv
              (inv := fun (i, ()) ml =>
                ml = m ∧ i.toNat ≤ sc.verts.length ∧
                ∀ (k : Nat), k < i.toNat → ∀ (hk : k < sc.verts.length),
                  (sc.verts[k]'hk).geomVertId = k)
              (μ := fun (i, ()) => sc.verts.length - i.toNat)
            · fjump
              exact ⟨rfl, Nat.zero_le _, fun k hk _ => by
                have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
            · rename_i ih hiLe hPrevV
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < sc.verts.length := by omega
                    have hV := hVa i.toNat hiLt
                    rw [← bv64_mul_eq_st vPtr i 32] at hV
                    rcases hV with ⟨hGid64, _, _, _, lGid, _, _, _⟩
                    apply wp_load64_st lGid
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
                      · ftactic =>
                          intro _ hV
                          have hEq := hV.2.1 i.toNat hiLt
                          have hc : ¬ BitVec.ofNat 64 (sc.verts[i.toNat]'hiLt).geomVertId = i := by
                            assumption
                          apply hc; apply BitVec.eq_of_toNat_eq
                          rw [bv64_ofNat_toNat_st hGid64, hEq]
                      · ftactic =>
                          have hi1 : (i + 1).toNat = i.toNat + 1 :=
                            bv64_add_toNat_st (by change i.toNat + 1 < 2 ^ 64; omega)
                          change sc.verts.length - (i + 1).toNat <
                            sc.verts.length - i.toNat; omega
                      · ftactic =>
                          have hGidEq : (sc.verts[i.toNat]'hiLt).geomVertId = i.toNat := by
                            have hc : BitVec.ofNat 64 (sc.verts[i.toNat]'hiLt).geomVertId = i := by
                              assumption
                            have h1 := congrArg BitVec.toNat hc
                            rwa [bv64_ofNat_toNat_st hGid64] at h1
                          have hi1 : (i + 1).toNat = i.toNat + 1 :=
                            bv64_add_toNat_st (by change i.toNat + 1 < 2 ^ 64; omega)
                          refine ⟨rfl, by change (i + 1).toNat ≤ _; omega, fun k hk hkL => ?_⟩
                          change k < (i + 1).toNat at hk
                          by_cases hEq : k = i.toNat
                          · subst hEq; exact hGidEq
                          · exact hPrevV k (by omega) hkL
                · ftactic =>
                    have hEndV : i.toNat = sc.verts.length := by omega
                    have hAllV : ∀ (k : Nat) (hk : k < sc.verts.length),
                        (sc.verts[k]'hk).geomVertId = k := fun k hk => hPrevV k (by omega) hk
                    apply wp_load64_st lEp
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        floop_inv
                          (inv := fun (e, ()) ml =>
                            ml = m ∧ e.toNat ≤ sc.edges.length ∧
                            ∀ (k : Nat), k < e.toNat → ∀ (hk : k < sc.edges.length),
                              let ed := sc.edges[k]'hk
                              ed.geomEdgeId = k ∧ ed.vStart < sc.verts.length ∧
                              ed.vEnd < sc.verts.length ∧ ed.vStart ≠ ed.vEnd ∧ 0 < ed.lenUm)
                          (μ := fun (e, ()) => sc.edges.length - e.toNat)
                        · fjump
                          exact ⟨rfl, Nat.zero_le _, fun k hk _ => by
                            have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
                        · rename_i ihE heLe hPrevE
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have heLt : e.toNat < sc.edges.length := by omega
                                have hE := hEa e.toNat heLt
                                rw [← bv64_mul_eq_st ePtr e 64] at hE
                                rcases hE with ⟨hEid64, hVs32, hVe32, _, _, _, hLen64, _, _,
                                  lEid, lVs, lVe, _, _, _, lLen, _, _⟩
                                apply wp_load64_st lEid; sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_st lVs; sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_st lVe; sym => fsteps_nogrp; ftactic =>
                                apply wp_load64_st lLen
                                sym =>
                                  fsteps_nogrp
                                  all_goals try (ftactic =>
                                    first
                                    | exact Or.inr rfl
                                    | (intro h; exact absurd h (by decide))
                                    | (intro _ hV
                                       have hEv := hV.2.2 e.toNat heLt
                                       dsimp only at hEv
                                       first
                                       | omega
                                       | (have hc : ¬ BitVec.ofNat 64
                                              (sc.edges[e.toNat]'heLt).geomEdgeId = e := by
                                            assumption
                                          apply hc; apply BitVec.eq_of_toNat_eq
                                          rw [bv64_ofNat_toNat_st hEid64, hEv.1])
                                       | (have hc : BitVec.setWidth 64 (BitVec.ofNat 32
                                              (sc.edges[e.toNat]'heLt).vStart) =
                                              BitVec.setWidth 64 (BitVec.ofNat 32
                                              (sc.edges[e.toNat]'heLt).vEnd) := by assumption
                                          have h1 := congrArg BitVec.toNat hc
                                          rw [bv32_zext64_toNat_st _ hVs32,
                                            bv32_zext64_toNat_st _ hVe32] at h1
                                          exact hEv.2.2.2.1 h1)
                                       | (have hc : BitVec.ofNat 64
                                              (sc.edges[e.toNat]'heLt).lenUm = 0 := by assumption
                                          have h1 := congrArg BitVec.toNat hc
                                          rw [bv64_ofNat_toNat_st hLen64] at h1
                                          change (sc.edges[e.toNat]'heLt).lenUm = 0 at h1; omega)))
                                  · ftactic =>
                                      have he1 : (e + 1).toNat = e.toNat + 1 :=
                                        bv64_add_toNat_st (by change e.toNat + 1 < 2 ^ 64; omega)
                                      change sc.edges.length - (e + 1).toNat <
                                        sc.edges.length - e.toNat; omega
                                  · ftactic =>
                                      have hEidEq :
                                          (sc.edges[e.toNat]'heLt).geomEdgeId = e.toNat := by
                                        have hc : BitVec.ofNat 64
                                            (sc.edges[e.toNat]'heLt).geomEdgeId = e := by assumption
                                        have h1 := congrArg BitVec.toNat hc
                                        rwa [bv64_ofNat_toNat_st hEid64] at h1
                                      have hVsLt :
                                          (sc.edges[e.toNat]'heLt).vStart < sc.verts.length := by
                                        omega
                                      have hVeLt :
                                          (sc.edges[e.toNat]'heLt).vEnd < sc.verts.length := by
                                        omega
                                      have hNeV : (sc.edges[e.toNat]'heLt).vStart ≠
                                          (sc.edges[e.toNat]'heLt).vEnd := by
                                        have hc : ¬ BitVec.setWidth 64 (BitVec.ofNat 32
                                            (sc.edges[e.toNat]'heLt).vStart) =
                                            BitVec.setWidth 64 (BitVec.ofNat 32
                                            (sc.edges[e.toNat]'heLt).vEnd) := by assumption
                                        intro hEq; apply hc; rw [hEq]
                                      have hLenPos : 0 < (sc.edges[e.toNat]'heLt).lenUm :=
                                        bv64_ne_zero_pos hLen64 (by assumption)
                                      have he1 : (e + 1).toNat = e.toNat + 1 :=
                                        bv64_add_toNat_st (by change e.toNat + 1 < 2 ^ 64; omega)
                                      refine ⟨rfl, by change (e + 1).toNat ≤ _; omega,
                                        fun k hk hkL => ?_⟩
                                      change k < (e + 1).toNat at hk
                                      by_cases hEq : k = e.toNat
                                      · subst hEq
                                        exact ⟨hEidEq, hVsLt, hVeLt, hNeV, hLenPos⟩
                                      · exact hPrevE k (by omega) hkL
                            · ftactic => exact Or.inl rfl
                            · ftactic =>
                                intro _
                                have hEndE : e.toNat = sc.edges.length := by omega
                                exact ⟨hCnts, hAllV, fun k hk => hPrevE k (by omega) hk⟩
                            · ftactic => intro h; exact absurd h (by decide)

#assert_std3 brep_step_validate_verts_edges_wp

/-- 14. `brep_step_validate_topo_wp`. -/
public theorem brep_step_validate_topo_wp (Γ : Env) :
    ∀ xs m Q X, brepStepValidateTopoSpec xs m Q X →
      Func.wp Γ brep_step_validate_topo.body xs m Q X := by
  dsimp [brep_step_validate_topo]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hVE, hm, hQ⟩
  have hSc := stepSceneAt_in_frame hm
  rcases hSc with ⟨hNs64, _hFl64, _vPtr, _ePtr, hPtr, lPtr, fPtr,
    _lVp, _lNv, _lEp, lNe, lHp, lNh, lLp, lNl, lFp, lNf, lNs, _lFl,
    _, ⟨hEl, _⟩, ⟨hHl, hHa⟩, ⟨hLl, hLa⟩, ⟨hFl, hFa⟩⟩
  unfold Func.wp brep_step_validate_topo_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNe; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNh; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNl; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNf; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNs; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lHp
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (h, ()) ml =>
          ml = m ∧ h.toNat ≤ sc.hes.length ∧
          ∀ (k : Nat), k < h.toNat → ∀ (hk : k < sc.hes.length),
            let he := sc.hes[k]'hk
            he.geomEdgeId < sc.edges.length ∧ he.sense ≤ 1 ∧ he.loopId < sc.loops.length)
        (μ := fun (h, ()) => sc.hes.length - h.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun k hk _ => by
          have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
      · rename_i ihH hhLe hPrevH
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hhLt : h.toNat < sc.hes.length := by omega
              have hH := hHa h.toNat hhLt
              rw [← bv64_mul_eq_st hPtr h 16] at hH
              rcases hH with ⟨hGe32, hSn32, hLp32, lGe, lSn, lLp'⟩
              apply wp_load32_st lGe; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_st lSn; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_st lLp'
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first
                  | exact Or.inr rfl
                  | (intro hc; exact absurd hc (by decide))
                  | (intro _ hT
                     have hHv := hT.2.1 h.toNat hhLt
                     dsimp only at hHv
                     have h1 : (1 : BitVec 64).toNat = 1 := rfl
                     omega))
                · ftactic =>
                    have hh1 : (h + 1).toNat = h.toNat + 1 :=
                      bv64_add_toNat_st (by change h.toNat + 1 < 2 ^ 64; omega)
                    change sc.hes.length - (h + 1).toNat < sc.hes.length - h.toNat; omega
                · ftactic =>
                    have h1 : (1 : BitVec 64).toNat = 1 := rfl
                    have hGeLt : (sc.hes[h.toNat]'hhLt).geomEdgeId < sc.edges.length := by omega
                    have hSnLe : (sc.hes[h.toNat]'hhLt).sense ≤ 1 := by omega
                    have hLpLt : (sc.hes[h.toNat]'hhLt).loopId < sc.loops.length := by omega
                    have hh1 : (h + 1).toNat = h.toNat + 1 :=
                      bv64_add_toNat_st (by change h.toNat + 1 < 2 ^ 64; omega)
                    refine ⟨rfl, by change (h + 1).toNat ≤ _; omega, fun k hk hkL => ?_⟩
                    change k < (h + 1).toNat at hk
                    by_cases hEq : k = h.toNat
                    · subst hEq; exact ⟨hGeLt, hSnLe, hLpLt⟩
                    · exact hPrevH k (by omega) hkL
          · ftactic =>
              have hEndH : h.toNat = sc.hes.length := by omega
              have hAllH : ∀ (k : Nat) (hk : k < sc.hes.length),
                  let he := sc.hes[k]'hk
                  he.geomEdgeId < sc.edges.length ∧ he.sense ≤ 1 ∧
                  he.loopId < sc.loops.length := fun k hk => hPrevH k (by omega) hk
              apply wp_load64_st lLp
              sym =>
                fsteps_nogrp
                ftactic =>
                  floop_inv
                    (inv := fun (l, ()) ml =>
                      ml = m ∧ l.toNat ≤ sc.loops.length ∧
                      ∀ (k : Nat), k < l.toNat → ∀ (hk : k < sc.loops.length),
                        let lp := sc.loops[k]'hk
                        2 ≤ lp.heCnt ∧ lp.heStart + lp.heCnt ≤ sc.hes.length ∧
                        lp.isOuter ≤ 1 ∧ lp.faceId < sc.faces.length)
                    (μ := fun (l, ()) => sc.loops.length - l.toNat)
                  · fjump
                    exact ⟨rfl, Nat.zero_le _, fun k hk _ => by
                      have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
                  · rename_i ihL hlLe hPrevL
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hlLt : l.toNat < sc.loops.length := by omega
                          have hL := hLa l.toNat hlLt
                          rw [← bv64_mul_eq_st lPtr l 16] at hL
                          rcases hL with ⟨hHs32, hHc32, hIo32, hFi32, lHs, lHc, lIo, lFi⟩
                          apply wp_load32_st lHs; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_st lHc; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_st lIo; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_st lFi
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first
                              | exact Or.inr rfl
                              | (intro hc; exact absurd hc (by decide))
                              | (intro _ hT
                                 have hLv := hT.2.2.1 l.toNat hlLt
                                 dsimp only at hLv
                                 have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                 have h2 : (2 : BitVec 64).toNat = 2 := rfl
                                 omega))
                            · ftactic =>
                                have hl1 : (l + 1).toNat = l.toNat + 1 :=
                                  bv64_add_toNat_st (by change l.toNat + 1 < 2 ^ 64; omega)
                                change sc.loops.length - (l + 1).toNat <
                                  sc.loops.length - l.toNat; omega
                            · ftactic =>
                                have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                have h2 : (2 : BitVec 64).toNat = 2 := rfl
                                have hHcGe : 2 ≤ (sc.loops[l.toNat]'hlLt).heCnt := by omega
                                have hSumLe : (sc.loops[l.toNat]'hlLt).heStart +
                                    (sc.loops[l.toNat]'hlLt).heCnt ≤ sc.hes.length := by omega
                                have hIoLe : (sc.loops[l.toNat]'hlLt).isOuter ≤ 1 := by omega
                                have hFiLt : (sc.loops[l.toNat]'hlLt).faceId < sc.faces.length := by
                                  omega
                                have hl1 : (l + 1).toNat = l.toNat + 1 :=
                                  bv64_add_toNat_st (by change l.toNat + 1 < 2 ^ 64; omega)
                                refine ⟨rfl, by change (l + 1).toNat ≤ _; omega,
                                  fun k hk hkL => ?_⟩
                                change k < (l + 1).toNat at hk
                                by_cases hEq : k = l.toNat
                                · subst hEq; exact ⟨hHcGe, hSumLe, hIoLe, hFiLt⟩
                                · exact hPrevL k (by omega) hkL
                      · ftactic =>
                          have hEndL : l.toNat = sc.loops.length := by omega
                          have hAllL : ∀ (k : Nat) (hk : k < sc.loops.length),
                              let lp := sc.loops[k]'hk
                              2 ≤ lp.heCnt ∧ lp.heStart + lp.heCnt ≤ sc.hes.length ∧
                              lp.isOuter ≤ 1 ∧ lp.faceId < sc.faces.length :=
                            fun k hk => hPrevL k (by omega) hk
                          apply wp_load64_st lFp
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              floop_inv
                                (inv := fun (f, ()) ml =>
                                  ml = m ∧ f.toNat ≤ sc.faces.length ∧
                                  ∀ (k : Nat), k < f.toNat → ∀ (hk : k < sc.faces.length),
                                    let fc := sc.faces[k]'hk
                                    fc.faceId = k ∧ fc.sheetId < sc.nSheets ∧ fc.orient ≤ 1 ∧
                                    1 ≤ fc.loopCnt ∧ fc.loopStart + fc.loopCnt ≤ sc.loops.length)
                                (μ := fun (f, ()) => sc.faces.length - f.toNat)
                              · fjump
                                exact ⟨rfl, Nat.zero_le _, fun k hk _ => by
                                  have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
                              · rename_i ihF hfLe hPrevF
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hfLt : f.toNat < sc.faces.length := by omega
                                      have hF := hFa f.toNat hfLt
                                      rw [← bv64_mul_eq_st fPtr f 128] at hF
                                      rcases hF with ⟨hFid32, hSid32, _, hOri32, hLs32, hLc32,
                                        _, _, _, _, _, _, _, _, _, _, _,
                                        lFid, lSid, _, lOri, lLs, lLc,
                                        _, _, _, _, _, _, _, _, _, _, _⟩
                                      apply wp_load32_st lFid; sym => fsteps_nogrp; ftactic =>
                                      apply wp_load32_st lSid; sym => fsteps_nogrp; ftactic =>
                                      apply wp_load32_st lOri; sym => fsteps_nogrp; ftactic =>
                                      apply wp_load32_st lLs; sym => fsteps_nogrp; ftactic =>
                                      apply wp_load32_st lLc
                                      sym =>
                                        fsteps_nogrp
                                        all_goals try (ftactic =>
                                          first
                                          | exact Or.inr rfl
                                          | (intro hc; exact absurd hc (by decide))
                                          | (intro _ hT
                                             have hFv := hT.2.2.2 f.toNat hfLt
                                             dsimp only at hFv
                                             have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                             first
                                             | omega
                                             | (have hc : ¬ BitVec.setWidth 64 (BitVec.ofNat 32
                                                    (sc.faces[f.toNat]'hfLt).faceId) = f := by
                                                  assumption
                                                apply hc; apply BitVec.eq_of_toNat_eq
                                                rw [bv32_zext64_toNat_st _ hFid32, hFv.1])
                                             | (have hc : BitVec.setWidth 64 (BitVec.ofNat 32
                                                    (sc.faces[f.toNat]'hfLt).loopCnt) = 0 := by
                                                  assumption
                                                have h1 := congrArg BitVec.toNat hc
                                                rw [bv32_zext64_toNat_st _ hLc32] at h1
                                                change (sc.faces[f.toNat]'hfLt).loopCnt = 0 at h1
                                                omega)))
                                        · ftactic =>
                                            have hf1 : (f + 1).toNat = f.toNat + 1 :=
                                              bv64_add_toNat_st
                                                (by change f.toNat + 1 < 2 ^ 64; omega)
                                            change sc.faces.length - (f + 1).toNat <
                                              sc.faces.length - f.toNat; omega
                                        · ftactic =>
                                            have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                            have hFidEq : (sc.faces[f.toNat]'hfLt).faceId =
                                                f.toNat := by
                                              have hc : BitVec.setWidth 64 (BitVec.ofNat 32
                                                  (sc.faces[f.toNat]'hfLt).faceId) = f := by
                                                assumption
                                              have h1 := congrArg BitVec.toNat hc
                                              rwa [bv32_zext64_toNat_st _ hFid32] at h1
                                            have hSidLt : (sc.faces[f.toNat]'hfLt).sheetId <
                                                sc.nSheets := by omega
                                            have hOriLe : (sc.faces[f.toNat]'hfLt).orient ≤ 1 := by
                                              omega
                                            have hLcPos : 1 ≤ (sc.faces[f.toNat]'hfLt).loopCnt :=
                                              Classical.byContradiction fun h0 => by
                                                have hc : ¬ BitVec.setWidth 64 (BitVec.ofNat 32
                                                    (sc.faces[f.toNat]'hfLt).loopCnt) = 0#64 := by
                                                  assumption
                                                apply hc; apply BitVec.eq_of_toNat_eq
                                                rw [bv32_zext64_toNat_st _ hLc32]
                                                change (sc.faces[f.toNat]'hfLt).loopCnt = 0; omega
                                            have hLSum : (sc.faces[f.toNat]'hfLt).loopStart +
                                                (sc.faces[f.toNat]'hfLt).loopCnt ≤
                                                sc.loops.length := by omega
                                            have hf1 : (f + 1).toNat = f.toNat + 1 :=
                                              bv64_add_toNat_st
                                                (by change f.toNat + 1 < 2 ^ 64; omega)
                                            refine ⟨rfl, by change (f + 1).toNat ≤ _; omega,
                                              fun k hk hkL => ?_⟩
                                            change k < (f + 1).toNat at hk
                                            by_cases hEq : k = f.toNat
                                            · subst hEq
                                              exact ⟨hFidEq, hSidLt, hOriLe, hLcPos, hLSum⟩
                                            · exact hPrevF k (by omega) hkL
                                  · ftactic => exact Or.inl rfl
                                  · ftactic =>
                                      intro _
                                      have hEndF : f.toNat = sc.faces.length := by omega
                                      exact ⟨hVE, hAllH, hAllL, fun k hk => hPrevF k (by omega) hk⟩
                                  · ftactic => intro h; exact absurd h (by decide)

#assert_std3 brep_step_validate_topo_wp

/-- 15. `brep_step_validate_loops_wp`. -/
public theorem brep_step_validate_loops_wp (Γ : Env) :
    ∀ xs m Q X, brepStepValidateLoopsSpec xs m Q X →
      Func.wp Γ brep_step_validate_loops.body xs m Q X := by
  dsimp [brep_step_validate_loops]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨sc, R, hTopo, hm, hQ⟩
  have hSc := stepSceneAt_in_frame hm
  rcases hSc with ⟨_, _, _, ePtr, hPtr, lPtr, _,
    _, _, lEp, _, lHp, _, lLp, lNl, _, _, _, _,
    _, ⟨_, hEa⟩, ⟨_, hHa⟩, ⟨hLl, hLa⟩, _⟩
  unfold Func.wp brep_step_validate_loops_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lEp; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lHp; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lLp; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_st lNl
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (l, ()) ml =>
          ml = m ∧ l.toNat ≤ sc.loops.length ∧
          ∀ (j : Nat), j < l.toNat → ∀ (hj : j < sc.loops.length),
            let lp := sc.loops[j]'hj
            ∀ (k : Nat), k < lp.heCnt →
              stepHeEndVert sc (lp.heStart + k) =
                stepHeStartVert sc (lp.heStart + (if k + 1 = lp.heCnt then 0 else k + 1)))
        (μ := fun (l, ()) => sc.loops.length - l.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun j hj _ => by
          have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
      · rename_i ihL hlLe hPrevL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlLt : l.toNat < sc.loops.length := by omega
              have hLpTopo := hTopo.2.2.1 l.toNat hlLt
              dsimp only at hLpTopo
              have hL := hLa l.toNat hlLt
              rw [← bv64_mul_eq_st lPtr l 16] at hL
              rcases hL with ⟨hHs32, hHc32, _, _, lHs, lHc, _, _⟩
              have hHsNat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (sc.loops[l.toNat]'hlLt).heStart)).toNat =
                  (sc.loops[l.toNat]'hlLt).heStart := bv32_zext64_toNat_st _ hHs32
              have hHcNat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (sc.loops[l.toNat]'hlLt).heCnt)).toNat =
                  (sc.loops[l.toNat]'hlLt).heCnt := bv32_zext64_toNat_st _ hHc32
              apply wp_load32_st lHs; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_st lHc
              sym =>
                fsteps_nogrp
                ftactic =>
                  floop_inv
                    (inv := fun (k, ()) ml2 =>
                      ml2 = m ∧ k.toNat ≤ (sc.loops[l.toNat]'hlLt).heCnt ∧
                      ∀ (j : Nat), j < k.toNat →
                        stepHeEndVert sc ((sc.loops[l.toNat]'hlLt).heStart + j) =
                          stepHeStartVert sc ((sc.loops[l.toNat]'hlLt).heStart +
                            (if j + 1 = (sc.loops[l.toNat]'hlLt).heCnt then 0 else j + 1)))
                    (μ := fun (k, ()) => (sc.loops[l.toNat]'hlLt).heCnt - k.toNat)
                  · fjump
                    exact ⟨rfl, Nat.zero_le _, fun j hj => by
                      have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
                  · rename_i ihK hkLe hPrevK
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt : k.toNat < (sc.loops[l.toNat]'hlLt).heCnt := by omega
                          have hH0Nat : (BitVec.setWidth 64
                              (BitVec.ofNat 32 (sc.loops[l.toNat]'hlLt).heStart) + k).toNat =
                              (sc.loops[l.toNat]'hlLt).heStart + k.toNat := by
                            rw [bv64_add_toNat_st (by rw [hHsNat]; omega), hHsNat]
                          have hK1Nat : (k + 1).toNat = k.toNat + 1 :=
                            bv64_add_toNat_st (by change k.toNat + 1 < 2 ^ 64; omega)
                          let nextK : Nat :=
                            if k.toNat + 1 = (sc.loops[l.toNat]'hlLt).heCnt then 0 else k.toNat + 1
                          apply wp_join_group (ts := [i64])
                            (P := fun (h1, ()) mlj =>
                              mlj = m ∧ h1.toNat = (sc.loops[l.toNat]'hlLt).heStart + nextK)
                          · rintro _Jh ⟨h1, ⟨⟩⟩ mlj ⟨rfl, hH1Nat⟩
                            dsimp only [Blocks.get]
                            have hH0Lt : (sc.loops[l.toNat]'hlLt).heStart + k.toNat <
                                sc.hes.length := by omega
                            have hH1Lt : (sc.loops[l.toNat]'hlLt).heStart + nextK <
                                sc.hes.length := by dsimp only [nextK]; split <;> omega
                            have hH0 := hHa _ hH0Lt
                            have hPtrH0 : hPtr + (BitVec.setWidth 64
                                (BitVec.ofNat 32 (sc.loops[l.toNat]'hlLt).heStart) + k) * 16#64 =
                                hPtr + BitVec.ofNat 64
                                  (16 * ((sc.loops[l.toNat]'hlLt).heStart + k.toNat)) := by
                              rw [bv64_mul_eq_st, hH0Nat]
                            rw [← hPtrH0] at hH0
                            rcases hH0 with ⟨hE0_32, hS0_32, _, lE0, lS0, _⟩
                            have hH1 := hHa _ hH1Lt
                            have hPtrH1 : hPtr + h1 * 16#64 =
                                hPtr + BitVec.ofNat 64
                                  (16 * ((sc.loops[l.toNat]'hlLt).heStart + nextK)) := by
                              rw [bv64_mul_eq_st, hH1Nat]
                            rw [← hPtrH1] at hH1
                            rcases hH1 with ⟨hE1_32, hS1_32, _, lE1, lS1, _⟩
                            have hE0Lt := (hTopo.2.1 _ hH0Lt).1
                            have hE1Lt := (hTopo.2.1 _ hH1Lt).1
                            have hE0 := hEa _ hE0Lt
                            have hPtrE0 : ePtr + BitVec.setWidth 64 (BitVec.ofNat 32
                                (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                  k.toNat]'hH0Lt).geomEdgeId) * 64#64 =
                                ePtr + BitVec.ofNat 64 (64 *
                                  (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                    k.toNat]'hH0Lt).geomEdgeId) := by
                              rw [bv64_mul_eq_st, bv32_zext64_toNat_st _ hE0_32]
                            rw [← hPtrE0] at hE0
                            rcases hE0 with ⟨_, hVs0_32, hVe0_32, _, _, _, _, _, _,
                              _, lVs0, lVe0, _, _, _, _, _, _⟩
                            have hE1 := hEa _ hE1Lt
                            have hPtrE1 : ePtr + BitVec.setWidth 64 (BitVec.ofNat 32
                                (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                  nextK]'hH1Lt).geomEdgeId) * 64#64 =
                                ePtr + BitVec.ofNat 64 (64 *
                                  (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                    nextK]'hH1Lt).geomEdgeId) := by
                              rw [bv64_mul_eq_st, bv32_zext64_toNat_st _ hE1_32]
                            rw [← hPtrE1] at hE1
                            rcases hE1 with ⟨_, hVs1_32, hVe1_32, _, _, _, _, _, _,
                              _, lVs1, lVe1, _, _, _, _, _, _⟩
                            apply wp_load32_st lE0; sym => fsteps_nogrp; ftactic =>
                            apply wp_load32_st lS0; sym => fsteps_nogrp; ftactic =>
                            apply wp_load32_st lE1; sym => fsteps_nogrp; ftactic =>
                            apply wp_load32_st lS1; sym => fsteps_nogrp; ftactic =>
                            apply wp_load32_st lVs0
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_join_group (ts := [i64])
                                  (P := fun (end0, ()) mle =>
                                    mle = mlj ∧ end0.toNat =
                                      stepHeEndVert sc ((sc.loops[l.toNat]'hlLt).heStart + k.toNat))
                                · rintro _Je ⟨end0, ⟨⟩⟩ mle ⟨rfl, hEnd0Nat⟩
                                  dsimp only [Blocks.get]
                                  apply wp_load32_st lVe1
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_join_group (ts := [i64])
                                        (P := fun (start1, ()) mls =>
                                          mls = mle ∧ start1.toNat =
                                            stepHeStartVert sc
                                              ((sc.loops[l.toNat]'hlLt).heStart + nextK))
                                      · rintro _Js ⟨start1, ⟨⟩⟩ mls ⟨rfl, hStart1Nat⟩
                                        dsimp only [Blocks.get]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact Or.inr rfl
                                          · ftactic => intro hc; exact absurd hc (by decide)
                                          · ftactic =>
                                              intro _ hCl
                                              have hEq := hCl l.toNat hlLt k.toNat hkLt
                                              dsimp only at hEq
                                              have hc : end0 ≠ start1 := by assumption
                                              apply hc; apply BitVec.eq_of_toNat_eq
                                              rw [hEnd0Nat, hStart1Nat]; exact hEq
                                          · ftactic =>
                                              change (sc.loops[l.toNat]'hlLt).heCnt -
                                                  (k + 1).toNat <
                                                (sc.loops[l.toNat]'hlLt).heCnt - k.toNat
                                              omega
                                          · ftactic =>
                                              have hMatch : end0.toNat = start1.toNat :=
                                                congrArg BitVec.toNat (by assumption)
                                              refine ⟨rfl,
                                                by change (k + 1).toNat ≤ _; omega,
                                                fun j hj => ?_⟩
                                              change j < (k + 1).toNat at hj
                                              by_cases hEq : j = k.toNat
                                              · subst hEq
                                                rw [← hEnd0Nat, hMatch, hStart1Nat]
                                              · exact hPrevK j (by omega)
                                      · intro Js hJs
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hSn1Ne :
                                                  (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                                    nextK]'hH1Lt).sense ≠ 0 := by
                                                have hc : ¬ BitVec.setWidth 64 (BitVec.ofNat 32
                                                    (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                                      nextK]'hH1Lt).sense) = 0#64 := by assumption
                                                intro h0; apply hc; apply BitVec.eq_of_toNat_eq
                                                rw [bv32_zext64_toNat_st _ hS1_32, h0]; rfl
                                              apply wp_load32_st lVs1
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine ⟨rfl, ?_⟩
                                                  unfold stepHeStartVert
                                                  rw [getD_eq_getElem_step sc.hes _ hH1Lt]
                                                  dsimp only
                                                  rw [getD_eq_getElem_step sc.edges _ hE1Lt,
                                                    ite_eq_left hSn1Ne,
                                                    bv32_zext64_toNat_st _ hVs1_32]
                                          · ftactic =>
                                              have hSn1Eq :
                                                  (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                                    nextK]'hH1Lt).sense = 0 := by
                                                have hc : BitVec.setWidth 64 (BitVec.ofNat 32
                                                    (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                                      nextK]'hH1Lt).sense) = 0#64 := by assumption
                                                have h1 := congrArg BitVec.toNat hc
                                                rw [bv32_zext64_toNat_st _ hS1_32] at h1
                                                simpa using h1
                                              refine ⟨rfl, ?_⟩
                                              unfold stepHeStartVert
                                              rw [getD_eq_getElem_step sc.hes _ hH1Lt]
                                              dsimp only
                                              rw [getD_eq_getElem_step sc.edges _ hE1Lt,
                                                ite_eq_right (by omega),
                                                bv32_zext64_toNat_st _ hVe1_32]
                                · intro Je hJe
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hSn0Ne : (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                            k.toNat]'hH0Lt).sense ≠ 0 := by
                                          have hc : ¬ BitVec.setWidth 64 (BitVec.ofNat 32
                                              (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                                k.toNat]'hH0Lt).sense) = 0#64 := by assumption
                                          intro h0; apply hc; apply BitVec.eq_of_toNat_eq
                                          rw [bv32_zext64_toNat_st _ hS0_32, h0]; rfl
                                        apply wp_load32_st lVe0
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine ⟨rfl, ?_⟩
                                            unfold stepHeEndVert
                                            rw [getD_eq_getElem_step sc.hes _ hH0Lt]
                                            dsimp only
                                            rw [getD_eq_getElem_step sc.edges _ hE0Lt,
                                              ite_eq_left hSn0Ne,
                                              bv32_zext64_toNat_st _ hVe0_32]
                                    · ftactic =>
                                        have hSn0Eq : (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                            k.toNat]'hH0Lt).sense = 0 := by
                                          have hc : BitVec.setWidth 64 (BitVec.ofNat 32
                                              (sc.hes[(sc.loops[l.toNat]'hlLt).heStart +
                                                k.toNat]'hH0Lt).sense) = 0#64 := by assumption
                                          have h1 := congrArg BitVec.toNat hc
                                          rw [bv32_zext64_toNat_st _ hS0_32] at h1
                                          simpa using h1
                                        refine ⟨rfl, ?_⟩
                                        unfold stepHeEndVert
                                        rw [getD_eq_getElem_step sc.hes _ hH0Lt]
                                        dsimp only
                                        rw [getD_eq_getElem_step sc.edges _ hE0Lt,
                                          ite_eq_right (by omega),
                                          bv32_zext64_toNat_st _ hVs0_32]
                          · intro Jh hJh
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                  have hK1Lt : k.toNat + 1 < (sc.loops[l.toNat]'hlLt).heCnt := by
                                    omega
                                  refine ⟨rfl, ?_⟩
                                  dsimp only [nextK]
                                  rw [ite_eq_right (by omega),
                                    bv64_add_toNat_st (by rw [hHsNat, hK1Nat]; omega),
                                    hHsNat, hK1Nat]
                              · ftactic =>
                                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                  have hK1Eq : k.toNat + 1 = (sc.loops[l.toNat]'hlLt).heCnt := by
                                    omega
                                  refine ⟨rfl, ?_⟩
                                  dsimp only [nextK]
                                  rw [ite_eq_left hK1Eq, Nat.add_zero, hHsNat]
                      · ftactic =>
                          have hkEnd : k.toNat = (sc.loops[l.toNat]'hlLt).heCnt := by omega
                          have hl1 : (l + 1).toNat = l.toNat + 1 :=
                            bv64_add_toNat_st (by change l.toNat + 1 < 2 ^ 64; omega)
                          change sc.loops.length - (l + 1).toNat <
                            sc.loops.length - l.toNat; omega
                      · ftactic =>
                          have hkEnd : k.toNat = (sc.loops[l.toNat]'hlLt).heCnt := by omega
                          have hl1 : (l + 1).toNat = l.toNat + 1 :=
                            bv64_add_toNat_st (by change l.toNat + 1 < 2 ^ 64; omega)
                          refine ⟨rfl, by change (l + 1).toNat ≤ _; omega,
                            fun j hj hjL => ?_⟩
                          change j < (l + 1).toNat at hj
                          by_cases hEq : j = l.toNat
                          · subst hEq
                            intro k' hk'
                            exact hPrevK k' (by omega)
                          · exact hPrevL j (by omega) hjL
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hlEnd : l.toNat = sc.loops.length := by omega
              exact fun j hj => hPrevL j (by omega) hj
          · ftactic => intro h; exact absurd h (by decide)

#assert_std3 brep_step_validate_loops_wp

end LeanQbe.T.Examples.BRep.Proofs
