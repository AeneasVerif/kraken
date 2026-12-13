/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.ScreenCached`: Cached-Dot Gap-Safe Screening WP Proof (`<= std3`)

Verifies `bwen_ds_screen_cached` (`bwen_dual_shard.h`) using `c0_subexpr!` structural splits
for the three block kinds (`BWEN`, `GROUP_SGL`, `ELITIST`), with `0` `sorry` and `0`
`maxHeartbeats` overrides.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ScreenCached

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Memory Predicate & Pure Helpers -/

private def DsScrMem (probPtr vloPtr vhiPtr cnPtr scrPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (vloWs vhiWs cnWs : List (BitVec 64))
    (scrBs : List (BitVec 8)) (out0 : BwenDsOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
    array (t := i8) scrPtr scrBs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
      out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n,
      out0.partial_conj_hi, out0.partial_reg_hi, out0.pS4, out0.pA2_4,
      out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
      out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆ R

private theorem dsScrMem_iff {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {vloWs vhiWs cnWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {m : Mem 64} :
    DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scrBs out0 R m ↔
    (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
      array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scrBs ⋆ BwenDsOutMem outPtr out0 ⋆ R) m := by
  unfold DsScrMem ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
  exact ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for the Three Block Branches -/

private c0_subexpr! dsScrMainLoopSub from bwen_ds_screen_cached_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private c0_subexpr! dsScrGrpBodySub from bwen_ds_screen_cached_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_jnz, jnzT]

private c0_subexpr! dsScrDispatchSub from bwen_ds_screen_cached_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_group, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry]

private c0_subexpr! dsScrBwenSub from dsScrDispatchSub at [to_group, body 0]

private c0_subexpr! dsScrSglSub from dsScrDispatchSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! dsScrElitistSub from dsScrDispatchSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT]

/-! ## 3. Branch 1: BWEN Coordinate Screening Loop (`dsScrBwenSub`) -/

private theorem ds_scr_bwen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jout : Cont []}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scr0 : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr0 out0 R m0)
    (hDone : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrBwenSub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 (Jout, ())) m0 := by
  unfold dsScrBwenSub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) mJ => j.toNat ≤ g1.toNat ∧
      ∃ sc : List (BitVec 8), sc.length = ps.p.toNat ∧
        DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc out0 R mJ)
    (fun (j, ()) _ => g1.toNat - j.toNat)
    (fun Jl hJl => by sym => fsteps_nogrp; tactic => exact ⟨hg01, scr0, hscr0L, hm0⟩)
    (fun Jl (j, ()) mJ hinvJ ihJ => ?_)
  clear hm0
  rcases hinvJ with ⟨hjLe, sc, hscL, hmJ⟩
  have hmJU := hmJ; unfold DsScrMem at hmJU; clear hmJ
  sym =>
    fsteps
    · ftactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjP : j.toNat < ps.p.toNat := by omega
        have hmPack : (ProbMem probPtr ps pb ⋆ BwenDsOutMem outPtr out0 ⋆
            (array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
              array (t := i8) scrPtr sc ⋆ R)) mJ := by
          have h := dsScrMem_iff.mp hmJU; exact sep_cast h (by ac_rfl)
        refine head_wp_call
          (vs := (probPtr, j, vloWs[j.toNat]'(by omega), vhiWs[j.toNat]'(by omega),
            cnWs[j.toNat]'(by omega), outPtr, ())) rfl
          (hScrCoord (probPtr, j, vloWs[j.toNat]'(by omega), vhiWs[j.toNat]'(by omega),
            cnWs[j.toNat]'(by omega), outPtr, ()) mJ _ X
            ⟨ps, pb, out0,
             array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
               array (t := i8) scrPtr sc ⋆ R, hmPack, hMeta, hjP, fun scNew => ?_⟩)
        clear hmPack
        sym =>
          fsteps
          · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
          · tactic =>
              have hj1 := bv64_add1_toNat j (by omega)
              refine ⟨by rw [hj1]; omega, sc.set j.toNat scNew, by simp [hscL], ?_⟩
              unfold DsScrMem; framecalc
    · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
    · tactic =>
        have hj1 := bv64_add1_toNat j (by omega)
        exact ⟨by rw [hj1]; omega, sc, hscL, hmJU⟩
    · tactic => exact hDone sc mJ hscL hmJU

/-! ## 4. Branch 2: Group-SGL Screening Loop (`dsScrSglSub`) -/

private c0_subexpr! dsScrSglLoop2Sub from dsScrSglSub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! dsScrSglSc0Sub from dsScrSglSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, entry, to_jnz, jnzT, to_group]

private theorem ds_scr_sgl_sc0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jsc : Cont [.bool, f64]}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr radHi gsq j cn : BitVec 64} {azo1 : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {sc : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (_hcnL : cnWs.length = ps.p.toNat) (hscL : sc.length = ps.p.toNat)
    (hjLt : j.toNat < ps.p.toNat)
    (hmJ : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc out0 R mJ)
    (hDone : ∀ (azo2 : Bool) (gsq2 : BitVec 64) (sc2 : List (BitVec 8)) (m2 : Mem 64),
      sc2.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc2 out0 R m2 →
      Jsc (azo2, gsq2, ()) m2) :
    wp Γ Q X (dsScrSglSc0Sub probPtr vloPtr vhiPtr scrPtr radHi gsq j azo1 (Jsc, ()) cn) mJ := by
  unfold dsScrSglSc0Sub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmPackSgl : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
      array (t := i8) scrPtr sc ⋆
      (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
       (if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
             array (t := i32) ps.pGroupKind pb.gKindWs ⋆
             array64 ps.pGroupW pb.gWws) ⋆
       BwenDsOutMem outPtr out0 ⋆ R)) mJ := by
    unfold DsScrMem at hmJ; unfold BwenDsOutMem BwenDsOutStruct.toWords
    exact sep_cast hmJ (by ac_rfl)
  clear hmJ
  generalize hRsgl : (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    BwenDsOutMem outPtr out0 ⋆ R) = Rsgl at hmPackSgl
  have hRestSgl : ∀ (sc' : List (BitVec 8)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
        array (t := i8) scrPtr sc' ⋆ Rsgl) m' →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc' out0 R m' := by
    intro sc' m' hm'; rw [← hRsgl] at hm'
    unfold DsScrMem; unfold BwenDsOutMem BwenDsOutStruct.toWords at hm'
    exact sep_cast hm' (by ac_rfl)
  refine wp_join_group (ts := [.bool, f64])
    (fun (azo2, gsq2, ()) m2 => ∃ sc2 : List (BitVec 8), sc2.length = ps.p.toNat ∧
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc2 out0 R m2)
    (fun _ (azo2, gsq2, ()) m2 ⟨sc2, hL2, hm2⟩ => by
      sym => fsteps_nogrp; tactic => exact hDone azo2 gsq2 sc2 m2 hL2 hm2)
    (fun Ja hJa => by
          sym =>
            fsteps_nogrp
            all_goals ftactic =>
              try (guard_target = ∃ sc2 : List (BitVec 8),
                _; exact ⟨sc, hscL, hRestSgl sc mJ hmPackSgl⟩)
            · fcall hMulHi; rename_i _ _
              fsteps_nogrp
              fcall hSubLo; rename_i _ _
              fsteps_nogrp
              fcall hAddHi; rename_i _ _
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [.bool, f64])
                  (fun (azo3, gsq3, ()) m3 => ∃ sc3 : List (BitVec 8), sc3.length = ps.p.toNat ∧
                    DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc3
                      out0 R m3)
                  (fun _ (azo3, gsq3, ()) m3 ⟨sc3, hL3, hm3⟩ => by
                    sym => fsteps_nogrp; tactic => exact ⟨sc3, hL3, hm3⟩)
                  (fun Jf3 hJf3 => by
                    sym =>
                      fsteps_nogrp
                      all_goals ftactic =>
                        try (guard_target = ∃ sc3 : List (BitVec 8),
                          _; exact ⟨sc, hscL, hRestSgl sc mJ hmPackSgl⟩)
                      · ftactic =>
                          refine wp_join_group (ts := [])
                            (fun _ m1 => ∃ sc1 : List (BitVec 8), sc1.length = ps.p.toNat ∧
                              (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                                ps.pLamNeg,
                                  ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                                    ps.pGroupW] ⋆
                                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                                array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                                array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
                                array (t := i8) scrPtr sc1 ⋆ Rsgl) m1)
                            (fun _ _ m1 ⟨sc1, hL1, hm1⟩ => by
                              clear hmPackSgl
                              refine wp_join_group (ts := [f64]) (fun _ m' => m' = m1)
                                (fun _ _ m' hm' => by
                                  subst m'
                                  sym =>
                                    fsteps_nogrp
                                    fcall hMulHi; rename_i _ _
                                    fsteps_nogrp
                                    fcall hAddHi; rename_i _ _
                                    fsteps_nogrp
                                    tactic => exact ⟨sc1, hL1, hRestSgl sc1 m1 hm1⟩)
                                (fun Jsj hJsj => by
                                  sym =>
                                    fsteps_nogrp
                                    fcall hSubHi; rename_i _ _
                                    fsteps_nogrp
                                    fcall hSubHi; rename_i _ _
                                    fsteps_nogrp
                                    ftactic =>
                                      clear hm1 hL1 hRestSgl hDone
                                      refine wp_join_group (ts := []) (fun _ m' => m' = m1)
                                        (fun _ _ m' hm' => by
                                          subst m'; sym => fsteps_nogrp; tactic => exact rfl)
                                        (fun _ _ => by
                                          sym =>
                                            fsteps_nogrp
                                            all_goals ftactic =>
                                              first
                                              | exact rfl
                                              | refine wp_join_group (ts := [f64]) (fun _ m' =>
                                                m' = m1)
                                                  (fun _ _ m' hm' => by
                                                    subst m'; sym => fsteps
                                                                     all_goals tactic => exact rfl)
                                                  (fun _ _ => by
                                                    sym => fsteps; all_goals tactic => exact rfl))))
                            (fun Jps hJps => by
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic =>
                                  first
                                  | exact ⟨sc, hscL, hmPackSgl⟩
                                  | (refine ⟨sc.set j.toNat 1#8, by simp [hscL], ?_⟩; framecalc))))

private theorem ds_scr_sgl_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jout : Cont []}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 gw gsq j : BitVec 64} {azo : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {sc : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hMeta : ValidatedMeta ps pb)
    (hscL : sc.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hmJ : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc out0 R mJ)
    (hDone : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrSglLoop2Sub scrPtr g0 g1 gw (Jout, ()) azo gsq j) mJ := by
  unfold dsScrSglLoop2Sub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hDoneJ : Jout () mJ := hDone sc mJ hscL hmJ
  sym =>
    fsteps
    all_goals ftactic => try (guard_target = Jout () mJ; exact hDoneJ)
    · fcall hSqrtHi; rename_i _ _
      fsteps_nogrp
      all_goals ftactic => try (guard_target = Jout () mJ; exact hDoneJ)
      · ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (j2, ()) m2 => j2.toNat ≤ g1.toNat ∧
              ∃ sc2 : List (BitVec 8), sc2.length = ps.p.toNat ∧
                DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc2 out0 R
                  m2)
            (fun (j2, ()) _ => g1.toNat - j2.toNat)
            (fun Jz hJz => by sym => fsteps_nogrp; tactic => exact ⟨hg01, sc, hscL, hmJ⟩)
            (fun Jz (j2, ()) m2 hinv2 ih2 => ?_)
          clear hmJ
          rcases hinv2 with ⟨hj2Le, sc2, hsc2L, hm2⟩
          have hDone2 : Jout () m2 := hDone sc2 m2 hsc2L hm2
          have hm2U : (array (t := i8) scrPtr sc2 ⋆
              (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
                array64 cnPtr cnWs ⋆ BwenDsOutMem outPtr out0 ⋆ R)) m2 := by
            have h := dsScrMem_iff.mp hm2; exact sep_cast h (by ac_rfl)
          clear hm2
          generalize hRz : (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
              array64 cnPtr cnWs ⋆ BwenDsOutMem outPtr out0 ⋆ R) = Rz at hm2U
          set_option framecalc.foldPk true in set_option framecalc.normIdx true in
          sym =>
            fsteps
            · tactic => have hj1 := bv64_add1_toNat j2 (by omega); rw [hj1]; omega
            · tactic =>
                have hj2Lt : j2.toNat < g1.toNat := by assumption
                have hj1 := bv64_add1_toNat j2 (by omega)
                refine ⟨by rw [hj1]; omega, sc2.set j2.toNat 1#8, by simp [hsc2L], ?_⟩
                rw [dsScrMem_iff]
                suffices h : (array (t := i8) scrPtr (sc2.set j2.toNat 1#8) ⋆ Rz) _ by
                  rw [← hRz] at h; exact sep_cast h (by ac_rfl)
                rw [IsArray.split_replace_mul (array_isArray i8 1 rfl) scrPtr sc2 1#8 j2.toNat
                  (by omega)]
                framecalc
            · tactic => have hj1 := bv64_add1_toNat j2 (by omega); rw [hj1]; omega
            · tactic =>
                have hj1 := bv64_add1_toNat j2 (by omega)
                rw [← hRz] at hm2U
                exact ⟨by rw [hj1]; omega, sc2, hsc2L, dsScrMem_iff.mpr (sep_cast hm2U (by ac_rfl))⟩
            · tactic => exact hDone2

private theorem ds_scr_sgl_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jout : Cont []}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 radHi gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scr0 : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr0 out0 R m0)
    (hDone : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrSglSub probPtr vloPtr vhiPtr cnPtr scrPtr radHi g0 g1 gw (Jout, ())) m0 := by
  unfold dsScrSglSub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [.bool, f64, i64])
        (fun (_, _, j, ()) mJ => j.toNat ≤ g1.toNat ∧
          ∃ sc : List (BitVec 8), sc.length = ps.p.toNat ∧
            DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc out0 R mJ)
        (fun (_, _, j, ()) _ => g1.toNat - j.toNat)
        (fun Jl hJl => by sym => fsteps_nogrp; tactic => exact ⟨hg01, scr0, hscr0L, hm0⟩)
        (fun Jl (azo, gsq, j, ()) mJ hinvJ ihJ => ?_)
      clear hm0
      rcases hinvJ with ⟨hjLe, sc, hscL, hmJ⟩
      have hDoneJ : Jout () mJ := hDone sc mJ hscL hmJ
      have hmPackSgl : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
        ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
          array (t := i8) scrPtr sc ⋆
          (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
           (if ps.nGroups = 0#64 then emp
            else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                 array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                 array64 ps.pGroupW pb.gWws) ⋆
           BwenDsOutMem outPtr out0 ⋆ R)) mJ := by
        unfold DsScrMem at hmJ; unfold BwenDsOutMem BwenDsOutStruct.toWords
        exact sep_cast hmJ (by ac_rfl)
      clear hmJ
      generalize hRsgl : (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenDsOutMem outPtr out0 ⋆ R) = Rsgl at hmPackSgl
      have hRestSgl : ∀ (sc' : List (BitVec 8)) (m' : Mem 64),
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
            array (t := i8) scrPtr sc' ⋆ Rsgl) m' →
          DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc' out0 R m' :=
            by
        intro sc' m' hm'
        rw [← hRsgl] at hm'; unfold BwenDsOutMem BwenDsOutStruct.toWords at hm'
        unfold DsScrMem; exact sep_cast hm' (by ac_rfl)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hStepJ : ∀ (azo' : Bool) (gsq' : BitVec 64) (sc' : List (BitVec 8)) (m' : Mem 64),
                sc'.length = ps.p.toNat →
                DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc' out0 R
                  m' →
                Jl (azo', gsq', j + 1#64, ()) m' := fun azo' gsq' sc' m' hL hm' => by
              have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
              exact ihJ (azo', gsq', j + 1#64, ()) m' (by dsimp only; rw [hj1]; omega)
                ⟨by rw [hj1]; omega, sc', hL, hm'⟩
            have hStepJsc : ∀ azo' gsq', Jl (azo', gsq', j + 1#64, ()) mJ :=
              fun a g' => hStepJ a g' sc mJ hscL (hRestSgl sc mJ hmPackSgl)
            sym =>
              fstep
              ftactic =>
                have hAzoCont : ∀ azo1 : Bool, J (azo1, ()) mJ := fun azo1 => by
                  apply hJ (azo1, ()) mJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [.bool, f64])
                        (fun (azo2, gsq2, ()) m2 => ∃ sc2 : List (BitVec 8),
                          sc2.length = ps.p.toNat ∧
                          DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs
                            sc2 out0 R m2)
                        (fun _ (azo2, gsq2, ()) m2 ⟨sc2, hL2, hm2⟩ => by
                          sym => fsteps_nogrp; tactic => exact hStepJ azo2 gsq2 sc2 m2 hL2 hm2)
                        (fun Jsc hJsc => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hjP : j.toNat < ps.p.toNat := by omega
                                fsplit_wp (ds_scr_sgl_sc0_wp hAddHi hSubLo hSubHi hMulHi hMeta
                                  hvloL hvhiL hcnL hscL hjP (hRestSgl sc mJ hmPackSgl)
                                  fun azo2 gsq2 sc2 m2 hL2 hm2 =>
                                    hJsc (azo2, gsq2, ()) m2 ⟨sc2, hL2, hm2⟩)
                            · ftactic =>
                                sym => fsteps
                                       all_goals tactic =>
                                         exact ⟨sc, hscL, hRestSgl sc mJ hmPackSgl⟩)
                clear hJ
                sym =>
                  fsteps
                  all_goals ftactic => try (guard_target = J _ mJ; exact hAzoCont _)
        · ftactic =>
            fsplit_wp
              (ds_scr_sgl_loop2_wp hSqrtHi hMeta hscL hg01 hg1p (hRestSgl sc mJ hmPackSgl) hDone)

/-! ## 5. Branch 3: Elitist Screening Loop (`dsScrElitistSub`) -/

private c0_subexpr! dsScrElitistJ2Sub from dsScrElitistSub at
  [to_group, body 0]

private theorem ds_scr_elitist_j2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jout : Cont []}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 radHi mgLo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scr0 : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr0 out0 R m0)
    (hDone : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrElitistJ2Sub probPtr vloPtr vhiPtr cnPtr scrPtr radHi g0 g1 (Jout,
      ()) mgLo) m0 := by
  unfold dsScrElitistJ2Sub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j2, ()) m2 => j2.toNat ≤ g1.toNat ∧
          ∃ sc2 : List (BitVec 8), sc2.length = ps.p.toNat ∧
            DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc2 out0 R m2)
        (fun (j2, ()) _ => g1.toNat - j2.toNat)
        (fun Je hJe => by sym => fsteps_nogrp; tactic => exact ⟨hg01, scr0, hscr0L, hm0⟩)
        (fun Je (j2, ()) m2 hinv2 ih2 => ?_)
      clear hm0
      rcases hinv2 with ⟨hj2Le, sc2, hsc2L, hm2⟩
      have hDone2 : Jout () m2 := hDone sc2 m2 hsc2L hm2
      have hm2Pack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
          array (t := i8) scrPtr sc2 ⋆
          (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
           (if ps.nGroups = 0#64 then emp
            else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                 array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                 array64 ps.pGroupW pb.gWws) ⋆
           BwenDsOutMem outPtr out0 ⋆ R)) m2 := by
        unfold DsScrMem at hm2; unfold BwenDsOutMem BwenDsOutStruct.toWords
        exact sep_cast hm2 (by ac_rfl)
      clear hm2
      generalize hRe2 : (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenDsOutMem outPtr out0 ⋆ R) = Re2 at hm2Pack
      have hRestE2 : ∀ (sc' : List (BitVec 8)) (m' : Mem 64),
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
            array (t := i8) scrPtr sc' ⋆ Re2) m' →
          DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc' out0 R m' :=
            by
        intro sc' m' hm'
        rw [← hRe2] at hm'; unfold BwenDsOutMem BwenDsOutStruct.toWords at hm'
        unfold DsScrMem; exact sep_cast hm' (by ac_rfl)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj2Lt : j2.toNat < g1.toNat := by assumption
            have hStepE : ∀ (sc' : List (BitVec 8)) (m' : Mem 64),
                sc'.length = ps.p.toNat →
                DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc' out0 R
                  m' →
                Je (j2 + 1#64, ()) m' := fun sc' m' hL hm' => by
              have hj1 : (j2 + 1#64).toNat = j2.toNat + 1 := bv64_add1_toNat j2 (by omega)
              exact ih2 (j2 + 1#64, ()) m' (by dsimp only; rw [hj1]; omega) ⟨by rw [hj1]; omega,
                sc', hL, hm'⟩
            have hStepE2 : Je (j2 + 1#64, ()) m2 := hStepE sc2 m2 hsc2L (hRestE2 sc2 m2 hm2Pack)
            sym =>
              fsteps_nogrp
              all_goals ftactic => try (guard_target = Je _ m2; exact hStepE2)
              · fstep
                ftactic =>
                  have hAfterE : ∀ (sc' : List (BitVec 8)) (m' : Mem 64),
                      sc'.length = ps.p.toNat →
                      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc'
                        out0 R m' →
                      J () m' := fun sc' m' hL hm' => by
                    apply hJ () m'; sym => fsteps_nogrp; tactic => exact hStepE sc' m' hL hm'
                  have hAfterE2 : J () m2 := hAfterE sc2 m2 hsc2L (hRestE2 sc2 m2 hm2Pack)
                  clear hJ
                  sym =>
                    fsteps
                    all_goals ftactic => try exact hAfterE2
                    · fcall hMulHi; rename_i _ _
                      fsteps_nogrp
                      fcall hSubLo; rename_i _ _
                      fsteps_nogrp
                      fcall hAddHi; rename_i _ _
                      fsteps
                      all_goals ftactic => try exact hAfterE2
                      · fcall hSubHi; rename_i _ _
                        fsteps_nogrp
                        fcall hSubHi; rename_i _ _
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [])
                            (fun _ m' => ∃ sc' : List (BitVec 8), sc'.length = ps.p.toNat ∧
                              DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                                vloWs vhiWs cnWs sc' out0 R m')
                            (fun _ _ m' ⟨sc', hL, hm'⟩ => by
                              sym => fsteps_nogrp; tactic => exact hAfterE sc' m' hL hm')
                            (fun Ji hJi => by
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic =>
                                  first
                                  | exact ⟨sc2, hsc2L, hRestE2 sc2 m2 hm2Pack⟩
                                  | exact ⟨sc2.set j2.toNat 1#8, by simp [hsc2L],
                                      hRestE2 _ _ (by framecalc)⟩)
        · tactic => exact hDone2

private theorem ds_scr_elitist_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jout : Cont []}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 radHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scr0 : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr0 out0 R m0)
    (hDone : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrElitistSub probPtr vloPtr vhiPtr cnPtr scrPtr radHi g0 g1 (Jout, ())) m0 := by
  unfold dsScrElitistSub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmPack : (ProbMem probPtr ps pb ⋆
      (array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
        array (t := i8) scrPtr scr0 ⋆ BwenDsOutMem outPtr out0 ⋆ R)) m0 := by
    have h := dsScrMem_iff.mp hm0; exact sep_cast h (by ac_rfl)
  refine wp_join_group (ts := [f64]) (fun _ m' => m' = m0)
    (fun _ (mgLo, ()) m' hm' => by
      subst m'
      fsplit_wp (ds_scr_elitist_j2_wp hAddHi hSubLo hSubHi hMulHi hMeta
        hvloL hvhiL hcnL hscr0L hg01 hg1p hm0 hDone))
    (fun Jmg hJmg => by
      refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
        (hPure (probPtr, g0, g1, ()) m0 _ X
          ⟨ps, pb, array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
            array (t := i8) scrPtr scr0 ⋆ BwenDsOutMem outPtr out0 ⋆ R,
           hmPack, hMeta, hg01, hg1p, fun isPure _ => ?_⟩)
      clear hmPack
      have hm0Pack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
          (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
           array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
           (if ps.nGroups = 0#64 then emp
            else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                 array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                 array64 ps.pGroupW pb.gWws) ⋆
           array (t := i8) scrPtr scr0 ⋆ BwenDsOutMem outPtr out0 ⋆ R)) m0 := by
        unfold DsScrMem at hm0; unfold BwenDsOutMem BwenDsOutStruct.toWords
        exact sep_cast hm0 (by ac_rfl)
      clear hm0
      generalize (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array (t := i8) scrPtr scr0 ⋆ BwenDsOutMem outPtr out0 ⋆ R) = Re0 at hm0Pack
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_loop_inv_same (ts := [f64, i64])
              (fun (_, k, ()) => k.toNat ≤ g1.toNat)
              (fun (_, k, ()) => g1.toNat - k.toNat)
              (fun Jk hJk => by sym => fsteps_nogrp; tactic => exact hg01)
              (fun Jk (mg, k, ()) hinvK ihK => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hkLt : k.toNat < g1.toNat := by assumption
                  have hStepK : ∀ mg', Jk (mg', k + 1#64, ()) m0 := fun mg' => by
                    have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
                    exact ihK (mg', k + 1#64,
                      ()) (by dsimp only; rw [hk1]; omega) (by dsimp only; rw [hk1]; omega)
                  sym =>
                    fstep
                    ftactic =>
                      have hAfterK : ∀ mg', J (mg', ()) m0 := fun mg' => by
                        apply hJ (mg', ()) m0; sym => fsteps_nogrp; tactic => exact hStepK mg'
                      clear hJ
                      sym =>
                        fsteps
                        all_goals ftactic => try (guard_target = J _ m0; exact hAfterK _)
                        · fcall hMulHi; rename_i _ _
                          fsteps_nogrp
                          fcall hSubLo; rename_i _ _
                          fsteps_nogrp
                          fcall hAddHi; rename_i _ _
                          fsteps
                          all_goals ftactic => try (guard_target = J _ m0; exact hAfterK _)
                          · fcall hSubLo; rename_i _ _
                            fsteps_nogrp
                            fcall hSubLo; rename_i _ _
                            fsteps_nogrp
                            ftactic =>
                              clear hm0Pack hStepK hJmg
                              refine wp_join_group (ts := [f64]) (fun _ m' => m' = m0)
                                (fun _ _ m' hm' => by
                                  subst m'
                                  refine wp_join_group (ts := [f64]) (fun _ m' => m' = m0)
                                    (fun _ _ m' hm' => by
                                      subst m'
                                      sym => fsteps; all_goals tactic => exact hAfterK _)
                                    (fun _ _ => by
                                      sym => fsteps; all_goals tactic => exact rfl))
                                (fun _ _ => by
                                  sym => fsteps; all_goals tactic => exact rfl)
              · tactic => exact rfl
        · tactic => exact rfl)

/-! ## 6. Group Dispatcher (`dsScrDispatchSub`) & Main `bwen_ds_screen_cached_wp` -/

private theorem ds_scr_dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jout : Cont []}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 radHi gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scr0 : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr0 out0 R m0)
    (hDone : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrDispatchSub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr radHi g0 g1 kd gw (Jout,
      ())) m0 := by
  unfold dsScrDispatchSub
  sym =>
    fstep
    ftactic =>
      have hBwen : ∀ m', (∃ sc', sc'.length = ps.p.toNat ∧
          DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs sc' out0 R m') →
          J () m' := fun m' ⟨sc', hl', hm'⟩ => by
        apply hJ () m'
        fsplit_wp (ds_scr_bwen_wp hScrCoord hMeta hvloL hvhiL hcnL hl' hg01 hg1p hm' hDone)
      clear hJ
      sym =>
        fsteps_nogrp
        · tactic => exact ⟨scr0, hscr0L, hm0⟩
        · tactic => exact ⟨scr0, hscr0L, hm0⟩
        · fstep
          ftactic =>
            have hJ2Done : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
                DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0
                  R m1 →
                J () m1 := fun scr1 m1 hL hm1 => by
              apply hJ () m1; sym => fsteps; tactic => exact hDone scr1 m1 hL hm1
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  fsplit_wp (ds_scr_sgl_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hMeta
                    hvloL hvhiL hcnL hscr0L hg01 hg1p hm0 hJ2Done)
              · fstep
                ftactic =>
                  have hJ3Done : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64),
                    scr1.length = ps.p.toNat →
                      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1
                        out0 R m1 →
                      J () m1 := fun scr1 m1 hL hm1 => by
                    apply hJ () m1; sym => fsteps; tactic => exact hJ2Done scr1 m1 hL hm1
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        fsplit_wp (ds_scr_elitist_wp hAddHi hSubLo hSubHi hMulHi hPure hMeta
                          hvloL hvhiL hcnL hscr0L hg01 hg1p hm0 hJ3Done)
                    · tactic => exact hJ3Done scr0 m0 hscr0L hm0

private theorem ds_scr_grp_step_t1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jg : Cont [i64]}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scrCur : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {mG : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscrCurL : scrCur.length = ps.p.toNat)
    (hng0 : ps.nGroups = 0#64)
    (hmG : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scrCur out0 R
      mG)
    (hStep : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jg (g + 1#64, ()) m1) :
    wp Γ Q X (dsScrGrpBodySub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr out0.rad_hi (Jg,
      ()) g) mG := by
  unfold dsScrGrpBodySub
  have hmGPack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      ((if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
             array (t := i32) ps.pGroupKind pb.gKindWs ⋆
             array64 ps.pGroupW pb.gWws) ⋆
       array (t := i8) scrPtr scrCur ⋆ BwenDsOutMem outPtr out0 ⋆
       array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R)) mG := by
    unfold DsScrMem at hmG; unfold BwenDsOutMem BwenDsOutStruct.toWords
    exact sep_cast hmG (by ac_rfl)
  clear hmG
  generalize hRt : ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
           array (t := i32) ps.pGroupKind pb.gKindWs ⋆
           array64 ps.pGroupW pb.gWws) ⋆
    array (t := i8) scrPtr scrCur ⋆ BwenDsOutMem outPtr out0 ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R) = Rt at hmGPack
  refine wp_join_group (ts := [i64]) (fun xs m => xs = (0#64, ()) ∧ m = mG) ?_ ?_
  · rintro _ _ m1 ⟨rfl, rfl⟩
    refine wp_join_group (ts := [i64]) (fun xs m => xs = (ps.p, ()) ∧ m = m1) ?_ ?_
    · rintro _ _ m2 ⟨rfl, rfl⟩
      refine wp_join_group (ts := [i32]) (fun xs m => xs = (0#32, ()) ∧ m = m2) ?_ ?_
      · rintro _ _ m3 ⟨rfl, rfl⟩
        refine wp_join_group (ts := [f64]) (fun xs m => xs = (0#64, ()) ∧ m = m3) ?_ ?_
        · rintro _ _ m4 ⟨rfl, rfl⟩
          refine wp_join_group (ts := []) (fun _ m5 => ∃ scr1 : List (BitVec 8),
              scr1.length = ps.p.toNat ∧
              DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R
                m5) ?_ ?_
          · rintro _ _ m5 ⟨scr1, hL, hm5⟩
            sym => fsteps_nogrp; tactic => exact hStep scr1 m5 hL hm5
          · intro Jd hJd
            have hg01' : (0#64 : BitVec 64).toNat ≤ ps.p.toNat := Nat.zero_le _
            have hg1p' : ps.p.toNat ≤ ps.p.toNat := Nat.le_refl _
            have hmGFull : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs
              scrCur out0 R m4 := by
              rw [← hRt] at hmGPack; unfold BwenDsOutMem BwenDsOutStruct.toWords at hmGPack
              unfold DsScrMem; exact sep_cast hmGPack (by ac_rfl)
            fsplit_wp (ds_scr_dispatch_wp hAddHi hSubLo hSubHi hMulHi
              hSqrtHi hPure hScrCoord hMeta hvloL hvhiL hcnL hscrCurL
              hg01' hg1p' hmGFull (fun scr1 m1 hL hm1 => hJd () m1 ⟨scr1, hL, hm1⟩))
        · intro Jw hJw; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩
      · intro Jk hJk; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩
    · intro J1 hJ1; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩
  · intro J0 hJ0; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩

set_option framecalc.normIdx true in
private theorem ds_scr_grp_step_t2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jg : Cont [i64]}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scrCur : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {mG : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscrCurL : scrCur.length = ps.p.toNat)
    (hngNe : ps.nGroups ≠ 0#64) (hgLt : g.toNat < psEffNg ps)
    (hmG : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scrCur out0 R
      mG)
    (hStep : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
      DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R m1 →
      Jg (g + 1#64, ()) m1) :
    wp Γ Q X (dsScrGrpBodySub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr out0.rad_hi (Jg,
      ()) g) mG := by
  unfold dsScrGrpBodySub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hGrpBds := psGrp_bounds_of_meta hMeta hgLt
  have hpos : ps.nGroups.toNat > 0 := by
    have : ps.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h); omega
  have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hpos
  have hF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
  have hgLtN : g.toNat < ps.nGroups.toNat := by
    unfold psEffNg at hgLt; simp [hF] at hgLt; exact hgLt
  have hgpL := hG.2.2.2.1
  have hgkL := hG.2.2.2.2.1
  have hgwL := hG.2.2.2.2.2.1
  have hmGPack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      (array (t := i8) scrPtr scrCur ⋆ BwenDsOutMem outPtr out0 ⋆
       array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R)) mG := by
    unfold DsScrMem at hmG; simp only [hngNe, ↓reduceIte] at hmG
    unfold BwenDsOutMem BwenDsOutStruct.toWords; exact sep_cast hmG (by ac_rfl)
  clear hmG
  generalize hRt : (array (t := i8) scrPtr scrCur ⋆ BwenDsOutMem outPtr out0 ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R) = Rt at hmGPack
  let g0Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat]'(by omega))
  let g1Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat + 1]'(by omega))
  have hg0E : g0Bv.toNat = psGrpStart ps pb g.toNat := by
    dsimp only [g0Bv]; unfold psGrpStart; simp only [hF, Bool.false_eq_true, ↓reduceIte]
    have hlt : (pb.gPtrWs[g.toNat]'(by omega)).toNat < 2 ^ 64 :=
      Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, getElem_eq_getD _ 0#32 (by omega) rfl]
  have hg1E : g1Bv.toNat = psGrpEnd ps pb g.toNat := by
    dsimp only [g1Bv]; unfold psGrpEnd; simp only [hF, Bool.false_eq_true, ↓reduceIte]
    have hlt : (pb.gPtrWs[g.toNat + 1]'(by omega)).toNat < 2 ^ 64 :=
      Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, getElem_eq_getD _ 0#32 (by omega) rfl]
  refine wp_join_group (ts := [i64]) (fun xs m => xs = (g0Bv, ()) ∧ m = mG) ?_ ?_
  · rintro _ _ m1 ⟨rfl, rfl⟩
    refine wp_join_group (ts := [i64]) (fun xs m => xs = (g1Bv, ()) ∧ m = m1) ?_ ?_
    · rintro _ _ m2 ⟨rfl, rfl⟩
      refine wp_join_group (ts := [i32]) (fun xs m => xs = (pb.gKindWs[g.toNat]'(by omega), ()) ∧
        m = m2) ?_ ?_
      · rintro _ _ m3 ⟨rfl, rfl⟩
        refine wp_join_group (ts := [f64]) (fun xs m => xs = (pb.gWws[g.toNat]'(by omega), ()) ∧
          m = m3) ?_ ?_
        · rintro _ _ m4 ⟨rfl, rfl⟩
          refine wp_join_group (ts := []) (fun _ m5 => ∃ scr1 : List (BitVec 8),
              scr1.length = ps.p.toNat ∧
              DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R
                m5) ?_ ?_
          · rintro _ _ m5 ⟨scr1, hL, hm5⟩
            sym => fsteps_nogrp; tactic => exact hStep scr1 m5 hL hm5
          · intro Jd hJd
            have hg01' : g0Bv.toNat ≤ g1Bv.toNat := by omega
            have hg1p' : g1Bv.toNat ≤ ps.p.toNat := by omega
            have hmGFull : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs
              scrCur out0 R m4 := by
              rw [← hRt] at hmGPack; unfold BwenDsOutMem BwenDsOutStruct.toWords at hmGPack
              unfold DsScrMem; simp only [hngNe, ↓reduceIte]; exact sep_cast hmGPack (by ac_rfl)
            fsplit_wp (ds_scr_dispatch_wp hAddHi hSubLo hSubHi hMulHi
              hSqrtHi hPure hScrCoord hMeta hvloL hvhiL hcnL hscrCurL
              hg01' hg1p' hmGFull (fun scr1 m1 hL hm1 => hJd () m1 ⟨scr1, hL, hm1⟩))
        · intro Jw hJw; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩
      · intro Jk hJk; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩
    · intro J1 hJ1; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩
  · intro J0 hJ0; sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩

private theorem dsScrMem_of_exit {scrPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {probPtr vloPtr vhiPtr cnPtr : BitVec 64}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scrCur : List (BitVec 8)}
    {out' : BwenDsOutStruct} {R Rexit : Mem 64 → Prop} {m : Mem 64}
    (hRexit : (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆
      array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R) = Rexit)
    (hm : (array (t := i8) scrPtr scrCur ⋆
      array64 outPtr [out'.D_lo, out'.P_hi, out'.gap_hi, out'.rad_hi,
        out'.tmp_lo, out'.tmp_hi, out'.inv_1mc_hi, out'.ct_hi, out'.eta_n,
        out'.partial_conj_hi, out'.partial_reg_hi, out'.pS4, out'.pA2_4,
        out'.pCacheVlo, out'.pCacheVhi, out'.pCacheCn, out'.pScreenOut,
        out'.screenBase, out'.certified, out'.screenedCount, out'.errCode] ⋆ Rexit) m) :
    (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
      array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scrCur ⋆ BwenDsOutMem outPtr out' ⋆ R) m := by
  rw [← hRexit] at hm
  unfold BwenDsOutMem BwenDsOutStruct.toWords
  exact sep_cast hm (by ac_rfl)

private theorem ds_scr_main_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ngBv : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {vloWs vhiWs cnWs : List (BitVec 64)} {scrBs : List (BitVec 8)}
    {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscrL : scrBs.length = ps.p.toNat)
    (hngToNat : ngBv.toNat = psEffNg ps)
    (hmU : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scrBs out0 R
      mem)
    (hQ : ∀ (cnt : BitVec 64) (scr' : List (BitVec 8)) (out' : BwenDsOutStruct) (m' : Mem 64),
      scr'.length = ps.p.toNat →
      out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
      out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
      out'.errCode = out0.errCode → out'.screenedCount = cnt →
      (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
        array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scr' ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
      Q (cnt, ()) m') :
    wp Γ Q X (dsScrMainLoopSub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps.p out0.rad_hi ngBv)
      mem := by
  unfold dsScrMainLoopSub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hEffLe : psEffNg ps ≤ ps.p.toNat := by
    unfold psEffNg; have hp1 := hMeta.2.2.1; have hngP := hMeta.2.2.2.2.1; split <;> omega
  refine wp_loop_inv (ts := [i64])
    (fun (g, ()) mG => g.toNat ≤ psEffNg ps ∧
      ∃ scrCur : List (BitVec 8), scrCur.length = ps.p.toNat ∧
        DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scrCur out0 R mG)
    (fun (g, ()) _ => psEffNg ps - g.toNat)
    (fun Jg hJg => by sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, scrBs, hscrL, hmU⟩)
    (fun Jg (g, ()) mG hinvG ihG => ?_)
  clear hmU
  rcases hinvG with ⟨hgLe, scrCur, hscrCurL, hmG⟩
  sym =>
    fsteps_nogrp
    · -- Loop body `g < ng`: dispatch to `ds_scr_grp_step_t1_wp` / `ds_scr_grp_step_t2_wp`
      ftactic =>
        have hgLt : g.toNat < psEffNg ps := by omega
        have hStepG : ∀ (scr1 : List (BitVec 8)) (m1 : Mem 64), scr1.length = ps.p.toNat →
            DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs scr1 out0 R
              m1 →
            Jg (g + 1#64, ()) m1 := fun scr1 m1 hL hm1 => by
          have hg1 : (g + 1#64).toNat = g.toNat + 1 := bv64_add1_toNat g (by omega)
          exact ihG (g + 1#64, ()) m1 (by dsimp only; rw [hg1]; omega) ⟨by rw [hg1]; omega, scr1,
            hL, hm1⟩
        by_cases hng0 : ps.nGroups = 0#64
        · fsplit_wp (ds_scr_grp_step_t1_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hPure hScrCoord
            hMeta hvloL hvhiL hcnL hscrCurL hng0 hmG hStepG)
        · fsplit_wp (ds_scr_grp_step_t2_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hPure hScrCoord
            hMeta hvloL hvhiL hcnL hscrCurL hng0 hgLt hmG hStepG)
    · -- Loop exit `g = ng`: final counting loop `while (j < p)`
      ftactic =>
        have hmExit : (array (t := i8) scrPtr scrCur ⋆
            array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
              out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n,
              out0.partial_conj_hi, out0.partial_reg_hi, out0.pS4, out0.pA2_4,
              out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
              out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
            (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
              array64 cnPtr cnWs ⋆ R)) mG := by
          have h := dsScrMem_iff.mp hmG
          unfold BwenDsOutMem BwenDsOutStruct.toWords at h; exact sep_cast h (by ac_rfl)
        clear hmG
        generalize hRexit : (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆
          array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R) = Rexit at hmExit
        refine wp_loop_inv_same (ts := [i64, i64])
          (fun (_, j, ()) => j.toNat ≤ ps.p.toNat)
          (fun (_, j, ()) => ps.p.toNat - j.toNat)
          (fun Jc hJc => by sym => fsteps_nogrp; tactic => exact Nat.zero_le _)
          (fun Jc (tot, j, ()) hinvC ihC => ?_)
        sym =>
          fsteps
          · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
          · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
          · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
          · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
          · tactic =>
              refine hQ tot scrCur { out0 with screenedCount := tot } _ hscrCurL
                rfl rfl rfl rfl rfl rfl rfl (dsScrMem_of_exit hRexit ?_)
              framecalc

private theorem dsScrMem_of_pack0 {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {vloWs vhiWs cnWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out' : BwenDsOutStruct} {R R0 : Mem 64 → Prop} {m : Mem 64}
    (hR0 : (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R) = R0)
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i8) scrPtr scrBs ⋆
      array64 outPtr [out'.D_lo, out'.P_hi, out'.gap_hi, out'.rad_hi,
        out'.tmp_lo, out'.tmp_hi, out'.inv_1mc_hi, out'.ct_hi, out'.eta_n,
        out'.partial_conj_hi, out'.partial_reg_hi, out'.pS4, out'.pA2_4,
        out'.pCacheVlo, out'.pCacheVhi, out'.pCacheCn, out'.pScreenOut,
        out'.screenBase, out'.certified, out'.screenedCount, out'.errCode] ⋆ R0) m) :
    (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
      array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scrBs ⋆ BwenDsOutMem outPtr out' ⋆ R) m := by
  rw [← hR0] at hm
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
  exact sep_cast hm (by ac_rfl)

public theorem bwen_ds_screen_cached_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec) :
    ∀ xs m Q X, bwenDsScreenCachedSpec xs m Q X →
      Func.wp Γ bwen_ds_screen_cached_body xs m Q X := by
  rintro ⟨probPtr, vloPtr, vhiPtr, cnPtr, scrPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, vloWs, vhiWs, cnWs, scrBs, out0, R, hm, hMeta, hvloL, hvhiL, hcnL, hscrL, hQ⟩
  unfold Func.wp bwen_ds_screen_cached_body
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hmPack0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i8) scrPtr scrBs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
        out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n,
        out0.partial_conj_hi, out0.partial_reg_hi, out0.pS4, out0.pA2_4,
        out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       (if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
             array (t := i32) ps.pGroupKind pb.gKindWs ⋆
             array64 ps.pGroupW pb.gWws) ⋆
       array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R)) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  generalize hR0 : (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ R) = R0 at hmPack0
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJret : J () mem := by
        apply hJ () mem
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [i64, i64])
              (fun (_, j, ()) => j.toNat ≤ ps.p.toNat)
              (fun (_, j, ()) => ps.p.toNat - j.toNat)
              (fun Jc hJc => by sym => fsteps_nogrp; tactic => exact Nat.zero_le _)
              (fun Jc (cnt, j, ()) hinvC ihC => ?_)
            sym =>
              fsteps
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic =>
                  refine hQ cnt scrBs { out0 with screenedCount := cnt } _ hscrL
                    rfl rfl rfl rfl rfl rfl rfl (dsScrMem_of_pack0 hR0 ?_)
                  framecalc
      clear hJ
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJng : ∀ ngBv : BitVec 64, ngBv.toNat = psEffNg ps → J (ngBv, ()) mem := by
            intro ngBv hngToNat
            apply hJ (ngBv, ()) mem
            clear hJret
            have hmU : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs
              scrBs out0 R mem := by
              rw [← hR0] at hmPack0; unfold DsScrMem; exact sep_cast hmPack0 (by ac_rfl)
            fsplit_wp (ds_scr_main_loop_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hPure hScrCoord
              hMeta hvloL hvhiL hcnL hscrL hngToNat hmU hQ)
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic =>
                have h0 : ps.nGroups = 0#64 := by assumption
                unfold psEffNg; simp [h0]
            · tactic =>
                have hne : ps.nGroups ≠ 0#64 := by assumption
                have hneN : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
                have hF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne hneN
                unfold psEffNg; simp [hF]

#assert_std3 bwen_ds_screen_cached_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ScreenCached
