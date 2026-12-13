/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2SolveCoreComp
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActive
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SolveEntry
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ValidateProb
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.SglBisectAlpha
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.RescaleDual
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CertScreen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CheckCert
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ParseAndEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotNormComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalUpperComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2DualLowerComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2RescaleCertComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2ElitIdentWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2SglIdentWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2BlockIdentWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SizingAndInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlasKernels
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrimalLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.MonotoneCcd
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlockCycleAndPins
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2FpKit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2PreNormRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglBisectRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2BlockRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SolveCore
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryPost
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2DualGapComp`: Tier-2 Arena Certified Termination & 55-Fn `ModuleOk`

Verifies:
1. `bwen_verified_solve_arena_t2_dual_gap_wp` (`bwenVerifiedSolveArenaT2DualGapSpec`):
**`hRun`-free**
   guaranteed `rc = 1#64` certification + `BwenVsolvBytesWitness` for `ELITIST_L12`, `GROUP_SGL`,
   `BWEN`, and heterogeneous Tier-2 block mixes under `T2.BudgetOk` (works for BOTH `enable_screen =
   1`
   and `enable_screen = 0` and ANY `aux` length `alen ≥ 0`!).
2. `bwenTier2DualGapModule_ok : ModuleOk bwenTier2DualGapEnv
Src.VerifiedSolver.bwenVerifiedSolverMod`:
   closed 55-function `ModuleOk` on the EXACT same `Src.VerifiedSolver.bwenVerifiedSolverMod` (`<=
   std3`,
   zero `maxHeartbeats` overrides, zero C0 edits)!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualGapComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.Checker
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.SglBisectAlpha
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CheckCert
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SizingAndInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.MonotoneCcd
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlockCycleAndPins
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.ArenaInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate hiding OpaqueFrame
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveEntry
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotNormComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualLowerComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2RescaleCertComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2ElitIdentWp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SglIdentWp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2BlockIdentWp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SolveCoreComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

local macro "clear_dead_joins" : tactic =>
  `(tactic| repeat first
    | clear ‹∀ (_ : PUnit) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val []) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bits 64]) (_ : Mem 64), _›)

/-! ## 1. `bwen_verified_solve_arena_t2_dual_gap_wp` (Guaranteed `rc = 1#64`, Zero `hRun`) -/

private c0_subexpr_slice! t2DgEntrySlice1 from bwen_verified_solve_arena_body at [] cut
  [k at [to_jnz 2, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0,
         to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
         to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF]]

private c0_subexpr_slice! t2DgEntryParseSlice from bwen_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0,
   to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
   to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF] cut
  [k at [to_call "bwen_vsolv_parse_prob_arena", callSkip 1, to_jnz 1, jnzT]]

private theorem t2Dg_entry_slices_eq (probPtr plen auxPtr alen workPtr wlen : Val i64) :
    bwen_verified_solve_arena_body Val Cont
      (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) =
      t2DgEntrySlice1 probPtr plen alen workPtr wlen (fun nW pW =>
        t2DgEntryParseSlice probPtr plen workPtr nW pW (fun pP cP sP =>
          postParseSub auxPtr alen workPtr wlen nW pW pP cP sP)) := rfl

private theorem t2Dg_ptrsAt_core_ne_zero {workPtr : BitVec 64} {n p ng wlen : Nat}
    {st : BwenVsolvStateStruct}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hneed : bwenVsolvWorkBytes n p ng ≤ wlen) (hnoWrap : workPtr.toNat + wlen < 2 ^ 64)
    (hptrs : VsolvPtrsAt workPtr n p ng st) :
    st.pBeta ≠ 0#64 ∧ st.pTheta ≠ 0#64 ∧ st.pWork2n ≠ 0#64 := by
  have hwb := bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hng
  rcases hptrs with ⟨hB, hT, _, _, _, _, _, hW, _, _, _⟩
  dsimp only [bwenOutHdrBytes, bwenAlign8] at hwb hB hT hW
  exact ⟨hB ▸ ptr_add_ne_zero (by omega) (by omega) hnoWrap,
         hT ▸ ptr_add_ne_zero (by omega) (by omega) hnoWrap,
         hW ▸ ptr_add_ne_zero (by omega) (by omega) hnoWrap⟩

private theorem t2Dg_and7_of_mod8 {x : BitVec 64} (h : x.toNat % 8 = 0) : (x &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; exact h

private theorem t2Dg_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {R RprobTail Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hEp : PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail true m3) :
    wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork true) m3 := by
  unfold epilogueSub
  rcases hEp with ⟨st2, sb2, hptrs2, hwf2P, hm3, hCert2, hConv2⟩
  obtain ⟨Rst2, hSt2⟩ := vsolv_open_hdr stPtrWork st2 sb2
  have hmEpOpen : (array64 workPtr zeroOutHdr ⋆ array64 stPtrWork (stWords st2) ⋆
      OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
        OpaqueFrame Rst2 ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m3 := by
    rw [hSt2] at hm3; exact sep_cast hm3 (by sep_perm [OpaqueFrame])
  dsimp only [zeroOutHdr, stWords] at hmEpOpen; clear hm3
  sym =>
    fsteps
    tactic =>
      refine (finish_solve_and_check
        (Q := fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m')
        (finalCert := true) hQ1 hwwsZ8 hpwsB hawsB
        hLayout hneedP hCfgW.1 hCfgW.2 hFromProbP hRevStateP hwf2P hptrs2 ?_
        hCert2 (fun hne => hConv2 (hPtrs.2.1 ▸ hne))) rfl
      dsimp only; rw [← hPtrs.1, ← hPtrs.2.1, ← hPtrs.2.2, hSt2]
      unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc

private theorem t2Dg_post_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)} {P : UnifiedProb}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb)
    (hdecP : decodeProbWords pws = some P) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP) (hValP : ValidatedProb psP pbP P)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hw2 : UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hm3 : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
      VsolvStateMem stPtrWork st2 sb2 ⋆
      (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m3) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork true) m3 :=
  post_solve_core_wp hScreen hPins hCheckVal hRefr hRescale hLayout hnM hpM hptrs2 hwf2P hm3
    (fun _ => ⟨P, hValP, hw2⟩)
    (fun _ P' hVal' => by
      have hEq : P' = P := by
        have h1 := decodeProbWords_of_parsed_validated_eq hLayout hVal'
        rw [hdecP, Option.some.injEq] at h1; exact h1.symm
      subst hEq; exact tier1SolveConverges_of_cert_validated hValP hw2)
    fun _ hEp =>
      t2Dg_epilogue_wp hQ1 hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW hPtrs hFromProbP hRevStateP hEp

private theorem t2Dg_post_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCoreT2DG : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreT2DualGapSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)} {P : UnifiedProb}
    (T2 : Tier2DualGapRegime P) {s0 : Fin P.effNg → Rat} {H0 : Rat}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg3 : BwenVsolvCfgStruct}
    {st1 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m2 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb)
    (hdecP : decodeProbWords pws = some P) (hawsB : bytes64 aws = ab)
    (hBudget : T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws))
    (hLayout : ParsedProbLayout probPtr pws psP pbP) (hValP : ValidatedProb psP pbP P)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hCfg3 : CfgAfterAux aws cfg3)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64) (hcfgNe : cfgPtrWork ≠ 0#64) (hstNe : stPtrWork ≠ 0#64)
    (hBne1 : st1.pBeta ≠ 0#64) (hTne1 : st1.pTheta ≠ 0#64) (hWne1 : st1.pWork2n ≠ 0#64)
    (hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1)
    (hwf0 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
      array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2) :
    wp Γ Q X (postInitSub auxPtr alen workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork) m2 := by
  unfold postInitSub
  have hPn : psP.n.toNat = P.n := hValP.1; have hPp : psP.p.toNat = P.p := hValP.2.1
  have hPng : psP.nGroups.toNat = P.ng := hValP.2.2.1
  let Rws : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => ∃ (cfgW : BwenVsolvCfgStruct) (sbW : VsolvBufs),
          CfgAfterAux aws cfgW ∧ VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW ∧
          (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
            array64 auxPtr aws ⋆ OpaqueFrame Rws) m)
        (fun _ mWS hWS => ?_) (fun _Jws hJws => ?_)
      rotate_left 1
      · have hpMax : bwenMaxDim = 1048576 := rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgeP : 24 + psP.p.toNat * 8 ≤ alen.toNat := by omega
              have hSpAux1 : array64 auxPtr aws =
                  (array64 auxPtr (aws.take 3) ⋆
                    array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                    array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat))) (aws.drop (3 +
                      psP.p.toNat))) := by
                rw [array64_split_at auxPtr aws 3 (by omega),
                  array64_split_at (auxPtr +
                    BitVec.ofNat 64 (8 * 3)) (aws.drop 3) psP.p.toNat (by simp; omega),
                  List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                  show 8 * 3 + 8 * psP.p.toNat = 8 * (3 + psP.p.toNat) by omega,
                  show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl]; sep_perm
              let cfgW1 : BwenVsolvCfgStruct := { cfg3 with warmStart := 1#32 }
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hm2S
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64])
                    (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                      ∃ betaWsL : List (BitVec 64), betaWsL.length = psP.p.toNat ∧
                        (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                          VsolvStateMem stPtrWork st1 { sb0 with betaWs := betaWsL } ⋆
                          array64 auxPtr aws ⋆ OpaqueFrame Rws) ml)
                    (fun (j, ()) _ => psP.p.toNat - j.toNat)
                    (fun J1 hJ1 => by
                      sym =>
                        fsteps_nogrp; tactic =>
                        refine ⟨Nat.zero_le _, sb0.betaWs, hwf0.1, ?_⟩
                        rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]; framecalc)
                    (fun J1 (j, ()) ml ⟨hjLe, betaWsL, hbL, hml⟩ ih1 => ?_)
                  obtain ⟨RstB, hStB⟩ := vsolv_split_beta stPtrWork st1 sb0
                  have hmlO : (array64 stPtrWork (stWords st1) ⋆ array64 st1.pBeta betaWsL ⋆
                      array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                      OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆ OpaqueFrame RstB ⋆
                        array64 auxPtr (aws.take 3) ⋆
                        array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat))) (aws.drop (3 +
                          psP.p.toNat)) ⋆
                        OpaqueFrame Rws)) ml := by
                    rw [hStB, hSpAux1] at hml; exact sep_cast hml (by sep_perm [OpaqueFrame])
                  dsimp only [stWords] at hmlO; clear hml
                  have hAuxL : ((aws.drop 3).take psP.p.toNat).length = psP.p.toNat := by
                    simp;
                    omega
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hjLt : j.toNat < psP.p.toNat := (by omega);
                        rw [bv64_add1_toNat j (by omega)]; omega
                    · tactic =>
                        have hjLt : j.toNat < psP.p.toNat := by omega
                        have hj1 := bv64_add1_toNat j (by omega)
                        refine ⟨by
                          rw [hj1];
                          omega,
                          betaWsL.set j.toNat (((aws.drop 3).take psP.p.toNat)[j.toNat]'(by omega)),
                          by simp [hbL], ?_⟩
                        rw [hStB, hSpAux1]; unfold OpaqueFrame at *; dsimp only [stWords] at *;
                          framecalc
                    · ftactic =>
                        let sbW1 : VsolvBufs := { sb0 with betaWs := betaWsL }
                        have hwfW1 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1
                          sbW1 := ⟨hbL, hwf0.2⟩
                        have hmlB : (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                          VsolvStateMem stPtrWork st1 sbW1 ⋆
                            array64 auxPtr aws ⋆ OpaqueFrame Rws) ml := by
                          rw [hStB, hSpAux1];
                            exact sep_cast hmlO (by sep_perm [OpaqueFrame, stWords])
                        clear hmlO
                        sym =>
                          fstep; fsteps_nogrp
                          · ftactic =>
                              have hgeN : 24 + psP.p.toNat * 8 + psP.n.toNat * 8 ≤
                                alen.toNat := by omega
                              have hSpAux2 : array64 auxPtr aws =
                                  (array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                    array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                                      ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
                                    array64 (auxPtr +
                                      BitVec.ofNat 64 (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                      (aws.drop (3 + psP.p.toNat + psP.n.toNat))) := by
                                rw [array64_split_at auxPtr aws (3 + psP.p.toNat) (by omega),
                                  array64_split_at _ (aws.drop (3 +
                                    psP.p.toNat)) psP.n.toNat (by simp; omega),
                                  List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                                  show 8 * (3 + psP.p.toNat) + 8 * psP.n.toNat =
                                    8 * (3 + psP.p.toNat + psP.n.toNat) by omega]
                                sep_perm
                              let cfgW2 : BwenVsolvCfgStruct := { cfgW1 with warmStart := 2#32 }
                              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hmlB
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_loop_inv (ts := [i64])
                                    (fun (i, ()) ml2 => i.toNat ≤ psP.n.toNat ∧
                                      ∃ thWsL : List (BitVec 64), thWsL.length = psP.n.toNat ∧
                                        (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                          VsolvStateMem stPtrWork st1 { sbW1 with thetaWs :=
                                            thWsL } ⋆
                                          array64 auxPtr aws ⋆ OpaqueFrame Rws) ml2)
                                    (fun (i, ()) _ => psP.n.toNat - i.toNat)
                                    (fun J2 hJ2 => by
                                      sym =>
                                        fsteps_nogrp; tactic =>
                                        refine ⟨Nat.zero_le _, sbW1.thetaWs, hwfW1.2.1, ?_⟩
                                        rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells];
                                          framecalc)
                                    (fun J2 (i, ()) ml2 ⟨hiLe, thWsL, hthL, hml2⟩ ih2 => ?_)
                                  obtain ⟨RstT, hStT⟩ := vsolv_split_theta stPtrWork st1 sbW1
                                  have hml2O : (array64 stPtrWork (stWords st1) ⋆
                                    array64 st1.pTheta thWsL ⋆
                                      array64 (auxPtr + 24#64 +
                                        psP.p * 8#64) ((aws.drop (3 +
                                        psP.p.toNat)).take psP.n.toNat) ⋆
                                      OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                        OpaqueFrame RstT ⋆
                                        array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                        array64 (auxPtr +
                                          BitVec.ofNat 64 (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                          (aws.drop (3 + psP.p.toNat + psP.n.toNat)) ⋆
                                            OpaqueFrame Rws)) ml2 := by
                                    rw [hStT, hSpAux2] at hml2;
                                      rw [aux_theta_base_eq auxPtr psP.p hpM]
                                    exact sep_cast hml2 (by sep_perm [OpaqueFrame])
                                  dsimp only [stWords] at hml2O; clear hml2
                                  have hAuxL2 : ((aws.drop (3 +
                                    psP.p.toNat)).take psP.n.toNat).length = psP.n.toNat := by
                                    simp;
                                    omega
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        have hiLt : i.toNat < psP.n.toNat := (by omega);
                                        rw [bv64_add1_toNat i (by omega)]; omega
                                    · tactic =>
                                        have hiLt : i.toNat < psP.n.toNat := by omega
                                        have hi1 := bv64_add1_toNat i (by omega)
                                        refine ⟨by
                                          rw [hi1];
                                          omega,
                                          thWsL.set i.toNat (((aws.drop (3 +
                                          psP.p.toNat)).take psP.n.toNat)[i.toNat]'(by omega)),
                                          by simp [hthL], ?_⟩
                                        rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
                                        unfold OpaqueFrame at *; dsimp only [stWords] at *;
                                          framecalc
                                    · tactic =>
                                        let sbW2 : VsolvBufs := { sbW1 with thetaWs := thWsL }
                                        have hwfW2 : VsolvBufsWf psP.n.toNat psP.p.toNat
                                          psP.nGroups.toNat st1 sbW2 :=
                                          ⟨hwfW1.1, hthL, hwfW1.2.2⟩
                                        refine ⟨cfgW2, sbW2, hCfg3, hwfW2, ?_⟩
                                        rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
                                        exact sep_cast hml2O (by sep_perm [OpaqueFrame, stWords])
                          · tactic => exact ⟨cfgW1, sbW1, hCfg3, hwfW1, hmlB⟩
          · tactic => exact ⟨cfg3, sb0, hCfg3, hwf0, hm2S⟩
      rcases hWS with ⟨cfgW, sbW, hCfgW, hwfW, hmWS⟩
      unfold OpaqueFrame Rws at hmWS
      have hmCore : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          VsolvStateMem stPtrWork st1 sbW ⋆
          (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS := by
        rw [← hAuxArrEq] at hmWS
        have hm1' : ((bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ emp) ⋆
            (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
              array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS := by
          rw [sep_emp]; exact sep_cast hmWS (by sep_perm)
        exact sep_cast (sep_mono (fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0)) hm1') (by sep_perm)
      clear hmWS
      sym =>
        fsteps
        ftactic =>
          have hMaxEffEq : (if cfgW.maxIters = 0#64 then 5000 else cfgW.maxIters.toNat) =
            vsolvEffMaxIters aws :=
            hCfgW.2
          refine head_wp_call (vs := (probPtrWork, cfgPtrWork, stPtrWork, ())) rfl
            (hCoreT2DG (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
              ⟨psP, pbP, P, T2, s0, H0, cfgW, st1, sbW, _, hmCore,
                hprobWorkNe, hcfgNe, hstNe, hBne1, hTne1, hWne1,
                hValP, hPn ▸ hPp ▸ hPng ▸ hwfW,
                hCfgW.1.symm ▸ hMaxEffEq.symm ▸ hBudget,
                fun st2 sb2 m3 hPtrs2 hwf2 hm3 _ _ hw2 => ?_⟩)
          have hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 :=
            vsolvPtrsAt_of_eq hptrs1 hPtrs2.1 hPtrs2.2.1 hPtrs2.2.2.1 hPtrs2.2.2.2.1
              hPtrs2.2.2.2.2.1 hPtrs2.2.2.2.2.2.1 hPtrs2.2.2.2.2.2.2.1 hPtrs2.2.2.2.2.2.2.2.1
              hPtrs2.2.2.2.2.2.2.2.2.1 hPtrs2.2.2.2.2.2.2.2.2.2.1 hPtrs2.2.2.2.2.2.2.2.2.2.2
          have hwf2P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2 :=
            hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hwf2
          dsimp only
          fsplit_wp (t2Dg_post_solve_wp hScreen hPins hCheckVal hRefr hRescale hQ1 hwwsZ8
            hpwsB hdecP hawsB hLayout hValP hnM hpM hneedP hCfgW hPtrs hFromProbP hRevStateP
            hptrs2 hwf2P hw2 hm3)

private theorem t2Dg_post_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCoreT2DG : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreT2DualGapSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)} {P : UnifiedProb}
    (T2 : Tier2DualGapRegime P) {s0 : Fin P.effNg → Rat} {H0 : Rat}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg0 : BwenVsolvCfgStruct}
    {st0 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwl : wlen.toNat = wb.length) (hwAl : (wlen &&& 7#64) = 0#64)
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb)
    (hdecP : decodeProbWords pws = some P) (hawsB : bytes64 aws = ab)
    (hBudget : T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws))
    (hNWw : workPtr.toNat + wb.length < 2 ^ 64) (hNWp : probPtr.toNat + pb.length < 2 ^ 64)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hn1 : 1 ≤ psP.n.toNat) (hnM : psP.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ psP.p.toNat) (hpM : psP.p.toNat ≤ bwenMaxDim) (hngP : psP.nGroups.toNat ≤
      psP.p.toNat)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64)
    (hwf0 : ∀ st : BwenVsolvStateStruct,
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm1 : (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
      (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
        BwenVsolvStateMem stPtrWork st0 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        bytes auxPtr ab ⋆ R)) m1) :
    wp Γ Q X (postParseSub auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork)
      m1 := by
  unfold postParseSub
  have hValP : ValidatedProb psP pbP P :=
    validatedProb_of_parsed_decode hLayout hdecP (hpwsB.symm ▸ hNWp)
  have ⟨_, hcfgWorkNe, hstWorkNe⟩ := vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneedP hNWw
  have hcfgNe : cfgPtrWork ≠ 0#64 := hPtrs.2.1.symm ▸ hcfgWorkNe
  have hstNe : stPtrWork ≠ 0#64 := hPtrs.2.2.symm ▸ hstWorkNe
  let Rblk6 : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆
    BwenVsolvStateMem stPtrWork st0 ⋆
    VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆ R
  have hmB6 : (cell64 cfgPtrWork cfg0.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg0.maxIters ⋆
      cell (t := i32) (cfgPtrWork + 16#64) cfg0.enableScreen ⋆
      cell (t := i32) (cfgPtrWork + 20#64) cfg0.checkFreq ⋆
      cell (t := i32) (cfgPtrWork + 24#64) cfg0.warmStart ⋆
      cell (t := i32) (cfgPtrWork + 28#64) cfg0.reserved ⋆
      array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m1 := by
    rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells, hAuxArrEq] at hm1
    unfold OpaqueFrame Rblk6; exact sep_cast hm1 (by sep_perm)
  clear hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m =>
          ∃ cfg1 : BwenVsolvCfgStruct, cfg1.tol = vsolvEffTolBits aws ∧ cfg1.maxIters = 5000#64 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg1 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ8 hJ8 => ?_) (fun _J8 hJ8 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge8 : (8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h1 : 1 ≤ aws.length := by change 8 ≤ alen.toNat at hge8; omega
              refine ⟨⟨aws.getD 0 0#64, 5000#64, 1#32, 10#32, 0#32, 0#32⟩, vsolv_eff_tol_ge8 h1,
                rfl, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells,
                GrindCheckers.Common.getD_eq_getElem aws 0 0#64 (by omega)]; framecalc
          · tactic =>
              have hlt8 : ¬(8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h0 : aws.length = 0 := by change ¬(8 ≤ alen.toNat) at hlt8; omega
              refine ⟨⟨vsolvDefaultTolBits, 5000#64, 1#32, 10#32, 0#32, 0#32⟩, vsolv_eff_tol_lt8 h0,
                rfl, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells];
                dsimp only [vsolvDefaultTolBits]; framecalc
      rcases hJ8 with ⟨cfg1, htol1, hmax1, hmJ8⟩
      rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hmJ8
      refine wp_join0
        (fun m => ∃ cfg2 : BwenVsolvCfgStruct, CfgAfterAux aws cfg2 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg2 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ16 hJ16 => ?_) (fun _J16 hJ16 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have hposN : (0 : BitVec 64).toNat < (aws[1]'(by omega)).toNat := by assumption
              have hpos : (0#64 : BitVec 64) < aws.getD 1 0#64 := by
                rw [← h1E, BitVec.lt_def];
                exact hposN
              refine ⟨{ cfg1 with maxIters := aws.getD 1 0#64 },
                ⟨htol1, vsolv_eff_max_ge16_pos _ h2 hpos rfl⟩, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells, ← h1E]; framecalc
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have h0 : aws.getD 1 0#64 = 0#64 := by
                have hn : (aws[1]'(by omega)).toNat ≤ 0 := by omega
                rw [← h1E]; apply BitVec.eq_of_toNat_eq; change (aws[1]'(by omega)).toNat = 0; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_ge16_zero cfg1 h2 h0 hmax1⟩, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]; exact hmJ8
          · tactic =>
              have hlt16 : ¬(16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have hlt2 : aws.length < 2 := by change ¬(16 ≤ alen.toNat) at hlt16; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_lt16 cfg1 hlt2 hmax1⟩, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]; exact hmJ8
      rcases hJ16 with ⟨cfg2, hCfg2, hmJ16⟩
      rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hmJ16
      refine wp_join0
        (fun m => ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ24 hJ24 => ?_) (fun _J24 hJ24 => ?_)
      rotate_left 1
      · sym =>
          fsteps_nogrp
          · ftactic =>
              have hge24 : (24 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h3 : 3 ≤ aws.length := by change 24 ≤ alen.toNat at hge24; omega
              have hMk : ∀ (e c : BitVec 32) m',
                  (cell64 cfgPtrWork cfg2.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg2.maxIters ⋆
                    cell (t := i32) (cfgPtrWork + 16#64) e ⋆ cell (t :=
                      i32) (cfgPtrWork + 20#64) c ⋆
                    cell (t := i32) (cfgPtrWork + 24#64) cfg2.warmStart ⋆ cell (t :=
                      i32) (cfgPtrWork + 28#64) cfg2.reserved ⋆
                    array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' →
                  ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
                    (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' :=
                fun e c _ hm' => ⟨⟨cfg2.tol, cfg2.maxIters, e, c, cfg2.warmStart, cfg2.reserved⟩,
                  ⟨hCfg2.1, hCfg2.2⟩, by
                    rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells];
                    exact sep_cast hm' (by sep_perm)⟩
              sym =>
                fsteps
                · tactic =>
                    exact hMk 1#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 1#32 cfg2.checkFreq _ (by framecalc)
                · tactic =>
                    exact hMk 0#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 0#32 cfg2.checkFreq _ (by framecalc)
          · tactic =>
              exact ⟨cfg2, hCfg2, by
                rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]
                exact hmJ16⟩
      rcases hJ24 with ⟨cfg3, hCfg3, hmJ24⟩
      unfold OpaqueFrame Rblk6 at hmJ24
      have hmInit : (BwenProbMem probPtrWork psP ⋆ BwenVsolvStateMem stPtrWork st0 ⋆
          (bytes probPtr pb ⋆ array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg3 ⋆
            VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
            array64 auxPtr aws ⋆ R)) mJ24 := sep_cast hmJ24 (by sep_perm)
      clear hmJ24
      sym =>
        fsteps
        ftactic =>
          refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
            (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
              ⟨fun h => by rcases h with h | h <;> contradiction,
               fun _ _ => ⟨psP, st0, _, hmInit, fun okI st1 m2 hm2 hCompI hokI => ?_⟩⟩)
          cases okI
          · exact absurd (hCompI hwAl hn1 hnM hp1 hpM hngP (by omega)) Bool.false_ne_true
          have hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 :=
            vsolvPtrsAt_of_initLayout (hokI rfl).2.2.2.2.2.2.2
          have ⟨hBne1, hTne1, hWne1⟩ :=
            t2Dg_ptrsAt_core_ne_zero hn1 hnM hp1 hpM hngP hneedP hNWw hptrs1
          let Rws : Mem 64 → Prop :=
            bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R
          have hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
              array64 auxPtr aws ⋆ OpaqueFrame Rws) m2 := by
            rw [vsolvStateMem_eq_of_ptrs hptrs1]; unfold OpaqueFrame Rws;
              exact sep_cast hm2 (by sep_perm)
          clear hm2
          sym =>
            fstep
            ftactic =>
              fsplit_wp (t2Dg_post_init_wp hCoreT2DG hScreen hPins hCheckVal hRefr hRescale T2
                hQ1 hwwsZ8 hpwsB hdecP hawsB hBudget hLayout hValP hnM hpM hneedP hAlenAws
                hAuxArrEq hCfg3 hPtrs hprobWorkNe hcfgNe hstNe hBne1 hTne1 hWne1 hptrs1
                (hwf0 st1) hToProb hFromProbP hRevStateP hm2S)

private theorem t2Dg_validate_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    {probPtr plen auxPtr alen workPtr wlen : Val i64} {mem : Mem 64}
    {pb ab wb : List UInt8} {Rm : Mem 64 → Prop}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ Rm) mem)
    (hpl : plen.toNat = pb.length) (hal : alen.toNat = ab.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hab60 : ab.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hpB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P) (haB : bytes64 aws = ab)
    (hNeed : bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length) (hw8 : wb.length % 8 = 0)
    (hK : ∀ (wws : List (BitVec 64)) (nW pW ngW : BitVec 64) (m0 : Mem 64),
      (wlen &&& 7#64) = 0#64 → (plen &&& 7#64) = 0#64 →
      wws.length = wb.length / 8 → 8 ≤ wws.length →
      alen.toNat = 8 * aws.length → bytes auxPtr ab = array64 auxPtr aws →
      1 ≤ nW.toNat → nW.toNat ≤ bwenMaxDim → 1 ≤ pW.toNat → pW.toNat ≤ bwenMaxDim →
      ngW.toNat ≤ pW.toNat → nW = pws.getD 2 0#64 → pW = pws.getD 3 0#64 → ngW = pws.getD 4 0#64 →
      bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤ wb.length →
      bytes probPtr pb =
        (array64 probPtr [pws.getD 0 0#64, pws.getD 1 0#64, nW, pW, ngW,
          pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          array64 (probPtr + 64#64) (pws.drop 8)) →
      (array64 probPtr [pws.getD 0 0#64, pws.getD 1 0#64, nW, pW, ngW,
        pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
        array64 (probPtr + 64#64) (pws.drop 8) ⋆ bytes auxPtr ab ⋆
        array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m0 →
      wp Γ Q X (k nW pW) m0) :
    wp Γ Q X (t2DgEntrySlice1 probPtr plen alen workPtr wlen k) mem := by
  unfold t2DgEntrySlice1
  have hd := decodeProbWords_some_dims hdecP
  have hwbEq := bwenVsolvWorkBytes_eq_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
    hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1
  dsimp only [bwenOutHdrBytes] at hwbEq
  have hwGe64 : ¬(wlen.toNat < 64) := by omega
  have hwAl : (wlen &&& 7#64) = 0#64 := t2Dg_and7_of_mod8 (by omega)
  have hpL : pb.length = 8 * pws.length := by rw [← hpB, bytes64_length_eq]
  have haL : ab.length = 8 * aws.length := by rw [← haB, bytes64_length_eq]
  have hpGe64 : ¬(plen.toNat < 64) := by have := hd.1; omega
  have hpAl : (plen &&& 7#64) = 0#64 := t2Dg_and7_of_mod8 (by omega)
  have haAl : (alen &&& 7#64) = 0#64 := t2Dg_and7_of_mod8 (by omega)
  obtain ⟨wws, hwwsL, hwwsB⟩ := GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmW8O⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64),
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) mem := by
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws, array64_split_at workPtr wws 8 hwwsGe8,
      list_take8_eq wws hwwsGe8] at hm
    unfold OpaqueFrame; exact sep_cast hm (by sep_perm)
  clear hm
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    ftactic =>
      clear_dead_joins
      refine wp_join0
        (fun m0 => (array64 workPtr zeroOutHdr ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆
            Rm)) m0)
        (fun _ m0 hm0 => ?_) (fun _Ja hJa => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
          · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
      clear_dead_joins
      have hpwsGe8 : 8 ≤ pws.length := hd.1
      have h8pws : 8 * pws.length ≤ 2 ^ 64 := by omega
      have h8aws : 8 * aws.length ≤ 2 ^ 64 := by omega
      have hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws := by
        rw [← haB, array64_eq_bytes auxPtr aws h8aws]
      have hSpP0 : bytes probPtr pb =
          (array64 probPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
            pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64,
            pws.getD 7 0#64] ⋆ array64 (probPtr + 64#64) (pws.drop 8)) := by
        rw [← hpB, ← array64_eq_bytes probPtr pws h8pws, array64_split_at probPtr pws 8 hpwsGe8,
          list_take8_eq pws hpwsGe8]
      let nW := pws.getD 2 0#64; let pW := pws.getD 3 0#64; let ngW := pws.getD 4 0#64
      have hmP8O : (array64 probPtr [pws.getD 0 0#64, pws.getD 1 0#64, nW, pW, ngW,
          pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
        OpaqueFrame (array64 (probPtr + 64#64) (pws.drop 8) ⋆ bytes auxPtr ab ⋆
          array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) m0 := by
        unfold OpaqueFrame at hm0 ⊢; rw [hSpP0] at hm0; dsimp only [nW, pW, ngW];
          exact sep_cast hm0 (by sep_perm)
      clear hm0
      sym =>
        fsteps
        ftactic =>
          clear_dead_joins
          have hmP8 : (array64 probPtr [pws.getD 0 0#64, pws.getD 1 0#64, nW, pW, ngW,
              pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
            array64 (probPtr + 64#64) (pws.drop 8) ⋆ bytes auxPtr ab ⋆
            array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m0 := by
            unfold OpaqueFrame at hmP8O; exact sep_cast hmP8O (by sep_perm)
          clear hmP8O
          refine head_wp_call (vs := (nW, pW, ngW, ())) rfl (hProbSz (nW, pW, ngW, ()) _ _ X ?_)
          dsimp only [bwenProbBytesSizeSpec]
          have hexpPLt := bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
          have hexpEq : BitVec.ofNat 64 (bwenProbBytesSize nW.toNat pW.toNat ngW.toNat) = plen := by
            apply BitVec.eq_of_toNat_eq
            rw [toNat_ofNat_lt64 (by omega), hpl]; dsimp only [nW, pW, ngW]
            rw [hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.2.2.2]; omega
          rw [hexpEq]
          sym =>
            fsteps
            ftactic =>
              refine head_wp_call (vs :=
                (nW, pW, ngW, ())) rfl (hWorkBytes (nW, pW, ngW, ()) _ _ X ?_)
              dsimp only [bwenVsolvWorkBytesSpec]
              let needNat := bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat
              have hneedLt := bwenVsolvWorkBytes_lt_2_60 nW.toNat pW.toNat ngW.toNat
              have hneedToNat : (BitVec.ofNat 64 needNat).toNat = needNat :=
                toNat_ofNat_lt64 (by omega)
              have hneedNe0 : BitVec.ofNat 64 needNat ≠ 0#64 := fun h0 => by
                have h0n : needNat = 0 := by rw [← hneedToNat, h0]; rfl
                dsimp only [needNat, nW, pW, ngW] at h0n; rw [hd.2.1, hd.2.2.1, hd.2.2.2.1] at h0n
                exact bwenVsolvWorkBytes_ne_zero_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
                  hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 h0n
              have hneedLeW : ¬(wlen.toNat < (BitVec.ofNat 64 needNat).toNat) := by
                rw [hneedToNat]; dsimp only [needNat, nW, pW, ngW];
                  rw [hd.2.1, hd.2.2.1, hd.2.2.2.1]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hK wws nW pW ngW m0 hwAl hpAl hwwsL hwwsGe8 (by omega) hAuxArrEq
                    (hd.2.1.symm ▸ hd.2.2.2.2.1) (hd.2.1.symm ▸ hd.2.2.2.2.2.1)
                    (hd.2.2.1.symm ▸ hd.2.2.2.2.2.2.1) (hd.2.2.1.symm ▸ hd.2.2.2.2.2.2.2.1)
                    (hd.2.2.1.symm ▸ hd.2.2.2.1.symm ▸ hd.2.2.2.2.2.2.2.2.1) rfl rfl rfl
                    (by rw [hneedToNat] at hneedLeW; omega) hSpP0 hmP8

private theorem t2Dg_parse_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    {probPtr plen auxPtr workPtr nW pW ngW : Val i64}
    {pb ab wb : List UInt8} {pws wws : List (BitVec 64)} {P : UnifiedProb}
    {Rm : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hpb60 : pb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hpAl : (plen &&& 7#64) = 0#64) (hwwsL : wws.length = wb.length / 8)
    (hw8 : wb.length % 8 = 0) (hwwsGe8 : 8 ≤ wws.length)
    (hpB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hNWw : workPtr.toNat + wb.length < 2 ^ 64)
    (hn1 : 1 ≤ nW.toNat) (hnM : nW.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pW.toNat) (hpM : pW.toNat ≤ bwenMaxDim) (hngP : ngW.toNat ≤ pW.toNat)
    (hnW : nW = pws.getD 2 0#64) (hpW : pW = pws.getD 3 0#64) (hngW : ngW = pws.getD 4 0#64)
    (hwGeNeed : bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤ wb.length)
    (hSpP0 : bytes probPtr pb =
      (array64 probPtr [pws.getD 0 0#64, pws.getD 1 0#64, nW, pW, ngW,
        pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
        array64 (probPtr + 64#64) (pws.drop 8)))
    (hmP8 : (array64 probPtr [pws.getD 0 0#64, pws.getD 1 0#64, nW, pW, ngW,
      pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
      array64 (probPtr + 64#64) (pws.drop 8) ⋆ bytes auxPtr ab ⋆
      array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m0)
    (hK : ∀ (psP : BwenProbStruct) (pbP : ProbBufs) (cfg0 : BwenVsolvCfgStruct)
      (st0 : BwenVsolvStateStruct) (sb0 : VsolvBufs)
      (probPtrWork cfgPtrWork stPtrWork : BitVec 64) (RprobTail Rtail : Mem 64 →
        Prop) (m1 : Mem 64),
      let wwsZ := zeroOutHdr ++ wws.drop 8
      wwsZ.length * 8 = wb.length → ParsedProbLayout probPtr pws psP pbP →
      psP.n = nW → psP.p = pW → psP.nGroups = ngW →
      EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat →
      probPtrWork ≠ 0#64 →
      (∀ st, VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0) →
      (∀ m', (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m' →
        (ProbMem probPtrWork psP pbP ⋆ RprobTail) m') →
      FromProbHyp probPtr workPtr pb psP pbP RprobTail →
      SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail →
      (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
          BwenVsolvStateMem stPtrWork st0 ⋆
          VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
          bytes auxPtr ab ⋆ Rm)) m1 →
      wp Γ Q X (k probPtrWork cfgPtrWork stPtrWork) m1) :
    wp Γ Q X (t2DgEntryParseSlice probPtr plen workPtr nW pW k) m0 := by
  unfold t2DgEntryParseSlice
  let wwsZ := zeroOutHdr ++ wws.drop 8
  have hwwsZL : wwsZ.length = wws.length := by dsimp only [wwsZ, zeroOutHdr]; simp; omega
  have hwwsZ8 : wwsZ.length * 8 = wb.length := by omega
  obtain ⟨hdrWs0, ps0, cfg0, st0, sb0, Rtail, hhdr0L, hwf0, hSlabFwd, hSlabRevRaw, hSlabRevState⟩ :=
    vsolv_work_slab_split (workPtr := workPtr) (wws :=
      wwsZ) hn1 hnM hp1 hpM hngP (by omega) (by omega)
  have hhdr0Eq : hdrWs0 = zeroOutHdr := by
    obtain ⟨wb2, hwb2L, hmWb2, htake2, _⟩ :=
      hSlabRevRaw hdrWs0 ps0 cfg0 st0 sb0 ((bytes64 wwsZ).At workPtr) hhdr0L (hwf0 st0)
        (hSlabFwd _ rfl)
    have hwbEq : wb2 = bytes64 wwsZ :=
      bytes_eq_of_at_eq (by rw [hwb2L, bytes64_length_eq]; omega) (by omega) hmWb2
    rw [hwbEq, bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at htake2
    exact bytes64_inj htake2.symm
  subst hhdr0Eq
  obtain ⟨probPtrWork, cfgPtrWork, stPtrWork, hPDef, hCDef, hSDef⟩ :
      ∃ pP cP sP : BitVec 64, EntryPtrs workPtr pP cP sP nW.toNat pW.toNat :=
        ⟨_, _, _, rfl, rfl, rfl⟩
  have hPtrsBv := vsolv_entry_ptrs_eq workPtr nW pW hpM
  have hProbAddrEq := hPtrsBv.1.trans hPDef.symm
  have hCfgAddrEq := hPtrsBv.2.1.trans hCDef.symm
  have hStAddrEq := hPtrsBv.2.2.1.trans hSDef.symm
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmSlab : (bytes probPtr pb ⋆ BwenProbMem probPtrWork ps0 ⋆
          (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
            BwenVsolvStateMem stPtrWork st0 ⋆
            VsolvWorkArraysMem workPtr nW.toNat pW.toNat ngW.toNat sb0 ⋆ Rtail ⋆
            bytes auxPtr ab ⋆ Rm)) m0 := by
        have hcomb : (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
            bytes workPtr (bytes64 wwsZ) := by
              rw [← array64_eq_bytes workPtr wwsZ (by omega), array64_append]; rfl
        have hmZ : (bytes workPtr (bytes64 wwsZ) ⋆ (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
          Rm)) m0 := by
          rw [← hcomb, hSpP0]; exact sep_cast hmP8 (by sep_perm)
        rw [hPDef, hCDef, hSDef]; exact sep_cast (sep_mono hSlabFwd hmZ) (by sep_perm)
      clear hmP8 hPtrsBv hSlabFwd
      refine head_wp_call (vs :=
        (probPtr, plen, probPtrWork, ())) (by simp only [vals, Arg.val, hProbAddrEq])
        (hParse (probPtr, plen, probPtrWork, ()) _ _ X
          ⟨pb, ps0, _, hmSlab, hpl, hpb60, fun okP psP m1 hm1 hCompP hokP => ?_⟩)
      cases okP
      · have hPneW : probPtrWork ≠ 0#64 :=
          hPDef ▸ (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hwGeNeed hNWw).1
        exact absurd (hCompP hPneW hpAl ⟨pws, P, hpB, hdecP⟩) Bool.false_ne_true
      obtain ⟨hprobWorkNe, pws', pbP, _, hpwsB', hLayout, _, _⟩ := hokP rfl
      have hpwsEq : pws' = pws := bytes64_inj (hpwsB'.trans hpB.symm)
      subst hpwsEq
      have hpsN : psP.n = nW := hLayout.2.2.2.2.1.trans hnW.symm
      have hpsP : psP.p = pW := hLayout.2.2.2.2.2.1.trans hpW.symm
      have hpsNg : psP.nGroups = ngW := hLayout.2.2.2.2.2.2.1.trans hngW.symm
      obtain ⟨RprobTail, hToProb, hFromProb⟩ := bwn1_probBuf_split (probOutPtr := probPtrWork) (R :=
        emp) hLayout
      have hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail := by
        intro m' hm'; rw [hpsN, hpsP] at hm' ⊢; rw [← hPDef] at hm' ⊢
        have h1 := hFromProb m' hm'; rwa [hpwsB'] at h1
      dsimp only [wp, Arg.val]; refine ⟨fun _ => ?_, fun h => nomatch h⟩
      rw [hStAddrEq, hCfgAddrEq, hProbAddrEq]
      exact hK psP pbP cfg0 st0 sb0 probPtrWork cfgPtrWork stPtrWork RprobTail Rtail m1
        hwwsZ8 hLayout hpsN hpsP hpsNg ⟨hpsN ▸ hpsP ▸ hPDef, hpsN ▸ hpsP ▸ hCDef,
          hpsN ▸ hpsP ▸ hSDef⟩
        hprobWorkNe (fun st => hpsN ▸ hpsP ▸ hpsNg ▸ hwf0 st) hToProb hFromProbP
        (by dsimp only; rw [hpsN, hpsP, hpsNg]; exact hSlabRevState) (by
          rw [hpsN, hpsP, hpsNg];
          exact hm1)

public section

/-- **`hRun`-Free Guaranteed `rc = 1#64` Tier-2 Dual-Gap Arena WP (`<= std3`, zero
`maxHeartbeats`):** -/
public theorem bwen_verified_solve_arena_t2_dual_gap_wp (Γ : Env)
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCoreT2DG : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreT2DualGapSpec) :
    ∀ xs m Q X, bwenVerifiedSolveArenaT2DualGapSpec xs m Q X →
      Func.wp Γ bwen_verified_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, Rm, hm, hpl, hal, hwl, hpb60, hab60, hwb60,
      pws, aws, P, T2, s0, H0, hpB, hdecP, haB, hNeed, hw8, hNWw, hNWp, hBudget, hQ⟩
  have hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb Rm
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m') :=
    fun rc wb' m' hwbL _ hm' hCert _ _ hrc1 => hrc1 ▸ hQ wb' m' hwbL hm' (hCert hrc1)
  refine func_wp_eq (t2Dg_entry_slices_eq probPtr plen auxPtr alen workPtr wlen) ?_
  exact t2Dg_validate_slice_wp hProbSz hWorkBytes hm hpl hal hwl hpb60 hab60 hwb60
    hpB hdecP haB hNeed hw8
    fun wws nW pW ngW m0 hwAl hpAl hwwsL hwwsGe8 hAlenAws hAuxArrEq
        hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8 =>
      t2Dg_parse_slice_wp hParse hpl hpb60 hwb60 hpAl hwwsL hw8 hwwsGe8 hpB hdecP hNWw
        hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8
        fun psP pbP cfg0 st0 sb0 probPtrWork cfgPtrWork stPtrWork RprobTail Rtail m1
            hwwsZ8 hLayout hpsN hpsP hpsNg hPtrs hprobWorkNe hwf0 hToProb hFromProbP
            hRevStateP hm1 => by
          rw [← hpsN, ← hpsP]
          exact t2Dg_post_parse_wp hInit hCoreT2DG hScreen hPins hCheckVal hRefr hRescale T2
            hQ1 hwl hwAl hwwsZ8 hpB hdecP haB hBudget hNWw hNWp hLayout
            (hpsN ▸ hn1) (hpsN ▸ hnM) (hpsP ▸ hp1) (hpsP ▸ hpM)
            (hpsNg ▸ hpsP ▸ hngP) (hpsN ▸ hpsP ▸ hpsNg ▸ hwGeNeed)
            hAlenAws hAuxArrEq hPtrs hprobWorkNe hwf0 hToProb hFromProbP hRevStateP hm1

/-! ## 2. Closed 55-Function Tier-2 Dual-Gap `ModuleOk` (`bwenTier2DualGapModule_ok`) -/

@[expose] public def t2DgIv64Specs : List SpecEntry :=
  [⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩,
   ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩,
   ⟨"f64_add_lo", [f64, f64], [f64], specOr f64AddLoSpec f64AddLoCompSpec, true⟩,
   ⟨"f64_add_hi", [f64, f64], [f64], specOr f64AddHiTier2Spec f64AddHiTightSpec, true⟩,
   ⟨"f64_sub_lo", [f64, f64], [f64], specOr f64SubLoTier2Spec f64SubLoCompSpec, true⟩,
   ⟨"f64_sub_hi", [f64, f64], [f64], specOr f64SubHiSpec f64SubHiCompSpec, true⟩,
   ⟨"f64_mul_lo", [f64, f64], [f64],
     specOr (specOr f64MulLoSpec f64MulLoCompSpec) f64MulLoShrinkSpec, true⟩,
   ⟨"f64_mul_hi", [f64, f64], [f64], specOr f64MulHiTier2Spec f64MulHiTightSpec, true⟩,
   ⟨"f64_div_lo", [f64, f64], [f64], specOr f64DivLoSpec f64DivLoCompSpec, true⟩,
   ⟨"f64_div_hi", [f64, f64], [f64], specOr f64DivHiTier2Spec f64DivHiCompSpec, true⟩,
   ⟨"f64_sqrt_lo", [f64], [f64], f64SqrtLoSpec, true⟩,
   ⟨"f64_sqrt_hi", [f64], [f64],
     specOr (specOr f64SqrtHiTier2Spec f64SqrtHiCompSpec) f64SqrtHiDetTightSpec, true⟩,
   ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], specOr ivDotF64Spec ivDotF64CompSpec, true⟩,
   ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec,
     true⟩,
   ⟨"iv_dot_norm_f64", [i64, i64, i64, f64, i64, i64], [.bool], ivDotNormF64Spec, true⟩,
   ⟨"iv_dot_and_norm_f64", [i64, i64, i64, i64, i64], [.bool],
     specOr ivDotAndNormF64Spec ivDotAndNormF64CompSpec, true⟩,
   ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64],
     specOr ivNormDotErrHiSpec ivNormDotErrHiCompSpec, true⟩,
   ⟨"iv_norm_enclose_pair", [f64, f64, f64, i64, i64], [.bool],
     specOr ivNormEnclosePairSpec ivNormEnclosePairT2CompSpec, true⟩]

@[expose] public def t2DgCheckerCoreSpecs : List SpecEntry :=
  [⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64], bwenProbBytesSizeSpec, true⟩,
   ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩,
   ⟨"bwen_half_conj_hi", [f64, f64, f64, f64], [f64],
     specOr bwenHalfConjHiSpec bwenHalfConjHiCompSpec, true⟩,
   ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64],
     specOr bwenCoordConjHiPSpec bwenCoordConjHiPGenCompSpec, true⟩,
   ⟨"bwen_group_is_pure", [i64, i64, i64], [.bool],
     specOr bwenGroupIsPureSpec bwenGroupIsPureT2CompSpec, true⟩,
   ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool],
     specOr bwenPrimalUpperSpec bwenPrimalUpperT2CompSpec, true⟩,
   ⟨"bwen_group_conj_hi", [i64, i64, i64, i64, i64, f64], [f64],
     specOr bwenGroupConjHiSpec bwenGroupConjHiT2CompSpec, true⟩,
   ⟨"bwen_dual_lower", [i64, i64, i64, i64], [.bool],
     specOr bwenDualLowerSpec bwenDualLowerT2CompSpec, true⟩]

@[expose] public def t2DgCheckerEntrySpecs : List SpecEntry :=
  [⟨"bwen_sgl_term_sq", [f64, f64, f64, f64, f64], [f64], bwenSglTermSqSpec, true⟩,
   ⟨"bwen_sgl_bisect_alpha", [i64, i64, i64, f64, i64], [f64], bwenSglBisectAlphaSpec, true⟩,
   ⟨"bwen_rescale_kaczmarz_project", [i64, i64, i64], [],
     specOr bwenRescaleKaczmarzProjectSpec bwenRescaleKaczmarzT2CompSpec, true⟩,
   ⟨"bwen_rescale_compute_alpha", [i64, i64, i64], [f64],
     specOr bwenRescaleComputeAlphaSpec bwenRescaleComputeAlphaT2CompSpec, true⟩,
   ⟨"bwen_rescale_dual_for_beta", [i64, i64, i64, i64, i64], [.bool],
     specOr bwenRescaleDualForBetaSpec bwenRescaleDualForBetaT2CompSpec, true⟩,
   ⟨"bwen_rescale_dual", [i64, i64, i64, i64], [.bool], bwenRescaleDualSpec, true⟩,
   ⟨"bwen_check_cert_validated", [i64, i64, i64, f64, i64, i64], [.bool],
     specOr bwenCheckCertValidatedSpec bwenCheckCertValidatedT2CompSpec, true⟩,
   ⟨"bwen_check_cert", [i64, i64, i64, f64, i64, i64], [.bool], bwenCheckCertSpec, true⟩,
   ⟨"bwen_cert_screen", [i64, i64, i64, i64, i64], [i64], bwenCertScreenSpec, true⟩,
   ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩,
   ⟨"bwen_check_work_bytes", [i64], [i64], bwenCheckWorkBytesSpec, true⟩,
   ⟨"bwen_finalize_gap", [f64, f64, i64], [.bool], bwenFinalizeGapSpec, true⟩,
   ⟨"bwen_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], bwenCheckBytesSpec, true⟩]

@[expose] public def t2DgSolverSpecs : List SpecEntry :=
  [⟨"bwen_vsolv_work_bytes", [i64, i64, i64], [i64], bwenVsolvWorkBytesSpec, true⟩,
   ⟨"bwen_vsolv_dot", [i64, i64, i64], [f64], bwenVsolvDotSpec, true⟩,
   ⟨"bwen_vsolv_axpy", [i64, i64, f64, i64], [], bwenVsolvAxpySpec, true⟩,
   ⟨"bwen_vsolv_refresh_residual", [i64, i64, i64], [], bwenVsolvRefreshResidualSpec, true⟩,
   ⟨"bwen_vsolv_primal_lower", [i64, i64, i64], [f64], bwenVsolvPrimalLowerSpec, true⟩,
   ⟨"bwen_vsolv_precompute_norms", [i64, i64], [.bool], bwenVsolvPrecomputeNormsTier2Spec, true⟩,
   ⟨"bwen_vsolv_monotone_ccd_cycle", [i64, i64, i64, i64], [f64], bwenVsolvMonotoneCcdCycleSpec,
     true⟩,
   ⟨"bwen_vsolv_update_group_elitist", [i64, i64, i64], [f64],
     specOr bwenVsolvUpdateGroupElitistRateSpec bwenVsolvUpdateGroupElitistIdentSpec, true⟩,
   ⟨"bwen_vsolv_sgl_bisect_t", [i64, i64, i64, f64, f64], [f64], bwenVsolvSglBisectTRateSpec, true⟩,
   ⟨"bwen_vsolv_update_group_sgl", [i64, i64, i64], [f64],
     specOr bwenVsolvUpdateGroupSglRateSpec bwenVsolvUpdateGroupSglZeroSpec, true⟩,
   ⟨"bwen_vsolv_monotone_block_cycle", [i64, i64], [f64],
     specOr bwenVsolvMonotoneBlockCycleTier2Spec bwenVsolvMonotoneBlockCycleT2IdentSpec, true⟩,
   ⟨"bwen_vsolv_apply_screen_pins", [i64, i64], [.bool], bwenVsolvApplyScreenPinsSpec, true⟩,
   ⟨"bwen_vsolv_init_state", [i64, i64, i64, i64], [.bool], bwenVsolvInitStateSpec, true⟩,
   ⟨"bwen_vsolv_safeguarded_start", [i64, i64, i64], [.bool], bwenVsolvSafeguardedStartTier2Spec,
     true⟩,
   ⟨"bwen_vsolv_solve_core", [i64, i64, i64], [.bool],
     specOr bwenVsolvSolveCoreTier2Spec bwenVsolvSolveCoreT2DualGapSpec, true⟩,
   ⟨"bwen_vsolv_parse_prob_arena", [i64, i64, i64], [.bool], bwenVsolvParseProbArenaSpec, true⟩,
   ⟨"bwen_vsolv_init_state_arena", [i64, i64, i64, i64], [.bool], bwenVsolvInitStateArenaSpec,
     true⟩,
   ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     specOr bwenVerifiedSolveArenaTier2Spec bwenVerifiedSolveArenaT2DualGapSpec, true⟩,
   ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenVsolvSolveAndCheckBytesTier2Spec, true⟩]

@[expose] public def t2DgCheckerSpecs : List SpecEntry :=
  t2DgIv64Specs ++ t2DgCheckerCoreSpecs ++ t2DgCheckerEntrySpecs

@[expose] public def bwenTier2DualGapSpecs : List SpecEntry :=
  t2DgCheckerSpecs ++ t2DgSolverSpecs

@[expose] public def bwenTier2DualGapEnv : Env :=
  Env.ofTable bwenTier2DualGapSpecs

public theorem t2DgIv64Specs_sigs : t2DgIv64Specs.map SpecEntry.sig = iv64Fns.map Fn.sig := rfl
public theorem t2DgCheckerCoreSpecs_sigs : t2DgCheckerCoreSpecs.map SpecEntry.sig =
  checkerCoreFns.map Fn.sig := rfl
public theorem t2DgCheckerEntrySpecs_sigs : t2DgCheckerEntrySpecs.map SpecEntry.sig =
  checkerEntryFns.map Fn.sig := rfl
public theorem t2DgSolverSpecs_sigs : t2DgSolverSpecs.map SpecEntry.sig =
  verifiedSolverFns.map Fn.sig := rfl

public theorem t2DgCheckerSpecs_sigs :
    t2DgCheckerSpecs.map SpecEntry.sig = Src.Checker.bwenCheckerMod.fns.map Fn.sig := by
  rw [bwenCheckerFns_eq]
  simp only [t2DgCheckerSpecs, List.map_append, t2DgIv64Specs_sigs,
    t2DgCheckerCoreSpecs_sigs, t2DgCheckerEntrySpecs_sigs]

public theorem bwenTier2DualGapSpecs_sigs :
    bwenTier2DualGapSpecs.map SpecEntry.sig =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.sig := by
  rw [bwenVerifiedSolverFns_eq]
  simp only [bwenTier2DualGapSpecs, List.map_append, t2DgCheckerSpecs_sigs, t2DgSolverSpecs_sigs]

public theorem bwenTier2DualGapSpecs_names :
    bwenTier2DualGapSpecs.map SpecEntry.name =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenTier2DualGapSpecs_sigs

private theorem t2DgIv64Cert : SegCert [] iv64Fns t2DgIv64Specs := by
  intro Γ _ hSat
  has_spec hUp : "f64_next_up", f64NextUpSpec from hSat in t2DgIv64Specs
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hSat in t2DgIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiTier2Spec f64AddHiTightSpec) from hSat in t2DgIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoTier2Spec f64SubLoCompSpec) from hSat in t2DgIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiTier2Spec f64MulHiTightSpec) from hSat in t2DgIv64Specs
  has_spec hDivHiC : "f64_div_hi",
    (specOr f64DivHiTier2Spec f64DivHiCompSpec) from hSat in t2DgIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr (specOr f64SqrtHiTier2Spec f64SqrtHiCompSpec) f64SqrtHiDetTightSpec) from hSat in
      t2DgIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hSat in t2DgIv64Specs
  has_spec hNormErrC : "iv_norm_dot_err_hi",
    (specOr ivNormDotErrHiSpec ivNormDotErrHiCompSpec) from hSat in t2DgIv64Specs
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec := fun xs m Q X h =>
    has_of_specOr_left hAddHiC xs m Q X (f64AddHiTier2Spec_implies h)
  have hAddHiComp : Γ.Has "f64_add_hi" f64AddHiCompSpec :=
    f64AddHiComp_of_tight (has_of_specOr_right hAddHiC)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec := fun xs m Q X h =>
    has_of_specOr_left hSubLoC xs m Q X (f64SubLoTier2Spec_implies h)
  have hSubLoComp := has_of_specOr_right hSubLoC
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec := fun xs m Q X h =>
    has_of_specOr_left hMulHiC xs m Q X (f64MulHiTier2Spec_implies h)
  have hMulHiComp : Γ.Has "f64_mul_hi" f64MulHiCompSpec :=
    f64MulHiComp_of_tight (has_of_specOr_right hMulHiC)
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec := fun xs m Q X h =>
    has_of_specOr_left hDivHiC xs m Q X (f64DivHiTier2Spec_implies h)
  have hDivHiComp := has_of_specOr_right hDivHiC
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec := fun xs m Q X h =>
    has_of_specOr_left (has_of_specOr_left hSqrtHiC) xs m Q X (f64SqrtHiTier2Spec_implies h)
  have hSqrtHiComp := has_of_specOr_right (has_of_specOr_left hSqrtHiC)
  have hDot := has_of_specOr_left hDotC; have hDotComp := has_of_specOr_right hDotC
  have hNormErr := has_of_specOr_left hNormErrC; have hNormErrComp := has_of_specOr_right hNormErrC
  exact ⟨SpecEntry.Impl.of (f64_next_up_wp Γ),
    SpecEntry.Impl.of (f64_next_dn_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr (f64_add_lo_wp Γ hDn) (f64_add_lo_comp_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_add_hi_tier2_wp Γ hUp) (f64_add_hi_tight_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (f64_sub_lo_tier2_wp Γ hDn) (f64_sub_lo_comp_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_sub_hi_wp Γ hUp) (f64_sub_hi_comp_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (impl_of_specOr (f64_mul_lo_wp Γ hDn)
      (f64_mul_lo_comp_wp Γ hDn))
      (f64_mul_lo_shrink_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_mul_hi_tier2_wp Γ hUp) (f64_mul_hi_tight_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (f64_div_lo_wp Γ hDn) (f64_div_lo_comp_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_div_hi_tier2_wp Γ hUp) (f64_div_hi_comp_wp Γ hUp)),
    SpecEntry.Impl.of (f64_sqrt_lo_wp Γ hDn),
    SpecEntry.Impl.of (impl_of_specOr (impl_of_specOr (f64_sqrt_hi_tier2_wp Γ hUp)
      (f64_sqrt_hi_comp_wp Γ hUp))
      (f64_sqrt_hi_det_tight_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (iv_dot_f64_wp Γ hAddHi hSubLo hMulHi hDivHi)
      (iv_dot_f64_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (iv_norm2_sq_f64_wp Γ hDot) (iv_norm2_sq_f64_comp_wp Γ
      hDotComp)),
    SpecEntry.Impl.of (iv_dot_norm_f64_wp Γ hAddHi hSubLo),
    SpecEntry.Impl.of (impl_of_specOr (iv_dot_and_norm_f64_wp Γ) (iv_dot_and_norm_f64_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr (iv_norm_dot_err_hi_wp Γ hAddHi hMulHi hSqrtHi)
      (iv_norm_dot_err_hi_comp_wp Γ hAddHiComp hMulHiComp hSqrtHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (iv_norm_enclose_pair_wp Γ hAddHi hSubLo hNormErr)
      (iv_norm_enclose_pair_t2_comp_wp Γ hSubLoComp hAddHiComp hNormErrComp)),
    trivial⟩

private theorem t2DgCheckerCoreCert : SegCert t2DgIv64Specs checkerCoreFns
  t2DgCheckerCoreSpecs := by
  intro Γ hIv hSat
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in t2DgIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiTier2Spec f64AddHiTightSpec) from hIv in t2DgIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoTier2Spec f64SubLoCompSpec) from hIv in t2DgIv64Specs
  has_spec hSubHiC : "f64_sub_hi", (specOr f64SubHiSpec f64SubHiCompSpec) from hIv in t2DgIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr (specOr f64MulLoSpec f64MulLoCompSpec) f64MulLoShrinkSpec) from hIv in t2DgIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiTier2Spec f64MulHiTightSpec) from hIv in t2DgIv64Specs
  has_spec hDivLoC : "f64_div_lo", (specOr f64DivLoSpec f64DivLoCompSpec) from hIv in t2DgIv64Specs
  has_spec hDivHiC : "f64_div_hi",
    (specOr f64DivHiTier2Spec f64DivHiCompSpec) from hIv in t2DgIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr (specOr f64SqrtHiTier2Spec f64SqrtHiCompSpec) f64SqrtHiDetTightSpec) from hIv in
    t2DgIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hIv in t2DgIv64Specs
  has_spec hNormC : "iv_norm2_sq_f64",
    (specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec) from hIv in t2DgIv64Specs
  has_spec hDotNormC : "iv_dot_and_norm_f64",
    (specOr ivDotAndNormF64Spec ivDotAndNormF64CompSpec) from hIv in t2DgIv64Specs
  has_spec hEncPairC : "iv_norm_enclose_pair",
    (specOr ivNormEnclosePairSpec ivNormEnclosePairT2CompSpec) from hIv in t2DgIv64Specs
  has_spec hHalfC : "bwen_half_conj_hi",
    (specOr bwenHalfConjHiSpec bwenHalfConjHiCompSpec) from hSat in t2DgCheckerCoreSpecs
  has_spec hCoordC : "bwen_coord_conj_hi_p",
    (specOr bwenCoordConjHiPSpec bwenCoordConjHiPGenCompSpec) from hSat in t2DgCheckerCoreSpecs
  has_spec hPureC : "bwen_group_is_pure",
    (specOr bwenGroupIsPureSpec bwenGroupIsPureT2CompSpec) from hSat in t2DgCheckerCoreSpecs
  has_spec hGrpConjC : "bwen_group_conj_hi",
    (specOr bwenGroupConjHiSpec bwenGroupConjHiT2CompSpec) from hSat in t2DgCheckerCoreSpecs
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec := fun xs m Q X h =>
    has_of_specOr_left hAddHiC xs m Q X (f64AddHiTier2Spec_implies h)
  have hAddHiT := has_of_specOr_right hAddHiC
  have hAddHiComp : Γ.Has "f64_add_hi" f64AddHiCompSpec := f64AddHiComp_of_tight hAddHiT
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec := fun xs m Q X h =>
    has_of_specOr_left hSubLoC xs m Q X (f64SubLoTier2Spec_implies h)
  have hSubLoComp := has_of_specOr_right hSubLoC
  have hSubHi := has_of_specOr_left hSubHiC; have hSubHiComp := has_of_specOr_right hSubHiC
  have hMulLo := has_of_specOr_left (has_of_specOr_left hMulLoC)
  have hMulLoComp := has_of_specOr_right (has_of_specOr_left hMulLoC)
  have hMulLoSh := has_of_specOr_right hMulLoC
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec := fun xs m Q X h =>
    has_of_specOr_left hMulHiC xs m Q X (f64MulHiTier2Spec_implies h)
  have hMulHiT := has_of_specOr_right hMulHiC
  have hMulHiComp : Γ.Has "f64_mul_hi" f64MulHiCompSpec := f64MulHiComp_of_tight hMulHiT
  have hDivLo := has_of_specOr_left hDivLoC; have hDivLoComp := has_of_specOr_right hDivLoC
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec := fun xs m Q X h =>
    has_of_specOr_left hDivHiC xs m Q X (f64DivHiTier2Spec_implies h)
  have hDivHiComp := has_of_specOr_right hDivHiC
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec := fun xs m Q X h =>
    has_of_specOr_left (has_of_specOr_left hSqrtHiC) xs m Q X (f64SqrtHiTier2Spec_implies h)
  have hSqrtHiComp := has_of_specOr_right (has_of_specOr_left hSqrtHiC)
  have hSqrtHiDet := has_of_specOr_right hSqrtHiC
  have hDot := has_of_specOr_left hDotC; have hDotComp := has_of_specOr_right hDotC
  have hNorm := has_of_specOr_left hNormC; have hNormComp := has_of_specOr_right hNormC
  have hDotNorm := has_of_specOr_left hDotNormC; have hDotNormComp := has_of_specOr_right hDotNormC
  have hEncPair := has_of_specOr_left hEncPairC; have hEncPairT2 := has_of_specOr_right hEncPairC
  have hHalf := has_of_specOr_left hHalfC; have hHalfComp := has_of_specOr_right hHalfC
  have hCoord := has_of_specOr_left hCoordC; have hCoordGen := has_of_specOr_right hCoordC
  have hPure := has_of_specOr_left hPureC; have hPureT2 := has_of_specOr_right hPureC
  have hGrpConj := has_of_specOr_left hGrpConjC; have hGrpConjT2 := has_of_specOr_right hGrpConjC
  exact ⟨SpecEntry.Impl.of (bwen_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_validate_prob_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr (bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi)
      (bwen_half_conj_hi_comp_wp Γ hSubHiComp hMulLoComp hMulHiComp hDivHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_coord_conj_hi_p_wp Γ hSubHi hHalf)
      (bwen_coord_conj_hi_p_gen_comp_wp Γ hSubHiComp hHalfComp)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_group_is_pure_wp Γ) (bwen_group_is_pure_t2_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi
      hDotNorm)
      (bwen_primal_upper_t2_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp hSqrtHiComp
        hDotNormComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_group_conj_hi_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hSqrtHi hDot
        hDotNorm hEncPair hCoord hPure)
      (bwen_group_conj_hi_t2_comp_wp Γ hDn hAddHiT hSubLoComp hSubHiComp hMulLoComp hMulLoSh hMulHiT
        hDivLoComp hDivHiComp hSqrtHiDet hDotComp hDotNormComp hEncPairT2 hCoordGen hPureT2)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_dual_lower_wp Γ hAddHi hSubLo hMulHi hSqrtHi hDot hNorm
      hGrpConj)
      (bwen_dual_lower_t2_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hSqrtHiComp hDotComp hNormComp
        hGrpConjT2)),
    trivial⟩

private theorem t2DgCheckerEntryCert :
    SegCert (t2DgIv64Specs ++ t2DgCheckerCoreSpecs) checkerEntryFns t2DgCheckerEntrySpecs := by
  intro Γ hDeps hSat
  have hIv := hDeps.left; have hCore := hDeps.right
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in t2DgIv64Specs
  has_spec hAddLoC : "f64_add_lo", (specOr f64AddLoSpec f64AddLoCompSpec) from hIv in t2DgIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiTier2Spec f64AddHiTightSpec) from hIv in t2DgIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoTier2Spec f64SubLoCompSpec) from hIv in t2DgIv64Specs
  has_spec hSubHiC : "f64_sub_hi", (specOr f64SubHiSpec f64SubHiCompSpec) from hIv in t2DgIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr (specOr f64MulLoSpec f64MulLoCompSpec) f64MulLoShrinkSpec) from hIv in t2DgIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiTier2Spec f64MulHiTightSpec) from hIv in t2DgIv64Specs
  has_spec hDivLoC : "f64_div_lo", (specOr f64DivLoSpec f64DivLoCompSpec) from hIv in t2DgIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr (specOr f64SqrtHiTier2Spec f64SqrtHiCompSpec) f64SqrtHiDetTightSpec) from hIv in
    t2DgIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hIv in t2DgIv64Specs
  has_spec hSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCore in t2DgCheckerCoreSpecs
  has_spec hValidate : "bwen_validate_prob", bwenValidateProbSpec from hCore in t2DgCheckerCoreSpecs
  has_spec hPureC : "bwen_group_is_pure",
    (specOr bwenGroupIsPureSpec bwenGroupIsPureT2CompSpec) from hCore in t2DgCheckerCoreSpecs
  has_spec hPrimalC : "bwen_primal_upper",
    (specOr bwenPrimalUpperSpec bwenPrimalUpperT2CompSpec) from hCore in t2DgCheckerCoreSpecs
  has_spec hDualC : "bwen_dual_lower",
    (specOr bwenDualLowerSpec bwenDualLowerT2CompSpec) from hCore in t2DgCheckerCoreSpecs
  has_spec hSglTerm : "bwen_sgl_term_sq", bwenSglTermSqSpec from hSat in t2DgCheckerEntrySpecs
  has_spec hBisect : "bwen_sgl_bisect_alpha",
    bwenSglBisectAlphaSpec from hSat in t2DgCheckerEntrySpecs
  has_spec hKaczC : "bwen_rescale_kaczmarz_project",
    (specOr bwenRescaleKaczmarzProjectSpec bwenRescaleKaczmarzT2CompSpec) from hSat in
    t2DgCheckerEntrySpecs
  has_spec hAlphaC : "bwen_rescale_compute_alpha",
    (specOr bwenRescaleComputeAlphaSpec bwenRescaleComputeAlphaT2CompSpec) from hSat in
    t2DgCheckerEntrySpecs
  has_spec hRescaleC : "bwen_rescale_dual_for_beta",
    (specOr bwenRescaleDualForBetaSpec bwenRescaleDualForBetaT2CompSpec) from hSat in
    t2DgCheckerEntrySpecs
  has_spec hCheckValC : "bwen_check_cert_validated",
    (specOr bwenCheckCertValidatedSpec bwenCheckCertValidatedT2CompSpec) from hSat in
    t2DgCheckerEntrySpecs
  has_spec hCheckCert : "bwen_check_cert", bwenCheckCertSpec from hSat in t2DgCheckerEntrySpecs
  has_spec hParse : "bwen_parse_prob_bytes",
    bwenParseProbBytesSpec from hSat in t2DgCheckerEntrySpecs
  has_spec hFinalize : "bwen_finalize_gap", bwenFinalizeGapSpec from hSat in t2DgCheckerEntrySpecs
  have hAddLo := has_of_specOr_left hAddLoC
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec := fun xs m Q X h =>
    has_of_specOr_left hAddHiC xs m Q X (f64AddHiTier2Spec_implies h)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec := fun xs m Q X h =>
    has_of_specOr_left hSubLoC xs m Q X (f64SubLoTier2Spec_implies h)
  have hSubHi := has_of_specOr_left hSubHiC; have hSubHiComp := has_of_specOr_right hSubHiC
  have hMulLo := has_of_specOr_left (has_of_specOr_left hMulLoC)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec := fun xs m Q X h =>
    has_of_specOr_left hMulHiC xs m Q X (f64MulHiTier2Spec_implies h)
  have hDivLo := has_of_specOr_left hDivLoC
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec := fun xs m Q X h =>
    has_of_specOr_left (has_of_specOr_left hSqrtHiC) xs m Q X (f64SqrtHiTier2Spec_implies h)
  have hDot := has_of_specOr_left hDotC
  have hPure := has_of_specOr_left hPureC; have hPureT2 := has_of_specOr_right hPureC
  have hPrimal := has_of_specOr_left hPrimalC; have hPrimalT2 := has_of_specOr_right hPrimalC
  have hDual := has_of_specOr_left hDualC; have hDualT2 := has_of_specOr_right hDualC
  have hKacz := has_of_specOr_left hKaczC; have hKaczT2 := has_of_specOr_right hKaczC
  have hAlpha := has_of_specOr_left hAlphaC; have hAlphaT2 := has_of_specOr_right hAlphaC
  have hRescale := has_of_specOr_left hRescaleC; have hCheckVal := has_of_specOr_left hCheckValC
  exact ⟨SpecEntry.Impl.of (bwen_sgl_term_sq_wp Γ hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_sgl_bisect_alpha_wp Γ hDn hAddHi hSubHi hMulHi hDivLo hSqrtHi hDot
      hSglTerm),
    SpecEntry.Impl.of (impl_of_specOr (bwen_rescale_kaczmarz_project_wp Γ hDot)
      (bwen_rescale_kaczmarz_t2_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_rescale_compute_alpha_wp Γ hDn hDivLo hDot hPure
      hBisect)
      (bwen_rescale_compute_alpha_t2_comp_wp Γ hPureT2)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_rescale_dual_for_beta_wp Γ hSubLo hMulHi hDual hKacz
      hAlpha)
      (bwen_rescale_dual_for_beta_t2_comp_wp Γ hDualT2 hKaczT2 hAlphaT2)),
    SpecEntry.Impl.of (bwen_rescale_dual_wp Γ hRescale),
    SpecEntry.Impl.of (impl_of_specOr (bwen_check_cert_validated_wp Γ hSubHi hMulHi hSqrtHi hPrimal
      hDual)
      (bwen_check_cert_validated_t2_comp_wp Γ hSubHiComp hMulHi hSqrtHi hPrimalT2 hDualT2)),
    SpecEntry.Impl.of (bwen_check_cert_wp Γ hValidate hCheckVal),
    SpecEntry.Impl.of (bwen_cert_screen_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi hDot
      hPure),
    SpecEntry.Impl.of (bwen_parse_prob_bytes_wp Γ hSz),
    SpecEntry.Impl.of (bwen_check_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (bwen_check_bytes_wp Γ hValidate hPrimal hRescale hCheckCert hParse
      hFinalize),
    trivial⟩

private theorem t2DgSolverCert : SegCert t2DgCheckerSpecs verifiedSolverFns t2DgSolverSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left; have hCoreC := hChk.left.right; have hEntC := hChk.right
  has_spec hAddLoC : "f64_add_lo", (specOr f64AddLoSpec f64AddLoCompSpec) from hIv in t2DgIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiTier2Spec f64AddHiTightSpec) from hIv in t2DgIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoTier2Spec f64SubLoCompSpec) from hIv in t2DgIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr (specOr f64MulLoSpec f64MulLoCompSpec) f64MulLoShrinkSpec) from hIv in t2DgIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiTier2Spec f64MulHiTightSpec) from hIv in t2DgIv64Specs
  has_spec hDivHiC : "f64_div_hi",
    (specOr f64DivHiTier2Spec f64DivHiCompSpec) from hIv in t2DgIv64Specs
  has_spec hSqrtLo : "f64_sqrt_lo", f64SqrtLoSpec from hIv in t2DgIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr (specOr f64SqrtHiTier2Spec f64SqrtHiCompSpec) f64SqrtHiDetTightSpec) from hIv in
    t2DgIv64Specs
  has_spec hProbSz : "bwen_prob_bytes_size",
    bwenProbBytesSizeSpec from hCoreC in t2DgCheckerCoreSpecs
  has_spec hValidate : "bwen_validate_prob",
    bwenValidateProbSpec from hCoreC in t2DgCheckerCoreSpecs
  has_spec hPrimalC : "bwen_primal_upper",
    (specOr bwenPrimalUpperSpec bwenPrimalUpperT2CompSpec) from hCoreC in t2DgCheckerCoreSpecs
  has_spec hRescaleC : "bwen_rescale_dual_for_beta",
    (specOr bwenRescaleDualForBetaSpec bwenRescaleDualForBetaT2CompSpec) from hEntC in
    t2DgCheckerEntrySpecs
  has_spec hCheckValC : "bwen_check_cert_validated",
    (specOr bwenCheckCertValidatedSpec bwenCheckCertValidatedT2CompSpec) from hEntC in
    t2DgCheckerEntrySpecs
  has_spec hScreen : "bwen_cert_screen", bwenCertScreenSpec from hEntC in t2DgCheckerEntrySpecs
  has_spec hWorkBytes : "bwen_vsolv_work_bytes", bwenVsolvWorkBytesSpec from hSat in t2DgSolverSpecs
  has_spec hDotV : "bwen_vsolv_dot", bwenVsolvDotSpec from hSat in t2DgSolverSpecs
  has_spec hAxpy : "bwen_vsolv_axpy", bwenVsolvAxpySpec from hSat in t2DgSolverSpecs
  has_spec hRefr : "bwen_vsolv_refresh_residual",
    bwenVsolvRefreshResidualSpec from hSat in t2DgSolverSpecs
  has_spec hPrimLo : "bwen_vsolv_primal_lower",
    bwenVsolvPrimalLowerSpec from hSat in t2DgSolverSpecs
  has_spec hPreNormT2 : "bwen_vsolv_precompute_norms",
    bwenVsolvPrecomputeNormsTier2Spec from hSat in t2DgSolverSpecs
  has_spec hCcd : "bwen_vsolv_monotone_ccd_cycle",
    bwenVsolvMonotoneCcdCycleSpec from hSat in t2DgSolverSpecs
  has_spec hElitC : "bwen_vsolv_update_group_elitist",
    (specOr bwenVsolvUpdateGroupElitistRateSpec bwenVsolvUpdateGroupElitistIdentSpec) from hSat in
    t2DgSolverSpecs
  has_spec hBisectT2 : "bwen_vsolv_sgl_bisect_t",
    bwenVsolvSglBisectTRateSpec from hSat in t2DgSolverSpecs
  has_spec hSglC : "bwen_vsolv_update_group_sgl",
    (specOr bwenVsolvUpdateGroupSglRateSpec bwenVsolvUpdateGroupSglZeroSpec) from hSat in
    t2DgSolverSpecs
  has_spec hMonoBlkC : "bwen_vsolv_monotone_block_cycle",
    (specOr bwenVsolvMonotoneBlockCycleTier2Spec bwenVsolvMonotoneBlockCycleT2IdentSpec)
    from hSat in t2DgSolverSpecs
  has_spec hPins : "bwen_vsolv_apply_screen_pins",
    bwenVsolvApplyScreenPinsSpec from hSat in t2DgSolverSpecs
  has_spec hSafeStartT2 : "bwen_vsolv_safeguarded_start",
    bwenVsolvSafeguardedStartTier2Spec from hSat in t2DgSolverSpecs
  has_spec hCoreC' : "bwen_vsolv_solve_core",
    (specOr bwenVsolvSolveCoreTier2Spec bwenVsolvSolveCoreT2DualGapSpec) from hSat in
    t2DgSolverSpecs
  has_spec hParseArena : "bwen_vsolv_parse_prob_arena",
    bwenVsolvParseProbArenaSpec from hSat in t2DgSolverSpecs
  has_spec hInitArena : "bwen_vsolv_init_state_arena",
    bwenVsolvInitStateArenaSpec from hSat in t2DgSolverSpecs
  has_spec hArenaC' : "bwen_verified_solve_arena",
    (specOr bwenVerifiedSolveArenaTier2Spec bwenVerifiedSolveArenaT2DualGapSpec) from hSat in
    t2DgSolverSpecs
  have hAddLo := has_of_specOr_left hAddLoC
  have hAddHiT2 := has_of_specOr_left hAddHiC
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec := fun xs m Q X h =>
    hAddHiT2 xs m Q X (f64AddHiTier2Spec_implies h)
  have hSubLoT2 := has_of_specOr_left hSubLoC
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec := fun xs m Q X h =>
    hSubLoT2 xs m Q X (f64SubLoTier2Spec_implies h)
  have hMulLo := has_of_specOr_left (has_of_specOr_left hMulLoC)
  have hMulHiT2 := has_of_specOr_left hMulHiC
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec := fun xs m Q X h =>
    hMulHiT2 xs m Q X (f64MulHiTier2Spec_implies h)
  have hDivHiT2 := has_of_specOr_left hDivHiC
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec := fun xs m Q X h =>
    hDivHiT2 xs m Q X (f64DivHiTier2Spec_implies h)
  have hSqrtHiT2 := has_of_specOr_left (has_of_specOr_left hSqrtHiC)
  have hPrimal := has_of_specOr_left hPrimalC
  have hRescale := has_of_specOr_left hRescaleC; have hRescaleT2 := has_of_specOr_right hRescaleC
  have hCheckVal := has_of_specOr_left hCheckValC;
    have hCheckValT2 := has_of_specOr_right hCheckValC
  have hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec :=
    fun xs m Q X h => hPreNormT2 xs m Q X (bwenVsolvPrecomputeNormsTier2Spec_implies h)
  have hElitT2 := has_of_specOr_left hElitC; have hElitId := has_of_specOr_right hElitC
  have hSglT2 := has_of_specOr_left hSglC; have hSglZ := has_of_specOr_right hSglC
  have hMonoBlkT2 := has_of_specOr_left hMonoBlkC; have hMonoBlkId := has_of_specOr_right hMonoBlkC
  have hCoreT2 := has_of_specOr_left hCoreC'; have hCoreT2DG := has_of_specOr_right hCoreC'
  have hArenaT2 := has_of_specOr_left hArenaC'
  exact ⟨SpecEntry.Impl.of (bwen_vsolv_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_dot_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_axpy_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_refresh_residual_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_primal_lower_wp Γ hAddLo hAddHi hSubLo hMulLo hMulHi hDivHi
      hSqrtLo),
    SpecEntry.Impl.of (bwen_vsolv_precompute_norms_tier2_wp Γ hAddHiT2 hSubLoT2 hMulHiT2 hDivHiT2
      hSqrtHiT2 hDotV),
    SpecEntry.Impl.of (bwen_vsolv_monotone_ccd_cycle_wp Γ hDotV hAxpy hRefr),
    SpecEntry.Impl.of (impl_of_specOr (bwen_vsolv_update_group_elitist_rate_wp Γ hDotV hAxpy)
      (bwen_vsolv_update_group_elitist_ident_wp Γ hDotV hAxpy)),
    SpecEntry.Impl.of (bwen_vsolv_sgl_bisect_t_rate_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr (bwen_vsolv_update_group_sgl_rate_wp Γ hDotV hAxpy hElitT2
      hBisectT2)
      (bwen_vsolv_update_group_sgl_zero_wp Γ hDotV hAxpy)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_vsolv_monotone_block_cycle_tier2_wp Γ hRefr hCcd hElitT2
      hSglT2)
      (bwen_vsolv_monotone_block_cycle_t2_ident_wp Γ hRefr hElitT2 hElitId hSglT2 hSglZ)),
    SpecEntry.Impl.of (bwen_vsolv_apply_screen_pins_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_init_state_wp Γ hWorkBytes),
    SpecEntry.Impl.of (bwen_vsolv_safeguarded_start_tier2_wp Γ hPrimal hRescale hCheckVal hRefr
      hPrimLo),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_vsolv_solve_core_tier2_wp Γ hValidate hRescale hCheckVal hRefr hPreNormT2 hMonoBlkT2
        hSafeStartT2)
      (bwen_vsolv_solve_core_t2_dual_gap_wp Γ hValidate hRescale hRescaleT2 hCheckVal hCheckValT2
        hRefr hPreNormT2 hMonoBlkT2 hMonoBlkId hSafeStartT2)),
    SpecEntry.Impl.of (bwen_vsolv_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_vsolv_init_state_arena_wp Γ hWorkBytes),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_verified_solve_arena_tier2_wp Γ hProbSz hRescale hCheckVal hScreen hParseArena
        hWorkBytes hRefr hPreNorm hPins hInitArena hCoreT2)
      (bwen_verified_solve_arena_t2_dual_gap_wp Γ hProbSz hRescale hCheckVal hScreen hParseArena
        hWorkBytes hRefr hPins hInitArena hCoreT2DG)),
    SpecEntry.Impl.of (bwen_vsolv_solve_and_check_bytes_tier2_wp Γ hArenaT2),
    trivial⟩

public theorem bwenTier2DualGapTableImpl (Γ : Env) (hSat : Γ.Sat bwenTier2DualGapSpecs) :
    TableImpl Γ Src.VerifiedSolver.bwenVerifiedSolverMod.fns bwenTier2DualGapSpecs := by
  have h1 := t2DgIv64Cert Γ (Env.Sat.nil Γ) hSat.left.left.left
  have h2 := t2DgCheckerCoreCert Γ hSat.left.left.left hSat.left.left.right
  have h3 := t2DgCheckerEntryCert Γ hSat.left.left hSat.left.right
  have hChk : TableImpl Γ Src.Checker.bwenCheckerMod.fns t2DgCheckerSpecs := by
    rw [bwenCheckerFns_eq]
    exact TableImpl.append_sigs (TableImpl.append_sigs h1 t2DgIv64Specs_sigs h2)
      (by simp [List.map_append, t2DgIv64Specs_sigs, t2DgCheckerCoreSpecs_sigs]) h3
  have h4 := t2DgSolverCert Γ hSat.left hSat.right
  rw [bwenVerifiedSolverFns_eq]
  exact TableImpl.append_sigs hChk t2DgCheckerSpecs_sigs h4

/-- **Closed 55-Function Tier-2 Dual-Gap `ModuleOk` for `Src.VerifiedSolver.bwenVerifiedSolverMod`
(`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides):** -/
public theorem bwenTier2DualGapModule_ok :
    ModuleOk bwenTier2DualGapEnv Src.VerifiedSolver.bwenVerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenVerifiedSolverMod_allWf
    bwenTier2DualGapSpecs_names bwenTier2DualGapTableImpl

public theorem bwenTier2DualGapSpecs_nodup :
    (bwenTier2DualGapSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenTier2DualGapSpecs_names

public theorem bwenTier2DualGapEnv_sat :
    bwenTier2DualGapEnv.Sat bwenTier2DualGapSpecs :=
  Env.Sat.ofTable bwenTier2DualGapSpecs_nodup (fun _ h => h)

public theorem bwenTier2DualGapEnv_has_verified_solve_arena_t2 :
    bwenTier2DualGapEnv.Has "bwen_verified_solve_arena" bwenVerifiedSolveArenaTier2Spec :=
  has_of_specOr_left
    (Env.Sat.has
      (e := ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
        specOr bwenVerifiedSolveArenaTier2Spec bwenVerifiedSolveArenaT2DualGapSpec, true⟩)
      bwenTier2DualGapEnv_sat (by simp [bwenTier2DualGapSpecs, t2DgSolverSpecs])
      (by intro _ _ _ _ _ h; exact h))

public theorem bwenTier2DualGapEnv_has_verified_solve_arena_t2_dg :
    bwenTier2DualGapEnv.Has "bwen_verified_solve_arena" bwenVerifiedSolveArenaT2DualGapSpec :=
  has_of_specOr_right
    (Env.Sat.has
      (e := ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
        specOr bwenVerifiedSolveArenaTier2Spec bwenVerifiedSolveArenaT2DualGapSpec, true⟩)
      bwenTier2DualGapEnv_sat (by simp [bwenTier2DualGapSpecs, t2DgSolverSpecs])
      (by intro _ _ _ _ _ h; exact h))

#assert_std3 bwen_verified_solve_arena_t2_dual_gap_wp
#assert_std3 bwenTier2DualGapTableImpl
#assert_std3 bwenTier2DualGapModule_ok

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualGapComp
