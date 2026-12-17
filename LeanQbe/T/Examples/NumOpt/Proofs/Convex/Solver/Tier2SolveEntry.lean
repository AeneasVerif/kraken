/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SolveEntryPost
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SizingAndInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlasKernels
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrimalLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.MonotoneCcd
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlockCycleAndPins
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Solver.Tier2SolveEntry`: Tier-2 Master Byte Entry & 55-Fn `ModuleOk` (`<= std3`)

Verifies:
1. `bwen_vsolv_solve_and_check_bytes_tier2_wp`: end-to-end byte-level Tier-2 block convergence
   (`BwenVsolvTier2ConvergeWitness`) across Group LASSO, Sparse-Group LASSO, Elitist LASSO, and
   heterogeneous Tier-2 block mixes (`P.ng > 0`).
2. `bwenVerifiedSolverTier2Module_ok : ModuleOk bwenVerifiedSolverTier2Env bwenVerifiedSolverMod`:
   closed 55-function `ModuleOk` on the exact same `Src.VerifiedSolver.bwenVerifiedSolverMod`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.Checker
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SizingAndInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.MonotoneCcd
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlockCycleAndPins
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate hiding OpaqueFrame
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.ArenaInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-- Master arena `bwen_verified_solve_arena` Tier-2 WP theorem (`<= std3`): zero pointer
`NULL`/alignment checks, certified Fenchel duality, unconditional Tier-1 + Tier-2 code-level
convergence, and `hRun`-free completeness (`ows.getD 6 0#64 = BitVec.ofNat 64 P.n`). -/
public theorem bwen_verified_solve_arena_tier2_wp (Γ : Env)
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreTier2Spec) :
    ∀ xs m Q X, bwenVerifiedSolveArenaTier2Spec xs m Q X →
      Func.wp Γ bwen_verified_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb60, hab60, hwb60, hQ⟩
  refine bwen_verified_solve_arena_entry_wp hProbSz hParse hWorkBytes hInit
    hm hpl hal hwl hpb60 hab60 hwb60 (ret0PostQ_of_solvePostQT2 hQ)
    fun pws aws wwsZ psP pbP cfgW st1 sbW RprobTail Rtail probPtrWork cfgPtrWork stPtrWork mWS
      _ hwwsZ8 hpwsB hawsB hLayout _ hnM _ hpM _ hneedP hPtrs hprobWorkNe hst0 hCfgW hptrs1 hwfW
      hFromProbP hRevStateP hmCore => ?_
  have hBufLens := parsedProbLayout_buf_lens hLayout
  exact hCore (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
    ⟨psP, pbP, cfgW, st1, sbW, _, hmCore, hprobWorkNe, hst0, fun _ _ => hBufLens, hwfW,
      fun fc st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11' hwf2 hm3
        hok2 hconv2 =>
        post_solve_tier2_wp hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ
          hwwsZ8 hpwsB hawsB hLayout hneedP hnM hpM ⟨hCfgW.1, hCfgW.2.1⟩ hPtrs hFromProbP
          hRevStateP
          (vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11')
          hwf2 hm3
          (fun hfc => let ⟨P, hVal, _, _, _, _, _, _, hw⟩ := hok2 hfc; ⟨P, hVal, hw⟩) hconv2⟩

/-- Thin C/ABI wrapper `bwen_vsolv_solve_and_check_bytes` Tier-2 WP proof (`<= std3`),
delegating to `bwen_verified_solve_arena`. -/
public theorem bwen_vsolv_solve_and_check_bytes_tier2_wp (Γ : Env)
    (hArena : Γ.Has "bwen_verified_solve_arena" bwenVerifiedSolveArenaTier2Spec) :
    ∀ xs m Q X, bwenVsolvSolveAndCheckBytesTier2Spec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb60, hab60, hwb60, hQ⟩
  unfold Func.wp bwen_vsolv_solve_and_check_bytes_body
  have hRet0Unz :
      (workPtr ≠ 0#64 → probPtr ≠ 0#64 →
        workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
        ((workPtr ||| wlen) &&& 7#64) = 0#64 → ((probPtr ||| plen) &&& 7#64) = 0#64 →
        (alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64) →
        ∀ pws P, bytes64 pws = pb → decodeProbWords pws = some P →
          bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length → False) →
      Q (0#64, ()) mem := fun hno =>
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
      (fun ⟨_, hows, hne⟩ hrep _ _ => absurd (zero_hdr_word6_of_replicate hrep hows) hne)
      (fun h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb =>
        False.elim (hno h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb))
  by_cases hw0 : workPtr = 0#64
  · subst hw0; sym => fsteps; tactic => exact hRet0Unz fun h _ _ _ _ _ _ _ _ _ _ _ => h rfl
  by_cases hwLt64 : wlen.toNat < 64
  · sym =>
      fsteps
      tactic =>
        refine hRet0Unz fun _ _ _ _ _ _ _ pws P _ hdec hwb => ?_
        have hd := decodeProbWords_some_dims hdec
        have hwbEq := bwenVsolvWorkBytes_eq_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1
        dsimp only [bwenOutHdrBytes] at hwbEq; omega
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0Unz fun _ _ _ _ hAl _ _ _ _ _ _ _ => hwAl hAl
  replace hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Classical.not_not.mp hwAl
  have hw8 : wb.length % 8 = 0 := by have := mod8_of_or_and7 workPtr wlen hwAl; omega
  obtain ⟨wws, hwwsL, hwwsB⟩ :=
    GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  have hRet0W8 : ∀ m',
      (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆
        bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R) m' →
      (workPtr ≠ 0#64 → probPtr ≠ 0#64 →
        workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
        ((workPtr ||| wlen) &&& 7#64) = 0#64 → ((probPtr ||| plen) &&& 7#64) = 0#64 →
        (alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64) →
        ∀ pws P, bytes64 pws = pb → decodeProbWords pws = some P →
          bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length → False) →
      Q (0#64, ()) m' := by
    intro m' hm' hno
    have hlen : (zeroOutHdr ++ wws.drop 8).length = wws.length := by simp [zeroOutHdr]; omega
    have hcomb : (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
        bytes workPtr (bytes64 (zeroOutHdr ++ wws.drop 8)) := by
      rw [← array64_eq_bytes workPtr _ (by omega), array64_append]; rfl
    refine hQ 0#64 (bytes64 (zeroOutHdr ++ wws.drop 8)) m'
      (by rw [bytes64_length_eq, hlen]; omega) (Or.inl rfl) ?_ (fun h => nomatch h)
      (fun ⟨ows, hows, hne⟩ _ _ _ => by
        rw [bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at hows
        have heq : ows = zeroOutHdr := bytes64_inj hows; rw [heq] at hne; exact absurd rfl hne)
      (fun h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb =>
        False.elim (hno h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb))
    have hm1 : ((array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) ⋆
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := sep_cast hm' (by fperm)
    rw [hcomb] at hm1; exact sep_cast hm1 (by fperm)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmSplit⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64),
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mem := by
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
      array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
    unfold OpaqueFrame; exact sep_cast hm (by fperm)
  have hZeroRet :
      (workPtr ≠ 0#64 → probPtr ≠ 0#64 →
        workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
        ((workPtr ||| wlen) &&& 7#64) = 0#64 → ((probPtr ||| plen) &&& 7#64) = 0#64 →
        (alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64) →
        ∀ pws P, bytes64 pws = pb → decodeProbWords pws = some P →
          bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length → False) →
      ∀ (m' : Mem 64),
        (array64 workPtr zeroOutHdr ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m' →
        Q (0#64, ()) m' := fun hno m' hm' => by
    unfold OpaqueFrame at hm'; exact hRet0W8 m' (sep_cast hm' (by fperm)) hno
  clear hRet0Unz hRet0W8
  by_cases hp0 : probPtr = 0#64
  · clear hm; subst hp0
    sym =>
      fsteps
      tactic =>
        refine hZeroRet (fun _ hp _ _ _ _ _ _ _ _ _ _ => hp rfl) _ ?_
        dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  by_cases haBad : alen ≠ 0#64 ∧ (auxPtr = 0#64 ∨ ((auxPtr ||| alen) &&& 7#64) ≠ 0#64)
  · clear hm; rcases haBad with ⟨haNe, hAux⟩
    have haPos : (0#64 : BitVec 64) < alen := by
      rw [BitVec.lt_def]; change 0 < alen.toNat
      have : alen.toNat ≠ 0 := fun h => haNe (BitVec.eq_of_toNat_eq h); omega
    rcases hAux with hAuxN | hAuxAl
    · subst hAuxN
      sym =>
        fsteps
        tactic =>
          refine hZeroRet (fun _ _ _ _ _ _ haux _ _ _ _ _ => (haux haNe).1 rfl) _ ?_
          dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
    · sym =>
        fsteps
        all_goals tactic =>
          refine hZeroRet (fun _ _ _ _ _ _ haux _ _ _ _ _ => hAuxAl (haux haNe).2) _ ?_
          dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  have hAuxOk : alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64 :=
    fun haNe =>
      ⟨fun h => haBad ⟨haNe, Or.inl h⟩,
       Classical.not_not.mp fun h => haBad ⟨haNe, Or.inr h⟩⟩
  clear haBad
  by_cases hpLt64 : plen.toNat < 64
  · clear hm
    sym =>
      fsteps
      all_goals tactic =>
        refine hZeroRet (fun _ _ _ _ _ _ _ pws P hbp hdec _ => ?_) _ ?_
        · have h8 := (decodeProbWords_some_dims hdec).1
          have hlen : pb.length = 8 * pws.length := by rw [← hbp, bytes64_length_eq]
          omega
        · dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  by_cases hpAl : ((probPtr ||| plen) &&& 7#64) ≠ 0#64
  · clear hm
    sym =>
      fsteps
      all_goals tactic =>
        refine hZeroRet (fun _ _ _ _ _ hpAl' _ _ _ _ _ _ => hpAl hpAl') _ ?_
        dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  clear hmSplit hZeroRet
  replace hpAl : ((probPtr ||| plen) &&& 7#64) = 0#64 := Classical.not_not.mp hpAl
  by_cases ha0 : alen = 0#64
  · subst ha0
    sym =>
      fsteps
      ftactic =>
        exact head_wp_call (vs := (probPtr, plen, auxPtr, 0#64, workPtr, wlen, ())) rfl
          (hArena (probPtr, plen, auxPtr, 0#64, workPtr, wlen, ()) mem _ X
            ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb60, hab60, hwb60,
              fun rc wb' m' hwbL h01 hmOut hCert hConv hComp =>
                hQ rc wb' m' hwbL h01 hmOut hCert hConv
                  (fun _ _ hnwW hnwP hwAl' hpAl' hAux' pws P hbp hdec hwb =>
                    hComp hnwW hnwP (and7_right_of_or workPtr wlen hwAl')
                      (and7_right_of_or probPtr plen hpAl')
                      (fun ha => and7_right_of_or auxPtr 0#64 (hAux' ha).2)
                      pws P hbp hdec hwb)⟩)
  · have ⟨haPtr, haAl⟩ := hAuxOk ha0
    have haPos : (0#64 : BitVec 64) < alen := by
      rw [BitVec.lt_def]; change 0 < alen.toNat
      have : alen.toNat ≠ 0 := fun h => ha0 (BitVec.eq_of_toNat_eq h); omega
    sym =>
      fsteps
      ftactic =>
        exact head_wp_call (vs := (probPtr, plen, auxPtr, alen, workPtr, wlen, ())) rfl
          (hArena (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) mem _ X
            ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb60, hab60, hwb60,
              fun rc wb' m' hwbL h01 hmOut hCert hConv hComp =>
                hQ rc wb' m' hwbL h01 hmOut hCert hConv
                  (fun _ _ hnwW hnwP hwAl' hpAl' hAux' pws P hbp hdec hwb =>
                    hComp hnwW hnwP (and7_right_of_or workPtr wlen hwAl')
                      (and7_right_of_or probPtr plen hpAl')
                      (fun ha => and7_right_of_or auxPtr alen (hAux' ha).2)
                      pws P hbp hdec hwb)⟩)

/-! ## 2. Closed 55-Function Tier-2 `ModuleOk` for `Src.VerifiedSolver.bwenVerifiedSolverMod` -/

@[expose] public def iv64Tier2Specs : List SpecEntry :=
  [⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩,
   ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩,
   ⟨"f64_add_lo", [f64, f64], [f64], f64AddLoSpec, true⟩,
   ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiTier2Spec, true⟩,
   ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoTier2Spec, true⟩,
   ⟨"f64_sub_hi", [f64, f64], [f64], f64SubHiSpec, true⟩,
   ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoSpec, true⟩,
   ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiTier2Spec, true⟩,
   ⟨"f64_div_lo", [f64, f64], [f64], f64DivLoSpec, true⟩,
   ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiTier2Spec, true⟩,
   ⟨"f64_sqrt_lo", [f64], [f64], f64SqrtLoSpec, true⟩,
   ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiTier2Spec, true⟩,
   ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩,
   ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], ivNorm2SqF64Spec, true⟩,
   ⟨"iv_dot_norm_f64", [i64, i64, i64, f64, i64, i64], [.bool], ivDotNormF64Spec, true⟩,
   ⟨"iv_dot_and_norm_f64", [i64, i64, i64, i64, i64], [.bool], ivDotAndNormF64Spec, true⟩,
   ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64], ivNormDotErrHiSpec, true⟩,
   ⟨"iv_norm_enclose_pair", [f64, f64, f64, i64, i64], [.bool], ivNormEnclosePairSpec, true⟩]

@[expose] public def bwenCheckerTier2Specs : List SpecEntry :=
  (iv64Tier2Specs ++ checkerCoreSpecs) ++ checkerEntrySpecs

@[expose] public def verifiedSolverTier2Specs : List SpecEntry :=
  [⟨"bwen_vsolv_work_bytes", [i64, i64, i64], [i64], bwenVsolvWorkBytesSpec, true⟩,
   ⟨"bwen_vsolv_dot", [i64, i64, i64], [f64], bwenVsolvDotSpec, true⟩,
   ⟨"bwen_vsolv_axpy", [i64, i64, f64, i64], [], bwenVsolvAxpySpec, true⟩,
   ⟨"bwen_vsolv_refresh_residual", [i64, i64, i64], [], bwenVsolvRefreshResidualSpec, true⟩,
   ⟨"bwen_vsolv_primal_lower", [i64, i64, i64], [f64], bwenVsolvPrimalLowerSpec, true⟩,
   ⟨"bwen_vsolv_precompute_norms", [i64, i64], [.bool], bwenVsolvPrecomputeNormsTier2Spec, true⟩,
   ⟨"bwen_vsolv_monotone_ccd_cycle", [i64, i64, i64, i64], [f64],
     bwenVsolvMonotoneCcdCycleSpec, true⟩,
   ⟨"bwen_vsolv_update_group_elitist", [i64, i64, i64], [f64],
     bwenVsolvUpdateGroupElitistRateSpec, true⟩,
   ⟨"bwen_vsolv_sgl_bisect_t", [i64, i64, i64, f64, f64], [f64],
     bwenVsolvSglBisectTRateSpec, true⟩,
   ⟨"bwen_vsolv_update_group_sgl", [i64, i64, i64], [f64],
     bwenVsolvUpdateGroupSglRateSpec, true⟩,
   ⟨"bwen_vsolv_monotone_block_cycle", [i64, i64], [f64],
     bwenVsolvMonotoneBlockCycleTier2Spec, true⟩,
   ⟨"bwen_vsolv_apply_screen_pins", [i64, i64], [.bool],
     bwenVsolvApplyScreenPinsSpec, true⟩,
   ⟨"bwen_vsolv_init_state", [i64, i64, i64, i64], [.bool],
     bwenVsolvInitStateSpec, true⟩,
   ⟨"bwen_vsolv_safeguarded_start", [i64, i64, i64], [.bool],
     bwenVsolvSafeguardedStartTier2Spec, true⟩,
   ⟨"bwen_vsolv_solve_core", [i64, i64, i64], [.bool], bwenVsolvSolveCoreTier2Spec, true⟩,
   ⟨"bwen_vsolv_parse_prob_arena", [i64, i64, i64], [.bool], bwenVsolvParseProbArenaSpec, true⟩,
   ⟨"bwen_vsolv_init_state_arena", [i64, i64, i64, i64], [.bool],
     bwenVsolvInitStateArenaSpec, true⟩,
   ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     bwenVerifiedSolveArenaTier2Spec, true⟩,
   ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenVsolvSolveAndCheckBytesTier2Spec, true⟩]

@[expose] public def bwenVerifiedSolverTier2Specs : List SpecEntry :=
  bwenCheckerTier2Specs ++ verifiedSolverTier2Specs

@[expose] public def bwenVerifiedSolverTier2Env : Env :=
  Env.ofTable bwenVerifiedSolverTier2Specs

public theorem iv64Tier2Specs_sigs :
    iv64Tier2Specs.map SpecEntry.sig = iv64Fns.map Fn.sig := rfl

public theorem bwenCheckerTier2Specs_sigs :
    bwenCheckerTier2Specs.map SpecEntry.sig = Src.Checker.bwenCheckerMod.fns.map Fn.sig := by
  rw [bwenCheckerFns_eq]
  simp only [bwenCheckerTier2Specs, List.map_append, iv64Tier2Specs_sigs,
    checkerCoreSpecs_sigs, checkerEntrySpecs_sigs]

public theorem verifiedSolverTier2Specs_sigs :
    verifiedSolverTier2Specs.map SpecEntry.sig = verifiedSolverFns.map Fn.sig := rfl

public theorem bwenVerifiedSolverTier2Specs_sigs :
    bwenVerifiedSolverTier2Specs.map SpecEntry.sig =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.sig := by
  rw [bwenVerifiedSolverFns_eq]
  simp only [bwenVerifiedSolverTier2Specs, List.map_append, bwenCheckerTier2Specs_sigs,
    verifiedSolverTier2Specs_sigs]

public theorem bwenVerifiedSolverTier2Specs_names :
    bwenVerifiedSolverTier2Specs.map SpecEntry.name =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenVerifiedSolverTier2Specs_sigs

private theorem env_sat_iv64_of_tier2 {Γ : Env} (h : Γ.Sat iv64Tier2Specs) :
    Γ.Sat iv64Specs := by
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec := by
    has_spec hT : "f64_add_hi", f64AddHiTier2Spec from h in iv64Tier2Specs
    exact fun xs m Q X hs => hT xs m Q X (f64AddHiTier2Spec_implies hs)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec := by
    has_spec hT : "f64_sub_lo", f64SubLoTier2Spec from h in iv64Tier2Specs
    exact fun xs m Q X hs => hT xs m Q X (f64SubLoTier2Spec_implies hs)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec := by
    has_spec hT : "f64_mul_hi", f64MulHiTier2Spec from h in iv64Tier2Specs
    exact fun xs m Q X hs => hT xs m Q X (f64MulHiTier2Spec_implies hs)
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec := by
    has_spec hT : "f64_div_hi", f64DivHiTier2Spec from h in iv64Tier2Specs
    exact fun xs m Q X hs => hT xs m Q X (f64DivHiTier2Spec_implies hs)
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec := by
    has_spec hT : "f64_sqrt_hi", f64SqrtHiTier2Spec from h in iv64Tier2Specs
    exact fun xs m Q X hs => hT xs m Q X (f64SqrtHiTier2Spec_implies hs)
  intro e he
  simp only [iv64Specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])
  · exact fun xs m Q X hs => hAddHi xs m Q X hs
  · exact fun xs m Q X hs => hSubLo xs m Q X hs
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])
  · exact fun xs m Q X hs => hMulHi xs m Q X hs
  · exact h _ (by simp [iv64Tier2Specs])
  · exact fun xs m Q X hs => hDivHi xs m Q X hs
  · exact h _ (by simp [iv64Tier2Specs])
  · exact fun xs m Q X hs => hSqrtHi xs m Q X hs
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])
  · exact h _ (by simp [iv64Tier2Specs])

private theorem iv64Tier2Cert : SegCert [] iv64Fns iv64Tier2Specs := by
  intro Γ _ hSat
  have hIv := env_sat_iv64_of_tier2 hSat
  has_spec hUp : "f64_next_up", f64NextUpSpec from hIv in iv64Specs
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hIv in iv64Specs
  has_spec hNormErr : "iv_norm_dot_err_hi", ivNormDotErrHiSpec from hIv in iv64Specs
  exact ⟨SpecEntry.Impl.of (f64_next_up_wp Γ), SpecEntry.Impl.of (f64_next_dn_wp Γ),
    SpecEntry.Impl.of (f64_add_lo_wp Γ hDn), SpecEntry.Impl.of (f64_add_hi_tier2_wp Γ hUp),
    SpecEntry.Impl.of (f64_sub_lo_tier2_wp Γ hDn), SpecEntry.Impl.of (f64_sub_hi_wp Γ hUp),
    SpecEntry.Impl.of (f64_mul_lo_wp Γ hDn), SpecEntry.Impl.of (f64_mul_hi_tier2_wp Γ hUp),
    SpecEntry.Impl.of (f64_div_lo_wp Γ hDn), SpecEntry.Impl.of (f64_div_hi_tier2_wp Γ hUp),
    SpecEntry.Impl.of (f64_sqrt_lo_wp Γ hDn), SpecEntry.Impl.of (f64_sqrt_hi_tier2_wp Γ hUp),
    SpecEntry.Impl.of (iv_dot_f64_wp Γ hAddHi hSubLo hMulHi hDivHi),
    SpecEntry.Impl.of (iv_norm2_sq_f64_wp Γ hDot),
    SpecEntry.Impl.of (iv_dot_norm_f64_wp Γ hAddHi hSubLo),
    SpecEntry.Impl.of (iv_dot_and_norm_f64_wp Γ),
    SpecEntry.Impl.of (iv_norm_dot_err_hi_wp Γ hAddHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (iv_norm_enclose_pair_wp Γ hAddHi hSubLo hNormErr), trivial⟩

private theorem bwenCheckerTier2TableImpl (Γ : Env) (hSat : Γ.Sat bwenCheckerTier2Specs) :
    TableImpl Γ Src.Checker.bwenCheckerMod.fns bwenCheckerTier2Specs := by
  have hIvBase := env_sat_iv64_of_tier2 hSat.left.left
  have h1 := iv64Tier2Cert Γ (Env.Sat.nil Γ) hSat.left.left
  have h2 := checkerCoreCert Γ hIvBase hSat.left.right
  have h3 := checkerEntryCert Γ (Env.Sat.append hIvBase hSat.left.right) hSat.right
  rw [bwenCheckerFns_eq]
  exact TableImpl.append_sigs (TableImpl.append_sigs h1 iv64Tier2Specs_sigs h2)
    (by simp [List.map_append, iv64Tier2Specs_sigs, checkerCoreSpecs_sigs]) h3

private theorem verifiedSolverTier2Cert :
    SegCert bwenCheckerTier2Specs verifiedSolverFns verifiedSolverTier2Specs := by
  intro Γ hChk hSat
  have hIvT2 := hChk.left.left
  have hIv := env_sat_iv64_of_tier2 hIvT2
  have hCoreC := hChk.left.right
  have hEntC := hChk.right
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in iv64Specs
  has_spec hSqrtLo : "f64_sqrt_lo", f64SqrtLoSpec from hIv in iv64Specs
  has_spec hAddHiT2 : "f64_add_hi", f64AddHiTier2Spec from hIvT2 in iv64Tier2Specs
  has_spec hSubLoT2 : "f64_sub_lo", f64SubLoTier2Spec from hIvT2 in iv64Tier2Specs
  has_spec hMulHiT2 : "f64_mul_hi", f64MulHiTier2Spec from hIvT2 in iv64Tier2Specs
  has_spec hDivHiT2 : "f64_div_hi", f64DivHiTier2Spec from hIvT2 in iv64Tier2Specs
  has_spec hSqrtHiT2 : "f64_sqrt_hi", f64SqrtHiTier2Spec from hIvT2 in iv64Tier2Specs
  has_spec hProbSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCoreC in checkerCoreSpecs
  has_spec hValidate : "bwen_validate_prob", bwenValidateProbSpec from hCoreC in checkerCoreSpecs
  has_spec hPrimal : "bwen_primal_upper", bwenPrimalUpperSpec from hCoreC in checkerCoreSpecs
  has_spec hRescale : "bwen_rescale_dual_for_beta", bwenRescaleDualForBetaSpec
    from hEntC in checkerEntrySpecs
  has_spec hCheckVal : "bwen_check_cert_validated", bwenCheckCertValidatedSpec
    from hEntC in checkerEntrySpecs
  has_spec hScreen : "bwen_cert_screen", bwenCertScreenSpec from hEntC in checkerEntrySpecs
  has_spec hParse : "bwen_parse_prob_bytes", bwenParseProbBytesSpec
    from hEntC in checkerEntrySpecs
  has_spec hWorkBytes : "bwen_vsolv_work_bytes", bwenVsolvWorkBytesSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hDotV : "bwen_vsolv_dot", bwenVsolvDotSpec from hSat in verifiedSolverTier2Specs
  has_spec hAxpy : "bwen_vsolv_axpy", bwenVsolvAxpySpec from hSat in verifiedSolverTier2Specs
  has_spec hRefr : "bwen_vsolv_refresh_residual", bwenVsolvRefreshResidualSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hPrimLo : "bwen_vsolv_primal_lower", bwenVsolvPrimalLowerSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hPreNormT2 : "bwen_vsolv_precompute_norms", bwenVsolvPrecomputeNormsTier2Spec
    from hSat in verifiedSolverTier2Specs
  have hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec :=
    fun xs m Q X hs => hPreNormT2 xs m Q X (bwenVsolvPrecomputeNormsTier2Spec_implies hs)
  has_spec hCcd : "bwen_vsolv_monotone_ccd_cycle", bwenVsolvMonotoneCcdCycleSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hElitT2 : "bwen_vsolv_update_group_elitist", bwenVsolvUpdateGroupElitistRateSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hBisectT2 : "bwen_vsolv_sgl_bisect_t", bwenVsolvSglBisectTRateSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hSglT2 : "bwen_vsolv_update_group_sgl", bwenVsolvUpdateGroupSglRateSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hMonoBlkT2 : "bwen_vsolv_monotone_block_cycle", bwenVsolvMonotoneBlockCycleTier2Spec
    from hSat in verifiedSolverTier2Specs
  has_spec hPins : "bwen_vsolv_apply_screen_pins", bwenVsolvApplyScreenPinsSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hInit : "bwen_vsolv_init_state", bwenVsolvInitStateSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hSafeStartT2 : "bwen_vsolv_safeguarded_start", bwenVsolvSafeguardedStartTier2Spec
    from hSat in verifiedSolverTier2Specs
  has_spec hCoreT2 : "bwen_vsolv_solve_core", bwenVsolvSolveCoreTier2Spec
    from hSat in verifiedSolverTier2Specs
  has_spec hParseArena : "bwen_vsolv_parse_prob_arena", bwenVsolvParseProbArenaSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hInitArena : "bwen_vsolv_init_state_arena", bwenVsolvInitStateArenaSpec
    from hSat in verifiedSolverTier2Specs
  has_spec hArenaT2 : "bwen_verified_solve_arena", bwenVerifiedSolveArenaTier2Spec
    from hSat in verifiedSolverTier2Specs
  exact ⟨SpecEntry.Impl.of (bwen_vsolv_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_dot_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_axpy_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_refresh_residual_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_primal_lower_wp Γ hAddLo hAddHi hSubLo hMulLo hMulHi
      hDivHi hSqrtLo),
    SpecEntry.Impl.of (bwen_vsolv_precompute_norms_tier2_wp Γ hAddHiT2 hSubLoT2 hMulHiT2
      hDivHiT2 hSqrtHiT2 hDotV),
    SpecEntry.Impl.of (bwen_vsolv_monotone_ccd_cycle_wp Γ hDotV hAxpy hRefr),
    SpecEntry.Impl.of (bwen_vsolv_update_group_elitist_rate_wp Γ hDotV hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_sgl_bisect_t_rate_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_update_group_sgl_rate_wp Γ hDotV hAxpy hElitT2 hBisectT2),
    SpecEntry.Impl.of (bwen_vsolv_monotone_block_cycle_tier2_wp Γ hRefr hCcd hElitT2 hSglT2),
    SpecEntry.Impl.of (bwen_vsolv_apply_screen_pins_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_init_state_wp Γ hWorkBytes),
    SpecEntry.Impl.of (bwen_vsolv_safeguarded_start_tier2_wp Γ hPrimal hRescale hCheckVal
      hRefr hPrimLo),
    SpecEntry.Impl.of (bwen_vsolv_solve_core_tier2_wp Γ hValidate hRescale hCheckVal hRefr
      hPreNormT2 hMonoBlkT2 hSafeStartT2),
    SpecEntry.Impl.of (bwen_vsolv_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_vsolv_init_state_arena_wp Γ hWorkBytes),
    SpecEntry.Impl.of (bwen_verified_solve_arena_tier2_wp Γ hProbSz hRescale hCheckVal
      hScreen hParseArena hWorkBytes hRefr hPreNorm hPins hInitArena hCoreT2),
    SpecEntry.Impl.of (bwen_vsolv_solve_and_check_bytes_tier2_wp Γ hArenaT2),
    trivial⟩

/-- Complete 55-function Tier-2 `TableImpl` for `Src.VerifiedSolver.bwenVerifiedSolverMod`. -/
public theorem bwenVerifiedSolverTier2TableImpl (Γ : Env)
    (hSat : Γ.Sat bwenVerifiedSolverTier2Specs) :
    TableImpl Γ Src.VerifiedSolver.bwenVerifiedSolverMod.fns bwenVerifiedSolverTier2Specs := by
  have h1 := bwenCheckerTier2TableImpl Γ hSat.left
  have h2 := verifiedSolverTier2Cert Γ hSat.left hSat.right
  rw [bwenVerifiedSolverFns_eq]
  exact TableImpl.append_sigs h1 bwenCheckerTier2Specs_sigs h2

/-- **Closed 55-Function Tier-2 `ModuleOk` for `Src.VerifiedSolver.bwenVerifiedSolverMod`
(`<= std3`, zero `sorry`):** -/
public theorem bwenVerifiedSolverTier2Module_ok :
    ModuleOk bwenVerifiedSolverTier2Env Src.VerifiedSolver.bwenVerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenVerifiedSolverMod_allWf
    bwenVerifiedSolverTier2Specs_names bwenVerifiedSolverTier2TableImpl

public theorem bwenVerifiedSolverTier2Specs_nodup :
    (bwenVerifiedSolverTier2Specs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenVerifiedSolverMod_checkAcyclicTrie
    bwenVerifiedSolverTier2Specs_names

public theorem bwenVerifiedSolverTier2Env_sat :
    bwenVerifiedSolverTier2Env.Sat bwenVerifiedSolverTier2Specs :=
  Env.Sat.ofTable bwenVerifiedSolverTier2Specs_nodup (fun _ h => h)

public theorem bwenVerifiedSolverTier2Env_has_verified_solve_arena :
    bwenVerifiedSolverTier2Env.Has "bwen_verified_solve_arena"
      bwenVerifiedSolveArenaTier2Spec :=
  Env.Sat.has
    (e := ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
      bwenVerifiedSolveArenaTier2Spec, true⟩)
    bwenVerifiedSolverTier2Env_sat
    (by simp [bwenVerifiedSolverTier2Specs, verifiedSolverTier2Specs]) (by xfree)

public theorem bwenVerifiedSolverTier2Env_has_solve_and_check_bytes :
    bwenVerifiedSolverTier2Env.Has "bwen_vsolv_solve_and_check_bytes"
      bwenVsolvSolveAndCheckBytesTier2Spec :=
  Env.Sat.has
    (e := ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenVsolvSolveAndCheckBytesTier2Spec, true⟩)
    bwenVerifiedSolverTier2Env_sat
    (by simp [bwenVerifiedSolverTier2Specs, verifiedSolverTier2Specs]) (by xfree)

#assert_std3 bwen_verified_solve_arena_tier2_wp
#assert_std3 bwen_vsolv_solve_and_check_bytes_tier2_wp
#assert_std3 bwenVerifiedSolverTier2TableImpl
#assert_std3 bwenVerifiedSolverTier2Module_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveEntry
