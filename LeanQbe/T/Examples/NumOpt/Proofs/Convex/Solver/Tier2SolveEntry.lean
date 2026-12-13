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

local macro "clear_dead_joins" : tactic =>
  `(tactic| repeat first
    | clear ‹∀ (_ : PUnit) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val []) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bits 64]) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bits 32]) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.float Fmt.d]) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bool]) (_ : Mem 64), _›
    | clear ‹Cont []›
    | clear ‹Cont [Ty.bits 64]›
    | clear ‹Cont [Ty.bits 32]›
    | clear ‹Cont [Ty.float Fmt.d]›
    | clear ‹Cont [Ty.bool]›)

local macro "clear_dead_heaps" : tactic =>
  `(tactic| repeat first
    | clear ‹(_ ⋆ _) _›
    | clear ‹Mem 64›)


private c0_subexpr_slice! entrySlice1 from bwen_verified_solve_arena_body at [] cut
  [k at [to_jnz 2, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0,
         to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
         to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF]]

private c0_subexpr_slice! entryParseSlice from bwen_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0,
   to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
   to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF] cut
  [k at [to_call "bwen_vsolv_parse_prob_arena", callSkip 1, to_jnz 1, jnzT]]

set_option maxHeartbeats 400000 in
private theorem entry_slice1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) mem)
    (hpl : plen.toNat = pb.length) (hal : alen.toNat = ab.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hab60 : ab.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hK : ∀ (pws0 aws wws : List (BitVec 64)) (nW pW ngW : BitVec 64) (m0 : Mem 64),
      (wlen &&& 7#64) = 0#64 →
      wws.length = wb.length / 8 → wb.length % 8 = 0 → 8 ≤ wws.length →
      bytes64 pws0 = pb → bytes64 aws = ab →
      alen.toNat = 8 * aws.length → bytes auxPtr ab = array64 auxPtr aws →
      1 ≤ nW.toNat → nW.toNat ≤ bwenMaxDim → 1 ≤ pW.toNat → pW.toNat ≤ bwenMaxDim →
      ngW.toNat ≤ pW.toNat →
      nW = pws0.getD 2 0#64 → pW = pws0.getD 3 0#64 → ngW = pws0.getD 4 0#64 →
      bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤ wb.length →
      bytes probPtr pb = (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, nW, pW, ngW,
        pws0.getD 5 0#64, pws0.getD 6 0#64, pws0.getD 7 0#64] ⋆
        array64 (probPtr + 64#64) (pws0.drop 8)) →
      (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, nW, pW, ngW,
          pws0.getD 5 0#64, pws0.getD 6 0#64, pws0.getD 7 0#64] ⋆
        array64 (probPtr + 64#64) (pws0.drop 8) ⋆ bytes auxPtr ab ⋆
        array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m0 →
      wp Γ Q X (k nW pW) m0) :
    wp Γ Q X (entrySlice1 probPtr plen alen workPtr wlen k) mem := by
  unfold entrySlice1
  by_cases hwLt64 : wlen.toNat < 64
  · sym =>
      fsteps
      tactic =>
        refine rejoin_unzeroed_ret0_t2 hQ hm fun _ _ _ _ _ pws P _ hdec hwb => ?_
        have hd := decodeProbWords_some_dims hdec
        have hwbEq := bwenVsolvWorkBytes_eq_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1
        dsimp only [bwenOutHdrBytes] at hwbEq; omega
  by_cases hwAl : (wlen &&& 7#64) ≠ 0#64
  · sym =>
      fsteps
      tactic =>
        refine rejoin_unzeroed_ret0_t2 hQ hm fun _ _ hAl _ _ _ _ _ _ _ => hwAl hAl
  replace hwAl : (wlen &&& 7#64) = 0#64 := Classical.not_not.mp hwAl
  have hw8 : wb.length % 8 = 0 := by have := toNat_mod8_of_and7 wlen hwAl; omega
  obtain ⟨wws, hwwsL, hwwsB⟩ :=
    GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmW8O⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64),
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mem := by
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
      array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
    unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    ftactic =>
        clear_dead_joins
        have hRet0W8 : ∀ m',
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 0#64, 0#64, 0#64, 0#64] ⋆
              OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
                array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m' →
            NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m' := by
          intro m' hm' hno
          refine rejoin_w8_ret0_t2 hQ hwwsL hw8 hwb60 hwwsGe8 ?_ hno
          unfold OpaqueFrame at hm'; dsimp only [zeroOutHdr]; exact sep_cast hm' (by ac_rfl)
        by_cases hAuxBad : alen ≠ 0#64 ∧ (alen &&& 7#64) ≠ 0#64
        · rcases hAuxBad with ⟨haNe, hAuxAl⟩
          have haPos : (0#64 : BitVec 64) < alen := by
            rw [BitVec.lt_def]; change 0 < alen.toNat
            have : alen.toNat ≠ 0 := fun h => haNe (BitVec.eq_of_toNat_eq h); omega
          sym =>
            fsteps
            tactic =>
              refine hRet0W8 _ ?_ fun _ _ _ _ haux _ _ _ _ _ => hAuxAl (haux haNe)
              dsimp only [ivNInfBits, ivPInfBits]; framecalc
        have hAuxOk : alen ≠ 0#64 → (alen &&& 7#64) = 0#64 :=
          fun haNe => Classical.not_not.mp fun h2 => hAuxBad ⟨haNe, h2⟩
        clear hAuxBad
        focus
          refine wp_join0
            (fun m0 => (array64 workPtr zeroOutHdr ⋆
              OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
                array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m0)
            (fun _ m0 hm0 => ?_) (fun _Ja hJa => ?_)
          rotate_left 1
          · sym =>
              fsteps
              · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
              · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
          clear_dead_joins
          revert hm0; clear_dead_heaps; intro hm0
          by_cases hpLt64 : plen.toNat < 64
          · sym =>
              fsteps
              tactic =>
                refine hRet0W8 _ (by dsimp only [zeroOutHdr] at hm0; exact hm0)
                  fun _ _ _ _ _ pws P hbp hdec _ => ?_
                have h8 := (decodeProbWords_some_dims hdec).1
                have hlen : pb.length = 8 * pws.length := by rw [← hbp, bytes64_length_eq]
                omega
          by_cases hpAl : (plen &&& 7#64) ≠ 0#64
          · sym =>
              fsteps
              tactic =>
                refine hRet0W8 _ (by dsimp only [zeroOutHdr] at hm0; exact hm0)
                  fun _ _ _ hpAl' _ _ _ _ _ _ => hpAl hpAl'
          replace hpAl : (plen &&& 7#64) = 0#64 := Classical.not_not.mp hpAl
          have hpb8 : pb.length % 8 = 0 := by have := toNat_mod8_of_and7 plen hpAl; omega
          obtain ⟨pws0, hpws0L, hpws0B⟩ :=
            GrindCheckers.Common.exists_words64 (pb.length / 8) pb (by omega)
          have h8pws0 : 8 * pws0.length ≤ 2 ^ 64 := by omega
          have hpws0Ge8 : 8 ≤ pws0.length := by omega
          have hab8 : ab.length % 8 = 0 := by
            by_cases ha0 : alen = 0#64
            · have : ab.length = 0 := by rw [← hal, ha0]; rfl
              omega
            · have := toNat_mod8_of_and7 alen (hAuxOk ha0); omega
          obtain ⟨aws, hawsL, hawsB⟩ :=
            GrindCheckers.Common.exists_words64 (ab.length / 8) ab (by omega)
          have h8aws : 8 * aws.length ≤ 2 ^ 64 := by omega
          have hAlenAws : alen.toNat = 8 * aws.length := by omega
          have hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws := by
            rw [← hawsB, array64_eq_bytes auxPtr aws h8aws]
          have hSpP0 : bytes probPtr pb =
              (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, pws0.getD 2 0#64,
                pws0.getD 3 0#64, pws0.getD 4 0#64, pws0.getD 5 0#64, pws0.getD 6 0#64,
                pws0.getD 7 0#64] ⋆ array64 (probPtr + 64#64) (pws0.drop 8)) := by
            rw [← hpws0B, ← array64_eq_bytes probPtr pws0 h8pws0,
              array64_split_at probPtr pws0 8 hpws0Ge8, list_take8_eq pws0 hpws0Ge8]
          let nW := pws0.getD 2 0#64; let pW := pws0.getD 3 0#64; let ngW := pws0.getD 4 0#64
          have hmP8O : (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, nW, pW, ngW,
              pws0.getD 5 0#64, pws0.getD 6 0#64, pws0.getD 7 0#64] ⋆
            OpaqueFrame (array64 (probPtr + 64#64) (pws0.drop 8) ⋆ bytes auxPtr ab ⋆
              array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m0 := by
            unfold OpaqueFrame at hm0 ⊢; rw [hSpP0] at hm0
            dsimp only [nW, pW, ngW]; exact sep_cast hm0 (by ac_rfl)
          clear hm0
          sym =>
            fsteps
            ftactic =>
              clear_dead_joins
              have hmP8 : (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, nW, pW, ngW,
                  pws0.getD 5 0#64, pws0.getD 6 0#64, pws0.getD 7 0#64] ⋆
                array64 (probPtr + 64#64) (pws0.drop 8) ⋆ bytes auxPtr ab ⋆
                array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m0 := by
                unfold OpaqueFrame at hmP8O; exact sep_cast hmP8O (by ac_rfl)
              clear hmP8O
              have hRet0P8 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m0 :=
                rejoin_w8_ret0_t2 hQ hwwsL hw8 hwb60 hwwsGe8
                  (by rw [hSpP0]; exact sep_cast hmP8 (by ac_rfl))
              refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
                (hProbSz (nW, pW, ngW, ()) _ _ X ?_)
              dsimp only [bwenProbBytesSizeSpec]
              let expPNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
              let expPBv := BitVec.ofNat 64 expPNat
              have hexpPLt := bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
              have hexpPToNat : expPBv.toNat = expPNat := toNat_ofNat_lt64 (by omega)
              by_cases hSzNe : expPBv ≠ plen
              · sym =>
                  fsteps
                  tactic =>
                    refine hRet0P8 fun _ _ _ _ _ pws' P hbp' hdec' _ => ?_
                    have hpEq : pws' = pws0 := bytes64_inj (hbp'.trans hpws0B.symm)
                    subst hpEq; have hd := decodeProbWords_some_dims hdec'
                    apply hSzNe; apply BitVec.eq_of_toNat_eq
                    rw [hexpPToNat, hpl]; dsimp only [expPNat, nW, pW, ngW]
                    rw [hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.2.2.2]; omega
              replace hSzNe : expPBv = plen := Classical.not_not.mp hSzNe
              dsimp only [expPBv, expPNat] at hSzNe
              sym =>
                fsteps
                ftactic =>
                  refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
                    (hWorkBytes (nW, pW, ngW, ()) _ _ X ?_)
                  dsimp only [bwenVsolvWorkBytesSpec]
                  let needNat := bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat
                  let needBv := BitVec.ofNat 64 needNat
                  have hneedLt := bwenVsolvWorkBytes_lt_2_60 nW.toNat pW.toNat ngW.toNat
                  have hneedToNat : needBv.toNat = needNat := toNat_ofNat_lt64 (by omega)
                  by_cases hNeed0 : needBv = 0#64
                  · sym =>
                      fsteps
                      tactic =>
                        refine hRet0P8 fun _ _ _ _ _ pws' P hbp' hdec' _ => ?_
                        have hpEq : pws' = pws0 := bytes64_inj (hbp'.trans hpws0B.symm)
                        subst hpEq; have hd := decodeProbWords_some_dims hdec'
                        have h0n : needNat = 0 := by rw [← hneedToNat, hNeed0]; rfl
                        dsimp only [needNat, nW, pW, ngW] at h0n
                        rw [hd.2.1, hd.2.2.1, hd.2.2.2.1] at h0n
                        exact bwenVsolvWorkBytes_ne_zero_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
                          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 h0n
                  by_cases hWlt : wlen.toNat < needBv.toNat
                  · sym =>
                      fsteps
                      tactic =>
                        refine hRet0P8 fun _ _ _ _ _ pws' P hbp' hdec' hwbLe => ?_
                        have hpEq : pws' = pws0 := bytes64_inj (hbp'.trans hpws0B.symm)
                        subst hpEq; have hd := decodeProbWords_some_dims hdec'
                        rw [hneedToNat] at hWlt; dsimp only [needNat, nW, pW, ngW] at hWlt
                        rw [hd.2.1, hd.2.2.1, hd.2.2.2.1] at hWlt; omega
                  dsimp only [needBv, needNat] at hNeed0 hWlt
                  have hneedNeN : needNat ≠ 0 := fun h0 =>
                    hNeed0 (BitVec.eq_of_toNat_eq (by rw [hneedToNat, h0]; rfl))
                  obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                    valid_dims_of_bwenVsolvWorkBytes_ne_zero hneedNeN
                  have hwGeNeed : needNat ≤ wb.length := by rw [hneedToNat] at hWlt; omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hK pws0 aws wws nW pW ngW m0 hwAl hwwsL hw8 hwwsGe8
                        hpws0B hawsB hAlenAws hAuxArrEq hn1 hnM hp1 hpM hngP rfl rfl rfl
                        hwGeNeed hSpP0 hmP8

private theorem entry_parse_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    {probPtr plen auxPtr alen workPtr wlen nW pW ngW : BitVec 64}
    {pb ab wb : List UInt8} {pws0 aws wws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwAl : (wlen &&& 7#64) = 0#64)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0) (hwwsGe8 : 8 ≤ wws.length)
    (hpws0B : bytes64 pws0 = pb) (hawsB : bytes64 aws = ab)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hn1 : 1 ≤ nW.toNat) (hnM : nW.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pW.toNat) (hpM : pW.toNat ≤ bwenMaxDim) (hngP : ngW.toNat ≤ pW.toNat)
    (hnW : nW = pws0.getD 2 0#64) (hpW : pW = pws0.getD 3 0#64) (hngW : ngW = pws0.getD 4 0#64)
    (hwGeNeed : bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤ wb.length)
    (hSpP0 : bytes probPtr pb = (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64,
      nW, pW, ngW, pws0.getD 5 0#64, pws0.getD 6 0#64,
      pws0.getD 7 0#64] ⋆ array64 (probPtr + 64#64) (pws0.drop 8)))
    (hmP8 : (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, nW, pW, ngW,
        pws0.getD 5 0#64, pws0.getD 6 0#64, pws0.getD 7 0#64] ⋆
      array64 (probPtr + 64#64) (pws0.drop 8) ⋆ bytes auxPtr ab ⋆
      array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m0)
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hK : ∀ (pws aws wwsZ : List (BitVec 64)) (psP : BwenProbStruct) (pbP : ProbBufs)
      (cfg0 : BwenVsolvCfgStruct) (st0 : BwenVsolvStateStruct) (sb0 : VsolvBufs)
      (RprobTail Rtail : Mem 64 → Prop) (probPtrWork cfgPtrWork stPtrWork : BitVec 64)
      (m1 : Mem 64),
      (wlen &&& 7#64) = 0#64 → wwsZ.length * 8 = wb.length →
      bytes64 pws = pb → bytes64 aws = ab → ParsedProbLayout probPtr pws psP pbP →
      1 ≤ psP.n.toNat → psP.n.toNat ≤ bwenMaxDim →
      1 ≤ psP.p.toNat → psP.p.toNat ≤ bwenMaxDim → psP.nGroups.toNat ≤ psP.p.toNat →
      bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length →
      alen.toNat = 8 * aws.length → bytes auxPtr ab = array64 auxPtr aws →
      EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat →
      probPtrWork ≠ 0#64 →
      (∀ st : BwenVsolvStateStruct,
        VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0) →
      (∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
        (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0) →
      FromProbHyp probPtr workPtr pb psP pbP RprobTail →
      SlabRevRawHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail →
      SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail →
      (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
          BwenVsolvStateMem stPtrWork st0 ⋆
          VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
          bytes auxPtr ab ⋆ R)) m1 →
      wp Γ Q X (k probPtrWork cfgPtrWork stPtrWork) m1) :
    wp Γ Q X (entryParseSlice probPtr plen workPtr nW pW k) m0 := by
  unfold entryParseSlice
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  let wwsZ := zeroOutHdr ++ wws.drop 8
  have hwwsZL : wwsZ.length = wws.length := by
    dsimp only [wwsZ, zeroOutHdr]; simp; omega
  have hwwsZ8 : wwsZ.length * 8 = wb.length := by omega
  have hneedWwsZ : bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤
      wwsZ.length * 8 := by omega
  obtain ⟨hdrWs0, ps0, cfg0, st0, sb0, Rtail, hhdr0L, hwf0,
      hSlabFwd, hSlabRevRaw, hSlabRevState⟩ :=
    vsolv_work_slab_split (workPtr := workPtr) (wws := wwsZ)
      hn1 hnM hp1 hpM hngP hneedWwsZ (by omega)
  have hhdr0Eq : hdrWs0 = zeroOutHdr := by
    obtain ⟨wb2, hwb2L, hmWb2, htake2, _⟩ :=
      hSlabRevRaw hdrWs0 ps0 cfg0 st0 sb0 ((bytes64 wwsZ).At workPtr)
        hhdr0L (hwf0 st0) (hSlabFwd _ rfl)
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
            bytes auxPtr ab ⋆ R)) m0 := by
        have hcomb : (array64 workPtr zeroOutHdr ⋆
            array64 (workPtr + 64#64) (wws.drop 8)) =
            bytes workPtr (bytes64 wwsZ) := by
          rw [← array64_eq_bytes workPtr wwsZ (by omega), array64_append]; rfl
        have hmZ : (bytes workPtr (bytes64 wwsZ) ⋆
            (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m0 := by
          rw [← hcomb, hSpP0]; exact sep_cast hmP8 (by ac_rfl)
        rw [hPDef, hCDef, hSDef]
        exact sep_cast (sep_mono hSlabFwd hmZ) (by ac_rfl)
      clear hmP8 hPtrsBv hSlabFwd
      refine head_wp_call (vs := (probPtr, plen, probPtrWork, ()))
        (by simp only [vals, Arg.val, hProbAddrEq])
        (hParse (probPtr, plen, probPtrWork, ()) _ _ X
          ⟨pb, ps0, _, hmSlab, hpl, hpb60, fun okP psP m1 hm1 hCompP hokP => ?_⟩)
      clear_dead_joins
      cases okP
      · sym =>
          fsteps
          tactic =>
            refine rejoin_slab_ret0_t2 hQ hwwsZ8 (hwf0 st0) hSlabRevRaw
              (by rw [hPDef, hCDef, hSDef] at hm1; exact sep_cast hm1 (by ac_rfl))
              fun hwNW _ _ hpAl' _ pws' P hbp' hdec' _ => ?_
            have hPneW : probPtrWork ≠ 0#64 :=
              hPDef ▸ (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hwGeNeed hwNW).1
            exact Bool.false_ne_true
              (hCompP hPneW hpAl' ⟨pws', P, hbp', hdec'⟩)
      obtain ⟨hprobWorkNe, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hokP rfl
      have hpwsEq : pws = pws0 := bytes64_inj (hpwsB.trans hpws0B.symm)
      subst hpwsEq
      have hpsN : psP.n = nW := hLayout.2.2.2.2.1.trans hnW.symm
      have hpsP : psP.p = pW := hLayout.2.2.2.2.2.1.trans hpW.symm
      have hpsNg : psP.nGroups = ngW := hLayout.2.2.2.2.2.2.1.trans hngW.symm
      obtain ⟨RprobTail, hToProb, hFromProb⟩ :=
        bwn1_probBuf_split (probOutPtr := probPtrWork) (R := emp) hLayout
      have hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail := by
        intro m' hm'; rw [hpsN, hpsP] at hm' ⊢; rw [← hPDef] at hm' ⊢
        have h1 := hFromProb m' hm'; rwa [hpwsB] at h1
      dsimp only [wp, Arg.val]; refine ⟨fun _ => ?_, fun h => nomatch h⟩
      rw [hStAddrEq, hCfgAddrEq, hProbAddrEq]
      exact hK pws aws wwsZ psP pbP cfg0 st0 sb0 RprobTail Rtail
        probPtrWork cfgPtrWork stPtrWork m1 hwAl hwwsZ8 hpwsB hawsB hLayout
        (hpsN ▸ hn1) (hpsN ▸ hnM) (hpsP ▸ hp1) (hpsP ▸ hpM)
        (hpsNg ▸ hpsP ▸ hngP) (hpsN ▸ hpsP ▸ hpsNg ▸ hwGeNeed) hAlenAws hAuxArrEq
        ⟨hpsN ▸ hpsP ▸ hPDef, hpsN ▸ hpsP ▸ hCDef, hpsN ▸ hpsP ▸ hSDef⟩
        hprobWorkNe (fun st => hpsN ▸ hpsP ▸ hpsNg ▸ hwf0 st)
        hToProb hFromProbP
        (by dsimp only; rw [hpsN, hpsP, hpsNg]; exact hSlabRevRaw)
        (by dsimp only; rw [hpsN, hpsP, hpsNg]; exact hSlabRevState)
        (by rw [hpsN, hpsP, hpsNg]; exact hm1)

private theorem entry_slices_eq (probPtr plen auxPtr alen workPtr wlen : Val i64) :
    bwen_verified_solve_arena_body Val Cont
      (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) =
      entrySlice1 probPtr plen alen workPtr wlen (fun nW pW =>
        entryParseSlice probPtr plen workPtr nW pW (fun pP cP sP =>
          postParseSubT2 auxPtr alen workPtr wlen nW pW pP cP sP)) := rfl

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
  refine func_wp_eq (entry_slices_eq probPtr plen auxPtr alen workPtr wlen) ?_
  refine entry_slice1_wp hProbSz hWorkBytes hm hpl hal hwl hpb60 hab60 hwb60 hQ ?_
  intro pws0 aws wws nW pW ngW m0 hwAl hwwsL hw8 hwwsGe8 hpws0B hawsB hAlenAws hAuxArrEq
    hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8
  refine entry_parse_slice_wp hParse hpl hwl hpb60 hwb60 hwAl hwwsL hw8 hwwsGe8
    hpws0B hawsB hAlenAws hAuxArrEq hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8 hQ ?_
  intro pws aws' wwsZ psP pbP cfg0 st0 sb0 RprobTail Rtail probPtrWork cfgPtrWork stPtrWork m1
    hwAl' hwwsZ8 hpwsB hawsB' hLayout hn1' hnM' hp1' hpM' hngP' hneedP hAlenAws' hAuxArrEq'
    hPtrs hprobWorkNe hwf0 hToProb hFromProbP hSlabRevRawP hRevStateP hm1
  have hpwsEq : pws = pws0 := bytes64_inj (hpwsB.trans hpws0B.symm)
  have hpsN : psP.n = nW := (hpwsEq ▸ hLayout.2.2.2.2.1).trans hnW.symm
  have hpsP : psP.p = pW := (hpwsEq ▸ hLayout.2.2.2.2.2.1).trans hpW.symm
  rw [← hpsN, ← hpsP]
  exact post_parse_tier2_wp hInit hCore hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ hwl
    hwAl' hwwsZ8 hpwsB hawsB' hLayout hn1' hnM' hp1' hpM' hngP' hneedP hAlenAws' hAuxArrEq' hPtrs
    hprobWorkNe hwf0 hToProb hFromProbP hSlabRevRawP hRevStateP hm1

private theorem and7_right_of_or_t2 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

set_option maxHeartbeats 600000 in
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
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := sep_cast hm' (by ac_rfl)
    rw [hcomb] at hm1; exact sep_cast hm1 (by ac_rfl)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmSplit⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64),
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mem := by
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
      array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
    unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)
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
    unfold OpaqueFrame at hm'; exact hRet0W8 m' (sep_cast hm' (by ac_rfl)) hno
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
                    hComp hnwW hnwP (and7_right_of_or_t2 workPtr wlen hwAl')
                      (and7_right_of_or_t2 probPtr plen hpAl')
                      (fun ha => and7_right_of_or_t2 auxPtr 0#64 (hAux' ha).2)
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
                    hComp hnwW hnwP (and7_right_of_or_t2 workPtr wlen hwAl')
                      (and7_right_of_or_t2 probPtr plen hpAl')
                      (fun ha => and7_right_of_or_t2 auxPtr alen (hAux' ha).2)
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
