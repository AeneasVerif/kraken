/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryPost
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.SolveEntry`: Master Byte Entrypoint WP Proof (`<= std3`)

Verifies `bwen_vsolv_solve_and_check_bytes` (`bwen_verified_solver.h:918-1052`) against
`bwenVsolvSolveAndCheckBytesSpec` (helpers in `SolveEntryHelpers`, post-parse phases in
`SolveEntryPost`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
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
    (hQ : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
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
        refine rejoin_unzeroed_ret0_gen hQ hm fun _ _ _ _ _ pws P _ hdec hwb => ?_
        have hd := decodeProbWords_some_dims hdec
        have hwbEq := bwenVsolvWorkBytes_eq_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1
        dsimp only [bwenOutHdrBytes] at hwbEq; omega
  by_cases hwAl : (wlen &&& 7#64) ≠ 0#64
  · sym =>
      fsteps
      tactic =>
        refine rejoin_unzeroed_ret0_gen hQ hm fun _ _ hAl _ _ _ _ _ _ _ => hwAl hAl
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
          refine rejoin_w8_ret0_gen hQ hwwsL hw8 hwb60 hwwsGe8 ?_ hno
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
                rejoin_w8_ret0_gen hQ hwwsL hw8 hwb60 hwwsGe8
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
    (hQ : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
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
            refine rejoin_slab_ret0_gen hQ hwwsZ8 (hwf0 st0) hSlabRevRaw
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
          postParseSub auxPtr alen workPtr wlen nW pW pP cP sP)) := rfl

/-- Shared entry-to-`solve_core` harness for `bwen_verified_solve_arena_body` (`<= std3`):
executes header zeroing, sizing, arena parsing, aux-cfg decoding, `init_state_arena`, and optional
warm-start loading, handing off directly at the `bwen_vsolv_solve_core` call! -/
public theorem bwen_verified_solve_arena_entry_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) mem)
    (hpl : plen.toNat = pb.length) (hal : alen.toNat = ab.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hab60 : ab.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hRet0 : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hCoreK : ∀ (pws aws wwsZ : List (BitVec 64)) (psP : BwenProbStruct) (pbP : ProbBufs)
      (cfgW : BwenVsolvCfgStruct) (st1 : BwenVsolvStateStruct) (sbW : VsolvBufs)
      (RprobTail Rtail : Mem 64 → Prop) (probPtrWork cfgPtrWork stPtrWork : BitVec 64)
      (mWS : Mem 64),
      (wlen &&& 7#64) = 0#64 → wwsZ.length * 8 = wb.length →
      bytes64 pws = pb → bytes64 aws = ab → ParsedProbLayout probPtr pws psP pbP →
      1 ≤ psP.n.toNat → psP.n.toNat ≤ bwenMaxDim →
      1 ≤ psP.p.toNat → psP.p.toNat ≤ bwenMaxDim → psP.nGroups.toNat ≤ psP.p.toNat →
      bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length →
      EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat →
      probPtrWork ≠ 0#64 → stPtrWork ≠ 0#64 →
      CfgAfterAuxFull aws psP.p.toNat cfgW →
      VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 →
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW →
      FromProbHyp probPtr workPtr pb psP pbP RprobTail →
      SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail →
      (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
        VsolvStateMem stPtrWork st1 sbW ⋆
        (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS →
      Γ "bwen_vsolv_solve_core" [i64, i64, i64] [.bool]
        (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS
        (fun rets m3 => wp Γ Q X
          (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork rets.1) m3) X) :
    Func.wp Γ bwen_verified_solve_arena_body
      (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) mem Q X := by
  refine func_wp_eq (entry_slices_eq probPtr plen auxPtr alen workPtr wlen) ?_
  refine entry_slice1_wp hProbSz hWorkBytes hm hpl hal hwl hpb60 hab60 hwb60 hRet0 ?_
  intro pws0 aws wws nW pW ngW m0 hwAl hwwsL hw8 hwwsGe8 hpws0B hawsB hAlenAws hAuxArrEq
    hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8
  refine entry_parse_slice_wp hParse hpl hwl hpb60 hwb60 hwAl hwwsL hw8 hwwsGe8
    hpws0B hawsB hAlenAws hAuxArrEq hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8 hRet0 ?_
  intro pws aws' wwsZ psP pbP cfg0 st0 sb0 RprobTail Rtail probPtrWork cfgPtrWork stPtrWork m1
    hwAl' hwwsZ8 hpwsB hawsB' hLayout hn1' hnM' hp1' hpM' hngP' hneedP hAlenAws' hAuxArrEq'
    hPtrs hprobWorkNe hwf0 hToProb hFromProbP hSlabRevRawP hRevStateP hm1
  have hpwsEq : pws = pws0 := bytes64_inj (hpwsB.trans hpws0B.symm)
  have hpsN : psP.n = nW := (hpwsEq ▸ hLayout.2.2.2.2.1).trans hnW.symm
  have hpsP : psP.p = pW := (hpwsEq ▸ hLayout.2.2.2.2.2.1).trans hpW.symm
  rw [← hpsN, ← hpsP]
  exact post_parse_wp_cont hInit hRet0 hwl hwAl' hwwsZ8 hpwsB hn1' hnM' hp1' hpM' hngP' hneedP
    hAlenAws' hAuxArrEq' hPtrs hprobWorkNe hwf0 hToProb hSlabRevRawP hm1
    fun cfgW st1 sbW mWS hst0 hCfgW hptrs1 hwfW hmCore =>
      hCoreK pws aws' wwsZ psP pbP cfgW st1 sbW RprobTail Rtail probPtrWork cfgPtrWork stPtrWork mWS
        hwAl' hwwsZ8 hpwsB hawsB' hLayout hn1' hnM' hp1' hpM' hngP' hneedP hPtrs hprobWorkNe hst0
        hCfgW hptrs1 hwfW hFromProbP hRevStateP hmCore

/-- Master arena `bwen_verified_solve_arena` WP theorem (`<= std3`): zero pointer `NULL`/alignment
checks, full certified Fenchel duality, unconditional Tier-1 code-level convergence, and
unconditional `hRun`-free completeness (`ows.getD 6 0#64 = BitVec.ofNat 64 P.n`). -/
public theorem bwen_verified_solve_arena_wp (Γ : Env)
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
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreSpec) :
    ∀ xs m Q X, bwenVerifiedSolveArenaSpec xs m Q X →
      Func.wp Γ bwen_verified_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb60, hab60, hwb60, hQ⟩
  refine func_wp_eq (entry_slices_eq probPtr plen auxPtr alen workPtr wlen) ?_
  refine entry_slice1_wp hProbSz hWorkBytes hm hpl hal hwl hpb60 hab60 hwb60
    (ret0PostQ_of_solvePostQ hQ) ?_
  intro pws0 aws wws nW pW ngW m0 hwAl hwwsL hw8 hwwsGe8 hpws0B hawsB hAlenAws hAuxArrEq
    hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8
  refine entry_parse_slice_wp hParse hpl hwl hpb60 hwb60 hwAl hwwsL hw8 hwwsGe8
    hpws0B hawsB hAlenAws hAuxArrEq hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8
    (ret0PostQ_of_solvePostQ hQ) ?_
  intro pws aws' wwsZ psP pbP cfg0 st0 sb0 RprobTail Rtail probPtrWork cfgPtrWork stPtrWork m1
    hwAl' hwwsZ8 hpwsB hawsB' hLayout hn1' hnM' hp1' hpM' hngP' hneedP hAlenAws' hAuxArrEq'
    hPtrs hprobWorkNe hwf0 hToProb hFromProbP hSlabRevRawP hRevStateP hm1
  have hpwsEq : pws = pws0 := bytes64_inj (hpwsB.trans hpws0B.symm)
  have hpsN : psP.n = nW := (hpwsEq ▸ hLayout.2.2.2.2.1).trans hnW.symm
  have hpsP : psP.p = pW := (hpwsEq ▸ hLayout.2.2.2.2.2.1).trans hpW.symm
  rw [← hpsN, ← hpsP]
  exact post_parse_wp hInit hCore hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ hwl hwAl'
    hwwsZ8 hpwsB hawsB' hLayout hn1' hnM' hp1' hpM' hngP' hneedP hAlenAws' hAuxArrEq' hPtrs
    hprobWorkNe hwf0 hToProb hFromProbP hSlabRevRawP hRevStateP hm1

private theorem and7_right_of_or_e (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

set_option maxHeartbeats 600000 in
/-- Thin C/ABI wrapper `bwen_vsolv_solve_and_check_bytes` WP proof (`<= std3`), delegating to
`bwen_verified_solve_arena` after checking `NULL` and 8-byte pointer alignment. -/
public theorem bwen_vsolv_solve_and_check_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_verified_solve_arena" bwenVerifiedSolveArenaSpec) :
    ∀ xs m Q X, bwenVsolvSolveAndCheckBytesSpec xs m Q X →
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
                    hComp hnwW hnwP (and7_right_of_or_e workPtr wlen hwAl')
                      (and7_right_of_or_e probPtr plen hpAl')
                      (fun ha => and7_right_of_or_e auxPtr 0#64 (hAux' ha).2)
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
                    hComp hnwW hnwP (and7_right_of_or_e workPtr wlen hwAl')
                      (and7_right_of_or_e probPtr plen hpAl')
                      (fun ha => and7_right_of_or_e auxPtr alen (hAux' ha).2)
                      pws P hbp hdec hwb)⟩)

#assert_std3 bwen_verified_solve_arena_wp
#assert_std3 bwen_vsolv_solve_and_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
