/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesPost
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.CheckBytes`: WP Proof for `bwen_pwq_l0_check_bytes` (`<= std3`)

Verifies Function 18 (`bwen_pwq_l0_check_bytes`, `bwen_pwq_l0_checker.h:1138-1242`):
validates buffer guards and the `PWC1` certificate header, carves the caller-supplied byte
buffer `work` into `pool_pHi`, `pool_beta`, `BwenPwqProb`, `BwenPwqState`, and all `13` scratch
arrays (plus `eff_hi`), chains `pwq1_work_bytes`, `pwq1_parse_prob_bytes`, `pwq1_validate_prob`,
optional `has_obbt` bound copy, Cauchy–Schwarz constants, `pwq1_replay_stream`, inline unseen-`X`
certification, and final gap check, producing `BwenPwqL0CheckerBytesWitness`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytes

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesPost
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
  (list_set_getD_eq nat_le_pow64_of_pow60 nat_lt_pow64_of_pow60)
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. 10-Slice AST Decomposition -/

private c0_subexpr_slice! cbUpperHalf from bwen_pwq_l0_check_bytes_body at []
  cut [k_av at [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0,
   after_call "pwq1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "pwq1_parse_prob_bytes", to_jnz 1, jnzT,
   to_group 1, body 0,
   after_call "pwq1_validate_prob", to_jnz 1, jnzT]]

private c0_subexpr! cbLowerHalf from bwen_pwq_l0_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0,
   after_call "pwq1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "pwq1_parse_prob_bytes", to_jnz 1, jnzT,
   to_group 1, body 0,
   after_call "pwq1_validate_prob", to_jnz 1, jnzT]

private c0_subexpr_slice! sTop from cbUpperHalf at []
  cut [k at [to_jnz 3, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! sMidInit from cbUpperHalf at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! sAfterInit from cbUpperHalf at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_jnz 6, jnzF]]

private c0_subexpr_slice! sAfterGuards from cbUpperHalf at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF]
  cut [k at [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT,
    to_jnz 1, jnzF, to_group 1, body 0]]

private c0_subexpr_slice! sAfterMinEff from cbUpperHalf at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0]
  cut [k at [after_call "pwq1_work_bytes",
    to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0, to_jnz 1, jnzF,
    after_call "pwq1_parse_prob_bytes", to_jnz 1, jnzT]]

private c0_subexpr_slice! sAfterParse from cbUpperHalf at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0,
   after_call "pwq1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "pwq1_parse_prob_bytes", to_jnz 1, jnzT]
  cut [k at [to_group 1, body 0, after_call "pwq1_validate_prob", to_jnz 1, jnzT]]

private c0_subexpr_slice! sAfterVal from cbLowerHalf at []
  cut [k at [to_group 1, body 0]]

private c0_subexpr_slice! sAfterObbt from cbLowerHalf at [to_group 1, body 0]
  cut [k at [after_call "f64_mul_hi", after_call "f64_sub_lo", to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT]]

private c0_subexpr_slice! sCsInit from cbLowerHalf at
  [to_group 1, body 0,
   after_call "f64_mul_hi", after_call "f64_sub_lo", to_group 1, entry, to_jnz 1, jnzT, to_jnz 1,
     jnzT]
  cut [k at [after_call "f64_div_hi", after_call "f64_mul_hi", after_call "f64_div_hi",
    to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT]]

private c0_subexpr_slice! sScalars from cbLowerHalf at
  [to_group 1, body 0,
   after_call "f64_mul_hi", after_call "f64_sub_lo", to_group 1, entry, to_jnz 1, jnzT, to_jnz 1,
     jnzT,
   after_call "f64_div_hi", after_call "f64_mul_hi", after_call "f64_div_hi",
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT]
  cut [k at [to_loop 1]]

private theorem cb_body_decomp (probPtr plen certPtr clen workPtr wlen : Val i64) :
    bwen_pwq_l0_check_bytes_body Val Cont (probPtr, plen, certPtr, clen, workPtr, wlen, ()) =
      sTop workPtr wlen (
      sMidInit workPtr (
      sAfterInit probPtr plen certPtr clen (
      sAfterGuards certPtr clen workPtr
        (fun clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV compDB hasObbtB =>
      sAfterMinEff probPtr plen workPtr wlen clenW kBit poolMBV maxDBV compDB
        (fun ph2 ph3 hdrTailBV strideBV poolPHiPtr poolBetaPtr probPtrW stOff =>
      sAfterParse certPtr workPtr flagsBit nCompsBit compDB ph3 probPtrW
        (fun lam0Ptr compPtrV =>
      sAfterVal workPtr maxDBV hasObbtB ph2 ph3 strideBV poolPHiPtr poolBetaPtr probPtrW stOff
        (fun stPtr =>
      sAfterObbt workPtr ph2 (fun nf nuHi denomLo =>
      sCsInit workPtr stPtr nf nuHi denomLo (
      sScalars flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV hdrTailBV strideBV stPtr (
      pwqCbAfterCsSub certPtr workPtr clenW poolMBV ph2 ph3 probPtrW lam0Ptr compPtrV
        stPtr)))))))))) := by
  c0_ast_rfl

/-! ## 2. Slice WP Proofs (`cb_scalars_wp` .. `cb_top_wp`) -/

private abbrev PwqCbStW1Ptrs (workPtr : BitVec 64)
    (o0 o1 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 : Nat)
    (stW1 : List (BitVec 64)) : Prop :=
  stW1.getD 7 0#64 = workPtr + BitVec.ofNat 64 o0 ∧
  stW1.getD 8 0#64 = workPtr + BitVec.ofNat 64 o1 ∧
  stW1.getD 9 0#64 = workPtr + BitVec.ofNat 64 o4 ∧
  stW1.getD 10 0#64 = workPtr + BitVec.ofNat 64 o5 ∧
  stW1.getD 11 0#64 = workPtr + BitVec.ofNat 64 o6 ∧
  stW1.getD 12 0#64 = workPtr + BitVec.ofNat 64 o7 ∧
  stW1.getD 13 0#64 = workPtr + BitVec.ofNat 64 o8 ∧
  stW1.getD 14 0#64 = workPtr + BitVec.ofNat 64 o9 ∧
  stW1.getD 15 0#64 = workPtr + BitVec.ofNat 64 o10 ∧
  stW1.getD 16 0#64 = workPtr + BitVec.ofNat 64 o11 ∧
  stW1.getD 17 0#64 = workPtr + BitVec.ofNat 64 o12 ∧
  stW1.getD 18 0#64 = workPtr + BitVec.ofNat 64 o13 ∧
  stW1.getD 19 0#64 = workPtr + BitVec.ofNat 64 o14 ∧
  stW1.getD 20 0#64 = workPtr + BitVec.ofNat 64 o15

private theorem cb_scalars_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      nCoeffHi etaN : BitVec 64}
    {stW2 : List (BitVec 64)} {RstInitSh : Mem 64 → Prop} {m2 : Mem 64}
    {k : Expr Val Cont [i64]}
    (hstW2L : stW2.length = 38)
    (hstW2Fields :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      PwqCbStW1Ptrs workPtr L.o0 L.o1 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11 L.o12 L.o13 L.o14
        L.o15 stW2 ∧ stW2.getD 33 0#64 = nCoeffHi ∧ stW2.getD 34 0#64 = etaN)
    (hm2 :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW2 ⋆ RstInitSh) m2)
    (hk : ∀ (stInit : BwenPwqStateStruct) (mFin : Mem 64),
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      (stInit.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 ∧
       stInit.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 ∧
       stInit.pWork2n = workPtr + BitVec.ofNat 64 L.o4 ∧
       stInit.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 ∧
       stInit.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 ∧
       stInit.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 ∧
       stInit.pStackMm = workPtr + BitVec.ofNat 64 L.o8 ∧
       stInit.pClG = workPtr + BitVec.ofNat 64 L.o9 ∧
       stInit.pMpMax = workPtr + BitVec.ofNat 64 L.o10 ∧
       stInit.pMpCnt = workPtr + BitVec.ofNat 64 L.o11 ∧
       stInit.pCjBuf = workPtr + BitVec.ofNat 64 L.o12 ∧
       stInit.pDhpBuf = workPtr + BitVec.ofNat 64 L.o13 ∧
       stInit.pTmpBeta = workPtr + BitVec.ofNat 64 L.o14 ∧
       stInit.pEffHi = workPtr + BitVec.ofNat 64 L.o15 ∧
       stInit.flags = flagsBit ∧ stInit.cardK = kBit ∧
       stInit.poolM = poolMBV ∧ stInit.maxDepth = maxDBV ∧
       stInit.nComps = nCompsBit ∧ stInit.nEvents = nEventsBit ∧
       stInit.stride = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) ∧
       stInit.poolLen = 0#64 ∧ stInit.sp = 0#64 ∧
       stInit.curPos = BitVec.ofNat 64 (8 + ph3.toNat +
         if pwq1HasCompDist flagsBit then ph3.toNat else 0) ∧
       stInit.leavesChecked = 0#64 ∧ stInit.deltaMin = dminBit ∧ stInit.minDLo = ivPInfBits) →
      stInit.nCoeffHi = nCoeffHi → stInit.etaN = etaN →
      (BwenPwqStateMem (workPtr + BitVec.ofNat 64 L.o3) stInit ⋆ RstInitSh) mFin →
      wp Γ Q X k mFin) :
    let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
    wp Γ Q X (sScalars flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV
      (BitVec.ofNat 64 (8 + ph3.toNat + if pwq1HasCompDist flagsBit then ph3.toNat else 0))
      (BitVec.ofNat 64 (bwenAlign8 ph3.toNat)) (workPtr + BitVec.ofNat 64 L.o3) k) m2 := by
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o3 := L.o3; let o4 := L.o4; let o5 := L.o5; let o6 := L.o6
  let o7 := L.o7; let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  have hm2' : (array64 (workPtr + BitVec.ofNat 64 o3) stW2 ⋆ RstInitSh) m2 := hm2
  clear hm2
  change wp Γ Q X (sScalars flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV
    (BitVec.ofNat 64 (8 + ph3.toNat + if pwq1HasCompDist flagsBit then ph3.toNat else 0))
    (BitVec.ofNat 64 (bwenAlign8 ph3.toNat)) (workPtr + BitVec.ofNat 64 o3) k) m2
  unfold sScalars
  generalize hstPtr : workPtr + BitVec.ofNat 64 o3 = stPtr at hm2' ⊢
  let hdrTailBV : BitVec 64 := BitVec.ofNat 64 (8 + ph3.toNat +
    if pwq1HasCompDist flagsBit then ph3.toNat else 0)
  let strideBV : BitVec 64 := BitVec.ofNat 64 (bwenAlign8 ph3.toNat)
  have hL := hstW2L
  refine wp_st_i64 21 rfl (hL ▸ (by decide : 21 < 38)) hm2' fun m hm => ?_
  have hL := len38_set hL 21 flagsBit
  refine wp_st_i64 22 rfl (hL ▸ (by decide : 22 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 22 kBit
  refine wp_st_i64 23 rfl (hL ▸ (by decide : 23 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 23 poolMBV
  refine wp_st_i64 24 rfl (hL ▸ (by decide : 24 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 24 maxDBV
  refine wp_st_i64 25 rfl (hL ▸ (by decide : 25 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 25 nCompsBit
  refine wp_st_i64 26 rfl (hL ▸ (by decide : 26 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 26 nEventsBit
  refine wp_st_i64 27 rfl (hL ▸ (by decide : 27 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 27 strideBV
  refine wp_st_i64 28 rfl (hL ▸ (by decide : 28 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 28 0#64
  refine wp_st_i64 29 rfl (hL ▸ (by decide : 29 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 29 0#64
  refine wp_st_i64 30 rfl (hL ▸ (by decide : 30 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 30 hdrTailBV
  refine wp_st_i64 31 rfl (hL ▸ (by decide : 31 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 31 0#64
  refine wp_st_f64 32 rfl (hL ▸ (by decide : 32 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 32 dminBit
  c0_hfast_nogrp_nobound
  refine wp_st_f64 35 rfl (hL ▸ (by decide : 35 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 35 ivPInfBits
  refine wp_st_i64_zero rfl (hL ▸ (by decide : 0 < 38)) hm fun m hm => ?_
  have hL := len38_set hL 0 0#64
  refine wp_st_i64 4 rfl (hL ▸ (by decide : 4 < 38)) hm fun mFin hmFin => ?_
  let stInit : BwenPwqStateStruct :=
    { cert :=
        { certified := 0#64, D_lo := stW2.getD 1 0#64, P_hi := stW2.getD 2 0#64,
          gap_hi := stW2.getD 3 0#64, err_code := 0#64,
          tmp_lo := stW2.getD 5 0#64, tmp_hi := stW2.getD 6 0#64 },
      pPoolPHi := workPtr + BitVec.ofNat 64 o0, pPoolBeta := workPtr + BitVec.ofNat 64 o1,
      pWork2n := workPtr + BitVec.ofNat 64 o4, pColNormHi := workPtr + BitVec.ofNat 64 o5,
      pColNormOk := workPtr + BitVec.ofNat 64 o6, pStackAssign := workPtr + BitVec.ofNat 64 o7,
      pStackMm := workPtr + BitVec.ofNat 64 o8, pClG := workPtr + BitVec.ofNat 64 o9,
      pMpMax := workPtr + BitVec.ofNat 64 o10, pMpCnt := workPtr + BitVec.ofNat 64 o11,
      pCjBuf := workPtr + BitVec.ofNat 64 o12, pDhpBuf := workPtr + BitVec.ofNat 64 o13,
      pTmpBeta := workPtr + BitVec.ofNat 64 o14, pEffHi := workPtr + BitVec.ofNat 64 o15,
      flags := flagsBit, cardK := kBit, poolM := poolMBV, maxDepth := maxDBV,
      nComps := nCompsBit, nEvents := nEventsBit, stride := strideBV,
      poolLen := 0#64, sp := 0#64, curPos := hdrTailBV, leavesChecked := 0#64,
      deltaMin := dminBit, nCoeffHi := nCoeffHi, etaN := etaN, minDLo := ivPInfBits,
      curDualFit := stW2.getD 36 0#64, curCtHi := stW2.getD 37 0#64 }
  have hPkEq : (((((((((((((((stW2.set 21 flagsBit).set 22 kBit).set 23 poolMBV).set 24 maxDBV
      ).set 25 nCompsBit).set 26 nEventsBit).set 27 strideBV).set 28 0#64).set 29 0#64
      ).set 30 hdrTailBV).set 31 0#64).set 32 dminBit).set 35 ivPInfBits).set 0 0#64).set 4 0#64) =
      pwqStList stInit := by
    rcases hstW2Fields with ⟨⟨hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16,
      hw17, hw18, hw19, hw20⟩, hw33, hw34⟩
    rw [list38_sets_scalars_eq stW2 hstW2L 0#64 0#64 flagsBit kBit poolMBV maxDBV
      nCompsBit nEventsBit strideBV 0#64 0#64 hdrTailBV 0#64 dminBit ivPInfBits,
      hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20,
      hw33, hw34]
    rfl
  have hmFin' : (array64 stPtr (pwqStList stInit) ⋆ RstInitSh) mFin := hPkEq ▸ hmFin
  rw [← pwqStList_eq] at hmFin'
  subst hstPtr
  exact hk stInit mFin
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl hmFin'

private theorem cb_cs_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {workPtr flagsBit ph2 ph3 nf nuHi denomLo : BitVec 64}
    {stW1 : List (BitVec 64)} {P : UnifiedProb} {Rrest : Mem 64 → Prop} {m1 : Mem 64}
    {k : Expr Val Cont [i64]}
    (hnM : ph2.toNat ≤ pwq1MaxDim) (hPn : P.n = ph2.toNat)
    (hDenF : f64IsFinite denomLo = true) (hDenPos : 0 < f64ValRat denomLo)
    (hNuF : f64IsFinite nuHi = true) (hnfEq : nf = f64OfInt (ph2.toNat : Int))
    (hNuGe : (P.n : Rat) * u64 ≤ f64ValRat nuHi)
    (hDenLe : f64ValRat denomLo ≤ 1 - f64ValRat nuHi)
    (hstW1L : stW1.length = 38)
    (hstW1Ptrs :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      PwqCbStW1Ptrs workPtr L.o0 L.o1 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11 L.o12 L.o13 L.o14
        L.o15 stW1)
    (hErrCb : ∀ (ows stW' : List (BitVec 64)) (m' : Mem 64),
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      ows.length = 8 → stW'.length = 38 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆ Rrest) m' →
      Q (0#64, ()) m')
    (hm1 :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          Rrest)) m1)
    (hk : ∀ (nCoeffHi etaN : BitVec 64) (stW2 : List (BitVec 64)) (m2 : Mem 64),
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      PwqCsConstsOk P.n nCoeffHi etaN → stW2.length = 38 →
      (PwqCbStW1Ptrs workPtr L.o0 L.o1 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11 L.o12 L.o13 L.o14
        L.o15 stW2 ∧ stW2.getD 33 0#64 = nCoeffHi ∧ stW2.getD 34 0#64 = etaN) →
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW2 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          Rrest)) m2 →
      wp Γ Q X k m2) :
    let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
    wp Γ Q X (sCsInit workPtr (workPtr + BitVec.ofNat 64 L.o3) nf nuHi denomLo k) m1 := by
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let o3 := L.o3
  let RstInitSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      Rrest)
  have hm1' : (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆ RstInitSh) m1 := hm1
  clear hm1
  have hErrInit : ∀ (ows stW' : List (BitVec 64)) (m' : Mem 64),
      ows.length = 8 → stW'.length = 38 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 o3) stW' ⋆ Rrest) m' →
      Q (0#64, ()) m' := hErrCb
  change wp Γ Q X (sCsInit workPtr (workPtr + BitVec.ofNat 64 o3) nf nuHi denomLo k) m1
  subst hnfEq
  unfold sCsInit
  generalize hstPtr : workPtr + BitVec.ofNat 64 o3 = stPtr at hm1' hErrInit ⊢
  refine head_wp_call (vs := (nuHi, denomLo, ())) rfl (hDivHi _ m1 _ X fun nCoeffHi hNCoeff => ?_)
  refine wp_st_f64 33 rfl (hstW1L ▸ (by decide : 33 < 38)) hm1' fun m1a hm1a => ?_
  have hpk33L : (stW1.set 33 nCoeffHi).length = 38 := len38_set hstW1L 33 nCoeffHi
  c0_hfast_nogrp_nobound
  refine head_wp_call (vs := (f64OfInt (ph2.toNat : Int), ivEtaBits, ())) rfl
    (hMulHi _ m1a _ X fun nEtaHi hNEta => ?_)
  refine head_wp_call (vs := (nEtaHi, denomLo, ())) rfl (hDivHi _ m1a _ X fun etaN hEtaN => ?_)
  refine wp_st_f64 34 rfl (hpk33L ▸ (by decide : 34 < 38)) hm1a fun m2 hm2 => ?_
  let pk33 := stW1.set 33 nCoeffHi
  let pk34 := pk33.set 34 etaN
  have hpk34L : pk34.length = 38 := len38_set hpk33L 34 etaN
  refine wp_join_group (fun _ m' => (array64 stPtr pk34 ⋆ RstInitSh) m')
    (fun _ _ m' hm' => by
      have hUn : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
          0#64, 0#64] ⋆ (array64 stPtr pk34 ⋆ Rrest)) m' := by
        dsimp only [RstInitSh] at hm'; unfold Shield at hm'; exact sep_cast hm' (by fperm)
      exact wp_cb_err_ret0 (val := 5#64) rfl (by decide) hUn fun m'' hm'' =>
        hErrInit _ _ m'' rfl hpk34L (sep_cast hm'' (by fperm)))
    (fun _ hJ => ?_)
  have h33Lt : 33 < pk34.length := hpk34L ▸ (by decide : 33 < 38)
  have h34Lt : 34 < pk34.length := hpk34L ▸ (by decide : 34 < 38)
  have h33 : pk34[33]'h33Lt = nCoeffHi := by
    rw [getElem_eq_getD pk34 0#64 h33Lt rfl]; dsimp only [pk34, pk33]
    rw [L0Card.MathHelpers.Kit.list_set_getD_eq _ _ _ _ _ (hpk33L ▸ (by decide : 34 < 38)),
      ite_eq_right (by decide),
      L0Card.MathHelpers.Kit.list_set_getD_eq _ _ _ _ _ (hstW1L ▸ (by decide : 33 < 38)),
      ite_eq_left rfl]
  have h34 : pk34[34]'h34Lt = etaN := by
    rw [getElem_eq_getD pk34 0#64 h34Lt rfl]; dsimp only [pk34]
    rw [L0Card.MathHelpers.Kit.list_set_getD_eq _ _ _ _ _ (hpk33L ▸ (by decide : 34 < 38)),
      ite_eq_left rfl]
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_f64_array64 h33Lt hm2) ?_
  c0_hsplit_nobound
  · have hNcF : f64IsFinite nCoeffHi = true := by
      rw [← h33]; exact (f64IsFinite_iff_expMask _).mpr hc
    c0_hfast_nogrp_nobound
    refine head_wp_load rfl (loadVal_f64_array64 h34Lt hm2) ?_
    c0_hsplit_nobound
    · have hEtF : f64IsFinite etaN = true := by
        rw [← h34]; exact (f64IsFinite_iff_expMask _).mpr hc
      obtain ⟨_, _, _, hNcGe⟩ := hNCoeff hNcF
      obtain ⟨hNEtaF, _, _, hEtGe⟩ := hEtaN hEtF
      obtain ⟨_, _, hNEtaGe⟩ := hNEta hNEtaF
      have hNfEq := uitofp64_exact_lt_2_53 ph2.toNat (Nat.lt_of_le_of_lt hnM (by decide))
      have hEtaEq : f64ValRat ivEtaBits = 2 * eta64 := f64ValRat_ivEta
      have hCsOk : PwqCsConstsOk P.n nCoeffHi etaN := by
        refine ⟨hNcF, hEtF, nuHi, denomLo, hNuF, hDenF, hNuGe, hDenLe, hDenPos, hNcGe, ?_⟩
        rw [hPn]; change f64ValRat (f64OfInt (ph2.toNat : Int)) *
          f64ValRat ivEtaBits ≤ f64ValRat nEtaHi at hNEtaGe
        rw [hNfEq.2, hEtaEq] at hNEtaGe
        have hEtaPos : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
        have hNnn : (0 : Rat) ≤ (ph2.toNat : Rat) := by exact_mod_cast Nat.zero_le ph2.toNat
        have h1 : (ph2.toNat : Rat) * eta64 ≤ f64ValRat nEtaHi := by
          have hle : eta64 ≤ 2 * eta64 := by
            have h0 : eta64 + 0 ≤ eta64 + eta64 := Rat.add_le_add_left.mpr hEtaPos
            rw [Rat.add_zero] at h0
            have h2e : (2 : Rat) * eta64 = eta64 + eta64 := by
              rw [show (2 : Rat) = 1 + 1 from Rat.intCast_add 1 1, Rat.add_mul, Rat.one_mul]
            rwa [h2e]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle hNnn) hNEtaGe
        have hDiv : ((ph2.toNat : Rat) * eta64) / f64ValRat denomLo ≤
            f64ValRat nEtaHi / f64ValRat denomLo := by
          have hInv : (0 : Rat) ≤ (f64ValRat denomLo)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hDenPos)
          rw [Rat.div_def, Rat.div_def]
          exact Rat.mul_le_mul_of_nonneg_right h1 hInv
        exact Rat.le_trans hDiv hEtGe
      have hPres : ∀ idx < 33, pk34.getD idx 0#64 = stW1.getD idx 0#64 := fun idx hi => by
        dsimp only [pk34, pk33]
        rw [L0Card.MathHelpers.Kit.list_set_getD_eq _ _ _ _ _ (hpk33L ▸ (by decide : 34 < 38)),
          ite_eq_right (Nat.ne_of_lt (Nat.lt_trans hi (by decide))),
          L0Card.MathHelpers.Kit.list_set_getD_eq _ _ _ _ _ (hstW1L ▸ (by decide : 33 < 38)),
          ite_eq_right (Nat.ne_of_lt hi)]
      rcases hstW1Ptrs with ⟨hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15,
        hw16, hw17, hw18, hw19, hw20⟩
      have hpk34Fields :
          PwqCbStW1Ptrs workPtr L.o0 L.o1 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 pk34 ∧
          pk34.getD 33 0#64 = nCoeffHi ∧ pk34.getD 34 0#64 = etaN :=
        ⟨⟨by rw [hPres 7 (by decide), hw7], by rw [hPres 8 (by decide), hw8],
          by rw [hPres 9 (by decide), hw9], by rw [hPres 10 (by decide), hw10],
          by rw [hPres 11 (by decide), hw11], by rw [hPres 12 (by decide), hw12],
          by rw [hPres 13 (by decide), hw13], by rw [hPres 14 (by decide), hw14],
          by rw [hPres 15 (by decide), hw15], by rw [hPres 16 (by decide), hw16],
          by rw [hPres 17 (by decide), hw17], by rw [hPres 18 (by decide), hw18],
          by rw [hPres 19 (by decide), hw19], by rw [hPres 20 (by decide), hw20]⟩,
         by rw [← getElem_eq_getD pk34 0#64 h33Lt rfl, h33],
         by rw [← getElem_eq_getD pk34 0#64 h34Lt rfl, h34]⟩
      subst hstPtr
      exact hk nCoeffHi etaN pk34 m2 hCsOk hpk34L hpk34Fields hm2
    · exact head_wp_jump rfl rfl (hJ () m2 hm2)
  · exact head_wp_jump rfl rfl (hJ () m2 hm2)

private theorem cb_after_obbt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {workPtr flagsBit ph2 ph3 : BitVec 64}
    {stW1 : List (BitVec 64)} {P : UnifiedProb} {Rrest : Mem 64 → Prop} {m1 : Mem 64}
    {k : Val f64 → Val f64 → Val f64 → Expr Val Cont [i64]}
    (hnM : ph2.toNat ≤ pwq1MaxDim) (hPn : P.n = ph2.toNat) (hstW1L : stW1.length = 38)
    (hErrCb : ∀ (ows stW' : List (BitVec 64)) (m' : Mem 64),
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      ows.length = 8 → stW'.length = 38 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆ Rrest) m' →
      Q (0#64, ()) m')
    (hm1 :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          Rrest)) m1)
    (hk : ∀ (nf nuHi denomLo : BitVec 64),
      f64IsFinite denomLo = true → 0 < f64ValRat denomLo → f64IsFinite nuHi = true →
      nf = f64OfInt (ph2.toNat : Int) → (P.n : Rat) * u64 ≤ f64ValRat nuHi →
      f64ValRat denomLo ≤ 1 - f64ValRat nuHi →
      wp Γ Q X (k nf nuHi denomLo) m1) :
    wp Γ Q X (sAfterObbt workPtr ph2 k) m1 := by
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let o3 := L.o3
  let RstInitSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      Rrest)
  have hm1' : (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆ RstInitSh) m1 := hm1
  clear hm1
  unfold sAfterObbt
  c0_hfast_nogrp_nobound
  refine head_wp_call (vs := (f64OfInt (ph2.toNat : Int), ivUBits, ())) rfl
    (hMulHi _ m1 _ X fun nuHi hNuHi => ?_)
  refine head_wp_call (vs := (0x3FF0000000000000#64, nuHi, ())) rfl
    (hSubLo _ m1 _ X fun denomLo hDenomLo => ?_)
  refine wp_join_group (fun _ m' => m' = m1)
    (fun _ _ _ hEq => hEq ▸ by
      have hUn : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
          0#64] ⋆ (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆ Rrest)) m1 := by
        dsimp only [RstInitSh] at hm1'; unfold Shield at hm1'; exact sep_cast hm1' (by fperm)
      exact wp_cb_err_ret0 (val := 5#64) rfl (by decide) hUn fun m' hm' =>
        hErrCb [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] stW1 m'
          rfl hstW1L (sep_cast hm' (by fperm)))
    (fun _ hJ => ?_)
  c0_hsplit_nobound
  · have hDenF : f64IsFinite denomLo = true := (f64IsFinite_iff_expMask denomLo).mpr hc
    c0_hsplit_nobound
    · have hDenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hDenF).mp hc
      obtain ⟨_, hNuF, hDenLe⟩ := hDenomLo hDenF
      obtain ⟨_, _, hNuGe⟩ := hNuHi hNuF
      have hNfEq := uitofp64_exact_lt_2_53 ph2.toNat (Nat.lt_of_le_of_lt hnM (by decide))
      have hNuGe' : (P.n : Rat) * u64 ≤ f64ValRat nuHi := by
        rw [hPn]; change f64ValRat (f64OfInt (ph2.toNat : Int)) * f64ValRat ivUBits ≤
          f64ValRat nuHi at hNuGe
        have hUeq : f64ValRat ivUBits = u64 := f64ValRat_u64
        rwa [hNfEq.2, hUeq] at hNuGe
      have hDenLe' : f64ValRat denomLo ≤ 1 - f64ValRat nuHi := by
        change f64ValRat denomLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nuHi at hDenLe
        rwa [f64ValRat_one] at hDenLe
      exact hk _ nuHi denomLo hDenF hDenPos hNuF rfl hNuGe' hDenLe'
    · exact head_wp_jump rfl rfl (hJ () m1 rfl)
  · exact head_wp_jump rfl rfl (hJ () m1 rfl)

private theorem cb_after_val_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr flagsBit maxDBV ph2 ph3 : BitVec 64}
    {hasObbtB : Bool}
    {pb cb wb : List UInt8} {pws cws stW0 effHi0 : List (BitVec 64)}
    {psP : BwenPwqProbStruct} {pbP : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {sb0 : PwqBufs} {tailBs : List UInt8} {R : Mem 64 → Prop} {mP : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hHasObbt : hasObbtB = pwq1HasObbt flagsBit)
    (hnM : ph2.toNat ≤ pwq1MaxDim) (hpM : ph3.toNat ≤ pwq1MaxP)
    (hMM : pwq1PoolM flagsBit ≤ pwq1MaxM) (hdM : pwq1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hPp : P.p = ph3.toNat) (hMaxDEq : maxDBV.toNat = pwq1MaxDepth flagsBit)
    (hLayout : ParsedPwqProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hProbSpEq :
      (bytes probPtr (bytes64 pws) ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 (64 +
        pwq1PoolM flagsBit * 8 + pwq1PoolM flagsBit * ph3.toNat * 8)) psP) =
      (PwqProbMem (workPtr + BitVec.ofNat 64 (64 + pwq1PoolM flagsBit * 8 + pwq1PoolM flagsBit *
        ph3.toNat * 8)) psP pbP ⋆ array64 probPtr (pws.take 8)))
    (hValP : ValidatedPwqProb psP pbP P ch) (hstW0L : stW0.length = 38)
    (heffL : effHi0.length = ph3.toNat)
    (hsb0Wf : PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW effHi' : List (BitVec 64)) (sb : PwqBufs)
      (tailBs' : List UInt8), hdrW.length = 8 → probW.length = 13 → stW.length = 38 →
      effHi'.length = ph3.toNat →
      PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
          (pwq1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o9) sb.clGWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o10) sb.mpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.mpCntWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o12) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.dhpWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tmpBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) effHi' ⋆
         bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs') = bytes workPtr wb')
    (hmP :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW0 ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        pwqCbBufsInitSh probPtr certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 pb psP cws effHi0 sb0 tailBs R) mP)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m')
    (hk : ∀ (psEff : BwenPwqProbStruct) (stW1 : List (BitVec 64)) (Rtail : Mem 64 → Prop)
      (mA : Mem 64),
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      ValidatedPwqProb psEff pbP P ch →
      (pwq1HasObbt flagsBit = true → psEff.pHi = workPtr + BitVec.ofNat 64 L.o15) →
      stW1.length = 38 →
      PwqCbStW1Ptrs workPtr L.o0 L.o1 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11 L.o12 L.o13 L.o14
        L.o15 stW1 →
      (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 38 →
        (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          pwqCbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') →
      PwqCbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail →
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          pwqCbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 psEff pbP cws sb0 Rtail)) mA →
      wp Γ Q X (k (workPtr + BitVec.ofNat 64 L.o3)) mA) :
    let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
    wp Γ Q X (sAfterVal workPtr maxDBV hasObbtB ph2 ph3
      (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
      (workPtr + BitVec.ofNat 64 L.o0) (workPtr + BitVec.ofNat 64 L.o1)
      (workPtr + BitVec.ofNat 64 L.o2) (BitVec.ofNat 64 L.o3) k) mP := by
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3; let o4 := L.o4; let o5 := L.o5
  let o6 := L.o6; let o7 := L.o7; let o8 := L.o8; let o9 := L.o9; let o10 := L.o10
  let o11 := L.o11; let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16
  change wp Γ Q X (sAfterVal workPtr maxDBV hasObbtB ph2 ph3
    (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
    (workPtr + BitVec.ofNat 64 o0) (workPtr + BitVec.ofNat 64 o1)
    (workPtr + BitVec.ofNat 64 o2) (BitVec.ofNat 64 o3) k) mP
  unfold sAfterVal
  let RbufsInit : Mem 64 → Prop :=
    pwqCbBufsInitSh probPtr certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
      pb psP cws effHi0 sb0 tailBs R
  let RstInitSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RbufsInit)
  dsimp only at hmP
  have hmStInit : (array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆ RstInitSh) mP := by
    dsimp only [RstInitSh, RbufsInit, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13,
      o14, o15, o16]
    unfold Shield; exact sep_cast hmP (by fperm)
  clear hmP
  have ho3Lt : o3 < 2 ^ 50 := by
    dsimp only [o3, L, mkPwqCbOffs]
    have hM64 : pwq1PoolM flagsBit ≤ 64 := hMM; have hp16k : ph3.toNat ≤ 16384 := hpM
    have hMp : pwq1PoolM flagsBit * ph3.toNat ≤ 64 * 16384 := Nat.mul_le_mul hM64 hp16k
    have h1 : 64 + pwq1PoolM flagsBit * 8 + pwq1PoolM flagsBit * ph3.toNat * 8 + 104 ≤
        64 + 64 * 8 + (64 * 16384) * 8 + 104 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hM64) 64)
        (Nat.mul_le_mul_right 8 hMp)) 104
    exact Nat.lt_of_le_of_lt h1 (by decide)
  obtain ⟨hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ :=
    pwq_cb_st_offs (o3 := o3) (o4 := o4) (o5 := o5) (o6 := o6) (o7 := o7) (o8 := o8)
      (o9 := o9) (o10 := o10) (o11 := o11) (o12 := o12) (o13 := o13) (o14 := o14) (o15 := o15)
      hnM hpM hdM hMaxDEq ho3Lt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let stW1 :=
    [stW0.getD 0 0#64, stW0.getD 1 0#64, stW0.getD 2 0#64, stW0.getD 3 0#64, stW0.getD 4 0#64,
     stW0.getD 5 0#64, stW0.getD 6 0#64,
     workPtr + BitVec.ofNat 64 o0, workPtr + BitVec.ofNat 64 o1, workPtr + BitVec.ofNat 64 o4,
     workPtr + BitVec.ofNat 64 o5, workPtr + BitVec.ofNat 64 o6, workPtr + BitVec.ofNat 64 o7,
     workPtr + BitVec.ofNat 64 o8, workPtr + BitVec.ofNat 64 o9, workPtr + BitVec.ofNat 64 o10,
     workPtr + BitVec.ofNat 64 o11, workPtr + BitVec.ofNat 64 o12, workPtr + BitVec.ofNat 64 o13,
     workPtr + BitVec.ofNat 64 o14, workPtr + BitVec.ofNat 64 o15,
     stW0.getD 21 0#64, stW0.getD 22 0#64, stW0.getD 23 0#64, stW0.getD 24 0#64, stW0.getD 25 0#64,
     stW0.getD 26 0#64, stW0.getD 27 0#64, stW0.getD 28 0#64, stW0.getD 29 0#64, stW0.getD 30 0#64,
     stW0.getD 31 0#64, stW0.getD 32 0#64, stW0.getD 33 0#64, stW0.getD 34 0#64, stW0.getD 35 0#64,
     stW0.getD 36 0#64, stW0.getD 37 0#64]
  have hstW1Ptrs : PwqCbStW1Ptrs workPtr o0 o1 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 stW1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmStInit' : (array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆ RstInitSh) mP := hmStInit
  clear hmStInit
  generalize hstPtr : workPtr + BitVec.ofNat 64 o3 = stPtr at hmStInit' ⊢
  c0_hfast_nogrp_nobound
  rw [hstPtr]
  refine wp_st_i64_38 7 rfl hstW0L (by decide) hmStInit' fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 8 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 9 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 10 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 11 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 12 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 13 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 14 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 15 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 16 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 17 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 18 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 19 rfl hL (by decide) hm fun m hL hm => ?_
  c0_hfast_nogrp_nobound
  refine wp_st_i64_38 20 rfl hL (by decide) hm fun m1 _ hmLast => ?_
  have hm1 : (array64 stPtr stW1 ⋆ RstInitSh) m1 := by
    have hEq :
        ∀ (ws : List (BitVec 64)), (array64 stPtr ws ⋆ RstInitSh) m1 → ws = stW1 →
          (array64 stPtr stW1 ⋆ RstInitSh) m1 := fun _ h heq => heq ▸ h
    refine hEq _ hmLast ?_
    dsimp only [Arg.val, stW1]
    have hv4' : BitVec.ofNat 64 o3 + (304 + 7 &&& ~~~7) = BitVec.ofNat 64 o4 := hv4
    have hv5' : BitVec.ofNat 64 o4 + 2 * ph2 * 8 = BitVec.ofNat 64 o5 := hv5
    have hv6' : BitVec.ofNat 64 o5 + ph3 * 8 = BitVec.ofNat 64 o6 := hv6
    have hv9' : BitVec.ofNat 64 o8 + maxDBV * 8 = BitVec.ofNat 64 o9 := hv9
    have hv10' : BitVec.ofNat 64 o9 + ph3 * 8 = BitVec.ofNat 64 o10 := hv10
    have hv11' : BitVec.ofNat 64 o10 + 64 * 8 = BitVec.ofNat 64 o11 := hv11
    have hv12' : BitVec.ofNat 64 o11 + 64 * 8 = BitVec.ofNat 64 o12 := hv12
    have hv13' : BitVec.ofNat 64 o12 + ph3 * 8 = BitVec.ofNat 64 o13 := hv13
    have hv14' : BitVec.ofNat 64 o13 + ph3 * 8 = BitVec.ofNat 64 o14 := hv14
    have hv15' : BitVec.ofNat 64 o14 + ph3 * 8 = BitVec.ofNat 64 o15 := hv15
    rw [hv4', hv5', hv6', hv7, hv8, hv9', hv10', hv11', hv12', hv13', hv14', hv15']
    exact list38_sets_ptrs_eq stW0 hstW0L 0#64 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  clear hmLast hmStInit'
  subst hstPtr
  have ho2Def : o2 = 64 + pwq1PoolM flagsBit * 8 + pwq1PoolM flagsBit * ph3.toNat * 8 := rfl
  refine wp_join_group (ts := [])
    (fun () mA =>
      ∃ (psEff : BwenPwqProbStruct) (Rtail : Mem 64 → Prop),
        ValidatedPwqProb psEff pbP P ch ∧
        (pwq1HasObbt flagsBit = true → psEff.pHi = workPtr + BitVec.ofNat 64 o15) ∧
        (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 38 →
          (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 o3) stW' ⋆
            array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
            pwqCbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14
              psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
        PwqCbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail ∧
        (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
          Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
            0#64] ⋆
            array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
            pwqCbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14
              psEff pbP cws sb0 Rtail)) mA)
    (fun _ () mA ⟨psEff, Rtail, hValEff, hObbtHyp, hErrCb, hPackCb, hmA⟩ =>
      hk psEff stW1 Rtail mA hValEff hObbtHyp rfl hstW1Ptrs hErrCb hPackCb hmA)
    (fun Jobbt hJobbt => ?_)
  have hm1Prob : ((PwqProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
      array64 probPtr (pws.take 8)) ⋆
      (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
       array64 certPtr cws ⋆ array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
       array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o9) sb0.clGWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o10) sb0.mpMaxWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o11) sb0.mpCntWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o12) sb0.cjWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o13) sb0.dhpWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o14) sb0.tmpBetaWs ⋆
       array64 (workPtr + BitVec.ofNat 64 o15) effHi0 ⋆
       bytes (workPtr + BitVec.ofNat 64 o16) tailBs ⋆ R)) m1 := by
    dsimp only [RstInitSh, RbufsInit] at hm1; unfold pwqCbBufsInitSh Shield at hm1
    have h1 := pwq_cb_obbt_unpack ▸ hm1
    rw [← hpwsB, ho2Def, hProbSpEq, ← ho2Def] at h1; exact h1
  by_cases hob : pwq1HasObbt flagsBit = true
  · rw [hHasObbt.trans hob]
    refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
    let Rcopy : Mem 64 → Prop :=
      Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
        array64 probPtr (pws.take 8) ⋆
        array64 psP.pX pbP.xWs ⋆ array64 psP.pY pbP.yWs ⋆
        array64 psP.pWPos pbP.wPosWs ⋆ array64 psP.pWNeg pbP.wNegWs ⋆
        array64 psP.pDLo pbP.dLoWs ⋆ array64 psP.pDHi pbP.dHiWs ⋆
        array64 psP.pLamPos pbP.lpWs ⋆ array64 psP.pLamNeg pbP.lnWs ⋆
        array64 psP.pRho pbP.rhoWs ⋆ array64 psP.pLo pbP.loWs ⋆
        array64 certPtr cws ⋆ array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
        array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o9) sb0.clGWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o10) sb0.mpMaxWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o11) sb0.mpCntWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o12) sb0.cjWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o13) sb0.dhpWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o14) sb0.tmpBetaWs ⋆
        bytes (workPtr + BitVec.ofNat 64 o16) tailBs ⋆ R)
    have hmLoop0 : (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
        array64 (workPtr + BitVec.ofNat 64 o2) psP.toWords ⋆
        array64 psP.pHi pbP.hiWs ⋆
        array64 (workPtr + BitVec.ofNat 64 o15) effHi0 ⋆ Rcopy) m1 := by
      unfold PwqProbMem BwenPwqProbMem at hm1Prob
      dsimp only [Rcopy]; unfold Shield; exact pwq_cb_obbt_to_loop0 ▸ hm1Prob
    clear hm1 hm1Prob
    refine pwq_cb_obbt_copy_loop_wp hpM (Nat.lt_of_lt_of_eq (by decide : 20 < 38) rfl) rfl
      (by rw [← hPp]; exact hValP.hhiL) heffL hmLoop0 fun mA hmAfterStore =>
      head_wp_jump (vs := ()) rfl rfl (hJobbt () mA ?_)
    obtain ⟨hErrY, hPackY⟩ := pwq_cb_obbt_mk_pack_yes hPp hLayout hValP hpwsB hCertArr hsb0Wf
      hWorkRejoin hQ
    let psEff : BwenPwqProbStruct := { psP with pHi := workPtr + BitVec.ofNat 64 o15 }
    let Rtail : Mem 64 → Prop :=
      array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆
      bytes (workPtr + BitVec.ofNat 64 o16) tailBs ⋆ R
    refine ⟨psEff, Rtail, validatedPwqProb_with_pHi hValP _, fun _ => rfl, hErrY, hPackY, ?_⟩
    dsimp only [Rcopy] at hmAfterStore; unfold Shield at hmAfterStore
    unfold pwqCbBufsEffSh Shield PwqProbMem BwenPwqProbMem
    dsimp only [psEff, Rtail]
    exact pwq_cb_obbt_unp_copy ▸ hmAfterStore
  · have hobF : pwq1HasObbt flagsBit = false := Bool.eq_false_iff.mpr hob
    rw [hHasObbt.trans hobF]
    refine head_wp_jnz (vc := false) rfl (fun h => nomatch h) fun _ =>
      head_wp_jump rfl rfl (hJobbt () m1 ?_)
    obtain ⟨hErrN, hPackN⟩ := pwq_cb_obbt_mk_pack_no hobF heffL hpwsB hCertArr
      hProbSpEq hsb0Wf hWorkRejoin hQ
    let Rtail : Mem 64 → Prop :=
      array64 (workPtr + BitVec.ofNat 64 o15) effHi0 ⋆ array64 probPtr (pws.take 8) ⋆
      bytes (workPtr + BitVec.ofNat 64 o16) tailBs ⋆ R
    refine ⟨psP, Rtail, hValP, fun h => absurd h hob, hErrN, hPackN, ?_⟩
    unfold pwqCbBufsEffSh Shield; dsimp only [Rtail]
    exact pwq_cb_obbt_repack_no ▸ hm1Prob

private theorem cb_after_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hValidate : Γ.Has "pwq1_validate_prob" pwq1ValidateProbSpec)
    {probPtr certPtr workPtr flagsBit nCompsBit ph2 ph3 : BitVec 64}
    {compDB : Bool}
    {pb cb wb : List UInt8} {pws cws stW0 effHi0 : List (BitVec 64)}
    {psP : BwenPwqProbStruct} {pbP : PwqProbBufs} {sb0 : PwqBufs} {tailBs : List UInt8}
    {R : Mem 64 → Prop} {mP : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hcwsTail : 8 + ph3.toNat + (if pwq1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hCompD : compDB = pwq1HasCompDist flagsBit) (hpM : ph3.toNat ≤ pwq1MaxP)
    (hpsN : psP.n = ph2) (hpsP : psP.p = ph3)
    (hLayout : ParsedPwqProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hstW0L : stW0.length = 38) (heffL : effHi0.length = ph3.toNat)
    (hsb0Wf : PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW effHi' : List (BitVec 64)) (sb : PwqBufs)
      (tailBs' : List UInt8), hdrW.length = 8 → probW.length = 13 → stW.length = 38 →
      effHi'.length = ph3.toNat →
      PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
          (pwq1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o9) sb.clGWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o10) sb.mpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.mpCntWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o12) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.dhpWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tmpBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) effHi' ⋆
         bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs') = bytes workPtr wb')
    (hmP :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      (bytes probPtr pb ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 L.o2) psP ⋆
        array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        pwqCbWorkRest workPtr L.o0 L.o1 L.o3 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11 L.o12 L.o13
          L.o14 L.o15 L.o16 stW0 effHi0 sb0 tailBs ⋆ R) mP)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m')
    (hk : ∀ (P : UnifiedProb) (ch : PwqChannels P.n) (compPtrV : BitVec 64),
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      compPtrV = (if pwq1HasCompDist flagsBit then
        certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat)) else 0#64) →
      P.n = ph2.toNat → P.p = ph3.toNat →
      (bytes probPtr (bytes64 pws) ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 L.o2) psP) =
        (PwqProbMem (workPtr + BitVec.ofNat 64 L.o2) psP pbP ⋆ array64 probPtr (pws.take 8)) →
      (((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
       (pwq1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
         ph3.toNat) ∧
       (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
       (pwq1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
         ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
           j) 0#64)) →
      ValidatedPwqProb psP pbP P ch →
      PwqValidProb P ch (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
        flagsBit nCompsBit.toNat
        (fun j => if pwq1HasCompDist flagsBit then (((cws.drop (8 +
          ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0) →
      (∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true) →
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW0 ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        pwqCbBufsInitSh probPtr certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 pb psP cws effHi0 sb0 tailBs R) mP →
      wp Γ Q X (k (certPtr + 64#64) compPtrV) mP) :
    let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
    wp Γ Q X (sAfterParse certPtr workPtr flagsBit nCompsBit compDB ph3
      (workPtr + BitVec.ofNat 64 L.o2) k) mP := by
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3; let o4 := L.o4; let o5 := L.o5
  let o6 := L.o6; let o7 := L.o7; let o8 := L.o8; let o9 := L.o9; let o10 := L.o10
  let o11 := L.o11; let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16
  change wp Γ Q X (sAfterParse certPtr workPtr flagsBit nCompsBit compDB ph3
    (workPtr + BitVec.ofNat 64 o2) k) mP
  dsimp only at hmP
  unfold sAfterParse
  have hProbSp := parsedPwqProb_split (bufPtr := probPtr) (probOutPtr :=
    workPtr + BitVec.ofNat 64 o2) hLayout
  have hCertSp := pwq_cert_split_lam0_comp (certPtr := certPtr) hpM hcwsTail
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  let compPtrV : BitVec 64 :=
    if pwq1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat)) else 0#64
  c0_hfast_nogrp_nobound
  refine wp_join_same_eb (ts := [i64]) (fun (cp, ()) => cp = compPtrV)
    (fun _ hJcp => by
      c0_hsplit_nobound
      · c0_hfast_nogrp_nobound
        refine hJcp (_, ()) ?_
        have hcdT : pwq1HasCompDist flagsBit = true := hCompD.symm.trans hc
        dsimp only [compPtrV]; rw [ite_eq_left hcdT, BitVec.add_assoc]
        apply congrArg (certPtr + ·); apply BitVec.eq_of_toNat_eq
        have hp16k : ph3.toNat ≤ 16384 := hpM
        have h88p : 8 * (8 + ph3.toNat) < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp16k 8)) (by decide)
        have hp8 : ph3.toNat * 8 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
        have h64p8 : 64 + ph3.toNat * 8 = 8 * (8 + ph3.toNat) := by
          rw [Nat.mul_add 8 8 ph3.toNat, Nat.mul_comm 8 ph3.toNat]
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
          show (8 : BitVec 64).toNat = 8 from rfl, show 8 * 8 % 2 ^ 64 = 64 from rfl,
          Nat.mod_eq_of_lt hp8, h64p8, Nat.mod_eq_of_lt h88p]
      · refine head_wp_jump rfl rfl (hJcp (0#64, ()) ?_)
        have hcdF : pwq1HasCompDist flagsBit = false := hCompD.symm.trans hc
        dsimp only [compPtrV]; rw [ite_eq_right (by rw [hcdF]; decide)])
    (fun _ (cp, ()) hcpEq => ?_)
  subst hcpEq
  let Rval : Mem 64 → Prop :=
    array64 probPtr (pws.take 8) ⋆
    array64 certPtr (cws.take 8) ⋆
    array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
      if pwq1HasCompDist flagsBit then ph3.toNat else 0)))
      (cws.drop (8 + ph3.toNat + if pwq1HasCompDist flagsBit then ph3.toNat else 0)) ⋆
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
    pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 stW0 effHi0 sb0
      tailBs ⋆ R
  have hmValPre : (PwqProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
      array64 (certPtr + 64#64) lam0Ws ⋆
      (if pwq1HasCompDist flagsBit then array64 compPtrV compWs else emp) ⋆ Rval) mP := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆
        BwenPwqProbMem (workPtr + BitVec.ofNat 64 o2) psP) ⋆
        (array64 certPtr cws ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 stW0 effHi0
            sb0 tailBs ⋆ R)) mP := by
      rw [hpwsB]; exact sep_cast hmP (by fperm)
    rw [hProbSp.2.2.2.2.2.2.2.2.2.2.2, hCertSp.2.2.2.2] at h1
    dsimp only [Rval, lam0Ws, compWs, compPtrV]
    by_cases hcd : pwq1HasCompDist flagsBit = true
    · simp only [hcd, ↓reduceIte] at h1 ⊢; exact sep_cast h1 (by fperm)
    · have hcdF : pwq1HasCompDist flagsBit = false := Bool.eq_false_iff.mpr hcd
      simp only [hcdF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact sep_cast h1 (by fperm)
  refine head_wp_call
    (vs := (workPtr + BitVec.ofNat 64 o2, certPtr + 64#64, compPtrV, nCompsBit, flagsBit, ())) rfl
    (hValidate _ mP _ X
      ⟨psP, pbP, lam0Ws, compWs, Rval, hmValPre,
        fun hcd => by rw [hpsP]; exact hCertSp.2.1 hcd,
        hProbSp.1, hProbSp.2.1, hProbSp.2.2.1, hProbSp.2.2.2.1, hProbSp.2.2.2.2.1,
        hProbSp.2.2.2.2.2.1, hProbSp.2.2.2.2.2.2.1, hProbSp.2.2.2.2.2.2.2.1,
        hProbSp.2.2.2.2.2.2.2.2.1, hProbSp.2.2.2.2.2.2.2.2.2.1, hProbSp.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hpsP]; exact hCertSp.1, fun okV hValOk => ?_⟩)
  clear hmValPre
  cases okV
  · refine head_wp_jnz (vc := false) rfl (fun h => nomatch h) fun _ => ?_
    have hmW : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        (bytes probPtr pb ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
          array64 certPtr cws ⋆
          pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 stW0 effHi0
            sb0 tailBs ⋆ R)) mP := sep_cast hmP (by fperm)
    refine wp_cb_err_ret0 (val := 1#64) rfl (by decide) hmW fun m' hm' => ?_
    obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ := hWorkRejoin
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64] psP.toWords stW0 effHi0
      sb0 tailBs rfl rfl hstW0L heffL hsb0Wf rfl
    have hRejSh : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64,
        0#64, 0#64] ⋆ array64 (workPtr + BitVec.ofNat 64 o2) psP.toWords ⋆
        pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 stW0 effHi0
          sb0 tailBs) = bytes workPtr wb' := by
      unfold pwqCbWorkRest Shield; exact pwq_cb_move4_front.trans hwb'Eq
    refine hQ 0#64 wb' m' hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
    rw [← hRejSh, hCertArr]; unfold BwenPwqProbMem at hm'
    exact sep_cast hm' (by fperm)
  obtain ⟨P, ch, hValP, hValidP, hLam0Fin⟩ := hValOk rfl
  have hPn : P.n = ph2.toNat := by rw [← hValP.hn, hpsN]
  have hPp : P.p = ph3.toNat := by rw [← hValP.hp, hpsP]
  have hmPUnp : (array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
      pwqCbBufsInitSh probPtr certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
        pb psP cws effHi0 sb0 tailBs R) mP := by
    unfold pwqCbWorkRest Shield at hmP; unfold pwqCbBufsInitSh Shield
    exact pwq_cb_pack_init ▸ hmP
  refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
  exact hk P ch compPtrV rfl hPn hPp hProbSp.2.2.2.2.2.2.2.2.2.2.2
    ⟨hCertSp.1, hCertSp.2.1, hCertSp.2.2.1, hCertSp.2.2.2.1⟩ hValP hValidP hLam0Fin hmPUnp

private theorem cb_after_min_eff_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hWorkBytes : Γ.Has "pwq1_work_bytes" pwq1WorkBytesSpec)
    (hParse : Γ.Has "pwq1_parse_prob_bytes" pwq1ParseProbBytesSpec)
    {probPtr plen certPtr workPtr wlen clenW flagsBit kBit poolMBV maxDBV
      ph0 ph1 ph2 ph3 ph4 ph5 ph6 ph7 : BitVec 64}
    {compDB : Bool}
    {pb cb wb : List UInt8} {cws : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [i64]}
    (hpl : pb.length = plen.toNat) (hwl : wb.length = wlen.toNat)
    (hpb60 : pb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hclenDiv : clenW.toNat = cws.length)
    (hpHdrB : bytes64 [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] = pb.take 64)
    (hpSplit64 : bytes probPtr pb = (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
      bytes (probPtr + 64#64) (pb.drop 64)))
    (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hPoolMEq : poolMBV.toNat = pwq1PoolM flagsBit)
    (hMaxDEq : maxDBV.toNat = pwq1MaxDepth flagsBit)
    (hCompD : compDB = pwq1HasCompDist flagsBit)
    (hm0 : (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0)
    (hRetZeroWC : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr ows ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m')
    (hk : ∀ (pws stW0 effHi0 : List (BitVec 64)) (psP : BwenPwqProbStruct) (pbP : PwqProbBufs)
      (sb0 : PwqBufs) (tailBs : List UInt8) (mP : Mem 64),
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      8 + ph3.toNat + (if pwq1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length →
      1 ≤ ph2.toNat → ph2.toNat ≤ pwq1MaxDim → 1 ≤ ph3.toNat → ph3.toNat ≤ pwq1MaxP →
      1 ≤ pwq1PoolM flagsBit → pwq1PoolM flagsBit ≤ pwq1MaxM →
      1 ≤ pwq1MaxDepth flagsBit → pwq1MaxDepth flagsBit ≤ ph3.toNat + 2 →
      kBit.toNat ≤ ph3.toNat → psP.n = ph2 → psP.p = ph3 →
      ParsedPwqProbLayout probPtr pws psP pbP → bytes64 pws = pb →
      stW0.length = 38 → effHi0.length = ph3.toNat →
      PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb0 →
      (∀ (hdrW probW stW effHi' : List (BitVec 64)) (sb : PwqBufs) (tailBs' : List UInt8),
        hdrW.length = 8 → probW.length = 13 → stW.length = 38 → effHi'.length = ph3.toNat →
        PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb →
        tailBs'.length = tailBs.length →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧
          bytes64 hdrW = wb'.take 64 ∧
          bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
          bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
            (pwq1PoolM flagsBit * ph3.toNat)) ∧
          (array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o9) sb.clGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.mpMaxWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o11) sb.mpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.cjWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o13) sb.dhpWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tmpBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o15) effHi' ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs') = bytes workPtr wb') →
      (bytes probPtr pb ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 L.o2) psP ⋆
        array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        pwqCbWorkRest workPtr L.o0 L.o1 L.o3 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11 L.o12 L.o13
          L.o14 L.o15 L.o16 stW0 effHi0 sb0 tailBs ⋆ R) mP →
      wp Γ Q X (k ph2 ph3
        (BitVec.ofNat 64 (8 + ph3.toNat + if pwq1HasCompDist flagsBit then ph3.toNat else 0))
        (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
        (workPtr + BitVec.ofNat 64 L.o0) (workPtr + BitVec.ofNat 64 L.o1)
        (workPtr + BitVec.ofNat 64 L.o2) (BitVec.ofNat 64 L.o3)) mP) :
    wp Γ Q X (sAfterMinEff probPtr plen workPtr wlen clenW kBit poolMBV maxDBV compDB k) m0 := by
  unfold sAfterMinEff
  have hmW : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R)) m0 := sep_cast hm0 (by fperm)
  have hErrW : ∀ (code : BitVec 64),
      wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
        .let_ ⟨.add i64, (.var workPtr, .imm 32, ())⟩ fun p =>
        .store (t := i64) (.imm code) (.var p.1) (.jump Js.1 ())) m0 := fun code =>
    wp_cb_err_ret0 (val := code) rfl (by decide) hmW fun m' hm' =>
      hRetZeroWC _ m' rfl (sep_cast hm' (by fperm))
  have hmProb : (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
      (bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R)) m0 := sep_cast hm0 (by fperm)
  have hph2 : 2 < [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7].length :=
    Nat.lt_of_lt_of_eq (by decide : 2 < 8) rfl
  have hph3 : 3 < [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7].length :=
    Nat.lt_of_lt_of_eq (by decide : 3 < 8) rfl
  have hldPh2 : loadVal m0 i64 (probPtr + 16#64) = some ph2 := loadVal_array64 hph2 hmProb
  have hldPh3 : loadVal m0 i64 (probPtr + 24#64) = some ph3 := loadVal_array64 hph3 hmProb
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl hldPh2 ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl hldPh3 ?_
  refine head_wp_call rfl (hWorkBytes (ph2, ph3, poolMBV, maxDBV, ()) m0 _ X ?_)
  unfold pwq1WorkBytesSpec; dsimp only
  refine wp_join_group (fun _ m' => m' = m0) (fun _ _ _ hEq => hEq ▸ hErrW 7#64) (fun _ hJ => ?_)
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJ () m0 rfl)
  have hNeedPos : 0 < pwq1WorkBytes ph2.toNat ph3.toNat (pwq1PoolM flagsBit)
      (pwq1MaxDepth flagsBit) := by
    have hne : BitVec.ofNat 64 (pwq1WorkBytes ph2.toNat ph3.toNat poolMBV.toNat maxDBV.toNat)
      ≠ 0 := hc
    rw [hPoolMEq, hMaxDEq] at hne
    refine Nat.pos_of_ne_zero fun hz => ?_
    rw [hz] at hne; exact hne rfl
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJ () m0 rfl)
  have hkLeP : kBit.toNat ≤ ph3.toNat := Nat.le_of_not_lt hc
  have hDims : 1 ≤ ph2.toNat ∧ ph2.toNat ≤ pwq1MaxDim ∧ 1 ≤ ph3.toNat ∧ ph3.toNat ≤ pwq1MaxP ∧
      1 ≤ pwq1PoolM flagsBit ∧ pwq1PoolM flagsBit ≤ pwq1MaxM ∧
      1 ≤ pwq1MaxDepth flagsBit ∧ pwq1MaxDepth flagsBit ≤ ph3.toNat + 2 := by
    unfold pwq1WorkBytes at hNeedPos
    by_cases hbad : (ph2.toNat == 0 || ph3.toNat == 0 || pwq1PoolM flagsBit == 0 ||
        pwq1MaxDepth flagsBit == 0 || ph2.toNat > pwq1MaxDim || ph3.toNat > pwq1MaxP ||
        pwq1PoolM flagsBit > pwq1MaxM || pwq1MaxDepth flagsBit > ph3.toNat + 2) = true
    · simp [hbad] at hNeedPos
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
      rcases hbad with ⟨⟨⟨⟨⟨⟨⟨hn0, hp0⟩, hm0'⟩, hd0⟩, hnM⟩, hpM⟩, hMM⟩, hdM⟩
      exact ⟨Nat.pos_of_ne_zero hn0, hnM, Nat.pos_of_ne_zero hp0, hpM,
        Nat.pos_of_ne_zero hm0', hMM, Nat.pos_of_ne_zero hd0, hdM⟩
  rcases hDims with ⟨hn1, hnM, hp1, hpM, hM1, hMM, hd1, hdM⟩
  have hNeedLt : pwq1WorkBytes ph2.toNat ph3.toNat (pwq1PoolM flagsBit)
      (pwq1MaxDepth flagsBit) < 2 ^ 60 :=
    pwq1_work_bytes_lt_pow60 hn1 hnM hp1 hpM hM1 hMM hd1 hdM
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJ () m0 rfl)
  have hwGeNeed : pwq1WorkBytes ph2.toNat ph3.toNat (pwq1PoolM flagsBit)
      (pwq1MaxDepth flagsBit) ≤ wb.length := by
    have h1 := Nat.le_of_not_lt hc
    rw [hPoolMEq, hMaxDEq, Nat.mod_eq_of_lt (nat_lt_pow64_of_pow60 hNeedLt), ← hwl] at h1
    exact h1
  c0_hfast_nogrp_nobound
  refine wp_join_same_eb (ts := [i64])
    (fun (compOff, ()) => compOff.toNat = if pwq1HasCompDist flagsBit then ph3.toNat else 0)
    (fun _ hJht => by
      c0_hsplit_nobound
      · refine head_wp_jump rfl rfl (hJht (ph3, ()) ?_)
        have hcd : pwq1HasCompDist flagsBit = true := hCompD.symm.trans hc
        simp only [hcd, ↓reduceIte]
      · refine head_wp_jump rfl rfl (hJht (0#64, ()) ?_)
        have hcdF : pwq1HasCompDist flagsBit = false := hCompD.symm.trans hc
        simp only [hcdF, Bool.false_eq_true, ↓reduceIte]; rfl)
    (fun _ (compOff, ()) hCompOffEq => ?_)
  let htBV : BitVec 64 := (8#64 + ph3) + compOff
  have hHtLt64 : 8 + ph3.toNat + (if pwq1HasCompDist flagsBit then ph3.toNat else 0) < 2 ^ 64 := by
    have hp16k : ph3.toNat ≤ 16384 := hpM
    have h1 : (if pwq1HasCompDist flagsBit then ph3.toNat else 0) ≤ ph3.toNat := by
      by_cases h : pwq1HasCompDist flagsBit = true <;> simp [h]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left hp16k 8) (Nat.le_trans h1 hp16k)) (by decide)
  have hHtEq : htBV.toNat = 8 + ph3.toNat +
      if pwq1HasCompDist flagsBit then ph3.toNat else 0 := by
    have hp16k : ph3.toNat ≤ 16384 := hpM
    have hlt1 : 8 + ph3.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hp16k 8) (by decide)
    dsimp only [htBV]
    rw [BitVec.toNat_add, BitVec.toNat_add, hCompOffEq,
      show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hlt1,
      Nat.mod_eq_of_lt hHtLt64]
  c0_hsplit_nobound
  · exact hErrW 8#64
  have hcwsTail : 8 + ph3.toNat +
      (if pwq1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length := by
    have h1 : ¬clenW.toNat < 8 + ph3.toNat +
        (if pwq1HasCompDist flagsBit then ph3.toNat else 0) := by
      rwa [show (8 : BitVec 64).toNat = 8 from rfl, hCompOffEq,
        Nat.mod_eq_of_lt hHtLt64] at hc
    rw [← hclenDiv]; exact Nat.le_of_not_lt h1
  obtain ⟨probW0, stW0, effHi0, sb0, tailBs, hprW0L, hstW0L, heffL, hsb0Wf, _, hWorkCarve,
    hWorkRejoin⟩ :=
    (pwq1_work_carve (workPtr := workPtr) hn1 hnM hp1 hpM hM1 hMM hd1 hdM hwGeNeed hwb60).carved
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3; let o4 := L.o4; let o5 := L.o5
  let o6 := L.o6; let o7 := L.o7; let o8 := L.o8; let o9 := L.o9; let o10 := L.o10
  let o11 := L.o11; let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16
  obtain ⟨ps0, hps0Eq⟩ := bwenPwqProb_of_words (workPtr + BitVec.ofNat 64 o2) probW0 hprW0L
  have ho0Ptr : workPtr + 64 = workPtr + BitVec.ofNat 64 o0 := rfl
  obtain ⟨ho1Off, ho2Off, ho3Off⟩ := pwq_cb_work_ptrs hPoolMEq hMM hpM
  have ho1Ptr : workPtr + (64 + poolMBV * 8) = workPtr + BitVec.ofNat 64 o1 := by rw [ho1Off]; rfl
  have ho2Ptr : workPtr + (64 + poolMBV * 8 + poolMBV * ph3 * 8) = workPtr +
      BitVec.ofNat 64 o2 := by rw [ho2Off]; rfl
  have hWorkCarveSh : bytes (workPtr + 64#64) (wb.drop 64) =
      (array64 (workPtr + BitVec.ofNat 64 o2) probW0 ⋆
       pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
         stW0 effHi0 sb0 tailBs) := by
    unfold pwqCbWorkRest Shield; exact hWorkCarve.trans pwq_cb_move3_front
  let Rparse : Mem 64 → Prop :=
    array64 certPtr cws ⋆
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
    pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
      stW0 effHi0 sb0 tailBs ⋆ R
  c0_hfast_nogrp_nobound
  refine head_wp_call
    (vs := (probPtr, plen, workPtr + BitVec.ofNat 64 o2, ()))
    (by dsimp only [vals]; rw [ho2Ptr]; rfl)
    (hParse _ _ _ X
      ⟨pb, ps0, Rparse,
        by
          have h0 := hm0; rw [hWorkCarveSh, hps0Eq] at h0
          have h1 : ((array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
              bytes (probPtr + 64#64) (pb.drop 64)) ⋆
              (BwenPwqProbMem (workPtr + BitVec.ofNat 64 o2) ps0 ⋆ Rparse)) m0 := by
            dsimp only [Rparse]; exact sep_cast h0 (by fperm)
          rw [← hpSplit64] at h1; exact sep_cast h1 (by fperm),
        hpl.symm, hpb60, fun okP psP mP hmP hParseOk => ?_⟩)
  cases okP
  · dsimp only [Rparse] at hmP
    refine head_wp_jnz (vc := false) rfl (fun h => nomatch h) fun _ => ?_
    have hmW' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
        0#64] ⋆ (bytes probPtr pb ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
        array64 certPtr cws ⋆
        pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 stW0 effHi0
          sb0 tailBs ⋆ R)) mP := sep_cast hmP (by fperm)
    refine wp_cb_err_ret0 (val := 1#64) rfl (by decide) hmW' fun m' hm' => ?_
    obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ := hWorkRejoin
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64] psP.toWords stW0 effHi0
      sb0 tailBs rfl rfl hstW0L heffL hsb0Wf rfl
    have hRejSh : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64,
        0#64, 0#64] ⋆ array64 (workPtr + BitVec.ofNat 64 o2) psP.toWords ⋆
        pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 stW0 effHi0
          sb0 tailBs) = bytes workPtr wb' := by
      unfold pwqCbWorkRest Shield; exact pwq_cb_move4_front.trans hwb'Eq
    refine hQ 0#64 wb' m' hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
    rw [← hRejSh, hCertArr]; unfold BwenPwqProbMem at hm'
    exact sep_cast hm' (by fperm)
  obtain ⟨_, _, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hParseOk rfl
  have hpwsTake8 : pws.take 8 = [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] := by
    apply bytes64_inj; rw [bytes64_take_eq pws 8, hpwsB, ← hpHdrB]
  have hpsN : psP.n = ph2 := by
    have h1 := hLayout.2.2.2.1
    have h2 : (pws.take 8).getD 2 0#64 = pws.getD 2 0#64 := by simp [List.getD_eq_getElem?_getD]
    rw [← h1, ← h2, hpwsTake8]; rfl
  have hpsP : psP.p = ph3 := by
    have h1 := hLayout.2.2.2.2.1
    have h2 : (pws.take 8).getD 3 0#64 = pws.getD 3 0#64 := by simp [List.getD_eq_getElem?_getD]
    rw [← h1, ← h2, hpwsTake8]; rfl
  have hStrBV : ((ph3 + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) := by
    apply BitVec.eq_of_toNat_eq
    change ((ph3 + 7#64) &&& ~~~7#64).toNat = _
    rw [bwenAlign8_bv_eq ph3 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 7) (by decide)),
      BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (nat_bwenAlign8_ub hpM) (by decide))]
  have hHtBV : (8 + ph3) + compOff = BitVec.ofNat 64 (8 + ph3.toNat +
      if pwq1HasCompDist flagsBit then ph3.toNat else 0) := by
    apply BitVec.eq_of_toNat_eq; change htBV.toNat = _
    rw [hHtEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hHtLt64]
  have ho3Off' : (64 + poolMBV * 8 + poolMBV * ph3 * 8 + ((104 + 7) &&& ~~~7)) =
      BitVec.ofNat 64 o3 := ho3Off
  have hmP' : (bytes probPtr pb ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
      array64 certPtr cws ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      pwqCbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 stW0 effHi0 sb0
        tailBs ⋆ R) mP := by
    dsimp only [Rparse] at hmP; exact sep_cast hmP (by fperm)
  refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
  rw [hStrBV, hHtBV, ho0Ptr, ho1Ptr, ho2Ptr, ho3Off']
  exact hk pws stW0 effHi0 psP pbP sb0 tailBs mP hcwsTail hn1 hnM hp1 hpM hM1 hMM hd1 hdM hkLeP
    hpsN hpsP hLayout hpwsB hstW0L heffL hsb0Wf hWorkRejoin hmP'

private theorem cb_after_guards_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr clen workPtr : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val f64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val Ty.bool → Val Ty.bool → Expr Val Cont [i64]}
    (hcl : cb.length = clen.toNat) (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60)
    (hpGe64 : 64 ≤ pb.length) (hcGe64 : 64 ≤ cb.length)
    (hcAl : ((certPtr ||| clen) &&& 7#64) = 0#64)
    (hm0 : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0)
    (hRetZeroHdr : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr ows ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' → Q (0#64, ()) m')
    (hk : ∀ (cws : List (BitVec 64)) (ph0 ph1 ph2 ph3 ph4 ph5 ph6 ph7 : BitVec 64)
      (flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV : BitVec 64)
      (compDB hasObbtB : Bool),
      (clen / 8#64).toNat = cws.length → 8 ≤ cws.length →
      bytes64 [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] = pb.take 64 →
      bytes probPtr pb = (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64)) →
      bytes64 cws = cb → bytes certPtr cb = array64 certPtr cws →
      cws.getD 0 0#64 = pwc1Magic → cws.getD 1 0#64 = pwq1Version →
      f64IsFinite (cws.getD 2 0#64) = true → 0 ≤ f64ValRat (cws.getD 2 0#64) →
      (flagsBit &&& 0xFFFFFFFF000000F0#64) = 0#64 →
      flagsBit = cws.getD 3 0#64 → kBit = cws.getD 4 0#64 →
      dminBit = cws.getD 5 0#64 → nCompsBit = cws.getD 6 0#64 → nEventsBit = cws.getD 7 0#64 →
      poolMBV.toNat = pwq1PoolM flagsBit → maxDBV.toNat = pwq1MaxDepth flagsBit →
      compDB = pwq1HasCompDist flagsBit → hasObbtB = pwq1HasObbt flagsBit →
      (if pwq1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
       else dminBit = 0#64) →
      (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0 →
      (∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
        (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
          bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
          array64 workPtr ows ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' →
        Q (0#64, ()) m') →
      wp Γ Q X (k (clen / 8#64) flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV
        compDB hasObbtB) m0) :
    wp Γ Q X (sAfterGuards certPtr clen workPtr k) m0 := by
  unfold sAfterGuards
  have hcMod8 : cb.length % 8 = 0 := by rw [hcl]; exact mod8_of_or_and7 certPtr clen hcAl
  obtain ⟨cws, hcwsL, hcwsB, hCertArr⟩ :=
    bytes_to_array64_of_mod8 (a := certPtr) hcMod8 (nat_le_pow64_of_pow60 hcb60)
  have hcwsGe8 : 8 ≤ cws.length := by
    rw [hcwsL]; exact Nat.le_div_iff_mul_le (by decide : 0 < 8) |>.mpr hcGe64
  have hc0Lt : 0 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hc1Lt : 1 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hc2Lt : 2 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hc3Lt : 3 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hc4Lt : 4 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hc5Lt : 5 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hc6Lt : 6 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hc7Lt : 7 < cws.length := Nat.lt_of_lt_of_le (by decide) hcwsGe8
  have hclenDiv : (clen / 8#64).toNat = cws.length := by
    rw [BitVec.toNat_udiv, ← hcl]; have : (8#64 : BitVec 64).toNat = 8 := rfl; rw [this, hcwsL]
  obtain ⟨pHdr0, hpHdrL, hpHdrB, hpSplit64⟩ := split_work_hdr64 (workPtr := probPtr) hpGe64 hpb60
  obtain ⟨ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7, rfl⟩ := list_len8_elim pHdr0 hpHdrL
  have hmWC : (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
      bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0 := by
    rw [hpSplit64, hCertArr] at hm0; exact sep_cast hm0 (by fperm)
  have hRetZeroWC : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr ows ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro ows m' howL hm'
    refine hRetZeroHdr ows m' howL ?_; rw [hpSplit64, hCertArr]; exact sep_cast hm' (by fperm)
  clear hm0
  have hmCert : (array64 certPtr cws ⋆
      (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R)) m0 := sep_cast hmWC (by fperm)
  have hmWork : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
      0#64] ⋆ (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R)) m0 := sep_cast hmWC (by fperm)
  have hErrCert : wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil)
      fun Js => .let_ ⟨.add i64, (.var workPtr, .imm 32, ())⟩ fun p =>
      .store (t := i64) (.imm 8) (.var p.1) (.jump Js.1 ())) m0 :=
    wp_cb_err_ret0 (val := 8#64) rfl (by decide) hmWork fun m' hm' =>
      hRetZeroWC _ m' rfl (sep_cast hm' (by fperm))
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc0Lt hmCert) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc1Lt hmCert) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc2Lt hmCert) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc3Lt hmCert) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc4Lt hmCert) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc5Lt hmCert) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc6Lt hmCert) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (loadVal_array64 hc7Lt hmCert) ?_
  refine wp_join_group (fun _ m' => m' = m0) (fun _ _ _ hEq => hEq ▸ hErrCert) (fun _ hJ => ?_)
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJ () m0 rfl)
  have hMagic0 : cws[0]'hc0Lt = pwc1Magic := hc
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJ () m0 rfl)
  have hVer0 : cws[1]'hc1Lt = pwq1Version := hc
  c0_hsplit_nobound
  · have hTolF0 : f64IsFinite (cws[2]'hc2Lt) = true := (f64IsFinite_iff_expMask _).mpr hc
    c0_hsplit_nobound
    · have hTolNN0 : 0 ≤ f64ValRat (cws[2]'hc2Lt) := (fcmpLeaf_ge_zero_iff hTolF0).mp hc
      c0_hsplit_nobound
      · exact head_wp_jump rfl rfl (hJ () m0 rfl)
      have hFlagsMask0 : (cws[3]'hc3Lt &&& 0xFFFFFFFF000000F0#64) = 0#64 := hc
      let flagsBit := cws.getD 3 0#64
      let kBit := cws.getD 4 0#64
      let dminBit := cws.getD 5 0#64
      let nCompsBit := cws.getD 6 0#64
      have hc0 : cws[0]'hc0Lt = cws.getD 0 0#64 := getElem_eq_getD cws 0#64 hc0Lt rfl
      have hc1 : cws[1]'hc1Lt = cws.getD 1 0#64 := getElem_eq_getD cws 0#64 hc1Lt rfl
      have hc2 : cws[2]'hc2Lt = cws.getD 2 0#64 := getElem_eq_getD cws 0#64 hc2Lt rfl
      have hc3 : cws[3]'hc3Lt = flagsBit := getElem_eq_getD cws 0#64 hc3Lt rfl
      have hc4 : cws[4]'hc4Lt = kBit := getElem_eq_getD cws 0#64 hc4Lt rfl
      have hc5 : cws[5]'hc5Lt = dminBit := getElem_eq_getD cws 0#64 hc5Lt rfl
      have hc6 : cws[6]'hc6Lt = nCompsBit := getElem_eq_getD cws 0#64 hc6Lt rfl
      have hc7 : cws[7]'hc7Lt = cws.getD 7 0#64 := getElem_eq_getD cws 0#64 hc7Lt rfl
      have hMagic : cws.getD 0 0#64 = pwc1Magic := hc0 ▸ hMagic0
      have hVer : cws.getD 1 0#64 = pwq1Version := hc1 ▸ hVer0
      have hTolF : f64IsFinite (cws.getD 2 0#64) = true := hc2 ▸ hTolF0
      have hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64) := hc2 ▸ hTolNN0
      have hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000F0#64) = 0#64 := hc3 ▸ hFlagsMask0
      c0_hfast_nogrp_nobound
      refine wp_join_same_eb (ts := [])
        (fun () => if pwq1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
          0 < f64ValRat dminBit else dminBit = 0#64)
        (fun _ hJme => by
          c0_hsplit_nobound
          · have hmeT : pwq1HasMinEff flagsBit = true := by
              unfold pwq1HasMinEff pwq1FlagMinEff; rw [← hc3]
              have hne : (cws[3]'hc3Lt &&& 4#64) ≠ 0#64 := hc
              simp [hne]
            refine wp_join_group (fun _ m' => m' = m0)
              (fun _ _ _ hEq => hEq ▸ hErrCert) (fun _ hJm => ?_)
            c0_hsplit_nobound
            · have hdF0 : f64IsFinite (cws[5]'hc5Lt) = true := (f64IsFinite_iff_expMask _).mpr hc
              c0_hsplit_nobound
              · have hdPos0 : 0 < f64ValRat (cws[5]'hc5Lt) := (fcmpLeaf_gt_zero_iff hdF0).mp hc
                refine head_wp_jump rfl rfl (hJme () ?_)
                rw [ite_eq_left hmeT]; exact ⟨hc5 ▸ hdF0, hc5 ▸ hdPos0⟩
              · exact head_wp_jump rfl rfl (hJm () m0 rfl)
            · exact head_wp_jump rfl rfl (hJm () m0 rfl)
          · have hmeF : pwq1HasMinEff flagsBit = false := by
              unfold pwq1HasMinEff pwq1FlagMinEff; rw [← hc3]
              have h0 : (cws[3]'hc3Lt &&& 4#64) = 0#64 := hc
              simp [h0]
            c0_hfast_nogrp_nobound
            refine head_wp_load rfl (loadVal_array64 hc5Lt hmCert) ?_
            c0_hsplit_nobound
            · exact hErrCert
            refine head_wp_jump rfl rfl (hJme () ?_)
            rw [ite_eq_right (by rw [hmeF]; decide)]; exact hc5 ▸ hc)
        (fun _ () hDminOk =>
          hk cws ph0 ph1 ph2 ph3 ph4 ph5 ph6 ph7
            (cws[3]'hc3Lt) (cws[4]'hc4Lt) (cws[5]'hc5Lt) (cws[6]'hc6Lt) (cws[7]'hc7Lt)
            (cws[3]'hc3Lt >>> OfNat.ofNat 8 &&& 255)
            (cws[3]'hc3Lt >>> OfNat.ofNat 16 &&& 65535)
            (cws[3]'hc3Lt &&& 2 != 0) (cws[3]'hc3Lt &&& 8 != 0)
            hclenDiv hcwsGe8 hpHdrB hpSplit64 hcwsB hCertArr hMagic hVer hTolF hTolNN
            (by rw [hc3]; exact hFlagsMask) hc3 hc4 hc5 hc6 hc7
            rfl rfl rfl rfl (by rw [hc3, hc5]; exact hDminOk) hmWC hRetZeroWC)
    · exact head_wp_jump rfl rfl (hJ () m0 rfl)
  · exact head_wp_jump rfl rfl (hJ () m0 rfl)

private theorem cb_after_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen certPtr clen workPtr : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Expr Val Cont [i64]}
    (hpl : pb.length = plen.toNat) (hcl : cb.length = clen.toNat)
    (hwb60 : wb.length < 2 ^ 60) (hwGe64 : 64 ≤ wb.length)
    (hm0 : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m')
    (hk : 64 ≤ pb.length → 64 ≤ cb.length →
      ((certPtr ||| clen) &&& 7#64) = 0#64 →
      (∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr ows ⋆
          bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' → Q (0#64, ()) m') →
      wp Γ Q X k m0) :
    wp Γ Q X (sAfterInit probPtr plen certPtr clen k) m0 := by
  unfold sAfterInit
  have hRetZeroHdr : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr ows ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' → Q (0#64, ()) m' := by
    intro ows m' howL hm'
    have hDropAdd : 8 * 8 + (wb.drop 64).length = wb.length := by
      rw [List.length_drop]; exact Nat.add_sub_of_le hwGe64
    have hJ := join_u64_region (a := workPtr) (ws := ows) (rest := wb.drop 64) howL
      (hDropAdd.symm ▸ hwb60)
    refine hQ 0#64 (bytes64 ows ++ wb.drop 64) m'
      (by rw [List.length_append, bytes64_length, howL, hDropAdd]) (Or.inl rfl) ?_
      (fun h => nomatch h)
    have h1 : ((array64 workPtr ows ⋆ bytes (workPtr + 64#64) (wb.drop 64)) ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ R)) m' := sep_cast hm' (by fperm)
    rw [hJ] at h1; exact sep_cast h1 (by fperm)
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetZeroHdr _ _ rfl hm0)
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetZeroHdr _ _ rfl hm0)
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetZeroHdr _ _ rfl hm0)
  have hpGe64 : 64 ≤ pb.length := hpl ▸ Nat.le_of_not_lt hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetZeroHdr _ _ rfl hm0)
  have hcGe64 : 64 ≤ cb.length := hcl ▸ Nat.le_of_not_lt hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetZeroHdr _ _ rfl hm0)
  c0_hsplit_nobound
  · exact head_wp_ret rfl (hRetZeroHdr _ _ rfl hm0)
  exact hk hpGe64 hcGe64 hc hRetZeroHdr

private theorem cb_mid_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr h4 h5 h6 h7 : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Expr Val Cont [i64]}
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
        OpaqueFrame (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆
          R)) m0)
    (hk : ∀ mNext,
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) mNext →
      wp Γ Q X k mNext) :
    wp Γ Q X (sMidInit workPtr k) m0 := by
  unfold sMidInit
  have h8 : [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7].length = 8 := rfl
  refine wp_cb_wr_u64_grp 4 (val := 7#64) rfl (h8 ▸ (by decide : 4 < 8)) hm0 fun m1 hm1 => ?_
  dsimp only [List.set] at hm1
  have h8 : [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, h5, h6, h7].length = 8 := rfl
  refine wp_cb_wr_u64_grp 5 (val := 0#64) rfl (h8 ▸ (by decide : 5 < 8)) hm1 fun m2 hm2 => ?_
  dsimp only [List.set] at hm2
  have h8 : [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, h6, h7].length = 8 := rfl
  refine wp_cb_wr_u64_grp 6 (val := 0#64) rfl (h8 ▸ (by decide : 6 < 8)) hm2 fun m3 hm3 => ?_
  dsimp only [List.set] at hm3
  have h8 : [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, h7].length = 8 := rfl
  refine wp_cb_wr_u64_grp 7 (val := 0#64) rfl (h8 ▸ (by decide : 7 < 8)) hm3 fun m4 hm4 => ?_
  dsimp only [List.set] at hm4
  unfold OpaqueFrame at hm4
  exact hk m4 (sep_cast hm4 (by fperm))

private theorem cb_top_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Expr Val Cont [i64]}
    (hwl : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m')
    (hk : ∀ (h4 h5 h6 h7 : BitVec 64) (mMid : Mem 64),
      64 ≤ wb.length →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
        OpaqueFrame (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆
          R)) mMid →
      wp Γ Q X k mMid) :
    wp Γ Q X (sTop workPtr wlen k) mem := by
  have hRet0Same : Q (0#64, ()) mem := hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  unfold sTop
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRet0Same
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRet0Same
  have hwGe64 : 64 ≤ wb.length := hwl ▸ Nat.le_of_not_lt hc
  c0_hsplit_nobound
  · exact head_wp_ret rfl hRet0Same
  obtain ⟨hdr0, hhdr0L, _, hwSplit64⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hwb60
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
  let Rh0 : Mem 64 → Prop := bytes probPtr pb ⋆ bytes certPtr cb ⋆
    bytes (workPtr + 64#64) (wb.drop 64) ⋆ R
  have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
    unfold OpaqueFrame; dsimp only [Rh0]; rw [hwSplit64] at hm; exact sep_cast hm (by fperm)
  have h8 : [h0, h1, h2, h3, h4, h5, h6, h7].length = 8 := rfl
  refine wp_cb_wr_u64_grp 0 (val := 0#64) rfl (h8 ▸ (by decide : 0 < 8)) hmH0 fun m1 hm1 => ?_
  dsimp only [List.set] at hm1
  c0_hfast_nogrp_nobound
  have h8 : [0#64, h1, h2, h3, h4, h5, h6, h7].length = 8 := rfl
  refine wp_cb_wr_f64_grp 1 (h8 ▸ (by decide : 1 < 8)) hm1 fun m2 hm2 => ?_
  dsimp only [List.set] at hm2
  c0_hfast_nogrp_nobound
  have h8 : [0#64, ivNInfBits, h2, h3, h4, h5, h6, h7].length = 8 := rfl
  refine wp_cb_wr_f64_grp 2 (h8 ▸ (by decide : 2 < 8)) hm2 fun m3 hm3 => ?_
  dsimp only [List.set] at hm3
  c0_hfast_nogrp_nobound
  have h8 : [0#64, ivNInfBits, ivPInfBits, h3, h4, h5, h6, h7].length = 8 := rfl
  refine wp_cb_wr_f64_grp 3 (h8 ▸ (by decide : 3 < 8)) hm3 fun m4 hm4 => ?_
  dsimp only [List.set] at hm4
  exact hk h4 h5 h6 h7 m4 hwGe64 hm4

/-! ## 3. Top-Level `bwen_pwq_l0_check_bytes_wp` (Function 18) -/

public theorem bwen_pwq_l0_check_bytes_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hNorm2 : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hWorkBytes : Γ.Has "pwq1_work_bytes" pwq1WorkBytesSpec)
    (hParse : Γ.Has "pwq1_parse_prob_bytes" pwq1ParseProbBytesSpec)
    (hValidate : Γ.Has "pwq1_validate_prob" pwq1ValidateProbSpec)
    (hReplay : Γ.Has "pwq1_replay_stream" pwq1ReplayStreamSpec) :
    ∀ xs m Q X, bwenPwqL0CheckBytesSpec xs m Q X →
      Func.wp Γ bwen_pwq_l0_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  unfold Func.wp
  rw [cb_body_decomp]
  refine cb_top_wp hwl hwb60 hm hQ fun h4 h5 h6 h7 mMid hwGe64 hmMid => ?_
  refine cb_mid_init_hdr_wp hmMid fun mInit hmInit => ?_
  refine cb_after_init_hdr_wp hpl.symm hcl.symm hwb60 hwGe64 hmInit hQ
    fun hpGe64 hcGe64 hcAl hRetZeroHdr => ?_
  refine cb_after_guards_wp hcl.symm hpb60 hcb60 hpGe64 hcGe64 hcAl hmInit hRetZeroHdr
    fun cws ph0 ph1 ph2 ph3 ph4 ph5 ph6 ph7 flagsBit kBit dminBit nCompsBit nEventsBit
      poolMBV maxDBV compDB hasObbtB hclenDiv hcwsGe8 hpHdrB hpSplit64 hcwsB hCertArr
      hMagic hVer hTolF hTolNN hFlagsMask hFlagsEq hKEq hDminEq hNcEq hNeEq hPoolMEq
      hMaxDEq hCompD hHasObbt hDminOk hmWC hRetZeroWC => ?_
  refine cb_after_min_eff_wp hWorkBytes hParse hpl.symm hwl.symm hpb60 hwb60 hclenDiv
    hpHdrB hpSplit64 hCertArr hPoolMEq hMaxDEq hCompD hmWC hRetZeroWC hQ
    fun pws stW0 effHi0 psP pbP sb0 tailBs mP hcwsTail hn1 hnM hp1 hpM
      hM1 hMM hd1 hdM hkLeP hpsN hpsP hLayout hpwsB hstW0L heffL hsb0Wf hWorkRejoin hmP => ?_
  refine cb_after_parse_wp hValidate hcwsTail hCompD hpM hpsN hpsP hLayout hpwsB
    hCertArr hstW0L heffL hsb0Wf hWorkRejoin hmP hQ
    fun P ch compPtrV hCompPtrEq hPn hPp hProbSpEq hCertSp hValP hValidP hLam0Fin hmPUnp => ?_
  refine cb_after_val_wp hHasObbt hnM hpM hMM hdM hPp hMaxDEq hLayout hpwsB hCertArr hProbSpEq
    hValP hstW0L heffL hsb0Wf hWorkRejoin hmPUnp hQ
    fun psEff stW1 Rtail mA hValEff hObbtHyp hstW1L hstW1Ptrs hErrCb hPackCb hmA => ?_
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let Rrest : Mem 64 → Prop :=
    array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
    pwqCbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
      L.o12 L.o13 L.o14 psEff pbP cws sb0 Rtail
  have hErrCb' : ∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 38 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆ Rrest) m' →
      Q (0#64, ()) m' := fun ows stW' m' ho hs hm' => hErrCb ows stW' m' ho hs (by
    dsimp only [Rrest] at hm'; exact sep_cast hm' (by fperm))
  have hmA' : (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
      Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        Rrest)) mA := by
    unfold Shield at hmA ⊢; dsimp only [Rrest]; exact sep_cast hmA (by fperm)
  refine cb_after_obbt_wp (flagsBit := flagsBit) (ph3 := ph3) hSubLo hMulHi hnM hPn hstW1L hErrCb'
    hmA' fun nf nuHi denomLo hDenF hDenPos hNuF hnfEq hNuGe hDenLe => ?_
  refine cb_cs_init_wp (flagsBit := flagsBit) (ph3 := ph3) hMulHi hDivHi hnM hPn hDenF hDenPos hNuF
    hnfEq hNuGe hDenLe hstW1L hstW1Ptrs hErrCb' hmA'
    fun nCoeffHi etaN stW2 m2 hCsOk hstW2L hstW2Fields hm2 => ?_
  refine cb_scalars_wp hstW2L hstW2Fields hm2 fun stInit mFin hStFields hNcEq' hEtaEq' hmFin => ?_
  rw [pwqStMem_split_cnOk] at hmFin
  have hmCsPre :
      (cell64 (workPtr + BitVec.ofNat 64 L.o3 + 88#64) stInit.pColNormOk ⋆
       array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
       Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
         pwqStCnOkRest (workPtr + BitVec.ofNat 64 L.o3) stInit ⋆
         pwqCbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
           L.o12 L.o13 L.o14 psEff pbP cws sb0 Rtail)) mFin := by
    dsimp only [Rrest] at hmFin; unfold Shield at hmFin ⊢; exact sep_cast hmFin (by fperm)
  exact pwq_cb_after_cs_wp hSubHi hNorm2 hReplay
    hclenDiv hcwsGe8 hcb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask hDminOk
    hpM hM1 hMM hd1 hdM hkLeP hPn hPp hPoolMEq hMaxDEq
    hFlagsEq hKEq hDminEq hNcEq hNeEq hCompPtrEq
    hLayout hpwsB hcwsB hCertSp hValP hValEff hObbtHyp hValidP hLam0Fin
    hsb0Wf hStFields (hNcEq' ▸ hEtaEq' ▸ hCsOk) hPackCb hmCsPre hQ

#assert_std3 bwen_pwq_l0_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytes
