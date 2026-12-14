/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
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
# `NumOpt.Proofs.L0Card.NodePropose`: Memory-Safety WP Proof for `bwen_l0_card_node_propose`

Proves pure memory safety + bounded-fuel termination for the untrusted node/leaf proposal helper
`bwen_l0_card_node_propose` (`<= std3`, zero `sorry`). All incumbent updates, pruning, and
screening are independently verified in `DfsTopM`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.NodePropose

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Column-Split & State-Heap Helpers -/

private theorem array64_col_split_eq {pX : BitVec 64} {xWs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xWs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hn : n ≤ bwenMaxDim) (hp : p ≤ l0CardMaxP) :
    array64 pX xWs =
      (array64 (pX + jBV * nBV * 8#64) ((xWs.drop (jBV.toNat * n)).take n) ⋆
        (array64 pX (xWs.take (jBV.toNat * n)) ⋆
          array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
            ((xWs.drop (jBV.toNat * n)).drop n))) := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen, show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm,
      Nat.mul_comm n p]
    exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold bwenMaxDim at hn; unfold l0CardMaxP at hp
    have hjn_lt : jBV.toNat * n < 2 ^ 35 := by
      have : jBV.toNat * n ≤ 16384 * 1048576 := Nat.mul_le_mul (by omega) hn; omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le,
    array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xWs.drop (jBV.toNat * n)) n (by simp; omega), haddr]
  ac_rfl

private theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; omega

private def PropMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 : BwenL0CardStateStruct) (curBs : List (BitVec 8))
    (bW tW rW : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
      st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode,
      st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
      st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
      st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆
    array64 st0.pBetaCand bW ⋆ array64 st0.pThetaCand tW ⋆ array64 st0.pRCand rW ⋆
    array (t := i8) st0.pCurAssign curBs ⋆
    ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
           array (t := i32) ps.pGroupKind pb.gKindWs ⋆
           array64 ps.pGroupW pb.gWws) ⋆ R)

private theorem propMem_iff_spec {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    (bW tW rW : List (BitVec 64)) {R : Mem 64 → Prop} (m : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr st0 ⋆
      array64 st0.pBetaCand bW ⋆ array64 st0.pThetaCand tW ⋆ array64 st0.pRCand rW ⋆
      array (t := i8) st0.pCurAssign curBs ⋆ R) m ↔
    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenL0CardStateMem
    BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords PropMem
  simp only [List.cons_append, List.nil_append]
  constructor <;> intro h <;> exact sep_cast h (by ac_rfl)

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) -/

private c0_subexpr! propPhaseSub from bwen_l0_card_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! propTailSub from propPhaseSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! propNudgeSub from propTailSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0]

private c0_subexpr! propNudgeCoordSub from propNudgeSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1]

private c0_subexpr! propPruneSub from propPhaseSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! propLeafRefSub from propPhaseSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzT]

private c0_subexpr! propCoordSub from propPhaseSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, entry,
   to_jnz 1, jnzT, to_group 1]

private c0_subexpr! propCoordUpdSub from propCoordSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1]

/-! ## 3. Column-Split Helper & Tail Phase (Residual Refresh & Leaf `FIXED1` Nudge) -/

private def PropColMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 : BwenL0CardStateStruct) (curBs : List (BitVec 8))
    (jBV : BitVec 64) (bU tW rU : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat) ⋆
  array64 st0.pRCand rU ⋆
  array64 st0.pBetaCand bU ⋆
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
    st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount, st0.cert.errCode,
    st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
    st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
    st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
  array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand tW ⋆
  array (t := i8) st0.pCurAssign curBs ⋆
  (array64 ps.pX (pb.xWs.take (jBV.toNat * ps.n.toNat)) ⋆
   array64 (ps.pX + jBV * ps.n * 8#64 + BitVec.ofNat 64 (8 * ps.n.toNat))
     ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).drop ps.n.toNat) ⋆
   (if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws) ⋆ R)

private theorem propMem_iff_colMem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {curBs : List (BitVec 8)}
    {jBV : BitVec 64} (bU tW rU : List (BitVec 64)) {R : Mem 64 → Prop} (m : Mem 64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0) (hjLt : jBV.toNat < P.p) :
    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R m ↔
    PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXsplit := array64_col_split_eq (pX := ps.pX) hXLen hjLt hPn P.hn.2 hL0Val.2.2.1
  unfold PropMem PropColMem
  rw [hPn, hXsplit]
  constructor <;> intro h <;> exact sep_cast h (by ac_rfl)

private theorem prop_nudge_coord_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV jBV xjPtr : BitVec 64} {tolBV minEBV denomPBV : BitVec 64}
    {Jnext : Cont [i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bC tC rC : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mN : Mem 64}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hjLt : jBV.toNat < P.p)
    (hbCL : bC.length = P.p) (htCL : tC.length = P.n) (hrCL : rC.length = P.n)
    (hmN : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bC tC rC R mN)
    (hNext : ∀ (iOut : BitVec 64) (mU : Mem 64),
      (∃ bU : List (BitVec 64), bU.length = P.p ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tC rC R mU) →
      Jnext (iOut, ()) mU) :
    wp Γ Q X (propNudgeCoordSub probPtr stPtr tolBV nBV minEBV denomPBV jBV (Jnext, ()) xjPtr)
      mN := by
  subst hnBV hxjEq
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len hXLen hjLt
  have hmCol := (propMem_iff_colMem bC tC rC mN hVal hL0Val hjLt).mp hmN
  clear hmN
  unfold propNudgeCoordSub
  unfold PropColMem at hmCol
  refine wp_loop_inv_same (ts := [i64, f64, f64])
    (fun (i, _, _, ()) => i.toNat ≤ P.n)
    (fun (i, _, _, ()) => P.n - i.toNat)
    (fun Ji hJi => ?_) (fun Ji (i, _x2, _xr, ()) hiLe ihI => ?_)
  · sym => fsteps; tactic => exact Nat.zero_le _
  · sym =>
      fsteps_nogrp
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          rw [hi1]; omega
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          rw [hi1]; omega
      · ftactic =>
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_uncond (ts := [f64]) (fun _ (_lamM, ()) => ?_) ?_
              rotate_left 1
              · intro Jlm hJlm; sym => fsteps_nogrp
              sym =>
                fstep; fsteps_nogrp
                ftactic =>
                  refine wp_join_same_uncond (ts := [f64]) (fun _ (_e1, ()) => ?_) ?_
                  rotate_left 1
                  · intro Je1 hJe1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_same_uncond (ts := [f64]) (fun _ (_eD, ()) => ?_) ?_
                          rotate_left 1
                          · intro Jd hJd
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join_same_uncond (ts := [f64])
                                    (fun _ (_eS, ()) => ?_) ?_
                                  rotate_left 1
                                  · intro Js hJs; sym => fsteps_nogrp
                                  sym => fstep; fsteps_nogrp
                          sym => fstep; fsteps_nogrp
                  refine wp_join_same_uncond (ts := [f64]) (fun _ (_e2, ()) => ?_) ?_
                  rotate_left 1
                  · intro Je2 hJe2; sym => fsteps_nogrp
                  refine wp_join_group (ts := [f64])
                    (P := fun _ mU =>
                      ∃ bU : List (BitVec 64), bU.length = P.p ∧
                        PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs
                          jBV bU tC rC R mU) ?_ ?_
                  · rintro Jst _ mU ⟨bU, hbUL, hmU⟩
                    sym =>
                      fstep; fsteps_nogrp
                      tactic =>
                        exact ⟨bU, hbUL,
                          (propMem_iff_colMem bU tC rC mU hVal hL0Val hjLt).mpr hmU⟩
                  · intro Jst hJst
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_same_uncond (ts := [f64]) (fun _ (eV, ()) => ?_) ?_
                          rotate_left 1
                          · intro Je3 hJe3; sym => fsteps_nogrp
                          sym =>
                            fstep; fsteps_nogrp
                            tactic =>
                              refine ⟨bC.set jBV.toNat eV,
                                by simp only [List.length_set]; exact hbCL, ?_⟩
                              unfold PropColMem; framecalc
                      · ftactic =>
                          refine wp_join_group (ts := [])
                            (P := fun () mU =>
                              ∃ bU : List (BitVec 64), bU.length = P.p ∧
                                PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs
                                  jBV bU tC rC R mU) ?_ ?_
                          · rintro Jlo ⟨⟩ mU hP
                            sym => fstep; fsteps_nogrp; tactic => exact hP
                          · intro Jlo hJlo
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join_same_uncond (ts := [f64])
                                    (fun _ (eV, ()) => ?_) ?_
                                  rotate_left 1
                                  · intro Je4 hJe4; sym => fsteps_nogrp
                                  sym =>
                                    fstep; fsteps_nogrp
                                    tactic =>
                                      refine ⟨bC.set jBV.toNat eV,
                                        by simp only [List.length_set]; exact hbCL, ?_⟩
                                      unfold PropColMem; framecalc
                              · tactic => exact ⟨bC, hbCL, hmCol⟩

private theorem prop_nudge_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV pBV iInit : BitVec 64} {tolBV : BitVec 64}
    {Jexit : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW tC rC : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mL : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hassLen : P.p ≤ curBs.length)
    (hbL : bW.length = P.p) (htCL : tC.length = P.n) (hrCL : rC.length = P.n)
    (hmL : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tC rC R mL)
    (hExit : ∀ (jOut iOut : BitVec 64) (mE : Mem 64),
      (∃ bE : List (BitVec 64), bE.length = P.p ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tC rC R mE) →
      Jexit (jOut, iOut, ()) mE) :
    wp Γ Q X (propNudgeSub probPtr stPtr tolBV nBV pBV iInit (Jexit, ())) mL := by
  subst hnBV hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  unfold propNudgeSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (j, _iCur, ()) mN =>
          j.toNat ≤ P.p ∧ ∃ bC : List (BitVec 64), bC.length = P.p ∧
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bC tC rC R mN)
        (fun (j, _iCur, ()) _ => P.p - j.toNat)
        (fun Jn hJn => ?_) (fun Jn (j, iCur, ()) mN hinvN ihN => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, bW, hbL, hmL⟩
      · rcases hinvN with ⟨hjLe, bC, hbCL, hmN⟩
        unfold PropMem at hmN
        sym =>
          fsteps_nogrp
          · fstep
            ftactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              have hStepN : ∀ (iOut : BitVec 64) (mU : Mem 64),
                  (∃ bU : List (BitVec 64), bU.length = P.p ∧
                    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tC rC R mU) →
                  J (iOut, ()) mU := by
                intro iOut mU ⟨bU, hbUL, hmU⟩
                refine hJ (iOut, ()) mU ?_
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hj1]; omega
                  · tactic => exact ⟨by rw [hj1]; omega, bU, hbUL, hmU⟩
              have hKeepN : J (iCur, ()) mN := hStepN iCur mN ⟨bC, hbCL, hmN⟩
              clear hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    fsplit_wp (prop_nudge_coord_wp rfl rfl hVal hL0Val hjLt hbCL htCL hrCL
                      hmN hStepN)
                · tactic => exact hKeepN
                · tactic => exact hKeepN
          · tactic => exact ⟨bC, hbCL, hmN⟩

private theorem prop_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr stPtr uBV nBV pBV xExtra : BitVec 64} {tolBV : BitVec 64}
    {exactCard : Bool} {lam0Ptr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hassLen : P.p ≤ curBs.length)
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m') :
    wp Γ Q X (propTailSub probPtr stPtr uBV tolBV nBV pBV exactCard xExtra) m0 := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold propTailSub
  refine wp_loop_inv (ts := [i64, i64])
    (fun (_jCur, i, ()) mL =>
      i.toNat ≤ P.n ∧ ∃ (rC tC : List (BitVec 64)), rC.length = P.n ∧ tC.length = P.n ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tC rC R mL)
    (fun (_jCur, i, ()) _ => P.n - i.toNat)
    (fun Jt hJt => ?_) (fun Jt (jCur, i, ()) mL hinv ih => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, rW, tW, hrL, htL, hm0⟩
  · rcases hinv with ⟨hiLe, rC, tC, hrCL, htCL, hmL⟩
    unfold PropMem at hmL
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          refine wp_loop_inv_same (ts := [i64, f64])
            (fun (j, _, ()) => j.toNat ≤ P.p)
            (fun (j, _, ()) => P.p - j.toNat)
            (fun Jj hJj => ?_) (fun Jj (j, _ri, ()) hjLe ihJ => ?_)
          · sym => fsteps; tactic => exact Nat.zero_le _
          · sym =>
              fsteps_nogrp
              · fstep
                ftactic =>
                  have hjLt : j.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                  have hJri : ∀ (riN : BitVec 64), J (riN, ()) mL := by
                    intro riN; refine hJ (riN, ()) mL ?_; clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; omega
                      · tactic => rw [hj1]; omega
                  clear hJ
                  have hltIdx : i.toNat + j.toNat * ps.n.toNat < pb.xWs.length := by
                    rw [hPn, hXLen]
                    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
                    rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
                  sym => fsteps_nogrp
              · tactic => rw [hi1]; omega
              · tactic =>
                  refine ⟨by rw [hi1]; omega,
                    rC.set i.toNat _ri, tC.set i.toNat _ri,
                    by simp only [List.length_set]; exact hrCL,
                    by simp only [List.length_set]; exact htCL, ?_⟩
                  unfold PropMem; framecalc
      · -- exit refresh loop: `if (u == 0 && (exact_card || st->pool_M > 1))`
        fstep
        ftactic =>
          have hExitU : ∀ (jOut iOut : BitVec 64) (mE : Mem 64),
              (∃ bE : List (BitVec 64), bE.length = P.p ∧
                PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tC rC R mE) →
              J (jOut, iOut, ()) mE := by
            intro jOut iOut mE ⟨bE, hbEL, hmE⟩
            refine hJ (jOut, iOut, ()) mE ?_
            clear hJ
            sym => fsteps_nogrp; tactic => exact hQ bE tC rC mE hbEL htCL hrCL hmE
          have hSkipU : J (jCur, i, ()) mL := hExitU jCur i mL ⟨bW, hbL, hmL⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have hDoNudge : J () mL := by
                  refine hJ () mL ?_
                  clear hJ
                  fsplit_wp (prop_nudge_wp rfl rfl hVal hL0Val hassLen hbL htCL hrCL hmL hExitU)
                clear hJ
                cases exactCard
                · sym =>
                    fsteps_nogrp
                    tactic => exact hSkipU
                · sym => fsteps_nogrp
            · tactic => exact hSkipU

/-! ## 4. Sliced Coordinate-Update & Column-Dot Phases (`prop_coord_upd_wp`, `prop_coord_wp`) -/

private theorem prop_coord_upd_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV : BitVec 64} {sBV : BitVec 8}
    {Jiter : Cont [i64, f64]} {xjPtr iDot x2 xr curv : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (_hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hjLt : jBV.toNat < P.p)
    (hbJL : bJ.length = P.p) (hrJL : rJ.length = P.n)
    (hmCol : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ tW rJ R mJ)
    (hCont : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
      bU.length = P.p → rU.length = P.n →
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
      Jiter (iN, mdN, ()) mU) :
    wp Γ Q X (propCoordUpdSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ())
      xjPtr iDot x2 xr curv) mJ := by
  subst hnBV hxjEq
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len hXLen hjLt
  unfold propCoordUpdSub
  unfold PropColMem at hmCol
  sym =>
    -- Join for `if (iv_is_finite(curv) && curv > 0.0)` (`[i64, f64]`)
    fstep
    ftactic =>
      have hC1 : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
          bU.length = P.p → rU.length = P.n →
          PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
          J (iN, mdN, ()) mU := fun iN mdN bU rU mU hbU hrU hmU =>
        hJ (iN, mdN,
          ()) mU (by sym => fsteps_nogrp; tactic => exact hCont iN mdN bU rU mU hbU hrU hmU)
      have hKeep1 : J (iDot, maxDBV, ()) mJ := hC1 iDot maxDBV bJ rJ mJ hbJL hrJL hmCol
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `finite(curv) && curv > 0`: join for `z1` ternary
          fstep
          ftactic =>
            have hJz1 : ∀ z1 : BitVec 64, J (z1, ()) mJ := by
              intro z1; refine hJ (z1, ()) mJ ?_; clear hJ
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hJlo : ∀ z2 : BitVec 64, J (z2, ()) mJ := by
                    intro z2; refine hJ (z2, ()) mJ ?_; clear hJ
                    sym =>
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hJhi : ∀ z3 : BitVec 64, J (z3, ()) mJ := by
                          intro z3; refine hJ (z3, ()) mJ ?_; clear hJ
                          sym =>
                            fsteps_nogrp
                            fstep
                            ftactic =>
                              have hJbnew : ∀ bnew : BitVec 64, J (bnew, ()) mJ := by
                                intro bnew; refine hJ (bnew, ()) mJ ?_; clear hJ
                                sym =>
                                  fsteps_nogrp
                                  -- Join for `if (iv_is_finite(bnew) && bnew != bold)` (`[i64,
                                  -- f64]`)
                                  fstep
                                  ftactic =>
                                    have hC2 : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64))
                                      (mU : Mem 64),
                                        bU.length = P.p → rU.length = P.n →
                                        PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV
                                          bU tW rU R mU →
                                        J (iN, mdN, ()) mU := by
                                      intro iN mdN bU rU mU hbU hrU hmU
                                      refine hJ (iN, mdN, ()) mU ?_; clear hJ
                                      sym =>
                                        fsteps_nogrp
                                        tactic => exact hC1 iN mdN bU rU mU hbU hrU hmU
                                    have hKeep2 : J (iDot, maxDBV, ()) mJ :=
                                      hC2 iDot maxDBV bJ rJ mJ hbJL hrJL hmCol
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · -- `iv_is_finite(bnew) && bnew != bold`: join for `max_delta
                                        fstep
                                        ftactic =>
                                          have hJmd : ∀ mdN : BitVec 64, J (mdN, ()) mJ := by
                                            intro mdN; refine hJ (mdN, ()) mJ ?_; clear hJ
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                let bJ' := bJ.set jBV.toNat bnew
                                                have hbJ'L : bJ'.length = P.p := by
                                                  simp only [bJ', List.length_set]; exact hbJL
                                                refine wp_loop_inv (ts := [i64])
                                                  (fun (i, ()) mR =>
                                                    i.toNat ≤ P.n ∧ ∃ rU : List (BitVec 64),
                                                      rU.length = P.n ∧
                                                      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws
                                                        st0 curBs jBV bJ' tW rU R mR)
                                                  (fun (i, ()) _ => P.n - i.toNat)
                                                  (fun Jr hJr => ?_) (fun Jr (i,
                                                    ()) mR hinvR ihR => ?_)
                                                · sym =>
                                                    fsteps
                                                    tactic =>
                                                      refine ⟨Nat.zero_le _, rJ, hrJL, ?_⟩
                                                      unfold PropColMem; dsimp only [bJ']; framecalc
                                                · rcases hinvR with ⟨hiLeR, rU, hrUL, hmR⟩
                                                  unfold PropColMem at hmR
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic =>
                                                        have hiLt : i.toNat < P.n := by omega
                                                        have hi1 := bv64_add1_toNat i (by
                                                          unfold bwenMaxDim at hPnMax; omega)
                                                        rw [hi1]; omega
                                                    · tactic =>
                                                        have hiLt : i.toNat < P.n := by omega
                                                        have hi1 := bv64_add1_toNat i (by
                                                          unfold bwenMaxDim at hPnMax; omega)
                                                        refine ⟨by rw [hi1]; omega, _, ?_,
                                                          by unfold PropColMem; framecalc⟩
                                                        omega
                                                    · tactic =>
                                                        exact hC2 i mdN bJ' rU mR hbJ'L hrUL hmR
                                          clear hJ
                                          sym => fsteps_nogrp
                                      · tactic => exact hKeep2
                                      · tactic => exact hKeep2
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                fstep
                                ftactic =>
                                  have hJpen : ∀ pen1 : BitVec 64, J (pen1, ()) mJ := by
                                    intro pen1; refine hJ (pen1, ()) mJ ?_; clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      fstep
                                      ftactic =>
                                        have hJb2 : ∀ b2 : BitVec 64, J (b2, ()) mJ := fun b2 =>
                                          hJ (b2, ()) mJ (by sym => fsteps_nogrp)
                                        clear hJ
                                        sym => fsteps_nogrp
                                  clear hJ
                                  sym => fsteps_nogrp
                        clear hJ
                        sym => fsteps_nogrp
                  clear hJ
                  sym => fsteps_nogrp
            clear hJ
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJz1b : ∀ z1 : BitVec 64, J (z1, ()) mJ := fun z1 =>
                  hJ (z1, ()) mJ (by sym => fsteps_nogrp)
                clear hJ
                sym => fsteps_nogrp
        · tactic => exact hKeep1
        · tactic => exact hKeep1

private theorem prop_coord_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV : BitVec 64} {sBV : BitVec 8}
    {Jiter : Cont [i64, f64]} {xjPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hjLt : jBV.toNat < P.p)
    (hbJL : bJ.length = P.p) (hrJL : rJ.length = P.n)
    (hmJ : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
    (hCont : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
      bU.length = P.p → rU.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R mU →
      Jiter (iN, mdN, ()) mU) :
    wp Γ Q X (propCoordSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ()) xjPtr) mJ :=
      by
  subst hnBV hxjEq
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len hXLen hjLt
  have hmCol := (propMem_iff_colMem bJ tW rJ mJ hVal hL0Val hjLt).mp hmJ
  have hContCol : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
      bU.length = P.p → rU.length = P.n →
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
      Jiter (iN, mdN, ()) mU :=
    fun iN mdN bU rU mU hbU hrU hmU =>
      hCont iN mdN bU rU mU hbU hrU ((propMem_iff_colMem bU tW rU mU hVal hL0Val hjLt).mpr hmU)
  clear hmJ
  unfold propCoordSub
  unfold PropColMem at hmCol
  refine wp_loop_inv_same (ts := [i64, f64, f64])
    (fun (i, _, _, ()) => i.toNat ≤ P.n)
    (fun (i, _, _, ()) => P.n - i.toNat)
    (fun Ji hJi => ?_) (fun Ji (i, _x2, _xr, ()) hiLe ihI => ?_)
  · sym => fsteps; tactic => exact Nat.zero_le _
  · sym =>
      fsteps_nogrp
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          rw [hi1]; omega
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          rw [hi1]; omega
      · tactic =>
          exact prop_coord_upd_wp rfl rfl hVal hL0Val hlamLen hjLt hbJL hrJL hmCol hContCol

/-! ## 5. Sliced Excess-Support Prune Phase (`prop_prune_wp`) -/

private theorem prop_prune_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr stPtr uBV nBV pBV kBV : BitVec 64} {Jph : Cont [i64, i64, i64]}
    {phaseBV jSw iSw : BitVec 64} {lam0Ptr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bS tW rS : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mSw : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hassLen : P.p ≤ curBs.length)
    (hbSL : bS.length = P.p) (hrSL : rS.length = P.n)
    (hmSw : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
    (hCont : ∀ (jE iE : BitVec 64) (bE rE : List (BitVec 64)) (mE : Mem 64),
      bE.length = P.p → rE.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tW rE R mE →
      Jph (jE, iE, phaseBV + 1, ()) mE) :
    wp Γ Q X (propPruneSub probPtr stPtr uBV nBV pBV kBV (Jph, ()) phaseBV jSw iSw) mSw := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  unfold propPruneSub
  sym =>
    fstep
    ftactic =>
      have hEndPhase : ∀ (jE iE : BitVec 64) (mEnd : Mem 64),
          (∃ bE rE : List (BitVec 64), bE.length = P.p ∧ rE.length = P.n ∧
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bE tW rE R mEnd) →
          J (jE, iE, ()) mEnd := by
        intro jE iE mEnd ⟨bE, rE, hbEL, hrEL, hmEnd⟩
        refine hJ (jE, iE, ()) mEnd ?_; clear hJ
        sym => fsteps_nogrp; tactic => exact hCont jE iE bE rE mEnd hbEL hrEL hmEnd
      have hSkipPrune : J (jSw, iSw, ()) mSw := hEndPhase jSw iSw mSw ⟨bS, rS, hbSL, hrSL, hmSw⟩
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `phase == 0 && u > 0`: count `nz` `(j, nz)`, then `drop_iter` loop!
          ftactic =>
            unfold PropMem at hmSw
            refine wp_loop_inv_same (ts := [i64, i64])
              (fun (jBV, _, ()) => jBV.toNat ≤ P.p)
              (fun (jBV, _, ()) => P.p - jBV.toNat)
              (fun Jnz hJnz => ?_) (fun Jnz (jBV, _nzBV, ()) hjLe ihNz => ?_)
            · sym => fsteps; tactic => exact Nat.zero_le _
            · sym =>
                fsteps_nogrp
                · -- `j < p`: join for `if (beta_cand[j] != 0.0) nz++`
                  fstep
                  ftactic =>
                    have hjLt : jBV.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hPpMax; omega)
                    have hNzNext : ∀ nzN : BitVec 64, J (nzN, ()) mSw := by
                      intro nzN; refine hJ (nzN, ()) mSw ?_; clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [hj1]; omega
                        · tactic => rw [hj1]; omega
                    clear hJ
                    sym => fsteps_nogrp
                · -- Exit `nz` count loop: `while (nz > K && drop_iter < p)` (`j, i, nz, drop_iter`)
                  ftactic =>
                    refine wp_loop_inv (ts := [i64, i64, i64, i64])
                      (fun (_, _, _nzC, diBV, ()) mD =>
                        diBV.toNat ≤ P.p ∧
                        ∃ bD rD : List (BitVec 64), bD.length = P.p ∧ rD.length = P.n ∧
                          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bD tW rD R mD)
                      (fun (_, _, _, diBV, ()) _ => P.p - diBV.toNat)
                      (fun Jd hJd => ?_) (fun Jd (jD, iD, nzC, diBV, ()) mD hinvD ihD => ?_)
                    · sym => fsteps; tactic => exact ⟨Nat.zero_le _, bS, rS, hbSL, hrSL, hmSw⟩
                    · rcases hinvD with ⟨hdiLe, bD, rD, hbDL, hrDL, hmD⟩
                      sym =>
                        fsteps_nogrp
                        · -- `nz > K && drop_iter < p`: find `min_j` `(j, min_j, min_mag)`
                          ftactic =>
                            have hdiLt : diBV.toNat < P.p := by omega
                            have hdi1 :=
                              bv64_add1_toNat diBV (by unfold l0CardMaxP at hPpMax; omega)
                            unfold PropMem at hmD
                            refine wp_loop_inv_same (ts := [i64, i64, f64])
                              (fun (jBV, minJ, _, ()) => jBV.toNat ≤ P.p ∧ minJ.toNat ≤ P.p)
                              (fun (jBV, _, _, ()) => P.p - jBV.toNat)
                              (fun Jm hJm => ?_) (fun Jm (jBV, minJ, minMag, ()) hinvM ihM => ?_)
                            · sym => fsteps; tactic => exact ⟨Nat.zero_le _, by omega⟩
                            · rcases hinvM with ⟨hjLeM, hminLe⟩
                              sym =>
                                fsteps_nogrp
                                · -- `j < p`: join for `if (cur_assign[j] == UNDEC && beta_cand[j] !
                                  fstep
                                  ftactic =>
                                    have hjLtM : jBV.toNat < P.p := by omega
                                    have hj1M :=
                                      bv64_add1_toNat jBV (by unfold l0CardMaxP at hPpMax; omega)
                                    have hStepMin : ∀ (mN : BitVec 64) (mgN : BitVec 64),
                                        mN.toNat ≤ P.p → J (mN, mgN, ()) mD := by
                                      intro mN mgN hmLe
                                      refine hJ (mN, mgN, ()) mD ?_; clear hJ
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hj1M]; omega
                                        · tactic => exact ⟨by rw [hj1M]; omega, hmLe⟩
                                    have hKeepMin : J (minJ, minMag, ()) mD :=
                                      hStepMin minJ minMag hminLe
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · fstep
                                        ftactic =>
                                          have hStepMin2 : ∀ (mN : BitVec 64) (mgN : BitVec 64),
                                              mN.toNat ≤ P.p → J (mN, mgN, ()) mD := by
                                            intro mN mgN hmLe
                                            refine hJ (mN, mgN, ()) mD ?_; clear hJ
                                            sym =>
                                              fsteps_nogrp
                                              tactic => exact hStepMin mN mgN hmLe
                                          have hKeepMin2 : J (minJ, minMag, ()) mD :=
                                            hStepMin2 minJ minMag hminLe
                                          clear hJ
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => exact hStepMin2 jBV _ (by omega)
                                            · tactic => exact hStepMin2 jBV _ (by omega)
                                            · tactic => exact hKeepMin2
                                            · tactic => exact hKeepMin2
                                      · tactic => exact hKeepMin
                                      · tactic => exact hKeepMin
                                · -- Exit `min_j` search: `if (min_j < p)` zero `beta_cand[min_j]` a
                                  fstep
                                  ftactic =>
                                    have hAfterMin : ∀ (iN nzN : BitVec 64) (mU : Mem 64),
                                        (∃ bU rU : List (BitVec 64), bU.length = P.p ∧
                                          rU.length = P.n ∧
                                          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU
                                            tW rU R mU) →
                                        J (iN, nzN, ()) mU := by
                                      intro iN nzN mU ⟨bU, rU, hbUL, hrUL, hmU⟩
                                      refine hJ (iN, nzN, ()) mU ?_; clear hJ
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hdi1]; omega
                                        · tactic => exact ⟨by rw [hdi1]; omega, bU, rU, hbUL, hrUL,
                                          hmU⟩
                                    have hSkipMin : J (iD, nzC, ()) mD :=
                                      hAfterMin iD nzC mD ⟨bD, rD, hbDL, hrDL, hmD⟩
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · -- `min_j < p`
                                        ftactic =>
                                          have hminLt : minJ.toNat < P.p := by omega
                                          let bD' := bD.set minJ.toNat 0#64
                                          have hbD'L : bD'.length = P.p := by
                                            simp only [bD', List.length_set]; exact hbDL
                                          have hcolMLen : ((pb.xWs.drop (minJ.toNat *
                                            ps.n.toNat)).take ps.n.toNat).length = P.n := by
                                            rw [hPn]; exact col_take_len hXLen hminLt
                                          refine wp_loop_inv (ts := [i64])
                                            (fun (i, ()) mR =>
                                              i.toNat ≤ P.n ∧
                                                ∃ rU : List (BitVec 64), rU.length = P.n ∧
                                                PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                                                  curBs
                                                  minJ bD' tW rU R mR)
                                            (fun (i, ()) _ => P.n - i.toNat)
                                            (fun Jr hJr => ?_) (fun Jr (i, ()) mR hinvR ihR => ?_)
                                          · sym =>
                                              fsteps
                                              tactic =>
                                                refine ⟨Nat.zero_le _, rD, hrDL,
                                                  (propMem_iff_colMem bD' tW rD _ hVal hL0Val
                                                    hminLt).mp ?_⟩
                                                unfold PropMem; dsimp only [bD']; framecalc
                                          · rcases hinvR with ⟨hiLeR, rU, hrUL, hmR⟩
                                            unfold PropColMem at hmR
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  have hiLt : i.toNat < P.n := by omega
                                                  have hi1 := bv64_add1_toNat i (by
                                                    unfold bwenMaxDim at hPnMax; omega)
                                                  rw [hi1]; omega
                                              · tactic =>
                                                  have hiLt : i.toNat < P.n := by omega
                                                  have hi1 := bv64_add1_toNat i (by
                                                    unfold bwenMaxDim at hPnMax; omega)
                                                  refine ⟨by rw [hi1]; omega, _, ?_,
                                                    by unfold PropColMem; framecalc⟩
                                                  omega
                                              · tactic =>
                                                  exact hAfterMin i (nzC - 1) mR
                                                    ⟨bD', rU, hbD'L, hrUL,
                                                      (propMem_iff_colMem bD' tW rU mR hVal hL0Val
                                                        hminLt).mpr hmR⟩
                                      · tactic => exact hSkipMin
                        · tactic => exact hEndPhase jD iD mD ⟨bD, rD, hbDL, hrDL, hmD⟩
                        · tactic => exact hEndPhase jD iD mD ⟨bD, rD, hbDL, hrDL, hmD⟩
        · tactic => exact hSkipPrune
        · tactic => exact hSkipPrune

/-! ## 6. Main Phase Loop (`prop_phase_wp`) & Entry (`bwen_l0_card_node_propose_wp`) -/

private theorem prop_leaf_ref_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV pBV : BitVec 64} {Jref : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bS tW rS : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mSw : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hbSL : bS.length = P.p) (hrSL : rS.length = P.n)
    (hmSw : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
    (hAfter : ∀ (jR iR : BitVec 64) (rR : List (BitVec 64)) (mR : Mem 64),
      rR.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR →
      Jref (jR, iR, ()) mR) :
    wp Γ Q X (propLeafRefSub probPtr stPtr nBV pBV (Jref, ())) mSw := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold propLeafRefSub
  refine wp_loop_inv (ts := [i64])
    (fun (iC, ()) mC =>
      iC.toNat ≤ P.n ∧ ∃ rC : List (BitVec 64), rC.length = P.n ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rC R mC)
    (fun (iC, ()) _ => P.n - iC.toNat)
    (fun Jc hJc => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, rS, hrSL, hmSw⟩)
    (fun Jc (iC, ()) mC ⟨hiLe, rC, hrCL, hmC⟩ ihC => ?_)
  unfold PropMem at hmC
  sym =>
    fsteps_nogrp
    · tactic =>
        have hiLt : iC.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat iC (by unfold bwenMaxDim at hPnMax; omega)
        rw [hi1]; omega
    · tactic =>
        have hiLt : iC.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat iC (by unfold bwenMaxDim at hPnMax; omega)
        refine ⟨by rw [hi1]; omega, rC.set iC.toNat (pb.yWs[iC.toNat]'(by omega)),
          by simp only [List.length_set]; exact hrCL, ?_⟩
        unfold PropMem; framecalc
    · ftactic =>
        refine wp_loop_inv (ts := [i64, i64])
          (fun (jR, _, ()) mR =>
            jR.toNat ≤ P.p ∧ ∃ rR : List (BitVec 64), rR.length = P.n ∧
              PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR)
          (fun (jR, _, ()) _ => P.p - jR.toNat)
          (fun Jr hJr => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, rC, hrCL, hmC⟩)
          (fun Jr (jR, iR, ()) mR ⟨hjLe, rR, hrRL, hmR⟩ ihR => ?_)
        unfold PropMem at hmR
        sym =>
          fsteps_nogrp
          · fstep
            ftactic =>
              have hjLt : jR.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat jR (by unfold l0CardMaxP at hPpMax; omega)
              have hJcol : ∀ (iN : BitVec 64) (rN : List (BitVec 64)) (mN : Mem 64),
                  rN.length = P.n →
                  PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rN R mN →
                  J (iN, ()) mN := fun iN rN mN hrNL hmN =>
                hJ (iN, ()) mN (by
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hj1]; omega
                    · tactic => exact ⟨by rw [hj1]; omega, rN, hrNL, hmN⟩)
              clear hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hxColLen : ((pb.xWs.drop (jR.toNat * ps.n.toNat)).take ps.n.toNat).length =
                        P.n := by rw [hPn]; exact col_take_len hXLen hjLt
                    have hmSplit := (propMem_iff_colMem bS tW rR mR hVal hL0Val hjLt).mp hmR
                    clear hmR
                    refine wp_loop_inv (ts := [i64])
                      (fun (iK, ()) mK =>
                        iK.toNat ≤ P.n ∧ ∃ rK : List (BitVec 64), rK.length = P.n ∧
                          PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jR bS tW rK R mK)
                      (fun (iK, ()) _ => P.n - iK.toNat)
                      (fun Jk hJk => by
                        sym => fsteps; tactic => exact ⟨Nat.zero_le _, rR, hrRL, hmSplit⟩)
                      (fun Jk (iK, ()) mK ⟨hiKLe, rK, hrKL, hmK⟩ ihK => ?_)
                    unfold PropColMem at hmK
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hiKLt : iK.toNat < P.n := by omega
                          have hiK1 := bv64_add1_toNat iK (by unfold bwenMaxDim at hPnMax; omega)
                          rw [hiK1]; omega
                      · tactic =>
                          rename_i pk pk_h hpk hm'
                          have hiKLt : iK.toNat < P.n := by omega
                          have hiK1 := bv64_add1_toNat iK (by unfold bwenMaxDim at hPnMax; omega)
                          exact ⟨by rw [hiK1]; omega, pk, by rw [hpk, hrKL],
                            by unfold PropColMem; framecalc⟩
                      · tactic =>
                          exact hJcol iK rK mK hrKL
                            ((propMem_iff_colMem bS tW rK mK hVal hL0Val hjLt).mpr hmK)
                · tactic => exact hJcol iR rR mR hrRL hmR
          · tactic => exact hAfter jR iR rR mR hrRL hmR

private theorem prop_phase_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr uBV nBV pBV kBV x1 x2 maxSw0BV nPhasesBV : BitVec 64}
    {tolBV : BitVec 64} {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hassLen : P.p ≤ curBs.length)
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hMaxSw0 : maxSw0BV.toNat ≤ l0CardMaxLeafIt)
    (hNPhases : nPhasesBV.toNat ≤ 2)
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m') :
    wp Γ Q X (propPhaseSub probPtr lam0Ptr stPtr uBV tolBV nBV pBV kBV exactCard x1 x2 maxSw0BV
      nPhasesBV) m0 := by
  subst hnBV hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  unfold propPhaseSub
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (_, _, phaseBV, ()) mP =>
      phaseBV.toNat ≤ nPhasesBV.toNat ∧
      ∃ (bP rP : List (BitVec 64)), bP.length = P.p ∧ rP.length = P.n ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bP tW rP R mP)
    (fun (_, _, phaseBV, ()) _ => nPhasesBV.toNat - phaseBV.toNat)
    (fun Jph hJph => ?_) (fun Jph (_jPh, _iPh, phaseBV, ()) mP hinvP ihP => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, bW, rW, hbL, hrL, hm0⟩
  · rcases hinvP with ⟨hphLe, bP, rP, hbPL, hrPL, hmP⟩
    sym =>
      fsteps_nogrp
      · -- `phase < n_phases`: join for `max_sw = (phase == 0) ? max_sw0 : 12`
        fstep
        ftactic =>
          have hphLt : phaseBV.toNat < nPhasesBV.toNat := by omega
          have hph1 := bv64_add1_toNat phaseBV (by omega)
          have hAfterMaxSw : ∀ (maxSwBV : BitVec 64),
              maxSwBV.toNat ≤ l0CardMaxLeafIt → J (maxSwBV, ()) mP := by
            intro maxSwBV hMaxSwLe
            refine hJ (maxSwBV, ()) mP ?_; clear hJ
            dsimp only [Blocks.get]
            refine wp_loop_inv (ts := [i64, i64, i64])
              (fun (_, _, swBV, ()) mSw =>
                swBV.toNat ≤ maxSwBV.toNat ∧
                ∃ (bS rS : List (BitVec 64)), bS.length = P.p ∧ rS.length = P.n ∧
                  PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
              (fun (_, _, swBV, ()) _ => maxSwBV.toNat - swBV.toNat)
              (fun Jsw hJsw => ?_) (fun Jsw (jSw, iSw, swBV, ()) mSw hinvSw ihSw => ?_)
            · sym => fsteps; tactic => exact ⟨Nat.zero_le _, bP, rP, hbPL, hrPL, hmP⟩
            · rcases hinvSw with ⟨hswLe, bS, rS, hbSL, hrSL, hmSw⟩
              sym =>
                fsteps_nogrp
                · -- `sw < max_sw`: optional leaf refresh (`if (u == 0)`), then inner `j < p` loop
                  fstep
                  ftactic =>
                    have hswLt : swBV.toNat < maxSwBV.toNat := by omega
                    have hsw1 := bv64_add1_toNat swBV (by unfold l0CardMaxLeafIt at hMaxSwLe; omega)
                    have hAfterRef : ∀ (jR iR : BitVec 64) (rR : List (BitVec 64)) (mR : Mem 64),
                        rR.length = P.n →
                        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR →
                        J (jR, iR, ()) mR := by
                      intro jR iR rR mR hrRL hmR
                      refine hJ (jR, iR, ()) mR ?_; clear hJ
                      refine wp_loop_inv (ts := [i64, i64, f64])
                        (fun (jBV, _, _, ()) mJ =>
                          jBV.toNat ≤ P.p ∧
                          ∃ (bJ rJ : List (BitVec 64)), bJ.length = P.p ∧ rJ.length = P.n ∧
                            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
                        (fun (jBV, _, _, ()) _ => P.p - jBV.toNat)
                        (fun Jj hJj => ?_) (fun Jj (jBV, iJ, maxDBV, ()) mJ hinvJ ihJ => ?_)
                      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, bS, rR, hbSL, hrRL, hmR⟩
                      · rcases hinvJ with ⟨hjLe, bJ, rJ, hbJL, hrJL, hmJ⟩
                        unfold PropMem at hmJ
                        sym =>
                          fsteps_nogrp
                          · -- `j < p`: join for `bool active = ...`
                            fstep
                            ftactic =>
                              have hjLt : jBV.toNat < P.p := by omega
                              have hj1 :=
                                bv64_add1_toNat jBV (by unfold l0CardMaxP at hPpMax; omega)
                              have hAfterActive : ∀ (act : BitVec 32), J (act, ()) mJ := by
                                intro act; refine hJ (act, ()) mJ ?_; clear hJ
                                sym =>
                                  fsteps_nogrp
                                  fstep
                                  ftactic =>
                                    have hJiter : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64))
                                      (mU : Mem 64),
                                        bU.length = P.p → rU.length = P.n →
                                        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW
                                          rU R mU →
                                        J (iN, mdN, ()) mU := by
                                      intro iN mdN bU rU mU hbU hrU hmU
                                      refine hJ (iN, mdN, ()) mU ?_; clear hJ
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hj1]; omega
                                        · tactic =>
                                            exact ⟨by rw [hj1]; omega, bU, rU, hbU, hrU, hmU⟩
                                    have hKeepJ : J (iJ, maxDBV, ()) mJ :=
                                      hJiter iJ maxDBV bJ rJ mJ hbJL hrJL hmJ
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          exact prop_coord_wp rfl rfl hVal hL0Val hlamLen hjLt hbJL
                                            hrJL hmJ hJiter
                                      · tactic => exact hKeepJ
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                -- `phase != 0`: `s == FIXED1 || beta_cand[j] != 0.0`
                                fstep
                                ftactic =>
                                  have hAct2 : ∀ a2 : Bool, J (a2, ()) mJ := fun a2 =>
                                    hJ (a2, ()) mJ (by sym => fsteps_nogrp)
                                  clear hJ
                                  sym => fsteps_nogrp
                          · -- Exit `j < p` loop: `sw = sw + 1; if (max_delta < 1e-13) sw = max_sw;`
                            fstep
                            ftactic =>
                              have hSwNext : ∀ swN : BitVec 64, swN.toNat ≤ maxSwBV.toNat →
                                  maxSwBV.toNat - swN.toNat < maxSwBV.toNat - swBV.toNat →
                                  J (swN, ()) mJ := by
                                intro swN hle hlt
                                refine hJ (swN, ()) mJ ?_; clear hJ
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hlt
                                  · tactic => exact ⟨hle, bJ, rJ, hbJL, hrJL, hmJ⟩
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic => exact Nat.le_refl _
                                · tactic => omega
                                · tactic => rw [hsw1]; omega
                                · tactic => rw [hsw1]; omega
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact prop_leaf_ref_wp rfl rfl hVal hL0Val hbSL hrSL hmSw hAfterRef
                      · tactic => exact hAfterRef jSw iSw rS mSw hrSL hmSw
                · -- Exit `sw < max_sw` loop -> `prop_prune_wp`!
                  tactic =>
                    exact prop_prune_wp rfl rfl hVal hL0Val hassLen hbSL hrSL hmSw
                      fun jE iE bE rE mE hbEL hrEL hmE =>
                        ihP (jE, iE, phaseBV + 1, ()) mE (by dsimp only; rw [hph1]; omega)
                          ⟨by rw [hph1]; omega, bE, rE, hbEL, hrEL, hmE⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact hMaxSw0
            · tactic => unfold l0CardMaxLeafIt; decide
      · -- Exit `phase` loop -> `prop_tail_wp`!
        tactic =>
          exact prop_tail_wp rfl rfl hVal hL0Val hassLen hbPL htL hrPL hmP hQ

set_option maxRecDepth 2000 in
public theorem bwen_l0_card_node_propose_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardNodeProposeSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_propose_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaCandWs, thetaCandWs, rCandWs, curBs, st0, R,
      hm, hVal, hL0Val, hlamLen, hbLen, htLen, hrLen, hassLen, _hassLt, hQ⟩
  unfold Func.wp bwen_l0_card_node_propose_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmP0 := (propMem_iff_spec betaCandWs thetaCandWs rCandWs mem).mp hm
  have hQ' : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m' :=
    fun b' t' r' m' hb' ht' hr' hm' =>
      hQ b' t' r' m' hb' ht' hr' ((propMem_iff_spec b' t' r' m').mpr hm')
  clear hm
  unfold PropMem at hmP0
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: zero `beta_cand[0..p)`
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) m1 =>
          j.toNat ≤ P.p ∧ ∃ b1 : List (BitVec 64), b1.length = P.p ∧
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs rCandWs R m1)
        (fun (j, ()) _ => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, betaCandWs, hbLen, hmP0⟩
      · rcases hinv1 with ⟨hjLe, b1, hb1L, hm1⟩
        unfold PropMem at hm1
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              rw [hj1]; omega
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              refine ⟨by rw [hj1]; omega, b1.set j.toNat 0#64,
                by simp only [List.length_set]; exact hb1L, ?_⟩
              unfold PropMem; framecalc
          · -- Exit Loop 1 -> Loop 2: `r_cand[0..n) = y[0..n)`
            ftactic =>
              refine wp_loop_inv (ts := [i64])
                (fun (i, ()) m2 =>
                  i.toNat ≤ P.n ∧ ∃ r2 : List (BitVec 64), r2.length = P.n ∧
                    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs r2 R m2)
                (fun (i, ()) _ => P.n - i.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
              · sym => fsteps; tactic => exact ⟨Nat.zero_le _, rCandWs, hrLen, hm1⟩
              · rcases hinv2 with ⟨hiLe, r2, hr2L, hm2⟩
                unfold PropMem at hm2
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      rw [hi1]; omega
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      refine ⟨by rw [hi1]; omega, r2.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                        by simp only [List.length_set]; exact hr2L, ?_⟩
                      unfold PropMem; framecalc
                  · -- Exit Loop 2 -> compute `max_sw0`, `n_phases`, call `prop_phase_wp`!
                    fstep
                    ftactic =>
                      have hSw0 : ∀ sw0 : BitVec 64, J (sw0, ()) m2 := by
                        intro sw0; refine hJ (sw0, ()) m2 ?_; clear hJ
                        sym =>
                          fstep
                          ftactic =>
                            have hSw1 : ∀ sw1 : BitVec 64, J (sw1, ()) m2 := by
                              intro sw1; refine hJ (sw1, ()) m2 ?_; clear hJ
                              sym =>
                                fstep
                                ftactic =>
                                  have hSw2 : ∀ sw2 : BitVec 64, sw2.toNat ≤ l0CardMaxLeafIt →
                                    J (sw2, ()) m2 := by
                                    intro sw2 hSw2Le; refine hJ (sw2, ()) m2 ?_; clear hJ
                                    sym =>
                                      fstep
                                      ftactic =>
                                        have hNp : ∀ np : BitVec 64, np.toNat ≤ 2 → J (np, ()) m2 :=
                                          fun np hnp =>
                                          hJ (np,
                                            ()) m2 (prop_phase_wp rfl rfl hVal hL0Val hlamLen
                                            hassLen
                                            hb1L htLen hr2L hSw2Le hnp hm2 hQ')
                                        clear hJ
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => decide
                                          · tactic => decide
                                  clear hJ
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => unfold l0CardMaxLeafIt; decide
                                    · tactic =>
                                        have hle : ¬((4294967296 : BitVec 64).toNat < sw1.toNat) :=
                                          by assumption
                                        have hmax : (4294967296 : BitVec 64).toNat = 4294967296 :=
                                          rfl
                                        unfold l0CardMaxLeafIt; omega
                            clear hJ
                            sym => fsteps_nogrp
                      clear hJ
                      sym => fsteps_nogrp

#assert_std3 bwen_l0_card_node_propose_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.NodePropose
