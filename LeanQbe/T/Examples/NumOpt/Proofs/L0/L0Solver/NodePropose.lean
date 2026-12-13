/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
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
# `NumOpt.Proofs.L0Solver.NodePropose`: Memory-Safety WP Proof for `bwen_l0_vsolv_node_propose`

Proves pure memory-safety + bounded-fuel termination for the untrusted node-relaxation proposal
helper `bwen_l0_vsolv_node_propose` (`<= std3`, zero `sorry`). Because all incumbent updates,
pruning, and screening are independently verified in `dfs_core`, `node_propose` needs zero
numerical postconditions!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodePropose

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem array64_col_split_eq {pX : BitVec 64} {xWs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xWs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hn : n ≤ bwenMaxDim) (hp : p ≤ l0VsolvMaxP) :
    array64 pX xWs =
      (array64 (pX + jBV * nBV * 8#64) ((xWs.drop (jBV.toNat * n)).take n) ⋆
        (array64 pX (xWs.take (jBV.toNat * n)) ⋆
          array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
            ((xWs.drop (jBV.toNat * n)).drop n))) := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen]
    have h1 : jBV.toNat * n + n = (jBV.toNat + 1) * n := (Nat.succ_mul jBV.toNat n).symm
    rw [h1, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold bwenMaxDim at hn; unfold l0VsolvMaxP at hp
    have hjn_lt : jBV.toNat * n < 2 ^ 35 := by
      have : jBV.toNat * n ≤ 4096 * 1048576 := Nat.mul_le_mul (by omega) hn
      omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le,
    array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xWs.drop (jBV.toNat * n)) n (by simp; omega), haddr]
  ac_rfl

private theorem col_take_len_ps {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; omega

private c0_subexpr! propCdSub from bwen_l0_vsolv_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

set_option maxHeartbeats 400000 in
private theorem prop_cd_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr nBV pBV jInit iInit : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW thetaWs rW : List (BitVec 64)} {assignBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hlamLen : lam0Ws.length = P.p) (hassLe : P.p ≤ assignBs.length)
    (hbLen : bW.length = ps.p.toNat) (hthetaLenPs : thetaWs.length = ps.n.toNat)
    (hrL : rW.length = ps.n.toNat)
    (hm2 : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array (t := i8) assignPtr assignBs ⋆
      array64 betaPtr bW ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rW ⋆ R) m2)
    (hQ : ∀ (betaWs' thetaWs' rWs' : List (BitVec 64)) (m' : Mem 64),
      betaWs'.length = P.p → thetaWs'.length = P.n → rWs'.length = P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr betaWs' ⋆ array64 thetaPtr thetaWs' ⋆ array64 rPtr rWs' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (propCdSub probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr nBV pBV jInit iInit)
      m2 := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = ps.n.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hPn]; exact this
  have hLpLen : pb.lpWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hPp]; exact this
  have hLnLen : pb.lnWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hPp]; exact this
  have hRhoLen : pb.rhoWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hPp]; exact this
  have hLoLen : pb.loWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hPp]; exact this
  have hHiLen : pb.hiWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hPp]; exact this
  have hlamLenPs : lam0Ws.length = ps.p.toNat := by omega
  have hassGeP : ps.p.toNat ≤ assignBs.length := by omega
  let Rng : Mem 64 → Prop :=
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R
  let Rro : Mem 64 → Prop :=
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆ Rng
  let PFull : List (BitVec 64) → List (BitVec 64) → Mem 64 → Prop := fun bU rU =>
    array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
    array64 betaPtr bU ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rU ⋆ Rng
  have hHeapEq : ∀ (bW tW rW : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr bW ⋆ array64 thetaPtr tW ⋆ array64 rPtr rW ⋆ R) m0 ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 betaPtr bW ⋆ array64 thetaPtr tW ⋆ array64 rPtr rW ⋆ Rro) m0 := by
    intro bW tW rW m0
    unfold ProbMem BwenProbMem BwenProbStruct.toWords; dsimp only [Rro, Rng]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  have hm2 := (hHeapEq bW thetaWs rW m2).mp hm2
  clear hVal hL0Val
  unfold propCdSub
  -- Loop 3: outer sweeps `(j0, i0, sw)` with `sw < 24u`
  refine wp_loop_inv (ts := [i64, i64, i32])
    (fun (_, _, sw, ()) m3 =>
      sw.toNat ≤ 24 ∧
      ∃ (bS rS : List (BitVec 64)),
        bS.length = ps.p.toNat ∧ rS.length = ps.n.toNat ∧
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
            ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
            ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 betaPtr bS ⋆ array64 thetaPtr thetaWs ⋆
          array64 rPtr rS ⋆ Rro) m3)
    (fun (_, _, sw, ()) _ => 24 - sw.toNat)
    (fun Jt hJt => ?_) (fun Jt (_, _, sw, ()) m3 hinv3 ih3 => ?_)
  · sym => fsteps; tactic => exact ⟨bW, rW, hbLen, hrL, hm2⟩
  · rcases hinv3 with ⟨hswLe, bS, rS, hbSL, hrSL, hm3⟩
    sym =>
      fsteps_nogrp
      · -- Body of outer sweep: inner `j < p` loop
        ftactic =>
          have hswLt : sw.toNat < 24 := by
            have : sw.toNat < (24 : BitVec 32).toNat := by assumption
            exact this
          refine wp_loop_inv (ts := [i64, i64])
            (fun (j, _, ()) m4 =>
              j.toNat ≤ P.p ∧
              ∃ (bJ rJ : List (BitVec 64)),
                bJ.length = ps.p.toNat ∧ rJ.length = ps.n.toNat ∧ PFull bJ rJ m4)
            (fun (j, _, ()) _ => P.p - j.toNat)
            (fun Jt hJt => ?_) (fun Jt (j, _, ()) m4 hinv4 ih4 => ?_)
          · sym =>
              fsteps
              tactic =>
                refine ⟨Nat.zero_le _, bS, rS, hbSL, hrSL, ?_⟩
                dsimp only [Rro] at hm3; dsimp only [PFull]
                exact sep_cast hm3 (by ac_rfl)
          · rcases hinv4 with ⟨hjLe4, bJ, rJ, hbJL, hrJL, hm4⟩
            dsimp only [PFull] at hm4
            sym =>
              fsteps_nogrp
              · -- `j < p`: step into `if (st != L0_VSOLV_FIXED0)` join block `J`
                fstep
                ftactic =>
                  have hjLt4 : j.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat j
                    (by unfold l0VsolvMaxP at hPpMax; omega)
                  have hJloop : ∀ (iVal : BitVec 64)
                      (bU rU : List (BitVec 64)) (mU : Mem 64),
                      bU.length = ps.p.toNat → rU.length = ps.n.toNat →
                      PFull bU rU mU → J (iVal, ()) mU := by
                    intro iVal bU rU mU hbU hrU hmU
                    apply hJ (iVal, ()) mU
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; omega
                      · tactic => exact ⟨by rw [hj1]; omega, bU, rU, hbU, hrU, hmU⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- `st != L0_VSOLV_FIXED0`
                      ftactic =>
                        let colWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
                        have hcolLen : colWs.length = ps.n.toNat := by
                          rw [hPn]; exact col_take_len_ps hXLen hjLt4
                        have hXsplit := array64_col_split_eq (pX := ps.pX)
                          hXLen hjLt4 hPn hPnMax hPpMax
                        let xDrop := (pb.xWs.drop (j.toNat * P.n)).drop P.n
                        let PCol : List (BitVec 64) → List (BitVec 64) → Mem 64 → Prop :=
                          fun bU rU =>
                            array64 (ps.pX + j * ps.n * 8#64) colWs ⋆
                            array64 rPtr rU ⋆
                            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                              array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
                              array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                              array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                              array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                              array64 betaPtr bU ⋆ array64 thetaPtr thetaWs ⋆
                              ((array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
                                array64 (ps.pX + j * ps.n * 8#64 + BitVec.ofNat 64 (8 * P.n))
                                  xDrop) ⋆ Rng))
                        have hm4Col : PCol bJ rJ m4 := by
                          dsimp only [PCol, colWs, xDrop]
                          rw [hXsplit] at hm4
                          exact sep_cast hm4 (by ac_rfl)
                        have hUncol : ∀ (iVal : BitVec 64)
                            (bU rU : List (BitVec 64)) (mU : Mem 64),
                            PCol bU rU mU →
                            bU.length = ps.p.toNat → rU.length = ps.n.toNat →
                            J (iVal, ()) mU := by
                          intro iVal bU rU mU hmU hbU hrU
                          refine hJloop iVal bU rU mU hbU hrU ?_
                          dsimp only [PCol, colWs, xDrop] at hmU; dsimp only [PFull]
                          rw [hXsplit]; exact sep_cast hmU (by ac_rfl)
                        dsimp only [PCol] at hm4Col
                        clear hm4
                        -- Inner dot loop: `(i, x2, xr)` = `[i64, f64, f64]`
                        refine wp_loop_inv_same (ts := [i64, f64, f64])
                          (fun (i, _, _, ()) => i.toNat ≤ P.n)
                          (fun (i, _, _, ()) => P.n - i.toNat)
                          (fun Jt hJt => ?_)
                          (fun Jt (i, x2, xr, ()) hiLe5 ih5 => ?_)
                        · sym => fsteps; tactic => exact Nat.zero_le _
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hiLt : i.toNat < P.n := by omega
                                have hi1 := bv64_add1_toNat i
                                  (by unfold bwenMaxDim at hPnMax; omega)
                                rw [hi1]; omega
                            · tactic =>
                                have hiLt : i.toNat < P.n := by omega
                                have hi1 := bv64_add1_toNat i
                                  (by unfold bwenMaxDim at hPnMax; omega)
                                rw [hi1]; omega
                            · -- Exit inner dot loop
                              fsteps_nogrp
                              fstep
                              ftactic =>
                                have hJcurv : ∀ iVal bU rU mU,
                                    PCol bU rU mU →
                                    bU.length = ps.p.toNat →
                                    rU.length = ps.n.toNat →
                                    J (iVal, ()) mU := by
                                  intro iVal bU rU mU hmU hbU hrU
                                  apply hJ (iVal, ()) mU
                                  sym =>
                                    fsteps_nogrp
                                    tactic => exact hUncol iVal bU rU mU hmU hbU hrU
                                clear hJ
                                sym =>
                                  fsteps_nogrp
                                  · -- `curv` finite & `> 0`: join block for `xunc`
                                    fstep
                                    ftactic =>
                                      have hJxunc : ∀ xunc : BitVec 64,
                                          J (xunc, ()) m4 := by
                                        intro xunc
                                        apply hJ (xunc, ()) m4
                                        sym =>
                                          fsteps_nogrp
                                          fstep
                                          ftactic =>
                                            -- Join block for `z1` after `if (z1 < lo)`
                                            have hJlo : ∀ z0 : BitVec 64,
                                                J (z0, ()) m4 := by
                                              intro z0
                                              apply hJ (z0, ()) m4
                                              sym =>
                                                fsteps_nogrp
                                                fstep
                                                ftactic =>
                                                  -- Join block for `z1` after `if (z1 > hi)`
                                                  have hJz1 : ∀ z1 : BitVec 64,
                                                      J (z1, ()) m4 := by
                                                    intro z1
                                                    apply hJ (z1, ()) m4
                                                    sym =>
                                                      fsteps_nogrp
                                                      fstep
                                                      ftactic =>
                                                        -- Join block for `bnew`
                                                        have hJbnew : ∀ bnew : BitVec 64,
                                                            J (bnew, ()) m4 := by
                                                          intro bnew
                                                          apply hJ (bnew, ()) m4
                                                          sym =>
                                                            fstep
                                                            ftactic =>
                                                              have hJupd : ∀ iVal bU rU mU,
                                                                  bU.length = ps.p.toNat →
                                                                  rU.length = ps.n.toNat →
                                                                  PCol bU rU mU →
                                                                  J (iVal, ()) mU := by
                                                                intro iVal bU rU mU hbU hrU hmU
                                                                apply hJ (iVal, ()) mU
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  tactic =>
                                                                    exact hJcurv iVal bU rU mU
                                                                      hmU hbU hrU
                                                              clear hJ
                                                              sym =>
                                                                fsteps_nogrp
                                                                · -- `bnew` finite & `!= bold`
                                                                  ftactic =>
                                                                    refine wp_loop_inv (ts := [i64])
                                                                      (fun (iR, ()) mR =>
                                                                        iR.toNat ≤ P.n ∧
                                                                        ∃ rU : List (BitVec 64),
                                                                          rU.length = ps.n.toNat ∧
                                                                          PCol (bJ.set j.toNat bnew)
                                                                            rU mR)
                                                                      (fun (iR, ()) _ =>
                                                                        P.n - iR.toNat)
                                                                      (fun JtR hJtR => ?_)
                                                                      (fun JtR (iR, ()) mR hinvR
                                                                        ihR => ?_)
                                                                    · sym =>
                                                                        fsteps
                                                                        tactic =>
                                                                          exact ⟨Nat.zero_le _, rJ,
                                                                            hrJL,
                                                                            by dsimp only [PCol]
                                                                               framecalc⟩
                                                                    · rcases hinvR with
                                                                        ⟨hiRL, rU, hrUL, hmR⟩
                                                                      dsimp only [PCol] at hmR
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · tactic =>
                                                                            have hiLt :
                                                                                iR.toNat < P.n :=
                                                                              by omega
                                                                            have hi1 :=
                                                                              bv64_add1_toNat iR
                                                                                (by unfold
                                                                                      bwenMaxDim
                                                                                      at hPnMax
                                                                                    omega)
                                                                            rw [hi1]; omega
                                                                        · tactic =>
                                                                            have hiLt :
                                                                                iR.toNat < P.n :=
                                                                              by omega
                                                                            have hi1 :=
                                                                              bv64_add1_toNat iR
                                                                                (by unfold
                                                                                      bwenMaxDim
                                                                                      at hPnMax
                                                                                    omega)
                                                                            rename_i pkR _ hpkR pkB
                                                                              hpkB _ hm'
                                                                            rw [hpkB] at hm'
                                                                            exact ⟨by rw [hi1]
                                                                                      omega,
                                                                              pkR, by omega,
                                                                              by dsimp only [PCol]
                                                                                 exact sep_cast hm'
                                                                                   (by ac_rfl)⟩
                                                                        · tactic =>
                                                                            exact hJupd _
                                                                              (bJ.set j.toNat bnew)
                                                                              rU mR
                                                                              (by simp [hbJL])
                                                                              hrUL hmR
                                                                · tactic =>
                                                                    exact hJupd _ bJ rJ m4 hbJL hrJL
                                                                      hm4Col
                                                                · tactic =>
                                                                    exact hJupd _ bJ rJ m4 hbJL hrJL
                                                                      hm4Col
                                                        clear hJ
                                                        sym =>
                                                          fsteps_nogrp
                                                          fstep
                                                          ftactic =>
                                                            have hJpen : ∀ pen1 : BitVec 64,
                                                                J (pen1, ()) m4 := by
                                                              intro pen1
                                                              apply hJ (pen1, ()) m4
                                                              sym =>
                                                                fsteps_nogrp
                                                                fstep
                                                                ftactic =>
                                                                  have hJo : ∀ v : BitVec 64,
                                                                      J (v, ()) m4 := by
                                                                    intro v
                                                                    apply hJ (v, ()) m4
                                                                    sym => fsteps_nogrp
                                                                  clear hJ
                                                                  sym => fsteps_nogrp
                                                            clear hJ
                                                            sym => fsteps_nogrp
                                                  clear hJ hJcurv hUncol hXsplit hHeapEq
                                                  sym => fsteps_nogrp
                                            clear hJ hJcurv hUncol hXsplit hHeapEq
                                            sym => fsteps_nogrp
                                      clear hJ hJcurv hUncol hXsplit hHeapEq
                                      sym =>
                                        fsteps_nogrp
                                        fstep
                                        ftactic =>
                                          have hJx2 : ∀ v : BitVec 64, J (v, ()) m4 := by
                                            intro v
                                            apply hJ (v, ()) m4
                                            sym => fsteps_nogrp
                                          clear hJ
                                          sym => fsteps_nogrp
                                  · tactic => exact hJcurv _ bJ rJ m4 hm4Col hbJL hrJL
                                  · tactic => exact hJcurv _ bJ rJ m4 hm4Col hbJL hrJL
                    · -- `st == L0_VSOLV_FIXED0` -> skip
                      tactic => exact hJloop _ bJ rJ m4 hbJL hrJL hm4
              · -- Exit inner `j < p` loop -> measure decrease `24 - (sw + 1) < 24 - sw`
                tactic =>
                  have hsw1 : (sw + (1 : BitVec 32)).toNat = sw.toNat + 1 :=
                    by bv_omega
                  rw [hsw1]; omega
              · -- Exit inner `j < p` loop -> outer sweep invariant
                tactic =>
                  have hsw1 : (sw + (1 : BitVec 32)).toNat = sw.toNat + 1 :=
                    by bv_omega
                  refine ⟨by rw [hsw1]; omega, bJ, rJ, hbJL, hrJL, ?_⟩
                  dsimp only [Rro]
                  exact sep_cast hm4 (by ac_rfl)
      · -- Exit outer `sw < 24u` loop -> Loop 4: copy `theta_cand = r_cand`
        ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (i, ()) m5 =>
              i.toNat ≤ P.n ∧ ∃ tW : List (BitVec 64), tW.length = ps.n.toNat ∧
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                    ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                  array64 betaPtr bS ⋆ array64 thetaPtr tW ⋆
                  array64 rPtr rS ⋆ Rro) m5)
            (fun (i, ()) _ => P.n - i.toNat)
            (fun Jt hJt => ?_) (fun Jt (i, ()) m5 hinv5 ih5 => ?_)
          · sym => fsteps; tactic => exact ⟨Nat.zero_le _, thetaWs, hthetaLenPs, hm3⟩
          · rcases hinv5 with ⟨hiLe5, tW, htWL, hm5⟩
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hiLt : i.toNat < P.n := by omega
                  have hi1 := bv64_add1_toNat i
                    (by unfold bwenMaxDim at hPnMax; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < P.n := by omega
                  have hi1 := bv64_add1_toNat i
                    (by unfold bwenMaxDim at hPnMax; omega)
                  exact ⟨by rw [hi1]; omega,
                    tW.set i.toNat (rS[i.toNat]'(by omega)),
                    by rw [List.length_set]; exact htWL, by framecalc⟩
              · tactic =>
                  exact hQ bS tW rS m5 (by omega) (by omega) (by omega)
                    ((hHeapEq bS tW rS m5).mpr hm5)


set_option maxHeartbeats 800000 in
public theorem bwen_l0_vsolv_node_propose_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0VsolvNodeProposeSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_node_propose_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, betaPtr, thetaPtr, rPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaWs, thetaWs, rWs, assignBs, R, hm, hVal, hL0Val,
      hlamLen, hassLen, hassLt, hbetaLen, hthetaLen, hrLen, hQ⟩
  unfold Func.wp bwen_l0_vsolv_node_propose_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = ps.n.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hLpLen : pb.lpWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hLnLen : pb.lnWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hRhoLen : pb.rhoWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hLoLen : pb.loWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hHiLen : pb.hiWs.length = ps.p.toNat := by
    have := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hlamLenPs : lam0Ws.length = ps.p.toNat := by omega
  have hbetaLenPs : betaWs.length = ps.p.toNat := by omega
  have hthetaLenPs : thetaWs.length = ps.n.toNat := by omega
  have hrLenPs : rWs.length = ps.n.toNat := by omega
  clear hbetaLen hthetaLen hrLen
  let Rng : Mem 64 → Prop :=
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R
  let Rro : Mem 64 → Prop :=
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆ Rng
  have hHeapEq : ∀ (bW tW rW : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr bW ⋆ array64 thetaPtr tW ⋆ array64 rPtr rW ⋆ R) m0 ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 betaPtr bW ⋆ array64 thetaPtr tW ⋆ array64 rPtr rW ⋆ Rro) m0 := by
    intro bW tW rW m0
    unfold ProbMem BwenProbMem BwenProbStruct.toWords
    dsimp only [Rro, Rng]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  have hm0 := (hHeapEq betaWs thetaWs rWs mem).mp hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: zero `beta_cand[0..p)`
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) m1 =>
          j.toNat ≤ P.p ∧ ∃ bW : List (BitVec 64), bW.length = ps.p.toNat ∧
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 betaPtr bW ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rWs ⋆ Rro) m1)
        (fun (j, ()) _ => P.p - j.toNat)
        (fun Jt hJt => ?_) (fun Jt (j, ()) m1 hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, betaWs, hbetaLenPs, hm0⟩
      · rcases hinv1 with ⟨hjLe, bW, hbLen, hm1⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
              rw [hj1]; omega
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
              exact ⟨by rw [hj1]; omega, bW.set j.toNat 0#64,
                by rw [List.length_set]; exact hbLen, by framecalc⟩
          · ftactic =>
              -- Loop 2: copy `r_cand[0..n) = y[0..n)`
              refine wp_loop_inv (ts := [i64])
                (fun (i, ()) m2 =>
                  i.toNat ≤ P.n ∧ ∃ rW : List (BitVec 64), rW.length = ps.n.toNat ∧
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                      array64 betaPtr bW ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rW ⋆ Rro) m2)
                (fun (i, ()) _ => P.n - i.toNat)
                (fun Jt hJt => ?_) (fun Jt (i, ()) m2 hinv2 ih2 => ?_)
              · sym => fsteps; tactic => exact ⟨Nat.zero_le _, rWs, hrLenPs, hm1⟩
              · rcases hinv2 with ⟨hiLe, rW, hrL, hm2⟩
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      rw [hi1]; omega
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      exact ⟨by rw [hi1]; omega, rW.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                        by rw [List.length_set]; exact hrL, by framecalc⟩
                  · ftactic =>
                      have hassP : P.p ≤ assignBs.length := by omega
                      fsplit_wp (prop_cd_wp hVal hL0Val rfl rfl hlamLen hassP hbLen
                        hthetaLenPs hrL ((hHeapEq bW thetaWs rW m2).mpr hm2) hQ)

#assert_std3 bwen_l0_vsolv_node_propose_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodePropose
