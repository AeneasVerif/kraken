/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalComp`: Completeness WP Proof for `bwen_primal_upper` (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 3. Structural Sub-ASTs (`c0_subexpr!`) & Sliced Tier-1 Completeness WP Proofs -/

private structure BoxP (P : Prop) : Prop where
  unbox : P

private c0_subexpr! puResSub from bwen_primal_upper_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puFitSub from puResSub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puRegSub from puFitSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puGrpInnerSub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! puColTier1Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier3Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega

private theorem lane_splatV8 (x : BitVec 64) (l : Fin 8) :
    lane 3 ((((x, x), (x, x)), ((x, x), (x, x))) : Val (Ty.vec 3 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl | _ + 8, hl => omega

private def PuMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) m

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
private theorem pu_col_tier1_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (_hPnLt64 : P.n < 2 ^ 64) (hn256 : 256 ≤ P.n)
    (hjLt3 : j < P.p) (hnnzM : nnz + 1 ≤ bwenMaxDim) (hxjWsL : xjWs.length = P.n)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64IsFinite (xjWs[idx]'(by omega)) = true ∧
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hbF : f64IsFinite bj = true) (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j, hjLt3⟩).abs ≤ M_X)
    (hbBd : (β ⟨j, hjLt3⟩).abs ≤ M_β)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier1Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier1Sub
  have hn16Eq : (n.toNat &&& 18446744073709551600) = P.n - P.n % 16 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8Eq : (n.toNat &&& 18446744073709551608) = P.n - P.n % 8 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n16 := P.n - P.n % 16; let n8 := P.n - P.n % 8
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_mu (ts := [i64])
        (fun (k, ()) m3a => k.toNat ≤ n16 ∧ k.toNat % 16 = 0 ∧
          ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
        (fun (k, ()) => n16 - k.toNat)
        (fun J3a hJ3a => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
        (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
      clear hmIn0
      rcases hinv3a with ⟨hkLe, hkMod16, rW, aW, hCol, hm3a⟩
      have hrWL : rW.length = P.n := hCol.1; have haWL : aW.length = P.n := hCol.2.1
      have hkMul : k.toNat = 16 * (k.toNat / 16) := by omega
      have hn16Mul : (n.toNat &&& 18446744073709551600) = 16 * (P.n / 16) := by omega
      have hn16Bound : 16 * (P.n / 16) ≤ P.n := by omega
      sym =>
        fsteps_nogrp
        · tactic =>
            have hkLt : k.toNat < n16 := by omega
            have hk16 : (k + (16 : BitVec 64)).toNat = k.toNat + 16 :=
              bv64_add_toNat k 16 (by change k.toNat + 16 < 2 ^ 64; omega)
            rw [hk16]; omega
        · tactic =>
            rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ _ a0 ha0 _ pa0 hpa0 _ _
              p1 hp1 r1 hr1 _ pr1 hpr1 _ a1 ha1 _ pa1 hpa1 _ hmFin
            have hkLt : k.toNat < n16 := by omega
            have hk16 : (k + (16 : BitVec 64)).toNat = k.toNat + 16 :=
              bv64_add_toNat k 16 (by change k.toNat + 16 < 2 ^ 64; omega)
            have hS0 := primalResColComp_stepVec (d := 3) hjLt3 (by omega) hnnzM hxjWsL
              hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd hCol hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj)
              hp0 hr0 ha0
            rw [← hpr0, ← hpa0] at hS0; rw [← hpr0] at hr1; rw [← hpa0] at ha1
            have hS1 := primalResColComp_stepVec (d := 3) hjLt3 (by omega) hnnzM hxjWsL
              hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd hS0 hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj)
              hp1 hr1 ha1
            rw [← hpr1, ← hpa1] at hS1
            exact ⟨by omega, by omega, pr1, pa1,
              (show (k + 16#64).toNat = k.toNat + 8 + 8 by omega) ▸ hS1, sep_cast hmFin (by ac_rfl)⟩
        · ftactic =>
            refine wp_loop_inv_mu (ts := [i64])
              (fun (k, ()) m3b => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
                ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
                  (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
              (fun (k, ()) => n8 - k.toNat)
              (fun J3b hJ3b => by sym => fsteps; tactic => exact ⟨by omega, by omega, rW, aW, hCol, hm3a⟩)
              (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
            clear hm3a
            rcases hinv3b with ⟨hkLe2, hkMod8, rW2, aW2, hCol2, hm3b⟩
            have hrW2L : rW2.length = P.n := hCol2.1; have haW2L : aW2.length = P.n := hCol2.2.1
            have hkMul2 : k.toNat = 8 * (k.toNat / 8) := by omega
            have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (P.n / 8) := by omega
            have hn8Bound : 8 * (P.n / 8) ≤ P.n := by omega
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hkLt : k.toNat < n8 := by omega
                  have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
              bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                  rw [hk8]; omega
              · tactic =>
                  rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ a0 ha0 _ pa0 hpa0 _ hmFin
                  have hkLt : k.toNat < n8 := by omega
                  have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
              bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                  have hS0 := primalResColComp_stepVec (d := 3) hjLt3 (by omega) hnnzM hxjWsL
                    hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd hCol2 hxjGet hbF hgbj hxBd hbBd
                    (lane_splatV8 bj) hp0 hr0 ha0
                  rw [← hpr0, ← hpa0] at hS0
                  exact ⟨by omega, by omega, pr0, pa0, hk8.symm ▸ hS0, sep_cast hmFin (by ac_rfl)⟩
              · tactic => exact hJtail k rW2 aW2 m3b (by omega) hCol2 hm3b

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
private theorem pu_col_tier2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (_hPnLt64 : P.n < 2 ^ 64) (hn128 : 128 ≤ P.n)
    (hjLt3 : j < P.p) (hnnzM : nnz + 1 ≤ bwenMaxDim) (hxjWsL : xjWs.length = P.n)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64IsFinite (xjWs[idx]'(by omega)) = true ∧
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hbF : f64IsFinite bj = true) (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j, hjLt3⟩).abs ≤ M_X)
    (hbBd : (β ⟨j, hjLt3⟩).abs ≤ M_β)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier2Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier2Sub
  have hn8Eq : (n.toNat &&& 18446744073709551608) = P.n - P.n % 8 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4Eq : (n.toNat &&& 18446744073709551612) = P.n - P.n % 4 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n8 := P.n - P.n % 8; let n4 := P.n - P.n % 4
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_mu (ts := [i64])
        (fun (k, ()) m3a => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
          ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
        (fun (k, ()) => n8 - k.toNat)
        (fun J3a hJ3a => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
        (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
      clear hmIn0
      rcases hinv3a with ⟨hkLe, hkMod8, rW, aW, hCol, hm3a⟩
      have hrWL : rW.length = P.n := hCol.1; have haWL : aW.length = P.n := hCol.2.1
      have hkMul : k.toNat = 8 * (k.toNat / 8) := by omega
      have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (P.n / 8) := by omega
      have hn8Bound : 8 * (P.n / 8) ≤ P.n := by omega
      sym =>
        fsteps_nogrp
        · tactic =>
            have hkLt : k.toNat < n8 := by omega
            have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
              bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
            rw [hk8]; omega
        · tactic =>
            rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ _ a0 ha0 _ pa0 hpa0 _ _
              p1 hp1 r1 hr1 _ pr1 hpr1 _ a1 ha1 _ pa1 hpa1 _ hmFin
            have hkLt : k.toNat < n8 := by omega
            have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
              bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
            have hS0 := primalResColComp_stepVec (d := 2) hjLt3 (by omega) hnnzM hxjWsL
              hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd hCol hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj)
              hp0 hr0 ha0
            rw [← hpr0, ← hpa0] at hS0; rw [← hpr0] at hr1; rw [← hpa0] at ha1
            have hS1 := primalResColComp_stepVec (d := 2) hjLt3 (by omega) hnnzM hxjWsL
              hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd hS0 hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj)
              hp1 hr1 ha1
            rw [← hpr1, ← hpa1] at hS1
            exact ⟨by omega, by omega, pr1, pa1,
              (show (k + 8#64).toNat = k.toNat + 4 + 4 by omega) ▸ hS1, sep_cast hmFin (by ac_rfl)⟩
        · ftactic =>
            refine wp_loop_inv_mu (ts := [i64])
              (fun (k, ()) m3b => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
                ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
                  (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
              (fun (k, ()) => n4 - k.toNat)
              (fun J3b hJ3b => by sym => fsteps; tactic => exact ⟨by omega, by omega, rW, aW, hCol, hm3a⟩)
              (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
            clear hm3a
            rcases hinv3b with ⟨hkLe2, hkMod4, rW2, aW2, hCol2, hm3b⟩
            have hrW2L : rW2.length = P.n := hCol2.1; have haW2L : aW2.length = P.n := hCol2.2.1
            have hkMul2 : k.toNat = 4 * (k.toNat / 4) := by omega
            have hn4Mul : (n.toNat &&& 18446744073709551612) = 4 * (P.n / 4) := by omega
            have hn4Bound : 4 * (P.n / 4) ≤ P.n := by omega
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hkLt : k.toNat < n4 := by omega
                  have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
              bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                  rw [hk4]; omega
              · tactic =>
                  rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ a0 ha0 _ pa0 hpa0 _ hmFin
                  have hkLt : k.toNat < n4 := by omega
                  have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
              bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                  have hS0 := primalResColComp_stepVec (d := 2) hjLt3 (by omega) hnnzM hxjWsL
                    hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd hCol2 hxjGet hbF hgbj hxBd hbBd
                    (lane_splatV4 bj) hp0 hr0 ha0
                  rw [← hpr0, ← hpa0] at hS0
                  exact ⟨by omega, by omega, pr0, pa0, hk4.symm ▸ hS0, sep_cast hmFin (by ac_rfl)⟩
              · tactic => exact hJtail k rW2 aW2 m3b (by omega) hCol2 hm3b

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
private theorem pu_col_tier3_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hnnzM : nnz + 1 ≤ bwenMaxDim) (hxjWsL : xjWs.length = P.n)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64IsFinite (xjWs[idx]'(by omega)) = true ∧
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hbF : f64IsFinite bj = true) (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j, hjLt3⟩).abs ≤ M_X)
    (hbBd : (β ⟨j, hjLt3⟩).abs ≤ M_β)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier3Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier3Sub
  have hn4Eq : (n.toNat &&& 18446744073709551612) = P.n - P.n % 4 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n4 := P.n - P.n % 4
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_mu (ts := [i64])
        (fun (k, ()) m3a => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
          ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
        (fun (k, ()) => n4 - k.toNat)
        (fun J3a hJ3a => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
        (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
      clear hmIn0
      rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hCol, hm3a⟩
      have hrWL : rW.length = P.n := hCol.1; have haWL : aW.length = P.n := hCol.2.1
      sym =>
        fsteps_nogrp
        · tactic =>
            have hkLt : k.toNat < n4 := by omega
            exact (bv64_measure_sub4 hkLt hkMod4 hPnLt64).2.2.1
        · tactic =>
            rename_i p0 hp0 p1 hp1 p2 hp2 p3 hp3
              r0 hr0 _ pr0 hpr0 _ _ r1 hr1 _ pr1 hpr1 _ _
              r2 hr2 _ pr2 hpr2 _ _ r3 hr3 _ pr3 hpr3 _ _
              a0 ha0 _ pa0 hpa0 _ _ a1 ha1 _ pa1 hpa1 _ _
              a2 ha2 _ pa2 hpa2 _ _ ha3 _ pa3 hpa3 _ hmFin
            have hkLt : k.toNat < n4 := by omega
            obtain ⟨hk4, hk3, _, hk4Le, hk4Mod⟩ := bv64_measure_sub4 hkLt hkMod4 hPnLt64
            have h0 := hxjGet k.toNat (by omega); have h1 := hxjGet (k.toNat + 1) (by omega)
            have h2 := hxjGet (k.toNat + 2) (by omega); have h3 := hxjGet (k.toNat + 3) hk3
            have hStep4 := primalResColComp_step4_pk hjLt3 hk3 hnnzM hMy0 hMX0 hMβ0
              hMyBd hMXBd hMβBd hCol h0.1 h1.1 h2.1 h3.1 hbF h0.2 h1.2 h2.2 h3.2 hgbj hxBd hbBd
              hp0 hp1 hp2 hp3 hpr0 hpr1 hpr2 hpr3 hpa0 hpa1 hpa2 hpa3 hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
            exact ⟨hk4Le, hk4Mod, pr3, pa3, hk4.symm ▸ hStep4, sep_cast hmFin (by ac_rfl)⟩
        · tactic => exact hJtail k rW aW m3a (by omega) hCol hm3a

private theorem regime_res_abs_le {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (i : Fin n) : (B.res β i).abs ≤ R.M_r := by
  unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
  have h1 := rat_abs_add_le (B.y i) (-(finSum fun j : Fin p => B.X i j * β j))
  rw [rat_abs_neg, show B.y i + -(finSum fun j : Fin p => B.X i j * β j) =
    B.y i - finSum fun j : Fin p => B.X i j * β j by grind] at h1
  have h2 : (finSum fun j : Fin p => B.X i j * β j).abs ≤ (p : Rat) * R.M_X * R.M_β := by
    have ha := finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j)
    unfold l1Norm at ha
    have hb : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ finSum (fun _ : Fin p => R.M_X * R.M_β) := by
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      have hβj : (β j).abs ≤ R.M_β := by
        have ⟨hl, hh⟩ := hBox j; have ⟨hlB, hhB⟩ := R.hbox j
        rw [rat_abs_le_iff] at hlB hhB ⊢; grind
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβj
    rw [finSum_const] at hb
    have hmul : (p : Rat) * (R.M_X * R.M_β) = (p : Rat) * R.M_X * R.M_β := by grind
    grind
  have := R.hy i; grind

private theorem regime_pen_coord_bd {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (c : Fin p) :
    0 ≤ B.penCoord c (β c) ∧ B.penCoord c (β c) ≤ R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β := by
  have h1 := R.hlam c; have h2 := R.hlamNN c; have h3 := R.hrhoHi c; have h4 := B.hrho c
  have h5 : (β c).abs ≤ R.M_β := by
    have ⟨hl, hh⟩ := hBox c; have ⟨hlB, hhB⟩ := R.hbox c; rw [rat_abs_le_iff] at hlB hhB ⊢; grind
  have hpos : 0 ≤ ratPosPart (β c) ∧ ratPosPart (β c) ≤ R.M_β := by
    unfold ratPosPart; rw [rat_abs_le_iff] at h5; split <;> grind
  have hneg : 0 ≤ ratNegPart (β c) ∧ ratNegPart (β c) ≤ R.M_β := by
    unfold ratNegPart; rw [rat_abs_le_iff] at h5; split <;> grind
  have hlpB : B.lamPos c * ratPosPart (β c) ≤ R.M_lam * R.M_β :=
    rat_mul_le_mul h2.1 hpos.1 h1.1 hpos.2
  have hlnB : B.lamNeg c * ratNegPart (β c) ≤ R.M_lam * R.M_β :=
    rat_mul_le_mul h2.2 hneg.1 h1.2 hneg.2
  have hl1 : B.lamPos c * ratPosPart (β c) + B.lamNeg c * ratNegPart (β c) ≤ R.M_lam * R.M_β := by
    unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
    by_cases h0 : 0 ≤ β c
    · by_cases h0' : β c ≤ 0
      · have hz : β c = 0 := by grind
        rw [hz]; simp only [Rat.le_refl, ↓reduceIte]; have := Rat.mul_nonneg R.hMlam R.hMβ; grind
      · simp only [h0, h0', ↓reduceIte] at hlpB ⊢; grind
    · have h0' : β c ≤ 0 := by grind
      simp only [h0, h0', ↓reduceIte] at hlnB ⊢; grind
  have hb2 : ratSq (β c) ≤ ratSq R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact h5)
  have hrB : (B.rho c / 2) * ratSq (β c) ≤ R.M_ρ * ratSq R.M_β := by
    have hm := rat_mul_le_mul h4 (ratSq_nonneg _) h3 hb2
    have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind
  have hnn1 := Rat.mul_nonneg h2.1 hpos.1; have hnn2 := Rat.mul_nonneg h2.2 hneg.1
  have hnn3 := Rat.mul_nonneg (rat_div_nonneg h4 (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β c))
  unfold BwenProblem.penCoord; exact ⟨by grind, by grind⟩

private theorem decodeLoBound_eq_some_some {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases Option.some.inj h
    · cases h

private theorem decodeHiBound_eq_some_some {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases Option.some.inj h
    · cases h

set_option maxHeartbeats 500000 in
private theorem pu_grp_inner_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hg0Eq : g0 = 0#64) (hg1Eq : g1.toNat = P.p) (hg0 : g = 0#64)
    (hreg0 : reg_hi = 0#64)
    (hJ5 : ∀ (j5 : BitVec 64) (regF : BitVec 64),
      f64IsFinite regF = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat regF →
      f64ValRat regF ≤ finSum (fun c => B.penCoord c (β c)) +
        (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) →
      J5 (j5, regF, 1#64, ()) m3) :
    wp Γ Q X (puGrpInnerSub probPtr betaPtr (J5, ()) reg_hi g g0 g1 0#32 0#64) m3 := by
  unfold puGrpInnerSub
  subst hg0Eq hg0 hreg0
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, _, _, _, _, _, hC, _, _⟩
  have hp1 := P.hp.1; have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hMreg625 := regime_M_reg_le_625 Reg
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ Reg.M_β := fun c => by
    have ⟨hloC, hhiC⟩ := hBoxFeas c; have ⟨hlB, hhB⟩ := Reg.hbox c
    rw [rat_abs_le_iff] at hlB hhB ⊢; grind
  have hPenBd : ∀ c : Fin P.p, 0 ≤ B.penCoord c (β c) ∧
      B.penCoord c (β c) ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β :=
    fun c => regime_pen_coord_bd Reg hBoxFeas c
  have h1leP : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hLBleReg : Reg.M_lam * Reg.M_β ≤ Reg.M_reg := by
    have h1 := Rat.mul_nonneg Reg.hMlam Reg.hMβ; have h2 := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β)
    have hm := Rat.mul_le_mul_of_nonneg_right h1leP (by grind : 0 ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β)
    unfold BwenBoxRegime.M_reg; grind
  have hRBleReg : Reg.M_ρ * ratSq Reg.M_β ≤ Reg.M_reg := by
    have h1 := Rat.mul_nonneg Reg.hMlam Reg.hMβ; have h2 := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β)
    have hm := Rat.mul_le_mul_of_nonneg_right h1leP (by grind : 0 ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β)
    unfold BwenBoxRegime.M_reg; grind
  dsimp only [PuMem] at hm4
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, _, _, ()) => j5a.toNat ≤ P.p ∧ f64IsFinite regC = true ∧
      rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤ f64ValRat regC ∧
      f64ValRat regC ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
        (j5a.toNat : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64))
    (fun (j5a, _, _, _, ()) => P.p - j5a.toNat)
    (fun J5a hJ5a => ?_) (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
  · sym =>
      fsteps
      tactic =>
        refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_, ?_⟩
        · change rangeSum 0 0 (fun c => B.penCoord c (β c)) ≤ f64ValRat 0#64
          rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
        · change f64ValRat 0#64 ≤ rangeSum 0 0 (fun c => B.penCoord c (β c)) +
            ((0 : Nat) : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)
          rw [rangeSum_empty, f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  rcases hinv5a with ⟨hjLe, hregF, hregLo, hregUb⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j5a.toNat < P.p := by omega
        let cF : Fin P.p := ⟨j5a.toNat, hjLt⟩
        have hgb : betaWs[j5a.toNat]'(by omega) = betaWs.getD j5a.toNat 0#64 :=
          getElem_eq_getD betaWs 0#64 (by omega) rfl
        have hbjF : f64IsFinite (betaWs[j5a.toNat]'(by omega)) = true := hgb.symm ▸ hBetaFin cF
        have hbjV : f64ValRat (betaWs[j5a.toNat]'(by omega)) = β cF := by rw [hgb]
        have hCj := hC cF
        have hPrevNN : 0 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) :=
          rangeSum_nonneg fun c _ _ => (hPenBd c).1
        have hPrevBd : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
          have h1 : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤
              finSum (fun _ : Fin P.p => Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β) := by
            unfold rangeSum; refine finSum_le fun c => ?_; split
            · exact (hPenBd c).2
            · have := Rat.mul_nonneg Reg.hMlam Reg.hMβ
              have := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β); grind
          rwa [finSum_const] at h1
        let P_reg1 (reg1 : BitVec 64) : Prop :=
          f64IsFinite reg1 = true ∧
          rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
            (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) ≤ f64ValRat reg1 ∧
          f64ValRat reg1 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
            (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) +
            (j5a.toNat : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) +
            20 * u64 * Reg.M_reg + 12 * (Reg.M_ρ + 1) * eta64
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
          (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) hreg1 => ?_)
        · refine wp_join0_same_eb (0 < β cF → B.lamPos cF = 0)
            (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hglp := getElem_eq_getD pb.lpWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                  have hlpF : f64IsFinite (pb.lpWs[j5a.toNat]'(by omega)) = true := hglp.symm ▸ hCj.1
                  have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'(by omega)) = B.lamPos cF := hglp.symm ▸ hCj.2.1
                  have hbPos : 0 < β cF := hbjV ▸ (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
                  have hL1 := primalComp_reg_l1_ub (by omega) Reg.hMlam Reg.hMβ Reg.M_reg_nonneg Reg.hMρ
                    Reg.hNoOverflow.2.2.2.1 Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1
                    hLBleReg hMreg625 (hlpV.symm ▸ (Reg.hlamNN cF).1) (hlpV.symm ▸ (Reg.hlam cF).1)
                    (hbjV.symm ▸ Rat.le_of_lt hbPos)
                    (by rw [hbjV]; have := hβBd cF; rw [rat_abs_le_iff] at this; grind)
                    hPrevNN hPrevBd hregLo hregUb
                  refine head_wp_call (vs := (pb.lpWs[j5a.toNat]'(by omega),
                    betaWs[j5a.toNat]'(by omega), ())) rfl
                    (hMulHi (pb.lpWs[j5a.toNat]'(by omega),
                    betaWs[j5a.toNat]'(by omega), ()) m3 _ X ⟨hlpF, hbjF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
                  obtain ⟨hsum950, hAddStep⟩ := hL1.2 prod hpGe hpLe
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (regC, prod, ())) rfl
                        (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950, fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
                      obtain ⟨hLo1, hUb1⟩ := hAddStep reg1 hr1Ge hr1Le
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hr1F, ?_, ?_⟩ <;>
                          · unfold ratPosPart ratNegPart
                            rw [hlpV, hbjV] at hLo1 hUb1
                            simp only [show 0 ≤ β cF by grind, show ¬(β cF ≤ 0) by grind, ↓reduceIte]
                            grind
              · tactic =>
                  intro _
                  have hglp := getElem_eq_getD pb.lpWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                  by_cases h0 : B.lamPos cF = 0
                  · exact h0
                  · exfalso
                    have hpos : 0 < f64ValRat (pb.lpWs[j5a.toNat]'(by omega)) := by
                      rw [hglp]; have hEq : B.lamPos cF = P.lamPos cF := rfl
                      have := (Reg.hlamNN cF).1; have := hCj.2.1; grind
                    have h1 := (fcmpLeaf_gt_zero_iff (hglp.symm ▸ hCj.1)).mpr hpos
                    have hcf : fcmpLeaf .gt .d (pb.lpWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
              · tactic =>
                  intro hgt; exfalso
                  have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt)
                  have hcf : fcmpLeaf .gt .d (betaWs[j5a.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  rw [h1] at hcf; cases hcf
          peel_blocks
          refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
            (fun Jr1' hJr1' => ?_)
            (fun _ (reg1, ()) hreg1' => by peel_blocks; sym => fsteps)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgln := getElem_eq_getD pb.lnWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hlnF : f64IsFinite (pb.lnWs[j5a.toNat]'(by omega)) = true := hgln.symm ▸ hCj.2.2.1
                have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'(by omega)) = B.lamNeg cF :=
                  hgln.symm ▸ hCj.2.2.2.1
                have hbNeg : β cF < 0 := hbjV ▸ (fcmpLeaf_lt_zero_iff hbjF).mp (by assumption)
                have hnbF : f64IsFinite ((betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64) = true := by
                  rwa [f64IsFinite_fneg]
                have hnbV : f64ValRat ((betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64) = -β cF := by
                  rw [f64ValRat_neg, hbjV]
                have hL1 := primalComp_reg_l1_ub (by omega) Reg.hMlam Reg.hMβ Reg.M_reg_nonneg Reg.hMρ
                  Reg.hNoOverflow.2.2.2.1 Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1
                  hLBleReg hMreg625 (hlnV.symm ▸ (Reg.hlamNN cF).2) (hlnV.symm ▸ (Reg.hlam cF).2)
                  (by rw [hnbV]; grind)
                  (by rw [hnbV]; have := hβBd cF; rw [rat_abs_le_iff] at this; grind)
                  hPrevNN hPrevBd hregLo hregUb
                refine head_wp_call (vs := (pb.lnWs[j5a.toNat]'(by omega),
                  (betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64, ())) rfl
                  (hMulHi (pb.lnWs[j5a.toNat]'(by omega),
                  (betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64, ()) m3 _ X ⟨hlnF, hnbF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
                obtain ⟨hsum950, hAddStep⟩ := hL1.2 prod hpGe hpLe
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (regC, prod, ())) rfl
                      (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950, fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
                    obtain ⟨hLo1, hUb1⟩ := hAddStep reg1 hr1Ge hr1Le
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨hr1F, ?_, ?_⟩ <;>
                        · unfold ratPosPart ratNegPart
                          rw [hlnV, hnbV] at hLo1 hUb1
                          simp only [show ¬(0 ≤ β cF) by grind, show β cF ≤ 0 by grind, ↓reduceIte]
                          grind
            · tactic =>
                have hgln := getElem_eq_getD pb.lnWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hLn0 : β cF < 0 → B.lamNeg cF = 0 := fun _ => by
                  by_cases h0 : B.lamNeg cF = 0
                  · exact h0
                  · exfalso
                    have hpos : 0 < f64ValRat (pb.lnWs[j5a.toNat]'(by omega)) := by
                      rw [hgln]; have hEq : B.lamNeg cF = P.lamNeg cF := rfl
                      have := (Reg.hlamNN cF).2; have := hCj.2.2.2.1; grind
                    have h1 := (fcmpLeaf_gt_zero_iff (hgln.symm ▸ hCj.2.2.1)).mpr hpos
                    have hcf : fcmpLeaf .gt .d (pb.lnWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
                have hzero : B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) = 0 := by
                  unfold ratPosPart ratNegPart
                  by_cases hgt : 0 < β cF
                  · simp only [show 0 ≤ β cF by grind, show ¬(β cF ≤ 0) by grind, ↓reduceIte, hLp0 hgt]; grind
                  · by_cases hlt : β cF < 0
                    · simp only [show ¬(0 ≤ β cF) by grind, show β cF ≤ 0 by grind, ↓reduceIte, hLn0 hlt]; grind
                    · have h0 : β cF = 0 := by grind
                      simp [h0]; grind
                have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) Reg.M_reg_nonneg
                have h2 := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ 12 * (Reg.M_ρ + 1))
                  (Rat.le_of_lt eta64_pos)
                exact ⟨hregF, by rw [hzero]; grind, by rw [hzero]; grind⟩
            · tactic =>
                have hLn0 : β cF < 0 → B.lamNeg cF = 0 := fun hlt => by
                  exfalso
                  have h1 := (fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ hlt)
                  have hcf : fcmpLeaf .lt .d (betaWs[j5a.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  rw [h1] at hcf; cases hcf
                have hzero : B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) = 0 := by
                  unfold ratPosPart ratNegPart
                  by_cases hgt : 0 < β cF
                  · simp only [show 0 ≤ β cF by grind, show ¬(β cF ≤ 0) by grind, ↓reduceIte, hLp0 hgt]; grind
                  · by_cases hlt : β cF < 0
                    · simp only [show ¬(0 ≤ β cF) by grind, show β cF ≤ 0 by grind, ↓reduceIte, hLn0 hlt]; grind
                    · have h0 : β cF = 0 := by grind
                      simp [h0]; grind
                have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) Reg.M_reg_nonneg
                have h2 := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ 12 * (Reg.M_ρ + 1))
                  (Rat.le_of_lt eta64_pos)
                exact ⟨hregF, by rw [hzero]; grind, by rw [hzero]; grind⟩
        -- Join B: quadratic ridge `(rho / 2) * b^2`
        peel_blocks
        rcases hreg1 with ⟨hreg1F, hreg1Lo, hreg1Ub⟩
        let P_reg2 (reg2 : BitVec 64) : Prop :=
          f64IsFinite reg2 = true ∧
          rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤ f64ValRat reg2 ∧
          f64ValRat reg2 ≤ rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) +
            ((j5a.toNat + 1 : Nat) : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg2 xs.1)
          (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) hreg2 => ?_)
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have hgrho := getElem_eq_getD pb.rhoWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hrhoF : f64IsFinite (pb.rhoWs[j5a.toNat]'(by omega)) = true :=
                  hgrho.symm ▸ hCj.2.2.2.2.1
                have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'(by omega)) = B.rho cF :=
                  hgrho.symm ▸ hCj.2.2.2.2.2.1
                have hPrev1NN : 0 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
                    (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) := by
                  have h2 := Reg.hlamNN cF
                  have hp : 0 ≤ ratPosPart (β cF) := by unfold ratPosPart; split <;> grind
                  have hn : 0 ≤ ratNegPart (β cF) := by unfold ratNegPart; split <;> grind
                  have := Rat.mul_nonneg h2.1 hp; have := Rat.mul_nonneg h2.2 hn; grind
                have hPrev1Bd : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
                    (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) ≤ Reg.M_reg := by
                  have hstep : rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
                    have h1 : rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤
                        finSum (fun _ : Fin P.p => Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β) := by
                      unfold rangeSum; refine finSum_le fun c => ?_; split
                      · exact (hPenBd c).2
                      · have := Rat.mul_nonneg Reg.hMlam Reg.hMβ
                        have := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β); grind
                    rwa [finSum_const] at h1
                  rw [rangeSum_step (Nat.zero_le _) hjLt] at hstep
                  have hrNN := Rat.mul_nonneg (rat_div_nonneg (B.hrho cF) (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β cF))
                  have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                      B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
                        (B.rho cF / 2) * ratSq (β cF) := rfl
                  rw [hpenDef] at hstep; grind
                have hRho := primalComp_reg_rho_ub (by omega) Reg.hMβ Reg.hMρ Reg.M_reg_nonneg
                  Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1 hRBleReg hMreg625
                  (hrhoV.symm ▸ B.hrho cF) (hrhoV.symm ▸ Reg.hrhoHi cF) (hbjV.symm ▸ hβBd cF)
                  hPrev1NN hPrev1Bd hreg1Lo hreg1Ub
                refine head_wp_call (vs := (betaWs[j5a.toNat]'(by omega),
                  betaWs[j5a.toNat]'(by omega), ())) rfl
                  (hMulHi (betaWs[j5a.toNat]'(by omega),
                  betaWs[j5a.toNat]'(by omega), ()) m3 _ X ⟨hbjF, hbjF, hRho.1, fun b2 hb2F hb2Ge hb2Le => ?_⟩)
                obtain ⟨hrb950, hStepRb⟩ := hRho.2 b2 hb2Ge hb2Le
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (pb.rhoWs[j5a.toNat]'(by omega), b2, ())) rfl
                      (hMulHi (pb.rhoWs[j5a.toNat]'(by omega), b2, ()) m3 _ X ⟨hrhoF, hb2F, hrb950, fun rb2 hrbF hrbGe hrbLe => ?_⟩)
                    obtain ⟨hh950, hStepH⟩ := hStepRb rb2 hrbGe hrbLe
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (0x3FE0000000000000#64, rb2, ())) rfl
                          (hMulHi (0x3FE0000000000000#64, rb2, ()) m3 _ X ⟨f64IsFinite_half, hrbF,
                            by rw [f64ValRat_half]; exact hh950,
                            fun halfRb2 hhF hhGe hhLe => ?_⟩)
                        rw [f64ValRat_half] at hhGe hhLe
                        obtain ⟨hsum950, hStepAdd⟩ := hStepH halfRb2 hhGe hhLe
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (reg1, halfRb2, ())) rfl
                              (hAddHi (reg1, halfRb2, ()) m3 _ X ⟨hreg1F, hhF, hsum950,
                                fun reg2 hr2F hr2Ge hr2Le => ?_⟩)
                            obtain ⟨hLo2, hUb2⟩ := hStepAdd reg2 hr2Ge hr2Le
                            sym =>
                              fsteps
                              tactic =>
                                rw [hrhoV, hbjV] at hLo2 hUb2
                                dsimp only [P_reg2]
                                rw [rangeSum_step (Nat.zero_le _) hjLt]
                                have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                                    B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
                                      (B.rho cF / 2) * ratSq (β cF) := rfl
                                rw [hpenDef]
                                refine ⟨hr2F, by grind, by grind⟩
            · tactic =>
                have hb0 : β cF = 0 := by
                  by_cases h0 : β cF = 0
                  · exact h0
                  · exfalso
                    have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr (hbjV.symm ▸ h0)
                    have hcf : fcmpLeaf .ne .d (betaWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
                have hr0 : (B.rho cF / 2) * ratSq (β cF) = 0 := by rw [hb0]; unfold ratSq; grind
                have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) Reg.M_reg_nonneg
                have hpe := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ Reg.M_ρ + 1)
                  (Rat.le_of_lt eta64_pos)
                dsimp only [P_reg2]
                rw [rangeSum_step (Nat.zero_le _) hjLt]
                have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                    B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
                      (B.rho cF / 2) * ratSq (β cF) := rfl
                rw [hpenDef]
                have hCast : ((j5a.toNat + 1 : Nat) : Rat) = (j5a.toNat : Rat) + 1 := by grind
                refine ⟨hreg1F, by grind, by grind⟩
            · tactic =>
                have hgrho := getElem_eq_getD pb.rhoWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hrho0 : B.rho cF = 0 := by
                  by_cases h0 : B.rho cF = 0
                  · exact h0
                  · exfalso
                    have hpos : 0 < f64ValRat (pb.rhoWs[j5a.toNat]'(by omega)) := by
                      rw [hgrho]; have hEq : B.rho cF = P.rho cF := rfl
                      have := B.hrho cF; have := hCj.2.2.2.2.2.1; grind
                    have h1 := (fcmpLeaf_gt_zero_iff (hgrho.symm ▸ hCj.2.2.2.2.1)).mpr hpos
                    have hcf : fcmpLeaf .gt .d (pb.rhoWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
                have hr0 : (B.rho cF / 2) * ratSq (β cF) = 0 := by rw [hrho0]; grind
                have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) Reg.M_reg_nonneg
                have hpe := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ Reg.M_ρ + 1)
                  (Rat.le_of_lt eta64_pos)
                dsimp only [P_reg2]
                rw [rangeSum_step (Nat.zero_le _) hjLt]
                have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                    B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
                      (B.rho cF / 2) * ratSq (β cF) := rfl
                rw [hpenDef]
                have hCast : ((j5a.toNat + 1 : Nat) : Rat) = (j5a.toNat : Rat) + 1 := by grind
                refine ⟨hreg1F, by grind, by grind⟩
        -- Join C: `kd = 0#32`, `gw = 0#64` => both Elitist and SGL branches are dead!
        peel_blocks
        sym =>
          fsteps
          · tactic =>
              have hj1 := bv64_add1_toNat j5a (by omega); rw [hj1]; omega
          · tactic =>
              have hj1 := bv64_add1_toNat j5a (by omega)
              exact ⟨by rw [hj1]; omega, hreg2.1, hj1.symm ▸ hreg2.2.1, hj1.symm ▸ hreg2.2.2⟩
    · -- Exit Loop 5a (`j5a = P.p`): `kd = 0#32, gw = 0#64` => skip block penalties, return `J5`!
      ftactic =>
        have hJ5p : BoxP (∀ j5' regF, f64IsFinite regF = true →
            finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat regF →
            f64ValRat regF ≤ finSum (fun c => B.penCoord c (β c)) +
              (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) →
            J5 (j5', regF, 1#64, ()) m3) := ⟨hJ5⟩
        clear hJ5
        sym =>
          fsteps
          tactic =>
            have hjEq : j5a.toNat = P.p := by omega
            rw [hjEq, rangeSum_full] at hregLo hregUb
            exact hJ5p.unbox j5a regC hregF hregLo hregUb

set_option maxHeartbeats 500000 in
private theorem pu_reg_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hr2F : f64IsFinite r2_hi = true)
    (hr2Lo : normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
      (fun c => f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat r2_hi)
    (hr2Ub : f64ValRat r2_hi ≤ normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
      (fun c => f64ValRat (betaWs.getD c.val 0#64))) +
      (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
      (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      (f64IsFinite pHi = true ∧ B.obj β ≤ f64ValRat pHi ∧
        f64ValRat pHi ≤ B.obj β + Reg.E_primal_hi) →
      Q (true, ()) m') :
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  unfold puRegSub
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hResBd : normSq (B.res β) ≤ Reg.M_fit := by
    unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq Reg.M_r, ite_eq_left Reg.M_r_nonneg]
    exact regime_res_abs_le Reg hBoxFeas i
  have hFitPre := primalComp_fit_final Reg (normSq_nonneg _) hResBd hr2Lo hr2Ub
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  sym =>
    ftactic =>
      refine head_wp_call (vs := (0x3FE0000000000000#64, r2_hi, ())) rfl
        (hMulHi (0x3FE0000000000000#64, r2_hi, ()) m3 _ X ⟨f64IsFinite_half, hr2F, by rw [f64ValRat_half]; exact hFitPre.1,
          fun fit_hi hfitF hfitGe hfitLe => ?_⟩)
      rw [f64ValRat_half] at hfitGe hfitLe
      obtain ⟨hFitLo, hFitUb⟩ := hFitPre.2 fit_hi hfitGe hfitLe
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 1#64)
        (fun Jng hJng => by sym => fsteps; tactic => rfl)
        (fun _ (ng, ()) hngEq => ?_)
      peel_blocks; dsimp only at hngEq; subst hngEq
      refine wp_loop_inv_same (ts := [i64, f64, i64])
        (fun (_, reg_hi, g, ()) => (g = 0#64 ∧ reg_hi = 0#64) ∨
          (g = 1#64 ∧ f64IsFinite reg_hi = true ∧
            finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi ∧
            f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
              (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)))
        (fun (_, _, g, ()) => 1 - g.toNat)
        (fun J5 hJ5 => by sym => fsteps; tactic => exact Or.inl ⟨rfl, rfl⟩)
        (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h0 : g = 0#64 ∧ reg_hi = 0#64 := by
              rcases hinv5 with h | ⟨rfl, _⟩
              · exact h
              · exfalso
                have hlt : (1#64 : BitVec 64).toNat < (1#64 : BitVec 64).toNat := by assumption
                omega
            rcases h0 with ⟨rfl, rfl⟩
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
              (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (g0, ()) hg0 => ?_)
            peel_blocks; dsimp only at hg0
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
              (fun _ _ => by sym => fsteps; tactic => exact hPp) (fun _ (g1, ()) hg1 => ?_)
            peel_blocks; dsimp only at hg1
            refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
              (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (kd, ()) hkd => ?_)
            peel_blocks; dsimp only at hkd
            refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
              (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (gw, ()) hgw => ?_)
            peel_blocks; dsimp only at hgw; subst hkd hgw
            fsplit_wp (pu_grp_inner_comp_wp (Reg := Reg) hAddHi hMulHi hVal hbetaL hBetaFin
              hBoxFeas hm4 hg0 hg1 rfl rfl fun j5' regF hrf hlo' hub' =>
                ih5 (j5', regF, 1#64, ()) Nat.zero_lt_one (Or.inr ⟨rfl, hrf, hlo', hub'⟩))
        · ftactic =>
            have h1 : g = 1#64 ∧ f64IsFinite reg_hi = true ∧
                finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi ∧
                f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
                  (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) := by
              rcases hinv5 with ⟨rfl, _⟩ | h
              · exfalso
                have hnot : ¬((0#64 : BitVec 64).toNat < (1#64 : BitVec 64).toNat) := by assumption
                exact hnot (by decide)
              · exact h
            rcases h1 with ⟨rfl, hregF, hregLo, hregUb⟩
            have hPenBd : ∀ c : Fin P.p, 0 ≤ B.penCoord c (β c) ∧
                B.penCoord c (β c) ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β :=
              fun c => regime_pen_coord_bd Reg hBoxFeas c
            have hRegNN : 0 ≤ finSum (fun c => B.penCoord c (β c)) :=
              finSum_nonneg fun c => (hPenBd c).1
            have hRegBd : finSum (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
              unfold BwenBoxRegime.M_reg; rw [← finSum_const (n := P.p)]
              exact finSum_le fun c => (hPenBd c).2
            have hFitBd : (1 / 2) * normSq (B.res β) ≤ Reg.M_fit := by
              have := normSq_nonneg (B.res β); grind
            have hFin := primalComp_final_P_hi Reg hFitLo hFitBd hFitUb hregLo hRegNN hRegBd hregUb
            refine head_wp_call (vs := (fit_hi, reg_hi, ())) rfl
              (hAddHi (fit_hi, reg_hi, ()) m3 _ X ⟨hfitF, hregF, hFin.1, fun pHi hpF hpGe hpLe => ?_⟩)
            obtain ⟨hObjLo, hObjUb⟩ := hFin.2 pHi hpGe hpLe
            sym =>
              fsteps
              · tactic =>
                  exact hRetTrue rWs3 aWs3 pHi _ hrL3 haL3 (by dsimp only [PuMem]; framecalc)
                    ⟨hpF, hObjLo, hObjUb⟩
              · tactic => exact False.elim (not_iv_is_finite_false hpF (by assumption))

set_option maxHeartbeats 500000 in
private theorem pu_fit_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hOutFull : PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      Reg.M_y Reg.M_X Reg.M_β P.p nnz.toNat rWs3 aWs3)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      (f64IsFinite pHi = true ∧ B.obj β ≤ f64ValRat pHi ∧
        f64ValRat pHi ≤ B.obj β + Reg.E_primal_hi) →
      Q (true, ()) m') :
    wp Γ Q X (puFitSub probPtr betaPtr work2nPtr outPtr ps.n aPtr j3 nnz) m3 := by
  unfold puFitSub
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hp1 : 1 ≤ P.p := P.hp.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPnLt64 : P.n < 2 ^ 64 := by omega
  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
  have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
  have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
  have hMr0 := Reg.M_r_nonneg; have hMr430 := regime_M_r_le_430 Reg
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  refine wp_join_same_eb (ts := [f64, f64]) (fun xs => PrimalRumpCoeffsComp nnz.toNat xs.1 xs.2.1)
    (fun Jc hJc => ?_) (fun _ (coeff_hi, eta_term_hi, ()) hCoeffs => ?_)
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hnnz1 : 1 ≤ nnz.toNat := by have h0n : (0 : BitVec 64).toNat = 0 := rfl; omega
          have hnnzAdd1 : (nnz + 1#64).toNat = nnz.toNat + 1 := bv64_add1_toNat nnz (by omega)
          have hkf := uitofp64_exact_lt_2_53 (nnz.toNat + 1) (by omega)
          have hnf := uitofp64_exact_lt_2_53 nnz.toNat (by omega)
          have hkuAbs : (f64ValRat (f64OfInt ((nnz.toNat + 1 : Nat) : Int)) *
              f64ValRat 0x3CA0000000000000#64).abs ≤ pow2Z 950 := by
            rw [hkf.2, f64ValRat_u64, rat_abs_eq,
              ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))]
            have h21 : ((nnz.toNat + 1 : Nat) : Rat) ≤ pow2Z ((21 : Nat) : Int) := by
              rw [pow2Z_ofNat_eq 21]; exact Rat.natCast_le_natCast.mpr (by omega)
            have hm := Rat.mul_le_mul_of_nonneg_right h21 (Rat.le_of_lt u64_pos)
            have hpow : pow2Z ((21 : Nat) : Int) * u64 = pow2Z (-32) := by
              unfold u64; rw [← pow2Z_add]; rfl
            exact Rat.le_trans (hpow ▸ hm) (pow2Z_le_of_le (by omega))
          refine head_wp_call (vs := (f64OfInt ((nnz.toNat + 1 : Nat) : Int),
            0x3CA0000000000000#64, ()))
            (by simp only [vals, Arg.val, f64OfInt]; rw [show (nnz + 1 : BitVec 64).toNat = nnz.toNat + 1 from hnnzAdd1]; rfl)
            (hMulHi (f64OfInt ((nnz.toNat + 1 : Nat) : Int),
            0x3CA0000000000000#64, ()) m3 _ X ⟨hkf.1, f64IsFinite_u64, hkuAbs, fun ku_hi hkuF hkuGe hkuLe => ?_⟩)
          rw [hkf.2, f64ValRat_u64] at hkuGe hkuLe
          rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))] at hkuLe
          obtain ⟨hkuNN, h2kuAbs, hPre1⟩ := primalComp_pre_rump hnnz1 (by omega) hkuGe hkuLe
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (0x4000000000000000#64, ku_hi, ())) rfl
                (hMulHi (0x4000000000000000#64, ku_hi, ()) m3 _ X ⟨f64IsFinite_two, hkuF, by rw [f64ValRat_two]; exact h2kuAbs,
                  fun two_ku_hi h2kuF h2kuGe h2kuLe => ?_⟩)
              rw [f64ValRat_two] at h2kuGe h2kuLe
              rw [rat_abs_eq, ite_eq_left (by grind)] at h2kuLe
              obtain ⟨h2kuHalf, hdenAbs, hPre2⟩ := hPre1 two_ku_hi h2kuGe h2kuLe
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call (vs := (0x3FF0000000000000#64, two_ku_hi, ())) rfl
                    (hSubLo (0x3FF0000000000000#64, two_ku_hi, ()) m3 _ X ⟨f64IsFinite_one, h2kuF, by rw [f64ValRat_one]; exact hdenAbs,
                      fun denom_lo hdenF hdenGe hdenLe => ?_⟩)
                  rw [f64ValRat_one] at hdenGe hdenLe
                  rw [rat_abs_eq, ite_eq_left (by grind)] at hdenGe
                  obtain ⟨hdenPos, hcoeffAbs⟩ := hPre2 denom_lo hdenGe
                  sym =>
                    fsteps
                    · ftactic =>
                        refine head_wp_call (vs := (ku_hi, denom_lo, ())) rfl
                          (hDivHi (ku_hi, denom_lo, ()) m3 _ X ⟨hkuF, hdenF, by grind, hcoeffAbs,
                            fun coeff_hi hcoeffF hcoeffGe hcoeffLe => ?_⟩)
                        rw [rat_abs_eq, ite_eq_left (rat_div_nonneg hkuNN (by grind))] at hcoeffLe
                        have hetaAbs : (f64ValRat (f64OfInt (nnz.toNat : Int)) *
                            f64ValRat 1#64).abs ≤ pow2Z 950 := by
                          rw [hnf.2, f64ValRat_ivEta, rat_abs_eq,
                            ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
                              (by have := eta64_pos; grind))]
                          have h20 : (nnz.toNat : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
                            rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr (by omega)
                          have hm := Rat.mul_le_mul_of_nonneg_right h20
                            (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
                          have hpow : pow2Z ((20 : Nat) : Int) * (2 * eta64) = pow2Z (-1054) := by
                            unfold eta64; rw [show (-1054 : Int) = ((20 : Nat) : Int) + (-1074) by omega,
                              pow2Z_add, show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]
                          exact Rat.le_trans (hpow ▸ hm) (pow2Z_le_of_le (by omega))
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (f64OfInt (nnz.toNat : Int), 1#64, ())) rfl
                              (hMulHi (f64OfInt (nnz.toNat : Int), 1#64, ()) m3 _ X ⟨hnf.1, f64IsFinite_ivEta, hetaAbs,
                                fun eta_term_hi hetaF hetaGe hetaLe => ?_⟩)
                            rw [hnf.2, f64ValRat_ivEta] at hetaGe hetaLe
                            rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
                              (by have := eta64_pos; grind))] at hetaLe
                            obtain ⟨_, hcNN, hcUb, heNN, heUb⟩ := primalComp_rump_coeffs_bounds
                              hnnz1 (by omega) hkuGe hkuLe h2kuGe h2kuLe hdenGe hcoeffGe hcoeffLe
                              hetaGe hetaLe
                            sym =>
                              fsteps
                              tactic =>
                                exact ⟨hcoeffF, hetaF,
                                  fun _ => ⟨ku_hi, two_ku_hi, denom_lo, by grind, hkuGe, h2kuGe,
                                    hdenLe, fun _ => hcoeffGe, fun _ => hetaGe⟩,
                                  fun _ => ⟨hcNN, hcUb, heNN, heUb⟩⟩
                    · tactic =>
                        have hgt := (fcmpLeaf_gt_zero_iff hdenF).mpr (by grind)
                        have hfl : fcmpLeaf .gt .d denom_lo 0#64 = false := by assumption
                        rw [hgt] at hfl; cases hfl
                    · tactic => exact False.elim (not_iv_is_finite_false hdenF (by assumption))
      · tactic =>
          have h0n : (0 : BitVec 64).toNat = 0 := rfl; have hnnz0 : nnz.toNat = 0 := by omega
          exact ⟨f64IsFinite_zero, f64IsFinite_zero, fun h => absurd h (by omega),
            fun h => absurd h (by omega)⟩
  -- Loop 4: `while (i < n)` accumulating `r2_hi`
  peel_blocks
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (i4, r2_hi, ()) => i4.toNat ≤ P.n ∧ f64IsFinite r2_hi = true ∧
      rangeSum 0 i4.toNat (fun k => ratSq (B.res β k)) ≤ f64ValRat r2_hi ∧
      f64ValRat r2_hi ≤ rangeSum 0 i4.toNat (fun k => ratSq (B.res β k)) +
        (i4.toNat : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
        (i4.toNat : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64)
    (fun (i4, _, ()) => P.n - i4.toNat)
    (fun J4 hJ4 => ?_) (fun J4 (i4, r2_hi, ()) hinv4 ih4 => ?_)
  · sym =>
      fsteps
      tactic =>
        refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_, ?_⟩
        · change rangeSum 0 0 (fun k => ratSq (B.res β k)) ≤ f64ValRat 0#64
          rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
        · change f64ValRat 0#64 ≤ rangeSum 0 0 (fun k => ratSq (B.res β k)) +
            ((0 : Nat) : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
            ((0 : Nat) : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64
          rw [rangeSum_empty, f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  rcases hinv4 with ⟨hi4Le, hr2F, hr2Lo, hr2Ub⟩
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hi4Lt : i4.toNat < P.n := by omega
        have hgr := getElem_eq_getD rWs3 0#64 (i := i4.toNat) (j := i4.toNat) (by omega) rfl
        have hga := getElem_eq_getD aWs3 0#64 (i := i4.toNat) (j := i4.toNat) (by omega) rfl
        have hRowI : PrimalResRowComp (rWs3[i4.toNat]'(by omega)) (aWs3[i4.toNat]'(by omega))
            nnz.toNat (B.res β ⟨i4.toNat, hi4Lt⟩) Reg.M_y Reg.M_X Reg.M_β := by
          have h := hOutFull.2.2.2.2 ⟨i4.toNat, hi4Lt⟩
          rw [rangeSum_full] at h; rw [hgr, hga]; exact h
        have hriF : f64IsFinite (rWs3[i4.toNat]'(by omega)) = true := by
          rcases hRowI with ⟨_, _, hf, _⟩; exact hf
        have haiF : f64IsFinite (aWs3[i4.toNat]'(by omega)) = true := by
          rcases hRowI with ⟨_, _, _, hf, _⟩; exact hf
        have hExBd : (B.res β ⟨i4.toNat, hi4Lt⟩).abs ≤ Reg.M_r := regime_res_abs_le Reg hBoxFeas _
        clear hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_same_eb (ts := [f64])
                (fun xs => f64IsFinite xs.1 = true ∧ 0 ≤ f64ValRat xs.1 ∧
                  (B.res β ⟨i4.toNat, hi4Lt⟩).abs ≤ f64ValRat xs.1 ∧
                  f64ValRat xs.1 ≤ (B.res β ⟨i4.toNat, hi4Lt⟩).abs +
                    20 * ((P.p : Rat) + 1) * u64 * Reg.M_r + 28 * ((P.p : Rat) + 1) * eta64 ∧
                  (f64ValRat xs.1 * f64ValRat xs.1).abs ≤ pow2Z 950)
                (fun Jr hJr => ?_) (fun _ (rAbsHi, ()) hRA => ?_)
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h0n : (0 : BitVec 64).toNat = 0 := rfl
                      have hnnzPos : 0 < nnz.toNat := by omega
                      have hUb := primalComp_row_rAbs_ub hp1 hpM hnnzLeP Reg.hMy Reg.hMX Reg.hMβ
                        Reg.hNoOverflow.2.1 Reg.hNoOverflow.1 Reg.hNoOverflow.2.2.1
                        hRowI hExBd hCoeffs hnnzPos
                      refine head_wp_call (vs := (coeff_hi, aWs3[i4.toNat]'(by omega), ())) rfl
                        (hMulHi (coeff_hi, aWs3[i4.toNat]'(by omega), ()) m3 _ X ⟨hCoeffs.1, haiF, hUb.1, fun ca hcaF hcaGe hcaLe => ?_⟩)
                      obtain ⟨herr950, hStepE⟩ := hUb.2 ca hcaGe hcaLe
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine head_wp_call (vs := (ca, eta_term_hi, ())) rfl
                            (hAddHi (ca, eta_term_hi, ()) m3 _ X ⟨hcaF, hCoeffs.2.1, herr950,
                              fun errI herrF herrGe herrLe => ?_⟩)
                          obtain ⟨hrabs950, hStepR⟩ := hStepE errI herrGe herrLe
                          have hriAbsF : f64IsFinite ((rWs3[i4.toNat]'(by omega)) &&& ivAbsMask) = true := by
                            unfold ivAbsMask; rwa [f64IsFinite_fabs]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine head_wp_call (vs := ((rWs3[i4.toNat]'(by omega)) &&& ivAbsMask,
                                errI, ())) rfl
                                (hAddHi ((rWs3[i4.toNat]'(by omega)) &&& ivAbsMask,
                                errI, ()) m3 _ X ⟨hriAbsF, herrF,
                                  by rw [ivAbsMask, f64ValRat_fabs]; exact hrabs950,
                                  fun rAbsHi hrAbsF hrAbsGe hrAbsLe => ?_⟩)
                              rw [ivAbsMask, f64ValRat_fabs] at hrAbsGe hrAbsLe
                              obtain ⟨hnn, hex, hub, hsq950⟩ := hStepR rAbsHi hrAbsGe hrAbsLe
                              sym => fsteps; tactic => exact ⟨hrAbsF, hnn, hex, hub, hsq950⟩
                  · tactic =>
                      have h0n : (0 : BitVec 64).toNat = 0 := rfl
                      have hnnz0 : nnz.toNat = 0 := by omega
                      have hEq0 := primalResRowState_zero_eq
                        (primalResRowComp_to_state (hnnz0 ▸ hRowI)) hriF haiF
                      have hriAbsF : f64IsFinite ((rWs3[i4.toNat]'(by omega)) &&& ivAbsMask) = true := by
                        unfold ivAbsMask; rwa [f64IsFinite_fabs]
                      have hpu := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 20 * ((P.p : Rat) + 1))
                        (Rat.le_of_lt u64_pos)) hMr0
                      have hpe := Rat.mul_nonneg (by grind : 0 ≤ 28 * ((P.p : Rat) + 1))
                        (Rat.le_of_lt eta64_pos)
                      have hsq950 : (f64ValRat ((rWs3[i4.toNat]'(by omega)) &&& ivAbsMask) *
                          f64ValRat ((rWs3[i4.toNat]'(by omega)) &&& ivAbsMask)).abs ≤ pow2Z 950 := by
                        rw [← hEq0.2.1, rat_abs_eq, ite_eq_left (Rat.mul_nonneg (rat_abs_nonneg _)
                          (rat_abs_nonneg _))]
                        have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
                          (Rat.le_trans hExBd hMr430) (Rat.le_trans hExBd hMr430)
                        rw [← pow2Z_add] at hm
                        exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
                      dsimp only [ivAbsMask] at hEq0 hriAbsF hsq950
                      exact ⟨hriAbsF, by rw [← hEq0.2.1]; exact rat_abs_nonneg _,
                        by rw [← hEq0.2.1]; exact Rat.le_refl,
                        by rw [← hEq0.2.1]; grind, hsq950⟩
              rcases hRA with ⟨hrAbsF, hrAbsNN, hExLe, hrAbsUb, hsq950⟩
              sym =>
                ftactic =>
                  refine head_wp_call (vs := (rAbsHi, rAbsHi, ())) rfl
                    (hMulHi (rAbsHi, rAbsHi, ()) m3 _ X ⟨hrAbsF, hrAbsF, hsq950, fun sq hsqF hsqGe hsqLe => ?_⟩)
                  obtain ⟨hsqLo, hsqUb⟩ := primalComp_row_sq_ub hp1 hpM hMr0 hExBd hrAbsNN
                    hExLe hrAbsUb hsqGe hsqLe
                  have hSumNN : 0 ≤ rangeSum 0 i4.toNat (fun k => ratSq (B.res β k)) :=
                    rangeSum_nonneg fun k _ _ => ratSq_nonneg _
                  have hSumBd : rangeSum 0 i4.toNat (fun k => ratSq (B.res β k)) ≤
                      (i4.toNat : Rat) * ratSq Reg.M_r := by
                    have aux : ∀ m : Nat, m ≤ P.n →
                        rangeSum 0 m (fun k => ratSq (B.res β k)) ≤ (m : Rat) * ratSq Reg.M_r := by
                      intro m hm
                      induction m with
                      | zero => rw [rangeSum_empty, show ((0 : Nat) : Rat) = 0 from rfl]; grind
                      | succ m ih =>
                        rw [rangeSum_step (Nat.zero_le _) (by omega), Rat.natCast_add]
                        have h1 := ih (by omega)
                        have h2 : ratSq (B.res β ⟨m, by omega⟩) ≤ ratSq Reg.M_r :=
                          rat_sq_le_sq_of_abs_le (by
                            rw [rat_abs_eq Reg.M_r, ite_eq_left hMr0]
                            exact regime_res_abs_le Reg hBoxFeas _)
                        grind
                    exact aux i4.toNat hi4Le
                  have hSqBd : ratSq (B.res β ⟨i4.toNat, hi4Lt⟩) ≤ ratSq Reg.M_r :=
                    rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq Reg.M_r, ite_eq_left hMr0]; exact hExBd)
                  have hR2Step := primalComp_r2_step hnM hp1 hpM hi4Lt hMr0 hMr430
                    hSumNN hSumBd (ratSq_nonneg _) hSqBd hr2Lo hr2Ub hsqLo hsqUb
                  sym =>
                    ftactic =>
                      refine head_wp_call (vs := (r2_hi, sq, ())) rfl
                        (hAddHi (r2_hi, sq, ()) m3 _ X ⟨hr2F, hsqF, hR2Step.1, fun r2New hr2NewF hr2NewGe hr2NewLe => ?_⟩)
                      obtain ⟨hLoN, hUbN⟩ := hR2Step.2 r2New hr2NewGe hr2NewLe
                      sym =>
                        fsteps
                        · tactic => exact (bv64_measure_sub1 hi4Lt hPnLt64).2.2
                        · tactic =>
                            obtain ⟨hi1, hi1Le, _⟩ := bv64_measure_sub1 hi4Lt hPnLt64
                            rw [← rangeSum_step (Nat.zero_le _) hi4Lt] at hLoN hUbN
                            exact ⟨hi1Le, hr2NewF, hi1.symm ▸ hLoN, hi1.symm ▸ hUbN⟩
          · tactic => exact False.elim (not_iv_is_finite_false haiF (by assumption))
          · tactic => exact False.elim (not_iv_is_finite_false hriF (by assumption))
    · ftactic =>
        have hi4Eq : i4.toNat = P.n := nat_eq_of_le_not_lt hi4Le (hPn ▸ (by assumption))
        rw [hi4Eq, rangeSum_full] at hr2Lo hr2Ub
        fsplit_wp (pu_reg_comp_wp (Reg := Reg) hAddHi hMulHi hVal hNg0 hbetaL hrL3 haL3
          hBetaFin hBoxFeas hr2F hr2Lo hr2Ub hm4 hRetTrue)

private theorem pu_res_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hInitAll : PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      Reg.M_y Reg.M_X Reg.M_β 0 0 rWs aWs)
    (hml : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      (f64IsFinite pHi = true ∧ B.obj β ≤ f64ValRat pHi ∧
        f64ValRat pHi ≤ B.obj β + Reg.E_primal_hi) →
      Q (true, ()) m') :
    wp Γ Q X (puResSub probPtr betaPtr work2nPtr outPtr ps.n ps.p aPtr) ml := by
  unfold puResSub
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl; have hPnLt64 : P.n < 2 ^ 64 := by omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws
  obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
      R_l3 = (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ grpMem ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) :=
    ⟨_, rfl⟩
  have hmL3 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
        ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
    dsimp only [PuMem] at hml; rw [hRl3Def]; exact sep_cast hml (by dsimp only [grpMem]; ac_rfl)
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 => ∃ rWs3 aWs3 : List (BitVec 64),
      PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat rWs3 aWs3 ∧
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
    (fun (j3, _, ()) => P.p - j3.toNat)
    (fun J3 hJ3 => by sym => fsteps; tactic => exact ⟨rWs, aWs, hInitAll, hmL3⟩)
    (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  clear hmL3
  rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
  have hjLe3 := hOut3.1; have hnnzLe3 := hOut3.2.1
  have hrL3 := hOut3.2.2.1; have haL3 := hOut3.2.2.2.1
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hjLt3 : j3.toNat < P.p := by omega
        have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
            PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β (j3.toNat + 1) nnz'.toNat rWs' aWs' →
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
              array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' →
            J (nnz', ()) m' := by
          intro nnz' rWs' aWs' m' hOutNext hmNext
          apply hJ (nnz', ()) m'
          sym =>
            fsteps
            · tactic => have hj1 := bv64_add1_toNat j3 (by omega); rw [hj1]; omega
            · tactic =>
                have hj1 := bv64_add1_toNat j3 (by omega)
                exact ⟨rWs', aWs', hj1.symm ▸ hOutNext, hmNext⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hnnz1 := bv64_add1_toNat nnz (by omega)
              have hnnzM : nnz.toNat + 1 ≤ bwenMaxDim := by omega
              let xjOff : Nat := j3.toNat * P.n
              have hxjMul : (j3 * ps.n).toNat = xjOff := by
                rw [BitVec.toNat_mul, hPn]
                have h1 := Nat.mul_le_mul (show j3.toNat ≤ 1048576 by omega) (show P.n ≤ 1048576 by omega)
                exact Nat.mod_eq_of_lt (by omega)
              have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j3 * ps.n) * 8#64 :=
                (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
              have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
                dsimp only [xjOff]; have h1 : (j3.toNat + 1) * P.n ≤ P.p * P.n :=
                  Nat.mul_le_mul_right P.n (by omega)
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
              obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
                  xjWs = (pb.xWs.drop xjOff).take P.n := ⟨_, rfl⟩
              have hxjWsL : xjWs.length = P.n := by rw [hxjWsDef]; simp; omega
              obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
                  Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
                    array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
                      (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
              have hSliceEq : array64 ps.pX pb.xWs =
                  (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
                rw [hxjWsDef, hRxjDef, array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
              obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
                  R_in = (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                      ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                    Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
              have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
                  array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
                rw [hSliceEq] at hm3; rw [hRinDef]; exact sep_cast hm3 (by ac_rfl)
              clear hm3
              generalize hxjPtrDef : ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
              have hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
                  f64IsFinite (xjWs[idx]'(by omega)) = true ∧
                  f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ := by
                intro idx hi
                have hget : xjWs[idx]'(by omega) = pb.xWs.getD (xjOff + idx) 0#64 := by
                  simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
                  exact getElem_eq_getD pb.xWs 0#64 (by omega) rfl
                rw [hget]; exact hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩
              have hgb := getElem_eq_getD betaWs 0#64 (i := j3.toNat) (j := j3.toNat) (by omega) rfl
              have hbjF : f64IsFinite (betaWs[j3.toNat]'(by omega)) = true :=
                hgb.symm ▸ hBetaFin ⟨j3.toNat, hjLt3⟩
              have hgbj : f64ValRat (betaWs[j3.toNat]'(by omega)) = β ⟨j3.toNat, hjLt3⟩ := by rw [hgb]
              have hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j3.toNat, hjLt3⟩).abs ≤ Reg.M_X :=
                fun idx => Reg.hX idx ⟨j3.toNat, hjLt3⟩
              have hbBd : (β ⟨j3.toNat, hjLt3⟩).abs ≤ Reg.M_β := by
                have ⟨hl, hh⟩ := hBoxFeas ⟨j3.toNat, hjLt3⟩
                have ⟨hlB, hhB⟩ := Reg.hbox ⟨j3.toNat, hjLt3⟩
                rw [rat_abs_le_iff] at hlB hhB ⊢; grind
              sym =>
                fstep
                ftactic =>
                have hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
                    k.toNat ≤ P.n → PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat rW aW →
                    (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
                    J (k, ()) m' := by
                  intro k0 rW0 aW0 m0 hk0Le hCol0 hm0
                  apply hJ (k0, ()) m0
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv_mu (ts := [i64])
                        (fun (kt, ()) m3b => kt.toNat ≤ P.n ∧ ∃ rWt aWt : List (BitVec 64),
                          PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat kt.toNat rWt aWt ∧
                          (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m3b)
                        (fun (kt, ()) => P.n - kt.toNat)
                        (fun J3b hJ3b => by sym => fsteps; tactic => exact ⟨hk0Le, rW0, aW0, hCol0, hm0⟩)
                        (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
                      clear hm0
                      rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
                      have hrWtL := hColT.1; have haWtL := hColT.2.1
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hktLt : kt.toNat < P.n := hPn ▸ (by assumption)
                            exact (bv64_measure_sub1 hktLt hPnLt64).2.2
                        · tactic =>
                            rename_i pk hpk rk hrk _ pr hpr _ _ hak _ pa hpa _ hmFin
                            have hktLt : kt.toNat < P.n := hPn ▸ (by assumption)
                            obtain ⟨hkt1, hkt1Le, _⟩ := bv64_measure_sub1 hktLt hPnLt64
                            have hgr := getElem_eq_getD rWt 0#64 (i := kt.toNat) (j := kt.toNat) (by omega) rfl
                            have hga := getElem_eq_getD aWt 0#64 (i := kt.toNat) (j := kt.toNat) (by omega) rfl
                            rw [hgr] at hrk; rw [hga] at hak
                            have hxk := hxjGet kt.toNat hktLt
                            have hStep1 := primalResColComp_step1 hjLt3 hktLt hnnzM
                              Reg.hMy Reg.hMX Reg.hMβ Reg.hNoOverflow.2.1 Reg.hNoOverflow.1
                              Reg.hNoOverflow.2.2.1 hxk.1 hbjF hxk.2 hgbj (hxBd _) hbBd hColT hpk hrk hak
                            subst hpr hpa
                            exact ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1, sep_cast hmFin (by ac_rfl)⟩
                        · tactic =>
                            have hktEq : kt.toNat = P.n := nat_eq_of_le_not_lt hktLe (hPn ▸ (by assumption))
                            have hDone := primalResOuterComp_of_col_done hjLt3 hnnzLe3 (hktEq ▸ hColT)
                            have hmBack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
                                  ps.pGroupKind, ps.pGroupW] ⋆
                                array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                                array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
                              rw [hSliceEq]; rw [hRinDef] at hm3b; exact sep_cast hm3b (by ac_rfl)
                            exact hJcolOk (nnz + 1#64) rWt aWt m3b (hnnz1.symm ▸ hDone) hmBack
                clear hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h256 : (256 : BitVec 64).toNat = 256 := rfl; have hn256 : 256 ≤ P.n := by omega
                      fsplit_wp (pu_col_tier1_comp_wp hPn hPnLt64 hn256 hjLt3 hnnzM hxjWsL
                        Reg.hMy Reg.hMX Reg.hMβ Reg.hNoOverflow.2.1 Reg.hNoOverflow.1
                        Reg.hNoOverflow.2.2.1 hxjGet hbjF hgbj hxBd hbBd
                        (primalResColComp_of_outer hOut3) hmIn0 hJtail)
                  · fstep
                    ftactic =>
                      have hJtail2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
                          k.toNat ≤ P.n → PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat rW aW →
                          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
                          J (k, ()) m' := fun k0 rW0 aW0 m0 hk0 hCol0 hm0 =>
                        hJ (k0, ()) m0 <| by sym => fsteps; tactic => exact hJtail k0 rW0 aW0 m0 hk0 hCol0 hm0
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h128 : (128 : BitVec 64).toNat = 128 := rfl; have hn128 : 128 ≤ P.n := by omega
                            fsplit_wp (pu_col_tier2_comp_wp hPn hPnLt64 hn128 hjLt3 hnnzM hxjWsL
                              Reg.hMy Reg.hMX Reg.hMβ Reg.hNoOverflow.2.1 Reg.hNoOverflow.1
                              Reg.hNoOverflow.2.2.1 hxjGet hbjF hgbj hxBd hbBd
                              (primalResColComp_of_outer hOut3) hmIn0 hJtail2)
                        · ftactic =>
                            fsplit_wp (pu_col_tier3_comp_wp hPn hPnLt64 hjLt3 hnnzM hxjWsL
                              Reg.hMy Reg.hMX Reg.hMβ Reg.hNoOverflow.2.1 Reg.hNoOverflow.1
                              Reg.hNoOverflow.2.2.1 hxjGet hbjF hgbj hxBd hbBd
                              (primalResColComp_of_outer hOut3) hmIn0 hJtail2)
          · tactic =>
              have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
              have hgb := getElem_eq_getD betaWs 0#64 (i := j3.toNat) (j := j3.toNat) (by omega) rfl
              have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
                by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0
                · exact h0
                · exfalso
                  have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
                  have hcf : fcmpLeaf .ne .d (betaWs[j3.toNat]'(by omega)) 0#64 = false := by assumption
                  rw [hgb] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
              exact hJcolOk nnz rWs3 aWs3 m3 (primalResOuterComp_step_zero hjLt3 hOut3 hbj0) hm3
    · ftactic =>
        have hj3Eq : j3.toNat = P.p := by omega
        have hOutFull : PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β P.p nnz.toNat rWs3 aWs3 := by
          rwa [hj3Eq] at hOut3
        have hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 := by
          rw [hRl3Def] at hm3; dsimp only [PuMem]; exact sep_cast hm3 (by dsimp only [grpMem]; ac_rfl)
        dsimp only
        fsplit_wp (pu_fit_comp_wp (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hVal0 hNg0 hbetaL
          hBetaFin hBoxFeas hOutFull hm4 hRetTrue)

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperCompSpec` on Tier-1 finite-box problems
(`<= std3`, zero `sorry`). -/
public theorem bwen_primal_upper_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec) :
    ∀ xs m Q X, bwenPrimalUpperCompSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, w2nWs, out0, R,
      hm, hVal, hNg0, hbetaL, hw2nL, hBetaFin, hBoxFeas, hQ⟩
  unfold Func.wp bwen_primal_upper_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPBoxFeas : P.BoxFeas β := (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv β).mp hBoxFeas
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, _, hyL, _, _, _, hloL, hhiL, _, _, hY, hC, _, _⟩
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let rWs0 : List (BitVec 64) := w2nWs.take P.n
  let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le (by omega)
  have haWs0L : aWs0.length = P.n := by simp [aWs0, hw2nL]; omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws
  have hmUnf0 : PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n (by omega),
      (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
    dsimp only [PuMem]; exact sep_cast hm (by dsimp only [rWs0, aWs0]; ac_rfl)
  clear hm
  dsimp only [PuMem] at hmUnf0
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
      have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
        (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
      have hmUnf := hmUnf0; clear hmUnf0
      have hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
          rWs.length = P.n → aWs.length = P.n →
          PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
            { out0 with P_hi := pHi } R m' →
          (f64IsFinite pHi = true ∧ B.obj β ≤ f64ValRat pHi ∧
            f64ValRat pHi ≤ B.obj β + Reg.E_primal_hi) →
          Q (true, ()) m' := by
        intro rWs aWs pHi m' hrL haL hm' ⟨hpF, hLo, hUb⟩
        have hNorm : ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi := by
          let sβ : Fin P.effNg → Rat := fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
          have hNB : P.NormBounds β sβ := fun g => by
            have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
              (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
            dsimp only [sβ]
            let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
            have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
            exact ⟨by grind, by change a ≤ ratSq (a + 1); unfold ratSq; grind⟩
          have hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 := fun g =>
            Or.inl ((hVal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNg0).2.2 g).1
          have hEq := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ
          exact ⟨sβ, hNB, hEq ▸ hLo⟩
        refine hQ (rWs ++ aWs) { out0 with P_hi := pHi } m' (by simp [hrL, haL]; omega) ?_
          hpF hPBoxFeas hNorm hLo hUb
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        dsimp only [PuMem] at hm'
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by ac_rfl)
      -- Loop 1: finiteness + box feasibility (always passes under `hBetaFin` + `hBoxFeas`)
      refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j.toNat ≤ P.p)
        (fun (j, ()) => P.p - j.toNat)
        (fun Jb hJb => by sym => fsteps; tactic => exact Nat.zero_le _)
        (fun Jb (j, ()) hjLe ihB => ?_)
      sym =>
        fsteps_nogrp
        · fstep
          ftactic =>
            have hjLt : j.toNat < P.p := by omega
            let cF : Fin P.p := ⟨j.toNat, hjLt⟩
            have hgb := getElem_eq_getD betaWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hglo := getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hghi := getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hbf : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hgb.symm ▸ hBetaFin cF
            have hCj := hC cF
            have hloDec := hCj.2.2.2.2.2.2.1; rw [hlo cF] at hloDec
            have hhiDec := hCj.2.2.2.2.2.2.2; rw [hhi cF] at hhiDec
            obtain ⟨hloF, hloV⟩ := decodeLoBound_eq_some_some hloDec
            obtain ⟨hhiF, hhiV⟩ := decodeHiBound_eq_some_some hhiDec
            have hleLo : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) (betaWs[j.toNat]'(by omega)) = true := by
              rw [hglo, hgb, fcmpLeaf_eq_rat_le hloF (hBetaFin cF), hloV]; exact (hBoxFeas cF).1
            have hleHi : fcmpLeaf .le .d (betaWs[j.toNat]'(by omega)) (pb.hiWs[j.toNat]'(by omega)) = true := by
              rw [hgb, hghi, fcmpLeaf_eq_rat_le (hBetaFin cF) hhiF, hhiV]; exact (hBoxFeas cF).2
            clear hJ
            sym =>
              fsteps
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic => exact False.elim (not_iv_is_finite_false hbf (by assumption))
        -- Exit Loop 1 (`j = P.p`): Loop 2 initializes `r_hat[i] = y[i]`, `abs_hat[i] = |y[i]|`
        ftactic =>
          obtain ⟨R_l2, hRl2Def⟩ : ∃ R_l2 : Mem 64 → Prop,
              R_l2 = (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                grpMem ⋆ array64 betaPtr betaWs ⋆
                array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
                  out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) :=
            ⟨_, rfl⟩
          have hmL2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆ R_l2) mem := by
            rw [hRl2Def]; exact sep_cast hmUnf (by dsimp only [grpMem]; ac_rfl)
          clear hmUnf
          refine wp_loop_inv_mu (ts := [i64])
            (fun (i, ()) ml => i.toNat ≤ P.n ∧ ∃ rWs aWs : List (BitVec 64),
              rWs.length = P.n ∧ aWs.length = P.n ∧
              (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                  ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l2) ml ∧
              ∀ k : Fin P.n, k.val < i.toNat →
                rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
                aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
            (fun (i, ()) => P.n - i.toNat)
            (fun J2 hJ2 => by
              sym => fsteps; tactic => exact ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmL2, fun _ h => by simp at h⟩)
            (fun J2 (i, ()) ml hinv2 ih2 => ?_)
          clear hmL2
          rcases hinv2 with ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩
          sym =>
            fsteps_nogrp
            · tactic => have hiLt : i.toNat < P.n := by omega
                        have hi1 := bv64_add1_toNat i (by omega); rw [hi1]; omega
            · tactic =>
                have hiLt : i.toNat < P.n := by omega
                have hi1 := bv64_add1_toNat i (by omega)
                refine ⟨by rw [hi1]; omega,
                  rWs.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                  aWs.set i.toNat ((pb.yWs[i.toNat]'(by omega)) &&& ivAbsMask),
                  by simp [hrL], by simp [haL], by dsimp only [ivAbsMask]; framecalc, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k.val = i.toNat
                · rw [hki, getD_set_self rWs i.toNat _ 0#64 (by omega),
                    getD_set_self aWs i.toNat _ 0#64 (by omega),
                    getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
                  exact ⟨rfl, rfl⟩
                · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki,
                    getD_set_ne aWs i.toNat k.val _ 0#64 hki]
                  exact hinit k (by omega)
            · ftactic =>
                have hInitAll : PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β 0 0 rWs aWs :=
                  primalResOuterComp_of_init hrL haL hY Reg.hy (fun k => hinit k (by omega))
                have hmlP : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
                    out0 R ml := by
                  rw [hRl2Def] at hml; dsimp only [PuMem]; exact sep_cast hml (by dsimp only [grpMem]; ac_rfl)
                dsimp only
                fsplit_wp (pu_res_comp_wp (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hVal0 hNg0 hbetaL
                  hBetaFin hBoxFeas hInitAll hmlP hRetTrue)

#assert_std3 bwen_primal_upper_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
