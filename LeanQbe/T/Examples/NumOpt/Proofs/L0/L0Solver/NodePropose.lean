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

private def PropExpMem (probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (assignBs : List (BitVec 8)) (bW tW rW : List (BitVec 64))
    (Rng : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
    array64 betaPtr bW ⋆ array64 thetaPtr tW ⋆ array64 rPtr rW ⋆ Rng
private theorem prop_mem_equiv (probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (assignBs : List (BitVec 8)) (R : Mem 64 → Prop) :
    ∃ Rng : Mem 64 → Prop, ∀ (bW tW rW : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr bW ⋆ array64 thetaPtr tW ⋆ array64 rPtr rW ⋆ R) m0 ↔
      PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
        ps pb lam0Ws assignBs bW tW rW Rng m0 := by
  refine ⟨(if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun bW tW rW m0 => ?_⟩
  unfold ProbMem BwenProbMem BwenProbStruct.toWords PropExpMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)
private theorem wp_ld_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩
private theorem wp_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩
private theorem wp_ld_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i8 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array (t := i8) (by decide) hi hm, hk⟩
private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
private theorem wp_blocks_get_here {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} {ss : List (List Ty)}
    {b : Tup Val ts → Expr Val Cont rs} {bs : Blocks Val Cont rs ss}
    {xs : Tup Val ts} (h : wp Γ Q X (b xs) m) :
    wp Γ Q X ((Blocks.cons b bs).get Member.here xs) m := h
private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi
private theorem bv64_mul8_eq (j : BitVec 64) : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) := congrArg (base + ·) (bv64_mul8_eq j)
private theorem bv64_addr_i8 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (1 * j.toNat) := by
  rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
private theorem bv64_addr_zero (base : BitVec 64) : base = base + BitVec.ofNat 64 (8 * 0) := by
  simp
private theorem bv64_addr_col_row (base j nB i : BitVec 64) {n : Nat} (hPn : nB.toNat = n) :
    base + j * nB * 8#64 + i * 8#64 = base + BitVec.ofNat 64 (8 * (j.toNat * n + i.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hPn,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  congr 1
  rw [Nat.add_assoc, Nat.mul_add, Nat.mul_comm (j.toNat * n) 8, Nat.mul_comm i.toNat 8]
private theorem bv64_add1_of_lt {a : BitVec 64} {bound lim : Nat}
    (hlt : a.toNat < bound) (hb : bound ≤ lim) (hlim : lim < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) hlim)
private theorem bv32_add1_lt24 {sw : BitVec 32} (h : sw.toNat < 24) :
    (sw + 1#32).toNat = sw.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))
private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem col_row_lt {n p j i : Nat} (hj : j < p) (hi : i < n) : j * n + i < n * p := by
  rw [Nat.mul_comm n p]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (j * n))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hj)
private c0_subexpr! propCdSub from bwen_l0_vsolv_node_propose_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]
private theorem prop_cd_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr nBV pBV jInit iInit : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws bW thetaWs rW : List (BitVec 64)} {assignBs : List (BitVec 8)}
    {Rng : Mem 64 → Prop} {m2 : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hlamLen : lam0Ws.length = P.p) (hassLe : P.p ≤ assignBs.length)
    (hbLen : bW.length = P.p) (hthetaLen : thetaWs.length = P.n) (hrLen : rW.length = P.n)
    (hm2 : PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
      ps pb lam0Ws assignBs bW thetaWs rW Rng m2)
    (hQ : ∀ (betaWs' thetaWs' rWs' : List (BitVec 64)) (m' : Mem 64),
      betaWs'.length = P.p → thetaWs'.length = P.n → rWs'.length = P.n →
      PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
        ps pb lam0Ws assignBs betaWs' thetaWs' rWs' Rng m' → Q () m') :
    wp Γ Q X (propCdSub probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr nBV pBV jInit iInit)
      m2 := by
  subst hnBV hpBV
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2; have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpLen : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnLen : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoLen : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoLen : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiLen : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; clear hVal hL0Val
  unfold propCdSub
  refine wp_loop_inv (ts := [i64, i64, i32])
    (fun (_, _, sw, ()) m3 => sw.toNat ≤ 24 ∧ ∃ (bS rS : List (BitVec 64)),
      bS.length = P.p ∧ rS.length = P.n ∧
      PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
        ps pb lam0Ws assignBs bS thetaWs rS Rng m3)
    (fun (_, _, sw, ()) _ => 24 - sw.toNat)
    (fun Jt hJt => ?_) (fun Jt (_, _, sw, ()) m3 hinv3 ih3 => ?_)
  · fsteps_straight
    exact hJt (jInit, iInit, 0#32, ()) m2 ⟨Nat.zero_le _, bW, rW, hbLen, hrLen, hm2⟩
  · rcases hinv3 with ⟨hswLe, bS, rS, hbSL, hrSL, hm3⟩; fsteps_straight; fguard => hswLt _
    · refine wp_loop_inv (ts := [i64, i64])
        (fun (j, _, ()) m4 => j.toNat ≤ P.p ∧ ∃ (bJ rJ : List (BitVec 64)),
          bJ.length = P.p ∧ rJ.length = P.n ∧
          PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
            ps pb lam0Ws assignBs bJ thetaWs rJ Rng m4)
        (fun (j, _, ()) _ => P.p - j.toNat)
        (fun Jt hJt => ?_) (fun Jt (j, _, ()) m4 hinv4 ih4 => ?_)
      · fsteps_straight; exact hJt (0#64, _, ()) m3 ⟨Nat.zero_le _, bS, rS, hbSL, hrSL, hm3⟩
      · rcases hinv4 with ⟨hjLe4, bJ, rJ, hbJL, hrJL, hm4⟩; fsteps_straight; fguard => hjLtBv _
        · have hjLt4 : j.toNat < P.p := hPp ▸ hjLtBv
          have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
            bv64_add1_of_lt hjLt4 hPpMax (by decide)
          have hm4U := hm4; unfold PropExpMem at hm4U; fsteps_straight
          refine wp_ld_i8 assignPtr assignBs j.toNat (fperm% hm4U)
            (bv64_addr_i8 _ _) (Nat.lt_of_lt_of_le hjLt4 hassLe) ?_
          fsteps_straight; c0_hstep; fsteps_straight
          have hJloop : ∀ (iVal : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
              bU.length = P.p → rU.length = P.n →
              PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
                ps pb lam0Ws assignBs bU thetaWs rU Rng mU → J (iVal, ()) mU := by
            intro iVal bU rU mU hbU hrU hmU
            apply hJ (iVal, ()) mU; apply wp_blocks_get_here; fsteps_straight
            refine ih4 (j + 1#64, iVal, ()) mU
              (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt4)
              ⟨by rw [hj1]; exact hjLt4, bU, rU, hbU, hrU, hmU⟩
          clear hJ; fguard => _ _
          · fsteps_straight
            refine wp_ld_i64_eq probPtr _ 3 ps.pX (fperm% hm4U) rfl (list_lt 13 rfl (by decide))
              rfl ?_
            fsteps_straight
            refine wp_loop_inv_same (ts := [i64, f64, f64]) (fun (i, _, _, ()) => i.toNat ≤ P.n)
              (fun (i, _, _, ()) => P.n - i.toNat)
              (fun Jt hJt => ?_) (fun Jt (i, x2, xr, ()) hiLe5 ih5 => ?_)
            · fsteps_straight; exact hJt (0#64, 0#64, 0#64, ()) (Nat.zero_le _)
            · fsteps_straight; fguard => hiLtBv _
              · have hiLt : i.toNat < P.n := hPn ▸ hiLtBv
                have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                  bv64_add1_of_lt hiLt hPnMax (by decide)
                fsteps_straight
                refine wp_ld_f64 ps.pX pb.xWs (j.toNat * P.n + i.toNat) (fperm% hm4U)
                  (bv64_addr_col_row ps.pX j ps.n i hPn)
                  (list_lt (P.n * P.p) hXLen (col_row_lt hjLt4 hiLt)) ?_
                fsteps_straight; refine wp_ld_f64 rPtr rJ i.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                  (list_lt P.n hrJL hiLt) ?_
                fsteps_straight; exact ih5 (i + 1#64, _, _, ())
                  (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
                  (by dsimp only; rw [hi1]; exact hiLt)
              · fsteps_straight
                refine wp_ld_i64_eq probPtr _ 7 ps.pRho (fperm% hm4U) rfl
                  (list_lt 13 rfl (by decide)) rfl ?_
                fsteps_straight
                refine wp_ld_f64 ps.pRho pb.rhoWs j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                  (list_lt P.p hRhoLen hjLt4) ?_
                fsteps_straight; c0_hstep; fsteps_straight
                have hJcurv : ∀ (iVal : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
                    bU.length = P.p → rU.length = P.n →
                    PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
                      ps pb lam0Ws assignBs bU thetaWs rU Rng mU → J (iVal, ()) mU := by
                  intro iVal bU rU mU hbU hrU hmU
                  apply hJ (iVal, ()) mU; apply wp_blocks_get_here; fsteps_straight
                  exact hJloop iVal bU rU mU hbU hrU hmU
                clear hJ; fguard => _ _
                · fsteps_straight; fguard => _ _
                  · fsteps_straight
                    refine wp_ld_f64 betaPtr bJ j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                      (list_lt P.p hbJL hjLt4) ?_
                    fsteps_straight; refine wp_ld_i64_eq probPtr _ 5 ps.pLamPos (fperm% hm4U) rfl
                      (list_lt 13 rfl (by decide)) rfl ?_
                    fsteps_straight
                    refine wp_ld_f64 ps.pLamPos pb.lpWs j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                      (list_lt P.p hLpLen hjLt4) ?_
                    fsteps_straight; refine wp_ld_i64_eq probPtr _ 6 ps.pLamNeg (fperm% hm4U) rfl
                      (list_lt 13 rfl (by decide)) rfl ?_
                    fsteps_straight
                    refine wp_ld_f64 ps.pLamNeg pb.lnWs j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                      (list_lt P.p hLnLen hjLt4) ?_
                    fsteps_straight; c0_hstep; fsteps_straight
                    have hJxunc : ∀ xunc : BitVec 64, J (xunc, ()) m4 := fun xunc => by
                      apply hJ (xunc, ()) m4; apply wp_blocks_get_here; fsteps_straight
                      c0_hstep; fsteps_straight
                      have hJlo : ∀ z0 : BitVec 64, J (z0, ()) m4 := fun z0 => by
                        apply hJ (z0, ()) m4; apply wp_blocks_get_here; fsteps_straight
                        c0_hstep; fsteps_straight
                        have hJz1 : ∀ z1 : BitVec 64, J (z1, ()) m4 := fun z1 => by
                          apply hJ (z1, ()) m4; apply wp_blocks_get_here; fsteps_straight
                          c0_hstep; fsteps_straight
                          have hJbnew : ∀ bnew : BitVec 64, J (bnew, ()) m4 := fun bnew => by
                            apply hJ (bnew, ()) m4; apply wp_blocks_get_here; fsteps_straight
                            c0_hstep; fsteps_straight
                            have hJupd : ∀ (iVal : BitVec 64) (bU rU : List (BitVec 64))
                                (mU : Mem 64), bU.length = P.p → rU.length = P.n →
                                PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
                                  ps pb lam0Ws assignBs bU thetaWs rU Rng mU →
                                J (iVal, ()) mU := by
                              intro iVal bU rU mU hbU hrU hmU
                              apply hJ (iVal, ()) mU; apply wp_blocks_get_here; fsteps_straight
                              exact hJcurv iVal bU rU mU hbU hrU hmU
                            clear hJ; fguard => _ _
                            · fsteps_straight; fguard => _ _
                              · fsteps_straight
                                refine wp_st_f64 betaPtr bJ j.toNat (fperm% hm4U)
                                  (bv64_addr_idx _ _) (list_lt P.p hbJL hjLt4) fun m4' hm4' => ?_
                                have hm4'P : PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr
                                    rPtr ps pb lam0Ws assignBs (bJ.set j.toNat bnew) thetaWs rJ
                                    Rng m4' := by
                                  unfold PropExpMem; exact fperm% hm4'
                                fsteps_straight; refine wp_loop_inv (ts := [i64])
                                  (fun (iR, ()) mR => iR.toNat ≤ P.n ∧ ∃ rU : List (BitVec 64),
                                    rU.length = P.n ∧
                                    PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
                                      ps pb lam0Ws assignBs (bJ.set j.toNat bnew) thetaWs rU
                                      Rng mR)
                                  (fun (iR, ()) _ => P.n - iR.toNat)
                                  (fun JtR hJtR => ?_) (fun JtR (iR, ()) mR hinvR ihR => ?_)
                                · fsteps_straight
                                  exact hJtR (0#64, ()) m4' ⟨Nat.zero_le _, rJ, hrJL, hm4'P⟩
                                · rcases hinvR with ⟨hiRL, rU, hrUL, hmR⟩
                                  fsteps_straight; fguard => hiRLtBv _
                                  · have hiRLt : iR.toNat < P.n := hPn ▸ hiRLtBv
                                    have hiR1 : (iR + 1#64).toNat = iR.toNat + 1 :=
                                      bv64_add1_of_lt hiRLt hPnMax (by decide)
                                    have hmRU := hmR; unfold PropExpMem at hmRU; fsteps_straight
                                    refine wp_ld_f64 rPtr rU iR.toNat (fperm% hmRU)
                                      (bv64_addr_idx _ _) (list_lt P.n hrUL hiRLt) ?_
                                    fsteps_straight
                                    refine wp_ld_f64 ps.pX pb.xWs (j.toNat * P.n + iR.toNat)
                                      (fperm% hmRU) (bv64_addr_col_row ps.pX j ps.n iR hPn)
                                      (list_lt (P.n * P.p) hXLen (col_row_lt hjLt4 hiRLt)) ?_
                                    fsteps_straight
                                    refine wp_st_f64 rPtr rU iR.toNat (fperm% hmRU)
                                      (bv64_addr_idx _ _) (list_lt P.n hrUL hiRLt)
                                      fun mR' hmR' => ?_
                                    fsteps_straight; exact ihR (iR + 1#64, ()) mR'
                                      (by dsimp only; rw [hiR1]; exact nat_sub_succ_lt hiRLt)
                                      ⟨by rw [hiR1]; exact hiRLt, rU.set iR.toNat r,
                                        by rw [List.length_set]; exact hrUL,
                                        by unfold PropExpMem; exact fperm% hmR'⟩
                                  · exact hJupd _ (bJ.set j.toNat bnew) rU mR
                                      (by rw [List.length_set]; exact hbJL) hrUL hmR
                              · exact hJupd _ bJ rJ m4 hbJL hrJL hm4
                            · exact hJupd _ bJ rJ m4 hbJL hrJL hm4
                          clear hJ; fguard => _ _
                          · fsteps_straight; fguard => _ _
                            · c0_hstep; fsteps_straight
                              have hJpen : ∀ pen1 : BitVec 64, J (pen1, ()) m4 := fun pen1 => by
                                apply hJ (pen1, ()) m4; apply wp_blocks_get_here; fsteps_straight
                                refine wp_ld_f64 lam0Ptr lam0Ws j.toNat (fperm% hm4U)
                                  (bv64_addr_idx _ _) (list_lt P.p hlamLen hjLt4) ?_
                                fsteps_straight; c0_hstep; fsteps_straight
                                have hJo : ∀ v : BitVec 64, J (v, ()) m4 := fun v => by
                                  apply hJ (v, ()) m4; apply wp_blocks_get_here; fsteps_straight
                                  exact hJbnew v
                                clear hJ; fguard => _ _
                                · fsteps_straight; exact hJo _
                                · fsteps_straight; exact hJo _
                              clear hJ; fguard => _ _
                              · fsteps_straight; exact hJpen _
                              · fsteps_straight; exact hJpen _
                            · fsteps_straight; exact hJbnew _
                          · fsteps_straight; exact hJbnew _
                        clear hJ
                        refine wp_ld_i64_eq probPtr _ 9 ps.pHi (fperm% hm4U) rfl
                          (list_lt 13 rfl (by decide)) rfl ?_
                        fsteps_straight
                        refine wp_ld_f64 ps.pHi pb.hiWs j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                          (list_lt P.p hHiLen hjLt4) ?_
                        fsteps_straight; fguard => _ _
                        · fsteps_straight
                          refine wp_ld_i64_eq probPtr _ 9 ps.pHi (fperm% hm4U) rfl
                            (list_lt 13 rfl (by decide)) rfl ?_
                          fsteps_straight
                          refine wp_ld_f64 ps.pHi pb.hiWs j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                            (list_lt P.p hHiLen hjLt4) ?_
                          fsteps_straight; exact hJz1 _
                        · fsteps_straight; exact hJz1 _
                      clear hJ
                      refine wp_ld_i64_eq probPtr _ 8 ps.pLo (fperm% hm4U) rfl
                        (list_lt 13 rfl (by decide)) rfl ?_
                      fsteps_straight
                      refine wp_ld_f64 ps.pLo pb.loWs j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                        (list_lt P.p hLoLen hjLt4) ?_
                      fsteps_straight; fguard => _ _
                      · fsteps_straight
                        refine wp_ld_i64_eq probPtr _ 8 ps.pLo (fperm% hm4U) rfl
                          (list_lt 13 rfl (by decide)) rfl ?_
                        fsteps_straight
                        refine wp_ld_f64 ps.pLo pb.loWs j.toNat (fperm% hm4U) (bv64_addr_idx _ _)
                          (list_lt P.p hLoLen hjLt4) ?_
                        fsteps_straight; exact hJlo _
                      · fsteps_straight; exact hJlo _
                    clear hJ; fguard => _ _
                    · fsteps_straight; exact hJxunc _
                    · c0_hstep; fsteps_straight
                      have hJx2 : ∀ v : BitVec 64, J (v, ()) m4 := fun v => by
                        apply hJ (v, ()) m4; apply wp_blocks_get_here; fsteps_straight
                        exact hJxunc v
                      clear hJ; fguard => _ _
                      · fsteps_straight; exact hJx2 _
                      · fsteps_straight; exact hJx2 _
                  · exact hJcurv _ bJ rJ m4 hbJL hrJL hm4
                · exact hJcurv _ bJ rJ m4 hbJL hrJL hm4
          · exact hJloop _ bJ rJ m4 hbJL hrJL hm4
        · fsteps_straight; have hsw1 : (sw + 1#32).toNat = sw.toNat + 1 := bv32_add1_lt24 hswLt
          exact ih3 (_, _, sw + 1#32, ()) m4
            (by dsimp only; rw [hsw1]; exact nat_sub_succ_lt hswLt)
            ⟨by rw [hsw1]; exact hswLt, bJ, rJ, hbJL, hrJL, hm4⟩
    · refine wp_loop_inv (ts := [i64])
        (fun (i, ()) m5 => i.toNat ≤ P.n ∧ ∃ tW : List (BitVec 64), tW.length = P.n ∧
          PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
            ps pb lam0Ws assignBs bS tW rS Rng m5)
        (fun (i, ()) _ => P.n - i.toNat)
        (fun Jt hJt => ?_) (fun Jt (i, ()) m5 hinv5 ih5 => ?_)
      · fsteps_straight; exact hJt (0#64, ()) m3 ⟨Nat.zero_le _, thetaWs, hthetaLen, hm3⟩
      · rcases hinv5 with ⟨hiLe5, tW, htWL, hm5⟩; fsteps_straight; fguard => hiLtBv _
        · have hiLt : i.toNat < P.n := hPn ▸ hiLtBv
          have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
            bv64_add1_of_lt hiLt hPnMax (by decide)
          have hm5U := hm5; unfold PropExpMem at hm5U; fsteps_straight
          refine wp_ld_f64 rPtr rS i.toNat (fperm% hm5U) (bv64_addr_idx _ _)
            (list_lt P.n hrSL hiLt) ?_
          fsteps_straight; refine wp_st_f64 thetaPtr tW i.toNat (fperm% hm5U) (bv64_addr_idx _ _)
            (list_lt P.n htWL hiLt) fun m5' hm5' => ?_
          fsteps_straight
          exact ih5 (i + 1#64, ()) m5' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
            ⟨by rw [hi1]; exact hiLt, tW.set i.toNat (rS[i.toNat]'(list_lt P.n hrSL hiLt)),
              by rw [List.length_set]; exact htWL, by unfold PropExpMem; exact fperm% hm5'⟩
        · fsteps_straight; exact hQ bS tW rS m5 hbSL htWL hrSL hm5

public theorem bwen_l0_vsolv_node_propose_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0VsolvNodeProposeSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_node_propose_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, betaPtr, thetaPtr, rPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaWs, thetaWs, rWs, assignBs, R, hm, hVal, hL0Val,
      hlamLen, hassLen, _, hbetaLen, hthetaLen, hrLen, hQ⟩
  unfold Func.wp bwen_l0_vsolv_node_propose_body; have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1; have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Rng, hEq⟩ :=
    prop_mem_equiv probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr ps pb lam0Ws assignBs R
  have hm0 := (hEq betaWs thetaWs rWs mem).mp hm; have hm0U := hm0; unfold PropExpMem at hm0U
  fsteps_straight; refine wp_ld_i64_eq probPtr _ 0 ps.n (fperm% hm0U) (bv64_addr_zero _)
    (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq probPtr _ 1 ps.p (fperm% hm0U) rfl (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight; refine wp_loop_inv (ts := [i64])
    (fun (j, ()) m1 => j.toNat ≤ P.p ∧ ∃ bW : List (BitVec 64), bW.length = P.p ∧
      PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
        ps pb lam0Ws assignBs bW thetaWs rWs Rng m1)
    (fun (j, ()) _ => P.p - j.toNat)
    (fun Jt hJt => ?_) (fun Jt (j, ()) m1 hinv1 ih1 => ?_)
  · fsteps_straight; exact hJt (0#64, ()) mem ⟨Nat.zero_le _, betaWs, hbetaLen, hm0⟩
  · rcases hinv1 with ⟨hjLe, bW, hbLen, hm1⟩; fsteps_straight; fguard => hjLtBv _
    · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
      have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_of_lt hjLt hPpMax (by decide)
      have hm1U := hm1; unfold PropExpMem at hm1U; fsteps_straight
      refine wp_st_f64 betaPtr bW j.toNat (fperm% hm1U) (bv64_addr_idx _ _)
        (list_lt P.p hbLen hjLt) fun m1' hm1' => ?_
      fsteps_straight
      exact ih1 (j + 1#64, ()) m1' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨by rw [hj1]; exact hjLt, bW.set j.toNat 0#64, by rw [List.length_set]; exact hbLen,
          by unfold PropExpMem; exact fperm% hm1'⟩
    · fsteps_straight
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) m2 => i.toNat ≤ P.n ∧ ∃ rW : List (BitVec 64), rW.length = P.n ∧
          PropExpMem probPtr lam0Ptr assignPtr betaPtr thetaPtr rPtr
            ps pb lam0Ws assignBs bW thetaWs rW Rng m2)
        (fun (i, ()) _ => P.n - i.toNat)
        (fun Jt hJt => ?_) (fun Jt (i, ()) m2 hinv2 ih2 => ?_)
      · fsteps_straight; exact hJt (0#64, ()) m1 ⟨Nat.zero_le _, rWs, hrLen, hm1⟩
      · rcases hinv2 with ⟨hiLe, rW, hrL, hm2⟩; fsteps_straight; fguard => hiLtBv _
        · have hiLt : i.toNat < P.n := hPn ▸ hiLtBv
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_of_lt hiLt hPnMax (by decide)
          have hm2U := hm2; unfold PropExpMem at hm2U; fsteps_straight
          refine wp_ld_i64_eq probPtr _ 4 ps.pY (fperm% hm2U) rfl
            (list_lt 13 rfl (by decide)) rfl ?_
          fsteps_straight; refine wp_ld_f64 ps.pY pb.yWs i.toNat (fperm% hm2U) (bv64_addr_idx _ _)
            (list_lt P.n hYLen hiLt) ?_
          fsteps_straight; refine wp_st_f64 rPtr rW i.toNat (fperm% hm2U) (bv64_addr_idx _ _)
            (list_lt P.n hrL hiLt) fun m2' hm2' => ?_
          fsteps_straight
          exact ih2 (i + 1#64, ()) m2' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
            ⟨by rw [hi1]; exact hiLt, rW.set i.toNat (pb.yWs[i.toNat]'(list_lt P.n hYLen hiLt)),
              by rw [List.length_set]; exact hrL, by unfold PropExpMem; exact fperm% hm2'⟩
        · exact prop_cd_wp hVal hL0Val rfl rfl hlamLen hassLen hbLen hthetaLen hrL hm2
            fun b' t' r' m' hb' ht' hr' hm' =>
              hQ b' t' r' m' hb' ht' hr' ((hEq b' t' r' m').mpr hm')

#assert_std3 bwen_l0_vsolv_node_propose_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodePropose
