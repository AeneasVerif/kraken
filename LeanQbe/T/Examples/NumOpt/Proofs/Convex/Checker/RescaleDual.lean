/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Checker.RescaleDual`: WP Proofs for Dual Rescaling (`<= std3`)

Verifies memory safety, termination, and duality soundness for the 3-function C0 decomposition of
`bwen_rescale_dual_for_beta`:
1. `bwen_rescale_kaczmarz_project_wp` (Phase 1: cyclic Kaczmarz half-space projection).
2. `bwen_rescale_compute_alpha_wp` (Phase 2: certified maximal feasible scaling factor `alpha`).
3. `bwen_rescale_dual_for_beta_wp` (orchestrator: copy `r`, project, compute `alpha`, scale, retry
   `bwen_dual_lower` up to 6× with ULP nudge, guaranteed-feasible `theta = 0` fallback).
4. `bwen_rescale_dual_wp` (`beta = NULL` wrapper).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Shared Helper Heap Views & Call Framing Wrappers -/

private theorem take_drop_len {α : Type} (xs : List α) {o n : Nat} (h : o + n ≤ xs.length) :
    ((xs.drop o).take n).length = n := by
  rw [List.length_take_of_le]
  rw [List.length_drop]; exact Nat.le_sub_of_add_le' h

private theorem effNg_le_maxDim (P : UnifiedProb) : P.effNg ≤ bwenMaxDim := by
  unfold UnifiedProb.effNg; split
  · exact Nat.le_trans P.hp.1 P.hp.2
  · exact Nat.le_trans P.hng P.hp.2

private theorem step64_bv {i b : BitVec 64} (hlt : i.toNat < b.toNat)
    (hb : b.toNat ≤ bwenMaxDim) :
    b.toNat - (i + 1).toNat < b.toNat - i.toNat ∧ (i + 1).toNat ≤ b.toNat := by
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) (by decide))
  exact ⟨hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hi1 ▸ hlt⟩

private theorem step64_nat {i : BitVec 64} {n : Nat} (hlt : i.toNat < n)
    (hn : n ≤ bwenMaxDim) :
    n - (i + 1).toNat < n - i.toNat ∧ (i + 1).toNat ≤ n := by
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.le_trans hlt hn) (by decide))
  exact ⟨hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hi1 ▸ hlt⟩

private theorem step32_nat {x : BitVec 32} {b : Nat} (hlt : x.toNat < b) (hb : b ≤ 100) :
    b - (x + 1).toNat < b - x.toNat ∧ (x + 1).toNat ≤ b := by
  have hx1 : (x + 1).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) (by decide))]
  exact ⟨hx1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hx1 ▸ hlt⟩

/-- Shared 3-pointer heap invariant for `bwen_rescale_kaczmarz_project` and
`bwen_rescale_compute_alpha`. -/
private def HelperMem (probPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def HelperInv (probPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
    (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (thetaWsL : List (BitVec 64)) (outL : BwenCertOutStruct),
    thetaWsL.length = P.n ∧
    HelperMem probPtr thetaOutPtr outPtr ps pb thetaWsL outL R ml

private def AlphaInv (probPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ outL : BwenCertOutStruct, HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R ml

private def RescaleMem (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def RescaleInv (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
    (betaWs rWs : List (BitVec 64)) (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (thetaWsL : List (BitVec 64)) (outL : BwenCertOutStruct),
    thetaWsL.length = P.n ∧
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWsL outL R ml

private theorem helper_view_hdr {probPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) :
    ∃ R', (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ Shield R') m :=
  probMem_view_hdr (F := array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)
    (by unfold HelperMem at hm; exact sep_cast hm (by fperm))

private theorem helper_view_coord {probPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
        outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 thetaOutPtr thetaWs ⋆ R)) m := by
  unfold HelperMem ProbMem BwenProbMem BwenProbStruct.toWords
    BwenCertOutMem BwenCertOutStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by fperm)

private theorem helper_view_y_theta {probPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pY pb.yWs ⋆ array64 thetaOutPtr thetaWs ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold HelperMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by fperm)

private def HelperColRest (probPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (j : BitVec 64)
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    BwenCertOutMem outPtr outL ⋆ R)

private theorem helper_view_col_theta {probPtr thetaOutPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
      array64 thetaOutPtr thetaWs ⋆
      HelperColRest probPtr outPtr ps pb P j outL R) m := by
  rw [col_addr_eq hVal hj]
  unfold HelperMem ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  unfold HelperColRest Shield; exact sep_cast hm (by fperm)

private theorem helper_of_col_theta {probPtr thetaOutPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
      array64 thetaOutPtr thetaWs' ⋆
      HelperColRest probPtr outPtr ps pb P j outL R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs' outL R m := by
  rw [col_addr_eq hVal hj] at hm
  unfold HelperColRest Shield at hm
  unfold HelperMem ProbMem
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)]
  exact sep_cast hm (by fperm)

private theorem iv_dot_helper_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    {probPtr thetaOutPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaOutPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out' R m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  let restOut := Shield (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
    array64 (outPtr + 48#64) [out0.certified, out0.screenedCount, out0.errCode])
  have hmDot : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ restOut ⋆ R)) m := by
    unfold HelperMem at hm; rw [bwenCertOutMem_split_tmp] at hm
    dsimp only [restOut]; exact sep_cast hm (by fperm)
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    out0.tmp_lo, out0.tmp_hi,
    ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ restOut ⋆ R,
    hmDot, ?_, ?_, ?_, ?_, ?_⟩
  · intro mR hmR
    exact ⟨probMem_col_slice (R := array64 thetaOutPtr thetaWs ⋆ restOut ⋆ R)
        (sep_cast hmR (by fperm)) hVal hj,
      ⟨ProbMem probPtr ps pb ⋆ restOut ⋆ R, sep_cast hmR (by fperm)⟩⟩
  · exact (take_drop_len pb.xWs hfit).trans hPn.symm
  · exact hthetaL.trans hPn.symm
  · exact hPn.symm ▸ Nat.lt_of_le_of_lt hnM (by decide)
  · intro ok lo' hi' m' hm' _
    have hmRe : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs
        { out0 with tmp_lo := lo', tmp_hi := hi' } R m' := by
      unfold HelperMem; rw [← bwenCertOutMem_join_tmp outPtr out0 lo' hi']
      dsimp only [restOut] at hm'; exact sep_cast hm' (by fperm)
    exact hk ok { out0 with tmp_lo := lo', tmp_hi := hi' } m' hmRe

private theorem group_is_pure_helper_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    {probPtr thetaOutPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, g0, g1, ()))
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hk : ∀ ok : Bool, wp Γ Q X (k (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args k) m := by
  refine head_wp_call hargs ?_
  refine hPure _ m _ X ⟨ps, pb, P,
    array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R,
    by unfold HelperMem at hm; exact sep_cast hm (by fperm),
    hVal, hg01, hg1p, fun ok _ => hk ok⟩

private theorem sgl_bisect_helper_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBisect : Γ.Has "bwen_sgl_bisect_alpha" bwenSglBisectAlphaSpec)
    {probPtr thetaOutPtr outPtr g curAlpha : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, f64, i64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, g, thetaOutPtr, curAlpha, outPtr, ()))
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (aOut : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
      HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out' R m' →
      wp Γ Q X (k (aOut, ())) m') :
    wp Γ Q X (Expr.call "bwen_sgl_bisect_alpha" args k) m := by
  refine head_wp_call hargs ?_
  refine hBisect _ m _ X ⟨ps, pb, P, thetaWs, out0, R,
    by unfold HelperMem at hm; exact sep_cast hm (by fperm),
    hVal, hg, hthetaL, fun aOut out' m' hm' =>
      hk aOut out' m' (by unfold HelperMem; exact sep_cast hm' (by fperm))⟩

private theorem rescale_view_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem at hm; unfold Shield; exact sep_cast hm (by fperm)

private theorem rescale_of_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold Shield at hm; unfold RescaleMem; exact sep_cast hm (by fperm)

private theorem rescale_view_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold RescaleMem at hm; unfold Shield; exact sep_cast hm (by fperm)

private theorem rescale_of_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold Shield at hm; unfold RescaleMem; exact sep_cast hm (by fperm)

private theorem rescale_view_out {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (cell64 (outPtr + 64#64) outL.errCode ⋆
      Shield (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
          outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount] ⋆
        ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ R)) m := by
  unfold RescaleMem BwenCertOutMem BwenCertOutStruct.toWords at hm
  have hsp := array64_split_at outPtr
    [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
     outL.certified, outL.screenedCount, outL.errCode] 8 (by simp)
  rw [hsp] at hm
  change (((ProbMem probPtr ps pb ⋆
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs)) ⋆
    array64 rPtr rWs) ⋆ array64 thetaOutPtr thetaWs ⋆
    (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
        outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount] ⋆
      (cell64 (outPtr + 64#64) outL.errCode ⋆ emp)) ⋆ R) m at hm
  simp only [sep_emp] at hm
  unfold Shield; exact sep_cast hm (by fperm)

private theorem dual_lower_rescale_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerSpec)
    {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, betaPtr, thetaOutPtr, outPtr, ()))
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R m)
    (hVal : ValidatedProb ps pb P)
    (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out' R m' →
      (ok = true →
        f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        ∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "bwen_dual_lower" args k) m := by
  refine head_wp_call hargs ?_
  refine hDual _ m _ X ⟨ps, pb, P, betaWs, thetaWs, out0, array64 rPtr rWs ⋆ R,
    by unfold RescaleMem at hm; exact sep_cast hm (by fperm),
    hVal, hbetaL, hthetaL, fun ok out' m' hpost hok =>
      hk ok out' m' (by unfold RescaleMem; exact sep_cast hpost.2.2.2.2.2 (by fperm)) hok⟩

/-! ## 2. Phase 1: `bwen_rescale_kaczmarz_project_wp` -/

/-- `bwen_rescale_kaczmarz_project` satisfies `bwenRescaleKaczmarzProjectSpec`. -/
public theorem bwen_rescale_kaczmarz_project_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec) :
    ∀ xs m Q X, bwenRescaleKaczmarzProjectSpec xs m Q X →
      Func.wp Γ bwen_rescale_kaczmarz_project_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, out0, R, hm, hVal, hthetaL, hQ⟩
  dsimp only [Func.wp, bwen_rescale_kaczmarz_project_body]
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heffE := valid_effNg hVal
  have hm0 : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 R mem := hm
  obtain ⟨_, hHdr0⟩ := helper_view_hdr hm0
  clear hm
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ng : BitVec 64) => ng.toNat = P.effNg)
    · fsteps_nogrp
      ftactic =>
        have hngEq : ng.toNat = P.effNg := by assumption
        have hngLeM : ng.toNat ≤ bwenMaxDim := hngEq ▸ effNg_le_maxDim P
        refine wp_loop_inv_same (ts := [.bool, i64])
          (fun (_, g, ()) => g.toNat ≤ ng.toNat)
          (fun (_, g, ()) => ng.toNat - g.toNat)
          (fun J2 hJ2 => ?_) (fun J2 (hasZero, g, ()) hinv2 ih2 => ?_)
        · sym => fsteps; tactic => exact Nat.zero_le _
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have hgLt : g.toNat < P.effNg := Nat.lt_of_lt_of_eq (by assumption) hngEq
                refine wp_bwen_grp_all
                  (F := array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R)
                  (by unfold HelperMem at hm0; exact sep_cast hm0 (by fperm))
                  hVal hgLt fun _ g0 _ g1 _ kd _ gw hg01 hg1p => ?_
                have hC := helper_view_coord hm0
                clear hHdr0
                sym =>
                  fjoin_same
                  · fsteps
                    · tactic => exact (step64_bv (by assumption) hngLeM).1
                    · tactic => exact (step64_bv (by assumption) hngLeM).2
                  · fjoin0_same
                    · ftactic =>
                        refine wp_loop_inv_same (ts := [.bool, i64])
                          (fun (_, j, ()) => j.toNat ≤ g1.toNat)
                          (fun (_, j, ()) => g1.toNat - j.toNat)
                          (fun J3 hJ3 => ?_) (fun J3 (hz3, j, ()) hinv3 ih3 => ?_)
                        · sym => fsteps; tactic => exact hg01
                        · sym =>
                            fsteps_nogrp
                            · fjoin_same
                              · fsteps
                                · tactic =>
                                    exact (step64_bv (by assumption) (Nat.le_trans hg1p hpM)).1
                                · tactic =>
                                    exact (step64_bv (by assumption) (Nat.le_trans hg1p hpM)).2
                              · fsteps_nogrp
                                fjoin_same
                                fjoin0_same
                                · fsteps
                                · fsteps
                    · fsteps
            · -- Exit scan loop: `if (has_zero_lam_unb)`
              fjoin! (fun (_ : Tup Val [i64]) ml3 =>
                HelperInv probPtr thetaOutPtr outPtr ps pb P R ml3)
              · fsteps
                tactic =>
                  rename_i _ ml3 hInv3
                  rcases hInv3 with ⟨thF, outF, hthF, hmF⟩
                  exact hQ thF outF ml3 hthF hmF
              · fsteps_nogrp
                · ftactic =>
                    clear J2 ih2 hinv2 hHdr0
                    refine wp_while_break_state (brkTs := [i64, i32]) (lpTs := [i64, i32])
                      (fun x => x) (fun _ mlB => HelperInv probPtr thetaOutPtr outPtr ps pb P R mlB)
                      (fun x => x) (fun (_, sw, ()) => 24 - sw.toNat)
                      (fun (_, sw, ()) ml4 => sw.toNat ≤ 24 ∧
                        HelperInv probPtr thetaOutPtr outPtr ps pb P R ml4)
                      (fun B bst mlB hB => ?_)
                      (fun B L (g4, sw, ()) ml4 hB ih4 hinv4 => ?_)
                      (fun B L hB hL => ?_)
                    · sym => fsteps; tactic => exact hB
                    · rcases hinv4 with ⟨hswLe, hInv4⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hswLt : sw.toNat < 24 := by assumption
                            refine wp_loop_inv (ts := [i64, .bool])
                              (fun (g5, _, ()) ml5 => g5.toNat ≤ ng.toNat ∧
                                HelperInv probPtr thetaOutPtr outPtr ps pb P R ml5)
                              (fun (g5, _, ()) _ => ng.toNat - g5.toNat)
                              (fun J5 hJ5 => ?_) (fun J5 (g5, anyViol, ()) ml5 hinv5 ih5 => ?_)
                            · sym => fsteps; tactic => exact ⟨Nat.zero_le _, hInv4⟩
                            · rcases hinv5 with ⟨hg5Le, th5, out5, hth5, hm5⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hg5Lt : g5.toNat < P.effNg :=
                                      Nat.lt_of_lt_of_eq (by assumption) hngEq
                                    refine wp_bwen_grp_all
                                      (F := array64 thetaOutPtr th5 ⋆
                                        BwenCertOutMem outPtr out5 ⋆ R)
                                      (by unfold HelperMem at hm5; exact sep_cast hm5 (by fperm))
                                      hVal hg5Lt fun _ g0 _ g1 _ kd _ gw hg01 hg1p => ?_
                                    sym =>
                                      fjoin! (fun (_ : Tup Val [.bool]) ml6 =>
                                        HelperInv probPtr thetaOutPtr outPtr ps pb P R ml6)
                                      · fsteps
                                        · tactic => exact (step64_bv (by assumption) hngLeM).1
                                        · tactic =>
                                            exact ⟨(step64_bv (by assumption) hngLeM).2,
                                              by assumption⟩
                                      · fjoin0_same
                                        · ftactic => exact (by
  refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [.bool, i64])
    (fun x => x) (fun _ mlB6 => HelperInv probPtr thetaOutPtr outPtr ps pb P R mlB6)
    (fun x => x) (fun (_, j6, ()) => g1.toNat - j6.toNat)
    (fun (_, j6, ()) ml6 => j6.toNat ≤ g1.toNat ∧
      HelperInv probPtr thetaOutPtr outPtr ps pb P R ml6)
    (fun B6 bst6 mlB6 hB6 => ?_)
    (fun B6 L6 (av6, j6, ()) ml6 hB6 ih6 hinv6 => ?_)
    (fun B6 L6 hB6 hL6 => ?_)
  · sym => fsteps; tactic => exact hB6
  · rcases hinv6 with ⟨hj6Le, th6, out6, hth6, hm6⟩
    have hC6 := helper_view_coord hm6
    sym =>
      fsteps_nogrp
      · fjoin! (fun (_ : Tup Val [.bool]) ml6' =>
          HelperInv probPtr thetaOutPtr outPtr ps pb P R ml6')
        · fsteps
          · tactic => exact (step64_bv (by assumption) (Nat.le_trans hg1p hpM)).1
          · tactic =>
              exact ⟨(step64_bv (by assumption) (Nat.le_trans hg1p hpM)).2, by assumption⟩
        · fsteps_nogrp
          · fjoin_same
            · fsteps_nogrp
              fjoin_same
              · fsteps_nogrp
                fjoin! (fun (_ : Tup Val [.bool]) ml6u =>
                  HelperInv probPtr thetaOutPtr outPtr ps pb P R ml6u)
                · fsteps; tactic => exact by assumption
                · fjoin0_same
                  · fsteps_nogrp
                    ftactic =>
                      have hj6Lt : j6.toNat < g1.toNat := by assumption
                      have hj6p : j6.toNat < P.p := Nat.lt_of_lt_of_le hj6Lt hg1p
                      refine iv_dot_helper_wp hDot rfl hm6 hVal hj6p hth6
                        fun ok6 out7 m7 hm7 => ?_
                      have hC7 := helper_view_coord hm7
                      clear hC6
                      sym =>
                        fsteps_nogrp
                        · fjoin_same
                          · fsteps_nogrp
                            fjoin_same
                            · fjoin! (fun (_ : Tup Val [.bool]) mlS =>
                                HelperInv probPtr thetaOutPtr outPtr ps pb P R mlS)
                              · fsteps; tactic => exact by assumption
                              · fsteps_nogrp
                                · ftactic =>
                                    have hCT7 := helper_view_col_theta hm7 hVal hj6p
                                    have hColL :
                                        ((pb.xWs.drop (j6.toNat * P.n)).take P.n).length = P.n :=
                                      take_drop_len pb.xWs (col_fit hVal hj6p)
                                    clear hC7
                                    refine wp_loop_inv_same (ts := [f64, i64])
                                      (fun (_, k7, ()) => k7.toNat ≤ P.n)
                                      (fun (_, k7, ()) => P.n - k7.toNat)
                                      (fun J7 hJ7 => ?_)
                                      (fun J7 (x2, k7, ()) hinv7 ih7 => ?_)
                                    · sym => fsteps; tactic => exact Nat.zero_le _
                                    · sym =>
                                        fsteps_nogrp
                                        · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
                                        · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).2
                                        · fjoin! (fun (_ : Tup Val [i64]) mlX =>
                                            HelperInv probPtr thetaOutPtr outPtr ps pb P R mlX)
                                          · fsteps; tactic => exact by assumption
                                          · fsteps_nogrp
                                            · ftactic =>
                                                refine wp_loop_inv (ts := [i64])
                                                  (fun (k8, ()) ml8 => k8.toNat ≤ P.n ∧
                                                    ∃ th8, th8.length = P.n ∧
                                                    (array64 (ps.pX + j6 * ps.n * 8#64)
                                                      ((pb.xWs.drop (j6.toNat * P.n)).take P.n) ⋆
                                                     array64 thetaOutPtr th8 ⋆
                                                     HelperColRest probPtr outPtr ps pb P j6
                                                       out7 R) ml8)
                                                  (fun (k8, ()) _ => P.n - k8.toNat)
                                                  (fun J8 hJ8 => ?_)
                                                  (fun J8 (k8, ()) ml8 hinv8 ih8 => ?_)
                                                · sym =>
                                                    fsteps
                                                    tactic => exact ⟨Nat.zero_le _, th6, hth6, hCT7⟩
                                                · rcases hinv8 with ⟨hk8Le, th8, hth8, hCT8⟩
                                                  clear hCT7
                                                  sym =>
                                                    fsteps
                                                    · tactic =>
                                                        exact (step64_nat (hPn ▸ by assumption)
                                                          hnM).1
                                                    · tactic =>
                                                        rename_i pk8 _ hpk8 hm8'
                                                        exact ⟨(step64_nat (hPn ▸ by assumption)
                                                          hnM).2, pk8, by simp [hpk8, hth8],
                                                          sep_cast hm8' (by fperm)⟩
                                                    · tactic =>
                                                        exact ⟨th8, out7, hth8,
                                                          helper_of_col_theta hCT8 hVal hj6p⟩
                                            · tactic => exact ⟨th6, out7, hth6, hm7⟩
                                · tactic => exact ⟨th6, out7, hth6, hm7⟩
                            · fsteps
                          · fsteps
                        · tactic => exact ⟨th6, out7, hth6, hm7⟩
                  · fsteps; tactic => exact ⟨th6, out6, hth6, hm6⟩
              · fsteps
            · fsteps
          · tactic => exact ⟨th6, out6, hth6, hm6⟩
      · tactic => exact ⟨th6, out6, hth6, hm6⟩
  · sym => fsteps; tactic => exact ⟨hg01, th5, out5, hth5, hm5⟩)
                                        · fsteps; tactic => exact ⟨th5, out5, hth5, hm5⟩
                                · tactic => exact (step32_nat hswLt (by decide)).1
                                · tactic =>
                                    exact ⟨(step32_nat hswLt (by decide)).2, th5, out5, hth5, hm5⟩
                                · tactic => exact ⟨th5, out5, hth5, hm5⟩
                        · tactic => exact hInv4
                    · sym => fsteps; tactic => exact ⟨thetaWs, out0, hthetaL, hm0⟩
                · tactic => exact ⟨thetaWs, out0, hthetaL, hm0⟩
    · ftactic =>
        by_cases hng0 : ps.nGroups = 0#64
        · sym => fsteps; tactic => exact heffE.1 hng0
        · sym => fsteps; tactic => exact heffE.2 hng0

/-! ## 3. Phase 2: `bwen_rescale_compute_alpha_wp` -/

/-- `bwen_rescale_compute_alpha` satisfies `bwenRescaleComputeAlphaSpec`. -/
public theorem bwen_rescale_compute_alpha_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hBisect : Γ.Has "bwen_sgl_bisect_alpha" bwenSglBisectAlphaSpec) :
    ∀ xs m Q X, bwenRescaleComputeAlphaSpec xs m Q X →
      Func.wp Γ bwen_rescale_compute_alpha_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, out0, R, hm, hVal, hthetaL, hQ⟩
  dsimp only [Func.wp, bwen_rescale_compute_alpha_body]
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hyL : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heffE := valid_effNg hVal
  have hm0 : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 R mem := hm
  obtain ⟨_, hHdr0⟩ := helper_view_hdr hm0
  clear hm
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ng : BitVec 64) => ng.toNat = P.effNg)
    · fsteps_nogrp
      ftactic =>
        have hngEq : ng.toNat = P.effNg := by assumption
        have hngLeM : ng.toNat ≤ bwenMaxDim := hngEq ▸ effNg_le_maxDim P
        have hCP3 := helper_view_coord hm0
        clear hHdr0
        refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
          (fun x => x) (fun _ mlB9 => mlB9 = mem)
          (fun x => x) (fun (j9, ()) => P.p - j9.toNat)
          (fun (j9, ()) ml9 => ml9 = mem ∧ j9.toNat ≤ P.p)
          (fun B9 (pureZ, j9, ()) mlB9 hB9 => ?_)
          (fun B9 L9 (j9, ()) ml9 hB9 ih9 ⟨hml9, hj9Le⟩ => ?_)
          (fun B9 L9 hB9 hL9 => ?_)
        · subst hB9; clear hCP3
          refine wp_loop_inv_same (ts := [.bool, i64])
            (fun (_, g10, ()) => g10.toNat ≤ ng.toNat)
            (fun (_, g10, ()) => ng.toNat - g10.toNat)
            (fun J10 hJ10 => ?_) (fun J10 (pz10, g10, ()) hinv10 ih10 => ?_)
          · sym => fsteps; tactic => exact Nat.zero_le _
          · sym =>
              fjoin0_same
              · ftactic =>
                  clear J10 ih10 hinv10 B9
                  refine wp_loop_inv (ts := [i64, i64, f64])
                    (fun (_, g11, _, ()) ml11 => g11.toNat ≤ ng.toNat ∧
                      AlphaInv probPtr thetaOutPtr outPtr ps pb thetaWs R ml11)
                    (fun (_, g11, _, ()) _ => ng.toNat - g11.toNat)
                    (fun J11 hJ11 => ?_) (fun J11 (j11, g11, alpha, ()) ml11 hinv11 ih11 => ?_)
                  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, out0, hm0⟩
                  · rcases hinv11 with ⟨hg11Le, out11, hm11⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hg11Lt : g11.toNat < P.effNg :=
                            Nat.lt_of_lt_of_eq (by assumption) hngEq
                          refine wp_bwen_grp_all
                            (F := array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out11 ⋆ R)
                            (by unfold HelperMem at hm11; exact sep_cast hm11 (by fperm))
                            hVal hg11Lt fun _ g0 _ g1 _ kd _ gw hg01 hg1p => ?_
                          sym =>
                            fjoin! (fun (_ : Tup Val [i64, f64]) ml11' =>
                              AlphaInv probPtr thetaOutPtr outPtr ps pb thetaWs R ml11')
                            · fsteps
                              · tactic => exact (step64_bv (by assumption) hngLeM).1
                              · tactic =>
                                  exact ⟨(step64_bv (by assumption) hngLeM).2, by assumption⟩
                            · fjoin0_same
                              · ftactic =>
                                  refine wp_while_break_state
                                    (brkTs := [i64, f64]) (lpTs := [i64, f64])
                                    (fun x => x) (fun _ mlB12 =>
                                      AlphaInv probPtr thetaOutPtr outPtr ps pb thetaWs R mlB12)
                                    (fun x => x) (fun (j12, _, ()) => g1.toNat - j12.toNat)
                                    (fun (j12, _, ()) ml12 => j12.toNat ≤ g1.toNat ∧
                                      AlphaInv probPtr thetaOutPtr outPtr ps pb thetaWs R ml12)
                                    (fun B12 bst12 mlB12 hB12 => ?_)
                                    (fun B12 L12 (j12, a12, ()) ml12 hB12 ih12 hinv12 => ?_)
                                    (fun B12 L12 hB12 hL12 => ?_)
                                  · sym => fsteps; tactic => exact hB12
                                  · rcases hinv12 with ⟨hj12Le, out12, hm12⟩
                                    have hC12 := helper_view_coord hm12
                                    sym =>
                                      fsteps_nogrp
                                      · fjoin! (fun (_ : Tup Val [f64]) ml12' =>
                                          AlphaInv probPtr thetaOutPtr outPtr ps pb thetaWs R ml12')
                                        · fsteps
                                          · tactic =>
                                              exact (step64_bv (by assumption)
                                                (Nat.le_trans hg1p hpM)).1
                                          · tactic =>
                                              exact ⟨(step64_bv (by assumption)
                                                (Nat.le_trans hg1p hpM)).2, by assumption⟩
                                        · fsteps_nogrp
                                          · fjoin0_same
                                            · fsteps_nogrp
                                              ftactic =>
                                                have hj12Lt : j12.toNat < g1.toNat := by assumption
                                                have hj12p : j12.toNat < P.p :=
                                                  Nat.lt_of_lt_of_le hj12Lt hg1p
                                                refine iv_dot_helper_wp hDot rfl hm12 hVal hj12p
                                                  hthetaL fun ok12 out13 m13 hm13 => ?_
                                                have hC13 := helper_view_coord hm13
                                                clear hC12
                                                sym =>
                                                  fsteps_nogrp
                                                  · fjoin_same
                                                    · fjoin_same
                                                      · fsteps; tactic => exact ⟨out13, hm13⟩
                                                      · fsteps_nogrp
                                                        fjoin_same
                                                        fsteps_nogrp
                                                        fcall hDivLo
                                                        fsteps_nogrp
                                                        fcall hDn
                                                        fsteps_nogrp
                                                        fcall hDn
                                                        fjoin_same
                                                        fsteps
                                                    · fsteps_nogrp
                                                      fjoin_same
                                                      fsteps_nogrp
                                                      fcall hDivLo
                                                      fsteps_nogrp
                                                      fcall hDn
                                                      fsteps_nogrp
                                                      fcall hDn
                                                      fjoin_same
                                                      fsteps
                                                  · tactic => exact ⟨out13, hm13⟩
                                            · fsteps; tactic => exact ⟨out12, hm12⟩
                                          · tactic => exact ⟨out12, hm12⟩
                                      · tactic => exact ⟨out12, hm12⟩
                                  · sym => fsteps; tactic => exact ⟨hg01, out11, hm11⟩
                              · fsteps_nogrp
                                fjoin! (fun (_ : Tup Val [f64]) ml11' =>
                                  AlphaInv probPtr thetaOutPtr outPtr ps pb thetaWs R ml11')
                                · fsteps; tactic => exact by assumption
                                · fsteps_nogrp
                                  · ftactic =>
                                      refine group_is_pure_helper_wp hPure rfl hm11 hVal hg01 hg1p
                                        fun okP => ?_
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine sgl_bisect_helper_wp hBisect rfl hm11 hVal hg11Lt
                                              hthetaL fun ag out11' m11' hm11' => ?_
                                            sym =>
                                              fjoin_same
                                              · fsteps; tactic => exact ⟨out11', hm11'⟩
                                              · fsteps
                                        · tactic => exact ⟨out11, hm11⟩
                                  · tactic => exact ⟨out11, hm11⟩
                      · -- Exit Loop 11: optional optimal line-search & return `alpha`
                        fjoin_same
                        · fsteps; tactic => exact hQ _ out11 ml11 hm11
                        · fsteps_nogrp
                          fjoin_same
                          fsteps_nogrp
                          ftactic =>
                            have hYT13 := helper_view_y_theta hm11
                            refine wp_loop_inv_same (ts := [f64, f64, i64])
                              (fun (_, _, i13, ()) => i13.toNat ≤ P.n)
                              (fun (_, _, i13, ()) => P.n - i13.toNat)
                              (fun J13 hJ13 => ?_) (fun J13 (yt, tt, i13, ()) hinv13 ih13 => ?_)
                            · sym => fsteps; tactic => exact Nat.zero_le _
                            · sym =>
                                fsteps_nogrp
                                · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
                                · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).2
                                · fjoin_same
                                  fsteps_nogrp
                                  fjoin_same
                                  fsteps_nogrp
                                  fjoin_same
                                  fsteps
              · fsteps_nogrp
                fjoin_same
                · fsteps
                  · tactic => exact (step64_bv (by assumption) hngLeM).1
                  · tactic => exact (step64_bv (by assumption) hngLeM).2
                · ftactic =>
                    have hg10Lt : g10.toNat < P.effNg :=
                      Nat.lt_of_lt_of_eq (by assumption) hngEq
                    refine wp_bwen_grp_kind
                      (F := array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R)
                      (by unfold HelperMem at hm0; exact sep_cast hm0 (by fperm))
                      hVal hg10Lt fun _ kd10 => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_bwen_grp_weight
                          (F := array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R)
                          (by unfold HelperMem at hm0; exact sep_cast hm0 (by fperm))
                          hVal hg10Lt fun _ gw10 => ?_
                        sym => fsteps
        · subst hml9
          sym =>
            fsteps_nogrp
            · tactic => rfl
            · tactic => rfl
            · tactic => rfl
            · fjoin0_same
              · fjoin0_same
                · fsteps
                  · tactic => exact (step64_nat (hPp ▸ by assumption) hpM).1
                  · tactic => exact ⟨rfl, (step64_nat (hPp ▸ by assumption) hpM).2⟩
                · fsteps; tactic => rfl
              · fsteps; tactic => rfl
            · tactic => rfl
        · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩
    · ftactic =>
        by_cases hng0 : ps.nGroups = 0#64
        · sym => fsteps; tactic => exact heffE.1 hng0
        · sym => fsteps; tactic => exact heffE.2 hng0

/-! ## 4. Orchestrator: `bwen_rescale_dual_for_beta_wp` & `bwen_rescale_dual_wp` -/

/-- `bwen_rescale_dual_for_beta` satisfies `bwenRescaleDualForBetaSpec`. -/
public theorem bwen_rescale_dual_for_beta_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerSpec)
    (hKacz : Γ.Has "bwen_rescale_kaczmarz_project" bwenRescaleKaczmarzProjectSpec)
    (hAlpha : Γ.Has "bwen_rescale_compute_alpha" bwenRescaleComputeAlphaSpec) :
    ∀ xs m Q X, bwenRescaleDualForBetaSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_for_beta_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, rWs, thetaWs, out0, R, hm, hVal, hbetaL, hrL, hthetaL, hQ⟩
  dsimp only [Func.wp, bwen_rescale_dual_for_beta_body]
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hm0 : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R
      mem := hm
  obtain ⟨_, hHdr0⟩ := probMem_view_hdr
    (F := (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R)
    (by unfold RescaleMem at hm0; exact sep_cast hm0 (by fperm))
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: copy `r` -> `theta_out`
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => i.toNat ≤ P.n ∧
          RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R ml)
        (fun (i, ()) _ => P.n - i.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (i, ()) ml hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, thetaWs, out0, hthetaL, hm0⟩
      · rcases hinv1 with ⟨hiLe, thL, outL, hthL, hmL⟩
        have hRT := rescale_view_r_theta hmL
        clear hm0 hHdr0
        sym =>
          fsteps_nogrp
          · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
          · tactic =>
              rename_i pk _ hpk hm'
              exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk, outL, by simp [hpk, hthL],
                rescale_of_r_theta (sep_cast hm' (by fperm))⟩
          · tactic =>
              have hOutL := rescale_view_out hmL
              clear hRT
              sym =>
                fsteps
                tactic =>
                  refine hQ false thL { outL with errCode := bwenErrPrimalNonfin } _ hthL ?_
                    (fun h => nomatch h)
                  unfold RescaleMem BwenCertOutMem BwenCertOutStruct.toWords
                    bwenErrPrimalNonfin Shield at *
                  framecalc
          · -- Exit Loop 1: call `bwen_rescale_kaczmarz_project` & `bwen_rescale_compute_alpha`
            ftactic =>
              clear hRT J1 ih1 hiLe
              let Rext : Mem 64 → Prop :=
                (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 rPtr rWs ⋆ R
              refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
                (hKacz _ ml _ X ⟨ps, pb, P, thL, outL, Rext,
                  by unfold RescaleMem at hmL; dsimp only [Rext]; exact sep_cast hmL (by fperm),
                  hVal, hthL, fun thK outK mK hthK hmK => ?_⟩)
              refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
                (hAlpha _ mK _ X ⟨ps, pb, P, thK, outK, Rext, hmK, hVal, hthK,
                  fun alpha outA mA hmA => ?_⟩)
              have hmA' : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs
                  thK outA R mA := by
                unfold RescaleMem; dsimp only [Rext] at hmA; exact sep_cast hmA (by fperm)
              -- Scale `theta_out[i] = alpha * theta_out[i]`
              refine wp_loop_inv (ts := [i64])
                (fun (i14, ()) ml14 => i14.toNat ≤ P.n ∧
                  RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R ml14)
                (fun (i14, ()) _ => P.n - i14.toNat)
                (fun J14 hJ14 => ?_) (fun J14 (i14, ()) ml14 hinv14 ih14 => ?_)
              · sym => fsteps; tactic => exact ⟨Nat.zero_le _, thK, outA, hthK, hmA'⟩
              · rcases hinv14 with ⟨hi14Le, th14, out14, hth14, hm14⟩
                have hTh14 := rescale_view_theta hm14
                sym =>
                  fsteps_nogrp
                  · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
                  · tactic =>
                      rename_i pk14 _ hpk14 hm14'
                      exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk14, out14,
                        by simp [hpk14, hth14], rescale_of_theta (sep_cast hm14' (by fperm))⟩
                  · -- Retry loop (`retry < 6u`) + `theta = 0` fallback
                    ftactic =>
                      clear hTh14 J14 ih14 hi14Le
                      refine wp_while_break_state (brkTs := [i64, i32]) (lpTs := [i64, i32])
                        (fun x => x) (fun _ mlB15 =>
                          RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                            ps pb P betaWs rWs R mlB15)
                        (fun x => x) (fun (_, r15, ()) => 10 - r15.toNat)
                        (fun (_, r15, ()) ml15 => r15.toNat ≤ 10 ∧
                          RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                            ps pb P betaWs rWs R ml15)
                        (fun B15 bst15 mlB15 hB15 => ?_)
                        (fun B15 L15 (i15, r15, ()) ml15 hB15 ih15 hinv15 => ?_)
                        (fun B15 L15 hB15 hL15 => ?_)
                      · rcases hB15 with ⟨th170, out170, hth170, hm170⟩
                        refine wp_loop_inv (ts := [i64])
                          (fun (i17, ()) ml17 => i17.toNat ≤ P.n ∧
                            RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                              ps pb P betaWs rWs R ml17)
                          (fun (i17, ()) _ => P.n - i17.toNat)
                          (fun J17 hJ17 => ?_) (fun J17 (i17, ()) ml17 hinv17 ih17 => ?_)
                        · sym =>
                            fsteps
                            tactic => exact ⟨Nat.zero_le _, th170, out170, hth170, hm170⟩
                        · rcases hinv17 with ⟨hi17Le, th17, out17, hth17, hm17⟩
                          have hTh17 := rescale_view_theta hm17
                          sym =>
                            fsteps_nogrp
                            · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
                            · tactic =>
                                rename_i pk17 _ hpk17 hm17'
                                exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk17, out17,
                                  by simp [hpk17, hth17],
                                  rescale_of_theta (sep_cast hm17' (by fperm))⟩
                            · ftactic =>
                                refine dual_lower_rescale_wp hDual rfl hm17 hVal hbetaL hth17
                                  fun okF outF mF hmF hokF => ?_
                                sym =>
                                  fsteps
                                  tactic => exact hQ okF th17 outF mF hth17 hmF hokF
                      · rcases hinv15 with ⟨hr15Le, th15, out15, hth15, hm15⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hr15Lt : r15.toNat < 10 := by assumption
                              refine dual_lower_rescale_wp hDual rfl hm15 hVal hbetaL hth15
                                fun ok15 out15' m15' hm15' hok15 => ?_
                              dsimp only [Arg.val] at hm15'
                              have hOut15 := rescale_view_out hm15'
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    exact hQ true th15 out15' m15' hth15 hm15'
                                      (fun _ => hok15 (by assumption))
                                · tactic => exact ⟨th15, out15', hth15, hm15'⟩
                                · fcall hMulHi
                                  fsteps_nogrp
                                  fcall hSubLo
                                  fsteps_nogrp
                                  ftactic =>
                                    clear hOut15
                                    refine wp_loop_inv (ts := [i64])
                                      (fun (i16, ()) ml16 => i16.toNat ≤ P.n ∧
                                        RescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr
                                          ps pb P betaWs rWs R ml16)
                                      (fun (i16, ()) _ => P.n - i16.toNat)
                                      (fun J16 hJ16 => ?_)
                                      (fun J16 (i16, ()) ml16 hinv16 ih16 => ?_)
                                    · sym =>
                                        fsteps
                                        tactic => exact ⟨Nat.zero_le _, th15, out15', hth15, hm15'⟩
                                    · rcases hinv16 with ⟨hi16Le, th16, out16, hth16, hm16⟩
                                      have hTh16 := rescale_view_theta hm16
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            exact (step64_nat (hPn ▸ by assumption) hnM).1
                                        · tactic =>
                                            rename_i pk16 _ hpk16 hm16'
                                            exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk16,
                                              out16, by simp [hpk16, hth16],
                                              rescale_of_theta (sep_cast hm16' (by fperm))⟩
                                        · tactic => exact (step32_nat hr15Lt (by decide)).1
                                        · tactic =>
                                            exact ⟨(step32_nat hr15Lt (by decide)).2, th16, out16,
                                              hth16, hm16⟩
                          · tactic => exact ⟨th15, out15, hth15, hm15⟩
                      · sym => fsteps; tactic => exact ⟨th14, out14, hth14, hm14⟩

/-- `bwen_rescale_dual` delegates directly to `bwen_rescale_dual_for_beta` with `beta = NULL`. -/
public theorem bwen_rescale_dual_wp (Γ : Env)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec) :
    ∀ xs m Q X, bwenRescaleDualSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_body xs m Q X := by
  rintro ⟨probPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, rWs, thetaWs, out0, R, hm, hVal, hrL, hthetaL, hQ⟩
  dsimp only [Func.wp, bwen_rescale_dual_body]
  have hm' : (ProbMem probPtr ps pb ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp else array64 0#64 []) ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem := by
    simp only [↓reduceIte]; exact sep_cast hm (by fperm)
  fsteps_straight
  refine head_wp_call (vs := (probPtr, 0#64, rPtr, thetaOutPtr, outPtr, ())) rfl
    (hRescale _ mem _ X ⟨ps, pb, P, [], rWs, thetaWs, out0, R, hm', hVal,
      fun h => absurd rfl h, hrL, hthetaL, fun ok thetaWs' out' m' htl' hm'' _ => ?_⟩)
  fsteps_straight; simp only [↓reduceIte] at hm''
  exact hQ ok thetaWs' out' m' htl' (sep_cast hm'' (by fperm))

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual
