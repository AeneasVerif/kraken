/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.DualLowerComp`: Completeness WP for `bwen_group_conj_hi` &
`bwen_dual_lower`

Verifies Tier-1 (`P.ng = 0`) finite-box completeness for:
1. `bwen_group_conj_hi_comp_wp` (`bwenGroupConjHiCompSpec`, `g = 0#64`), covering BOTH the
   fast path (`iv_dot_and_norm_f64` + `iv_norm_enclose_pair`) AND the `iv_dot_f64` fallback.
2. `bwen_dual_lower_comp_wp` (`bwenDualLowerCompSpec`), proving unconditional `return true`
   with `B.dualObj θ - Reg.E_dual_lo ≤ f64ValRat out'.D_lo ≤ B.dualObj θ`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-! ## 3. Shared Framing & Sub-ASTs for `bwen_group_conj_hi_comp_wp` -/

private theorem bwenCertOutMem_split_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        BwenCertOutRest outPtr s) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords BwenCertOutRest
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair]; ac_rfl

private theorem bwenCertOutMem_join_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆ BwenCertOutRest outPtr s) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have haddr : ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hjnLt : j.toNat * P.n < 2 ^ 41 := by
      have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]
  rw [haddr]; unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

private theorem dot_col_eq_xtVec {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} (hVal : ValidatedProb ps pb P) (j : Nat) (hj : j < P.p) :
    dot (fun i : Fin ps.n.toNat => f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
      P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j, hj⟩ := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit : j * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  rw [dot, UnifiedProb.xtVec, dot,
    finSum_eq_foldl_range _ (fun k =>
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD k 0#64) *
      f64ValRat (thetaWs.getD k 0#64)) (fun _ => rfl),
    finSum_eq_foldl_range _ (fun k =>
      if hk : k < P.n then P.X ⟨k, hk⟩ ⟨j, hj⟩ * f64ValRat (thetaWs.getD k 0#64) else 0)
      (fun i => by simp [UnifiedProb.col, i.isLt]), hPn]
  have aux : ∀ m, m ≤ P.n →
      (List.range m).foldl (fun acc k =>
        acc + f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD k 0#64) *
          f64ValRat (thetaWs.getD k 0#64)) 0 =
      (List.range m).foldl (fun acc k =>
        acc + if hk : k < P.n then P.X ⟨k, hk⟩ ⟨j, hj⟩ *
          f64ValRat (thetaWs.getD k 0#64) else 0) 0 := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, show m < P.n by omega, ↓reduceDIte]
      have hget : ((pb.xWs.drop (j * P.n)).take P.n).getD m 0#64 =
        pb.xWs.getD (j * P.n + m) 0#64 := by
        rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
          getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
      rw [hget, (hX ⟨m, by omega⟩ ⟨j, hj⟩).2]
  exact aux P.n (Nat.le_refl _)

private c0_subexpr! grpAfterHdrSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr_slice! grpHdrSlice from bwen_group_conj_hi_body at [] cut
  [kAfter at [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr_slice! grpDispCase1Slice from grpAfterHdrSub at [] cut
  [kCase1 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
              to_group, body 0]]

/-! ## 4. `bwen_group_conj_hi_comp_wp` (Tier-1 `P.ng = 0, g = 0#64`) -/

private theorem coord_conj_comp_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPCompSpec)
    {probPtr betaPtr thetaPtr outPtr j vLo vHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, j, vLo, vHi, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hRhoSep : Reg.RhoWellSeparated)
    (hvloF : f64IsFinite vLo = true) (hvhiF : f64IsFinite vHi = true)
    (v : Rat) (hvAbs : v.abs ≤ Reg.M_dual_v)
    (hvloLe : f64ValRat vLo ≤ v) (hvhiGe : v ≤ f64ValRat vHi)
    (hWidth : f64ValRat vHi - f64ValRat vLo ≤ 2 * Reg.δ_dual_v)
    (hk : ∀ (cj : BitVec 64),
      f64IsFinite cj = true →
      (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
        loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
        v' * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj) →
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord ⟨j.toNat, hj⟩ v ≤ f64ValRat cj →
      f64ValRat cj ≤
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord ⟨j.toNat, hj⟩ v + Reg.δ_conj →
      wp Γ Q X (k (cj, ())) m) :
    wp Γ Q X (Expr.call "bwen_coord_conj_hi_p" args k) m := by
  have hm := mem_of_grpFlat hf
  refine head_wp_call hargs ?_
  exact hCoord (probPtr, j, vLo, vHi, ()) m _ X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, hj, v,
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
      sep_cast hm (by ac_rfl), hVal, hRhoSep, hvloF, hvhiF, hvAbs, hvloLe, hvhiGe, hWidth, hk⟩

set_option maxHeartbeats 500000 in
private theorem case1_bwen_comp_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 etaN inv1mcHi ctHi tauHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairCompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPCompSpec)
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0) (hRhoSep : Reg.RhoWellSeparated)
    (hthetaL : thetaWs.length = P.n)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ Reg.M_rHat)
    (hg0Eq : g0 = 0#64) (hg1Eq : g1.toNat = P.p)
    (htauNN : 0 ≤ f64ValRat tauHi)
    (htauSqUb : ratSq (f64ValRat tauHi) ≤
      2 * (P.n : Rat) * ratSq Reg.M_rHat + 300 * (P.n : Rat) * eta64)
    (hinvF : f64IsFinite inv1mcHi = true) (hinvNN : 0 ≤ f64ValRat inv1mcHi)
    (hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2)
    (hetaF : f64IsFinite etaN = true) (hetaNN : 0 ≤ f64ValRat etaN)
    (hetaUb : f64ValRat etaN ≤ 14 * (P.n : Rat) * eta64) (heta450 : f64ValRat etaN ≤ pow2Z 450)
    (hctF : f64IsFinite ctHi = true) (hctNN : 0 ≤ f64ValRat ctHi)
    (hctUb : f64ValRat ctHi ≤ 2 * (P.n : Rat) * u64 * f64ValRat tauHi + 4 * eta64)
    (hct450 : f64ValRat ctHi ≤ pow2Z 450)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : BoxP (∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      (∀ hg : 0 < P.effNg, P.BlockConjBound ⟨0, hg⟩ (P.xtVec θ) (f64ValRat r)) →
      finSum (fun c : Fin P.p => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat r →
      f64ValRat r ≤ finSum (fun c : Fin P.p => B.conjCoord c (B.xtVec θ c)) +
        (3 / 2) * (P.p : Rat) * Reg.δ_conj + 16 * ((P.p : Rat) + 1) * u64 * Reg.M_conj +
        16 * ((P.p : Rat) + 1) * eta64 →
      Q (r, ()) ml)) :
    wp Γ Q X (case1BwenSub probPtr thetaPtr outPtr ps.n g0 g1 etaN inv1mcHi ctHi) mem := by
  unfold case1BwenSub; subst hg0Eq
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hn1 := P.hn.1; have hnM := P.hn.2; have hpM := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hMrH422 := regime_M_rHat_le_422 Reg
  have hMdv870 : (ps.n.toNat : Rat) * Reg.M_X * Reg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have hn20 : (P.n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
    have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := P.n)) Reg.hMX hn20 Reg.hNoOverflow.1
    rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) Reg.hMX)
      Reg.M_rHat_nonneg h1 hMrH422
    rw [← pow2Z_add] at h2; exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hFlatUnf0 := hf0; unfold GrpFlat at hFlatUnf0
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sumHi, j, ()) ml =>
      j.toNat ≤ P.p ∧ f64IsFinite sumHi = true ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (∃ c : RVec P.p,
          (∀ k : Fin P.p, k.val < j.toNat →
            ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z → P.xtVec θ k * z ≤ P.penCoord k z + c k) ∧
          rangeSum 0 j.toNat c ≤ f64ValRat sumHi) ∧
        rangeSum 0 j.toNat (fun c => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat sumHi ∧
        f64ValRat sumHi ≤ rangeSum 0 j.toNat (fun c => B.conjCoord c (B.xtVec θ c)) +
          (j.toNat : Rat) * ((3 / 2) * Reg.δ_conj + 16 * u64 * Reg.M_conj + 16 * eta64))
    (fun (_, j, ()) _ => P.p - j.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (sumHi, j, ()) ml hinv1 ih1 => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        refine ⟨Nat.zero_le _, f64IsFinite_zero, out0, hPres0, hf0,
          ⟨fun _ => 0, fun _ h => by simp at h,
           by change rangeSum 0 0 _ ≤
             f64ValRat 0#64; rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl⟩,
          by change rangeSum 0 0 _ ≤
            f64ValRat 0#64; rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
          by change f64ValRat 0#64 ≤ rangeSum 0 0 _ + ((0 : Nat) : Rat) * _
             rw [rangeSum_empty, f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind⟩
  rcases hinv1 with ⟨hjLe, hsumF, outL, hPresL, hfL, hSndInv, hSumLo, hSumUb⟩
  have hU := hfL; unfold GrpFlat at hU; clear hf0 hFlatUnf0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j.toNat < P.p := by omega
        let jF : Fin P.p := ⟨j.toNat, hjLt⟩
        have hxtEq : P.xtVec θ jF = B.xtVec θ jF := rfl
        -- Join after fast path (`cj` finite with soundness+completeness, or `+Inf`)
        refine wp_join_group
          (fun (xs : Tup Val [f64]) mA =>
            ∃ outA, OutPres out0 outA ∧
              GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outA R mA ∧
              (f64IsFinite xs.1 = true →
                (∀ z, loSat (P.lo jF) z → hiSat (P.hi jF) z →
                  P.xtVec θ jF * z ≤ P.penCoord jF z + f64ValRat xs.1) ∧
                B.conjCoord jF (B.xtVec θ jF) ≤ f64ValRat xs.1 ∧
                f64ValRat xs.1 ≤ B.conjCoord jF (B.xtVec θ jF) + Reg.δ_conj))
          (fun _ ⟨cjF, ⟨⟩⟩ mA hCjA => ?_) (fun Jf hJf => ?_)
        · rcases hCjA with ⟨outA, hPresA, hfA, hcjA⟩
          have hUA := hfA; unfold GrpFlat at hUA; clear hfL hU
          refine wp_join_group
            (fun (xs : Tup Val [f64]) mB =>
              ∃ outB, OutPres out0 outB ∧
                GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outB R mB ∧
                f64IsFinite xs.1 = true ∧
                (∀ z, loSat (P.lo jF) z → hiSat (P.hi jF) z →
                  P.xtVec θ jF * z ≤ P.penCoord jF z + f64ValRat xs.1) ∧
                B.conjCoord jF (B.xtVec θ jF) ≤ f64ValRat xs.1 ∧
                f64ValRat xs.1 ≤ B.conjCoord jF (B.xtVec θ jF) + Reg.δ_conj)
            (fun _ ⟨cjB, ⟨⟩⟩ mB hCjB => ?_) (fun Jb hJb => ?_)
          · rcases hCjB with ⟨outB, hPresB, hfB, hcjBF, hcjBSnd, hcjBLo, hcjBUb⟩
            clear hfA hUA
            have hStep := grpComp_sum_step Reg hjLt (fun i => (hThetaBd i).2)
              hSumLo hSumUb hcjBLo hcjBUb
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (sumHi, cjB, ())) rfl
                  (hAddHi (sumHi, cjB, ()) mB _ X
                    ⟨hsumF, hcjBF, hStep.1, fun sumHi' hsumF' hAddGe hAddLe => ?_⟩)
                obtain ⟨hLo', hUb'⟩ := hStep.2 sumHi' hAddGe hAddLe
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
                  · tactic =>
                      have hj1 := bv64_add1_toNat j (by omega)
                      refine ⟨by rw [hj1]; omega, hsumF', outB, hPresB, hfB, ?_,
                        hj1.symm ▸ hLo', hj1.symm ▸ hUb'⟩
                      rw [hj1]
                      have hSnd' := coord_sum_step (Nat.zero_le _) hjLt
                        (fun _ => ⟨hSndInv.choose, fun k _ hk => hSndInv.choose_spec.1 k hk,
                          hSndInv.choose_spec.2⟩)
                        hcjBSnd (fun _ => ⟨hsumF, hcjBF, hAddGe⟩) hsumF'
                      exact ⟨hSnd'.choose, fun k hk => hSnd'.choose_spec.1 k (Nat.zero_le _) hk,
                        hSnd'.choose_spec.2⟩
          · -- Fallback branch if `!iv_is_finite(cjF)`
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJfb : J () mA := by
                  apply hJ () mA
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hmA := mem_of_grpFlat hfA
                      have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
                      have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
                        have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n :=
                          Nat.mul_le_mul_right P.n (by omega)
                        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
                      have hmDot : (cell64 (outPtr + 32#64) outA.tmp_lo ⋆
                          cell64 (outPtr + 40#64) outA.tmp_hi ⋆
                          (ProbMem probPtr ps pb ⋆
                            (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                            array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outA ⋆ R)) mA := by
                        rw [bwenCertOutMem_split_tmp] at hmA; exact sep_cast hmA (by ac_rfl)
                      refine head_wp_call
                        (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                          outPtr + 32#64, outPtr + 40#64, ())) rfl
                        (hDot (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                          outPtr + 32#64, outPtr + 40#64, ()) mA _ X
                          ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
                            outA.tmp_lo, outA.tmp_hi, _, Reg.M_X, Reg.M_rHat, hmDot,
                            fun mR hmR => ⟨probMem_col_slice (R :=
                                (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                                array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outA ⋆ R)
                                (sep_cast hmR (by ac_rfl)) hVal hjLt,
                              ⟨ProbMem probPtr ps pb ⋆
                                (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                                BwenCertOutRest outPtr outA ⋆ R, sep_cast hmR (by ac_rfl)⟩⟩,
                            by simp [List.length_take, List.length_drop, hPn]; omega,
                            by omega, by omega, by omega, Reg.hMX, Reg.M_rHat_nonneg, hMdv870,
                            fun i => by
                              have hXval := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                ⟨i.val, by omega⟩ jF
                              have hget : ((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64 =
                                  pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
                                rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take,
                                  List.getElem_drop, getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
                              rw [hget, hXval.2]
                              exact ⟨hXval.1, Reg.hX ⟨i.val, by omega⟩ jF,
                                (hThetaBd ⟨i.val, by omega⟩).1, (hThetaBd ⟨i.val, by omega⟩).2⟩,
                            fun lo2 hi2 m2 hm2 hlo2F hhi2F hlo2Lo hlo2Le hhi2Ge hhi2Ub => ?_⟩)
                      let out2 : BwenCertOutStruct := { outA with tmp_lo := lo2, tmp_hi := hi2 }
                      have hm2Re : (ProbMem probPtr ps pb ⋆
                          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out2 ⋆ R) m2 := by
                        rw [← bwenCertOutMem_join_tmp outPtr outA lo2 hi2]
                        exact sep_cast hm2 (by ac_rfl)
                      have hf2 := grpFlat_of_mem hm2Re
                      have hU2 := hf2; unfold GrpFlat at hU2; clear hfA hUA hm2 hm2Re hmA hmDot
                      have hdotEq := dot_col_eq_xtVec (thetaWs := thetaWs) hVal j.toNat hjLt
                      rw [hdotEq] at hlo2Lo hlo2Le hhi2Ge hhi2Ub
                      rw [hPn] at hlo2Lo hhi2Ub
                      have hWidth2 : f64ValRat hi2 - f64ValRat lo2 ≤ 2 * Reg.δ_dual_v := by
                        have hnn := Rat.mul_nonneg
                          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
                            P.n)))
                          (Rat.le_of_lt u64_pos)
                        have h1 := Rat.mul_nonneg hnn (Rat.mul_nonneg Reg.hMX Reg.M_rHat_nonneg)
                        have h2 := Rat.mul_nonneg hnn
                          (Rat.mul_nonneg (by have := Reg.hMX; have := Reg.M_rHat_nonneg; grind :
                            0 ≤ Reg.M_X + Reg.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537))))
                        have h3 :=
                          Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
                        unfold BwenBoxRegime.δ_dual_v; grind
                      have hvAbs2 : (B.xtVec θ jF).abs ≤ Reg.M_dual_v := by
                        unfold BwenProblem.xtVec BwenProblem.col dot BwenBoxRegime.M_dual_v
                        have h1 := finSum_abs_le_l1 (fun i : Fin P.n => B.X i jF * θ i)
                        unfold l1Norm at h1
                        have h2 : finSum (fun i : Fin P.n => (B.X i jF * θ i).abs) ≤
                            finSum (fun _ : Fin P.n => Reg.M_X * Reg.M_rHat) := by
                          refine finSum_le fun i => by
                            rw [rat_abs_mul]
                            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
                              (Reg.hX i jF) (hThetaBd i).2
                        rw [finSum_const] at h2
                        have hmul : (P.n : Rat) * (Reg.M_X * Reg.M_rHat) =
                            (P.n : Rat) * Reg.M_X * Reg.M_rHat := by grind
                        grind
                      dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine coord_conj_comp_grp_wp hCoord Reg (by rfl) hf2 hVal hjLt hRhoSep
                            hlo2F hhi2F (B.xtVec θ jF) hvAbs2 (hxtEq ▸ hlo2Le) (hxtEq ▸ hhi2Ge)
                            hWidth2 fun cj2 hcj2F hcj2Snd hcj2Lo hcj2Ub => ?_
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                exact ⟨out2, hPresA, hf2, hcj2F,
                                  fun z hloZ hhiZ =>
                                    hcj2Snd (P.xtVec θ jF) z hlo2Le hhi2Ge hloZ hhiZ,
                                  hcj2Lo, hcj2Ub⟩
                            · tactic =>
                                exact False.elim (not_iv_is_finite_false hcj2F (by assumption))
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hcjFF : f64IsFinite cjF = true :=
                      (f64IsFinite_iff_expMask cjF).mpr (by assumption)
                    obtain ⟨hS, hL, hU'⟩ := hcjA hcjFF
                    exact ⟨outA, hPresA, hfA, hcjFF, hS, hL, hU'⟩
        · -- Fast path entry jumping to `Jf`
          sym =>
            fsteps_nogrp
            ftactic =>
              refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjLt hthetaL
                fun ok1 out1 m1 hPres1 hf1 hok1 => ?_
              have hU1 := hf1; unfold GrpFlat at hU1; clear hfL hU
              cases ok1
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨out1, hPres1, hf1, fun hf => by
                      change f64IsFinite ivPInfBits = true at hf
                      rw [f64IsFinite_pinf] at hf; cases hf⟩
              obtain ⟨hsF, ha2F, ha2NN, hS, hX⟩ := hok1 rfl
              have hFast := grpComp_fast_path_width Reg (j := jF) (θ := θ)
                (s0 := out1.tmp_lo) (a20 := out1.tmp_hi) (inv1mcHi := inv1mcHi)
                (ctHi := ctHi) (etaN := etaN) (tauHi := tauHi) (lo' := 0#64) (hi' := 0#64)
                (fun i => (hThetaBd i).2) htauNN htauSqUb hinvNN hinv32 hetaNN hetaUb
                hctNN hctUb ha2NN hS hX
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hm1 := mem_of_grpFlat hf1
                  have hmEnc : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                      cell64 (outPtr + 40#64) out1.tmp_hi ⋆
                      (ProbMem probPtr ps pb ⋆
                        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr out1 ⋆ R)) m1 := by
                    rw [bwenCertOutMem_split_tmp] at hm1; exact sep_cast hm1 (by ac_rfl)
                  refine head_wp_call
                    (vs := (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64, ())) rfl
                    (hEncPair (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
                      ⟨out1.tmp_lo, out1.tmp_hi, _, hmEnc, hsF, hFast.1, ha2F, ha2NN,
                        hinvF, hinvNN, by grind, hctF, hctNN, hct450, hetaF, hetaNN, heta450,
                        hFast.2.1, fun ok2 lo' hi' m2 hm2 hok2 => ?_⟩)
                  let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo', tmp_hi := hi' }
                  have hm2Re : (ProbMem probPtr ps pb ⋆
                      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out2 ⋆ R) m2 := by
                    rw [← bwenCertOutMem_join_tmp outPtr out1 lo' hi']
                    exact sep_cast hm2 (by ac_rfl)
                  have hf2 := grpFlat_of_mem hm2Re
                  have hU2 := hf2; unfold GrpFlat at hU2; clear hf1 hU1 hm2 hm2Re hm1 hmEnc
                  cases ok2
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        exact ⟨out2, hPres1, hf2, fun hf => by
                          change f64IsFinite ivPInfBits = true at hf
                          rw [f64IsFinite_pinf] at hf; cases hf⟩
                  obtain ⟨hlo'F, hhi'F, errHi, ca, _, hcaF, hcaNN, hcaSq, herrLe, hlo'Le0, hhi'Ge0,
                    hEncBd⟩ :=
                    hok2 rfl
                  have hEncSnd := norm_dot_enclosure_of_ctx hNormCtx hS hX
                    ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩ hlo'Le0 hhi'Ge0
                  have hWidth1 : f64ValRat hi' - f64ValRat lo' ≤ 2 * Reg.δ_dual_v :=
                    (grpComp_fast_path_width Reg (j := jF) (θ := θ)
                      (s0 := out1.tmp_lo) (a20 := out1.tmp_hi) (inv1mcHi := inv1mcHi)
                      (ctHi := ctHi) (etaN := etaN) (tauHi := tauHi) (lo' := lo') (hi' := hi')
                      (fun i => (hThetaBd i).2) htauNN htauSqUb hinvNN hinv32 hetaNN hetaUb
                      hctNN hctUb ha2NN hS hX).2.2 hEncBd
                  have hvAbs1 : (B.xtVec θ jF).abs ≤ Reg.M_dual_v := by
                    unfold BwenProblem.xtVec BwenProblem.col dot BwenBoxRegime.M_dual_v
                    have h1 := finSum_abs_le_l1 (fun i : Fin P.n => B.X i jF * θ i)
                    unfold l1Norm at h1
                    have h2 : finSum (fun i : Fin P.n => (B.X i jF * θ i).abs) ≤
                        finSum (fun _ : Fin P.n => Reg.M_X * Reg.M_rHat) := by
                      refine finSum_le fun i => by
                        rw [rat_abs_mul]
                        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
                          (Reg.hX i jF) (hThetaBd i).2
                    rw [finSum_const] at h2
                    have hmul : (P.n : Rat) * (Reg.M_X * Reg.M_rHat) =
                        (P.n : Rat) * Reg.M_X * Reg.M_rHat := by grind
                    grind
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine coord_conj_comp_grp_wp hCoord Reg (by rfl) hf2 hVal hjLt hRhoSep
                        hlo'F hhi'F (B.xtVec θ jF) hvAbs1 hEncSnd.1 hEncSnd.2
                        hWidth1 fun cj1 hcj1F hcj1Snd hcj1Lo hcj1Ub => ?_
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨out2, hPres1, hf2, fun _ =>
                            ⟨fun z hloZ hhiZ =>
                              hcj1Snd (B.xtVec θ jF) z hEncSnd.1 hEncSnd.2 hloZ hhiZ,
                             hcj1Lo, hcj1Ub⟩⟩
    · -- Exit loop (`j = P.p`)
      tactic =>
        have hjEq : j.toNat = P.p := by omega
        rw [hjEq, rangeSum_full] at hSumLo hSumUb
        rcases hSndInv with ⟨cVec, hcBd, hcSum⟩
        rw [hjEq] at hcBd hcSum
        have hMconjNN : 0 ≤ Reg.M_conj := Reg.M_conj_nonneg
        have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN
        have h2 := eta64_pos
        refine hQflat.unbox sumHi outL ml hPresL hfL hsumF (fun hg => ?_) hSumLo (by grind)
        have hg0 : P.g0 ⟨0, hg⟩ = 0 := by
          unfold UnifiedProb.g0; exact P.hgPtr0
        have hg1 : P.g1 ⟨0, hg⟩ = P.p := by
          unfold UnifiedProb.g1
          have hfin : (⟨0, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
            apply Fin.ext; unfold UnifiedProb.effNg; simp [hNg0]
          rw [hfin, P.hgPtrLast]
        have hBwen : P.gKind ⟨0, hg⟩ = .bwen ∨ P.gWeight ⟨0, hg⟩ = 0 :=
          Or.inl ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNg0).2.2 ⟨0, hg⟩).1
        exact blockConjBound_mono
          (P.blockConj_bwen ⟨0, hg⟩ (P.xtVec θ) cVec hBwen
            fun k _ hk2 => by rw [hg1] at hk2; exact hcBd k hk2)
          (by rw [hg0, hg1]; exact hcSum)

set_option maxHeartbeats 500000 in
public theorem bwen_group_conj_hi_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairCompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPCompSpec) :
    ∀ xs m Q X, bwenGroupConjHiCompSpec xs m Q X → Func.wp Γ bwen_group_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, thetaWs, out0, Rm,
      hm, hVal, hNg0, hg0, hRhoSep, _hbetaL, hthetaL, hThetaBd,
      htauF, htauNN, htauSqGe, htauSqUb, hQ⟩
  subst hg0
  have hQflat : BoxP (∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL Rm ml →
      f64IsFinite r = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      (∀ hg : 0 < P.effNg, P.BlockConjBound ⟨0, hg⟩ (P.xtVec θ) (f64ValRat r)) →
      finSum (fun c : Fin P.p => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat r →
      f64ValRat r ≤ finSum (fun c : Fin P.p => B.conjCoord c (B.xtVec θ c)) +
        (3 / 2) * (P.p : Rat) * Reg.δ_conj + 16 * ((P.p : Rat) + 1) * u64 * Reg.M_conj +
        16 * ((P.p : Rat) + 1) * eta64 →
      Q (r, ()) ml) :=
    ⟨fun r outL ml hPr hf hrF hB hLo hUb =>
      hQ r outL ml hPr.1 hPr.2.1 hPr.2.2.1 hPr.2.2.2.1 hPr.2.2.2.2.1
        hPr.2.2.2.2.2.1 hPr.2.2.2.2.2.2 (mem_of_grpFlat hf) hrF hB hLo hUb⟩
  clear hQ
  have hPres0 : OutPres out0 out0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf0 := grpFlat_of_mem hm; clear hm
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hn1 := P.hn.1; have hnM := P.hn.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  refine func_wp_eq (grpHdrSlice_eq probPtr 0#64 betaPtr thetaPtr outPtr tauHi) ?_
  unfold grpHdrSlice
  have hU0 := hf0; unfold GrpFlat at hU0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
        (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (g0, ()) hg0Eq => ?_)
      peel_blocks; dsimp only at hg0Eq; subst hg0Eq
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
        (fun _ _ => by sym => fsteps; tactic => exact hPp) (fun _ (g1, ()) hg1Eq => ?_)
      peel_blocks; dsimp only at hg1Eq
      refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
        (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (kd, ()) hkdEq => ?_)
      peel_blocks; dsimp only at hkdEq; subst hkdEq
      refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
        (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (gw, ()) hgwEq => ?_)
      peel_blocks; dsimp only at hgwEq; subst hgwEq
      change wp Γ Q X (grpAfterHdrSub probPtr betaPtr thetaPtr outPtr tauHi ps.n 0#64 g1 0#32 0#64)
        mem
      rw [grpDispCase1Slice_eq probPtr betaPtr thetaPtr outPtr tauHi ps.n 0#64 g1 0#32 0#64]
      unfold grpDispCase1Slice
      have hnf := uitofp64_exact_lt_2_53 ps.n.toNat (by omega)
      have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by rw [hnf.2, hPn]
      have hChain := grpComp_scalar_chain hn1 hnM Reg.M_rHat_nonneg
        (regime_M_rHat_le_422 Reg) htauNN htauSqUb
      have hChain1 := hChain.1; have hChain21 := hChain.2.1; have hChain22 := hChain.2.2
      clear hChain
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (f64OfInt (ps.n.toNat : Int), 0x3CA0000000000000#64, ())) rfl
            (hMulHi (f64OfInt (ps.n.toNat : Int), 0x3CA0000000000000#64, ()) mem _ X
              ⟨hnf.1, f64IsFinite_u64, by rw [hnfV, f64ValRat_u64]; exact hChain1,
                fun nuHi hnuF hnuGe hnuLe => ?_⟩)
          rw [hnfV, f64ValRat_u64] at hnuGe hnuLe
          obtain ⟨hden950, hC1⟩ := hChain22 nuHi hnuGe hnuLe
          clear hChain22
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (0x3FF0000000000000#64, nuHi, ())) rfl
                (hSubLo (0x3FF0000000000000#64, nuHi, ()) mem _ X
                  ⟨f64IsFinite_one, hnuF, by rw [f64ValRat_one]; exact hden950,
                    fun denomLo hdenF hdenGe hdenLe => ?_⟩)
              rw [f64ValRat_one] at hdenGe hdenLe
              obtain ⟨hden34, hdiv950, hC2⟩ := hC1 denomLo hdenGe hdenLe
              clear hC1
              have h34Pos : (0 : Rat) < (3 : Rat) / 4 := rat_div_pos (by decide) (by decide)
              have hdenPos : 0 < f64ValRat denomLo := by clear hChain1 hChain21 hC2; grind
              have hdenNe : f64ValRat denomLo ≠ 0 := by clear hChain1 hChain21 hC2; grind
              sym =>
                fsteps_nogrp
                fjoin0_same False
                fsteps_nogrp
                · ftactic =>
                    refine head_wp_call (vs := (nuHi, denomLo, ())) rfl
                      (hDivHi (nuHi, denomLo, ()) mem _ X
                        ⟨hnuF, hdenF, hdenNe, hdiv950, fun coeffHi hcF hcGe hcLe => ?_⟩)
                    obtain ⟨hcNN, hcUb, homc950, hct950, hC3⟩ := hC2 coeffHi hcGe hcLe
                    clear hC2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (f64OfInt (ps.n.toNat : Int), 1#64, ())) rfl
                          (hMulHi (f64OfInt (ps.n.toNat : Int), 1#64, ()) mem _ X
                            ⟨hnf.1, f64IsFinite_ivEta,
                              by rw [hnfV, f64ValRat_ivEta]; exact hChain21,
                              fun nEtaHi hneF hneGe hneLe => ?_⟩)
                        rw [hnfV, f64ValRat_ivEta] at hneGe hneLe
                        obtain ⟨hediv950, hC4⟩ := hC3 nEtaHi hneGe hneLe
                        clear hC3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (nEtaHi, denomLo, ())) rfl
                              (hDivHi (nEtaHi, denomLo, ()) mem _ X
                                ⟨hneF, hdenF, hdenNe, hediv950, fun etaN hetaF hetaGe hetaLe => ?_⟩)
                            obtain ⟨hetaNN, hetaUb, heta450, hC5⟩ := hC4 etaN hetaGe hetaLe
                            clear hC4
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine head_wp_call (vs := (0x3FF0000000000000#64, coeffHi, ())) rfl
                                  (hSubLo (0x3FF0000000000000#64, coeffHi, ()) mem _ X
                                    ⟨f64IsFinite_one, hcF, by rw [f64ValRat_one]; exact homc950,
                                      fun oneMcLo homcF homcGe homcLe => ?_⟩)
                                rw [f64ValRat_one] at homcGe homcLe
                                obtain ⟨homc34, hinv950, hC6⟩ := hC5 oneMcLo homcGe homcLe
                                clear hC5
                                have homcPos : 0 < f64ValRat oneMcLo := by
                                  clear hChain1 hChain21 hC6; grind
                                have homcNe : f64ValRat oneMcLo ≠ 0 := by
                                  clear hChain1 hChain21 hC6; grind
                                sym =>
                                  fsteps_nogrp
                                  fjoin0_same False
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine head_wp_call (vs :=
                                        (0x3FF0000000000000#64, oneMcLo, ())) rfl
                                        (hDivHi (0x3FF0000000000000#64, oneMcLo, ()) mem _ X
                                          ⟨f64IsFinite_one, homcF, homcNe,
                                            by rw [f64ValRat_one]; exact hinv950,
                                            fun inv1mcHi hinvF hinvGe hinvLe => ?_⟩)
                                      rw [f64ValRat_one] at hinvGe hinvLe
                                      obtain ⟨hinvNN, hinv32, hC7⟩ := hC6 inv1mcHi hinvGe hinvLe
                                      clear hC6
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine head_wp_call (vs := (coeffHi, tauHi, ())) rfl
                                            (hMulHi (coeffHi, tauHi, ()) mem _ X
                                              ⟨hcF, htauF, hct950, fun ctHi hctF hctGe hctLe => ?_⟩)
                                          obtain ⟨hctNN, hctUb, hct450⟩ := hC7 ctHi hctGe hctLe
                                          clear hC7
                                          have hnEtaBd : (P.n : Rat) * eta64 ≤
                                            f64ValRat nEtaHi := by
                                            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
                                              (Rat.le_of_lt eta64_pos)
                                            grind
                                          have hetaNBd : ((P.n : Rat) * eta64) / f64ValRat denomLo ≤
                                              f64ValRat etaN := by
                                            have hdiv :=
                                              rat_div_le_div_of_nonneg_right hnEtaBd hdenPos
                                            exact Rat.le_trans hdiv hetaGe
                                          have hNormCtx : NormDotCtx P.n
                                              (fun i => f64ValRat (thetaWs.getD i.val 0#64))
                                              inv1mcHi ctHi etaN :=
                                            ⟨nuHi, denomLo, coeffHi, oneMcLo, tauHi, hnuGe, hdenLe,
                                              hdenPos, hcGe, hetaNBd, homcLe, homcPos, hinvGe,
                                              hinvNN, htauNN, htauSqGe, hctGe, hctNN⟩
                                          sym =>
                                            fsteps_nogrp
                                            fjoin0_same False
                                            fsteps_nogrp
                                            · fjoin0_same
                                              · ftactic =>
                                                  exact case1_bwen_comp_wp (Reg :=
                                                    Reg) hAddHi hDot hDotNorm
                                                    hEncPair hCoord hVal hNg0 hRhoSep hthetaL
                                                      hThetaBd rfl
                                                    hg1Eq htauNN htauSqUb hinvF hinvNN hinv32 hetaF
                                                      hetaNN
                                                    hetaUb heta450 hctF hctNN hctUb hct450 hNormCtx
                                                      hPres0
                                                    hf0 hQflat
                                              fsteps_nogrp
                                            · tactic =>
                                                exact False.elim
                                                  (not_iv_is_finite_false hctF (by assumption))
                                            · tactic =>
                                                exact False.elim
                                                  (not_iv_is_finite_false hetaF (by assumption))
                                            · tactic =>
                                                exact False.elim
                                                  (not_iv_is_finite_false hinvF (by assumption))
                                  · tactic =>
                                      have hgt := (fcmpLeaf_gt_zero_iff homcF).mpr homcPos
                                      have hfl : fcmpLeaf .gt .d oneMcLo 0#64 = false :=
                                        (by assumption)
                                      rw [hgt] at hfl; cases hfl
                                  · tactic =>
                                      exact False.elim
                                        (not_iv_is_finite_false homcF (by assumption))
                · tactic =>
                    have hgt := (fcmpLeaf_gt_zero_iff hdenF).mpr hdenPos
                    have hfl : fcmpLeaf .gt .d denomLo 0#64 = false := (by assumption)
                    rw [hgt] at hfl; cases hfl
                · tactic => exact False.elim (not_iv_is_finite_false hdenF (by assumption))

/-! ## 5. `bwen_dual_lower_comp_wp` (Tier-1 `P.ng = 0`) -/

private theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i) {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
        (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

private theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

set_option maxHeartbeats 500000 in
public theorem bwen_dual_lower_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64CompSpec)
    (hGrpConj : Γ.Has "bwen_group_conj_hi" bwenGroupConjHiCompSpec) :
    ∀ xs m Q X, bwenDualLowerCompSpec xs m Q X → Func.wp Γ bwen_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, thetaWs, out0, Rm,
      hm, hVal, hNg0, hRhoSep, hbetaL, hthetaL, hThetaBd, hQ⟩
  unfold Func.wp bwen_dual_lower_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hQp : BoxP (∀ (out' : BwenCertOutStruct) (m' : Mem 64),
      out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi → out'.rad_hi = out0.rad_hi →
      out'.certified = out0.certified → out'.screenedCount = out0.screenedCount →
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
      f64IsFinite out'.D_lo = true →
      (∃ C : Fin P.effNg → Rat,
        f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
        ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
      B.dualObj θ - Reg.E_dual_lo ≤ f64ValRat out'.D_lo →
      f64ValRat out'.D_lo ≤ B.dualObj θ →
      Q (true, ()) m') := ⟨hQ⟩
  clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hn1 := P.hn.1; have hnM := P.hn.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn58 : ps.n.toNat < 2 ^ 58 := by omega
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal : ∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧ f64ValRat (pb.yWs.getD i.val 0#64) = P.y i :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMrH422 := regime_M_rHat_le_422 Reg
  have hn20 : (P.n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hYR870 : (ps.n.toNat : Rat) * Reg.M_y * Reg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := P.n)) Reg.hMy hn20 Reg.hNoOverflow.2.1
    rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) Reg.hMy)
      Reg.M_rHat_nonneg h1 hMrH422
    rw [← pow2Z_add] at h2; exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hRR870 : (ps.n.toNat : Rat) * ratSq Reg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 := rat_mul_le_mul Reg.M_rHat_nonneg Reg.M_rHat_nonneg hMrH422 hMrH422
    rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg Reg.M_rHat) hn20 h1
    rw [← pow2Z_add] at h2; exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  let Rprob : Mem 64 → Prop :=
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws)
  let Rbeta : Mem 64 → Prop := if betaPtr = 0#64 then emp else array64 betaPtr betaWs
  have hProbEq : ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ Rm) m0 ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
          outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
        (Rprob ⋆ Rbeta ⋆ Rm)) m0 := by
    intro outS m0
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
    dsimp only [Rprob, Rbeta]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  have hm0 := (hProbEq out0 mem).mp hm; clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: verify finiteness of `theta[0..n)` (all finite!)
      refine wp_loop_inv_same (ts := [i64]) (fun (i, ()) => i.toNat ≤ P.n)
        (fun (i, ()) => P.n - i.toNat)
        (fun Jt hJt => by sym => fsteps; tactic => exact Nat.zero_le _)
        (fun Jt (i, ()) hiLe ihT => ?_)
      sym =>
        fsteps_nogrp
        · tactic => have hi1 := bv64_add1_toNat i (by omega); rw [hi1]; omega
        · tactic => have hi1 := bv64_add1_toNat i (by omega); rw [hi1]; omega
        · tactic =>
            have hiLt : i.toNat < P.n := by omega
            have hgt := getElem_eq_getD thetaWs 0#64 (i := i.toNat) (j := i.toNat) (by omega) rfl
            exact False.elim (not_iv_is_finite_false (hgt.symm ▸ (hThetaBd ⟨i.toNat,
              hiLt⟩).1) (by assumption))
        · ftactic =>
            have hmDot : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆
                cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                  BwenCertOutRest outPtr out0 ⋆ Rm)) mem := by
              have hm := (hProbEq out0 mem).mpr hm0
              rw [bwenCertOutMem_split_tmp] at hm; exact sep_cast hm (by ac_rfl)
            have hYT : ∀ mR,
                (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                  BwenCertOutRest outPtr out0 ⋆ Rm) mR →
                (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧
                (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := fun mR hmR =>
              ⟨by unfold ProbMem at hmR
                  exact ⟨BwenProbMem probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    (if ps.nGroups = 0#64 then emp
                     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                          array64 ps.pGroupW pb.gWws) ⋆
                    Rbeta ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr out0 ⋆ Rm,
                    sep_cast hmR (by ac_rfl)⟩,
               ⟨ProbMem probPtr ps pb ⋆ Rbeta ⋆ BwenCertOutRest outPtr out0 ⋆ Rm,
                sep_cast hmR (by ac_rfl)⟩⟩
            refine head_wp_call
              (vs := (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
              (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
                ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _, Reg.M_y, Reg.M_rHat, hmDot, hYT,
                  by omega, by omega, by omega, by omega, Reg.hMy, Reg.M_rHat_nonneg, hYR870,
                  fun i => by
                    have hYi := hYVal ⟨i.val, by omega⟩
                    have hTi := hThetaBd ⟨i.val, by omega⟩
                    exact ⟨hYi.1, by rw [hYi.2]; exact Reg.hy ⟨i.val, by omega⟩, hTi.1, hTi.2⟩,
                  fun lo1 hi1 m1 hm1 hlo1F _ hlo1Lo hlo1Hi _ _ => ?_⟩)
            let out1 : BwenCertOutStruct := { out0 with tmp_lo := lo1, tmp_hi := hi1 }
            have hm1Re : (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                BwenCertOutMem outPtr out1 ⋆ Rm) m1 := by
              rw [← bwenCertOutMem_join_tmp outPtr out0 lo1 hi1]; exact sep_cast hm1 (by ac_rfl)
            have hm1Exp := (hProbEq out1 m1).mp hm1Re
            clear hm1
            rw [dot_eq_prob_y (fun i => (hYVal i).2) hPn] at hlo1Lo hlo1Hi
            rw [hPn] at hlo1Lo
            dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                have hmNorm : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                    cell64 (outPtr + 40#64) out1.tmp_hi ⋆ array64 thetaPtr thetaWs ⋆
                    (ProbMem probPtr ps pb ⋆ Rbeta ⋆ BwenCertOutRest outPtr out1 ⋆ Rm)) m1 := by
                  rw [bwenCertOutMem_split_tmp] at hm1Re; exact sep_cast hm1Re (by ac_rfl)
                refine head_wp_call
                  (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                  (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
                    ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _, Reg.M_rHat, hmNorm,
                      by omega, by omega, by omega, Reg.M_rHat_nonneg, hRR870,
                      fun i => hThetaBd ⟨i.val, by omega⟩,
                      fun lo2 hi2 m2 hm2 _ hhi2F _ _ hhi2Lo hhi2Hi => ?_⟩)
                let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo2, tmp_hi := hi2 }
                have hm2Re : (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                    BwenCertOutMem outPtr out2 ⋆ Rm) m2 := by
                  rw [← bwenCertOutMem_join_tmp outPtr out1 lo2 hi2]; exact sep_cast hm2 (by ac_rfl)
                have hm2Exp := (hProbEq out2 m2).mp hm2Re
                clear hm2
                rw [normSq_congr_dim hPn thetaWs] at hhi2Lo hhi2Hi
                rw [hPn] at hhi2Hi
                dsimp only
                have hhi2NN : 0 ≤ f64ValRat hi2 := Rat.le_trans (normSq_nonneg θ) hhi2Lo
                have hhi2_900 : f64ValRat hi2 ≤ pow2Z 900 := by
                  have hNormUb : normSq θ ≤ (P.n : Rat) * ratSq Reg.M_rHat := by
                    unfold normSq; rw [← finSum_const (n := P.n)]
                    refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
                      rw [rat_abs_eq Reg.M_rHat, ite_eq_left Reg.M_rHat_nonneg]
                      exact (hThetaBd i).2)
                  have h32nu : 32 * (P.n : Rat) * u64 ≤ 1 := by
                    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
                    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
                      unfold u64; rw [← pow2Z_add]; rfl
                    have h32 : 32 * pow2Z (-33) = pow2Z (-28) := by
                      rw [show (-28 : Int) = ((5 : Nat) : Int) + (-33) by omega,
                        pow2Z_add, pow2Z_ofNat_eq 5]; grind
                    have hle := pow2Z_le_of_le (show (-28 : Int) ≤ 0 by omega)
                    rw [pow2Z_zero] at hle; grind
                  have h32ne : 32 * (P.n : Rat) * eta64 ≤ pow2Z 870 := by
                    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
                    have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
                      unfold eta64; rw [← pow2Z_add]; rfl
                    have h32 : 32 * pow2Z (-1055) = pow2Z (-1050) := by
                      rw [show (-1050 : Int) = ((5 : Nat) : Int) + (-1055) by omega,
                        pow2Z_add, pow2Z_ofNat_eq 5]; grind
                    have hle := pow2Z_le_of_le (show (-1050 : Int) ≤ 870 by omega); grind
                  have hm := Rat.mul_le_mul_of_nonneg_right h32nu
                    (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg Reg.M_rHat))
                  have h872 : pow2Z 872 = 4 * pow2Z 870 := by
                    rw [show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
                        show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
                  have hle := pow2Z_le_of_le (show (872 : Int) ≤ 900 by omega)
                  have := pow2Z_pos 870; rw [hPn] at hRR870; grind
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (hi2, ())) rfl
                      (hSqrtHi (hi2, ()) m2 _ X
                        ⟨hhi2F, hhi2NN, hhi2_900, fun tauHi htauF htauNN htauSq0 htauSqrtUb => ?_⟩)
                    have hFit := dualLowerComp_fit_ub Reg (fun i => (hThetaBd i).2)
                      hlo1Lo hlo1Hi hhi2Lo hhi2Hi htauNN htauSqrtUb
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (0x3FE0000000000000#64, hi2, ())) rfl
                          (hMulHi (0x3FE0000000000000#64, hi2, ()) m2 _ X
                            ⟨f64IsFinite_half, hhi2F, by rw [f64ValRat_half]; exact hFit.2.1,
                              fun halfTt hhalfF hhalfGe hhalfLe => ?_⟩)
                        rw [f64ValRat_half] at hhalfGe hhalfLe
                        obtain ⟨hdiff950, hStepDf⟩ := hFit.2.2 halfTt hhalfGe hhalfLe
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (lo1, halfTt, ())) rfl
                              (hSubLo (lo1, halfTt, ()) m2 _ X
                                ⟨hlo1F, hhalfF, hdiff950, fun dualFitLo hdfF hdfGe hdfLe => ?_⟩)
                            obtain ⟨hdfUb, hdfLo, hdfAbs⟩ := hStepDf dualFitLo hdfGe hdfLe
                            sym =>
                              fsteps_nogrp
                              fjoin0_same False
                              fsteps_nogrp
                              · ftactic =>
                                  -- `ng = bwen_eff_n_groups(prob)` => `ng = 1#64`
                                  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 1#64)
                                    (fun _ _ => by sym => fsteps; tactic => rfl)
                                    (fun _ (ng, ()) hngEq => ?_)
                                  peel_blocks; dsimp only at hngEq; subst hngEq
                                  -- Loop 2 (`g < 1#64`): executes once at `g = 0#64`
                                  refine wp_loop_inv (ts := [f64, i64])
                                    (fun (omHi, g, ()) ml =>
                                      (g = 0#64 ∧ omHi = 0#64 ∧ ml = m2) ∨
                                      (g = 1#64 ∧ f64IsFinite omHi = true ∧
                                        ∃ outL : BwenCertOutStruct,
                                          outL.P_hi = out0.P_hi ∧ outL.gap_hi = out0.gap_hi ∧
                                          outL.rad_hi = out0.rad_hi ∧
                                            outL.certified = out0.certified ∧
                                          outL.screenedCount = out0.screenedCount ∧
                                          (ProbMem probPtr ps pb ⋆ Rbeta ⋆
                                            array64 thetaPtr thetaWs ⋆
                                            BwenCertOutMem outPtr outL ⋆ Rm) ml ∧
                                          (∃ C : Fin P.effNg → Rat,
                                            finSum C ≤ f64ValRat omHi ∧
                                            ∀ k : Fin P.effNg,
                                              P.BlockConjBound k (P.xtVec θ) (C k)) ∧
                                          (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 ∧
                                          (∀ dLo : BitVec 64,
                                            f64ValRat dualFitLo - f64ValRat omHi -
                                              4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs -
                                              4 * eta64 ≤ f64ValRat dLo →
                                            f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omHi →
                                            B.dualObj θ - Reg.E_dual_lo ≤ f64ValRat dLo ∧
                                            f64ValRat dLo ≤ B.dualObj θ)))
                                    (fun (_, g, ()) _ => 1 - g.toNat)
                                    (fun Jg hJg => by
                                      sym => fsteps; tactic => exact Or.inl ⟨rfl, rfl, rfl⟩)
                                    (fun Jg (omHi, g, ()) ml hinvG ihG => ?_)
                                  rcases hinvG with ⟨rfl, rfl, rfl⟩ |
                                    ⟨rfl, homF, outL, hp, hgE, hr, hcert, hs, hml, hCex, hSub950,
                                      hStepD⟩
                                  · sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine head_wp_call
                                          (vs :=
                                            (probPtr, 0#64, betaPtr, thetaPtr, outPtr, tauHi,
                                            ())) rfl
                                          (hGrpConj (probPtr, 0#64, betaPtr, thetaPtr, outPtr,
                                            tauHi, ())
                                            ml _ X
                                            ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg,
                                              betaWs, thetaWs, out2, Rm, hm2Re, hVal, hNg0, rfl,
                                                hRhoSep,
                                              hbetaL, hthetaL, hThetaBd, htauF, htauNN,
                                              Rat.le_trans hhi2Lo htauSq0, hFit.1,
                                              fun ogHi outL' ml' _ hp' hgE' hr' hc' hs' _ hml'
                                                hogF hOgB hogLo hogUb => ?_⟩)
                                        have hml'Exp := (hProbEq outL' ml').mp hml'
                                        have hFin :=
                                          dualLowerComp_final_ub Reg (fun i => (hThetaBd i).2)
                                          hdfUb hdfLo hdfAbs hogLo hogUb
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine head_wp_call (vs := (0#64, ogHi, ())) rfl
                                                (hAddHi (0#64, ogHi, ()) ml' _ X
                                                  ⟨f64IsFinite_zero, hogF,
                                                    by rw [f64ValRat_zero]; exact hFin.1,
                                                    fun omHi' homF' homGe homLe => ?_⟩)
                                              rw [f64ValRat_zero] at homGe homLe
                                              obtain ⟨hsub950', hStepD'⟩ := hFin.2 omHi' homGe homLe
                                              sym =>
                                                fsteps_nogrp
                                                · tactic => decide
                                                · tactic =>
                                                    refine Or.inr ⟨rfl, homF', outL', hp', hgE',
                                                      hr',
                                                      hc', hs', hml', ?_, hsub950', hStepD'⟩
                                                    refine ⟨fun _ => f64ValRat ogHi, ?_, fun k =>
                                                      ?_⟩
                                                    · rw [finSum_const]
                                                      simp only [hNg0, beq_self_eq_true, ↓reduceIte]
                                                      grind
                                                    · have hlt : k.val < 1 := by
                                                        have := k.isLt
                                                        unfold UnifiedProb.effNg at this
                                                        simp only [hNg0, beq_self_eq_true,
                                                          ↓reduceIte] at this
                                                        exact this
                                                      have hpos : 0 < P.effNg := by
                                                        unfold UnifiedProb.effNg; simp [hNg0]
                                                      have hk0 : k = ⟨0, hpos⟩ :=
                                                        Fin.ext (show k.val = 0 by omega)
                                                      rw [hk0]; exact hOgB hpos
                                                · tactic =>
                                                    exact False.elim
                                                      (not_iv_is_finite_false homF' (by assumption))
                                          · tactic =>
                                              exact False.elim
                                                (not_iv_is_finite_false hogF (by assumption))
                                  · have hmlExp := (hProbEq outL ml).mp hml
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine head_wp_call (vs := (dualFitLo, omHi, ())) rfl
                                          (hSubLo (dualFitLo, omHi, ()) ml _ X
                                            ⟨hdfF, homF, hSub950, fun dLo hdF hdGe hdLe => ?_⟩)
                                        obtain ⟨hDualLo, hDualHi⟩ := hStepD dLo hdGe hdLe
                                        sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              let outF : BwenCertOutStruct :=
                                                { outL with D_lo := dLo }
                                              refine hQp.unbox outF _ hp hgE hr hcert hs
                                                ((hProbEq outF _).mpr ?_) hdF ?_ hDualLo hDualHi
                                              · dsimp only [outF]; framecalc
                                              · rcases hCex with ⟨C, hCSum, hCBd⟩
                                                exact ⟨C, by dsimp only [outF]; grind, hCBd⟩
                                          · tactic =>
                                              exact False.elim
                                                (not_iv_is_finite_false hdF (by assumption))
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false htauF (by assumption))
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false hdfF (by assumption))

#assert_std3 bwen_group_conj_hi_comp_wp
#assert_std3 bwen_dual_lower_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerComp
