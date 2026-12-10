/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `NumOpt.Proofs.Solver.PrecomputeNorms`: WP Proof for `bwen_vsolv_precompute_norms` (`<= std3`)

Verifies `bwen_vsolv_precompute_norms` (`bwen_verified_solver.h:383-423`) against
`bwenVsolvPrecomputeNormsSpec`:
1. Loop 1 (`j < p`): computes `col_norm2[j] = bwen_vsolv_dot(xj, xj, n)` (proving completeness
   `ok = true` and `ColNorm2Ok` whenever `∀ i j, |X_ij| ≤ 2^200`) and certified upper bound
   `col_norm_hi[j]` via `iv_norm2_sq_f64` + `f64_sqrt_hi` failing closed to `+∞` (`ColNormHiOk`).
2. Loop 2 (`g < effNg`) with inner Loop 2a (`j ∈ [g0, g1)`): computes `grp_frob[g]` failing closed
   to `+∞` while preserving `col_norm2`, `col_norm_hi`, and all other state buffers.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrecomputeNorms

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem wp_join_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', P xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group P hbody hentry

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private def probRestMem (p : BitVec 64) (ps : BwenProbStruct) : Mem 64 → Prop :=
  array64 (p + 32#64) [ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
  array64 (p + 88#64) [ps.pGroupKind, ps.pGroupW]

private theorem bwenProbMem_split_norms (p : BitVec 64) (ps : BwenProbStruct) :
    BwenProbMem p ps =
      (cell64 p ps.n ⋆ cell64 (p + 8#64) ps.p ⋆ cell64 (p + 16#64) ps.nGroups ⋆
        cell64 (p + 24#64) ps.pX ⋆ cell64 (p + 80#64) ps.pGroupPtr ⋆ probRestMem p ps) := by
  unfold BwenProbMem BwenProbStruct.toWords probRestMem
  rw [array64_split_at p _ 4 (by simp),
    array64_split_add p _ 4 6 (by simp),
    array64_split_add p _ 10 1 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change ((cell64 p ps.n ⋆ (cell64 (p + 8#64) ps.p ⋆
      (cell64 (p + 8#64 + 8#64) ps.nGroups ⋆ (cell64 (p + 8#64 + 8#64 + 8#64) ps.pX ⋆ emp)))) ⋆
      (array64 (p + 32#64) [ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        ((cell64 (p + 80#64) ps.pGroupPtr ⋆ emp) ⋆
          array64 (p + 88#64) [ps.pGroupKind, ps.pGroupW]))) = _
  rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
    show p + 16#64 + 8#64 = p + 24#64 by bv_omega, sep_emp, sep_emp]
  ac_rfl

private def stateRestMem (p : BitVec 64) (s : BwenVsolvStateStruct) : Mem 64 → Prop :=
  array64 p [s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.rad_hi] ⋆
  array64 (p + 48#64)
    [s.cert.certified, s.cert.screenedCount, s.cert.errCode, s.pBeta, s.pTheta, s.pScreen] ⋆
  array64 (p + 120#64) [s.pR, s.pWork2n, s.pBetaPrev, s.pBetaTmp, s.pRTmp, s.iters]

private theorem bwenVsolvStateMem_split_norms (p : BitVec 64) (s : BwenVsolvStateStruct) :
    BwenVsolvStateMem p s =
      (cell64 (p + 32#64) s.cert.tmp_lo ⋆ cell64 (p + 40#64) s.cert.tmp_hi ⋆
        cell64 (p + 96#64) s.pColNorm2 ⋆ cell64 (p + 104#64) s.pColNormHi ⋆
        cell64 (p + 112#64) s.pGrpFrob ⋆ stateRestMem p s) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords stateRestMem
  rw [array64_split_at p _ 4 (by simp),
    array64_split_add p _ 4 2 (by simp),
    array64_split_add p _ 6 6 (by simp),
    array64_split_add p _ 12 3 (by simp)]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.rad_hi] ⋆
      ((cell64 (p + 32#64) s.cert.tmp_lo ⋆
        (cell64 (p + 32#64 + 8#64) s.cert.tmp_hi ⋆ emp)) ⋆
       (array64 (p + 48#64)
          [s.cert.certified, s.cert.screenedCount, s.cert.errCode, s.pBeta, s.pTheta, s.pScreen] ⋆
        ((cell64 (p + 96#64) s.pColNorm2 ⋆
          (cell64 (p + 96#64 + 8#64) s.pColNormHi ⋆
            (cell64 (p + 96#64 + 8#64 + 8#64) s.pGrpFrob ⋆ emp))) ⋆
         array64 (p + 120#64) [s.pR, s.pWork2n, s.pBetaPrev, s.pBetaTmp, s.pRTmp, s.iters])))) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega,
    show p + 96#64 + 8#64 = p + 104#64 by bv_omega,
    show p + 104#64 + 8#64 = p + 112#64 by bv_omega, sep_emp, sep_emp]
  ac_rfl

private def setTmp (s : BwenVsolvStateStruct) (lo hi : BitVec 64) : BwenVsolvStateStruct :=
  { s with cert := { s.cert with tmp_lo := lo, tmp_hi := hi } }

private def setNormBufs (sb : VsolvBufs) (cn2 cnh gf : List (BitVec 64)) : VsolvBufs :=
  { sb with cn2Ws := cn2, cnhWs := cnh, gfrobWs := gf }

private theorem colSlice_props {n n' : Nat} (hn : n' = n) {xCol : RVec n}
    {xjWs : List (BitVec 64)}
    (hx : ∀ i : Fin n, f64IsFinite (xjWs.getD i.val 0#64) = true ∧
      f64ValRat (xjWs.getD i.val 0#64) = xCol i) :
    (∀ i : Fin n', f64IsFinite (xjWs.getD i.val 0#64) = true) ∧
    dot (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64)) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    normSq (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64)) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    (∀ i : Fin n', 0 ≤ f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)) := by
  subst hn
  refine ⟨fun i => (hx i).1, ?_, ?_, ?_, fun i => ratSq_nonneg _⟩
  · unfold dot; exact finSum_congr fun i => by dsimp only; rw [(hx i).2]; rfl
  · refine finSum_congr fun i => ?_
    rw [(hx i).2, rat_abs_eq]
    exact ite_eq_left (ratSq_nonneg (xCol i))
  · unfold normSq; exact finSum_congr fun i => by dsimp only; rw [(hx i).2]

private theorem colSlice_abs_bound {n n' : Nat} (hn : n' = n) (hnM : n ≤ bwenMaxDim)
    {xCol : RVec n} {xjWs : List (BitVec 64)}
    (hx : ∀ i : Fin n, f64ValRat (xjWs.getD i.val 0#64) = xCol i)
    (hb : ∀ i : Fin n, (xCol i).abs ≤ pow2Z 200) :
    2 * finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) +
      2 * (n' : Rat) * eta64 < pow2Z 900 := by
  subst hn
  have hEq : finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n' => (xCol i * xCol i).abs) :=
    finSum_congr fun i => by rw [hx i]
  rw [hEq]
  exact colSq_dot_bound_of_pow200 hnM hb

private theorem mul_toNat_col {j nB : BitVec 64} {n p : Nat}
    (hPn : nB.toNat = n) (hj : j.toNat < p) (hnM : n ≤ bwenMaxDim) (hpM : p ≤ bwenMaxDim) :
    (j * nB).toNat = j.toNat * n := by
  rw [BitVec.toNat_mul, hPn]
  have h1 := Nat.mul_le_mul (show j.toNat ≤ 1048576 by unfold bwenMaxDim at hpM; omega)
    (show n ≤ 1048576 by unfold bwenMaxDim at hnM; omega)
  exact Nat.mod_eq_of_lt (by omega)

private theorem col_off_bound {j n p len : Nat} (hj : j < p) (hlen : len = n * p) :
    j * n + n ≤ len := by
  have h1 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p n] at h1; omega

private theorem colSlice_len_getD {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) :
    ((xWs.drop off).take n).length = n ∧
    ∀ i : Fin n, ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  refine ⟨by simp; omega, fun i => ?_⟩
  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 (by omega) rfl]

private theorem bv64_add1_of_lt_maxDim (x : BitVec 64) {m : Nat}
    (hlt : x.toNat < m) (hm : m ≤ bwenMaxDim) :
    (x + 1).toNat = x.toNat + 1 ∧ x.toNat + 1 ≤ m ∧ m - (x.toNat + 1) < m - x.toNat := by
  have h1 := bv64_add1_toNat x (by unfold bwenMaxDim at hm; omega)
  exact ⟨h1, by omega, by omega⟩

private theorem lt_2_58_of_le_maxDim {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 58 := by
  unfold bwenMaxDim at h; omega

private theorem eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnlt : ¬(a < b)) : a = b := by omega

private theorem lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b := by omega

private theorem fin_lt_of_ng_zero {ng : Nat} (h0 : ng = 0)
    (gF : Fin (if ng == 0 then 1 else ng)) : gF.val = 0 := by
  have := gF.isLt; simp only [h0, beq_self_eq_true, ↓reduceIte] at this; omega

private theorem ng_pos_of_bv_ne {nG : BitVec 64} {ng : Nat} (h : nG.toNat = ng)
    (hne : nG ≠ 0#64) : 0 < ng := by
  have : nG.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
  omega

private theorem effNg_lt_of_pos {ng g : Nat} (hpos : 0 < ng)
    (hg : g < if ng == 0 then 1 else ng) : g < ng := by
  have hne : (ng == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hg; exact hg

set_option maxHeartbeats 600000 in
/-- `bwen_vsolv_precompute_norms` satisfies `bwenVsolvPrecomputeNormsSpec`. -/
public theorem bwen_vsolv_precompute_norms_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec) :
    ∀ xs m Q X, bwenVsolvPrecomputeNormsSpec xs m Q X →
      Func.wp Γ bwen_vsolv_precompute_norms_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hwf, hQ⟩
  unfold Func.wp bwen_vsolv_precompute_norms_body
  rcases hVal with ⟨hPn, hPp, hPng, _, _, _, _, _, _, _, _,
    hxL, _, _, _, _, _, _, hgL, hX, _, _, hGpos, hGzero⟩
  rcases hwf with ⟨hbL, hthL, hscL, hcn2L0, hcnhL0, hgfL0, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hEffNgLe : P.effNg ≤ bwenMaxDim := by
    unfold UnifiedProb.effNg; have := P.hp.1; have := P.hng; split <;> omega
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  let grpRestMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws
  obtain ⟨Rconst, hRconstDef⟩ : ∃ Rconst : Mem 64 → Prop, Rconst =
    (probRestMem probPtr ps ⋆ stateRestMem stPtr st ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      grpRestMem ⋆
      array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pR sb.rWs ⋆
      array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
      array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R) := ⟨_, rfl⟩
  let MemState (tmpLo tmpHi : BitVec 64) (cn2Ws cnhWs gfrobWs : List (BitVec 64))
      (m0 : Mem 64) : Prop :=
    (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
     cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 24#64) ps.pX ⋆
     cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
     cell64 (stPtr + 32#64) tmpLo ⋆ cell64 (stPtr + 40#64) tmpHi ⋆
     cell64 (stPtr + 96#64) st.pColNorm2 ⋆ cell64 (stPtr + 104#64) st.pColNormHi ⋆
     cell64 (stPtr + 112#64) st.pGrpFrob ⋆
     array64 ps.pX pb.xWs ⋆
     array64 st.pColNorm2 cn2Ws ⋆
     array64 st.pColNormHi cnhWs ⋆
     array64 st.pGrpFrob gfrobWs ⋆
     grpPtrMem ⋆ Rconst) m0
  have hGrpSplit :
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) = (grpPtrMem ⋆ grpRestMem) := by
    dsimp only [grpPtrMem, grpRestMem]
    by_cases h0 : ps.nGroups = 0#64
    · simp only [h0, ↓reduceIte, sep_emp]
    · simp only [h0, ↓reduceIte]; ac_rfl
  have hMemEq : ∀ tmpLo tmpHi cn2Ws cnhWs gfrobWs m0,
      (ProbMem probPtr ps pb ⋆
        VsolvStateMem stPtr (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs gfrobWs) ⋆ R) m0 ↔
      MemState tmpLo tmpHi cn2Ws cnhWs gfrobWs m0 := by
    intro tmpLo tmpHi cn2Ws cnhWs gfrobWs m0
    unfold ProbMem VsolvStateMem
    rw [bwenProbMem_split_norms, bwenVsolvStateMem_split_norms, hGrpSplit]
    dsimp only [setTmp, setNormBufs, stateRestMem, MemState]
    rw [hRconstDef]
    dsimp only [stateRestMem]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  clear hRconstDef hGrpSplit
  have hWfOf : ∀ tmpLo tmpHi cn2Ws cnhWs gfrobWs,
      cn2Ws.length = P.p → cnhWs.length = P.p → gfrobWs.length = P.effNg →
      VsolvBufsWf P.n P.p P.ng (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs gfrobWs) := by
    intro tmpLo tmpHi cn2Ws cnhWs gfrobWs h2 hh hgf
    exact ⟨hbL, hthL, hscL, h2, hh, hgf, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hRetFalse : ∀ tmpLo tmpHi cn2Ws cnhWs m0,
      cn2Ws.length = P.p → cnhWs.length = P.p →
      MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m0 →
      ¬(∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
      Q (false, ()) m0 := by
    intro tmpLo tmpHi cn2Ws cnhWs m0 h2 hh hm0 hnotB
    exact hQ false (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs sb.gfrobWs) m0
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
      (hWfOf tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs h2 hh hgfL0)
      ((hMemEq tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m0).mpr hm0)
      (fun hB => absurd hB hnotB) (fun h => nomatch h)
  have hm0 :
      (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
       cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 24#64) ps.pX ⋆
       cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
       cell64 (stPtr + 32#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 40#64) st.cert.tmp_hi ⋆
       cell64 (stPtr + 96#64) st.pColNorm2 ⋆ cell64 (stPtr + 104#64) st.pColNormHi ⋆
       cell64 (stPtr + 112#64) st.pGrpFrob ⋆
       array64 ps.pX pb.xWs ⋆
       array64 st.pColNorm2 sb.cn2Ws ⋆
       array64 st.pColNormHi sb.cnhWs ⋆
       array64 st.pGrpFrob sb.gfrobWs ⋆
       grpPtrMem ⋆ Rconst) mem :=
    (hMemEq st.cert.tmp_lo st.cert.tmp_hi sb.cn2Ws sb.cnhWs sb.gfrobWs mem).mp hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: `while (j < p)`
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => j.toNat ≤ P.p ∧
          ∃ (tmpLo tmpHi : BitVec 64) (cn2Ws cnhWs : List (BitVec 64)),
            cn2Ws.length = P.p ∧ cnhWs.length = P.p ∧
            MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs ml ∧
            ∀ k : Fin P.p, k.val < j.toNat →
              let w2 := cn2Ws.getD k.val 0#64
              let wh := cnhWs.getD k.val 0#64
              f64IsFinite w2 = true ∧ 0 ≤ f64ValRat w2 ∧
              ((∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ pow2Z 200) →
                (f64ValRat w2 - finSum (fun i : Fin P.n => ratSq (P.X i k))).abs ≤
                  2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n => ratSq (P.X i k)) +
                    2 * (P.n : Rat) * eta64) ∧
              (f64IsFinite wh = true →
                0 ≤ f64ValRat wh ∧
                finSum (fun i : Fin P.n => ratSq (P.X i k)) ≤ ratSq (f64ValRat wh)))
        (fun (j, ()) _ => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, st.cert.tmp_lo, st.cert.tmp_hi, sb.cn2Ws, sb.cnhWs,
              hcn2L0, hcnhL0, hm0, fun _ h => by simp at h⟩
      · clear hm0
        rcases hinv1 with ⟨hjLe, tmpLo, tmpHi, cn2Ws, cnhWs, hcn2L, hcnhL, hm1, hColInv⟩
        dsimp only [MemState] at hm1
        sym =>
          fsteps_nogrp
          · -- Loop 1 body (`j < p`)
            ftactic =>
              have hjLt : j.toNat < P.p := hPp ▸ (by assumption)
              let jF : Fin P.p := ⟨j.toNat, hjLt⟩
              let xjOff : Nat := j.toNat * P.n
              have hxjMul : (j * ps.n).toNat = xjOff := mul_toNat_col hPn hjLt hPnMax hPpMax
              have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) =
                  ps.pX + (j * ps.n) * 8#64 :=
                (addr_mul8 ps.pX (j * ps.n) xjOff hxjMul).symm
              have hxjBound : xjOff + P.n ≤ pb.xWs.length := col_off_bound hjLt hxL
              let xjWs : List (BitVec 64) := (pb.xWs.drop xjOff).take P.n
              have ⟨hxjWsL, hxjGetD⟩ := colSlice_len_getD hxjBound
              obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop, Rxj =
                (array64 ps.pX (pb.xWs.take xjOff) ⋆
                  array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
                    (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
              have hSliceEq : array64 ps.pX pb.xWs =
                  (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rxj) := by
                dsimp only [xjWs]; rw [hRxjDef]
                rw [array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
              clear hRxjDef
              have hxjVal : ∀ i : Fin P.n,
                  f64IsFinite (xjWs.getD i.val 0#64) = true ∧
                  f64ValRat (xjWs.getD i.val 0#64) = P.X i jF := fun i => by
                dsimp only [xjWs]; rw [hxjGetD i]; exact hX i jF
              have ⟨hxjFin, hxjDot, hxjAbsDot, hxjNormSq, hxjProdNN⟩ :=
                colSlice_props hPn hxjVal
              have hDotMem : ∀ mR, MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs mR →
                  (∃ Ra, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Ra) mR) ∧
                  (∃ Rb, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rb) mR) := by
                intro mR hmR
                dsimp only [MemState] at hmR
                rw [hSliceEq] at hmR
                have h1 : ∃ Ra, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Ra) mR :=
                  ⟨cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                    cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 24#64) ps.pX ⋆
                    cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
                    cell64 (stPtr + 32#64) tmpLo ⋆ cell64 (stPtr + 40#64) tmpHi ⋆
                    cell64 (stPtr + 96#64) st.pColNorm2 ⋆ cell64 (stPtr + 104#64) st.pColNormHi ⋆
                    cell64 (stPtr + 112#64) st.pGrpFrob ⋆
                    Rxj ⋆ array64 st.pColNorm2 cn2Ws ⋆ array64 st.pColNormHi cnhWs ⋆
                    array64 st.pGrpFrob sb.gfrobWs ⋆ grpPtrMem ⋆ Rconst,
                   sep_cast hmR (by ac_rfl)⟩
                exact ⟨h1, h1⟩
              refine head_wp_call
                (vs := (ps.pX + (j * ps.n) * 8#64, ps.pX + (j * ps.n) * 8#64, ps.n, ())) rfl
                (hDot (ps.pX + (j * ps.n) * 8#64, ps.pX + (j * ps.n) * 8#64, ps.n, ()) m1 _ X
                  ⟨xjWs, xjWs, MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs, hm1, hDotMem,
                    hxjWsL.trans hPn.symm, hxjWsL.trans hPn.symm,
                    lt_2_58_of_le_maxDim (hPn.symm ▸ hPnMax),
                    fun c2 hc2 => ?_⟩)
              have hc2OfBound : (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ pow2Z 200) →
                  f64IsFinite c2 = true ∧
                  (f64ValRat c2 - finSum (fun i : Fin P.n => ratSq (P.X i jF))).abs ≤
                    2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n => ratSq (P.X i jF)) +
                      2 * (P.n : Rat) * eta64 ∧
                  0 ≤ f64ValRat c2 := by
                intro hB
                have hres := hc2 (hPn.symm ▸ hPnMax) (fun i => ⟨hxjFin i, hxjFin i⟩)
                  (colSlice_abs_bound hPn hPnMax (fun i => (hxjVal i).2) (fun i => hB i jF))
                have hnn := hres.2.2 hxjProdNN
                have herr := hres.2.1
                rw [hxjDot, hxjAbsDot, hPn] at herr
                exact ⟨hres.1, herr, hnn⟩
              sym =>
                fsteps_nogrp
                · -- `c2` finite AND `c2 < 0.0` -> return false
                  tactic =>
                    refine hRetFalse tmpLo tmpHi cn2Ws cnhWs m1 hcn2L hcnhL hm1 fun hB => ?_
                    have ⟨hF, _, hNN⟩ := hc2OfBound hB
                    have hlt : f64ValRat c2 < 0 := (fcmpLeaf_lt_zero_iff hF).mp (by assumption)
                    grind
                · -- `c2` finite AND `!(c2 < 0.0)`: store `col_norm2[j] = c2`, then `cn_hi` join
                  ftactic =>
                    have hc2F : f64IsFinite c2 = true :=
                      (f64IsFinite_iff_expMask c2).mpr (by assumption)
                    have hc2LtFalse : fcmpLeaf .lt .d c2 0#64 = false := by assumption
                    have hc2NN : 0 ≤ f64ValRat c2 := by
                      have hnot : ¬(f64ValRat c2 < 0) := by
                        intro hlt
                        have ht := (fcmpLeaf_lt_zero_iff hc2F).mpr hlt
                        rw [hc2LtFalse] at ht; nomatch ht
                      grind
                    let cn2Ws' : List (BitVec 64) := cn2Ws.set j.toNat c2
                    have hcn2L' : cn2Ws'.length = P.p := by dsimp only [cn2Ws']; simp [hcn2L]
                    clear hm1
                    -- Join for `cn_hi` (`ts := [f64]`)
                    refine wp_join_eb (ts := [f64])
                      (fun (cnHi, ()) mJ =>
                        ∃ tmpLo' tmpHi' : BitVec 64,
                          MemState tmpLo' tmpHi' cn2Ws' cnhWs sb.gfrobWs mJ ∧
                          (f64IsFinite cnHi = true →
                            0 ≤ f64ValRat cnHi ∧
                            finSum (fun i : Fin P.n => ratSq (P.X i jF)) ≤
                              ratSq (f64ValRat cnHi)))
                      (fun Jc hJc => ?_) (fun _ (cnHi, ()) mJ hJinv => ?_)
                    · -- Join entry: call `iv_norm2_sq_f64` and `f64_sqrt_hi`
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let Rnorm : Mem 64 → Prop :=
                            cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                            cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 24#64) ps.pX ⋆
                            cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
                            cell64 (stPtr + 96#64) st.pColNorm2 ⋆
                            cell64 (stPtr + 104#64) st.pColNormHi ⋆
                            cell64 (stPtr + 112#64) st.pGrpFrob ⋆
                            Rxj ⋆ array64 st.pColNorm2 cn2Ws' ⋆ array64 st.pColNormHi cnhWs ⋆
                            array64 st.pGrpFrob sb.gfrobWs ⋆ grpPtrMem ⋆ Rconst
                          refine head_wp_call
                            (vs := (ps.pX + (j * ps.n) * 8#64, ps.n,
                              stPtr + 32#64, stPtr + 40#64, ())) rfl
                            (hNorm (ps.pX + (j * ps.n) * 8#64, ps.n,
                              stPtr + 32#64, stPtr + 40#64, ()) _ _ X
                              ⟨xjWs, tmpLo, tmpHi, Rnorm, ?_,
                                hxjWsL.trans hPn.symm,
                                lt_2_58_of_le_maxDim (hPn.symm ▸ hPnMax),
                                fun okN lo1 hi1 mN hmN hokN => ?_⟩)
                          · have hEqN :
                                (cell64 (stPtr + 32#64) tmpLo ⋆ cell64 (stPtr + 40#64) tmpHi ⋆
                                  array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rnorm) =
                                (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                                  cell64 (probPtr + 16#64) ps.nGroups ⋆
                                  cell64 (probPtr + 24#64) ps.pX ⋆
                                  cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
                                  cell64 (stPtr + 32#64) tmpLo ⋆ cell64 (stPtr + 40#64) tmpHi ⋆
                                  cell64 (stPtr + 96#64) st.pColNorm2 ⋆
                                  cell64 (stPtr + 104#64) st.pColNormHi ⋆
                                  cell64 (stPtr + 112#64) st.pGrpFrob ⋆
                                  array64 ps.pX pb.xWs ⋆
                                  array64 st.pColNorm2 cn2Ws' ⋆
                                  array64 st.pColNormHi cnhWs ⋆
                                  array64 st.pGrpFrob sb.gfrobWs ⋆
                                  grpPtrMem ⋆ Rconst) := by
                              dsimp only [Rnorm]; rw [hSliceEq]; ac_rfl
                            rw [hEqN]; dsimp only [cn2Ws']; framecalc
                          · have hmNState : MemState lo1 hi1 cn2Ws' cnhWs sb.gfrobWs mN := by
                              dsimp only [MemState]
                              rw [hSliceEq]
                              exact sep_cast hmN (by dsimp only [Rnorm]; ac_rfl)
                            clear hmN
                            dsimp only [MemState] at hmNState
                            cases okN
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine ⟨lo1, hi1, hmNState, fun h => ?_⟩
                                  change f64IsFinite ivPInfBits = true at h
                                  rw [f64IsFinite_pinf] at h; nomatch h
                            · obtain ⟨_, _, _, _, _, hNormLe⟩ := hokN rfl
                              rw [hxjNormSq] at hNormLe
                              sym =>
                                fsteps_nogrp
                                fcall hSqrtHi; rename_i sHi hSqrt
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_same_eb (ts := [f64])
                                    (fun (cnHi, ()) =>
                                      f64IsFinite cnHi = true →
                                        0 ≤ f64ValRat cnHi ∧
                                        finSum (fun i : Fin P.n => ratSq (P.X i jF)) ≤
                                          ratSq (f64ValRat cnHi))
                                    (fun Js hJs => ?_) (fun _ (cnHi, ()) hOk => ?_)
                                  · sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          have hsF : f64IsFinite sHi = true :=
                                            (f64IsFinite_iff_expMask sHi).mpr (by assumption)
                                          obtain ⟨_, _, hsNN, hsqGe⟩ := hSqrt hsF
                                          exact fun _ => ⟨hsNN, Rat.le_trans hNormLe hsqGe⟩
                                      · tactic =>
                                          intro h
                                          change f64IsFinite ivPInfBits = true at h
                                          rw [f64IsFinite_pinf] at h; nomatch h
                                  · peel_blocks
                                    sym =>
                                      fsteps_nogrp
                                      tactic => exact ⟨lo1, hi1, hmNState, hOk⟩
                    · -- Join body: store `st->col_norm_hi[j] = cnHi`, advance `j + 1`
                      peel_blocks
                      rcases hJinv with ⟨tmpLo', tmpHi', hmJ, hcnHiOk⟩
                      dsimp only [MemState] at hmJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have ⟨hj1, _, hdec⟩ := bv64_add1_of_lt_maxDim j hjLt hPpMax
                            rw [hj1]; exact hdec
                        · tactic =>
                            have ⟨hj1, hj1Le, _⟩ := bv64_add1_of_lt_maxDim j hjLt hPpMax
                            let cnhWs' : List (BitVec 64) := cnhWs.set j.toNat cnHi
                            have hcnhL' : cnhWs'.length = P.p := by
                              dsimp only [cnhWs']; simp [hcnhL]
                            refine ⟨hj1 ▸ hj1Le, tmpLo', tmpHi', cn2Ws', cnhWs',
                              hcn2L', hcnhL', ?_, fun k hk => ?_⟩
                            · dsimp only [MemState, cnhWs']
                              framecalc
                            · rw [hj1] at hk
                              by_cases hkj : k.val = j.toNat
                              · have hkEq : k = jF := Fin.ext hkj
                                subst hkEq
                                have hget2 : cn2Ws'.getD jF.val 0#64 = c2 :=
                                  getD_set_self cn2Ws j.toNat c2 0#64 (hcn2L.symm ▸ hjLt)
                                have hgetH : cnhWs'.getD jF.val 0#64 = cnHi :=
                                  getD_set_self cnhWs j.toNat cnHi 0#64 (hcnhL.symm ▸ hjLt)
                                rw [hget2, hgetH]
                                exact ⟨hc2F, hc2NN, fun hB => (hc2OfBound hB).2.1, hcnHiOk⟩
                              · have hget2 : cn2Ws'.getD k.val 0#64 = cn2Ws.getD k.val 0#64 :=
                                  getD_set_ne cn2Ws j.toNat k.val c2 0#64 hkj
                                have hgetH : cnhWs'.getD k.val 0#64 = cnhWs.getD k.val 0#64 :=
                                  getD_set_ne cnhWs j.toNat k.val cnHi 0#64 hkj
                                rw [hget2, hgetH]
                                exact hColInv k (lt_of_lt_succ_ne hk hkj)
                · -- `!iv_is_finite(c2)` -> return false
                  tactic =>
                    refine hRetFalse tmpLo tmpHi cn2Ws cnhWs m1 hcn2L hcnhL hm1 fun hB => ?_
                    have hF := (hc2OfBound hB).1
                    have hne := (f64IsFinite_iff_expMask c2).mp hF
                    exact hne (by assumption)
          · -- Exit Loop 1 (`j = p`): compute `ng`, then Loop 2 (`g < ng`)
            ftactic =>
              have hjEq : j.toNat = P.p := eq_of_le_not_lt hjLe (hPp ▸ (by assumption))
              -- Getter: `ng = bwen_eff_n_groups(prob)`
              refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
                (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
              · sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hP0 : P.ng = 0 := by
                        rw [← hPng, show ps.nGroups = 0#64 by assumption]; rfl
                      simp [hP0]
                  · tactic =>
                      have hne : ps.nGroups ≠ 0#64 := by assumption
                      have hPne : P.ng ≠ 0 := fun h =>
                        hne (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl))
                      simp [beq_false_of_ne hPne, hPng]
              · peel_blocks
                dsimp only at hngEq
                -- Loop 2: `while (g < ng)` (`ts := [i64, i64]` for `(j2, g, ())`)
                refine wp_loop_inv (ts := [i64, i64])
                  (fun (_, g, ()) m2 => g.toNat ≤ P.effNg ∧
                    ∃ gfrobWs : List (BitVec 64),
                      gfrobWs.length = P.effNg ∧
                      MemState tmpLo tmpHi cn2Ws cnhWs gfrobWs m2)
                  (fun (_, g, ()) _ => P.effNg - g.toNat)
                  (fun J2 hJ2 => ?_) (fun J2 (_, g, ()) m2 hinv2 ih2 => ?_)
                · sym =>
                    fsteps
                    tactic => exact ⟨Nat.zero_le _, sb.gfrobWs, hgfL0, hm1⟩
                · clear hm1
                  rcases hinv2 with ⟨hgLe, gfrobWs, hgfL, hm2⟩
                  dsimp only [MemState] at hm2
                  sym =>
                    fsteps_nogrp
                    · -- Loop 2 body (`g < ng`)
                      ftactic =>
                        have hgLt : g.toNat < P.effNg := by
                          unfold UnifiedProb.effNg; rw [← hngEq]; assumption
                        let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
                        have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
                        have hg1Max : P.g1 gF ≤ bwenMaxDim := Nat.le_trans hg1p hPpMax
                        have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := ng_pos_of_bv_ne hPng
                        have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by
                          rw [← hPng, h0]; rfl
                        have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne =>
                          effNg_lt_of_pos (hngPosIff hne) hgLt
                        -- Getter 1: `g0 = bwen_grp_start(prob, g)`
                        refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
                          (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0Eq => ?_)
                        · by_cases hng0 : ps.nGroups = 0#64
                          · sym =>
                              fsteps
                              tactic =>
                                have hP0 := hng0Iff hng0
                                have hg0Val : gF.val = 0 := fin_lt_of_ng_zero hP0 gF
                                have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
                                  Fin.ext (by simp [hg0Val])
                                unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl
                          · have hPngPos := hngPosIff hng0
                            have ⟨hgpL, _, _⟩ := hgL hPngPos
                            have hgLtNg := hEffLt hng0
                            have hm2g := hm2; clear hm2
                            dsimp only [grpPtrMem] at hm2g
                            simp only [hng0, ↓reduceIte] at hm2g
                            sym =>
                              fsteps
                              tactic =>
                                rw [setWidth64_toNat_32,
                                  getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat)
                                    (j := g.toNat) (hgpL.symm ▸ Nat.lt_succ_of_lt hgLtNg) rfl]
                                exact (hGpos hPngPos).1 gF.castSucc
                        · -- Getter 2: `g1 = bwen_grp_end(prob, g)`
                          peel_blocks
                          dsimp only at hg0Eq
                          refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
                            (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1Eq => ?_)
                          · by_cases hng0 : ps.nGroups = 0#64
                            · sym =>
                                fsteps
                                tactic =>
                                  have hP0 := hng0Iff hng0
                                  have hg0Val : gF.val = 0 := fin_lt_of_ng_zero hP0 gF
                                  have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                                    apply Fin.ext; unfold UnifiedProb.effNg
                                    simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true,
                                      ↓reduceIte]
                                  unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp]
                            · have hPngPos := hngPosIff hng0
                              have ⟨hgpL, _, _⟩ := hgL hPngPos
                              have hgLtNg := hEffLt hng0
                              have hg1Add : (g + 1#64).toNat = g.toNat + 1 :=
                                (bv64_add1_of_lt_maxDim g hgLt hEffNgLe).1
                              have hm2g := hm2; clear hm2
                              dsimp only [grpPtrMem] at hm2g
                              simp only [hng0, ↓reduceIte] at hm2g
                              sym =>
                                fsteps
                                tactic =>
                                  rw [setWidth64_toNat_32,
                                    getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1)
                                      (j := g.toNat + 1)
                                      (hgpL.symm ▸ Nat.succ_lt_succ hgLtNg) rfl]
                                  exact (hGpos hPngPos).1 gF.succ
                          · -- Inner Loop 2a: `while (j < g1)` (`ts := [i64, f64]`, read-only)
                            peel_blocks
                            dsimp only at hg1Eq
                            have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
                            refine wp_loop_inv_same (ts := [i64, f64])
                              (fun (jIn, _, ()) => jIn.toNat ≤ P.g1 gF)
                              (fun (jIn, _, ()) => P.g1 gF - jIn.toNat)
                              (fun Jin hJin => ?_) (fun Jin (jIn, frobHi, ()) hinvIn ihIn => ?_)
                            · sym =>
                                fsteps
                                tactic => exact hg0Eq.symm ▸ hg01
                            · sym =>
                                fsteps_nogrp
                                · fcall hMulHi; rename_i sqHi _
                                  fsteps_nogrp
                                  fcall hAddHi; rename_i frobHi' _
                                  fsteps_nogrp
                                  · tactic =>
                                      have hjInLt : jIn.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
                                      have ⟨hj1, _, hdec⟩ :=
                                        bv64_add1_of_lt_maxDim jIn hjInLt hg1Max
                                      rw [hj1]; exact hdec
                                  · tactic =>
                                      have hjInLt : jIn.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
                                      have ⟨hj1, hj1Le, _⟩ :=
                                        bv64_add1_of_lt_maxDim jIn hjInLt hg1Max
                                      rw [hj1]; exact hj1Le
                                · -- Exit Inner Loop 2a: store `grp_frob[g]`
                                  ftactic =>
                                    refine wp_join_same_eb (ts := [f64]) (fun _ => True)
                                      (fun Jf hJf => ?_) (fun _ (valF, ()) _ => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        · tactic => trivial
                                        · tactic => trivial
                                    · peel_blocks
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have ⟨hg1, _, hdec⟩ :=
                                              bv64_add1_of_lt_maxDim g hgLt hEffNgLe
                                            rw [hg1]; exact hdec
                                        · tactic =>
                                            have ⟨hg1, hg1Le, _⟩ :=
                                              bv64_add1_of_lt_maxDim g hgLt hEffNgLe
                                            refine ⟨hg1 ▸ hg1Le,
                                              gfrobWs.set g.toNat valF, by simp [hgfL], ?_⟩
                                            dsimp only [MemState]
                                            framecalc
                    · -- Exit Loop 2 (`g = ng`): return `true`!
                      tactic =>
                        refine hQ true (setTmp st tmpLo tmpHi)
                          (setNormBufs sb cn2Ws cnhWs gfrobWs) m2
                          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                          rfl rfl rfl rfl rfl rfl rfl rfl
                          (hWfOf tmpLo tmpHi cn2Ws cnhWs gfrobWs hcn2L hcnhL hgfL)
                          ((hMemEq tmpLo tmpHi cn2Ws cnhWs gfrobWs m2).mpr hm2)
                          (fun _ => rfl) fun _ => ⟨?_, ?_⟩
                        · exact ⟨hcnhL, fun k => (hColInv k (hjEq.symm ▸ k.isLt)).2.2.2⟩
                        · intro loVal hiVal hlo hhi hcurv hXbd
                          refine ⟨hcn2L, fun k => ?_⟩
                          have hk := hColInv k (hjEq.symm ▸ k.isLt)
                          exact ⟨hk.1, hk.2.1, hk.2.2.1 hXbd⟩

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrecomputeNorms
