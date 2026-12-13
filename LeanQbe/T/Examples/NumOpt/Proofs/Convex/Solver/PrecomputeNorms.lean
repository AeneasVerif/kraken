/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.PrecomputeNorms`: WP Proof for `bwen_vsolv_precompute_norms` (`<= std3`)

Verifies `bwen_vsolv_precompute_norms` (`bwen_verified_solver.h:383-423`) against
`bwenVsolvPrecomputeNormsSpec`:
1. Loop 1 (`j < p`): computes `col_norm2[j] = bwen_vsolv_dot(xj, xj, n)` (proving completeness
   `ok = true` and `ColNorm2Ok` whenever `∀ i j, |X_ij| ≤ 2^200`) and certified upper bound
   `col_norm_hi[j]` via `bwen_vsolv_dot` + Rump enclosure + `f64_sqrt_hi` failing closed to `+∞`
   (`ColNormHiOk`).
2. Loop 2 (`g < effNg`) with inner Loop 2a (`j ∈ [g0, g1)`): computes `grp_frob[g]` failing closed
   to `+∞` while preserving `col_norm2`, `col_norm_hi`, and all other state buffers.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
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

private def PreNormCtx (n : Nat) (etaN inv1mcHi : BitVec 64) : Prop :=
  ∃ nuHi denomLo coeffHi oneMcLo : BitVec 64,
    (n : Rat) * u64 ≤ f64ValRat nuHi ∧
    f64ValRat denomLo ≤ 1 - f64ValRat nuHi ∧
    0 < f64ValRat denomLo ∧
    f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi ∧
    ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN ∧
    f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi ∧
    0 < f64ValRat oneMcLo ∧
    1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi ∧
    0 ≤ f64ValRat inv1mcHi

private theorem colNormSq_le_of_vsolv_dot {n : Nat} {a : RVec n}
    {c2 etaN inv1mcHi sumHi c2Hi : BitVec 64}
    (hctx : PreNormCtx n etaN inv1mcHi)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat c2 - normSq a).abs ≤ (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hSum : f64ValRat c2 + f64ValRat etaN ≤ f64ValRat sumHi)
    (hMul : f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat c2Hi) :
    normSq a ≤ f64ValRat c2Hi := by
  obtain ⟨nuHi, denomLo, coeffHi, oneMcLo, hnu, hden, hdenPos, hcoeff, hetaN,
    honeMc, honeMcPos, hinv, hinvNN⟩ := hctx
  obtain ⟨hnu_lt1, hcf, heta_bd⟩ := norm_coeff_hi_bound hnu hden hdenPos hcoeff
  obtain ⟨dX, cX, hdX, hcX, hbdX⟩ := hX
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hpowX : ratPow (1 + u64) dX ≤ ratPow (1 + u64) n :=
    ratPow_mono_of_ge_one (by grind) hdX
  have hgam := one_add_pow_sub_one_le_gamma hu0 n hnu_lt1
  unfold highamGamma at hgam
  have hpow_n : ratPow (1 + u64) n ≤ 1 / (1 - (n : Rat) * u64) := by
    have hne : 1 - (n : Rat) * u64 ≠ 0 := by grind
    have heq : ((n : Rat) * u64) / (1 - (n : Rat) * u64) + 1 = 1 / (1 - (n : Rat) * u64) := by
      grind
    grind
  have hcx_le : cX * eta64 ≤ f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hpowX hpow_n)
      (Rat.natCast_nonneg (a := n))
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcX h1) heta0
    have heq : (n : Rat) * (1 / (1 - (n : Rat) * u64)) * eta64 =
        ((n : Rat) * eta64) / (1 - (n : Rat) * u64) := by grind
    grind
  have hna_nn : 0 ≤ normSq a := normSq_nonneg a
  have hmul_na := Rat.mul_le_mul_of_nonneg_right
    (show ratPow (1 + u64) dX - 1 ≤ f64ValRat coeffHi by grind) hna_nn
  rw [rat_abs_le_iff] at hbdX
  have h1mc_na : f64ValRat oneMcLo * normSq a ≤ f64ValRat c2 + f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_right honeMc hna_nn
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h1mc_na
    (rat_div_nonneg (a := (1 : Rat)) (by decide) honeMcPos)
  have h2 : (1 / f64ValRat oneMcLo) * (f64ValRat oneMcLo * normSq a) = normSq a := by
    have hne : f64ValRat oneMcLo ≠ 0 := by grind
    grind
  have hsum_nn : 0 ≤ f64ValRat c2 + f64ValRat etaN := by
    have := Rat.mul_nonneg (Rat.le_of_lt honeMcPos) hna_nn; grind
  have h3 := Rat.mul_le_mul_of_nonneg_right hinv hsum_nn
  have h4 := Rat.mul_le_mul_of_nonneg_left hSum hinvNN
  grind

private def NormsMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (grpPtrMem Rconst : Mem 64 → Prop)
    (tmpLo tmpHi : BitVec 64) (cn2Ws cnhWs gfrobWs : List (BitVec 64)) (m0 : Mem 64) : Prop :=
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

private c0_subexpr! normsLoop1Sub from bwen_vsolv_precompute_norms_body at
  [to_group, body 0, to_group, body 0]

private c0_subexpr! normsLoop2Sub from normsLoop1Sub at
  [to_group, body 0, to_jnz, jnzF]

private theorem norms_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr j tmpLo tmpHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {Rconst : Mem 64 → Prop} {cn2Ws cnhWs : List (BitVec 64)} {m1 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hVal : ValidatedProb ps pb P)
    (hcnhL : cnhWs.length = P.p) (hgfL0 : sb.gfrobWs.length = P.effNg)
    (hm1 : NormsMem probPtr stPtr ps pb st
      (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
      Rconst tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m1)
    (hDone : ∀ (gfrobWs : List (BitVec 64)) (m2 : Mem 64),
      gfrobWs.length = P.effNg →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 →
      Q (true, ()) m2) :
    wp Γ Q X (normsLoop2Sub probPtr stPtr j) m1 := by
  unfold normsLoop2Sub
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hgL, _, _, _, hGpos, hGzero⟩
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hEffNgLe : P.effNg ≤ bwenMaxDim := by
    unfold UnifiedProb.effNg; have := P.hp.1; have := P.hng; split <;> omega
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  -- Getter: `ng = bwen_eff_n_groups(prob)`
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
  · dsimp only [NormsMem] at hm1
    sym =>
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
          NormsMem probPtr stPtr ps pb st grpPtrMem Rconst tmpLo tmpHi cn2Ws cnhWs gfrobWs m2)
      (fun (_, g, ()) _ => P.effNg - g.toNat)
      (fun J2 hJ2 => ?_) (fun J2 (_, g, ()) m2 hinv2 ih2 => ?_)
    · sym =>
        fsteps
        tactic => exact ⟨Nat.zero_le _, sb.gfrobWs, hgfL0, hm1⟩
    · clear hm1
      rcases hinv2 with ⟨hgLe, gfrobWs, hgfL, hm2⟩
      dsimp only [NormsMem] at hm2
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
                        simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true, ↓reduceIte]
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
                                dsimp only [NormsMem]
                                framecalc
        · -- Exit Loop 2 (`g = ng`): return `true`!
          tactic => exact hDone gfrobWs m2 hgfL hm2

private theorem norms_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr etaN inv1mcHi : BitVec 64} {haveBound : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {Rconst : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hVal : ValidatedProb ps pb P)
    (hcn2L0 : sb.cn2Ws.length = P.p) (hcnhL0 : sb.cnhWs.length = P.p)
    (hgfL0 : sb.gfrobWs.length = P.effNg)
    (hHaveCtx : haveBound = true → PreNormCtx P.n etaN inv1mcHi)
    (hm0 : NormsMem probPtr stPtr ps pb st
      (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
      Rconst st.cert.tmp_lo st.cert.tmp_hi sb.cn2Ws sb.cnhWs sb.gfrobWs mem)
    (hRetFalse : ∀ tmpLo tmpHi cn2Ws cnhWs m0,
      cn2Ws.length = P.p → cnhWs.length = P.p →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m0 →
      ¬(∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
      Q (false, ()) m0)
    (hRetTrue : ∀ tmpLo tmpHi cn2Ws cnhWs gfrobWs m2,
      cn2Ws.length = P.p → cnhWs.length = P.p → gfrobWs.length = P.effNg →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 →
      (∀ k : Fin P.p,
        let w2 := cn2Ws.getD k.val 0#64
        let wh := cnhWs.getD k.val 0#64
        f64IsFinite w2 = true ∧ 0 ≤ f64ValRat w2 ∧
        ((∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ pow2Z 200) →
          (f64ValRat w2 - finSum (fun i : Fin P.n => ratSq (P.X i k))).abs ≤
            2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n => ratSq (P.X i k)) +
              2 * (P.n : Rat) * eta64) ∧
        (f64IsFinite wh = true →
          0 ≤ f64ValRat wh ∧
          finSum (fun i : Fin P.n => ratSq (P.X i k)) ≤ ratSq (f64ValRat wh))) →
      Q (true, ()) m2) :
    wp Γ Q X (normsLoop1Sub probPtr stPtr ps.n ps.p etaN inv1mcHi haveBound) mem := by
  unfold normsLoop1Sub
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  let MemState := NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
  sym =>
    fsteps_nogrp
    ftactic =>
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
        dsimp only [MemState, NormsMem] at hm1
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
                dsimp only [MemState, NormsMem] at hmR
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
                    fun c2 hc2 hc2Snd => ?_⟩)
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
                    · -- Join entry: `c2_hi = inv_1mc_hi * (c2 + eta_n)`, `s_hi = sqrt(c2_hi)`
                      sym =>
                        fsteps_nogrp
                        · -- `have_bound = true`
                          fcall hAddHi; rename_i sumHi hSumHi
                          fsteps_nogrp
                          fcall hMulHi; rename_i c2Hi hC2Hi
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
                                    obtain ⟨hc2HiF, _, hsNN, hsqGe⟩ := hSqrt hsF
                                    obtain ⟨_, hsumF, hmulLe⟩ := hC2Hi hc2HiF
                                    obtain ⟨_, _, hsumLe⟩ := hSumHi hsumF
                                    have hctx := hHaveCtx (by assumption)
                                    have hSnd := (hc2Snd hc2F).2
                                    dsimp only at hSnd
                                    rw [hxjDot, hxjAbsDot, hPn] at hSnd
                                    have hLe := colNormSq_le_of_vsolv_dot
                                      (a := fun i : Fin P.n => P.X i jF) hctx hSnd hsumLe hmulLe
                                    exact fun _ => ⟨hsNN, Rat.le_trans hLe hsqGe⟩
                                · tactic =>
                                    intro h
                                    change f64IsFinite ivPInfBits = true at h
                                    rw [f64IsFinite_pinf] at h; nomatch h
                            · peel_blocks
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine ⟨tmpLo, tmpHi, ?_, hOk⟩
                                  dsimp only [MemState, NormsMem, cn2Ws']; framecalc
                        · -- `have_bound = false` -> `cn_hi = +Inf`
                          tactic =>
                            refine ⟨tmpLo, tmpHi, ?_, fun h => ?_⟩
                            · dsimp only [MemState, NormsMem, cn2Ws']; framecalc
                            · change f64IsFinite ivPInfBits = true at h
                              rw [f64IsFinite_pinf] at h; nomatch h
                    · -- Join body: store `st->col_norm_hi[j] = cnHi`, advance `j + 1`
                      peel_blocks
                      rcases hJinv with ⟨tmpLo', tmpHi', hmJ, hcnHiOk⟩
                      dsimp only [MemState, NormsMem] at hmJ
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
                            · dsimp only [MemState, NormsMem, cnhWs']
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
              dsimp only
              fsplit_wp (norms_loop2_wp (j := j) hAddHi hMulHi hVal0 hcnhL hgfL0 hm1
                (fun gfrobWs m2 hgfL hm2 =>
                  hRetTrue tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 hcn2L hcnhL hgfL hm2
                    (fun k => hColInv k (hjEq.symm ▸ k.isLt))))

/-- `bwen_vsolv_precompute_norms` satisfies `bwenVsolvPrecomputeNormsSpec`. -/
public theorem bwen_vsolv_precompute_norms_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec) :
    ∀ xs m Q X, bwenVsolvPrecomputeNormsSpec xs m Q X →
      Func.wp Γ bwen_vsolv_precompute_norms_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hwf, hQ⟩
  unfold Func.wp bwen_vsolv_precompute_norms_body
  have hVal0 := hVal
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
  let MemState := NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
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
    dsimp only [setTmp, setNormBufs, stateRestMem, MemState, NormsMem]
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
      rfl rfl rfl rfl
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
    fcall hMulHi; rename_i nuHi hNuHi
    fsteps_nogrp
    fcall hSubLo; rename_i denomLo hDenomLo
    fsteps_nogrp
    ftactic =>
      -- Join after `if (iv_is_finite(denom_lo) && denom_lo > 0.0)`
      refine wp_join_same_eb (ts := [f64, f64])
        (fun (etaN, inv1mcHi, ()) =>
          f64IsFinite inv1mcHi = true → f64IsFinite etaN = true → PreNormCtx P.n etaN inv1mcHi)
        (fun Jctx hJctx => ?_) (fun _ (etaN, inv1mcHi, ()) hPreCtx => ?_)
      · sym =>
          fsteps_nogrp
          · -- `denom_lo` finite and `> 0.0`
            fcall hDivHi; rename_i coeffHi hCoeffHi
            fsteps_nogrp
            fcall hMulHi; rename_i nEtaHi hNEtaHi
            fsteps_nogrp
            fcall hDivHi; rename_i etaN hEtaN
            fsteps_nogrp
            fcall hSubLo; rename_i oneMcLo hOneMcLo
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_eb (ts := [f64])
                (fun (inv1mcHi, ()) =>
                  f64IsFinite inv1mcHi = true → f64IsFinite etaN = true →
                    PreNormCtx P.n etaN inv1mcHi)
                (fun Jomc hJomc => ?_) (fun _ (inv1mcHi, ()) hOk => ?_)
              · sym =>
                  fsteps_nogrp
                  · fcall hDivHi; rename_i inv1mcHi hInv1mcHi
                    fsteps_nogrp
                    tactic =>
                      intro hinvF hetaNF
                      have hdenF : f64IsFinite denomLo = true :=
                        (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
                      have hdenPos : 0 < f64ValRat denomLo :=
                        (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                      have homcF : f64IsFinite oneMcLo = true :=
                        (f64IsFinite_iff_expMask oneMcLo).mpr (by assumption)
                      have homcPos : 0 < f64ValRat oneMcLo :=
                        (fcmpLeaf_gt_zero_iff homcF).mp (by assumption)
                      have hOne : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
                      have hUVal : f64ValRat (4368491638549381120 : BitVec 64) = u64 :=
                        f64ValRat_u64
                      have hEtaVal : f64ValRat (1 : BitVec 64) = 2 * eta64 := f64ValRat_ivEta
                      obtain ⟨_, hnuF, hdenLe⟩ := hDenomLo hdenF
                      rw [hOne] at hdenLe
                      obtain ⟨_, _, _, hinvLe⟩ := hInv1mcHi hinvF
                      rw [hOne] at hinvLe
                      obtain ⟨_, hcoeffF, homcLe⟩ := hOneMcLo homcF
                      rw [hOne] at homcLe
                      obtain ⟨_, _, _, hcoeffLe⟩ := hCoeffHi hcoeffF
                      obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hEtaN hetaNF
                      obtain ⟨_, _, hnuLe⟩ := hNuHi hnuF
                      obtain ⟨_, _, hnEtaLe⟩ := hNEtaHi hnEtaF
                      have hnf := uitofp64_exact_lt_2_53 ps.n.toNat
                        (by unfold bwenMaxDim at hPnMax; omega)
                      have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by
                        rw [hnf.2, hPn]
                      have hnuBd : (P.n : Rat) * u64 ≤ f64ValRat nuHi := by
                        rw [← hnfV, ← hUVal]; exact hnuLe
                      have hnEtaBd : (P.n : Rat) * eta64 ≤ f64ValRat nEtaHi := by
                        rw [hnfV, hEtaVal] at hnEtaLe
                        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
                          (Rat.le_of_lt eta64_pos)
                        grind
                      have hetaNBd : ((P.n : Rat) * eta64) / f64ValRat denomLo ≤
                          f64ValRat etaN := by
                        have hdiv := Rat.mul_le_mul_of_nonneg_right hnEtaBd
                          (rat_div_nonneg (a := (1 : Rat)) (by decide) hdenPos)
                        have he1 : ((P.n : Rat) * eta64) * (1 / f64ValRat denomLo) =
                            ((P.n : Rat) * eta64) / f64ValRat denomLo := by grind
                        have he2 : f64ValRat nEtaHi * (1 / f64ValRat denomLo) =
                            f64ValRat nEtaHi / f64ValRat denomLo := by grind
                        grind
                      have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
                        Rat.le_trans (rat_div_nonneg (a := (1 : Rat)) (by decide) homcPos) hinvLe
                      exact ⟨nuHi, denomLo, coeffHi, oneMcLo, hnuBd, hdenLe, hdenPos,
                        hcoeffLe, hetaNBd, homcLe, homcPos, hinvLe, hinvNN⟩
                  · tactic =>
                      intro h; change f64IsFinite ivPInfBits = true at h
                      rw [f64IsFinite_pinf] at h; nomatch h
                  · tactic =>
                      intro h; change f64IsFinite ivPInfBits = true at h
                      rw [f64IsFinite_pinf] at h; nomatch h
              · peel_blocks
                sym => fsteps_nogrp; tactic => exact hOk
          · tactic =>
              intro h; change f64IsFinite ivPInfBits = true at h
              rw [f64IsFinite_pinf] at h; nomatch h
          · tactic =>
              intro h; change f64IsFinite ivPInfBits = true at h
              rw [f64IsFinite_pinf] at h; nomatch h
      · peel_blocks
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_same_eb (ts := [.bool])
              (fun (haveBound, ()) => haveBound = true → PreNormCtx P.n etaN inv1mcHi)
              (fun Jhb hJhb => ?_) (fun _ (haveBound, ()) hHaveCtx => ?_)
            · sym =>
                fsteps_nogrp
                · tactic =>
                    intro _
                    exact hPreCtx ((f64IsFinite_iff_expMask inv1mcHi).mpr (by assumption))
                      ((f64IsFinite_iff_expMask etaN).mpr (by assumption))
                · tactic => intro h; nomatch h
                · tactic => intro h; nomatch h
            · peel_blocks
              dsimp only
              fsplit_wp (norms_loop1_wp hAddHi hMulHi hSqrtHi hDot hVal0 hcn2L0 hcnhL0 hgfL0
                hHaveCtx hm0 hRetFalse (fun tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 hcn2L hcnhL hgfL
                  hm2 hColAll =>
                hQ true (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs gfrobWs) m2
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  (hWfOf tmpLo tmpHi cn2Ws cnhWs gfrobWs hcn2L hcnhL hgfL)
                  ((hMemEq tmpLo tmpHi cn2Ws cnhWs gfrobWs m2).mpr hm2)
                  (fun _ => rfl) fun _ =>
                  ⟨⟨hcnhL, fun k => (hColAll k).2.2.2⟩,
                   fun _ _ _ _ _ hXbd => ⟨hcn2L, fun k =>
                     let hk := hColAll k; ⟨hk.1, hk.2.1, hk.2.2.1 hXbd⟩⟩⟩))

#assert_std3 bwen_vsolv_precompute_norms_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrecomputeNorms
