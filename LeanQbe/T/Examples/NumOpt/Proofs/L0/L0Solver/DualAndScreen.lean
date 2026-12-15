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
# `NumOpt.Proofs.L0Solver.DualAndScreen`: WP Proofs for `node_dual_lower` & `screen_node`

Verifies the dual lower bound and simultaneous node screening functions of
`bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`):
1. `bwen_l0_vsolv_node_dual_lower_wp`: certifies
   `L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ D_lo`.
2. `bwen_l0_vsolv_screen_node_wp`: certifies every newly `FIXED0` coordinate satisfies
   `cj + gap_hi < lam0 j` with `P.xtVec θ j * z ≤ P.penCoord j z + cj`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DualAndScreen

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

/-! ## 0. Direct WP, Memory, BitVec, & Rat Helpers (`<= std3`) -/

private theorem wp_ld_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩
private theorem wp_ld_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load f64 a k) m :=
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
private theorem wp_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
private theorem wp_st_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array (t := i8) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m :=
  let ⟨hok, hst⟩ := store_array (t := i8) v.val (by decide) hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => nomatch hc.symm.trans h⟩
private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩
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
private theorem bv64_add1_of_lt {a : BitVec 64} {bound lim : Nat}
    (hlt : a.toNat < bound) (hb : bound ≤ lim) (hlim : lim < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) hlim)
private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem nat_lt_of_lt_succ_ne {a b : Nat} (hlt : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
private theorem bv8_eq_of_setWidth32_eq {b c : BitVec 8}
    (h : BitVec.setWidth 32 b = BitVec.setWidth 32 c) : b = c := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at h1
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
       Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))] at h1
private theorem rat_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem rat_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le h1 (Rat.neg_le_neg h2)
private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)
private theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆
        (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [BitVec.add_assoc p 32#64 8#64, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl, sep_emp]
  ac_rfl
private theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i)
    {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]
private theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl
private theorem dot_col_eq_xtVec {P : UnifiedProb} {xWs thetaWs : List (BitVec 64)}
    {j : Fin P.p} {n' : Nat} (heq : n' = P.n)
    (hx : ∀ i : Fin P.n, f64ValRat (xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) :
    dot (fun i : Fin n' => f64ValRat (((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) j := by
  subst heq
  unfold dot UnifiedProb.xtVec UnifiedProb.col; refine finSum_congr fun i => ?_
  dsimp only
  have hget : ((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64 =
      xWs.getD (j.val * P.n + i.val) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      i.isLt, ↓reduceIte]
  rw [hget, hx i]
private theorem col_drop_ge {n p j : Nat} (hj : j < p) : n ≤ n * p - j * n := by
  have h1 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.succ_mul, Nat.mul_comm p n] at h1; exact Nat.le_sub_of_add_le' h1
private theorem array64_col_extract {pX : BitVec 64} {xWs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xWs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (R : Mem 64 → Prop) {m : Mem 64} (hm : (array64 pX xWs ⋆ R) m) :
    ∃ Rcol, (array64 (pX + jBV * nBV * 8#64)
      ((xWs.drop (jBV.toNat * n)).take n) ⋆ Rcol) m := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq,
      Nat.mul_mod_mod, Nat.mod_mul_mod]
    rw [Nat.mul_comm 8 (jBV.toNat * n)]
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le] at hm
  rw [array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
    (xWs.drop (jBV.toNat * n)) n (by rw [List.length_drop, hlen]; exact col_drop_ge hj)] at hm
  rw [haddr] at hm
  exact ⟨array64 pX (xWs.take (jBV.toNat * n)) ⋆
    array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
      ((xWs.drop (jBV.toNat * n)).drop n) ⋆ R, sep_cast hm (by ac_rfl)⟩
private theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  rw [List.length_take, List.length_drop, hlen]; exact Nat.min_eq_left (col_drop_ge hj)
private theorem rangeSum_zero {p : Nat} (f : Fin p → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum; rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
private theorem rangeSum_congr_lt {p k : Nat} {f g : Fin p → Rat}
    (h : ∀ i : Fin p, i.val < k → f i = g i) :
    rangeSum 0 k f = rangeSum 0 k g := by
  unfold rangeSum; refine finSum_congr fun i => ?_
  by_cases hi : i.val < k
  · simp only [Nat.zero_le, hi, and_self, ↓reduceIte]; exact h i hi
  · simp [hi]
private theorem rangeSum_full {p : Nat} (f : Fin p → Rat) :
    rangeSum 0 p f = finSum f := by
  unfold rangeSum
  exact finSum_congr fun k => by
    have hk : 0 ≤ k.val ∧ k.val < p := ⟨Nat.zero_le _, k.isLt⟩; simp [hk]
private def NdlExpMem (probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (lam0Ws thetaWs : List (BitVec 64)) (assignBs : List (BitVec 8))
    (outS : BwenCertOutStruct) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
    array64 thetaPtr thetaWs ⋆
    array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
      outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
    Rrest
private theorem ndl_mem_equiv (probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws thetaWs : List (BitVec 64)) (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (aBs : List (BitVec 8)) (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr aBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs aBs outS Rrest m0 := by
  refine ⟨array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, fun aBs outS m0 => ?_⟩
  unfold NdlExpMem ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
    BwenCertOutStruct.toWords
  constructor <;> exact fun h => sep_cast h (by ac_rfl)
private theorem ndl_step_err {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {lam0Ws thetaWs : List (BitVec 64)}
    {assignBs : List (BitVec 8)} {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop} {mem : Mem 64}
    {e : BitVec 64} {a1 aOut : Arg Val i64} {v1 : Arg Val i64} {hbc : i64.size = f64.size}
    (hm : NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
      out0 Rrest mem)
    (ha1 : a1.val = outPtr + 64#64) (hv1 : v1.val = e) (haOut : aOut.val = outPtr)
    (hQ : ∀ m', NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
      { out0 with D_lo := ivNInfBits, errCode := e } Rrest m' → Q (false, ()) m') :
    wp Γ Q X (.store (t := i64) v1 a1
      (.let_ { sig := [i64], code := .bitcast i64 f64 hbc, args := (.imm ivNInfBits, ()) } fun p =>
       .store (t := f64) (.var p.1) aOut (.ret (.imm false, ())))) mem := by
  unfold NdlExpMem at hm
  refine wp_st_i64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] 8 (fperm% hm) ha1
    (list_lt 9 rfl (by decide)) fun m1 hm1 => ?_
  dsimp only [List.set] at hm1; fsteps_straight
  refine wp_st_f64 outPtr _ 0 hm1 (by rw [haOut]; exact bv64_addr_zero outPtr)
    (list_lt 9 rfl (by decide)) fun m2 hm2 => ?_
  dsimp only [List.set] at hm2; rw [hv1] at hm2; fsteps_straight
  exact hQ m2 (by unfold NdlExpMem; exact fperm% hm2)
private theorem ndl_step_ok {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {lam0Ws thetaWs : List (BitVec 64)}
    {assignBs : List (BitVec 8)} {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop} {mem : Mem 64}
    {dLo : BitVec 64} {aOut : Arg Val i64} {v1 : Arg Val f64}
    (hm : NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
      out0 Rrest mem)
    (haOut : aOut.val = outPtr) (hv1 : v1.val = dLo)
    (hQ : ∀ m', NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
      { out0 with D_lo := dLo } Rrest m' → Q (true, ()) m') :
    wp Γ Q X (.store (t := f64) v1 aOut (.ret (.imm true, ()))) mem := by
  unfold NdlExpMem at hm
  refine wp_st_f64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] 0 (fperm% hm)
    (by rw [haOut]; exact bv64_addr_zero outPtr) (list_lt 9 rfl (by decide)) fun m1 hm1 => ?_
  dsimp only [List.set] at hm1; rw [hv1] at hm1
  exact hQ m1 (by unfold NdlExpMem; exact fperm% hm1)
private theorem ndl_col_dot_pre {probPtr lam0Ptr assignPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0Ws thetaWs : List (BitVec 64)} {aBs : List (BitVec 8)}
    {outL : BwenCertOutStruct} {R Rrest : Mem 64 → Prop} {mL : Mem 64}
    (hVal : ValidatedProb ps pb P) (hjLt : j.toNat < P.p)
    (hProbEq : ∀ (a : List (BitVec 8)) (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr a ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs a outS Rrest m0)
    (hmL : NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr
      ps lam0Ws thetaWs aBs outL Rrest mL) :
    let Rf : Mem 64 → Prop :=
      ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array (t := i8) assignPtr aBs ⋆ array64 thetaPtr thetaWs ⋆
      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
       array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R
    (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆ Rf) mL ∧
    ∀ mR, Rf mR →
      (∃ Ra, (array64 (ps.pX + j * ps.n * 8#64)
        ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) mR) ∧
      (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
  intro Rf; refine ⟨?_, fun mR hmR => ?_⟩
  · have h1 := (hProbEq aBs outL mL).mpr hmL
    rw [bwenCertOutMem_split_tmp] at h1; exact sep_cast h1 (by dsimp only [Rf]; ac_rfl)
  · refine ⟨?_, ⟨ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr aBs ⋆
        (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
         array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R,
      fperm% hmR⟩⟩
    dsimp only [Rf] at hmR; unfold ProbMem at hmR
    exact array64_col_extract hVal.2.2.2.2.2.2.2.2.2.2.2.1 hjLt hVal.1
      (BwenProbMem probPtr ps ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBs ⋆ array64 thetaPtr thetaWs ⋆
        (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
         array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R)
      (fperm% hmR)
private c0_subexpr! ndlLoopSub from bwen_l0_vsolv_node_dual_lower_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call "iv_dot_f64", callSkip 1,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_call "f64_mul_hi", callSkip 1,
   to_call "f64_sub_lo", callSkip 1, to_jnz 1, jnzT]

/-! ## 1. `bwen_l0_vsolv_node_dual_lower_wp` -/

private theorem ndl_loop_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    {probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV dualFitLo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0 : Fin P.p → Rat} {lam0Ws thetaWs : List (BitVec 64)}
    {assignBs : List (BitVec 8)} {out2 : BwenCertOutStruct} {R Rrest : Mem 64 → Prop}
    {m2 : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hassLen : P.p ≤ assignBs.length)
    (hthetaLen : thetaWs.length = P.n)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hThetaFin : ∀ k : Fin P.n, f64IsFinite (thetaWs.getD k.val 0#64) = true)
    (hDualFitLe : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hProbEq : ∀ (a : List (BitVec 8)) (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr a ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs a outS Rrest m0)
    (hRetErr : ∀ (outS : BwenCertOutStruct) (e d : BitVec 64) (m0 : Mem 64),
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
        { outS with D_lo := d, errCode := e } Rrest m0 → Q (false, ()) m0)
    (hm2Exp : NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
      assignBs out2 Rrest m2)
    (hQ : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out' ⋆ R) m' →
      (ok = true →
        f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
        L0NodeDualCert P lam0 (decodeAssign P.p assignBs)
          (fun i => f64ValRat (thetaWs.getD i.val 0#64)) (f64ValRat out'.D_lo)) →
      Q (ok, ()) m') :
    wp Γ Q X (ndlLoopSub probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV dualFitLo) m2 := by
  subst hnBV hpBV
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let assign := decodeAssign P.p assignBs; have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1; have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold ndlLoopSub
  refine wp_loop_inv (ts := [f64, f64, i64])
    (fun (flLo, cjHi, j, ()) mL =>
      j.toNat ≤ P.p ∧ f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧
      (∃ outL : BwenCertOutStruct,
        NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
          assignBs outL Rrest mL) ∧
      ∃ C : Fin P.p → Rat,
        (∀ k : Fin P.p, k.val < j.toNat → assign k ≠ .fixed0 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            P.xtVec θ k * z ≤ P.penCoord k z + C k) ∧
        f64ValRat flLo ≤
          rangeSum 0 j.toNat (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) ∧
        rangeSum 0 j.toNat (fun k : Fin P.p =>
          match assign k with
          | .fixed0 => 0
          | .fixed1 => C k
          | .undec => max 0 (C k - lam0 k)) ≤ f64ValRat cjHi)
    (fun (_, _, j, ()) _ => P.p - j.toNat)
    (fun Jt hJt => ?_) (fun Jt (flLo, cjHi, j, ()) mL hinvL ihL => ?_)
  · fsteps_straight
    refine hJt (0#64, 0#64, 0#64, ()) m2
      ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero, ⟨out2, hm2Exp⟩,
        ⟨fun _ => 0, ⟨(fun _ h => nomatch h), ?_, ?_⟩⟩⟩
    · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero]
      exact Rat.le_refl
    · rw [f64ValRat_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, rangeSum_zero]
      exact Rat.le_refl
  · rcases hinvL with ⟨hjLe, hFlF, hCjF, ⟨outL, hmL⟩, C, hC, hFlLe, hCjGe⟩
    fsteps_straight; fguard => hjLtBv hjGeBv
    · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
      have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_of_lt hjLt hPpMax (by decide)
      have hjAss : j.toNat < assignBs.length := Nat.lt_of_lt_of_le hjLt hassLen
      have hmLU := hmL; unfold NdlExpMem at hmLU; fsteps_straight
      refine wp_ld_i8 assignPtr assignBs j.toNat (fperm% hmLU) (bv64_addr_i8 _ _) hjAss ?_
      have hstE : assignBs[j.toNat]'hjAss = assignBs.getD j.toNat 0#8 :=
        getElem_eq_getD assignBs 0#8 hjAss rfl
      fsteps_straight; c0_hstep; fsteps_straight
      have hJloop : ∀ (flN cjN : BitVec 64) (outN : BwenCertOutStruct) (C' : Fin P.p → Rat)
          (mN : Mem 64), f64IsFinite flN = true → f64IsFinite cjN = true →
          NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
            assignBs outN Rrest mN →
          (∀ k : Fin P.p, k.val < j.toNat + 1 → assign k ≠ .fixed0 →
            ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
              P.xtVec θ k * z ≤ P.penCoord k z + C' k) →
          f64ValRat flN ≤
            rangeSum 0 (j.toNat + 1)
              (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) →
          rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
            match assign k with
            | .fixed0 => 0 | .fixed1 => C' k | .undec => max 0 (C' k - lam0 k)) ≤
            f64ValRat cjN →
          J (flN, cjN, ()) mN := by
        intro flN cjN outN C' mN hFlN hCjN hmN hCN hFlNLe hCjNGe
        apply hJ (flN, cjN, ()) mN; apply wp_blocks_get_here; fsteps_straight
        exact ihL (flN, cjN, j + 1#64, ()) mN
          (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨by rw [hj1]; exact hjLt, hFlN, hCjN, ⟨outN, hmN⟩, C',
            by rw [hj1]; exact hCN, by rw [hj1]; exact hFlNLe, by rw [hj1]; exact hCjNGe⟩
      clear hJ; fguard => hne32 h132
      · have hstNe1 : assignBs[j.toNat]'hjAss ≠ 1#8 := fun h1 => hne32 (by rw [h1]; rfl)
        fsteps_straight
        refine wp_ld_i64_eq probPtr _ 3 ps.pX (fperm% hmLU) rfl (list_lt 13 rfl (by decide)) rfl ?_
        fsteps_straight; obtain ⟨hmDotJ, hColT⟩ := ndl_col_dot_pre hVal hjLt hProbEq hmL
        refine head_wp_call
          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()))
          rfl
          (hDot (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())
            mL _ X
            ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs, outL.tmp_lo, outL.tmp_hi, _,
              hmDotJ, hColT, by rw [col_take_len hXLen hjLt, hPn], hPn ▸ hthetaLen,
              Nat.lt_of_le_of_lt (hPn ▸ hPnMax) (by decide),
              fun okDj loJ hiJ mJ hmJ hokDj => ?_⟩)
        let outJ : BwenCertOutStruct := { outL with tmp_lo := loJ, tmp_hi := hiJ }
        have hmJExp := (hProbEq assignBs outJ mJ).mp (by
          rw [bwenCertOutMem_split_tmp]; exact sep_cast hmJ (by ac_rfl))
        clear hmJ
        cases okDj
        · fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
          exact ndl_step_err (e := bwenErrDualInfeas) hmJExp rfl rfl rfl fun m' hm' =>
            hRetErr outJ bwenErrDualInfeas ivNInfBits m' hm'
        fsteps_straight; refine wp_jnz_t rfl ?_
        obtain ⟨hloJF, hhiJF, _, hxtLo, hxtHi⟩ := hokDj rfl
        rw [dot_col_eq_xtVec (j := ⟨j.toNat, hjLt⟩) hPn
          (fun i => (hXVal i ⟨j.toNat, hjLt⟩).2)] at hxtLo hxtHi
        have hmJU := hmJExp; unfold NdlExpMem at hmJU; fsteps_straight
        refine wp_ld_f64_eq outPtr _ 4 loJ (fperm% hmJU) rfl (list_lt 9 rfl (by decide)) rfl ?_
        fsteps_straight
        refine wp_ld_f64_eq outPtr _ 5 hiJ (fperm% hmJU) rfl (list_lt 9 rfl (by decide)) rfl ?_
        fsteps_straight; refine head_wp_call (vs := (probPtr, j, loJ, hiJ, ())) rfl
          (hCoord (probPtr, j, loJ, hiJ, ()) mJ _ X
            ⟨ps, pb, P,
              array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outJ ⋆ R,
              sep_cast ((hProbEq assignBs outJ mJ).mpr hmJExp) (by ac_rfl),
              hVal, hjLt, fun cj hcjSpec => ?_⟩)
        fsteps_straight; fguard => hcjFinm _
        · have hcjF : f64IsFinite cj = true := (f64IsFinite_iff_expMask _).mpr hcjFinm
          have hcjBound : ∀ z : Rat,
              loSat (P.lo ⟨j.toNat, hjLt⟩) z → hiSat (P.hi ⟨j.toNat, hjLt⟩) z →
              P.xtVec θ ⟨j.toNat, hjLt⟩ * z ≤ P.penCoord ⟨j.toNat, hjLt⟩ z + f64ValRat cj :=
            fun z hlo hhi =>
              (hcjSpec hcjF).2.2 (P.xtVec θ ⟨j.toNat, hjLt⟩) z hxtLo hxtHi hlo hhi
          let C' : Fin P.p → Rat := fun k => if k.val = j.toNat then f64ValRat cj else C k
          have hC' : ∀ k : Fin P.p, k.val < j.toNat + 1 → assign k ≠ .fixed0 →
              ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                P.xtVec θ k * z ≤ P.penCoord k z + C' k := by
            intro k hk hkne z hlo hhi; dsimp only [C']
            by_cases hkj : k.val = j.toNat
            · simp only [hkj, ↓reduceIte]
              have hkeq : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj; subst hkeq; exact hcjBound z hlo hhi
            · simp only [hkj, ↓reduceIte]; exact hC k (nat_lt_of_lt_succ_ne hk hkj) hkne z hlo hhi
          have hcg : rangeSum 0 j.toNat (fun k : Fin P.p =>
              match assign k with
              | .fixed0 => 0 | .fixed1 => C' k | .undec => max 0 (C' k - lam0 k)) =
            rangeSum 0 j.toNat (fun k : Fin P.p =>
              match assign k with
              | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k)) :=
            rangeSum_congr_lt fun k hk => by
              dsimp only [C']; simp only [Nat.ne_of_lt hk, ↓reduceIte]
          have hlamLt : j.toNat < lam0Ws.length := list_lt P.p hlamLen hjLt
          have hlamV : f64ValRat (lam0Ws[j.toNat]'hlamLt) = lam0 ⟨j.toNat, hjLt⟩ := by
            rw [getElem_eq_getD lam0Ws 0#64 hlamLt rfl]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
          c0_hstep; fsteps_straight
          have hJfin : ∀ (flN cjN : BitVec 64),
              (f64IsFinite flN = true → f64ValRat flN ≤
                rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                  if assign k = .fixed1 then lam0 k else 0)) →
              (f64IsFinite cjN = true →
                rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                  match assign k with
                  | .fixed0 => 0 | .fixed1 => C' k | .undec => max 0 (C' k - lam0 k)) ≤
                  f64ValRat cjN) →
              J (flN, cjN, ()) mJ := by
            intro flN cjN hFlB hCjB
            apply hJ (flN, cjN, ()) mJ; apply wp_blocks_get_here; c0_hstep; fsteps_straight
            have hJerr : J () mJ := by
              apply hJ () mJ; apply wp_blocks_get_here; fsteps_straight
              exact ndl_step_err hmJExp rfl rfl rfl fun m' hm' =>
                hRetErr outJ bwenErrDualNonfin ivNInfBits m' hm'
            clear hJ; fguard => h1m _
            · fsteps_straight; fguard => h2m _
              · have h1F := (f64IsFinite_iff_expMask _).mpr h1m
                have h2F := (f64IsFinite_iff_expMask _).mpr h2m
                exact hJloop flN cjN outJ C' mJ h1F h2F hmJExp hC' (hFlB h1F) (hCjB h2F)
              · exact hJerr
            · exact hJerr
          clear hJ; fguard => h232 hne232
          · have ha1 : assign ⟨j.toNat, hjLt⟩ = .fixed1 := by
              dsimp only [assign, decodeAssign, decodeNodeState]
              rw [← hstE, bv8_eq_of_setWidth32_eq (c := 2#8) h232]; rfl
            fsteps_straight
            refine wp_ld_f64 lam0Ptr lam0Ws j.toNat (fperm% hmJU) (bv64_addr_idx _ _) hlamLt ?_
            fsteps_straight; c0_hcall hAddLo; dsimp only [f64AddLoSpec]; intro flNew hFlAdd
            fsteps_straight; c0_hcall hAddHi; dsimp only [f64AddHiSpec]; intro cjNew hCjAdd
            fsteps_straight; refine hJfin flNew cjNew (fun hF => ?_) (fun hF => ?_)
            · obtain ⟨_, _, hSt⟩ := hFlAdd hF
              rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [ha1, ↓reduceIte]
              rw [hlamV] at hSt; exact Rat.le_trans hSt (Rat.add_le_add_right.mpr hFlLe)
            · obtain ⟨_, _, hSt⟩ := hCjAdd hF
              rw [rangeSum_step (Nat.zero_le _) hjLt, hcg]; simp only [ha1, C', ↓reduceIte]
              exact Rat.le_trans (Rat.add_le_add_right.mpr hCjGe) hSt
          · have hstNe2 : assignBs[j.toNat]'hjAss ≠ 2#8 := fun h2 => hne232 (by rw [h2]; rfl)
            have haU : assign ⟨j.toNat, hjLt⟩ = .undec := by
              dsimp only [assign, decodeAssign, decodeNodeState]
              rw [← hstE]; simp [hstNe1, hstNe2]
            fsteps_straight
            refine wp_ld_f64 lam0Ptr lam0Ws j.toNat (fperm% hmJU) (bv64_addr_idx _ _) hlamLt ?_
            fsteps_straight; c0_hcall hSubHi; dsimp only [f64SubHiSpec]; intro diffHi hDiffSub
            fsteps_straight; fguard => hDiffm _
            · have hDiffF := (f64IsFinite_iff_expMask _).mpr hDiffm
              obtain ⟨_, _, hDS⟩ := hDiffSub hDiffF
              rw [hlamV] at hDS; c0_hstep; fsteps_straight
              have hJdiff : ∀ cjN : BitVec 64,
                  (f64IsFinite cjN = true →
                    rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                      match assign k with
                      | .fixed0 => 0 | .fixed1 => C' k | .undec => max 0 (C' k - lam0 k)) ≤
                      f64ValRat cjN) →
                  J (cjN, ()) mJ := by
                intro cjN hCjN; apply hJ (cjN, ()) mJ; apply wp_blocks_get_here; fsteps_straight
                refine hJfin flLo cjN (fun _ => ?_) hCjN
                rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [haU, reduceCtorEq, ↓reduceIte,
                  Rat.add_zero]
                exact hFlLe
              clear hJ; fguard => hgt0 hngt0
              · fsteps_straight; c0_hcall hAddHi; dsimp only [f64AddHiSpec]; intro cjNew hCjAdd
                fsteps_straight; refine hJdiff cjNew fun hF => ?_
                obtain ⟨_, _, hSt⟩ := hCjAdd hF
                have hDP : 0 < f64ValRat diffHi := (fcmpLeaf_gt_zero_iff hDiffF).mp hgt0
                rw [rangeSum_step (Nat.zero_le _) hjLt, hcg]; simp only [haU, C', ↓reduceIte]
                have hmLe : max (0 : Rat) (f64ValRat cj - lam0 ⟨j.toNat, hjLt⟩) ≤
                    f64ValRat diffHi := by
                  change (if (0 : Rat) ≤ f64ValRat cj - lam0 ⟨j.toNat, hjLt⟩ then
                    f64ValRat cj - lam0 ⟨j.toNat, hjLt⟩ else 0) ≤ f64ValRat diffHi
                  split
                  · exact hDS
                  · exact Rat.le_of_lt hDP
                exact Rat.le_trans (rat_add_le hCjGe hmLe) hSt
              · refine hJdiff cjHi fun _ => ?_
                have hDL : f64ValRat diffHi ≤ 0 := Rat.not_lt.mp fun hpos =>
                  Bool.noConfusion (((fcmpLeaf_gt_zero_iff hDiffF).mpr hpos).symm.trans hngt0)
                have hcle0 : f64ValRat cj - lam0 ⟨j.toNat, hjLt⟩ ≤ 0 := Rat.le_trans hDS hDL
                rw [rangeSum_step (Nat.zero_le _) hjLt, hcg]; simp only [haU, C', ↓reduceIte]
                have hm0 : max (0 : Rat) (f64ValRat cj - lam0 ⟨j.toNat, hjLt⟩) = 0 := by
                  change (if (0 : Rat) ≤ f64ValRat cj - lam0 ⟨j.toNat, hjLt⟩ then
                    f64ValRat cj - lam0 ⟨j.toNat, hjLt⟩ else 0) = 0
                  split
                  · rename_i hge0; exact Rat.le_antisymm hcle0 hge0
                  · rfl
                rw [hm0, Rat.add_zero]; exact hCjGe
            · fsteps_straight
              exact ndl_step_err hmJExp rfl rfl rfl fun m' hm' =>
                hRetErr outJ bwenErrDualNonfin ivNInfBits m' hm'
        · fsteps_straight
          exact ndl_step_err hmJExp rfl rfl rfl fun m' hm' =>
            hRetErr outJ bwenErrDualInfeas ivNInfBits m' hm'
      · have ha0 : assign ⟨j.toNat, hjLt⟩ = .fixed0 := by
          dsimp only [assign, decodeAssign, decodeNodeState]
          rw [← hstE, bv8_eq_of_setWidth32_eq (c := 1#8) h132]; rfl
        refine hJloop flLo cjHi outL C mL hFlF hCjF hmL ?_ ?_ ?_
        · intro k hk hkne z hlo hhi
          by_cases hkj : k.val = j.toNat
          · exfalso; apply hkne
            have hkeq : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj; subst hkeq; exact ha0
          · exact hC k (nat_lt_of_lt_succ_ne hk hkj) hkne z hlo hhi
        · rw [rangeSum_step (Nat.zero_le _) hjLt]
          simp only [ha0, reduceCtorEq, ↓reduceIte, Rat.add_zero]; exact hFlLe
        · rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [ha0, Rat.add_zero]; exact hCjGe
    · fsteps_straight; c0_hcall hAddLo; dsimp only [f64AddLoSpec]; intro baseLo hBaseAdd
      fsteps_straight; c0_hcall hSubLo; dsimp only [f64SubLoSpec]; intro dLo hDSub
      fsteps_straight; fguard => hDLoFm _
      · have hDLoF : f64IsFinite dLo = true := (f64IsFinite_iff_expMask _).mpr hDLoFm
        obtain ⟨hBaseF, _, hDSubLe⟩ := hDSub hDLoF
        obtain ⟨_, _, hBaseAddLe⟩ := hBaseAdd hBaseF
        have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
        rw [hjEq, rangeSum_full] at hFlLe hCjGe
        have hCertD : f64ValRat dLo ≤ dot P.y θ - (1 / 2) * normSq θ +
            finSum (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) -
            finSum (fun k : Fin P.p => match assign k with
              | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k)) :=
          Rat.le_trans hDSubLe
            (rat_sub_le (Rat.le_trans hBaseAddLe (rat_add_le hDualFitLe hFlLe)) hCjGe)
        fsteps_straight; refine ndl_step_ok hmL rfl rfl fun m' hm' => ?_
        exact hQ true { outL with D_lo := dLo } m' ((hProbEq assignBs _ m').mpr hm')
          (fun _ => ⟨hDLoF, hThetaFin, C, fun k => hC k (by rw [hjEq]; exact k.isLt), hCertD⟩)
      · fsteps_straight
        exact ndl_step_err hmL rfl rfl rfl fun m' hm' =>
          hRetErr outL bwenErrDualNonfin ivNInfBits m' hm'

public theorem bwen_l0_vsolv_node_dual_lower_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec) :
    ∀ xs m Q X, bwenL0VsolvNodeDualLowerSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_node_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, thetaWs, assignBs, out0, R, hm, hVal, hL0Val,
      hlamLen, hassLen, _, hthetaLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_vsolv_node_dual_lower_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1; have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Rrest, hProbEq⟩ := ndl_mem_equiv probPtr lam0Ptr assignPtr thetaPtr outPtr
    ps pb lam0Ws thetaWs R
  have hRetErr : ∀ (outS : BwenCertOutStruct) (e d : BitVec 64) (m0 : Mem 64),
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
        { outS with D_lo := d, errCode := e } Rrest m0 → Q (false, ()) m0 :=
    fun outS e d m0 hmErr =>
      hQ false { outS with D_lo := d, errCode := e } m0 ((hProbEq assignBs _ m0).mpr hmErr)
        (fun h => nomatch h)
  have hm0 := (hProbEq assignBs out0 mem).mp hm; have hm0U := hm0; unfold NdlExpMem at hm0U
  fsteps_straight; refine wp_ld_i64_eq probPtr _ 0 ps.n (fperm% hm0U) (bv64_addr_zero _)
    (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq probPtr _ 1 ps.p (fperm% hm0U) rfl (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight; refine wp_loop_inv_same (ts := [i64])
    (fun (i, ()) => i.toNat ≤ P.n ∧
      ∀ k : Fin P.n, k.val < i.toNat → f64IsFinite (thetaWs.getD k.val 0#64) = true)
    (fun (i, ()) => P.n - i.toNat)
    (fun Jt hJt => ?_) (fun Jt (i, ()) hinvT ihT => ?_)
  · fsteps_straight; exact hJt (0#64, ()) ⟨Nat.zero_le _, fun _ h => nomatch h⟩
  · rcases hinvT with ⟨hiLe, htf⟩; fsteps_straight; fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < P.n := hPn ▸ hiLtBv
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_of_lt hiLt hPnMax (by decide)
      have hiT : i.toNat < thetaWs.length := list_lt P.n hthetaLen hiLt; fsteps_straight
      refine wp_ld_f64 thetaPtr thetaWs i.toNat (fperm% hm0U) (bv64_addr_idx _ _) hiT ?_
      fsteps_straight; fguard => hfm _
      · fsteps_straight
        refine ihT (i + 1#64, ()) (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
          ⟨by rw [hi1]; exact hiLt, fun k hk => ?_⟩
        rw [hi1] at hk
        by_cases hki : k.val = i.toNat
        · rw [← getElem_eq_getD thetaWs 0#64 hiT hki.symm]
          exact (f64IsFinite_iff_expMask _).mpr hfm
        · exact htf k (nat_lt_of_lt_succ_ne hk hki)
      · fsteps_straight
        exact ndl_step_err hm0 rfl rfl rfl fun m' hm' =>
          hRetErr out0 bwenErrDualNonfin ivNInfBits m' hm'
    · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeBv)
      have hThetaFin : ∀ k : Fin P.n, f64IsFinite (thetaWs.getD k.val 0#64) = true :=
        fun k => htf k (by rw [hiEq]; exact k.isLt)
      fsteps_straight
      refine wp_ld_i64_eq probPtr _ 4 ps.pY (fperm% hm0U) rfl (list_lt 13 rfl (by decide)) rfl ?_
      fsteps_straight
      have hmDot : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
           array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
           (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
            array64 (outPtr + 48#64) [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R))
          mem := by
        rw [bwenCertOutMem_split_tmp] at hm; exact sep_cast hm (by ac_rfl)
      have hYT : ∀ mR, (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
          (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
           array64 (outPtr + 48#64) [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R) mR →
          (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧ (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) :=
        fun mR hmR => ⟨by unfold ProbMem at hmR; exact ⟨_, fperm% hmR⟩, ⟨_, fperm% hmR⟩⟩
      refine head_wp_call (vs := (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
        (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
          ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _, hmDot, hYT,
            hPn ▸ hYLen, hPn ▸ hthetaLen, Nat.lt_of_le_of_lt (hPn ▸ hPnMax) (by decide),
            fun okDot lo1 hi1 m1 hm1 hokDot => ?_⟩)
      let out1 : BwenCertOutStruct := { out0 with tmp_lo := lo1, tmp_hi := hi1 }
      have hm1Exp := (hProbEq assignBs out1 m1).mp (by
        rw [bwenCertOutMem_split_tmp]; exact sep_cast hm1 (by ac_rfl))
      clear hm1
      cases okDot
      · fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
        exact ndl_step_err (e := bwenErrDualNonfin) hm1Exp rfl rfl rfl fun m' hm' =>
          hRetErr out1 bwenErrDualNonfin ivNInfBits m' hm'
      fsteps_straight; refine wp_jnz_t rfl ?_; obtain ⟨_, _, _, hytLe, _⟩ := hokDot rfl
      rw [dot_eq_prob_y (fun i => (hYVal i).2) hPn] at hytLe
      have hm1U := hm1Exp; unfold NdlExpMem at hm1U; fsteps_straight
      refine wp_ld_f64_eq outPtr _ 4 lo1 (fperm% hm1U) rfl (list_lt 9 rfl (by decide)) rfl ?_
      fsteps_straight
      have hmNorm : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆ cell64 (outPtr + 40#64) out1.tmp_hi ⋆
          array64 thetaPtr thetaWs ⋆
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
           array (t := i8) assignPtr assignBs ⋆
           (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi] ⋆
            array64 (outPtr + 48#64) [out1.certified, out1.screenedCount, out1.errCode]) ⋆ R))
          m1 := by
        have h1 := (hProbEq assignBs out1 m1).mpr hm1Exp
        rw [bwenCertOutMem_split_tmp] at h1; exact sep_cast h1 (by ac_rfl)
      refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
        (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
          ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _, hmNorm,
            hPn ▸ hthetaLen, Nat.lt_of_le_of_lt (hPn ▸ hPnMax) (by decide),
            fun okNorm lo2 hi2 m2 hm2 hokNorm => ?_⟩)
      let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo2, tmp_hi := hi2 }
      have hm2Exp := (hProbEq assignBs out2 m2).mp (by
        rw [bwenCertOutMem_split_tmp]; exact sep_cast hm2 (by ac_rfl))
      clear hm2
      cases okNorm
      · fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
        exact ndl_step_err (e := bwenErrDualNonfin) hm2Exp rfl rfl rfl fun m' hm' =>
          hRetErr out2 bwenErrDualNonfin ivNInfBits m' hm'
      fsteps_straight; refine wp_jnz_t rfl ?_; obtain ⟨_, _, _, _, _, httGe⟩ := hokNorm rfl
      rw [normSq_congr_dim hPn thetaWs] at httGe; have hm2U := hm2Exp; unfold NdlExpMem at hm2U
      fsteps_straight
      refine wp_ld_f64_eq outPtr _ 5 hi2 (fperm% hm2U) rfl (list_lt 9 rfl (by decide)) rfl ?_
      fsteps_straight; c0_hcall hMulHi; dsimp only [f64MulHiSpec]; intro halfTt hHalfTt
      fsteps_straight; c0_hcall hSubLo; dsimp only [f64SubLoSpec]; intro dualFitLo hDualFitLo
      fsteps_straight; fguard => hDfFm _
      · have hDualFitF := (f64IsFinite_iff_expMask _).mpr hDfFm
        obtain ⟨_, hHalfF, hFitSub⟩ := hDualFitLo hDualFitF
        obtain ⟨_, _, hHalfLe⟩ := hHalfTt hHalfF
        rw [show f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 from f64ValRat_half] at hHalfLe
        have hDualFitLe : f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ :=
          Rat.le_trans hFitSub (rat_sub_le hytLe
            (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left httGe
              (rat_div_nonneg (by decide) (by decide))) hHalfLe))
        exact ndl_loop_wp Γ hAddLo hAddHi hSubLo hSubHi hDot hCoord
          rfl rfl hVal hL0Val hlamLen hassLen hthetaLen hlamVal hThetaFin
          hDualFitLe hProbEq hRetErr hm2Exp hQ
      · fsteps_straight
        exact ndl_step_err hm2Exp rfl rfl rfl fun m' hm' =>
          hRetErr out2 bwenErrDualNonfin ivNInfBits m' hm'

/-! ## 2. `bwen_l0_vsolv_screen_node_wp` -/

private theorem screen_post_update {P : UnifiedProb} {lam0 : RVec P.p} {θ : RVec P.n}
    {assignBs aBs : List (BitVec 8)} {gapHi cj sumHi : BitVec 64} {j : Fin P.p}
    (haLen : aBs.length = assignBs.length) (hassLen : P.p ≤ assignBs.length)
    (hst0 : aBs.getD j.val 0#8 = 0#8)
    (hGapF : f64IsFinite gapHi = true) (hGapNN : 0 ≤ f64ValRat gapHi)
    (hSumLe : f64ValRat cj + f64ValRat gapHi ≤ f64ValRat sumHi)
    (hlt : f64ValRat sumHi < lam0 j)
    (hcjBound : ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + f64ValRat cj)
    (hSound : (∀ k : Fin P.p, aBs.getD k.val 0#8 = assignBs.getD k.val 0#8 ∨
        aBs.getD k.val 0#8 = 1#8) ∧
      ∀ k : Fin P.p, decodeAssign P.p aBs k = decodeAssign P.p assignBs k ∨
        (decodeAssign P.p assignBs k = .undec ∧ decodeAssign P.p aBs k = .fixed0 ∧
          f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
          ∃ c : Rat, (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            P.xtVec θ k * z ≤ P.penCoord k z + c) ∧ c + f64ValRat gapHi < lam0 k)) :
    (∀ k : Fin P.p, (aBs.set j.val 1#8).getD k.val 0#8 = assignBs.getD k.val 0#8 ∨
      (aBs.set j.val 1#8).getD k.val 0#8 = 1#8) ∧
    ∀ k : Fin P.p, decodeAssign P.p (aBs.set j.val 1#8) k = decodeAssign P.p assignBs k ∨
      (decodeAssign P.p assignBs k = .undec ∧
        decodeAssign P.p (aBs.set j.val 1#8) k = .fixed0 ∧
        f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
        ∃ c : Rat, (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
          P.xtVec θ k * z ≤ P.penCoord k z + c) ∧ c + f64ValRat gapHi < lam0 k) := by
  have hjA : j.val < aBs.length := Nat.lt_of_lt_of_le j.isLt (haLen ▸ hassLen)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hkj : k.val = j.val
    · right; simp [List.getD_eq_getElem?_getD, hkj, hjA]
    · have hget : (aBs.set j.val 1#8).getD k.val 0#8 = aBs.getD k.val 0#8 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkj)]
      rw [hget]; exact hSound.1 k
  · by_cases hkj : k.val = j.val
    · have hkeq : k = j := Fin.ext hkj; subst hkeq
      have hcurU : decodeAssign P.p aBs k = .undec := by
        unfold decodeAssign decodeNodeState; rw [hst0]; rfl
      have hnewF0 : decodeAssign P.p (aBs.set k.val 1#8) k = .fixed0 := by
        unfold decodeAssign decodeNodeState; simp [List.getD_eq_getElem?_getD, hjA]
      have ha0U : decodeAssign P.p assignBs k = .undec := by
        rcases hSound.2 k with heq | ⟨_, hf0, _⟩
        · rw [← heq, hcurU]
        · rw [hcurU] at hf0; cases hf0
      exact Or.inr ⟨ha0U, hnewF0, hGapF, hGapNN, f64ValRat cj, hcjBound,
        rat_lt_of_le_of_lt hSumLe hlt⟩
    · have hget : (aBs.set j.val 1#8).getD k.val 0#8 = aBs.getD k.val 0#8 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkj)]
      have heqD : decodeAssign P.p (aBs.set j.val 1#8) k = decodeAssign P.p aBs k := by
        unfold decodeAssign; rw [hget]
      rw [heqD]; exact hSound.2 k

public theorem bwen_l0_vsolv_screen_node_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec) :
    ∀ xs m Q X, bwenL0VsolvScreenNodeSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_screen_node_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, thetaPtr, gapHi, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, thetaWs, assignBs, out0, R, hm, hVal, hL0Val,
      hlamLen, hassLen, _, hthetaLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_vsolv_screen_node_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2; have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Rrest, hProbEq⟩ := ndl_mem_equiv probPtr lam0Ptr assignPtr thetaPtr outPtr
    ps pb lam0Ws thetaWs R
  have hm0 := (hProbEq assignBs out0 mem).mp hm; have hm0U := hm0; unfold NdlExpMem at hm0U
  fsteps_straight; refine wp_ld_i64_eq probPtr _ 0 ps.n (fperm% hm0U) (bv64_addr_zero _)
    (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq probPtr _ 1 ps.p (fperm% hm0U) rfl (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight; fguard => hGapm _
  · fsteps_straight; fguard => hGapGe _
    · have hGapF := (f64IsFinite_iff_expMask _).mpr hGapm
      have hGapNN : 0 ≤ f64ValRat gapHi := (fcmpLeaf_ge_zero_iff hGapF).mp hGapGe
      let ScreenPost (aBsN : List (BitVec 8)) : Prop :=
        (∀ k : Fin P.p, aBsN.getD k.val 0#8 = assignBs.getD k.val 0#8 ∨
          aBsN.getD k.val 0#8 = 1#8) ∧
        ∀ k : Fin P.p,
          decodeAssign P.p aBsN k = decodeAssign P.p assignBs k ∨
          (decodeAssign P.p assignBs k = .undec ∧ decodeAssign P.p aBsN k = .fixed0 ∧
            f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
            ∃ cj : Rat,
              (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                P.xtVec θ k * z ≤ P.penCoord k z + cj) ∧
              cj + f64ValRat gapHi < lam0 k)
      fsteps_straight; refine wp_loop_inv (ts := [i64, i64])
        (fun (fixed, j, ()) mL =>
          j.toNat ≤ P.p ∧ ∃ (aBs : List (BitVec 8)) (outL : BwenCertOutStruct),
            aBs.length = assignBs.length ∧
            NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs aBs outL Rrest
              mL ∧
            ScreenPost aBs)
        (fun (_, j, ()) _ => P.p - j.toNat)
        (fun Jt hJt => ?_) (fun Jt (fixed, j, ()) mL hinvL ihL => ?_)
      · fsteps_straight
        exact hJt (0#64, 0#64, ()) mem
          ⟨Nat.zero_le _, assignBs, out0, rfl, hm0, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩⟩
      · rcases hinvL with ⟨hjLe, aBs, outL, haLen, hmL, hSound⟩
        fsteps_straight; fguard => hjLtBv _
        · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_of_lt hjLt hPpMax (by decide)
          have hjA : j.toNat < aBs.length := Nat.lt_of_lt_of_le hjLt (haLen ▸ hassLen)
          fsteps_straight; c0_hstep; fsteps_straight
          have hJstep : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8)) (outN : BwenCertOutStruct)
              (mN : Mem 64), aBsN.length = assignBs.length →
              NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs aBsN outN Rrest
                mN → ScreenPost aBsN → J (fxN, ()) mN := by
            intro fxN aBsN outN mN haLN hmN hSN
            apply hJ (fxN, ()) mN; apply wp_blocks_get_here; fsteps_straight
            exact ihL (fxN, j + 1#64, ()) mN (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
              ⟨by rw [hj1]; exact hjLt, aBsN, outN, haLN, hmN, hSN⟩
          clear hJ; have hmLU := hmL; unfold NdlExpMem at hmLU
          refine wp_ld_i8 assignPtr aBs j.toNat (fperm% hmLU) (bv64_addr_i8 _ _) hjA ?_
          have hstE : aBs[j.toNat]'hjA = aBs.getD j.toNat 0#8 := getElem_eq_getD aBs 0#8 hjA rfl
          fsteps_straight; fguard => h032 _
          · have hst0 : aBs.getD j.toNat 0#8 = 0#8 :=
              hstE ▸ bv8_eq_of_setWidth32_eq (c := 0#8) h032
            c0_hstep; fsteps_straight
            have hJ1 : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8)) (outN : BwenCertOutStruct)
                (mN : Mem 64), aBsN.length = assignBs.length →
                NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs aBsN outN
                  Rrest mN → ScreenPost aBsN → J (fxN, ()) mN := by
              intro fxN aBsN outN mN haLN hmN hSN
              apply hJ (fxN, ()) mN; apply wp_blocks_get_here; fsteps_straight
              exact hJstep fxN aBsN outN mN haLN hmN hSN
            clear hJ
            refine wp_ld_i64_eq probPtr _ 3 ps.pX (fperm% hmLU) rfl
              (list_lt 13 rfl (by decide)) rfl ?_
            fsteps_straight; obtain ⟨hmDotJ, hColT⟩ := ndl_col_dot_pre hVal hjLt hProbEq hmL
            refine head_wp_call
              (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()))
              rfl
              (hDot (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())
                mL _ X
                ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs, outL.tmp_lo, outL.tmp_hi, _,
                  hmDotJ, hColT, by rw [col_take_len hXLen hjLt, hPn], hPn ▸ hthetaLen,
                  Nat.lt_of_le_of_lt (hPn ▸ hPnMax) (by decide),
                  fun okDj loJ hiJ mJ hmJ hokDj => ?_⟩)
            let outJ : BwenCertOutStruct := { outL with tmp_lo := loJ, tmp_hi := hiJ }
            have hmJExp := (hProbEq aBs outJ mJ).mp (by
              rw [bwenCertOutMem_split_tmp]; exact sep_cast hmJ (by ac_rfl))
            clear hmJ
            cases okDj
            · fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
              exact hJ1 fixed aBs outJ mJ haLen hmJExp hSound
            fsteps_straight; refine wp_jnz_t rfl ?_; obtain ⟨_, _, _, hxtLo, hxtHi⟩ := hokDj rfl
            rw [dot_col_eq_xtVec (j := ⟨j.toNat, hjLt⟩) hPn
              (fun i => (hXVal i ⟨j.toNat, hjLt⟩).2)] at hxtLo hxtHi
            have hmJU := hmJExp; unfold NdlExpMem at hmJU; fsteps_straight
            refine wp_ld_f64 outPtr _ 4 (fperm% hmJU) rfl (list_lt 9 rfl (by decide)) ?_
            fsteps_straight
            refine wp_ld_f64 outPtr _ 5 (fperm% hmJU) rfl (list_lt 9 rfl (by decide)) ?_
            fsteps_straight; refine head_wp_call (vs := (probPtr, j, loJ, hiJ, ())) rfl
              (hCoord (probPtr, j, loJ, hiJ, ()) mJ _ X
                ⟨ps, pb, P,
                  array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBs ⋆
                    array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outJ ⋆ R,
                  sep_cast ((hProbEq aBs outJ mJ).mpr hmJExp) (by ac_rfl),
                  hVal, hjLt, fun cj hcjSpec => ?_⟩)
            c0_hstep; fsteps_straight
            have hJ2 : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8)) (outN : BwenCertOutStruct)
                (mN : Mem 64), aBsN.length = assignBs.length →
                NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs aBsN outN
                  Rrest mN → ScreenPost aBsN → J (fxN, ()) mN := by
              intro fxN aBsN outN mN haLN hmN hSN
              apply hJ (fxN, ()) mN; apply wp_blocks_get_here; fsteps_straight
              exact hJ1 fxN aBsN outN mN haLN hmN hSN
            clear hJ; fguard => hcjFinm _
            · fsteps_straight; c0_hcall hAddHi; dsimp only [f64AddHiSpec]; intro sumHi hSumAdd
              c0_hstep; fsteps_straight
              have hJ3 : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8)) (outN : BwenCertOutStruct)
                  (mN : Mem 64), aBsN.length = assignBs.length →
                  NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs aBsN outN
                    Rrest mN → ScreenPost aBsN → J (fxN, ()) mN := by
                intro fxN aBsN outN mN haLN hmN hSN
                apply hJ (fxN, ()) mN; apply wp_blocks_get_here; fsteps_straight
                exact hJ2 fxN aBsN outN mN haLN hmN hSN
              clear hJ; fguard => hSumFinm _
              · have hlamLt : j.toNat < lam0Ws.length := list_lt P.p hlamLen hjLt; fsteps_straight
                refine wp_ld_f64 lam0Ptr lam0Ws j.toNat (fperm% hmJU) (bv64_addr_idx _ _) hlamLt ?_
                fsteps_straight; fguard => hltCmp _
                · fsteps_straight
                  refine wp_st_i8 assignPtr aBs j.toNat (fperm% hmJU) (bv64_addr_i8 _ _) hjA
                    fun mJ' hmJ' => ?_
                  fsteps_straight; have hcjF := (f64IsFinite_iff_expMask _).mpr hcjFinm
                  have hSumF := (f64IsFinite_iff_expMask _).mpr hSumFinm
                  obtain ⟨_, _, hSumLe⟩ := hSumAdd hSumF
                  have hlamE := getElem_eq_getD lam0Ws 0#64 hlamLt rfl
                  have hlamF : f64IsFinite (lam0Ws[j.toNat]'hlamLt) = true :=
                    hlamE ▸ (hlamVal ⟨j.toNat, hjLt⟩).1
                  have hlamV : f64ValRat (lam0Ws[j.toNat]'hlamLt) = lam0 ⟨j.toNat, hjLt⟩ :=
                    hlamE ▸ (hlamVal ⟨j.toNat, hjLt⟩).2
                  have hlt : f64ValRat sumHi < lam0 ⟨j.toNat, hjLt⟩ :=
                    hlamV ▸ (fcmpLeaf_eq_rat_lt hSumF hlamF).mp hltCmp
                  have hcjBound : ∀ z : Rat, loSat (P.lo ⟨j.toNat, hjLt⟩) z →
                      hiSat (P.hi ⟨j.toNat, hjLt⟩) z →
                      P.xtVec θ ⟨j.toNat, hjLt⟩ * z ≤
                        P.penCoord ⟨j.toNat, hjLt⟩ z + f64ValRat cj :=
                    fun z hlo hhi =>
                      (hcjSpec hcjF).2.2 (P.xtVec θ ⟨j.toNat, hjLt⟩) z hxtLo hxtHi hlo hhi
                  exact hJ3 (fixed + 1#64) (aBs.set j.toNat 1#8) outJ mJ'
                    (by rw [List.length_set]; exact haLen) (by unfold NdlExpMem; exact fperm% hmJ')
                    (screen_post_update haLen hassLen hst0 hGapF hGapNN hSumLe hlt hcjBound hSound)
                · exact hJ3 fixed aBs outJ mJ haLen hmJExp hSound
              · exact hJ3 fixed aBs outJ mJ haLen hmJExp hSound
            · exact hJ2 fixed aBs outJ mJ haLen hmJExp hSound
          · exact hJstep fixed aBs outL mL haLen hmL hSound
        · fsteps_straight; exact hQ fixed aBs outL mL haLen ((hProbEq aBs outL mL).mpr hmL) hSound
    · fsteps_straight
      exact hQ 0#64 assignBs out0 mem rfl ((hProbEq assignBs out0 mem).mpr hm0)
        ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  · fsteps_straight
    exact hQ 0#64 assignBs out0 mem rfl ((hProbEq assignBs out0 mem).mpr hm0)
      ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩

#assert_std3 bwen_l0_vsolv_node_dual_lower_wp
#assert_std3 bwen_l0_vsolv_screen_node_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DualAndScreen
