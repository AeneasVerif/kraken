/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.RelaxedComplete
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
# `NumOpt.Proofs.L0Solver.LeafCcdWp`: WP Proofs for `refresh_res` & `leaf_ccd`

Verifies functions 10 & 11 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`):
1. `bwen_l0_vsolv_refresh_res_wp` against `bwenL0VsolvRefreshResSpec`: exact non-FMA row residual
   refresh achieving `|r_out[i] - B.res β i| ≤ l0LeafDeltaR0 Rg`.
2. `bwen_l0_vsolv_leaf_ccd_wp` against `bwenL0VsolvLeafCcdSpec`: strongly-convex leaf CCD on fixed
   support `S = {j : assign[j] != FIXED0}`, sliced via `c0_subexpr!` (`lccdStepSub`, `lccdCoordSub`,
   `lccdSweepSub`) into `< 300`-LOC decls proving geometric primal suboptimality contraction
   `q^K H0 + l0LeafECyc Rg / (1 - q)` and refreshed residual `theta_cand` accuracy.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Memory Layout & Pure Helpers (`<= std3`) -/

private def RefrExpMem (probPtr betaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs : List (BitVec 64))
    (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ Rrest

private theorem refr_mem_equiv (probPtr betaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs : List (BitVec 64)) (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (rWs : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ R) m0 ↔
      RefrExpMem probPtr betaPtr rPtr ps pb betaWs rWs Rrest m0 := by
  refine ⟨array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          (if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun rWs m0 => ?_⟩
  unfold ProbMem BwenProbMem BwenProbStruct.toWords RefrExpMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)

private def LccdExpMem (probPtr assignPtr betaPtr thetaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (assignBs : List (BitVec 8))
    (betaWs thetaWs rWs : List (BitVec 64)) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array (t := i8) assignPtr assignBs ⋆
    array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rWs ⋆ Rrest

private theorem lccd_mem_equiv (probPtr assignPtr betaPtr thetaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (assignBs : List (BitVec 8)) (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (betaWs thetaWs rWs : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rWs ⋆ R) m0 ↔
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaWs thetaWs rWs
        Rrest m0 := by
  refine ⟨(if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun b t r m0 => ?_⟩
  unfold ProbMem BwenProbMem BwenProbStruct.toWords LccdExpMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)

private theorem lccd_rangeSum_zero {k : Nat} (f : Fin k → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]

private theorem lccd_decodeLo_some {loW : BitVec 64} {v : Rat}
    (h : decodeLoBound loW = some (some v)) : f64IsFinite loW = true ∧ f64ValRat loW = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite loW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

private theorem lccd_decodeHi_some {hiW : BitVec 64} {v : Rat}
    (h : decodeHiBound hiW = some (some v)) : f64IsFinite hiW = true ∧ f64ValRat hiW = v := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite hiW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

private theorem lccd_val_zero_of_not_ne {w : BitVec 64}
    (hf : f64IsFinite w = true) (hne : fcmpLeaf .ne .d w 0#64 = false) :
    f64ValRat w = 0 := by
  have h1 := fcmpLeaf_eq_rat_ne hf f64IsFinite_zero
  rw [f64ValRat_zero] at h1
  exact Classical.byContradiction fun h0 => Bool.noConfusion ((h1.mpr h0).symm.trans hne)

private theorem lccd_val_ne_zero_of_ne {w : BitVec 64}
    (hf : f64IsFinite w = true) (hne : fcmpLeaf .ne .d w 0#64 = true) :
    f64ValRat w ≠ 0 := by
  have h1 := (fcmpLeaf_eq_rat_ne hf f64IsFinite_zero).mp hne
  rwa [f64ValRat_zero] at h1

private theorem floatResultRel_exists_d (u : Float.Model.UnpackedFloat) :
    ∃ r : BitVec 64, floatResultRel .d u r := by
  unfold floatResultRel; split
  · exact ⟨0x7FF8000000000000#64, by decide⟩
  · exact ⟨packFloat .d u, rfl⟩

private theorem lccd_partial_abs_le_Mr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) (k : Nat) :
    (B.y i).abs + rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤ R.M_r := by
  have hle : rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤
      finSum (fun q => (B.X i q * β q).abs) := by
    unfold rangeSum; refine finSum_le fun q => ?_
    split; exact Rat.le_refl; exact rat_abs_nonneg _
  have htot := (regime_res_abs_le_Mr R hβ i).1
  grind

private theorem wp_ld_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩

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

private theorem list13_lt (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : BitVec 64)
    (i : Nat) (hi : i < 13) :
    i < [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12].length := hi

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
  congr 1; grind

private theorem bv64_addr_mul_add (base j nB i : BitVec 64) {n : Nat} (hPn : nB.toNat = n) :
    base + (j * nB + i) * 8#64 = base + BitVec.ofNat 64 (8 * (j.toNat * n + i.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hPn,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  congr 1; grind

/-! ## 2. Function 10: `bwen_l0_vsolv_refresh_res_wp` (`<= std3`) -/

public theorem bwen_l0_vsolv_refresh_res_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0VsolvRefreshResSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_refresh_res_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, rWs, R, hm, hVal, hpMax, hbetaLen, hrLen, hQ⟩
  unfold Func.wp bwen_l0_vsolv_refresh_res_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hyLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let β : RVec P.p := fun q => f64ValRat (betaWs.getD q.val 0#64)
  obtain ⟨Rrest, hMemEq⟩ := refr_mem_equiv probPtr betaPtr rPtr ps pb betaWs R
  have hmExp : RefrExpMem probPtr betaPtr rPtr ps pb betaWs rWs Rrest mem := (hMemEq rWs mem).mp hm
  clear hm
  have hmU := hmExp; unfold RefrExpMem at hmU
  fsteps_straight
  refine wp_ld_i64 probPtr _ 0 (fperm% hmU) (bv64_addr_zero probPtr)
    (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 0 (by decide)) ?_; fsteps_straight
  refine wp_ld_i64 probPtr _ 1 (fperm% hmU) rfl
    (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 1 (by decide)) ?_; fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) mL => ∃ rCur : List (BitVec 64),
      i.toNat ≤ P.n ∧ rCur.length = P.n ∧
      RefrExpMem probPtr betaPtr rPtr ps pb betaWs rCur Rrest mL ∧
      ∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
        (∀ q : Fin P.p, f64IsFinite (betaWs.getD q.val 0#64) = true) →
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β →
        ∀ k : Fin P.n, k.val < i.toNat →
          f64IsFinite (rCur.getD k.val 0#64) = true ∧
          (f64ValRat (rCur.getD k.val 0#64) -
            (P.toBwenProblem loVal hiVal hlo hhi hcurv).res β k).abs ≤ l0LeafDeltaR0 Rg)
    (fun (i, ()) _ => P.n - i.toNat)
    (fun Jo hJo => ?_) (fun Jo (i, ()) mL hinv ih => ?_)
  · fsteps_straight
    exact hJo (0#64, ()) mem
      ⟨rWs, Nat.zero_le _, hrLen, hmExp, fun _ _ _ _ _ _ _ _ _ hk => by simp at hk⟩
  · rcases hinv with ⟨rCur, hiLe, hrCurL, hmL, hRowsOk⟩
    have hmLU := hmL; unfold RefrExpMem at hmLU
    fsteps_straight; fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < P.n := hPn ▸ hiLtBv
      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
      let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
      have hyE : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
        getElem_eq_getD pb.yWs 0#64 (by omega) rfl
      have hyF : f64IsFinite (pb.yWs[i.toNat]'(by omega)) = true := hyE ▸ (hyVal iFin).1
      have hyV : f64ValRat (pb.yWs[i.toNat]'(by omega)) = P.y iFin := hyE ▸ (hyVal iFin).2
      fsteps_straight
      refine wp_ld_i64 probPtr _ 4 (fperm% hmLU) rfl
        (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 4 (by decide)) ?_; fsteps_straight
      refine wp_ld_f64 ps.pY pb.yWs i.toNat (fperm% hmLU) (bv64_addr_idx ps.pY i) (by omega) ?_
      fsteps_straight
      refine wp_loop_inv_same (ts := [f64, i64])
        (fun (s, j, ()) => j.toNat ≤ P.p ∧
          ∀ (loVal hiVal : RVec P.p)
            (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
            (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
            (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
            (∀ q : Fin P.p, f64IsFinite (betaWs.getD q.val 0#64) = true) →
            (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β →
            f64IsFinite s = true ∧
            (f64ValRat s - (P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q))).abs
              ≤ (ratPow (1 + u64) (j.toNat + 1) - 1) *
                ((P.y iFin).abs + rangeSum 0 j.toNat (fun q => (P.X iFin q * β q).abs)) +
                (j.toNat : Rat) * ratPow (1 + u64) j.toNat * eta64)
        (fun (_, j, ()) => P.p - j.toNat)
        (fun Ji hJi => ?_) (fun Ji (s, j, ()) hinvI ihI => ?_)
      · fsteps_straight
        refine hJi (pb.yWs[i.toNat]'(by omega), 0#64, ())
          ⟨Nat.zero_le _, fun loVal hiVal hlo hhi hcurv Rg _ _ => ⟨hyF, ?_⟩⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, lccd_rangeSum_zero, lccd_rangeSum_zero, hyV,
          show P.y iFin - (P.y iFin - 0) = 0 by grind, show (0 : Rat).abs = 0 by decide,
          ratPow_succ, ratPow_zero]
        have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg (P.y iFin))
        simp; grind
      · rcases hinvI with ⟨hjLe, hsOk⟩
        fsteps_straight; fguard => hjLtBv hjGeBv
        · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
          have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpMax; omega)
          let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
          have hltIdx : j.toNat * P.n + i.toNat < pb.xWs.length := by
            rw [hxLen]
            have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
            rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
          have hbE : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
            getElem_eq_getD betaWs 0#64 (by omega) rfl
          have hxE : pb.xWs[j.toNat * P.n + i.toNat]'hltIdx =
              pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
            getElem_eq_getD pb.xWs 0#64 hltIdx rfl
          fsteps_straight
          refine wp_ld_f64 betaPtr betaWs j.toNat (fperm% hmLU) (bv64_addr_idx _ _) (by omega) ?_
          c0_hstep; fsteps_straight
          have hJbj : ∀ sN : BitVec 64,
              (∀ (loVal hiVal : RVec P.p)
                (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
                (∀ q : Fin P.p, f64IsFinite (betaWs.getD q.val 0#64) = true) →
                (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β →
                f64IsFinite sN = true ∧
                (f64ValRat sN -
                  (P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q))).abs ≤
                  (ratPow (1 + u64) (j.toNat + 2) - 1) *
                    ((P.y iFin).abs + rangeSum 0 (j.toNat + 1) (fun q => (P.X iFin q * β q).abs)) +
                    ((j.toNat + 1 : Nat) : Rat) * ratPow (1 + u64) (j.toNat + 1) * eta64) →
              J (sN, ()) mL := fun sN hsN => by
            apply hJ (sN, ()) mL; apply wp_blocks_get_here; fsteps_straight
            exact ihI (sN, j + 1, ()) (by dsimp only; rw [hj1]; omega)
              (by dsimp only; rw [hj1]; exact ⟨by omega, hsN⟩)
          clear hJ
          fguard => hbjNe hbjEq
          · fsteps_straight
            refine wp_ld_i64 probPtr _ 3 (fperm% hmLU) rfl
              (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 3 (by decide)) ?_; fsteps_straight
            refine wp_ld_f64 ps.pX pb.xWs (j.toNat * P.n + i.toNat) (fperm% hmLU)
              (bv64_addr_mul_add ps.pX j ps.n i hPn) hltIdx ?_; fsteps_straight
            rename_i hrProd hrSub
            refine hJbj _ fun loVal hiVal hlo hhi hcurv Rg hβFin hβBox => ?_
            have ⟨hsF, hsErr⟩ := hsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox
            have hMr413 := (l0_regime_pow2_bounds Rg hpMax).1
            have hStep := rn_refresh_step (xW := pb.xWs[j.toNat * P.n + i.toNat]'hltIdx)
              (bW := betaWs[j.toNat]'(by omega)) hjLt hpMax Rg.M_r_nonneg
              (Rat.le_trans hMr413 (pow2Z_le_of_le (by decide)))
              (lccd_partial_abs_le_Mr Rg hβBox iFin (j.toNat + 1)) hsF hsErr
              (hxE ▸ (hxVal iFin jFin).1) (hxE ▸ (hxVal iFin jFin).2)
              (hbE ▸ hβFin jFin) (by rw [hbE]) hrProd hrSub
            exact ⟨hStep.2.1, hStep.2.2⟩
          · refine hJbj s fun loVal hiVal hlo hhi hcurv Rg hβFin hβBox => ?_
            have ⟨hsF, hsErr⟩ := hsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox
            have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hbE ▸ hβFin jFin
            have hb0 : β jFin = 0 := by
              dsimp only [β]; rw [← hbE]; exact lccd_val_zero_of_not_ne hbF hbjEq
            exact ⟨hsF, rn_refresh_skip hjLt hb0 hsErr⟩
        · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
          fsteps_straight
          refine wp_st_f64 rPtr rCur i.toNat (fperm% hmLU) (bv64_addr_idx _ _) (by omega)
            fun mL' hmL' => ?_
          fsteps_straight
          refine ih (i + 1, ()) mL' (by dsimp only; rw [hi1]; omega)
            ⟨rCur.set i.toNat s, by rw [hi1]; omega, by simp [hrCurL],
              by unfold RefrExpMem; exact fperm% hmL',
              fun loVal hiVal hlo hhi hcurv Rg hβFin hβBox k hk => ?_⟩
          rw [hi1] at hk
          by_cases hki : k.val = i.toNat
          · have hkeq : k = iFin := Fin.ext hki; subst hkeq
            rw [getD_set_self _ _ _ _ (by omega)]
            have ⟨hsF, hsErr⟩ := hsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox
            rw [hjEq] at hsErr
            exact ⟨hsF, rn_refresh_finish Rg hpMax hβBox iFin hsErr⟩
          · rw [getD_set_ne _ _ _ _ _ (by omega)]
            exact hRowsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox k (by omega)
    · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeBv)
      fsteps_straight
      exact hQ rCur mL hrCurL ((hMemEq rCur mL).mpr hmL)
        (fun loVal hiVal hlo hhi hcurv Rg hβFin hβBox k =>
          hRowsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox k (by omega))

#assert_std3 bwen_l0_vsolv_refresh_res_wp

/-! ## 3. Structural Sub-ASTs (`c0_subexpr!`) for `bwen_l0_vsolv_leaf_ccd` -/

private c0_subexpr! lccdCoordSub from bwen_l0_vsolv_leaf_ccd_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_refresh_res", callSkip 0]

private c0_subexpr! lccdStepSub from lccdCoordSub at
  [callSkip 1, to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_group 1]

private c0_subexpr! lccdProxSub from lccdStepSub at
  [body 0, to_jnz 1, jnzF, to_group 1]

/-! ## 4. Per-Sweep Coordinate Invariant & Active-Coordinate Step (`lccd_fixed1_step_wp`) -/

private def LccdCoordInv (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (beta0Ws betaCur rCur : List (BitVec 64)) (j : Nat) : Prop :=
  ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun i => ratSq (P.X i q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
    B_a.BoxFeas β0 →
    (∀ q : Fin P.p, f64IsFinite (betaCur.getD q.val 0#64) = true) ∧
    (∀ i : Fin P.n, f64IsFinite (rCur.getD i.val 0#64) = true) ∧
    ∃ steps : List (ApproxStep P.p),
      steps.map ApproxStep.coord = (List.finRange P.p).take j ∧
      (∀ st ∈ steps, st.accepted = true) ∧
      (∀ st ∈ steps, B_a.lo st.coord ≤ st.value ∧ st.value ≤ B_a.hi st.coord) ∧
      (∀ pre st suf, steps = pre ++ st :: suf →
        (st.value - B_a.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoordCMin Rg ∧
        (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
          (st.value - B_a.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoord Rg)) ∧
      (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64)) = approxCycle steps β0 ∧
      ∀ i : Fin P.n,
        (f64ValRat (rCur.getD i.val 0#64) - B_a.res (approxCycle steps β0) i).abs ≤
          l0LeafDriftBound Rg j

private theorem lccd_coordInv_snoc {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws betaCur betaCur' rCur rCur' : List (BitVec 64)}
    {j : Nat} (hjLt : j < P.p)
    (hPrev : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j)
    (hStep : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
      (hcurv : ∀ q : Fin P.p, 0 < finSum (fun i => ratSq (P.X i q)) + P.rho q)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
      let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
      let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
      (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
      B_a.BoxFeas β0 →
      (∀ q : Fin P.p, f64IsFinite (betaCur.getD q.val 0#64) = true) →
      B_a.BoxFeas β →
      (∀ i : Fin P.n, f64IsFinite (rCur.getD i.val 0#64) = true) →
      (∀ i : Fin P.n, (f64ValRat (rCur.getD i.val 0#64) - B_a.res β i).abs ≤
        l0LeafDriftBound Rg j) →
      ∃ bnewW : BitVec 64,
        f64IsFinite bnewW = true ∧
        B_a.lo ⟨j, hjLt⟩ ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B_a.hi ⟨j, hjLt⟩ ∧
        ((f64ValRat bnewW - B_a.coordTarget β ⟨j, hjLt⟩).abs ≤ l0LeafEpsCoordCMin Rg ∧
         (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
           (f64ValRat bnewW - B_a.coordTarget β ⟨j, hjLt⟩).abs ≤ l0LeafEpsCoord Rg)) ∧
        (∀ q : Fin P.p, f64IsFinite (betaCur'.getD q.val 0#64) = true) ∧
        (fun q : Fin P.p => f64ValRat (betaCur'.getD q.val 0#64)) =
          setCoord β ⟨j, hjLt⟩ (f64ValRat bnewW) ∧
        (∀ i : Fin P.n, f64IsFinite (rCur'.getD i.val 0#64) = true ∧
          (f64ValRat (rCur'.getD i.val 0#64) -
            B_a.res (setCoord β ⟨j, hjLt⟩ (f64ValRat bnewW)) i).abs ≤
            l0LeafDriftBound Rg (j + 1))) :
    LccdCoordInv P lam0 assignBs beta0Ws betaCur' rCur' (j + 1) := by
  intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf Pl0 B_a β0 hβ0Fin hβ0Box
  obtain ⟨hβF, hrF, steps, hMap, hAcc, hBox, hErr, hCyc, hrDrift⟩ :=
    hPrev hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0Fin hβ0Box
  have hβBox : B_a.BoxFeas (fun q => f64ValRat (betaCur.getD q.val 0#64)) := by
    rw [hCyc]; exact leaf_approxCycle_boxFeas steps hβ0Box (fun s hs _ => hBox s hs)
  obtain ⟨bnewW, _, hloB, hhiB, hEps, hβ'F, hβ'Eq, hr'Ok⟩ :=
    hStep hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0Fin hβ0Box hβF hβBox hrF
      (hCyc ▸ hrDrift)
  refine ⟨hβ'F, fun i => (hr'Ok i).1, steps ++ [⟨⟨j, hjLt⟩, f64ValRat bnewW, true⟩], ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [List.map_append, hMap, leaf_finRange_take_succ hjLt]; rfl
  · intro st hst; rcases List.mem_append.mp hst with h1 | h2
    · exact hAcc st h1
    · simp at h2; subst h2; rfl
  · intro st hst; rcases List.mem_append.mp hst with h1 | h2
    · exact hBox st h1
    · simp at h2; subst h2; exact ⟨hloB, hhiB⟩
  · intro pre st suf hsp
    rcases leaf_list_split_of_snoc hsp with ⟨rfl, rfl, rfl⟩ | ⟨suf', _, hsuf⟩
    · rw [← hCyc]; exact hEps
    · exact hErr pre st suf' hsuf
  · rw [leaf_approxCycle_snoc_accepted, ← hCyc]; exact hβ'Eq
  · intro i; rw [leaf_approxCycle_snoc_accepted, ← hCyc]; exact (hr'Ok i).2

private theorem lccd_dot_pair_step {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0} {hlo : ∀ q, P.lo q = some (loVal q)}
    {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {a : Fin P.p → NodeState}
    {β : RVec P.p} {rCur : List (BitVec 64)} {i : Nat} (hiLt : i < P.n) (jFin : Fin P.p)
    (hpMax : P.p ≤ l0VsolvMaxP)
    (hβBox : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β)
    (hrF : ∀ k : Fin P.n, f64IsFinite (rCur.getD k.val 0#64) = true)
    (hrDr : ∀ k : Fin P.n, (f64ValRat (rCur.getD k.val 0#64) -
      (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β k).abs ≤
      l0LeafDriftBound Rg jFin.val)
    {x2 xr xW rW rX2p rX2 rXrp rXr : BitVec 64}
    (hx2F : f64IsFinite x2 = true) (hx2NN : 0 ≤ f64ValRat x2) (hxrF : f64IsFinite xr = true)
    (h0Z : i = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0)
    (hx2E : (f64ValRat x2 - rangeSum 0 i (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) i - 1) * rangeSum 0 i (fun k => (P.X k jFin * P.X k jFin).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxrE : (f64ValRat xr -
        rangeSum 0 i (fun k => P.X k jFin * f64ValRat (rCur.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) i - 1) *
        rangeSum 0 i (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = P.X ⟨i, hiLt⟩ jFin)
    (hrEq : rW = rCur.getD i 0#64)
    (hrX2p : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d xW)) rX2p)
    (hrX2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d rX2p)) rX2)
    (hrXrp : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d rW)) rXrp)
    (hrXr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xr) (unpackFloat .d rXrp)) rXr) :
    f64IsFinite rX2 = true ∧ 0 ≤ f64ValRat rX2 ∧ f64IsFinite rXr = true ∧
    (f64ValRat rX2 - rangeSum 0 (i + 1) (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) * rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 ∧
    (f64ValRat rXr -
        rangeSum 0 (i + 1) (fun k => P.X k jFin * f64ValRat (rCur.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) *
        rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 := by
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hBds := l0_regime_pow2_bounds Rg hpMax
  have hX2Le : rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) ≤
      (P.n : Rat) * ratSq Rg.M_X := by
    have hc : (P.n : Rat) * ratSq Rg.M_X = (P.n : Rat) * (Rg.M_X * Rg.M_X) := rfl
    rw [hc, ← finSum_const (n := P.n)]; unfold rangeSum; refine finSum_le fun k => ?_
    split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (Rg.hX k jFin)
    · exact Rat.mul_nonneg Rg.hMX Rg.hMX
  have hrHat : ∀ k : Fin P.n, (f64ValRat (rCur.getD k.val 0#64)).abs ≤ l0LeafMrHat Rg := fun k => by
    have ht := rat_abs_add_le
      (f64ValRat (rCur.getD k.val 0#64) - B_a.res β k) (B_a.res β k)
    rw [show f64ValRat (rCur.getD k.val 0#64) - B_a.res β k + B_a.res β k =
      f64ValRat (rCur.getD k.val 0#64) by grind] at ht
    have h1 := Rat.le_trans (hrDr k) (l0LeafDriftBound_le_max Rg hpMax (Nat.le_of_lt jFin.isLt))
    have h2 : (B_a.res β k).abs ≤ Rg.M_r := (regime_res_abs_le_Mr R_a hβBox k).2
    unfold l0LeafMrHat; grind
  have hXrLe : rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) ≤
      (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg := by
    have hc : (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg = (P.n : Rat) * (Rg.M_X * l0LeafMrHat Rg) := by
      grind
    rw [hc, ← finSum_const (n := P.n)]; unfold rangeSum; refine finSum_le fun k => ?_
    split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (hrHat k)
    · exact Rat.mul_nonneg Rg.hMX (l0LeafMrHat_nonneg Rg)
  have hXr634 : (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg ≤ pow2Z 634 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMX
      (maxDim_le_pow2Z20 Rg.hDims.2.1) Rg.hNoOverflow.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX)
      (l0LeafMrHat_nonneg Rg) h1 hBds.2.2.2.1 (c := 634) (by omega)
  have hS1 := rn_dot_step (x := fun k => P.X k jFin) (y := fun k => P.X k jFin)
    hiLt P.hn.2 (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))
    (Rat.le_trans hBds.2.2.2.2.1 (pow2Z_le_of_le (by omega))) hX2Le hx2F
    (fun h => (h0Z h).1) hx2E hxF hxV hxF hxV hrX2p hrX2
  have hS2 := rn_dot_step (x := fun k => P.X k jFin)
    (y := fun k => f64ValRat (rCur.getD k.val 0#64)) hiLt P.hn.2
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) (l0LeafMrHat_nonneg Rg))
    (Rat.le_trans hXr634 (pow2Z_le_of_le (by omega))) hXrLe hxrF
    (fun h => (h0Z h).2) hxrE hxF hxV (by rw [hrEq]; exact hrF ⟨i, hiLt⟩) (by rw [hrEq]) hrXrp hrXr
  exact ⟨hS1.2.1, hS1.2.2.2 hx2NN (ratSq_nonneg _), hS2.2.1, hS1.2.2.1, hS2.2.2.1⟩

private def LccdXuncRel (lpW lnW curvW gW xuncW : BitVec 64) : Prop :=
  (f64ValRat lpW < f64ValRat gW → f64IsFinite gW = true →
    ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) ∧
  (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW → f64IsFinite gW = true →
    ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) ∧
  (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
    f64IsFinite gW = true → xuncW = 0#64)

private def LccdDotEnd (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (beta0Ws rCur : List (BitVec 64)) (j : Nat) (hjLt : j < P.p) (x2 xr : BitVec 64) : Prop :=
  ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
    let rVec : RVec P.n := fun k => f64ValRat (rCur.getD k.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
    B_a.BoxFeas β0 →
    f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧ f64IsFinite xr = true ∧
    (f64ValRat x2 - rangeSum 0 P.n (fun k => P.X k ⟨j, hjLt⟩ * P.X k ⟨j, hjLt⟩)).abs ≤
      (ratPow (1 + u64) P.n - 1) *
        rangeSum 0 P.n (fun k => (P.X k ⟨j, hjLt⟩ * P.X k ⟨j, hjLt⟩).abs) +
        (P.n : Rat) * ratPow (1 + u64) P.n * eta64 ∧
    (f64ValRat xr - rangeSum 0 P.n (fun k => P.X k ⟨j, hjLt⟩ * rVec k)).abs ≤
      (ratPow (1 + u64) P.n - 1) *
        rangeSum 0 P.n (fun k => (P.X k ⟨j, hjLt⟩ * rVec k).abs) +
        (P.n : Rat) * ratPow (1 + u64) P.n * eta64

private theorem lccd_prox_curv_g {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {assignBs : List (BitVec 8)} {beta0Ws betaCur rCur : List (BitVec 64)}
    {j : BitVec 64} {x2 xr : BitVec 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hjLt : j.toNat < P.p) (hbLen : betaCur.length = P.p)
    (hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8)
    (hInv : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (hDotEnd : LccdDotEnd P lam0 assignBs beta0Ws rCur j.toNat hjLt x2 xr)
    (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec)
    (hβ0F : ∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true)
    (hβ0B : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p assignBs)).BoxFeas (fun q => f64ValRat (beta0Ws.getD q.val 0#64)))
    (curvW x2bW gW : BitVec 64)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d (pb.rhoWs.getD j.toNat 0#64))) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2) (unpackFloat .d (betaCur[j.toNat]'(by omega)))) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xr) (unpackFloat .d x2bW)) gW) :
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
    let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
    (f64IsFinite curvW = true ∧ Rg.cMin / 4 ≤ f64ValRat curvW ∧
      0 < f64ValRat curvW ∧ (f64ValRat curvW - B_a.curv jFin).abs ≤ Rg.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true ∧
      (f64ValRat gW - (B_a.colSq jFin * β jFin + B_a.corr β jFin)).abs ≤ l0LeafDeltaC Rg) ∧
    (∀ (xuncW bnewW diffW : BitVec 64),
      LccdXuncRel (pb.lpWs.getD j.toNat 0#64) (pb.lnWs.getD j.toNat 0#64) curvW gW xuncW →
      (let b1 := if fcmpLeaf .lt .d xuncW (pb.loWs.getD j.toNat 0#64)
         then pb.loWs.getD j.toNat 0#64 else xuncW
       bnewW = if fcmpLeaf .gt .d b1 (pb.hiWs.getD j.toNat 0#64)
         then pb.hiWs.getD j.toNat 0#64 else b1) →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bnewW)
        (unpackFloat .d (betaCur[j.toNat]'(by omega)))) diffW →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B_a.lo jFin ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B_a.hi jFin ∧
      (f64ValRat bnewW - B_a.coordTarget β jFin).abs ≤ l0LeafEpsCoordCMin Rg ∧
      (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
        (f64ValRat bnewW - B_a.coordTarget β jFin).abs ≤ l0LeafEpsCoord Rg) ∧
      f64IsFinite diffW = true ∧
      (f64ValRat diffW = 0 ↔ f64ValRat bnewW = β jFin)) := by
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
  have hne0 : decodeAssign P.p assignBs jFin ≠ .fixed0 := by
    unfold decodeAssign decodeNodeState; dsimp only [jFin]; rw [ite_eq_right hne1]
    split <;> intro h <;> cases h
  have hboldE : betaCur[j.toNat]'(by omega) = betaCur.getD j.toNat 0#64 :=
    getElem_eq_getD betaCur 0#64 (by omega) rfl
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
  let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
  have ⟨hx2F, hx2NN, hxrF, hx2E, hxrE⟩ :=
    hDotEnd hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
  have ⟨hβF, _, steps, _, _, hBox, _, hCyc, hrDr⟩ :=
    hInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
  have hβBoxA : B_a.BoxFeas β := by
    dsimp only [β]; rw [hCyc]; exact leaf_approxCycle_boxFeas steps hβ0B (fun s hs _ => hBox s hs)
  have hloD : decodeLoBound (pb.loWs.getD j.toNat 0#64) = some (some (loVal jFin)) := by
    rw [(hCoordVal jFin).2.2.2.2.2.2.1, hlo jFin]
  have hhiD : decodeHiBound (pb.hiWs.getD j.toNat 0#64) = some (some (hiVal jFin)) := by
    rw [(hCoordVal jFin).2.2.2.2.2.2.2, hhi jFin]
  have hloEq := lccd_decodeLo_some hloD
  have hhiEq := lccd_decodeHi_some hhiD
  have hBaLo : B_a.lo jFin = loVal jFin := by
    dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb, UnifiedProb.toBwenProblem]; simp [hne0]
  have hBaHi : B_a.hi jFin = hiVal jFin := by
    dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb, UnifiedProb.toBwenProblem]; simp [hne0]
  have hBase := leaf_ccd_coord_curv_g_prox (leafRegimeOf Pl0 Rg (decodeAssign P.p assignBs))
    hpMax jFin hβBoxA (by intro i; dsimp only [β]; rw [hCyc]; exact hrDr i)
    hx2F hx2NN (rn_dot_finish P.hn.2 hx2E) hxrF (rn_dot_finish P.hn.2 hxrE)
    (hCoordVal jFin).2.2.2.2.1 (hCoordVal jFin).2.2.2.2.2.1
    (by rw [hboldE]; exact hβF jFin) (by rw [hboldE])
    (hCoordVal jFin).1 (hCoordVal jFin).2.1 (hCoordVal jFin).2.2.1 (hCoordVal jFin).2.2.2.1
    hloEq.1 (by rw [hloEq.2, hBaLo]) hhiEq.1 (by rw [hhiEq.2, hBaHi])
    hcurvRel hx2bRel hgRel
  exact ⟨hBase.1, hBase.2.1, fun xuncW bnewW diffW hxR hbn hdiff =>
    hBase.2.2 xuncW bnewW diffW (fun h => hxR.1 h hBase.2.1.2.1)
      (fun h1 h2 => hxR.2.1 h1 h2 hBase.2.1.2.1) (fun h1 h2 => hxR.2.2 h1 h2 hBase.2.1.2.1)
      hbn hdiff⟩

private theorem lccd_prox_update_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr assignPtr betaPtr thetaPtr rPtr nBV j xjPtr x2 xr iDead curvW : BitVec 64}
    {Jout : Cont []}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws betaCur thetaWs rCur : List (BitVec 64)}
    {Rrest : Mem 64 → Prop} {mem : Mem 64}
    (hnBV : nBV = ps.n) (hxjPtr : xjPtr = ps.pX + j * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hjLt : j.toNat < P.p) (hbLen : betaCur.length = P.p) (hrLen : rCur.length = P.n)
    (hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d (pb.rhoWs.getD j.toNat 0#64))) curvW)
    (hInv : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (hDotEnd : LccdDotEnd P lam0 assignBs beta0Ws rCur j.toNat hjLt x2 xr)
    (hmExp : LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur thetaWs
      rCur Rrest mem)
    (hJout : ∀ (betaN rN : List (BitVec 64)) (mN : Mem 64),
      betaN.length = P.p → rN.length = P.n →
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN thetaWs rN
        Rrest mN →
      LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) → Jout () mN) :
    wp Γ Q X (lccdProxSub probPtr betaPtr rPtr nBV j (Jout, ()) xjPtr x2 xr iDead curvW) mem := by
  subst hnBV; subst hxjPtr
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpLen : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnLen : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloLen : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiLen : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
  have hlpE : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
  have hlnE : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
  have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.loWs 0#64 (by omega) rfl
  have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
  have hboldE : betaCur[j.toNat]'(by omega) = betaCur.getD j.toNat 0#64 :=
    getElem_eq_getD betaCur 0#64 (by omega) rfl
  have hmU := hmExp; unfold LccdExpMem at hmU
  unfold lccdProxSub
  c0_hstep; fsteps_straight
  have hJc : ∀ (iAny : BitVec 64) (betaN rN : List (BitVec 64)) (mN : Mem 64),
      betaN.length = P.p → rN.length = P.n →
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN thetaWs rN Rrest mN →
      LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) →
      J (iAny, ()) mN := fun iAny betaN rN mN hbN hrN hmN hInvN => by
    apply hJ (iAny, ()) mN; apply wp_blocks_get_here; fsteps_straight
    exact hJout betaN rN mN hbN hrN hmN hInvN
  have hCurvFail : ¬(f64IsFinite curvW = true ∧ fcmpLeaf .gt .d curvW 0#64 = true) →
      J (iDead, ()) mem := fun hBad => by
    apply hJc iDead betaCur rCur mem hbLen hrLen hmExp
    refine lccd_coordInv_snoc hjLt hInv
      fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B _ _ _ _ => ?_
    obtain ⟨x2bD, hx2bD⟩ := floatResultRel_exists_d
      (UnpackedFloat.mul .binary64 (unpackFloat .d x2)
        (unpackFloat .d (betaCur[j.toNat]'(by omega))))
    obtain ⟨gD, hgD⟩ := floatResultRel_exists_d
      (UnpackedFloat.add .binary64 (unpackFloat .d xr) (unpackFloat .d x2bD))
    have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv hDotEnd hl0 loVal hiVal
      hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW x2bD gD hcurvRel hx2bD hgD
    exact False.elim (hBad ⟨hCG.1.1, (fcmpLeaf_gt_zero_iff hCG.1.1).mpr hCG.1.2.2.1⟩)
  fguard => hcurvFinm hcurvInfm
  · fsteps_straight; fguard => hcurvGt hcurvNgt
    · fsteps_straight
      refine wp_ld_f64 betaPtr betaCur j.toNat (fperm% hmU) (bv64_addr_idx betaPtr j) (by omega) ?_
      fsteps_straight; rename_i hx2bRel hgRel
      let gW := r
      refine wp_ld_i64 probPtr _ 5 (fperm% hmU) rfl
        (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 5 (by decide)) ?_; fsteps_straight
      refine wp_ld_f64 ps.pLamPos pb.lpWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
      fsteps_straight
      refine wp_ld_i64 probPtr _ 6 (fperm% hmU) rfl
        (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 6 (by decide)) ?_; fsteps_straight
      refine wp_ld_f64 ps.pLamNeg pb.lnWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
      c0_hstep; fsteps_straight
      have hJx : ∀ xuncW : BitVec 64,
          LccdXuncRel (pb.lpWs[j.toNat]'(by omega)) (pb.lnWs[j.toNat]'(by omega)) curvW gW xuncW →
          J (xuncW, ()) mem := fun xuncW hxuncRel => by
        apply hJ (xuncW, ()) mem; apply wp_blocks_get_here
        c0_hstep; fsteps_straight
        have hJb1 : ∀ b1W : BitVec 64,
            b1W = (if fcmpLeaf .lt .d xuncW (pb.loWs[j.toNat]'(by omega))
                   then pb.loWs[j.toNat]'(by omega) else xuncW) →
            J (b1W, ()) mem := fun b1W hb1Eq => by
          apply hJ (b1W, ()) mem; apply wp_blocks_get_here
          c0_hstep; fsteps_straight
          have hJbn : ∀ bnewW : BitVec 64,
              bnewW = (if fcmpLeaf .gt .d b1W (pb.hiWs[j.toNat]'(by omega))
                       then pb.hiWs[j.toNat]'(by omega) else b1W) →
              J (bnewW, ()) mem := fun bnewW hbnEq => by
            apply hJ (bnewW, ()) mem; apply wp_blocks_get_here; c0_hstep; fsteps_straight
            have hJbn2 : ∀ (iAny : BitVec 64) (betaN rN : List (BitVec 64)) (mN : Mem 64),
                betaN.length = P.p → rN.length = P.n →
                LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN
                  thetaWs rN Rrest mN →
                LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) →
                J (iAny, ()) mN := fun iAny betaN rN mN hbN hrN hmN hInvN => by
              apply hJ (iAny, ()) mN; apply wp_blocks_get_here; fsteps_straight
              exact hJout betaN rN mN hbN hrN hmN hInvN
            clear hJ
            fguard => hbnewFinm hbnewInfm
            · fsteps_straight; rename_i hdiffRel
              let diffW := r
              c0_hstep; fsteps_straight
              have hJdf : ∀ (iAny : BitVec 64) (betaN rN : List (BitVec 64)) (mN : Mem 64),
                  betaN.length = P.p → rN.length = P.n →
                  LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN
                    thetaWs rN Rrest mN →
                  LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) →
                  J (iAny, ()) mN := fun iAny betaN rN mN hbN hrN hmN hInvN => by
                apply hJ (iAny, ()) mN; apply wp_blocks_get_here; fsteps_straight
                exact hJbn2 iAny betaN rN mN hbN hrN hmN hInvN
              clear hJ
              have hDiffSkip : (f64IsFinite diffW = true → fcmpLeaf .ne .d diffW 0#64 = false) →
                  J (iDead, ()) mem := fun hSkip => by
                apply hJdf iDead betaCur rCur mem hbLen hrLen hmExp
                refine lccd_coordInv_snoc hjLt hInv
                  fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B hβF _ hrF hrDr =>
                    ?_
                have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv hDotEnd
                  hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW _ gW
                  hcurvRel hx2bRel hgRel
                have hProx := hCG.2.2 xuncW bnewW diffW (by rwa [← hlpE, ← hlnE])
                  (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]; exact hbnEq) hdiffRel
                have hd0 : f64ValRat diffW = 0 :=
                  lccd_val_zero_of_not_ne hProx.2.2.2.2.2.2.1 (hSkip hProx.2.2.2.2.2.2.1)
                have hEqB : f64ValRat bnewW = f64ValRat (betaCur.getD j.toNat 0#64) :=
                  hProx.2.2.2.2.2.2.2.mp hd0
                have hSetEq : setCoord (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64))
                    jFin (f64ValRat bnewW) =
                    fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64) := by
                  funext q; unfold setCoord
                  by_cases hq : q = jFin
                  · subst hq; simp; exact hEqB
                  · simp [hq]
                refine ⟨bnewW, hProx.2.1, hProx.2.2.1, hProx.2.2.2.1,
                  ⟨hProx.2.2.2.2.1, hProx.2.2.2.2.2.1⟩, hβF, hSetEq.symm, fun k => ⟨hrF k, ?_⟩⟩
                rw [hSetEq]; exact Rat.le_trans (hrDr k) (l0LeafDriftBound_mono Rg (Nat.le_succ _))
              fguard => hdiffFinm hdiffInfm
              · fsteps_straight; fguard => hdiffNe hdiffEq
                · fsteps_straight
                  refine wp_st_f64 betaPtr betaCur j.toNat (fperm% hmU) (bv64_addr_idx betaPtr j)
                    (by omega) fun mB hmB => ?_
                  fsteps_straight
                  refine wp_loop_inv (ts := [i64])
                    (fun (ir, ()) mR => ∃ rNew : List (BitVec 64),
                      ir.toNat ≤ P.n ∧ rNew.length = P.n ∧
                      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs
                        (betaCur.set j.toNat bnewW) thetaWs rNew Rrest mR ∧
                      ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
                        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
                        (M_lam0 : Rat),
                        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                        (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
                        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
                        let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
                        let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
                        let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
                        let β' := setCoord β jFin (f64ValRat bnewW)
                        (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
                        B_a.BoxFeas β0 →
                        (∀ k : Fin P.n, k.val < ir.toNat →
                          f64IsFinite (rNew.getD k.val 0#64) = true ∧
                          (f64ValRat (rNew.getD k.val 0#64) - B_a.res β' k).abs ≤
                            l0LeafDriftBound Rg (j.toNat + 1)) ∧
                        (∀ k : Fin P.n, ir.toNat ≤ k.val →
                          rNew.getD k.val 0#64 = rCur.getD k.val 0#64))
                    (fun (ir, ()) _ => P.n - ir.toNat)
                    (fun Jr hJr => ?_) (fun Jr (ir, ()) mR hinvR ihR => ?_)
                  · fsteps_straight
                    exact hJr (0#64, ()) mB ⟨rCur, Nat.zero_le _, hrLen,
                      by unfold LccdExpMem; exact fperm% hmB,
                      fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ h => by simp at h, fun _ _ => rfl⟩⟩
                  · rcases hinvR with ⟨rNew, hirLe, hrNewL, hmR, hrUpd⟩
                    have hmRU := hmR; unfold LccdExpMem at hmRU
                    fsteps_straight; fguard => hirLtBv hirGeBv
                    · have hirLt : ir.toNat < P.n := hPn ▸ hirLtBv
                      have hir1 := bv64_add1_toNat ir (by unfold bwenMaxDim at hPnMax; omega)
                      have hltIdx : j.toNat * P.n + ir.toNat < pb.xWs.length := by
                        rw [hxLen]
                        have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
                        rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
                      fsteps_straight
                      refine wp_ld_f64 rPtr rNew ir.toNat (fperm% hmRU)
                        (bv64_addr_idx _ _) (by omega) ?_
                      fsteps_straight
                      refine wp_ld_f64 ps.pX pb.xWs (j.toNat * P.n + ir.toNat) (fperm% hmRU)
                        (bv64_addr_col_row ps.pX j ps.n ir hPn) hltIdx ?_; fsteps_straight
                      rename_i hrDx hrSub
                      let rNewW := r
                      refine wp_st_f64 rPtr rNew ir.toNat (fperm% hmRU) (bv64_addr_idx _ _)
                        (by omega) fun mR' hmR' => ?_; fsteps_straight
                      refine ihR (ir + 1, ()) mR' (by dsimp only; rw [hir1]; omega)
                        ⟨rNew.set ir.toNat rNewW, by rw [hir1]; omega, by simp [hrNewL],
                          by unfold LccdExpMem; exact fperm% hmR',
                          fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B => ?_⟩
                      have ⟨hDone, hRest⟩ :=
                        hrUpd hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
                      have ⟨hβF, hrF, steps, _, _, hBox, _, hCyc, hrDr⟩ :=
                        hInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
                      have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv hDotEnd
                        hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW _ gW
                        hcurvRel hx2bRel hgRel
                      have hProx := hCG.2.2 xuncW bnewW diffW (by rwa [← hlpE, ← hlnE])
                        (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]; exact hbnEq) hdiffRel
                      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
                      let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
                      let R_a := leafRegimeOf Pl0 Rg (decodeAssign P.p assignBs)
                      have hβBoxA : B_a.BoxFeas (fun q => f64ValRat (betaCur.getD q.val 0#64)) := by
                        rw [hCyc]
                        exact leaf_approxCycle_boxFeas steps hβ0B (fun s hs _ => hBox s hs)
                      let irFin : Fin P.n := ⟨ir.toNat, hirLt⟩
                      have hxE : pb.xWs[j.toNat * P.n + ir.toNat]'hltIdx =
                          pb.xWs.getD (j.toNat * P.n + ir.toNat) 0#64 :=
                        getElem_eq_getD pb.xWs 0#64 hltIdx rfl
                      have hrEq : rNew[ir.toNat]'(by omega) = rCur.getD ir.toNat 0#64 := by
                        rw [getElem_eq_getD rNew 0#64 (by omega) rfl]
                        exact hRest irFin (Nat.le_refl _)
                      have hRu := leaf_ccd_res_update_step
                        (xW := pb.xWs[j.toNat * P.n + ir.toNat]'hltIdx)
                        (rW := rNew[ir.toNat]'(by omega)) R_a hpMax jFin irFin hβBoxA
                        (hboldE ▸ hβF jFin) (hboldE ▸ rfl) hProx.2.1
                        ⟨hProx.2.2.1, hProx.2.2.2.1⟩ hdiffRel hProx.2.2.2.2.2.2.1
                        (hxE ▸ (hxVal irFin jFin).1) (hxE ▸ (hxVal irFin jFin).2)
                        (hrEq ▸ hrF irFin) (by rw [hrEq, hCyc]; exact hrDr irFin) hrDx hrSub
                      constructor
                      · intro k hk; rw [hir1] at hk
                        by_cases hki : k.val = ir.toNat
                        · have : k = irFin := Fin.ext hki; subst this
                          rw [getD_set_self _ _ _ _ (by omega)]; exact ⟨hRu.2.1, hRu.2.2⟩
                        · rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hDone k (by omega)
                      · intro k hk; rw [hir1] at hk
                        rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hRest k (by omega)
                    · have hirEq : ir.toNat = P.n := Nat.le_antisymm hirLe (hPn ▸ hirGeBv)
                      apply hJdf ir (betaCur.set j.toNat bnewW) rNew mR (by simp [hbLen]) hrNewL hmR
                      refine lccd_coordInv_snoc hjLt hInv fun hl0 loVal hiVal hlo hhi hcurv Rg
                        M_lam0 hReg hLeaf hβ0F hβ0B hβF _ _ _ => ?_
                      have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv hDotEnd
                        hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW _ gW
                        hcurvRel hx2bRel hgRel
                      have hProx := hCG.2.2 xuncW bnewW diffW (by rwa [← hlpE, ← hlnE])
                        (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]; exact hbnEq) hdiffRel
                      have hDone :=
                        (hrUpd hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B).1
                      refine ⟨bnewW, hProx.2.1, hProx.2.2.1, hProx.2.2.2.1,
                        ⟨hProx.2.2.2.2.1, hProx.2.2.2.2.2.1⟩, fun q => ?_,
                        leaf_setCoord_of_getD_update betaCur jFin bnewW hbLen,
                        fun k => hDone k (by omega)⟩
                      by_cases hqj : q.val = j.toNat
                      · rw [hqj, getD_set_self _ _ _ _ (by omega)]; exact hProx.2.1
                      · rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hβF q
                · exact hDiffSkip fun _ => hdiffEq
              · exact hDiffSkip fun hf => False.elim (((f64IsFinite_iff_expMask _).mp hf) hdiffInfm)
            · apply hJbn2 iDead betaCur rCur mem hbLen hrLen hmExp
              refine lccd_coordInv_snoc hjLt hInv
                fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B _ _ _ _ => ?_
              have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv hDotEnd
                hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW _ gW
                hcurvRel hx2bRel hgRel
              obtain ⟨diffD, hdiffD⟩ := floatResultRel_exists_d
                (UnpackedFloat.sub .binary64 (unpackFloat .d bnewW)
                  (unpackFloat .d (betaCur[j.toNat]'(by omega))))
              have hProx := hCG.2.2 xuncW bnewW diffD (by rwa [← hlpE, ← hlnE])
                (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]; exact hbnEq) hdiffD
              exact False.elim (((f64IsFinite_iff_expMask _).mp hProx.2.1) hbnewInfm)
          clear hJ
          refine wp_ld_i64 probPtr _ 9 (fperm% hmU) rfl
            (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 9 (by decide)) ?_; fsteps_straight
          refine wp_ld_f64 ps.pHi pb.hiWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          fsteps_straight; fguard => hb1Gt hb1Le
          · fsteps_straight
            refine wp_ld_i64 probPtr _ 9 (fperm% hmU) rfl
              (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 9 (by decide)) ?_; fsteps_straight
            refine wp_ld_f64 ps.pHi pb.hiWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
            exact hJbn (pb.hiWs[j.toNat]'(by omega)) (by rw [ite_eq_left hb1Gt])
          · exact hJbn b1W (by rw [ite_eq_right (by rw [hb1Le]; decide)])
        clear hJ
        refine wp_ld_i64 probPtr _ 8 (fperm% hmU) rfl
          (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 8 (by decide)) ?_; fsteps_straight
        refine wp_ld_f64 ps.pLo pb.loWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
        fsteps_straight; fguard => hxLt hxGe
        · fsteps_straight
          refine wp_ld_i64 probPtr _ 8 (fperm% hmU) rfl
            (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 8 (by decide)) ?_; fsteps_straight
          refine wp_ld_f64 ps.pLo pb.loWs j.toNat (fperm% hmU) (bv64_addr_idx _ _) (by omega) ?_
          exact hJb1 (pb.loWs[j.toNat]'(by omega)) (by rw [ite_eq_left hxLt])
        · exact hJb1 xuncW (by rw [ite_eq_right (by rw [hxGe]; decide)])
      clear hJ
      have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := hlpE ▸ (hCoordVal jFin).1
      have hlnF : f64IsFinite (pb.lnWs[j.toNat]'(by omega)) = true := hlnE ▸ (hCoordVal jFin).2.2.1
      have hnlF : f64IsFinite ((pb.lnWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64) = true := by
        rw [f64IsFinite_fneg]; exact hlnF
      fguard => hgGt hgLe
      · fsteps_straight; rename_i hrSub hrDiv
        exact hJx _ ⟨fun _ _ => ⟨_, hrSub, hrDiv⟩,
          fun h1 _ hgF => absurd ((fcmpLeaf_eq_rat_gt hgF hlpF).mp hgGt) h1,
          fun h1 _ hgF => absurd ((fcmpLeaf_eq_rat_gt hgF hlpF).mp hgGt) h1⟩
      · fsteps_straight; c0_hstep; fsteps_straight
        have hJx2 : ∀ xuncW : BitVec 64,
            LccdXuncRel (pb.lpWs[j.toNat]'(by omega)) (pb.lnWs[j.toNat]'(by omega)) curvW gW xuncW →
            J (xuncW, ()) mem := fun xuncW hR => by
          apply hJ (xuncW, ()) mem; apply wp_blocks_get_here; exact hJx xuncW hR
        clear hJ
        fguard => hgLt hgGe
        · fsteps_straight; rename_i hrAdd hrDiv
          exact hJx2 _ ⟨fun hlt hgF => False.elim (Bool.noConfusion
              (((fcmpLeaf_eq_rat_gt hgF hlpF).mpr hlt).symm.trans hgLe)),
            fun _ _ _ => ⟨_, hrAdd, hrDiv⟩,
            fun _ h2 hgF => absurd
              (by have h := (fcmpLeaf_eq_rat_lt hgF hnlF).mp hgLt; rwa [f64ValRat_neg] at h) h2⟩
        · exact hJx2 0#64 ⟨fun hlt hgF => False.elim (Bool.noConfusion
              (((fcmpLeaf_eq_rat_gt hgF hlpF).mpr hlt).symm.trans hgLe)),
            fun _ hlt hgF => False.elim (Bool.noConfusion
              (((fcmpLeaf_eq_rat_lt hgF hnlF).mpr
                (by rw [f64ValRat_neg]; exact hlt)).symm.trans hgGe)),
            fun _ _ _ => rfl⟩
    · exact hCurvFail fun h => Bool.noConfusion (h.2.symm.trans hcurvNgt)
  · exact hCurvFail fun h => ((f64IsFinite_iff_expMask _).mp h.1) hcurvInfm

private theorem lccd_fixed1_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr assignPtr betaPtr thetaPtr rPtr nBV j xjPtr : BitVec 64} {J : Cont []}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws betaCur thetaWs rCur : List (BitVec 64)}
    {Rrest : Mem 64 → Prop} {mem : Mem 64}
    (hnBV : nBV = ps.n) (hxjPtr : xjPtr = ps.pX + j * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hjLt : j.toNat < P.p) (hbLen : betaCur.length = P.p) (hrLen : rCur.length = P.n)
    (hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8)
    (hInv : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (hmExp : LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur thetaWs
      rCur Rrest mem)
    (hJ : ∀ (betaN rN : List (BitVec 64)) (mN : Mem 64),
      betaN.length = P.p → rN.length = P.n →
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN thetaWs rN
        Rrest mN →
      LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) → J () mN) :
    wp Γ Q X (lccdStepSub probPtr betaPtr rPtr nBV j (J, ()) xjPtr) mem := by
  subst hnBV; subst hxjPtr
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoLen : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
  have hmU := hmExp; unfold LccdExpMem at hmU
  unfold lccdStepSub
  refine wp_loop_inv_same (ts := [f64, f64, i64])
    (fun (x2, xr, i, ()) => i.toNat ≤ P.n ∧
      (i.toNat = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0) ∧
      ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
        let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
        let rVec : RVec P.n := fun k => f64ValRat (rCur.getD k.val 0#64)
        (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
        B_a.BoxFeas β0 →
        f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧ f64IsFinite xr = true ∧
        (f64ValRat x2 - rangeSum 0 i.toNat (fun k => P.X k jFin * P.X k jFin)).abs ≤
          (ratPow (1 + u64) i.toNat - 1) *
            rangeSum 0 i.toNat (fun k => (P.X k jFin * P.X k jFin).abs) +
            (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64 ∧
        (f64ValRat xr - rangeSum 0 i.toNat (fun k => P.X k jFin * rVec k)).abs ≤
          (ratPow (1 + u64) i.toNat - 1) *
            rangeSum 0 i.toNat (fun k => (P.X k jFin * rVec k).abs) +
            (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64)
    (fun (_, _, i, ()) => P.n - i.toNat)
    (fun Jd hJd => ?_) (fun Jd (x2, xr, i, ()) hinvD ihD => ?_)
  · fsteps_straight
    have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
    have hz0 : f64ValRat (0#64 : BitVec 64) = 0 := f64ValRat_zero
    refine hJd (0#64, 0#64, 0#64, ()) ⟨Nat.zero_le _, fun _ => ⟨hz0, hz0⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨f64IsFinite_zero, by rw [hz0]; exact Rat.le_refl,
        f64IsFinite_zero, ?_, ?_⟩⟩ <;>
    · have h0a : (0 : Rat).abs = 0 := by decide
      rw [h0n, lccd_rangeSum_zero, lccd_rangeSum_zero, hz0, ratPow_zero, Rat.sub_self, h0a,
        Rat.sub_self]
      change (0 : Rat) ≤ 0 * 0 + 0 * 1 * eta64
      rw [Rat.zero_mul, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
  · rcases hinvD with ⟨hiLe, h0Z, hDotOk⟩
    fsteps_straight; fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < P.n := hPn ▸ hiLtBv
      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
      have hltIdx : j.toNat * P.n + i.toNat < pb.xWs.length := by
        rw [hxLen]
        have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
        rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
      let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
      have hxE : pb.xWs[j.toNat * P.n + i.toNat]'hltIdx =
          pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
        getElem_eq_getD pb.xWs 0#64 hltIdx rfl
      have hrE : rCur[i.toNat]'(by omega) = rCur.getD i.toNat 0#64 :=
        getElem_eq_getD rCur 0#64 (by omega) rfl
      fsteps_straight
      refine wp_ld_f64 ps.pX pb.xWs (j.toNat * P.n + i.toNat) (fperm% hmU)
        (bv64_addr_col_row ps.pX j ps.n i hPn) hltIdx ?_; fsteps_straight
      rename_i hrX2p hrX2
      refine wp_ld_f64 rPtr rCur i.toNat (fperm% hmU) (bv64_addr_idx rPtr i) (by omega) ?_
      fsteps_straight; rename_i hrXrp hrXr
      refine ihD (_, _, i + 1, ()) (by dsimp only; rw [hi1]; omega) ?_
      dsimp only; rw [hi1]
      refine ⟨by omega, fun h => by omega,
        fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B => ?_⟩
      have ⟨hx2F, hx2NN, hxrF, hx2E, hxrE⟩ :=
        hDotOk hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
      have ⟨_, hrF, steps, _, _, hBox, _, hCyc, hrDr⟩ :=
        hInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
      have hβBoxA := leaf_approxCycle_boxFeas steps hβ0B (fun s hs _ => hBox s hs)
      exact lccd_dot_pair_step hiLt jFin hpMax hβBoxA hrF hrDr hx2F hx2NN hxrF h0Z
        hx2E hxrE (hxE ▸ (hxVal iFin jFin).1) (hxE ▸ (hxVal iFin jFin).2) hrE hrX2p hrX2 hrXrp hrXr
    · have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGeBv)
      fsteps_straight
      refine wp_ld_i64 probPtr _ 7 (fperm% hmU) rfl
        (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 7 (by decide)) ?_; fsteps_straight
      refine wp_ld_f64 ps.pRho pb.rhoWs j.toNat (fperm% hmU) (bv64_addr_idx ps.pRho j) (by omega) ?_
      fsteps_straight; rename_i hcurvRel
      exact lccd_prox_update_wp rfl rfl hVal hL0Val hjLt hbLen hrLen hne1
        (by rwa [← getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl]) hInv
        (fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B => by
          have h := hDotOk hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
          rwa [hiEq] at h)
        hmExp hJ

/-! ## 5. Sweep Body (`lccd_sweep_body_wp`) & Entry (`bwen_l0_vsolv_leaf_ccd_wp`) -/

private def LccdSweepInv (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (betaCur : List (BitVec 64)) (sw : Nat) : Prop :=
  ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun i => ratSq (P.X i q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (betaCur.getD q.val 0#64) = true) ∧
    B_a.BoxFeas β ∧
    (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
      ∀ γ : RVec P.p, B_a.BoxFeas γ →
        B_a.obj β - B_a.obj γ ≤
          ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) sw * l0LeafH0 Rg +
            l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∧
    (∀ (βstar : RVec P.p) (H0 eps : Rat),
      B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
      0 < Rg.D_box2 → 0 < Rg.L → 0 < H0 → 0 < eps →
      l0LeafH0 Rg ≤ H0 →
      4 * l0LeafEwCMin Rg ≤ eps →
      4 * l0LeafEFloorRho0 Rg ≤ Rg.a_ccd * ratSq eps →
      let b_eff := if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0 else (5 / 32) * Rg.a_ccd
      let h := B_a.obj β - B_a.obj βstar
      h ≤ eps ∨ (eps < h ∧ h ≤ H0 ∧ 1 / H0 + b_eff * (sw : Rat) ≤ 1 / h)) ∧
    (∀ (K : Nat) (μK L_max : Rat) (βstar : RVec P.p),
      1 ≤ K → nodeFixed1Count (decodeAssign P.p assignBs) ≤ K →
      RestrictedStrongConvex Pl0 K μK →
      0 ≤ L_max →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → Pl0.colSq j ≤ L_max) →
      B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
      B_a.obj β - B_a.obj βstar ≤
        ratPow (rscCycleFactorQ K μK L_max) sw * l0LeafH0 Rg +
          l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max))

private theorem lccd_sweep_body_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hRefr : Γ.Has "bwen_l0_vsolv_refresh_res" bwenL0VsolvRefreshResSpec)
    {probPtr assignPtr betaPtr thetaPtr rPtr nBV pBV sw : BitVec 64} {Jsw : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws thetaWs r0Ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hassLen : P.p ≤ assignBs.length)
    (hbLen : beta0Ws.length = P.p) (hrLen : r0Ws.length = P.n)
    (hSwInv : LccdSweepInv P lam0 assignBs beta0Ws sw.toNat)
    (hmFull : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
      array64 betaPtr beta0Ws ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr r0Ws ⋆ R) mem)
    (hJsw : ∀ (jOut : BitVec 64) (betaN rN : List (BitVec 64)) (mN : Mem 64),
      betaN.length = P.p → rN.length = P.n →
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr betaN ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rN ⋆ R) mN →
      LccdSweepInv P lam0 assignBs betaN (sw.toNat + 1) → Jsw (jOut, sw + 1#64, ()) mN) :
    wp Γ Q X (lccdCoordSub probPtr assignPtr betaPtr rPtr nBV pBV (Jsw, ()) sw) mem := by
  subst hnBV; subst hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  obtain ⟨Rrest, hMemEq⟩ := lccd_mem_equiv probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs R
  unfold lccdCoordSub
  refine head_wp_call (vs := (probPtr, betaPtr, rPtr, ())) rfl
    (hRefr (probPtr, betaPtr, rPtr, ()) mem _ X
      ⟨ps, pb, P, beta0Ws, r0Ws,
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆ R,
        fperm% hmFull, hVal, hpMax, hbLen, hrLen, fun r1Ws m1 hr1Len hm1 hr1Ok => ?_⟩)
  have hm1Full : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
      array64 betaPtr beta0Ws ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr r1Ws ⋆ R) m1 := fperm% hm1
  have hInitCoord : LccdCoordInv P lam0 assignBs beta0Ws beta0Ws r1Ws 0 := by
    intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf Pl0 B_a β0 hβ0F hβ0B
    have hβ0BoxP : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β0 := fun q => by
      have hlo0 : loVal q ≤ 0 := by have h := (hl0.2.2.2 q).1; rw [hlo q] at h; exact h
      have hhi0 : 0 ≤ hiVal q := by have h := (hl0.2.2.2 q).2.1; rw [hhi q] at h; exact h
      have hq := hβ0B q
      dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb, UnifiedProb.toBwenProblem] at hq ⊢
      by_cases h0 : decodeAssign P.p assignBs q = .fixed0
      · simp only [h0, ↓reduceIte] at hq; grind
      · simp only [h0, ↓reduceIte] at hq; exact hq
    have hr1 := hr1Ok loVal hiVal hlo hhi hcurv Rg hβ0F hβ0BoxP
    refine ⟨hβ0F, (fun i => (hr1 i).1), [], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun pre _ _ h => by cases pre <;> simp at h), rfl, fun i => ?_⟩
    rw [l0LeafDriftBound_zero]; exact (hr1 i).2
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) mL => ∃ betaCur rCur : List (BitVec 64),
      j.toNat ≤ P.p ∧ betaCur.length = P.p ∧ rCur.length = P.n ∧
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur
        thetaWs rCur Rrest mL ∧
      LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (fun (j, ()) _ => P.p - j.toNat)
    (fun Jc hJc => ?_) (fun Jc (j, ()) mL hinvC ihC => ?_)
  · fsteps_straight
    exact hJc (0#64, ()) m1
      ⟨beta0Ws, r1Ws, Nat.zero_le _, hbLen, hr1Len, (hMemEq _ _ _ m1).mp hm1Full, hInitCoord⟩
  · rcases hinvC with ⟨betaCur, rCur, hjLe, hbCurL, hrCurL, hmL, hCInv⟩
    have hmLU := hmL; unfold LccdExpMem at hmLU
    fsteps_straight; fguard => hjLtBv hjGeBv
    · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
      have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpMax; omega)
      c0_hstep; fsteps_straight
      have hJstep : ∀ (betaN rN : List (BitVec 64)) (mN : Mem 64),
          betaN.length = P.p → rN.length = P.n →
          LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN
            thetaWs rN Rrest mN →
          LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) → J () mN :=
        fun betaN rN mN hbN hrN hmN hInvN => by
          apply hJ () mN; apply wp_blocks_get_here; fsteps_straight
          exact ihC (j + 1, ()) mN (by dsimp only; rw [hj1]; omega)
            (by dsimp only; rw [hj1]; exact ⟨betaN, rN, by omega, hbN, hrN, hmN, hInvN⟩)
      refine wp_ld_i8 assignPtr assignBs j.toNat (fperm% hmLU) (bv64_addr_i8 _ _) (by omega) ?_
      fsteps_straight; fguard => hne32 h132
      · have hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8 := by
          rw [← getElem_eq_getD assignBs 0#8 (by omega) rfl]; intro h; apply hne32; rw [h]; decide
        fsteps_straight
        refine wp_ld_i64 probPtr _ 3 (fperm% hmLU) rfl
          (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 3 (by decide)) ?_; fsteps_straight
        exact lccd_fixed1_step_wp rfl rfl hVal hL0Val hjLt hbCurL hrCurL hne1 hCInv hmL hJstep
      · have h18 : assignBs[j.toNat]'(by omega) = 1#8 := by bv_omega
        have ha0 : decodeAssign P.p assignBs ⟨j.toNat, hjLt⟩ = .fixed0 := by
          unfold decodeAssign decodeNodeState
          rw [← getElem_eq_getD assignBs 0#8 (by omega) rfl, h18]; rfl
        apply hJstep betaCur rCur mL hbCurL hrCurL hmL
        refine lccd_coordInv_snoc hjLt hCInv
          fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf _ _ hβF hβBox hrF hrDr => ?_
        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
        have hβj0 : f64ValRat (betaCur.getD j.toNat 0#64) = 0 := by
          have hjB := hβBox ⟨j.toNat, hjLt⟩
          dsimp only [B_a, leafBwenProb] at hjB; simp only [ha0, ↓reduceIte] at hjB; grind
        have ht0 := leaf_ccd_fixed0_target Pl0 (decodeAssign P.p assignBs) ⟨j.toNat, hjLt⟩ ha0
          (fun q => f64ValRat (betaCur.getD q.val 0#64))
        have hSetEq :
            setCoord (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64)) ⟨j.toNat, hjLt⟩ 0 =
            fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64) := by
          funext q; unfold setCoord
          by_cases hq : q = ⟨j.toNat, hjLt⟩
          · subst hq; simp; exact hβj0.symm
          · simp [hq]
        refine ⟨0#64, f64IsFinite_zero,
          (by dsimp only [B_a, leafBwenProb]; simp [ha0, f64ValRat_zero]),
          (by dsimp only [B_a, leafBwenProb]; simp [ha0, f64ValRat_zero]),
          ⟨(by rw [f64ValRat_zero, ht0, show (0 : Rat) - 0 = 0 by grind,
                show (0 : Rat).abs = 0 by decide]
               exact l0LeafEpsCoordCMin_nonneg Rg),
           (fun hρPos _ => by
              rw [f64ValRat_zero, ht0, show (0 : Rat) - 0 = 0 by grind,
                show (0 : Rat).abs = 0 by decide]
              exact l0LeafEpsCoord_nonneg Rg hρPos)⟩,
          hβF, (by rw [f64ValRat_zero, hSetEq]), fun i => ⟨hrF i, ?_⟩⟩
        rw [f64ValRat_zero, hSetEq]
        exact Rat.le_trans (hrDr i) (l0LeafDriftBound_mono Rg (Nat.le_succ _))
    · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
      fsteps_straight
      apply hJsw j betaCur rCur mL hbCurL hrCurL ((hMemEq betaCur thetaWs rCur mL).mpr hmL)
      intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
      have ⟨hβ0F, hβ0B, hPrevRho, hPrevBox, hPrevRsc⟩ :=
        hSwInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
      obtain ⟨hβF, _, steps, hMap, hAcc, hBox, hErr, hCyc, _⟩ :=
        hCInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
      rw [hjEq, List.take_of_length_le (by simp)] at hMap
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
      let R_a := leafRegimeOf Pl0 Rg (decodeAssign P.p assignBs)
      have hBoxN : B_a.BoxFeas (fun q => f64ValRat (betaCur.getD q.val 0#64)) := by
        rw [hCyc]; exact leaf_approxCycle_boxFeas steps hβ0B (fun s hs _ => hBox s hs)
      refine ⟨hβF, hBoxN, ?_, ?_, ?_⟩
      · intro hρPos hcMinEq γ hγ
        have ⟨_, hCon⟩ := leaf_ccd_cycle_contraction R_a hρPos hcMinEq hMap hAcc hβ0B hBox
          (fun pre st suf hsp => (hErr pre st suf hsp).2 hρPos hcMinEq)
        rw [← hCyc] at hCon
        exact leaf_ccd_geom_step hρPos (hPrevRho hρPos hcMinEq γ hγ) (hCon γ hγ)
      · intro βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl
        have haPos : 0 < Rg.a_ccd := Rg.a_ccd_pos hDbox hL
        have hbH0 :
            (if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0 else (5 / 32) * Rg.a_ccd) ≤ 1 / H0 := by
          split; exact Rat.le_refl; grind
        have hba : (if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0 else (5 / 32) * Rg.a_ccd) ≤
            (5 / 32) * Rg.a_ccd := by
          split; assumption; exact Rat.le_refl
        have hStep := (leaf_ccd_cycle_rho0_step Pl0 Rg (decodeAssign P.p assignBs) hMap hAcc
          hβ0B hstar hBox (fun pre st suf hsp => (hErr pre st suf hsp).1) hDbox hL).2
        rw [← hCyc] at hStep
        exact reciprocal_trapping_step haPos hepsP hbH0 hba hEw hEfl hStep
          (hPrevBox βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl)
      · intro K μK L_max βstar hK1 hcard hrsc hLnn hL hstar hmin
        have hStep := (leaf_ccd_cycle_rsc_step Pl0 Rg (decodeAssign P.p assignBs) hLeaf hK1
          hcard hrsc hLnn hL hMap hAcc hβ0B hstar hBox
          (fun pre st suf hsp => (hErr pre st suf hsp).1)).2
        rw [← hCyc] at hStep
        exact leaf_ccd_rsc_geom_step hrsc.1
          (hPrevRsc K μK L_max βstar hK1 hcard hrsc hLnn hL hstar hmin) hStep

private theorem rat_one_sub_div_one_add_pos {c : Rat} (hc : 0 ≤ c) : 0 < 1 - c / (1 + c) := by
  have h1c : 0 < 1 + c := by grind
  have heq : 1 - c / (1 + c) = 1 / (1 + c) := by grind
  rw [heq]; exact rat_div_pos (by decide) h1c

private theorem lccd_sweepInv_init {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {betaCur : List (BitVec 64)}
    (hZero : ∀ q : Fin P.p, betaCur.getD q.val 0#64 = 0#64) :
    LccdSweepInv P lam0 assignBs betaCur 0 := by
  intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
  have hVec0 : (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64)) = fun _ => 0 :=
    funext fun q => by rw [hZero q, f64ValRat_zero]
  have hBox0 : B_a.BoxFeas (fun _ => 0) := fun q => by
    have hlo0 : loVal q ≤ 0 := by have h := (hl0.2.2.2 q).1; rw [hlo q] at h; exact h
    have hhi0 : 0 ≤ hiVal q := by have h := (hl0.2.2.2 q).2.1; rw [hhi q] at h; exact h
    dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb, UnifiedProb.toBwenProblem]
    split; exact ⟨Rat.le_refl, Rat.le_refl⟩; exact ⟨hlo0, hhi0⟩
  refine ⟨fun q => by rw [hZero q]; exact f64IsFinite_zero, hVec0 ▸ hBox0, ?_, ?_, ?_⟩
  · intro hρPos _ γ hγ
    rw [hVec0, ratPow_zero, Rat.one_mul]
    have h0Le := l0Leaf_init_subopt_le Pl0 Rg (decodeAssign P.p assignBs) hγ
    have hENN := l0LeafECyc_nonneg Rg hρPos
    have h1qPos : 0 < 1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L := by
      unfold bwenCycleFactorQ bwenCycleRatioC
      exact rat_one_sub_div_one_add_pos (rat_div_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (ratSq_nonneg Rg.L))
        (rat_mul_pos hρPos hρPos))
    have hdivNN := rat_div_nonneg hENN h1qPos
    exact Rat.le_trans h0Le (by grind : l0LeafH0 Rg ≤ l0LeafH0 Rg + _)
  · intro βstar H0 eps hstar _ _ _ _ hepsP hH0Le _ _
    rw [hVec0]
    have hh0 := Rat.le_trans (l0Leaf_init_subopt_le Pl0 Rg (decodeAssign P.p assignBs) hstar) hH0Le
    by_cases hle : B_a.obj (fun _ => 0) - B_a.obj βstar ≤ eps
    · exact Or.inl hle
    · right
      have hgt : eps < B_a.obj (fun _ => 0) - B_a.obj βstar := by grind
      have hinv := rat_one_div_le_one_div (by grind) hh0
      refine ⟨hgt, hh0, ?_⟩; change 1 / H0 + _ * (0 : Rat) ≤ _; grind
  · intro K μK L_max βstar _ _ hrsc _ _ hstar _
    rw [hVec0, ratPow_zero, Rat.one_mul]
    have h0Le := l0Leaf_init_subopt_le Pl0 Rg (decodeAssign P.p assignBs) hstar
    have hq1 := (rscCycleFactorQ_bounds (K := K) (μK := μK) (L_max := L_max) hrsc.1).2
    have h1qPos : 0 < 1 - rscCycleFactorQ K μK L_max := by grind
    have hdivNN := rat_div_nonneg
      (l0LeafECycRsc_nonneg Rg (K := K) (μK := μK) (L_max := L_max) hrsc.1) h1qPos
    exact Rat.le_trans h0Le (by grind : l0LeafH0 Rg ≤ l0LeafH0 Rg + _)

public theorem bwen_l0_vsolv_leaf_ccd_wp (Γ : Env)
    (hRefr : Γ.Has "bwen_l0_vsolv_refresh_res" bwenL0VsolvRefreshResSpec) :
    ∀ xs m Q X, bwenL0VsolvLeafCcdSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_leaf_ccd_body xs m Q X := by
  rintro ⟨probPtr, assignPtr, betaPtr, thetaPtr, rPtr, maxIters, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, betaWs, thetaWs, rWs, assignBs, R, hm, hVal, hL0Val,
      hassLen, _hassLt, hbLen, htLen, hrLen, hQ⟩
  unfold Func.wp bwen_l0_vsolv_leaf_ccd_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  obtain ⟨Rrest, hMemEq⟩ := lccd_mem_equiv probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs R
  have hmExp := (hMemEq betaWs thetaWs rWs mem).mp hm
  clear hm
  have hmU := hmExp; unfold LccdExpMem at hmU
  fsteps_straight
  refine wp_ld_i64 probPtr _ 0 (fperm% hmU) (bv64_addr_zero probPtr)
    (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 0 (by decide)) ?_; fsteps_straight
  refine wp_ld_i64 probPtr _ 1 (fperm% hmU) rfl
    (list13_lt _ _ _ _ _ _ _ _ _ _ _ _ _ 1 (by decide)) ?_; fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) m0 => ∃ betaCur : List (BitVec 64),
      j.toNat ≤ P.p ∧ betaCur.length = P.p ∧
      (∀ k : Fin P.p, k.val < j.toNat → betaCur.getD k.val 0#64 = 0#64) ∧
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur
        thetaWs rWs Rrest m0)
    (fun (j, ()) _ => P.p - j.toNat)
    (fun Jz hJz => ?_) (fun Jz (j, ()) m0 hinvZ ihZ => ?_)
  · fsteps_straight
    exact hJz (0#64, ()) mem ⟨betaWs, Nat.zero_le _, hbLen, fun _ h => by simp at h, hmExp⟩
  · rcases hinvZ with ⟨betaCur, hjLe, hbCurL, hZero, hm0⟩
    have hm0U := hm0; unfold LccdExpMem at hm0U
    fsteps_straight; fguard => hjLtBv hjGeBv
    · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
      have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpMax; omega)
      fsteps_straight
      refine wp_st_f64 betaPtr betaCur j.toNat (fperm% hm0U) (bv64_addr_idx betaPtr j) (by omega)
        fun m0' hm0' => ?_; fsteps_straight
      refine ihZ (j + 1, ()) m0' (by dsimp only; rw [hj1]; omega)
        ⟨betaCur.set j.toNat 0#64, by rw [hj1]; omega, by simp [hbCurL], fun k hk => ?_,
          by unfold LccdExpMem; exact fperm% hm0'⟩
      rw [hj1] at hk
      by_cases hkj : k.val = j.toNat
      · rw [hkj, getD_set_self _ _ _ _ (by omega)]
      · rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hZero k (by omega)
    · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
      have hInitSw := lccd_sweepInv_init (P := P) (lam0 := lam0) (assignBs := assignBs)
        (fun q => hZero q (by omega))
      refine wp_loop_inv (ts := [i64, i64])
        (fun (_, sw, ()) mS => ∃ betaS rS : List (BitVec 64),
          sw.toNat ≤ maxIters.toNat ∧ betaS.length = P.p ∧ rS.length = P.n ∧
          (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
            array64 betaPtr betaS ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rS ⋆ R) mS ∧
          LccdSweepInv P lam0 assignBs betaS sw.toNat)
        (fun (_, sw, ()) _ => maxIters.toNat - sw.toNat)
        (fun Jsw hJsw => ?_) (fun Jsw (_, sw, ()) mS hinvS ihS => ?_)
      · fsteps_straight
        exact hJsw (j, 0#64, ()) m0 ⟨betaCur, rWs, Nat.zero_le _, hbCurL, hrLen,
          (hMemEq _ _ _ m0).mpr hm0, hInitSw⟩
      · rcases hinvS with ⟨betaS, rS, hswLe, hbSL, hrSL, hmS, hSwInv⟩
        fsteps_straight; fguard => hswLt hswGe
        · have hsw1 : (sw + 1#64).toNat = sw.toNat + 1 :=
            bv64_add1_toNat sw (by have := maxIters.isLt; omega)
          exact lccd_sweep_body_wp hRefr rfl rfl hVal hL0Val hassLen hbSL hrSL hSwInv hmS
            (fun jOut betaN rN mN hbN hrN hmN hInvN =>
              ihS (jOut, sw + 1#64, ()) mN (by dsimp only; rw [hsw1]; omega)
                ⟨betaN, rN, by rw [hsw1]; omega, hbN, hrN, hmN, hsw1 ▸ hInvN⟩)
        · have hswEq : sw.toNat = maxIters.toNat := Nat.le_antisymm hswLe hswGe
          refine head_wp_call (vs := (probPtr, betaPtr, thetaPtr, ())) rfl
            (hRefr (probPtr, betaPtr, thetaPtr, ()) mS _ X
              ⟨ps, pb, P, betaS, thetaWs, array (t := i8) assignPtr assignBs ⋆ array64 rPtr rS ⋆ R,
                fperm% hmS, hVal, hpMax, hbSL, htLen, fun thetaF mF htFL hmF hThetaOk => ?_⟩)
          fsteps_straight
          apply hQ betaS thetaF rS mF hbSL htFL hrSL (fperm% hmF)
          intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
          have ⟨hβF, hβB, hSubRho, hSubBox, hSubRsc⟩ :=
            hSwInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
          have hβBoxP : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
              (fun q => f64ValRat (betaS.getD q.val 0#64)) := fun q => by
            have hlo0 : loVal q ≤ 0 := by have h := (hl0.2.2.2 q).1; rw [hlo q] at h; exact h
            have hhi0 : 0 ≤ hiVal q := by have h := (hl0.2.2.2 q).2.1; rw [hhi q] at h; exact h
            have hq := hβB q
            dsimp only [leafBwenProb, toL0BwenProb, UnifiedProb.toBwenProblem] at hq ⊢
            by_cases h0 : decodeAssign P.p assignBs q = .fixed0
            · simp only [h0, ↓reduceIte] at hq; grind
            · simp only [h0, ↓reduceIte] at hq; exact hq
          rw [hswEq] at hSubRho hSubBox hSubRsc
          refine ⟨hβF, hβB, hSubRho, ?_, hSubRsc, hThetaOk loVal hiVal hlo hhi hcurv Rg hβF hβBoxP⟩
          intro βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl hK
          have haPos : 0 < Rg.a_ccd := Rg.a_ccd_pos hDbox hL
          have hbPos :
              0 < (if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0 else (5 / 32) * Rg.a_ccd) := by
            split
            · exact rat_div_pos (by decide) hH0p
            · exact rat_mul_pos (by grind) haPos
          exact reciprocal_trapping_exit_le hepsP hbPos
            (hSubBox βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl)
            (bwenCodeIterBoundRho0_fuel Rg hK)

#assert_std3 bwen_l0_vsolv_leaf_ccd_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdWp
