/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SafeguardedStart
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.VerifiedSolveCore`: Code-Level Convergence WP Proofs (`<= std3`)

Verifies the core monotone solver of `bwen_verified_solver.h` (re-exporting
`bwen_vsolv_safeguarded_start_wp` from `SafeguardedStart`):
1. `bwen_vsolv_solve_core_wp`: code-level Tier-1 convergence directly on `Func.wp` for BOTH
   strongly-convex (`ρMin > 0` geometric-with-floor) AND non-strongly-convex (`ρ = 0` reciprocal
   `O(1/K)` trapping) regimes, plus certified a posteriori Fenchel duality on `return true`.
2. `bwen_vsolv_solve_core_tier2_dgn_wp`: bonus Tier-2 Devolder–Glineur–Nesterov `(δ, L)`-oracle
   telescoping `O(L R² / (2 K)) + δ` convergence bridge directly on `Func.wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 4. Parameterized Core Solver WP Proof (`bwen_vsolv_solve_core_wp_gen`) -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_idx1 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (i8.bytes * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Ty.bytes, Ty.size])

private theorem wp_full_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i))
    (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (fperm% (fullMem_view.mp hm)), hk⟩

private theorem wp_full_ld_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i))
    (hi : i < 21)
    (hv : ([st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
      st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
      st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] :
        List (BitVec 64))[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (fperm% (fullMem_view.mp hm)), hk⟩

private theorem wp_full_ld_cfg_tol {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr)
    (hk : wp Γ Q X (k cfg.tol) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨cfg.tol, ha ▸ loadVal_cell64 (fperm% (fullMem_view.mp hm)), hk⟩

private theorem wp_full_ld_cfg_maxIters {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr + 8#64)
    (hk : wp Γ Q X (k cfg.maxIters) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨cfg.maxIters, ha ▸ loadVal_cell64 (fperm% (fullMem_view.mp hm)), hk⟩

private theorem wp_full_ld_cfg_checkFreq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr + 20#64)
    (hk : wp Γ Q X (k cfg.checkFreq) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨cfg.checkFreq, ha ▸ loadVal_cell (t := i32) (by decide) (fperm% (fullMem_view.mp hm)), hk⟩

private theorem wp_full_ld_cfg_warmStart {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr + 24#64)
    (hk : wp Γ Q X (k cfg.warmStart) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨cfg.warmStart, ha ▸ loadVal_cell (t := i32) (by decide) (fperm% (fullMem_view.mp hm)), hk⟩

private theorem wp_full_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = ps.pLo + j * 8#64)
    (hj : j.toNat < pb.loWs.length) (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLo j)) ▸ loadVal_array64 hj (fperm% (fullMem_view.mp hm)), hk⟩

private theorem wp_full_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = ps.pHi + j * 8#64)
    (hj : j.toNat < pb.hiWs.length) (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pHi j)) ▸ loadVal_array64 hj (fperm% (fullMem_view.mp hm)), hk⟩

private theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h

private theorem wp_full_st_errCode {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = stPtr + 64#64)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr
      { st with cert := { st.cert with errCode := v.val } } sb R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let xs : List (BitVec 64) :=
    [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
     st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
     st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]
  let ⟨hok, hst⟩ :=
    store_array64 (a := stPtr) (xs := xs) (i := 8) v.val (list_lt 21 rfl (by decide))
      (fperm% (fullMem_view.mp hm))
  ⟨ha ▸ hok, hk _ (fullMem_view.mpr (by
    dsimp only [xs, List.set] at hst ⊢; exact fperm% (ha ▸ hst)))⟩

private theorem wp_full_st_iters {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = stPtr + 160#64)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr
      { st with iters := v.val } sb R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let xs : List (BitVec 64) :=
    [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
     st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
     st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]
  let ⟨hok, hst⟩ :=
    store_array64 (a := stPtr) (xs := xs) (i := 20) v.val (list_lt 21 rfl (by decide))
      (fperm% (fullMem_view.mp hm))
  ⟨ha ▸ hok, hk _ (fullMem_view.mpr (by
    dsimp only [xs, List.set] at hst ⊢; exact fperm% (ha ▸ hst)))⟩

private theorem wp_full_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = st.pBeta + j * 8#64)
    (hj : j.toNat < sb.betaWs.length)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr st
      { sb with betaWs := sb.betaWs.set j.toNat v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pBeta j)
  let ⟨hok, hst⟩ := store_array64_f64 v.val hj (fperm% (fullMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (fullMem_view.mpr (fperm% (haddr ▸ hst)))⟩

private theorem wp_full_st_screen {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = st.pScreen + j)
    (hj : j.toNat < sb.scrBs.length)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr st
      { sb with scrBs := sb.scrBs.set j.toNat v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx1 st.pScreen j)
  let ⟨hok, hst⟩ := store_array (t := i8) v.val (by decide) hj (fperm% (fullMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (fullMem_view.mpr (fperm% (haddr ▸ hst)))⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => nomatch hc.symm.trans h⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem lt_pow64_sub1_of_lt_dim {j p : Nat} (hj : j < p) (hp : p ≤ bwenMaxDim) :
    j + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans hj hp) (by decide)

private theorem eq_of_le_of_not_ult {j p : BitVec 64} {P_p : Nat}
    (hPp : p.toNat = P_p) (hjLe : j.toNat ≤ P_p)
    (hF : decide (j.toNat < p.toNat) = false) : j.toNat = P_p :=
  Nat.le_antisymm hjLe (Nat.not_lt.mp (hPp ▸ (decide_eq_false_iff_not.mp hF)))

private def ColNorm2AllOk (P : UnifiedProb) (cn2Ws : List (BitVec 64)) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
    (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
    ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) cn2Ws

private def StartInfo (P : UnifiedProb) (cfg : BwenVsolvCfgStruct)
    (betaWs0 : List (BitVec 64)) : Prop :=
  betaWs0.length = P.p ∧
  Tier1StartOk P betaWs0 ∧
  (cfg.warmStart = 0#32 →
    (fun j : Fin P.p => f64ValRat (betaWs0.getD j.val 0#64)) = unifiedZeroClamp P)

private def CertifiedExitOk (P : UnifiedProb) (cfg : BwenVsolvCfgStruct)
    (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) : Prop :=
  st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
  ((cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs) ∧
  (f64IsFinite st'.cert.rad_hi = true →
    0 ≤ f64ValRat st'.cert.rad_hi ∧
    2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
  (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
  (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
   ∃ C : Fin P.effNg → Rat,
     f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
     ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
  UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi ∧
  sb'.scrBs = List.replicate P.p 0#8

/-- Parameterized contract for `bwen_vsolv_monotone_block_cycle` specialized to a fixed `P` and
step relation `CycleRel cn2Ws betaWs betaWs'`. -/
@[expose] public def bwenVsolvMonotoneBlockCycleSpecFor (P : UnifiedProb)
    (CycleRel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64] [f64] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        CycleRel sb.cn2Ws sb.betaWs sb'.betaWs →
        Q (md, ()) m'

private theorem validatedProb_unique {ps : BwenProbStruct} {pb : ProbBufs} {P P' : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hVal' : ValidatedProb ps pb P') : P' = P := by
  have hn : P'.n = P.n := hVal'.1.symm.trans hVal.1
  have hp : P'.p = P.p := hVal'.2.1.symm.trans hVal.2.1
  have hng : P'.ng = P.ng := hVal'.2.2.1.symm.trans hVal.2.2.1
  refine unifiedProb_eq_of_fields hn hp hng ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨i.val, hn ▸ i.isLt⟩ ⟨j.val, hp ▸ j.isLt⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
    exact congrArg (fun idx => f64ValRat (pb.xWs.getD idx 0#64))
      (congrArg (fun x => j.val * x + i.val) hn)
  · intro i
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, hn ▸ i.isLt⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
  · intro j
    have h1 := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
    have h2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.val, hp ▸ j.isLt⟩
    dsimp only at h1 h2
    exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.2.1.symm.trans h2.2.2.2.1,
      h1.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.1,
      Option.some.inj (h1.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.1),
      Option.some.inj (h1.2.2.2.2.2.2.2.symm.trans h2.2.2.2.2.2.2.2)⟩
  · intro k
    by_cases h0 : P.ng = 0
    · have h0' : P'.ng = 0 := hng.trans h0
      have hkLt : k.val < 2 := by
        have := k.isLt; simp only [h0', beq_self_eq_true, ↓reduceIte] at this; exact this
      have hk01 : k.val = 0 ∨ k.val = 1 :=
        match k.val, hkLt with
        | 0, _ => Or.inl rfl
        | 1, _ => Or.inr rfl
        | _ + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _))
      rcases hk01 with hk0 | hk1
      · have hke1 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        rw [hke2, hke1, P'.hgPtr0, P.hgPtr0]
      · have hke1 : k = ⟨if P'.ng == 0 then 1 else P'.ng, Nat.lt_succ_self _⟩ :=
          Fin.ext (by simp [h0', hk1])
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
            ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ :=
          Fin.ext (by simp [h0, hk1])
        rw [hke2, hke1, P'.hgPtrLast, P.hgPtrLast, hp]
    · have hpos : P.ng > 0 := Nat.pos_of_ne_zero h0
      have hpos' : P'.ng > 0 := hng.symm ▸ hpos
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos').1 k
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos).1
        ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩
      exact h1.symm.trans h2
  · intro g
    by_cases h0 : P.ng = 0
    · have h0' : P'.ng = 0 := hng.trans h0
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0').2.2 g
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0).2.2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have hpos : P.ng > 0 := Nat.pos_of_ne_zero h0
      have hpos' : P'.ng > 0 := hng.symm ▸ hpos
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos').2 g
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos).2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩
      exact ⟨Option.some.inj (h1.1.symm.trans h2.1), h1.2.2.symm.trans h2.2.2⟩

private def RawProbLens (ps : BwenProbStruct) (pb : ProbBufs) : Prop :=
  ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat)

private theorem rawProbLens_of_validated {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) : RawProbLens ps pb := by
  intro _ _
  have hPn := hVal.1; have hPp := hVal.2.1; have hPng := hVal.2.2.1
  exact ⟨hPn ▸ hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.1,
    hPn ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hgt _ => hPng ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hPng ▸ hgt)⟩

private theorem mk_validate_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hpNe : probPtr ≠ 0#64) (hLens : RawProbLens ps pb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ ok : Bool, (ok = true ↔ ∃ P : UnifiedProb, ValidatedProb ps pb P) → Q (ok, ()) m) :
    bwenValidateProbSpec (probPtr, ()) m Q X :=
  ⟨fun h0 => absurd h0 hpNe, fun _ =>
    ⟨ps, pb, BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R,
      sep_cast hm (by unfold FullMem; fperm), hLens, hCont⟩⟩

private theorem mk_preNorm_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → st'.iters = st.iters →
      sb'.betaWs = sb.betaWs → sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs →
      sb'.rWs = sb.rWs → sb'.w2nWs = sb.w2nWs → sb'.betaPrevWs = sb.betaPrevWs →
      sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      ((∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → ok = true) →
      (ok = true → ColNormHiOk P sb'.cnhWs ∧ ColNorm2AllOk P sb'.cn2Ws) →
      Q (ok, ()) m') :
    bwenVsolvPrecomputeNormsSpec (probPtr, stPtr, ()) m Q X := by
  refine ⟨ps, pb, P, st, sb, BwenVsolvCfgMem cfgPtr cfg ⋆ R,
    sep_cast hm (by unfold FullMem; fperm), hVal, hWf,
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit _ _ _ _
        hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hWf' hm' hComp hSound =>
      hCont ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hit
        hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hWf'
        (sep_cast hm' (by unfold FullMem; fperm)) hComp hSound⟩

private theorem mk_safeStart_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → st'.iters = st.iters →
      sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws → sb'.cnhWs = sb.cnhWs →
      sb'.gfrobWs = sb.gfrobWs → sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true →
        st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
        (f64IsFinite st'.cert.rad_hi = true →
          0 ≤ f64ValRat st'.cert.rad_hi ∧
          2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
        (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
        (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
         ∃ C : Fin P.effNg → Rat,
           f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
           ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) →
      (ok = false → Tier1StartOk P sb'.betaWs) →
      Q (ok, ()) m') :
    bwenVsolvSafeguardedStartSpec (probPtr, cfgPtr, stPtr, ()) m Q X :=
  ⟨ps, pb, P, cfg, st, sb, R, hm, hVal, hWf,
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
        hb1 hb2 hb3 hb4 hb5 hb6 hWf' hm' hT hF =>
      hCont ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hit
        hb1 hb2 hb3 hb4 hb5 hb6 hWf' hm' hT hF⟩

private theorem mk_monoBlk_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [f64]} {X : XPost}
    {CycleRel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
      sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
      sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
      sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
      VsolvBufsWf P.n P.p P.ng st sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st sb' R m' →
      CycleRel sb.cn2Ws sb.betaWs sb'.betaWs →
      Q (md, ()) m') :
    bwenVsolvMonotoneBlockCycleSpecFor P CycleRel (probPtr, stPtr, ()) m Q X :=
  ⟨ps, pb, st, sb, BwenVsolvCfgMem cfgPtr cfg ⋆ R,
    sep_cast hm (by unfold FullMem; fperm), hVal, hWf,
    fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hm' hRel =>
      hCont md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf'
        (sep_cast hm' (by unfold FullMem; fperm)) hRel⟩

private c0_subexpr! solveCorePostPreNormSub from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT]

private theorem solve_core_post_prenorm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec)
    {probPtr cfgPtr stPtr maxIters checkEveryW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st st1 : BwenVsolvStateStruct} {sb1 : VsolvBufs}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {CycleRel : UnifiedProb → List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    {GoalPost : UnifiedProb → List (BitVec 64) → Prop}
    {LoopInv : UnifiedProb → List (BitVec 64) → List (BitVec 64) → Nat → List (BitVec 64) → Prop}
    (hMonoBlkP : Γ.Has "bwen_vsolv_monotone_block_cycle"
      (bwenVsolvMonotoneBlockCycleSpecFor P (CycleRel P)))
    (hVal : ValidatedProb ps pb P)
    (htolF : f64IsFinite cfg.tol = true) (htolNN : 0 ≤ f64ValRat cfg.tol)
    (hmaxEffEq : maxIters.toNat = bwenVsolvMaxItersEff cfg)
    (_hmaxEffPos : 0 < bwenVsolvMaxItersEff cfg)
    (hPtrs1 : VsolvPtrsEq st1 st) (hIt1Z : st1.iters = 0#64)
    (hWf1 : VsolvBufsWf P.n P.p P.ng st1 sb1)
    (hm1 : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R m1)
    (hCnh1 : ColNormHiOk P sb1.cnhWs)
    (hCn21 : ColNorm2AllOk P sb1.cn2Ws)
    (hScr1 : sb1.scrBs = List.replicate P.p 0#8)
    (hColdB : cfg.warmStart = 0#32 →
      ∀ j : Fin P.p, sb1.betaWs.getD j.val 0#64 =
        ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (hCert : ∀ (P : UnifiedProb) (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      ValidatedProb ps pb P →
      UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi → GoalPost P betaWs)
    (hInit : ∀ (P : UnifiedProb) (cn2Ws betaWs0 : List (BitVec 64)),
      ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 → LoopInv P cn2Ws betaWs0 0 betaWs0)
    (hStep : ∀ (P : UnifiedProb) (cn2Ws betaWs0 : List (BitVec 64)) (k : Nat)
      (betaWs betaWs' : List (BitVec 64)),
      ValidatedProb ps pb P →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 →
      LoopInv P cn2Ws betaWs0 k betaWs → CycleRel P cn2Ws betaWs betaWs' →
      LoopInv P cn2Ws betaWs0 (k + 1) betaWs')
    (hExit : ∀ (P : UnifiedProb) (cn2Ws betaWs0 betaWs : List (BitVec 64)),
      ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 →
      LoopInv P cn2Ws betaWs0 (bwenVsolvMaxItersEff cfg) betaWs → GoalPost P betaWs)
    (hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOk P cfg st' sb') →
      (cfgPtr ≠ 0#64 → GoalPost P sb'.betaWs) →
      Q (ok, ()) m') :
    wp Γ Q X (solveCorePostPreNormSub probPtr cfgPtr stPtr maxIters checkEveryW) m1 := by
  unfold solveCorePostPreNormSub
  fsteps_straight
  -- Join before `u64 since_chk = 0ULL; while (st->iters < max_iters)`
  refine wp_join0
    (fun mS =>
      ∃ (stS : BwenVsolvStateStruct) (sbS : VsolvBufs),
        VsolvPtrsEq stS st ∧ stS.iters = 0#64 ∧
        sbS.cn2Ws = sb1.cn2Ws ∧ sbS.cnhWs = sb1.cnhWs ∧ sbS.scrBs = List.replicate P.p 0#8 ∧
        VsolvBufsWf P.n P.p P.ng stS sbS ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS R mS ∧
        StartInfo P cfg sbS.betaWs)
    (fun _ mS ⟨stS, sbS, hPtrsS, hItS, hCn2S, hCnhS, hScrS, hWfS, hmS, hStartS⟩ => ?_)
    (fun Jmain hJmain => ?_)
  rotate_left 1
  · -- Entry to `if (cfg->warm_start != 0u) ... else ...`
    fsteps_straight
    refine wp_full_ld_cfg_warmStart hm1 rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun hwsT => ?_) (fun hwsF => ?_)
    · -- `cfg.warmStart ≠ 0#32`: `bwen_vsolv_safeguarded_start`
      have hwsNe : cfg.warmStart ≠ 0#32 := bne_iff_ne.mp hwsT
      fsteps_straight
      refine head_wp_call (vs := (probPtr, cfgPtr, stPtr, ())) rfl
        (hSafeStart _ _ _ X (mk_safeStart_spec hVal hWf1 hm1
          fun okS stS sbS mS hPtrsS hItS hScrS0 hCn2S hCnhS _ _ _ hWfS hmS hT hF => ?_))
      clear hm1
      fsteps_straight
      cases okS
      · refine wp_jnz_f rfl ?_; fsteps_straight
        exact hJmain mS ⟨stS, sbS, vsolvPtrsEq_trans hPtrsS hPtrs1,
          hItS.trans hIt1Z, hCn2S, hCnhS, hScrS0.trans hScr1, hWfS, hmS,
          ⟨hWfS.1, hF rfl, fun h0 => absurd h0 hwsNe⟩⟩
      · refine wp_jnz_t rfl ?_; fsteps_straight
        obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hT rfl
        exact hQP true stS sbS mS (vsolvPtrsEq_trans hPtrsS hPtrs1) hWfS hmS
          (fun _ => ⟨h1, h2, fun _ => hCnhS ▸ hCnh1, h3, h4, h5, hw, hScrS0.trans hScr1⟩)
          (fun _ => hCert P _ _ _ _ hVal hw)
    · -- `cfg.warmStart == 0#32`: cold-start cert check
      have hwsEq : cfg.warmStart = 0#32 := bne_eq_false_iff_eq.mp hwsF
      have hbAll : ∀ k : Fin P.p, sb1.betaWs.getD k.val 0#64 =
          ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
        fun k => hColdB hwsEq k
      have hStartCold : StartInfo P cfg sb1.betaWs :=
        ⟨hWf1.1, tier1StartOk_of_zeroClamp hVal hbAll, fun _ => funext fun k => by
          rw [hbAll k]; exact (ivClamp0_valRat_eq_unifiedZeroClamp hVal k).2⟩
      fsteps_straight
      refine wp_full_ld_st_i64 9 st1.pBeta hm1 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 15 st1.pR hm1 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, ())) rfl
        (hRefr _ _ _ X (mk_refresh_spec hVal hWf1 hm1 fun rWs3 m3 hWf3 hm3 => ?_))
      clear hm1
      let sb3 : VsolvBufs := { sb1 with rWs := rWs3 }
      fsteps_straight
      refine wp_full_ld_st_i64 9 st1.pBeta hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 15 st1.pR hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 10 st1.pTheta hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, st1.pTheta, stPtr, ())) rfl
        (hRescale _ _ _ X (mk_rescale_spec hVal hWf3 hm3
          fun okR thWs4 cert4 m4 hWf4 hm4 => ?_))
      clear hm3
      let st4 : BwenVsolvStateStruct := { st1 with cert := cert4 }
      let sb4 : VsolvBufs := { sb3 with thetaWs := thWs4 }
      fsteps_straight
      cases okR
      · refine wp_jnz_f rfl ?_; fsteps_straight
        exact hJmain m4 ⟨st4, sb4, hPtrs1, hIt1Z, rfl, rfl, hScr1, hWf4, hm4, hStartCold⟩
      · refine wp_jnz_t rfl ?_; fsteps_straight
        refine wp_full_ld_st_i64 9 st1.pBeta hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_full_ld_st_i64 10 st1.pTheta hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_full_ld_cfg_tol hm4 rfl ?_
        fsteps_straight
        refine wp_full_ld_st_i64 16 st1.pWork2n hm4 rfl (by decide) rfl ?_
        fsteps_straight
        refine head_wp_call
          (vs := (probPtr, st1.pBeta, st1.pTheta, cfg.tol, st1.pWork2n, stPtr, ())) rfl
          (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf4 hm4
            fun okC w2n5 cert5 m5 hWf5 hm5 hokC => ?_))
        clear hm4
        let st5 : BwenVsolvStateStruct := { st4 with cert := cert5 }
        let sb5 : VsolvBufs := { sb4 with w2nWs := w2n5 }
        fsteps_straight
        cases okC
        · refine wp_jnz_f rfl ?_; fsteps_straight
          exact hJmain m5 ⟨st5, sb5, hPtrs1, hIt1Z, rfl, rfl, hScr1, hWf5, hm5, hStartCold⟩
        · refine wp_jnz_t rfl ?_; fsteps_straight
          obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC rfl
          exact hQP true st5 sb5 m5 hPtrs1 hWf5 hm5
            (fun _ => ⟨h1, h2, fun _ => hCnh1, h3, h4, h5, hw, hScr1⟩)
            (fun _ => hCert P _ _ _ _ hVal hw)
  -- Main `while (st->iters < max_iters)` loop + post-loop!
  clear hm1
  let betaWs0 := sbS.betaWs
  have hLoop0 : LoopInv P sb1.cn2Ws betaWs0 0 sbS.betaWs :=
    hInit P sb1.cn2Ws betaWs0 hVal htolF htolNN hCn21 hStartS
  refine wp_blocks_get_here _ _ _ ?_
  fsteps_straight
  refine wp_loop_group (ts := [i64])
    (fun n (_, ()) ml =>
      ∃ (stL : BwenVsolvStateStruct) (sbL : VsolvBufs),
        VsolvPtrsEq stL st ∧
        stL.iters.toNat ≤ bwenVsolvMaxItersEff cfg ∧
        n = bwenVsolvMaxItersEff cfg - stL.iters.toNat ∧
        sbL.cn2Ws = sb1.cn2Ws ∧ sbL.cnhWs = sb1.cnhWs ∧
        sbL.scrBs = List.replicate P.p 0#8 ∧
        VsolvBufsWf P.n P.p P.ng stL sbL ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL R ml ∧
        LoopInv P sb1.cn2Ws betaWs0 stL.iters.toNat sbL.betaWs)
    (fun Jw n (sc, ()) ml ihW
      ⟨stL, sbL, hPtrsL, hItLe, hnEq, hCn2L, hCnhL, hScrL, hWfL, hmL, hInvL⟩ => ?_)
    (fun Jw hJw => ?_)
  rotate_left 1
  · -- Entry to `while (st->iters < max_iters)`
    fsteps_straight
    have h0 : stS.iters.toNat = 0 := by rw [hItS]; rfl
    exact hJw (bwenVsolvMaxItersEff cfg) (0#64, ()) mS
      ⟨stS, sbS, hPtrsS, h0.symm ▸ Nat.zero_le _, (h0 ▸ Nat.sub_zero _).symm,
        hCn2S, hCnhS, hScrS, hWfS, hmS, h0.symm ▸ hLoop0⟩
  -- Body of `while (st->iters < max_iters)`
  clear hmS
  fsteps_straight
  refine wp_full_ld_st_i64 20 stL.iters hmL rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · -- `st->iters < max_iters`: execute one monotone block cycle!
    have hItLtMax : stL.iters.toNat < maxIters.toNat := decide_eq_true_iff.mp hLtB
    have hItLt : stL.iters.toNat < bwenVsolvMaxItersEff cfg := hmaxEffEq ▸ hItLtMax
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
      (hMonoBlkP _ _ _ X (mk_monoBlk_spec hVal hWfL hmL
        fun md sbL1 mL1 _ hScr_1 hCn2_1 hCnh_1 _ _ _ _ hWfL1 hmL1 hRel1 => ?_))
    clear hmL
    have hInv1 : LoopInv P sb1.cn2Ws betaWs0 (stL.iters.toNat + 1) sbL1.betaWs :=
      hStep P sb1.cn2Ws betaWs0 stL.iters.toNat sbL.betaWs sbL1.betaWs
        hVal hCn21 hStartS hInvL (hCn2L ▸ hRel1)
    let stL1 : BwenVsolvStateStruct := { stL with iters := stL.iters + 1#64 }
    have hItAdd : stL1.iters.toNat = stL.iters.toNat + 1 :=
      bv64_add1_toNat stL.iters (Nat.lt_of_le_of_lt hItLtMax maxIters.isLt)
    fsteps_straight
    refine wp_full_ld_st_i64 20 stL.iters hmL1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_st_iters hmL1 rfl fun mL1' hmL1' => ?_
    clear hmL1
    have hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1 := hWfL1
    fsteps_straight
    refine wp_join_group (ts := [i64])
      (fun _ mN =>
        ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
          VsolvPtrsEq stN st ∧ stN.iters = stL1.iters ∧
          sbN.betaWs = sbL1.betaWs ∧ sbN.cn2Ws = sb1.cn2Ws ∧
          sbN.cnhWs = sb1.cnhWs ∧ sbN.scrBs = List.replicate P.p 0#8 ∧
          VsolvBufsWf P.n P.p P.ng stN sbN ∧
          FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN R mN)
      (fun _ (scN, ()) mN ⟨stN, sbN, hPtrsN, hItN, hBN, hCn2N, hCnhN, hScrN, hWfN, hmN⟩ => ?_)
      (fun Jnx hJnx => ?_)
    · -- Jump back to `Jw` with decreased measure!
      clear hmL1'
      fsteps_straight
      refine ihW (bwenVsolvMaxItersEff cfg - stN.iters.toNat) (scN, ()) mN
        (hnEq ▸ hItN ▸ hItAdd ▸ nat_sub_succ_lt hItLt)
        ⟨stN, sbN, hPtrsN, hItN ▸ hItAdd ▸ hItLt, rfl, hCn2N, hCnhN, hScrN, hWfN, hmN,
          hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv1)⟩
    -- Inner join for mid-loop cert check
    refine wp_join0_same_unit (fun _ => ?_) (fun Jck hJck => ?_)
    rotate_left 1
    · -- Condition `since_chk >= check_freq || md <= 1e-15`
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight; exact hJck
      · fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
        · fsteps_straight; exact hJck
        · fsteps_straight
          exact hJnx (sc + 1#64, ()) mL1' ⟨stL1, sbL1, hPtrsL, rfl, rfl,
            hCn2_1.trans hCn2L, hCnh_1.trans hCnhL, hScr_1.trans hScrL, hWfL1', hmL1'⟩
    -- Mid-loop cert check body
    fsteps_straight
    refine wp_full_ld_st_i64 9 stL1.pBeta hmL1' rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 15 stL1.pR hmL1' rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, ())) rfl
      (hRefr _ _ _ X (mk_refresh_spec hVal hWfL1' hmL1' fun rWsC mC hWfC hmC => ?_))
    clear hmL1'
    let sbC1 : VsolvBufs := { sbL1 with rWs := rWsC }
    fsteps_straight
    refine wp_full_ld_st_i64 9 stL1.pBeta hmC rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 15 stL1.pR hmC rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 10 stL1.pTheta hmC rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, stL1.pTheta, stPtr, ())) rfl
      (hRescale _ _ _ X (mk_rescale_spec hVal hWfC hmC
        fun okR thWsC certC mC2 hWfC2 hmC2 => ?_))
    clear hmC
    let stC2 : BwenVsolvStateStruct := { stL1 with cert := certC }
    let sbC2 : VsolvBufs := { sbC1 with thetaWs := thWsC }
    fsteps_straight
    cases okR
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hJnx (0#64, ()) mC2 ⟨stC2, sbC2, hPtrsL, rfl, rfl,
        hCn2_1.trans hCn2L, hCnh_1.trans hCnhL, hScr_1.trans hScrL, hWfC2, hmC2⟩
    · refine wp_jnz_t rfl ?_; fsteps_straight
      refine wp_full_ld_st_i64 9 stL1.pBeta hmC2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 10 stL1.pTheta hmC2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_cfg_tol hmC2 rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 16 stL1.pWork2n hmC2 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call
        (vs := (probPtr, stL1.pBeta, stL1.pTheta, cfg.tol, stL1.pWork2n, stPtr, ())) rfl
        (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfC2 hmC2
          fun okC w2nC certC3 mC3 hWfC3 hmC3 hokC => ?_))
      clear hmC2
      let stC3 : BwenVsolvStateStruct := { stC2 with cert := certC3 }
      let sbC3 : VsolvBufs := { sbC2 with w2nWs := w2nC }
      fsteps_straight
      cases okC
      · refine wp_jnz_f rfl ?_; fsteps_straight
        exact hJnx (0#64, ()) mC3 ⟨stC3, sbC3, hPtrsL, rfl, rfl,
          hCn2_1.trans hCn2L, hCnh_1.trans hCnhL, hScr_1.trans hScrL, hWfC3, hmC3⟩
      · refine wp_jnz_t rfl ?_; fsteps_straight
        obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC rfl
        exact hQP true stC3 sbC3 mC3 hPtrsL hWfC3 hmC3
          (fun _ => ⟨h1, h2, fun _ => (hCnh_1.trans hCnhL) ▸ hCnh1,
            h3, h4, h5, hw, hScr_1.trans hScrL⟩)
          (fun _ => hCert P _ _ _ _ hVal hw)
  · -- Loop exit (`¬(st->iters < max_iters)`)!
    have hItEq : stL.iters.toNat = bwenVsolvMaxItersEff cfg :=
      eq_of_le_of_not_ult hmaxEffEq hItLe hGeB
    have hGoal : GoalPost P sbL.betaWs :=
      hExit P sb1.cn2Ws betaWs0 sbL.betaWs hVal htolF htolNN hCn21 hStartS (hItEq ▸ hInvL)
    fsteps_straight
    refine wp_full_ld_st_i64 9 stL.pBeta hmL rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 15 stL.pR hmL rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, ())) rfl
      (hRefr _ _ _ X (mk_refresh_spec hVal hWfL hmL fun rWsF mF1 hWfF1 hmF1 => ?_))
    clear hmL
    let sbF1 : VsolvBufs := { sbL with rWs := rWsF }
    fsteps_straight
    refine wp_full_ld_st_i64 9 stL.pBeta hmF1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 15 stL.pR hmF1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 10 stL.pTheta hmF1 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, stL.pTheta, stPtr, ())) rfl
      (hRescale _ _ _ X (mk_rescale_spec hVal hWfF1 hmF1
        fun okR thWsF certF mF2 hWfF2 hmF2 => ?_))
    clear hmF1
    let stF2 : BwenVsolvStateStruct := { stL with cert := certF }
    let sbF2 : VsolvBufs := { sbF1 with thetaWs := thWsF }
    fsteps_straight
    cases okR
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hQP false stF2 sbF2 mF2 hPtrsL hWfF2 hmF2 (fun h => nomatch h) (fun _ => hGoal)
    · refine wp_jnz_t rfl ?_; fsteps_straight
      refine wp_full_ld_st_i64 9 stL.pBeta hmF2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 10 stL.pTheta hmF2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_cfg_tol hmF2 rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 16 stL.pWork2n hmF2 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call
        (vs := (probPtr, stL.pBeta, stL.pTheta, cfg.tol, stL.pWork2n, stPtr, ())) rfl
        (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfF2 hmF2
          fun okC w2nF certF3 mF3 hWfF3 hmF3 hokC => ?_))
      clear hmF2
      let stF3 : BwenVsolvStateStruct := { stF2 with cert := certF3 }
      let sbF3 : VsolvBufs := { sbF2 with w2nWs := w2nF }
      fsteps_straight
      refine hQP okC stF3 sbF3 mF3 hPtrsL hWfF3 hmF3 (fun hT => ?_) (fun _ => hGoal)
      obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC hT
      exact ⟨h1, h2, fun _ => hCnhL ▸ hCnh1, h3, h4, h5, hw, hScrL⟩

private theorem bwen_vsolv_solve_core_wp_gen (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec)
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {mem : Mem 64} {Q : Post [.bool]} {X : XPost}
    {CycleRel : UnifiedProb → List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    {GoalPost : UnifiedProb → List (BitVec 64) → Prop}
    {LoopInv : UnifiedProb → List (BitVec 64) → List (BitVec 64) → Nat → List (BitVec 64) → Prop}
    (hMonoBlk : ∀ P : UnifiedProb, ValidatedProb ps pb P →
      Γ.Has "bwen_vsolv_monotone_block_cycle"
        (bwenVsolvMonotoneBlockCycleSpecFor P (CycleRel P)))
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R mem)
    (hpNe : probPtr ≠ 0#64) (hsNe : stPtr ≠ 0#64)
    (hLens : RawProbLens ps pb)
    (hWf : VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st sb)
    (hBadTol : ∀ P : UnifiedProb, ValidatedProb ps pb P →
      (f64IsFinite cfg.tol = false ∨ ¬(0 ≤ f64ValRat cfg.tol)) → GoalPost P sb.betaWs)
    (hPreFail : ∀ P : UnifiedProb, ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      (¬∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
      ∀ betaWs', GoalPost P betaWs')
    (hCert : ∀ (P : UnifiedProb) (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      ValidatedProb ps pb P →
      UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi → GoalPost P betaWs)
    (hInit : ∀ (P : UnifiedProb) (cn2Ws betaWs0 : List (BitVec 64)),
      ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 → LoopInv P cn2Ws betaWs0 0 betaWs0)
    (hStep : ∀ (P : UnifiedProb) (cn2Ws betaWs0 : List (BitVec 64)) (k : Nat)
      (betaWs betaWs' : List (BitVec 64)),
      ValidatedProb ps pb P →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 →
      LoopInv P cn2Ws betaWs0 k betaWs → CycleRel P cn2Ws betaWs betaWs' →
      LoopInv P cn2Ws betaWs0 (k + 1) betaWs')
    (hExit : ∀ (P : UnifiedProb) (cn2Ws betaWs0 betaWs : List (BitVec 64)),
      ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 →
      LoopInv P cn2Ws betaWs0 (bwenVsolvMaxItersEff cfg) betaWs → GoalPost P betaWs)
    (hQ : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st →
      VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → ∃ P : UnifiedProb, ValidatedProb ps pb P ∧ CertifiedExitOk P cfg st' sb') →
      (cfgPtr ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb ps pb P → GoalPost P sb'.betaWs) →
      Q (ok, ()) m') :
    Func.wp Γ bwen_vsolv_solve_core_body (probPtr, cfgPtr, stPtr, ()) mem Q X := by
  unfold Func.wp bwen_vsolv_solve_core_body
  -- Outer join 1: `if (!bwen_validate_prob(prob) || cfg == NULL || st == NULL)` error block
  refine wp_join0_same (cfgPtr = 0#64 ∨ ∀ P : UnifiedProb, ¬ValidatedProb ps pb P)
    (fun _ hbad1 => ?_) (fun Jbad1 hJbad1 => ?_)
  · -- Error block 1: sets `st->cert.err_code = 1`, returns `false`
    let stErr : BwenVsolvStateStruct :=
      { st with cert := { st.cert with errCode := bwenErrBadProb } }
    refine wp_blocks_get_here _ _ _ ?_
    refine wp_join0
      (fun mErr => FullMem probPtr ps pb cfgPtr cfg stPtr stErr sb R mErr)
      (fun _ mErr hmErr => ?_) (fun Jret1 hJret1 => ?_)
    · fsteps_straight
      refine hQ false stErr sb mErr (vsolvPtrsEq_refl st) hWf hmErr
        (fun h => nomatch h) fun hne P hV => ?_
      rcases hbad1 with h0 | hno
      · exact absurd h0 hne
      · exact absurd hV (hno P)
    · fsteps_straight
      refine wp_jnz_t (bne_iff_ne.mpr hsNe) ?_
      fsteps_straight
      refine wp_full_st_errCode hm rfl fun mErr hmErr => ?_
      fsteps_straight
      exact hJret1 mErr hmErr
  -- Entry of join 1: call `bwen_validate_prob(prob)`
  fsteps_straight
  refine head_wp_call (vs := (probPtr, ())) rfl
    (hValidate _ _ _ X (mk_validate_spec hpNe hLens hm fun okV hokV => ?_))
  fsteps_straight
  cases okV
  · refine wp_jnz_f rfl ?_; fsteps_straight
    exact hJbad1 (Or.inr fun P hV => by have h := hokV.mpr ⟨P, hV⟩; cases h)
  refine wp_jnz_t rfl ?_
  obtain ⟨P, hVal⟩ := hokV.mp rfl
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWfP : VsolvBufsWf P.n P.p P.ng st sb := hPn ▸ hPp ▸ hPng ▸ hWf
  have hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOk P cfg st' sb') →
      (cfgPtr ≠ 0#64 → GoalPost P sb'.betaWs) → Q (ok, ()) m' :=
    fun ok st' sb' m' hpt hwf' hm' hok hgp =>
      hQ ok st' sb' m' hpt (hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hwf') hm'
        (fun hT => ⟨P, hVal, hok hT⟩)
        (fun hne P' hVal' => (validatedProb_unique hVal hVal') ▸ hgp hne)
  fsteps_straight
  refine wp_jnz_split (fun hcfgEq => ?_) (fun hcfgNeB => ?_)
  · fsteps_straight; exact hJbad1 (Or.inl (beq_iff_eq.mp hcfgEq))
  · have hcfgNe : cfgPtr ≠ 0#64 := beq_eq_false_iff_ne.mp hcfgNeB
    fsteps_straight
    refine wp_jnz_f (beq_eq_false_iff_ne.mpr hsNe) ?_
    -- Join 2: `if (!iv_is_finite(cfg->tol) || !(cfg->tol >= 0.0))` error block
    refine wp_join0_same (f64IsFinite cfg.tol = false ∨ ¬(0 ≤ f64ValRat cfg.tol))
      (fun _ hbad => ?_) (fun Jbad2 hJbad2 => ?_)
    · -- Error block 2: sets `st->cert.err_code = BWEN_ERR_BAD_PROB`, returns `false`
      let stErr : BwenVsolvStateStruct :=
        { st with cert := { st.cert with errCode := bwenErrBadProb } }
      fsteps_straight
      refine wp_full_st_errCode hm rfl fun mErr hmErr => ?_
      fsteps_straight
      exact hQP false stErr sb mErr (vsolvPtrsEq_refl st) hWfP hmErr
        (fun h => nomatch h) (fun _ => hBadTol P hVal hbad)
    fsteps_straight
    refine wp_full_ld_cfg_tol hm rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun hFinT => ?_) (fun hFinF => ?_)
    · have htolF : f64IsFinite cfg.tol = true :=
        (f64IsFinite_iff_expMask cfg.tol).mpr (bne_iff_ne.mp hFinT)
      fsteps_straight
      refine wp_full_ld_cfg_tol hm rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun hGeT => ?_) (fun hGeF => ?_)
      · have htolNN : 0 ≤ f64ValRat cfg.tol := (fcmpLeaf_ge_zero_iff htolF).mp hGeT
        fsteps_straight
        refine wp_full_ld_prob 1 ps.p hm rfl (by decide) rfl ?_
        fsteps_straight
        -- Ternary 1: `max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters`
        refine wp_join_same (ts := [i64])
          (fun (maxIters, ()) => maxIters.toNat = bwenVsolvMaxItersEff cfg)
          (fun _ (maxIters, ()) hMaxEq => ?_) (fun Jmi hJmi => ?_)
        rotate_left 1
        · fsteps_straight
          refine wp_full_ld_cfg_maxIters hm rfl ?_
          fsteps_straight
          refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
          · fsteps_straight
            exact hJmi (5000#64, ()) (by simp [bwenVsolvMaxItersEff, beq_iff_eq.mp h0B])
          · fsteps_straight
            refine wp_full_ld_cfg_maxIters hm rfl ?_
            fsteps_straight
            have hne : cfg.maxIters ≠ 0#64 := beq_eq_false_iff_ne.mp hneB
            exact hJmi (cfg.maxIters, ()) (by simp [bwenVsolvMaxItersEff, hne])
        -- Ternary 2: `check_freq = (cfg->check_freq == 0u) ? 10ULL : (u64)cfg->check_freq`
        refine wp_blocks_get_here _ _ _ ?_
        refine wp_join_same_uncond (ts := [i64])
          (fun _ (chkFreq, ()) => ?_) (fun Jcf hJcf => ?_)
        rotate_left 1
        · fsteps_straight
          refine wp_full_ld_cfg_checkFreq hm rfl ?_
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
          · fsteps_straight; exact hJcf _
          · fsteps_straight
            refine wp_full_ld_cfg_checkFreq hm rfl ?_
            fsteps_straight; exact hJcf _
        -- `st->iters = 0ULL; while (j < p) { screen[j] = 0; ... }`
        fsteps_straight
        let st0 : BwenVsolvStateStruct := { st with iters := 0#64 }
        have hWf0 : VsolvBufsWf P.n P.p P.ng st0 sb := hWfP
        refine wp_full_st_iters hm rfl fun m0 hm0 => ?_
        clear hm
        fsteps_straight
        refine wp_loop_inv_mu (ts := [i64])
          (fun (j, ()) ml => j.toNat ≤ P.p ∧
            ∃ (scrBs' : List (BitVec 8)) (betaWs' : List (BitVec 64)),
              scrBs'.length = P.p ∧ betaWs'.length = P.p ∧
              (∀ k : Fin P.p, k.val < j.toNat → scrBs'.getD k.val 0#8 = 0#8) ∧
              (cfg.warmStart = 0#32 →
                ∀ k : Fin P.p, k.val < j.toNat →
                  betaWs'.getD k.val 0#64 =
                    ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
              FullMem probPtr ps pb cfgPtr cfg stPtr st0
                { sb with scrBs := scrBs', betaWs := betaWs' } R ml)
          (fun (j, ()) => P.p - j.toNat)
          (fun Ji hJi => ?_)
          (fun Ji (j, ()) ml
            ⟨hjLe, scrBs', betaWs', hscrL, hbetaL, hscrEq, hbetaEq, hml⟩ ihI => ?_)
        · fsteps_straight
          exact hJi (0#64, ()) m0 ⟨Nat.zero_le _, sb.scrBs, sb.betaWs, hWf0.2.2.1, hWf0.1,
            fun _ h => absurd h (Nat.not_lt_zero _),
            fun _ _ h => absurd h (Nat.not_lt_zero _), hm0⟩
        clear hm0
        fsteps_straight
        refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
        · -- `j < p`: `screen[j] = 0; if (warm_start == 0) beta[j] = ...`
          have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hLtB
          have hjScr : j.toNat < scrBs'.length := hscrL.symm ▸ hjLt
          fsteps_straight
          refine wp_full_ld_st_i64 11 st0.pScreen hml rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_full_st_screen j hml rfl hjScr fun mls hmls => ?_
          clear hml
          fsteps_straight
          refine wp_join0
            (fun mA => ∃ betaWs'' : List (BitVec 64),
              betaWs''.length = P.p ∧
              (cfg.warmStart = 0#32 →
                ∀ k : Fin P.p, k.val < j.toNat + 1 →
                  betaWs''.getD k.val 0#64 =
                    ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
              FullMem probPtr ps pb cfgPtr cfg stPtr st0
                { sb with scrBs := scrBs'.set j.toNat 0#8, betaWs := betaWs'' } R mA)
            (fun _ mA ⟨betaWs'', hbL'', hbEq'', hmA⟩ => ?_)
            (fun Jws hJws => ?_)
          · clear hmls
            fsteps_straight
            have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
              bv64_add1_toNat j (lt_pow64_sub1_of_lt_dim hjLt hPpMax)
            refine ihI (j + 1#64, ()) mA (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
              ⟨by rw [hj1]; exact hjLt, scrBs'.set j.toNat 0#8, betaWs'',
               (List.length_set).trans hscrL, hbL'', fun k hk => ?_,
               fun h0 k hk => hbEq'' h0 k (by rw [hj1] at hk; exact hk), hmA⟩
            rw [hj1] at hk
            by_cases hkj : k.val = j.toNat
            · rw [hkj, getD_set_self scrBs' j.toNat 0#8 0#8 hjScr]
            · rw [getD_set_ne scrBs' j.toNat k.val 0#8 0#8 hkj]
              exact hscrEq k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)
          -- Entry of `if (cfg->warm_start == 0u)`
          fsteps_straight
          refine wp_full_ld_cfg_warmStart hmls rfl ?_
          fsteps_straight
          refine wp_jnz_split (fun hwsT => ?_) (fun hwsF => ?_)
          · -- `cfg.warmStart == 0#32`: `iv_clamp(0.0, lo[j], hi[j])`
            have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
            have hloN := decodeLoBound_not_nan hC.2.2.2.2.2.2.1
            have hhiN := decodeHiBound_not_nan hC.2.2.2.2.2.2.2
            have hjLo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
            have hjHi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
            have hjBeta : j.toNat < betaWs'.length := hbetaL.symm ▸ hjLt
            have hloG : pb.loWs[j.toNat]'hjLo = pb.loWs.getD j.toNat 0#64 :=
              getElem_eq_getD pb.loWs 0#64 hjLo rfl
            have hhiG : pb.hiWs[j.toNat]'hjHi = pb.hiWs.getD j.toNat 0#64 :=
              getElem_eq_getD pb.hiWs 0#64 hjHi rfl
            have hloN' :
                ¬((9218868437227405312#64 : BitVec 64).toNat <
                  (pb.loWs[j.toNat]'hjLo &&& 9223372036854775807#64).toNat) := hloG ▸ hloN
            have hhiN' :
                ¬((9218868437227405312#64 : BitVec 64).toNat <
                  (pb.hiWs[j.toNat]'hjHi &&& 9223372036854775807#64).toNat) := hhiG ▸ hhiN
            fsteps_straight
            refine wp_full_ld_st_i64 9 st0.pBeta hmls rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_full_ld_prob 8 ps.pLo hmls rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_full_ld_lo j hmls rfl hjLo ?_
            fsteps_straight
            refine wp_full_ld_prob 9 ps.pHi hmls rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_full_ld_hi j hmls rfl hjHi ?_
            fsteps_straight
            refine wp_join_same (ts := [f64])
              (fun (v, ()) => v = ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
              (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
            · fsteps_straight
              refine wp_full_st_beta j hmls rfl hjBeta fun mls' hmls' => ?_
              fsteps_straight
              refine hJws mls' ⟨betaWs'.set j.toNat v, (List.length_set).trans hbetaL,
                fun h0 k hk => ?_, hmls'⟩
              by_cases hkj : k.val = j.toNat
              · rw [hkj, getD_set_self betaWs' j.toNat v 0#64 hjBeta, hv]
              · rw [getD_set_ne betaWs' j.toNat k.val v 0#64 hkj]
                exact hbetaEq h0 k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)
            · refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jnan hJnan => ?_)
              fsteps_straight
              refine wp_jnz_f (by decide) ?_
              fsteps_straight
              refine wp_jnz_f (decide_eq_false_iff_not.mpr hloN') ?_
              fsteps_straight
              refine wp_jnz_f (decide_eq_false_iff_not.mpr hhiN') ?_
              fsteps_straight
              refine wp_jnz_split (fun hltT => ?_) (fun hltF => ?_)
              · fsteps_straight; apply hJcl
                have hltT' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = true := hloG ▸ hltT
                dsimp only [ivClamp0]; rw [hltT']; simp only [↓reduceIte]; exact hloG
              · fsteps_straight
                refine wp_jnz_split (fun hgtT => ?_) (fun hgtF => ?_)
                · fsteps_straight; apply hJcl
                  have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false :=
                    hloG ▸ hltF
                  have hgtT' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = true :=
                    hhiG ▸ hgtT
                  dsimp only [ivClamp0]; rw [hltF', hgtT']
                  simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
                · fsteps_straight; apply hJcl
                  have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false :=
                    hloG ▸ hltF
                  have hgtF' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = false :=
                    hhiG ▸ hgtF
                  dsimp only [ivClamp0]; rw [hltF', hgtF']; rfl
          · -- `cfg.warmStart ≠ 0#32`: skip beta init, jump `Jws`
            fsteps_straight
            exact hJws mls
              ⟨betaWs', hbetaL, fun h0 => absurd h0 (beq_eq_false_iff_ne.mp hwsF), hmls⟩
        · -- Exit init loop (`j = p`): `warm_start == 2u` fast exit, then `precompute_norms`
          have hjEq : j.toNat = P.p := eq_of_le_of_not_ult hPp hjLe hGeB
          have hScrRep : scrBs' = List.replicate P.p 0#8 := by
            refine List.ext_getElem (by rw [hscrL, List.length_replicate]) fun idx hi1 _ => ?_
            have hidxLt : idx < P.p := hscrL ▸ hi1
            have h1 := hscrEq ⟨idx, hidxLt⟩ (hjEq.symm ▸ hidxLt)
            rw [getD_eq_getElem scrBs' idx 0#8 hi1] at h1
            rw [List.getElem_replicate]; exact h1
          let sbInit : VsolvBufs := { sb with scrBs := scrBs', betaWs := betaWs' }
          have hWfInit : VsolvBufsWf P.n P.p P.ng st0 sbInit :=
            ⟨hbetaL, hWf0.2.1, hscrL, hWf0.2.2.2⟩
          fsteps_straight
          refine wp_join0
            (fun mP =>
              ∃ (stP : BwenVsolvStateStruct) (sbP : VsolvBufs),
                VsolvPtrsEq stP st ∧ stP.iters = 0#64 ∧
                sbP.betaWs = betaWs' ∧ sbP.scrBs = scrBs' ∧
                VsolvBufsWf P.n P.p P.ng stP sbP ∧
                FullMem probPtr ps pb cfgPtr cfg stPtr stP sbP R mP)
            (fun _ mP ⟨stP, sbP, hPtrsP, hItPZ, hBwsP, hScrP, hWfP2, hmP⟩ => ?_)
            (fun Jpre hJpre => ?_)
          rotate_left 1
          · -- Entry of `if (cfg->warm_start == 2u)`
            fsteps_straight
            refine wp_full_ld_cfg_warmStart hml rfl ?_
            fsteps_straight
            refine wp_jnz_split (fun hws2T => ?_) (fun _ => ?_)
            · have hws2 : cfg.warmStart = 2#32 := beq_iff_eq.mp hws2T
              fsteps_straight
              refine wp_full_ld_st_i64 9 st0.pBeta hml rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_full_ld_st_i64 10 st0.pTheta hml rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_full_ld_cfg_tol hml rfl ?_
              fsteps_straight
              refine wp_full_ld_st_i64 16 st0.pWork2n hml rfl (by decide) rfl ?_
              fsteps_straight
              refine head_wp_call
                (vs := (probPtr, st0.pBeta, st0.pTheta, cfg.tol, st0.pWork2n, stPtr, ())) rfl
                (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfInit hml
                  fun okC w2nC certC mC hWfC hmC hOkC => ?_))
              clear hml
              let stC : BwenVsolvStateStruct := { st0 with cert := certC }
              let sbC : VsolvBufs := { sbInit with w2nWs := w2nC }
              fsteps_straight
              cases okC
              · refine wp_jnz_f rfl ?_; fsteps_straight
                exact hJpre mC ⟨stC, sbC, vsolvPtrsEq_refl st, rfl, rfl, rfl, hWfC, hmC⟩
              · refine wp_jnz_t rfl ?_; fsteps_straight
                obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hOkC rfl
                exact hQP true stC sbC mC (vsolvPtrsEq_refl st) hWfC hmC
                  (fun _ => ⟨h1, h2, fun hne => by
                    rcases hne with hne | hne
                    · exact absurd hws2 hne
                    · exact absurd rfl hne, h3, h4, h5, hw, hScrRep⟩)
                  (fun _ => hCert P _ _ _ _ hVal hw)
            · fsteps_straight
              exact hJpre ml ⟨st0, sbInit, vsolvPtrsEq_refl st, rfl, rfl, rfl, hWfInit, hml⟩
          clear hml
          fsteps_straight
          refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
            (hPreNorm _ _ _ X (mk_preNorm_spec hVal hWfP2 hmP
              fun okPre st1 sb1 m1 hPtrs1' hIt1 hB1 _ hScrPre _ _ _ _ _ hWf1 hm1
                  hCompPre hSoundPre => ?_))
          clear hmP
          have hPtrs1 : VsolvPtrsEq st1 st := vsolvPtrsEq_trans hPtrs1' hPtrsP
          fsteps_straight
          cases okPre
          · -- `!precompute_norms`: set `err_code = 3`, return `false`
            refine wp_jnz_f rfl ?_; fsteps_straight
            let stErr : BwenVsolvStateStruct :=
              { st1 with cert := { st1.cert with errCode := bwenErrPrimalNonfin } }
            have hNotX : ¬∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 :=
              fun hX => by have hT := hCompPre hX; cases hT
            refine wp_full_st_errCode hm1 rfl fun mErr hmErr => ?_
            fsteps_straight
            exact hQP false stErr sb1 mErr hPtrs1 hWf1 hmErr (fun h => nomatch h)
              (fun _ => hPreFail P hVal htolF htolNN hNotX sb1.betaWs)
          -- `precompute_norms` succeeded! Delegate to `solve_core_post_prenorm`.
          obtain ⟨hCnh1, hCn21⟩ := hSoundPre rfl
          have hIt1Z : st1.iters = 0#64 := hIt1.trans hItPZ
          have hCold1 : cfg.warmStart = 0#32 → ∀ k : Fin P.p,
              sb1.betaWs.getD k.val 0#64 =
                ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) := by
            intro h0 k; rw [hB1, hBwsP]; exact hbetaEq h0 k (hjEq.symm ▸ k.isLt)
          refine wp_jnz_t rfl ?_
          fsplit_wp (solve_core_post_prenorm_wp hRescale hCheckVal hRefr hSafeStart
            (hMonoBlk P hVal) hVal htolF htolNN hMaxEq (bwenVsolvMaxItersEff_pos cfg)
            hPtrs1 hIt1Z hWf1 hm1 hCnh1 hCn21 (hScrPre.trans (hScrP.trans hScrRep))
            hCold1 hCert hInit hStep hExit hQP)
      · -- `!(cfg->tol >= 0.0)` -> `Jbad2`
        fsteps_straight
        refine hJbad2 (Or.inr fun hnn => ?_)
        have hge := (fcmpLeaf_ge_zero_iff htolF).mpr hnn
        exact Bool.noConfusion (hge.symm.trans hGeF)
    · -- `!iv_is_finite(cfg->tol)` -> `Jbad2`
      fsteps_straight
      refine hJbad2 (Or.inl ?_)
      by_cases hf : f64IsFinite cfg.tol = true
      · exact absurd (bne_eq_false_iff_eq.mp hFinF) ((f64IsFinite_iff_expMask cfg.tol).mp hf)
      · exact Bool.eq_false_iff.mpr hf

/-! ## 5. Exported Code-Level Convergence Theorems (Tier-1 + Tier-2 DGN) & `#assert_std3` -/

/-- **Crown Jewel Tier-1 Code-Level Convergence Theorem for `bwen_vsolv_solve_core`:**
Directly on C0 `Func.wp Γ bwen_vsolv_solve_core_body`, proves BOTH certified Fenchel duality on
`return true` AND unconditional last-iterate convergence (`ρMin > 0` geometric + `ρ = 0` reciprocal
`O(1/K)` trapping) whenever `cfgPtr ≠ 0#64`! -/
public theorem bwen_vsolv_solve_core_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec) :
    ∀ xs m Q X, bwenVsolvSolveCoreSpec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, cfg, st, sb, R, hm, hpNe, hsNe, hLens, hWf, hQ⟩
  refine bwen_vsolv_solve_core_wp_gen Γ hValidate hRescale hCheckVal hRefr hPreNorm hSafeStart
    (CycleRel := fun P cn2Ws b b' => P.ng = 0 → Tier1CycleProgress P cn2Ws b b')
    (GoalPost := fun P betaWs' => Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) betaWs')
    (LoopInv := fun P _ _ k betaWs => Tier1LoopInv P cfg.tol (bwenVsolvMaxItersEff cfg) k betaWs)
    (fun P _ xs m Q' X' ⟨ps', pb', st', sb', R', hm', hV', hW', hk'⟩ =>
      hMonoBlk xs m Q' X' ⟨ps', pb', P, st', sb', R', hm', hV', hW', hk'⟩)
    hm hpNe hsNe hLens hWf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P _ hbad _ htolF htolNN _
    rcases hbad with hf | hn
    · rw [hf] at htolF; cases htolF
    · exact absurd htolNN hn
  · intro P _ _ _ hNotX _ _ _ _ _ loVal hiVal hlo hhi hcurv Rreg
    exfalso
    exact hNotX fun i j => Rat.le_trans (Rreg.hX i j) Rreg.hNoOverflow.1
  · intro P betaWs Dlo Phi ghi hVal hw hng0 _ _ _ loVal hiVal hlo hhi hcurv _ βstar _
    dsimp only
    intro hstar _ _ _
    exact tier1_obj_sub_le_of_cert_validated hVal hng0 hw loVal hiVal hlo hhi hcurv hstar
  · intro P _ _ _ _ _ _ hStart
    exact tier1LoopInv_zero hStart.2.1
  · intro P cn2Ws _ k betaWs betaWs' _ hCn2 _ hInv hStep
    exact tier1LoopInv_step hCn2 hInv hStep
  · intro P _ _ betaWs _ _ _ _ _ hInv
    exact tier1LoopInv_exit hInv
  · intro ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hWf' hm' hCertOk hConv
    exact hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hWf' hm'
      (fun hT => let ⟨P, hV, c1, c2, c3, c4, c5, c6, c7, _⟩ := hCertOk hT
        ⟨P, hV, c1, c2, c3, c4, c5, c6, c7⟩) hConv

/-- Strengthened `bwen_vsolv_solve_core` contract additionally exposing
`sb'.scrBs = replicate P.p 0`
on certified exit (`ok = true`), enabling end-to-end Gap-Safe `screen[0..p)` soundness across both
screened and unscreened arena paths. -/
@[expose] public def bwenVsolvSolveCoreScreenSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      probPtr ≠ 0#64 ∧ stPtr ≠ 0#64 ∧
      (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
        pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
        pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
        pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
        pb.hiWs.length = ps.p.toNat ∧
        (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
          pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
          pb.gKindWs.length = ps.nGroups.toNat ∧
          pb.gWws.length = ps.nGroups.toNat)) ∧
      VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp →
        VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          ∃ P : UnifiedProb, ValidatedProb ps pb P ∧
            st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
            ((cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs) ∧
            (f64IsFinite st'.cert.rad_hi = true →
              0 ≤ f64ValRat st'.cert.rad_hi ∧
              2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
            (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
            (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
             ∃ C : Fin P.effNg → Rat,
               f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
               ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
            UnifiedCertWitness P sb'.betaWs cfg.tol
              st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi ∧
            sb'.scrBs = List.replicate P.p 0#8) →
        Q (ok, ()) m'

/-- `bwen_vsolv_solve_core` satisfies `bwenVsolvSolveCoreScreenSpec` (`<= std3`), certifying
`sb'.scrBs = List.replicate P.p 0#8` together with all dual-sphere and `ColNormHiOk` invariants. -/
public theorem bwen_vsolv_solve_core_screen_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec) :
    ∀ xs m Q X, bwenVsolvSolveCoreScreenSpec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, cfg, st, sb, R, hm, hpNe, hsNe, hLens, hWf, hQ⟩
  refine bwen_vsolv_solve_core_wp_gen Γ hValidate hRescale hCheckVal hRefr hPreNorm hSafeStart
    (CycleRel := fun _ _ _ _ => True)
    (GoalPost := fun _ _ => True)
    (LoopInv := fun _ _ _ _ _ => True)
    (fun P _ xs m Q' X' ⟨ps', pb', st', sb', R', hm', hV', hW', hk'⟩ =>
      hMonoBlk xs m Q' X' ⟨ps', pb', P, st', sb', R', hm', hV', hW',
        fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf' hm'' _ =>
          hk' md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf' hm'' trivial⟩)
    hm hpNe hsNe hLens hWf
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    fun ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hWf' hm' hCertOk _ =>
      hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hWf' hm' hCertOk

/-- Devolder–Glineur–Nesterov `(δ, L)`-oracle contract for `bwen_vsolv_monotone_block_cycle` on an
arbitrary Tier-2 convex composite objective `F : RVec P.p → Rat`. -/
@[expose] public def bwenVsolvMonotoneBlockCycleDgnSpec
    (P : UnifiedProb) (F : RVec P.p → Rat) (βstar : RVec P.p) (L delta : Rat) :
    Spec [i64, i64] [f64] :=
  bwenVsolvMonotoneBlockCycleSpecFor P (fun _ betaWs betaWs' =>
    Tier2DgnCycleStep F βstar L delta betaWs betaWs')

/-- Unconditional Tier-2 Devolder–Glineur–Nesterov `(δ, L)`-oracle convergence postcondition
achieved by `bwen_vsolv_solve_core` (for both `return true` early certification AND max-iters exit,
covering `ELITIST_L12`, `GROUP_SGL_L2`, and `BWEN` with `ρ = 0`, with zero Hoffman constants!). -/
@[expose] public def Tier2DgnSolveConverges (P : UnifiedProb) (F : RVec P.p → Rat)
    (βstar : RVec P.p) (L delta : Rat) (cfg : BwenVsolvCfgStruct)
    (betaWs' : List (BitVec 64)) : Prop :=
  0 ≤ L →
  f64IsFinite cfg.tol = true →
  0 ≤ f64ValRat cfg.tol →
  (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
  (∀ (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
    UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi →
    F (fun j => f64ValRat (betaWs.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol) →
  let βOut : RVec P.p := fun j => f64ValRat (betaWs'.getD j.val 0#64)
  let K : Nat := bwenVsolvMaxItersEff cfg
  F βOut - F βstar ≤ f64ValRat cfg.tol ∨
    ∃ β0 : RVec P.p,
      F βOut - F βstar ≤ (L * normSq (vecSub β0 βstar)) / (2 * (K : Rat)) + delta ∧
      (cfg.warmStart = 0#32 → β0 = unifiedZeroClamp P) ∧
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
        (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β0)

/-- Cold-start `≤ tol` corollary of `Tier2DgnSolveConverges` (covers unconstrained Elitist/SGL). -/
public theorem Tier2DgnSolveConverges.le_tol_of_cold_start
    {P : UnifiedProb} {F : RVec P.p → Rat} {βstar : RVec P.p} {L delta : Rat}
    {cfg : BwenVsolvCfgStruct} {betaWs' : List (BitVec 64)}
    (hConv : Tier2DgnSolveConverges P F βstar L delta cfg betaWs')
    (hL : 0 ≤ L) (htolF : f64IsFinite cfg.tol = true) (htolNN : 0 ≤ f64ValRat cfg.tol)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200)
    (hFcert : ∀ (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi →
      F (fun j => f64ValRat (betaWs.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol)
    (hcold : cfg.warmStart = 0#32)
    (hK : (L * normSq (vecSub (unifiedZeroClamp P) βstar)) /
        (2 * (bwenVsolvMaxItersEff cfg : Rat)) + delta ≤ f64ValRat cfg.tol) :
    F (fun j => f64ValRat (betaWs'.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol := by
  rcases hConv hL htolF htolNN hX hFcert with hle | ⟨β0, hbd, h0, _⟩
  · exact hle
  · rw [h0 hcold] at hbd; exact Rat.le_trans hbd hK

/-- Finite-box `≤ tol` corollary of `Tier2DgnSolveConverges` (valid for ANY `warm_start` mode). -/
public theorem Tier2DgnSolveConverges.le_tol_of_box
    {P : UnifiedProb} {F : RVec P.p → Rat} {βstar : RVec P.p} {L delta : Rat}
    {cfg : BwenVsolvCfgStruct} {betaWs' : List (BitVec 64)}
    (hConv : Tier2DgnSolveConverges P F βstar L delta cfg betaWs')
    (hL : 0 ≤ L) (htolF : f64IsFinite cfg.tol = true) (htolNN : 0 ≤ f64ValRat cfg.tol)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200)
    (hFcert : ∀ (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi →
      F (fun j => f64ValRat (betaWs.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hK : (L * finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j))) /
        (2 * (bwenVsolvMaxItersEff cfg : Rat)) + delta ≤ f64ValRat cfg.tol) :
    F (fun j => f64ValRat (betaWs'.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol := by
  rcases hConv hL htolF htolNN hX hFcert with hle | ⟨β0, hbd, _, hbox⟩
  · exact hle
  · have hdiam : normSq (vecSub β0 βstar) ≤
        finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) :=
      bwen_box_diam_sq (P.toBwenProblem loVal hiVal hlo hhi hcurv)
        (hbox loVal hiVal hlo hhi hcurv) hstar
    have hKpos : (0 : Rat) < 2 * (bwenVsolvMaxItersEff cfg : Rat) := by
      have := Rat.natCast_pos.mpr (bwenVsolvMaxItersEff_pos cfg); grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiam hL
    have hdiv := rat_div_le_div_of_nonneg_right hmul hKpos
    exact Rat.le_trans hbd (by grind)

/-- Code-level Tier-2 DGN `(δ, L)`-oracle contract for `bwen_vsolv_solve_core`. -/
@[expose] public def bwenVsolvSolveCoreTier2DgnSpec
    (P : UnifiedProb) (F : RVec P.p → Rat) (βstar : RVec P.p) (L delta : Rat) :
    Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      probPtr ≠ 0#64 ∧ stPtr ≠ 0#64 ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
          ((cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs) ∧
          (f64IsFinite st'.cert.rad_hi = true →
            0 ≤ f64ValRat st'.cert.rad_hi ∧
            2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
          (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
          (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
           ∃ C : Fin P.effNg → Rat,
             f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
             ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
          UnifiedCertWitness P sb'.betaWs cfg.tol
            st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) →
        (cfgPtr ≠ 0#64 → Tier2DgnSolveConverges P F βstar L delta cfg sb'.betaWs) →
        Q (ok, ()) m'

/-- **Bonus Tier-2 Devolder–Glineur–Nesterov `(δ, L)`-Oracle Bridge Theorem on C0 `Func.wp`:**
Directly on `Func.wp Γ bwen_vsolv_solve_core_body`, given a DGN `(δ, L)`-oracle contract on
`bwen_vsolv_monotone_block_cycle`, maintains the exact telescoping invariant
`k * (F β_k - F β*) ≤ (L / 2) * (‖β_0 - β*‖₂² - ‖β_k - β*‖₂²) + k * δ` across the C0 `while`
loop to establish `F β_K - F β* ≤ (L * ‖β_0 - β*‖₂²) / (2 * K) + δ` (or `≤ tol` on early
certification)! -/
public theorem bwen_vsolv_solve_core_tier2_dgn_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec)
    (P : UnifiedProb) (F : RVec P.p → Rat) (βstar : RVec P.p) (L delta : Rat)
    (hMonoDgn : Γ.Has "bwen_vsolv_monotone_block_cycle"
      (bwenVsolvMonotoneBlockCycleDgnSpec P F βstar L delta)) :
    ∀ xs m Q X, bwenVsolvSolveCoreTier2DgnSpec P F βstar L delta xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, cfg, st, sb, R, hm, hpNe, hsNe, hVal0, hWf0, hQ⟩
  have hPn : ps.n.toNat = P.n := hVal0.1
  have hPp : ps.p.toNat = P.p := hVal0.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal0.2.2.1
  refine bwen_vsolv_solve_core_wp_gen Γ hValidate hRescale hCheckVal hRefr hPreNorm hSafeStart
    (CycleRel := fun P' _ b b' => ∀ hEq : P' = P, Tier2DgnCycleStep F βstar L delta b b')
    (GoalPost := fun P' betaWs' => ∀ hEq : P' = P,
      Tier2DgnSolveConverges P F βstar L delta cfg betaWs')
    (LoopInv := fun P' _ betaWs0 k betaWs => ∀ hEq : P' = P,
      Tier2DgnLoopInv F βstar L delta betaWs0 k betaWs)
    (fun P' hVal' xs m Q' X' hSpec => by
      have hEq : P' = P := validatedProb_unique hVal0 hVal'
      subst hEq
      obtain ⟨ps', pb', st', sb', R', hm', hV', hW', hk'⟩ := hSpec
      exact hMonoDgn xs m Q' X' ⟨ps', pb', st', sb', R', hm', hV', hW',
        fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf' hm'' hStep =>
          hk' md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf' hm'' (fun _ => hStep)⟩)
    hm hpNe hsNe (rawProbLens_of_validated hVal0) (hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hWf0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P' _ hbad _ _ htolF htolNN _ _
    rcases hbad with hf | hn
    · rw [hf] at htolF; cases htolF
    · exact absurd htolNN hn
  · intro P' _ _ _ hNotX _ hEq _ _ _ hX _
    subst hEq; exact absurd hX hNotX
  · intro P' betaWs Dlo Phi ghi _ hw hEq _ _ _ _ hFcert
    subst hEq; exact Or.inl (hFcert betaWs Dlo Phi ghi hw)
  · intro P' _ betaWs0 _ _ _ _ _ _
    exact tier2DgnLoopInv_zero F βstar L delta betaWs0
  · intro P' _ betaWs0 k betaWs betaWs' _ _ _ hInv hStep hEq
    exact tier2DgnLoopInv_step (hInv hEq) (hStep hEq)
  · intro P' _ betaWs0 betaWs _ _ _ _ hStart hInv hEq hL _ _ _ _
    subst hEq
    right
    refine ⟨fun j => f64ValRat (betaWs0.getD j.val 0#64),
      tier2DgnLoopInv_exit hL (bwenVsolvMaxItersEff_pos cfg) (hInv rfl),
      hStart.2.2, fun loVal hiVal hlo hhi hcurv => (hStart.2.1 loVal hiVal hlo hhi hcurv).2.1⟩
  · intro ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hWf' hm' hCertOk hConv
    exact hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      (hPn ▸ hPp ▸ hPng ▸ hWf') hm'
      (fun hT => by
        obtain ⟨P', hVal', c1, c2, c3, c4, c5, c6, c7, _⟩ := hCertOk hT
        have hEq := validatedProb_unique hVal0 hVal'; subst hEq
        exact ⟨c1, c2, c3, c4, c5, c6, c7⟩)
      (fun hne => hConv hne P hVal0 rfl)

#assert_std3 bwen_vsolv_safeguarded_start_wp
#assert_std3 bwen_vsolv_solve_core_wp
#assert_std3 bwen_vsolv_solve_core_screen_wp
#assert_std3 bwen_vsolv_solve_core_tier2_dgn_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
