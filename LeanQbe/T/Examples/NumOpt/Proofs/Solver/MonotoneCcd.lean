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
# `NumOpt.Proofs.Solver.MonotoneCcd`: WP Proof for `bwen_vsolv_monotone_ccd_cycle` (`<= std3`)

Verifies `bwen_vsolv_monotone_ccd_cycle` (`bwen_verified_solver.h:429-457`) against
`bwenVsolvMonotoneCcdCycleSpec`:
1. Calls `bwen_vsolv_refresh_residual(prob, beta, r)` at entry, establishing `ccdDriftBound R 0`
   under any Tier-1 `BwenBoxRegime` via `SolverHelpers.regime_refresh_residual_drift`.
2. Loops over coordinates `j = 0 .. p-1` maintaining `Tier1LoopInv`:
   - Discharges `bwen_vsolv_dot(xj, r, n)` via `regime_dot_precond_corr`.
   - Proves the inlined `bwen_vsolv_scalar_prox_step` (all branches + `iv_clamp`) equals
     `vsolvScalarProxStep` under `ProxInputsGood`.
   - Discharges `a_j`, `c_j`, `new_b`, `diff`, and both `diff != 0.0` (with `bwen_vsolv_axpy`) and
     `diff == 0.0` branches via `SolverHelpers.regime_ccd_coord_step`.
3. Bridges the completed covering step list directly into `Tier1CycleProgress` (BOTH `ρMin > 0`
   geometric contraction AND `ρ = 0` reciprocal step) via `SolverHelpers.regime_ccd_cycle_progress`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.MonotoneCcd

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Join Combinators, Struct Split, & Arithmetic Helpers -/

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

private theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry

private def probCcdRestMem (p : BitVec 64) (ps : BwenProbStruct) : Mem 64 → Prop :=
  cell64 (p + 16#64) ps.nGroups ⋆ cell64 (p + 32#64) ps.pY ⋆
  array64 (p + 80#64) [ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]

private theorem bwenProbMem_split_ccd (p : BitVec 64) (ps : BwenProbStruct) :
    BwenProbMem p ps =
      (cell64 p ps.n ⋆ cell64 (p + 8#64) ps.p ⋆ cell64 (p + 24#64) ps.pX ⋆
       cell64 (p + 40#64) ps.pLamPos ⋆ cell64 (p + 48#64) ps.pLamNeg ⋆
       cell64 (p + 56#64) ps.pRho ⋆ cell64 (p + 64#64) ps.pLo ⋆
       cell64 (p + 72#64) ps.pHi ⋆ probCcdRestMem p ps) := by
  unfold BwenProbMem BwenProbStruct.toWords probCcdRestMem
  rw [array64_split_at p _ 10 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change ((cell64 p ps.n ⋆ (cell64 (p + 8#64) ps.p ⋆ (cell64 (p + 8#64 + 8#64) ps.nGroups ⋆
      (cell64 (p + 8#64 + 8#64 + 8#64) ps.pX ⋆
       (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) ps.pY ⋆
        (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) ps.pLamPos ⋆
         (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) ps.pLamNeg ⋆
          (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) ps.pRho ⋆
           (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) ps.pLo ⋆
            (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64)
              ps.pHi ⋆ emp)))))))))) ⋆
      array64 (p + 80#64) [ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]) = _
  rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
    show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
    show p + 24#64 + 8#64 = p + 32#64 by bv_omega,
    show p + 32#64 + 8#64 = p + 40#64 by bv_omega,
    show p + 40#64 + 8#64 = p + 48#64 by bv_omega,
    show p + 48#64 + 8#64 = p + 56#64 by bv_omega,
    show p + 56#64 + 8#64 = p + 64#64 by bv_omega,
    show p + 64#64 + 8#64 = p + 72#64 by bv_omega, sep_emp]
  ac_rfl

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

private theorem decodeLoBound_some_some {w : BitVec 64} {v : Rat}
    (h : decodeLoBound w = some (some v)) : f64IsFinite w = true ∧ f64ValRat w = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h

private theorem decodeHiBound_some_some {w : BitVec 64} {v : Rat}
    (h : decodeHiBound w = some (some v)) : f64IsFinite w = true ∧ f64ValRat w = v := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h

private theorem not_iv_is_nan_of_finite {x : BitVec 64} (hf : f64IsFinite x = true) :
    ¬((9218868437227405312 : Nat) < (x &&& 9223372036854775807#64).toNat) := by
  intro hlt
  have hbv : ivExpMask < (x &&& ivAbsMask) := BitVec.lt_def.mpr hlt
  have hnan : isFloatNaN .d x = true := (f64IsNaN_iff x).mpr hbv
  have hfn := isFloatNaN_of_f64IsFinite_true hf
  rw [hnan] at hfn; nomatch hfn

/-! ## 2. Pure Prox-Step & `Tier1LoopInv` Transition Lemmas -/

/-- Sufficient no-overflow / finiteness conditions ensuring that the elaborated C0
`bwen_vsolv_scalar_prox_step` equals `vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ`. -/
private def ProxInputsGood (cJ aJ lpJ lnJ loJ hiJ : BitVec 64) : Prop :=
  f64IsFinite cJ = true ∧ f64IsFinite aJ = true ∧ 0 < f64ValRat aJ ∧
  f64IsFinite lpJ = true ∧ f64IsFinite lnJ = true ∧
  f64IsFinite loJ = true ∧ f64IsFinite hiJ = true ∧
  (f64ValRat lpJ < f64ValRat cJ →
    (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
    f64IsFinite (f64Sub cJ lpJ) = true ∧
    (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
      false ∧
    f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true) ∧
  (f64ValRat cJ < -f64ValRat lnJ →
    (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
    f64IsFinite (f64Add cJ lnJ) = true ∧
    (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
      false ∧
    f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true)

/-- Loop invariant for `bwen_vsolv_monotone_ccd_cycle`: universally quantified over every valid
Tier-1 `BwenBoxRegime` so arbitrary callers get mem-safety while Tier-1 callers get full
`Tier1CycleProgress`. -/
private def Tier1LoopInv (P : UnifiedProb) (cn2Ws betaWs0 betaCur rCur : List (BitVec 64))
    (j : Nat) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β0 : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
    ColNorm2Ok B cn2Ws →
    (∀ c : Fin P.p, f64IsFinite (betaWs0.getD c.val 0#64) = true) →
    B.BoxFeas β0 →
    (∀ c : Fin P.p, f64IsFinite (betaCur.getD c.val 0#64) = true) ∧
    (∀ i : Fin P.n, f64IsFinite (rCur.getD i.val 0#64) = true) ∧
    ∃ steps : List (ApproxStep P.p),
      steps.map ApproxStep.coord = (List.finRange P.p).take j ∧
      (∀ st ∈ steps, st.accepted = true) ∧
      (∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord) ∧
      (∀ pre st suf, steps = pre ++ st :: suf →
        (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.ε_coord) ∧
      (fun c : Fin P.p => f64ValRat (betaCur.getD c.val 0#64)) = approxCycle steps β0 ∧
      (∀ i : Fin P.n,
        (f64ValRat (rCur.getD i.val 0#64) - B.res (approxCycle steps β0) i).abs ≤
          ccdDriftBound R j)

private theorem tier1LoopInv_init {P : UnifiedProb} {cn2Ws betaWs rWs0 : List (BitVec 64)}
    (hrRefr : ∀ (Mr : Rat), 0 ≤ Mr →
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) →
      (∀ i : Fin P.n, (P.y i).abs +
        finSum (fun j : Fin P.p => (P.X i j * f64ValRat (betaWs.getD j.val 0#64)).abs) ≤ Mr) →
      2 * Mr + 2 * (P.p : Rat) * eta64 < pow2Z 900 →
      ∀ i : Fin P.n, f64IsFinite (rWs0.getD i.val 0#64) = true ∧
        (f64ValRat (rWs0.getD i.val 0#64) -
          P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) i).abs ≤
          2 * (P.p : Rat) * u64 * Mr + 2 * (P.p : Rat) * eta64) :
    Tier1LoopInv P cn2Ws betaWs betaWs rWs0 0 := by
  intro loVal hiVal hlo hhi hcurv R _ _ _ hβ0Fin hβ0Box
  have ⟨hMrNN, hMrBd, hMr900, hDrift⟩ := regime_refresh_residual_drift R hβ0Box
  have hr0 := hDrift rWs0 (hrRefr R.M_r hMrNN hβ0Fin hMrBd hMr900)
  refine ⟨hβ0Fin, fun i => (hr0 i).1, [], rfl,
    (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun pre _ _ h => by cases pre <;> simp at h), rfl, fun i => (hr0 i).2⟩

private theorem tier1LoopInv_finish {P : UnifiedProb}
    {cn2Ws betaWs0 betaCur rCur : List (BitVec 64)}
    (hInv : Tier1LoopInv P cn2Ws betaWs0 betaCur rCur P.p) :
    Tier1CycleProgress P cn2Ws betaWs0 betaCur := by
  intro loVal hiVal hlo hhi hcurv R _ _ _ hcn2 hβ0Fin hβ0Box
  obtain ⟨hβFin, _, steps, hMap, hAcc, hBox, hErr, hCyc, _⟩ :=
    hInv loVal hiVal hlo hhi hcurv R hcn2 hβ0Fin hβ0Box
  have hFull : steps.map ApproxStep.coord = List.finRange P.p := by
    rw [hMap, List.take_of_length_le (by simp)]
  have hProg := regime_ccd_cycle_progress R hFull hAcc hβ0Box hBox hErr
  rw [← hCyc] at hProg
  exact ⟨hβFin, hProg.1, hProg.2⟩

private theorem dot_corr_congr {n n' : Nat} (hn : n' = n) {xCol : RVec n}
    {xjWs rCur : List (BitVec 64)}
    (hx : ∀ i : Fin n, f64IsFinite (xjWs.getD i.val 0#64) = true ∧
      f64ValRat (xjWs.getD i.val 0#64) = xCol i) :
    (∀ i : Fin n', f64IsFinite (xjWs.getD i.val 0#64) = true) ∧
    dot (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (rCur.getD i.val 0#64)) =
      dot xCol (fun i : Fin n => f64ValRat (rCur.getD i.val 0#64)) ∧
    finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (rCur.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n => (xCol i * f64ValRat (rCur.getD i.val 0#64)).abs) := by
  subst hn
  refine ⟨fun i => (hx i).1, ?_, ?_⟩
  · unfold dot; exact finSum_congr fun i => by dsimp only; rw [(hx i).2]
  · exact finSum_congr fun i => by rw [(hx i).2]

private theorem tier1LoopInv_step {P : UnifiedProb} {n' : Nat} (hPn : n' = P.n)
    {cn2Ws betaWs0 betaCur betaCur' rCur rCur' xjWs : List (BitVec 64)}
    {rhoJ lpJ lnJ loJ hiJ aJ dotJ lj2b cJ newB diff : BitVec 64}
    (jF : Fin P.p)
    (hbL : betaCur.length = P.p)
    (hInv : Tier1LoopInv P cn2Ws betaWs0 betaCur rCur jF.val)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho jF)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos jF)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg jF)
    (hloD : decodeLoBound loJ = some (P.lo jF)) (hhiD : decodeHiBound hiJ = some (P.hi jF))
    (hxCol : ∀ i : Fin P.n, f64IsFinite (xjWs.getD i.val 0#64) = true ∧
      f64ValRat (xjWs.getD i.val 0#64) = P.X i jF)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (cn2Ws.getD jF.val 0#64)) (unpackFloat .d rhoJ)) aJ)
    (hdot : n' ≤ bwenMaxDim →
      (∀ i : Fin n', f64IsFinite (xjWs.getD i.val 0#64) = true ∧
        f64IsFinite (rCur.getD i.val 0#64) = true) →
      let aVec : RVec n' := fun i => f64ValRat (xjWs.getD i.val 0#64)
      let bVec : RVec n' := fun i => f64ValRat (rCur.getD i.val 0#64)
      let absDot := finSum (fun i : Fin n' => (aVec i * bVec i).abs)
      2 * absDot + 2 * (n' : Rat) * eta64 < pow2Z 900 →
      f64IsFinite dotJ = true ∧
      (f64ValRat dotJ - dot aVec bVec).abs ≤
        2 * (n' : Rat) * u64 * absDot + 2 * (n' : Rat) * eta64 ∧
      ((∀ i : Fin n', 0 ≤ aVec i * bVec i) → 0 ≤ f64ValRat dotJ))
    (hljRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (cn2Ws.getD jF.val 0#64)) (unpackFloat .d (betaCur.getD jF.val 0#64))) lj2b)
    (hcRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d dotJ) (unpackFloat .d lj2b)) cJ)
    (hProx : ProxInputsGood cJ aJ lpJ lnJ loJ hiJ →
      newB = vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ)
    (hdiffRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d newB) (unpackFloat .d (betaCur.getD jF.val 0#64))) diff)
    (hBetaUpd : (fcmpLeaf .ne .d diff 0#64 = true → betaCur' = betaCur.set jF.val newB) ∧
      (fcmpLeaf .ne .d diff 0#64 = false → betaCur' = betaCur))
    (hResUpd : (fcmpLeaf .ne .d diff 0#64 = true → ∀ i : Fin P.n,
        f64IsFinite (diff ^^^ ivSignMask) = true →
        f64IsFinite (xjWs.getD i.val 0#64) = true →
        f64IsFinite (rCur.getD i.val 0#64) = true →
        rCur'.getD i.val 0#64 =
          f64Fma (diff ^^^ ivSignMask) (xjWs.getD i.val 0#64) (rCur.getD i.val 0#64)) ∧
      (fcmpLeaf .ne .d diff 0#64 = false → rCur' = rCur)) :
    Tier1LoopInv P cn2Ws betaWs0 betaCur' rCur' (jF.val + 1) := by
  intro loVal hiVal hlo hhi hcurv R B β0 hcn2 hβ0Fin hβ0Box
  obtain ⟨hβCurFin, hrCurFin, steps, hMap, hAcc, hBox, hErr, hCyc, hrDrift⟩ :=
    hInv loVal hiVal hlo hhi hcurv R hcn2 hβ0Fin hβ0Box
  have hβCurBox : B.BoxFeas (fun c => f64ValRat (betaCur.getD c.val 0#64)) := by
    rw [hCyc]; exact approxCycle_boxFeas steps hβ0Box (fun st hst _ => hBox st hst)
  have hrDriftCur : ∀ i : Fin P.n,
      (f64ValRat (rCur.getD i.val 0#64) -
        B.res (fun c => f64ValRat (betaCur.getD c.val 0#64)) i).abs ≤ ccdDriftBound R jF.val := by
    rw [hCyc]; exact hrDrift
  have ⟨hxjFin', hdotCongr, habsCongr⟩ := dot_corr_congr hPn (rCur := rCur) hxCol
  have hδjLe : ccdDriftBound R jF.val ≤ R.δ_rMax :=
    ccdDriftBound_le_δ_rMax R (Nat.le_of_lt jF.isLt)
  have hdotPre := (regime_dot_precond_corr R hβCurBox hδjLe hrDriftCur jF).2
  have hdotRes : f64IsFinite dotJ = true ∧
      (f64ValRat dotJ - dot (B.col jF) (fun i => f64ValRat (rCur.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 *
          finSum (fun i : Fin P.n => (B.X i jF * f64ValRat (rCur.getD i.val 0#64)).abs) +
        2 * (P.n : Rat) * eta64 := by
    have hraw := hdot (hPn.symm ▸ P.hn.2)
      (fun i => ⟨hxjFin' i, hrCurFin ⟨i.val, hPn ▸ i.isLt⟩⟩)
      (by rw [habsCongr, hPn]; exact hdotPre)
    have herr := hraw.2.1
    rw [hdotCongr, habsCongr, hPn] at herr
    exact ⟨hraw.1, herr⟩
  have ⟨hloF, hloV⟩ := decodeLoBound_some_some (hlo jF ▸ hloD)
  have ⟨hhiF, hhiV⟩ := decodeHiBound_some_some (hhi jF ▸ hhiD)
  have hStep := regime_ccd_coord_step R jF hcn2 hβCurFin hβCurBox hrCurFin hrDriftCur
    hrhoF hrhoV hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV hxCol hdotRes.1 hdotRes.2
  rcases hStep with ⟨hA, hLJ, hC, hProxBr, hNew, hDiff, hResStep⟩
  have haEq : aJ = f64Add (cn2Ws.getD jF.val 0#64) rhoJ :=
    floatResultRel_eq_pack_of_res_not_nan haRel hA.1
  have hljEq : lj2b = f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan hljRel hLJ.1
  have hcEq : cJ = f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64)) := by
    rw [hljEq] at hcRel
    exact floatResultRel_eq_pack_of_res_not_nan hcRel hC.1
  have hGood : ProxInputsGood cJ aJ lpJ lnJ loJ hiJ := by
    rw [haEq, hcEq]
    exact ⟨hC.2.1, hA.2.1, hA.2.2.2.1, hlpF, hlnF, hloF, hhiF, hProxBr.1, hProxBr.2⟩
  have hnewEq : newB = vsolvScalarProxStep
      (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64)))
      (f64Add (cn2Ws.getD jF.val 0#64) rhoJ) lpJ lnJ loJ hiJ := by
    rw [← haEq, ← hcEq]; exact hProx hGood
  have hdiffEq : diff = f64Sub newB (betaCur.getD jF.val 0#64) := by
    rw [hnewEq] at hdiffRel ⊢
    exact floatResultRel_eq_pack_of_res_not_nan hdiffRel hDiff.1
  have hnewF : f64IsFinite newB = true := hnewEq ▸ hNew.1
  have hnewBox : B.lo jF ≤ f64ValRat newB ∧ f64ValRat newB ≤ B.hi jF :=
    ⟨hnewEq ▸ hNew.2.1, hnewEq ▸ hNew.2.2.1⟩
  have hnewErr : (f64ValRat newB - B.coordTarget (approxCycle steps β0) jF).abs ≤ R.ε_coord := by
    rw [← hCyc, hnewEq]; exact hNew.2.2.2
  have hdiffF : f64IsFinite diff = true := by rw [hdiffEq, hnewEq]; exact hDiff.2.1
  have hdiffZ : f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat (betaCur.getD jF.val 0#64) := by
    rw [hdiffEq, hnewEq]; exact hDiff.2.2
  let stNew : ApproxStep P.p := ⟨jF, f64ValRat newB, true⟩
  let steps' : List (ApproxStep P.p) := steps ++ [stNew]
  have hMap' : steps'.map ApproxStep.coord = (List.finRange P.p).take (jF.val + 1) := by
    dsimp only [steps', stNew]
    rw [List.map_append, List.map_cons, List.map_nil, hMap, finRange_take_succ jF.isLt]
  have hAcc' : ∀ st ∈ steps', st.accepted = true := by
    intro st hst; dsimp only [steps'] at hst
    rcases List.mem_append.mp hst with h | h
    · exact hAcc st h
    · simp only [List.mem_singleton] at h; rw [h]
  have hBox' : ∀ st ∈ steps', B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord := by
    intro st hst; dsimp only [steps'] at hst
    rcases List.mem_append.mp hst with h | h
    · exact hBox st h
    · simp only [List.mem_singleton] at h; rw [h]; exact hnewBox
  have hErr' : ∀ pre st suf, steps' = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.ε_coord := by
    intro pre st suf hsp
    rcases list_split_of_snoc hsp with ⟨rfl, rfl, rfl⟩ | ⟨suf', _, hpre⟩
    · exact hnewErr
    · exact hErr pre st suf' hpre
  have hCycSnoc : approxCycle steps' β0 =
      setCoord (fun c => f64ValRat (betaCur.getD c.val 0#64)) jF (f64ValRat newB) := by
    dsimp only [steps', stNew]; rw [approxCycle_snoc_accepted, hCyc]
  by_cases hne : fcmpLeaf .ne .d diff 0#64 = true
  · have hdiffNe0 : f64ValRat diff ≠ 0 := (fcmpLeaf_ne_zero_iff hdiffF).mp hne
    have hBetaEq : betaCur' = betaCur.set jF.val newB := hBetaUpd.1 hne
    have hβFin' : ∀ c : Fin P.p, f64IsFinite (betaCur'.getD c.val 0#64) = true := by
      intro c; rw [hBetaEq]
      by_cases hcj : c.val = jF.val
      · rw [hcj, getD_set_self betaCur jF.val newB 0#64 (hbL.symm ▸ jF.isLt)]; exact hnewF
      · rw [getD_set_ne betaCur jF.val c.val newB 0#64 hcj]; exact hβCurFin c
    have hCyc' : (fun c : Fin P.p => f64ValRat (betaCur'.getD c.val 0#64)) =
        approxCycle steps' β0 := by
      rw [hBetaEq, hCycSnoc, setCoord_of_getD_update betaCur jF newB hbL]
    have hnegDiffF : f64IsFinite (diff ^^^ ivSignMask) = true := by
      rw [ivSignMask, f64IsFinite_fneg]; exact hdiffF
    have hrUpdAll : ∀ i : Fin P.n,
        f64IsFinite (rCur'.getD i.val 0#64) = true ∧
        (f64ValRat (rCur'.getD i.val 0#64) - B.res (approxCycle steps' β0) i).abs ≤
          ccdDriftBound R (jF.val + 1) := by
      intro i
      have hri := hResStep i
      have hrEq : rCur'.getD i.val 0#64 =
          f64Fma (diff ^^^ ivSignMask) (xjWs.getD i.val 0#64) (rCur.getD i.val 0#64) :=
        hResUpd.1 hne i hnegDiffF (hxCol i).1 (hrCurFin i)
      rw [hCycSnoc, hrEq, hdiffEq, hnewEq]
      have hdiffNe0' : f64ValRat (f64Sub
          (vsolvScalarProxStep
            (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64)))
            (f64Add (cn2Ws.getD jF.val 0#64) rhoJ) lpJ lnJ loJ hiJ)
          (betaCur.getD jF.val 0#64)) ≠ 0 := by
        rw [← hnewEq, ← hdiffEq]; exact hdiffNe0
      dsimp only at hri
      rw [ite_eq_right hdiffNe0'] at hri
      exact hri
    exact ⟨hβFin', fun i => (hrUpdAll i).1, steps', hMap', hAcc', hBox', hErr', hCyc',
      fun i => (hrUpdAll i).2⟩
  · have hneF : fcmpLeaf .ne .d diff 0#64 = false := Bool.eq_false_iff.mpr hne
    have hdiffEq0 : f64ValRat diff = 0 := by
      by_cases hz : f64ValRat diff = 0
      · exact hz
      · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF).mpr hz) hne
    have hnewEqOld : f64ValRat newB = f64ValRat (betaCur.getD jF.val 0#64) :=
      hdiffZ.mp hdiffEq0
    have hBetaEq : betaCur' = betaCur := hBetaUpd.2 hneF
    have hResEq : rCur' = rCur := hResUpd.2 hneF
    have hSetSame :
        setCoord (fun c : Fin P.p => f64ValRat (betaCur.getD c.val 0#64)) jF (f64ValRat newB) =
        fun c : Fin P.p => f64ValRat (betaCur.getD c.val 0#64) := by
      funext c; unfold setCoord
      by_cases hcj : c = jF
      · subst hcj; simp [hnewEqOld]
      · simp [hcj]
    have hCyc' : (fun c : Fin P.p => f64ValRat (betaCur'.getD c.val 0#64)) =
        approxCycle steps' β0 := by
      rw [hBetaEq, hCycSnoc, hSetSame]
    have hrUpdAll : ∀ i : Fin P.n,
        f64IsFinite (rCur'.getD i.val 0#64) = true ∧
        (f64ValRat (rCur'.getD i.val 0#64) - B.res (approxCycle steps' β0) i).abs ≤
          ccdDriftBound R (jF.val + 1) := by
      intro i
      have hri := hResStep i
      have hdiffEq0' : f64ValRat (f64Sub
          (vsolvScalarProxStep
            (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64)))
            (f64Add (cn2Ws.getD jF.val 0#64) rhoJ) lpJ lnJ loJ hiJ)
          (betaCur.getD jF.val 0#64)) = 0 := by
        rw [← hnewEq, ← hdiffEq]; exact hdiffEq0
      dsimp only at hri
      rw [ite_eq_left hdiffEq0'] at hri
      rw [hResEq, hCycSnoc, hnewEq]
      exact hri
    exact ⟨hBetaEq ▸ hβCurFin, fun i => (hrUpdAll i).1, steps', hMap', hAcc', hBox', hErr', hCyc',
      fun i => (hrUpdAll i).2⟩

/-! ## 3. Master WP Proof for `bwen_vsolv_monotone_ccd_cycle` -/

set_option maxHeartbeats 800000 in
/-- `bwen_vsolv_monotone_ccd_cycle` satisfies `bwenVsolvMonotoneCcdCycleSpec`. -/
public theorem bwen_vsolv_monotone_ccd_cycle_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec) :
    ∀ xs m Q X, bwenVsolvMonotoneCcdCycleSpec xs m Q X →
      Func.wp Γ bwen_vsolv_monotone_ccd_cycle_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, cn2Ptr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, rWs, cn2Ws, R, hm, hVal, hbetaL, hrL, hcn2L, hQ⟩
  unfold Func.wp bwen_vsolv_monotone_ccd_cycle_body
  have hValCopy := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _,
    hxL, _, hlpL, hlnL, hrhoL, hloL, hhiL, _, hX, _, hC, _, _⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  obtain ⟨Rconst, hRconstDef⟩ : ∃ Rconst : Mem 64 → Prop, Rconst =
    (probCcdRestMem probPtr ps ⋆ array64 ps.pY pb.yWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) := ⟨_, rfl⟩
  let MemCcd (betaCur rCur : List (BitVec 64)) (m0 : Mem 64) : Prop :=
    (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
     cell64 (probPtr + 24#64) ps.pX ⋆ cell64 (probPtr + 40#64) ps.pLamPos ⋆
     cell64 (probPtr + 48#64) ps.pLamNeg ⋆ cell64 (probPtr + 56#64) ps.pRho ⋆
     cell64 (probPtr + 64#64) ps.pLo ⋆ cell64 (probPtr + 72#64) ps.pHi ⋆
     array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
     array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
     array64 betaPtr betaCur ⋆ array64 rPtr rCur ⋆ array64 cn2Ptr cn2Ws ⋆ Rconst) m0
  have hMemEq : ∀ betaCur rCur m0,
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaCur ⋆ array64 rPtr rCur ⋆
        array64 cn2Ptr cn2Ws ⋆ R) m0 ↔ MemCcd betaCur rCur m0 := by
    intro betaCur rCur m0
    unfold ProbMem
    rw [bwenProbMem_split_ccd]
    dsimp only [MemCcd]
    rw [hRconstDef]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  clear hRconstDef
  have hm0 :
      (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
       cell64 (probPtr + 24#64) ps.pX ⋆ cell64 (probPtr + 40#64) ps.pLamPos ⋆
       cell64 (probPtr + 48#64) ps.pLamNeg ⋆ cell64 (probPtr + 56#64) ps.pRho ⋆
       cell64 (probPtr + 64#64) ps.pLo ⋆ cell64 (probPtr + 72#64) ps.pHi ⋆
       array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ array64 cn2Ptr cn2Ws ⋆ Rconst) mem :=
    (hMemEq betaWs rWs mem).mp hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Step 1: call `bwen_vsolv_refresh_residual(prob, beta, r)`
      refine head_wp_call (vs := (probPtr, betaPtr, rPtr, ())) rfl
        (hRefr (probPtr, betaPtr, rPtr, ()) mem _ X
          ⟨ps, pb, P, betaWs, rWs, array64 cn2Ptr cn2Ws ⋆ R,
            sep_cast hm (by ac_rfl), hValCopy, hbetaL, hrL,
            fun rWs0 m0 hr0L hm0Pack hrRefr => ?_⟩)
      clear hm hm0 hValCopy
      have hm0Ccd : MemCcd betaWs rWs0 m0 :=
        (hMemEq betaWs rWs0 m0).mp (sep_cast hm0Pack (by ac_rfl))
      clear hm0Pack
      -- Step 2: Covering CCD loop `while (j < p)` (`ts := [f64, i64]` for `(maxDiff, j, ())`)
      refine wp_loop_inv (ts := [f64, i64])
        (fun (_, j, ()) ml => j.toNat ≤ P.p ∧
          ∃ betaCur rCur : List (BitVec 64),
            betaCur.length = P.p ∧ rCur.length = P.n ∧
            MemCcd betaCur rCur ml ∧
            Tier1LoopInv P cn2Ws betaWs betaCur rCur j.toNat)
        (fun (_, j, ()) _ => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (maxDiff, j, ()) m1 hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, betaWs, rWs0, hbetaL, hr0L, hm0Ccd, tier1LoopInv_init hrRefr⟩
      · clear hm0Ccd hrRefr
        rcases hinv1 with ⟨hjLe, betaCur, rCur, hbL, hrCurL, hm1, hTier1⟩
        dsimp only [MemCcd] at hm1
        sym =>
          fsteps_nogrp
          · -- Loop body (`j < p`)
            ftactic =>
              rename_i haRel
              revert r haRel; intro aJ haRel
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
              -- Call `dotJ = bwen_vsolv_dot(xj, r, n)`
              have hDotMem : ∀ mR, MemCcd betaCur rCur mR →
                  (∃ Ra, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Ra) mR) ∧
                  (∃ Rb, (array64 rPtr rCur ⋆ Rb) mR) := by
                intro mR hmR
                dsimp only [MemCcd] at hmR
                constructor
                · rw [hSliceEq] at hmR
                  exact ⟨cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                      cell64 (probPtr + 24#64) ps.pX ⋆ cell64 (probPtr + 40#64) ps.pLamPos ⋆
                      cell64 (probPtr + 48#64) ps.pLamNeg ⋆ cell64 (probPtr + 56#64) ps.pRho ⋆
                      cell64 (probPtr + 64#64) ps.pLo ⋆ cell64 (probPtr + 72#64) ps.pHi ⋆
                      Rxj ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                      array64 ps.pHi pb.hiWs ⋆ array64 betaPtr betaCur ⋆ array64 rPtr rCur ⋆
                      array64 cn2Ptr cn2Ws ⋆ Rconst,
                    sep_cast hmR (by ac_rfl)⟩
                · exact ⟨cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                      cell64 (probPtr + 24#64) ps.pX ⋆ cell64 (probPtr + 40#64) ps.pLamPos ⋆
                      cell64 (probPtr + 48#64) ps.pLamNeg ⋆ cell64 (probPtr + 56#64) ps.pRho ⋆
                      cell64 (probPtr + 64#64) ps.pLo ⋆ cell64 (probPtr + 72#64) ps.pHi ⋆
                      array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
                      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                      array64 betaPtr betaCur ⋆ array64 cn2Ptr cn2Ws ⋆ Rconst,
                    sep_cast hmR (by ac_rfl)⟩
              refine head_wp_call
                (vs := (ps.pX + (j * ps.n) * 8#64, rPtr, ps.n, ())) rfl
                (hDot (ps.pX + (j * ps.n) * 8#64, rPtr, ps.n, ()) m1 _ X
                  ⟨xjWs, rCur, MemCcd betaCur rCur, hm1, hDotMem,
                    hxjWsL.trans hPn.symm, hrCurL.trans hPn.symm,
                    lt_2_58_of_le_maxDim (hPn.symm ▸ hPnMax),
                    fun dotJ hdot _ => ?_⟩)
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i lj2b hljRel hcRel
                  revert r hcRel; intro cJ hcRel
                  let oldB := betaCur[j.toNat]'(hbL.symm ▸ hjLt)
                  let lj2 := cn2Ws[j.toNat]'(hcn2L.symm ▸ hjLt)
                  let rhoJ := pb.rhoWs[j.toNat]'(hrhoL.symm ▸ hjLt)
                  let lpJ := pb.lpWs[j.toNat]'(hlpL.symm ▸ hjLt)
                  let lnJ := pb.lnWs[j.toNat]'(hlnL.symm ▸ hjLt)
                  let loJ := pb.loWs[j.toNat]'(hloL.symm ▸ hjLt)
                  let hiJ := pb.hiWs[j.toNat]'(hhiL.symm ▸ hjLt)
                  -- Inlined `bwen_vsolv_scalar_prox_step` (read-only join `ts := [f64]`)
                  refine wp_join_same_eb (ts := [f64])
                    (fun (newB, ()) =>
                      ProxInputsGood cJ aJ lpJ lnJ loJ hiJ →
                        newB = vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ)
                    (fun Jprox hJprox => ?_) (fun _ (newB, ()) hProx => ?_)
                  · -- Prox entry: branch on `a_j > 0.0`
                    sym =>
                      fsteps_nogrp
                      · -- Branch `a_j > 0.0`
                        ftactic =>
                          have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := by assumption
                          -- Inner join for `x_unc` (`ts := [f64]`)
                          refine wp_join_same_eb (ts := [f64])
                            (fun (xUnc, ()) =>
                              ProxInputsGood cJ aJ lpJ lnJ loJ hiJ →
                                f64IsFinite xUnc = true ∧
                                xUnc = (if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
                                        else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                                          f64Div (f64Add cJ lnJ) aJ
                                        else 0#64))
                            (fun Jx hJx => ?_) (fun _ (xUnc, ()) hxUnc => ?_)
                          · -- Compute `x_unc`
                            sym =>
                              fsteps_nogrp
                              · -- `c_j > lp`
                                tactic =>
                                  rename_i numSub hnumSub hqPos
                                  revert r hqPos; intro qPos hqPos
                                  intro hGood
                                  rcases hGood with ⟨hcF, _, _, hlpF, _, _, _, hBrP, _⟩
                                  have hgt : fcmpLeaf .gt .d cJ lpJ = true := by assumption
                                  have hgtR := (fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt
                                  have ⟨hsubNN, _, hdivNN, hqF⟩ := hBrP hgtR
                                  have hnumEq : numSub = f64Sub cJ lpJ :=
                                    floatResultRel_eq_pack_of_res_not_nan hnumSub hsubNN
                                  rw [hnumEq] at hqPos
                                  have hqEq : qPos = f64Div (f64Sub cJ lpJ) aJ :=
                                    floatResultRel_eq_pack_of_res_not_nan hqPos hdivNN
                                  rw [hqEq, ite_eq_left hgt]
                                  exact ⟨hqF, rfl⟩
                              · -- `!(c_j > lp)`: inner join for `else if (c_j < -ln)`
                                ftactic =>
                                  have hgtF : fcmpLeaf .gt .d cJ lpJ = false := by assumption
                                  refine wp_join_same_eb (ts := [f64])
                                    (fun (xUnc2, ()) =>
                                      ProxInputsGood cJ aJ lpJ lnJ loJ hiJ →
                                        f64IsFinite xUnc2 = true ∧
                                        xUnc2 = (if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                                                   f64Div (f64Add cJ lnJ) aJ
                                                 else 0#64))
                                    (fun Jx2 hJx2 => ?_) (fun _ (xUnc2, ()) hx2 => ?_)
                                  · sym =>
                                      fsteps_nogrp
                                      · -- `c_j < -ln`
                                        tactic =>
                                          rename_i numAdd hnumAdd hqNeg
                                          revert r hqNeg; intro qNeg hqNeg
                                          intro hGood
                                          rcases hGood with ⟨hcF, _, _, _, hlnF, _, _, _, hBrN⟩
                                          have hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) =
                                              true := by assumption
                                          have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
                                            rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
                                          have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                                            have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt
                                            rwa [ivSignMask, f64ValRat_neg] at this
                                          have ⟨haddNN, _, hdivNN, hqF⟩ := hBrN hltR
                                          have hnumEq : numAdd = f64Add cJ lnJ :=
                                            floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
                                          rw [hnumEq] at hqNeg
                                          have hqEq : qNeg = f64Div (f64Add cJ lnJ) aJ :=
                                            floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
                                          rw [hqEq, ite_eq_left hlt]
                                          exact ⟨hqF, rfl⟩
                                      · -- `!(c_j < -ln)` -> `0.0`
                                        tactic =>
                                          have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) =
                                              false := by assumption
                                          intro _
                                          rw [ite_eq_right (by rw [hltF]; decide)]
                                          exact ⟨f64IsFinite_zero, rfl⟩
                                  · peel_blocks
                                    sym =>
                                      fsteps_nogrp
                                      tactic =>
                                        intro hGood
                                        rw [ite_eq_right (by rw [hgtF]; decide)]
                                        exact hx2 hGood
                          · -- `x_unc` body: `iv_clamp(xUnc, loJ, hiJ)`
                            peel_blocks
                            refine wp_join_same_eb (ts := [f64])
                              (fun (cl, ()) =>
                                ProxInputsGood cJ aJ lpJ lnJ loJ hiJ →
                                  cl = (if fcmpLeaf .lt .d xUnc loJ then loJ
                                        else if fcmpLeaf .gt .d xUnc hiJ then hiJ
                                        else xUnc))
                              (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
                            · -- `iv_clamp` entry: NaN early-return join (`ts := []`)
                              refine wp_join0_same_eb (¬ProxInputsGood cJ aJ lpJ lnJ loJ hiJ)
                                (fun Jnan hJnan => ?_) (fun _ hNotGood => ?_)
                              · sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      intro hGood
                                      exact not_iv_is_nan_of_finite (hxUnc hGood).1 (by assumption)
                                  · tactic =>
                                      intro hGood
                                      exact not_iv_is_nan_of_finite hGood.2.2.2.2.2.1
                                        (by assumption)
                                  · tactic =>
                                      intro hGood
                                      exact not_iv_is_nan_of_finite hGood.2.2.2.2.2.2.1
                                        (by assumption)
                                  · tactic =>
                                      have hlt : fcmpLeaf .lt .d xUnc loJ = true := by assumption
                                      intro _; rw [ite_eq_left hlt]
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                                      have hgt : fcmpLeaf .gt .d xUnc hiJ = true := by assumption
                                      intro _
                                      rw [ite_eq_right (by rw [hltF]; decide), ite_eq_left hgt]
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                                      have hgtF : fcmpLeaf .gt .d xUnc hiJ = false := by assumption
                                      intro _
                                      rw [ite_eq_right (by rw [hltF]; decide),
                                        ite_eq_right (by rw [hgtF]; decide)]
                              · peel_blocks
                                sym =>
                                  fsteps_nogrp
                                  tactic => intro hGood; exact absurd hGood hNotGood
                            · peel_blocks
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  intro hGood
                                  unfold vsolvScalarProxStep
                                  simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  rw [hcl hGood, (hxUnc hGood).2]
                      · -- Branch `!(a_j > 0.0)`: `iv_clamp(0.0, loJ, hiJ)` (unreachable)
                        ftactic =>
                          have haGtFalse : fcmpLeaf .gt .d aJ 0#64 = false := by assumption
                          refine wp_join_same_eb (ts := [f64]) (fun _ => True)
                            (fun Jcl0 hJcl0 => ?_) (fun _ (cl0, ()) _ => ?_)
                          · refine wp_join0_same_eb True
                              (fun Jnan0 hJnan0 => ?_) (fun _ _ => ?_)
                            · sym =>
                                fsteps_nogrp
                                · tactic => trivial
                                · tactic => trivial
                                · tactic => trivial
                                · tactic => trivial
                                · tactic => trivial
                            · peel_blocks
                              sym =>
                                fsteps_nogrp
                                tactic => trivial
                          · peel_blocks
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                intro hGood
                                have hgt := (fcmpLeaf_gt_zero_iff hGood.2.1).mpr hGood.2.2.1
                                rw [haGtFalse] at hgt; nomatch hgt
                  · -- Prox body (`newB` received): `diff = newB - oldB`, `if (diff != 0.0)`
                    peel_blocks
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i hdiffRel
                        revert r hdiffRel; intro diff hdiffRel
                        have hgetOldB : oldB = betaCur.getD jF.val 0#64 :=
                          getElem_eq_getD betaCur 0#64 (hbL.symm ▸ hjLt) rfl
                        have hgetLj2 : lj2 = cn2Ws.getD jF.val 0#64 :=
                          getElem_eq_getD cn2Ws 0#64 (hcn2L.symm ▸ hjLt) rfl
                        have hgetRho : rhoJ = pb.rhoWs.getD jF.val 0#64 :=
                          getElem_eq_getD pb.rhoWs 0#64 (hrhoL.symm ▸ hjLt) rfl
                        have hgetLp : lpJ = pb.lpWs.getD jF.val 0#64 :=
                          getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hjLt) rfl
                        have hgetLn : lnJ = pb.lnWs.getD jF.val 0#64 :=
                          getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hjLt) rfl
                        have hgetLo : loJ = pb.loWs.getD jF.val 0#64 :=
                          getElem_eq_getD pb.loWs 0#64 (hloL.symm ▸ hjLt) rfl
                        have hgetHi : hiJ = pb.hiWs.getD jF.val 0#64 :=
                          getElem_eq_getD pb.hiWs 0#64 (hhiL.symm ▸ hjLt) rfl
                        have hCj := hC jF
                        have haRel' : floatResultRel .d (UnpackedFloat.add .binary64
                            (unpackFloat .d (cn2Ws.getD jF.val 0#64))
                            (unpackFloat .d rhoJ)) aJ := hgetLj2 ▸ haRel
                        have hljRel' : floatResultRel .d (UnpackedFloat.mul .binary64
                            (unpackFloat .d (cn2Ws.getD jF.val 0#64))
                            (unpackFloat .d (betaCur.getD jF.val 0#64))) lj2b :=
                          hgetLj2 ▸ hgetOldB ▸ hljRel
                        have hdiffRel' : floatResultRel .d (UnpackedFloat.sub .binary64
                            (unpackFloat .d newB)
                            (unpackFloat .d (betaCur.getD jF.val 0#64))) diff :=
                          hgetOldB ▸ hdiffRel
                        -- Memory-changing join for `if (diff != 0.0)` (`ts := [f64]`)
                        refine wp_join_eb (ts := [f64])
                          (fun (_, ()) m2 =>
                            ∃ betaCur' rCur' : List (BitVec 64),
                              betaCur'.length = P.p ∧ rCur'.length = P.n ∧
                              MemCcd betaCur' rCur' m2 ∧
                              Tier1LoopInv P cn2Ws betaWs betaCur' rCur' (j.toNat + 1))
                          (fun Jupd hJupd => ?_) (fun _ (maxDiff', ()) m2 hUpd => ?_)
                        · sym =>
                            fsteps_nogrp
                            · -- Branch `diff != 0.0`: store `beta[j]`, call `bwen_vsolv_axpy`
                              ftactic =>
                                have hneTrue : fcmpLeaf .ne .d diff 0#64 = true := by assumption
                                let betaCur' : List (BitVec 64) := betaCur.set j.toNat newB
                                have hbL' : betaCur'.length = P.p := by
                                  dsimp only [betaCur']; simp [hbL]
                                obtain ⟨Raxpy, hRaxpyDef⟩ : ∃ Raxpy : Mem 64 → Prop, Raxpy =
                                  (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                                   cell64 (probPtr + 24#64) ps.pX ⋆
                                   cell64 (probPtr + 40#64) ps.pLamPos ⋆
                                   cell64 (probPtr + 48#64) ps.pLamNeg ⋆
                                   cell64 (probPtr + 56#64) ps.pRho ⋆
                                   cell64 (probPtr + 64#64) ps.pLo ⋆
                                   cell64 (probPtr + 72#64) ps.pHi ⋆
                                   Rxj ⋆ array64 ps.pLamPos pb.lpWs ⋆
                                   array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                                   array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                                   array64 betaPtr betaCur' ⋆ array64 cn2Ptr cn2Ws ⋆ Rconst) :=
                                  ⟨_, rfl⟩
                                refine head_wp_call
                                  (vs := (rPtr, ps.pX + (j * ps.n) * 8#64,
                                    diff ^^^ 0x8000000000000000#64, ps.n, ())) rfl
                                  (hAxpy (rPtr, ps.pX + (j * ps.n) * 8#64,
                                    diff ^^^ 0x8000000000000000#64, ps.n, ()) _ _ X
                                    ⟨rCur, xjWs, Raxpy, ?_, hrCurL.trans hPn.symm,
                                      hxjWsL.trans hPn.symm,
                                      lt_2_58_of_le_maxDim (hPn.symm ▸ hPnMax),
                                      fun rCur' mA hrA' hmA hrFma => ?_⟩)
                                · have hEqA : (array64 rPtr rCur ⋆
                                      array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Raxpy) =
                                      (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                                       cell64 (probPtr + 24#64) ps.pX ⋆
                                       cell64 (probPtr + 40#64) ps.pLamPos ⋆
                                       cell64 (probPtr + 48#64) ps.pLamNeg ⋆
                                       cell64 (probPtr + 56#64) ps.pRho ⋆
                                       cell64 (probPtr + 64#64) ps.pLo ⋆
                                       cell64 (probPtr + 72#64) ps.pHi ⋆
                                       array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
                                       array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                                       array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                                       array64 betaPtr betaCur' ⋆ array64 rPtr rCur ⋆
                                       array64 cn2Ptr cn2Ws ⋆ Rconst) := by
                                    rw [hRaxpyDef, hSliceEq]; ac_rfl
                                  rw [hEqA]; dsimp only [betaCur']; framecalc
                                · have hmACcd : MemCcd betaCur' rCur' mA := by
                                    dsimp only [MemCcd]
                                    rw [hSliceEq]; rw [hRaxpyDef] at hmA
                                    exact sep_cast hmA (by ac_rfl)
                                  clear hmA hRaxpyDef
                                  have hTierNext := tier1LoopInv_step hPn jF hbL hTier1
                                    (hgetRho ▸ hCj.2.2.2.2.1) (hgetRho ▸ hCj.2.2.2.2.2.1)
                                    (hgetLp ▸ hCj.1) (hgetLp ▸ hCj.2.1)
                                    (hgetLn ▸ hCj.2.2.1) (hgetLn ▸ hCj.2.2.2.1)
                                    (hgetLo ▸ hCj.2.2.2.2.2.2.1) (hgetHi ▸ hCj.2.2.2.2.2.2.2)
                                    hxjVal haRel' hdot hljRel' hcRel hProx hdiffRel'
                                    ⟨fun _ => rfl, fun hf => (by rw [hneTrue] at hf; nomatch hf)⟩
                                    ⟨fun _ i h1 h2 h3 => hrFma ⟨i.val, hPn.symm ▸ i.isLt⟩ h1 h2 h3,
                                     fun hf => (by rw [hneTrue] at hf; nomatch hf)⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_same_eb (ts := [f64]) (fun _ => True)
                                        (fun Jmd hJmd => ?_) (fun _ (md', ()) _ => ?_)
                                      · sym =>
                                          fsteps_nogrp
                                          · tactic => trivial
                                          · tactic => trivial
                                      · peel_blocks
                                        sym =>
                                          fsteps_nogrp
                                          tactic =>
                                            exact ⟨betaCur', rCur', hbL', hrA'.trans hPn, hmACcd,
                                              hTierNext⟩
                            · -- Branch `!(diff != 0.0)`: no memory update!
                              tactic =>
                                have hneFalse : fcmpLeaf .ne .d diff 0#64 = false := by assumption
                                have hTierNext := tier1LoopInv_step hPn jF hbL hTier1
                                  (hgetRho ▸ hCj.2.2.2.2.1) (hgetRho ▸ hCj.2.2.2.2.2.1)
                                  (hgetLp ▸ hCj.1) (hgetLp ▸ hCj.2.1)
                                  (hgetLn ▸ hCj.2.2.1) (hgetLn ▸ hCj.2.2.2.1)
                                  (hgetLo ▸ hCj.2.2.2.2.2.2.1) (hgetHi ▸ hCj.2.2.2.2.2.2.2)
                                  hxjVal haRel' hdot hljRel' hcRel hProx hdiffRel'
                                  ⟨fun ht => (by rw [hneFalse] at ht; nomatch ht), fun _ => rfl⟩
                                  ⟨fun ht => (by rw [hneFalse] at ht; nomatch ht), fun _ => rfl⟩
                                exact ⟨betaCur, rCur, hbL, hrCurL, hm1, hTierNext⟩
                        · -- Join body: advance `j + 1` and jump back to Loop 1
                          peel_blocks
                          rcases hUpd with ⟨betaCur', rCur', hbL', hrL', hm2, hTierNext⟩
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have ⟨hj1, _, hdec⟩ := bv64_add1_of_lt_maxDim j hjLt hPpMax
                                rw [hj1]; exact hdec
                            · tactic =>
                                have ⟨hj1, hj1Le, _⟩ := bv64_add1_of_lt_maxDim j hjLt hPpMax
                                refine ⟨hj1 ▸ hj1Le, betaCur', rCur', hbL', hrL', hm2, ?_⟩
                                rw [hj1]; exact hTierNext
          · -- Exit Loop 1 (`j = p`): return `maxDiff` with full `Tier1CycleProgress`!
            tactic =>
              have hjEq : j.toNat = P.p := eq_of_le_not_lt hjLe (hPp ▸ (by assumption))
              rw [hjEq] at hTier1
              exact hQ maxDiff betaCur rCur m1 hbL hrCurL
                ((hMemEq betaCur rCur m1).mpr hm1) (tier1LoopInv_finish hTier1)

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.MonotoneCcd
