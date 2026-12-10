/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.PrimalUpper`: Verified WP Proof for `bwen_primal_upper` (`<= std3`)

Verifies `bwen_primal_upper` (`bwen_checker.h:321-465`) with zero `sorry`:
1. Reusable per-row Rump residual accumulation invariant (`PrimalResRowState`,
   `primalResRowState_init`, `primalResRowState_step`, `primalResRowState_zero_eq`,
   `primalResRowState_rump_upper`, `primalResRowState_rump_lower`) and 4-way unrolled + tail
   column accumulation lemmas (`PrimalResOuterInv`, `PrimalResColInnerInv`) shared with
   `Solver/PrimalLower.lean`.
2. Pure box-feasibility, Rump fit-term, and block-regularizer upper-bound step lemmas.
3. Full FrameCalc WP theorem `bwen_primal_upper_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Reusable Per-Row & Column Sparse Residual Rump Invariants -/

/-- Per-row Rump residual accumulation state after `nnz` nonzero column updates (`bwen_primal_upper`
and `bwen_primal_lower`). Whenever `rBit` and `aBit` are finite, there exist exact rounded-product
sum `Sp` and abs-sum `Pabs` satisfying all preconditions of `bwen_primal_res_rump_enclosure` and
`bwen_primal_res_rump_lower` relative to `exactR`. -/
@[expose] public def PrimalResRowState (rBit aBit : BitVec 64) (nnz : Nat) (exactR : Rat) : Prop :=
  ∃ Sp Pabs : Rat,
    0 ≤ Pabs ∧
    Sp.abs ≤ Pabs ∧
    (nnz = 0 → Sp = exactR) ∧
    (f64IsFinite rBit = true ∧ f64IsFinite aBit = true →
      0 ≤ f64ValRat aBit ∧
      (f64ValRat rBit - Sp).abs ≤ (ratPow (1 + u64) nnz - 1) * Pabs ∧
      ratPow (1 - u64) nnz * Pabs ≤ f64ValRat aBit ∧
      (Sp - exactR).abs ≤ (u64 / (1 - u64)) * Pabs + ((nnz : Rat) / (1 - u64)) * eta64)

/-- Outer column-loop invariant for sparse residual accumulation (`j ≤ P.p`, `nnz ≤ j`). -/
@[expose] public def PrimalResOuterInv (P : UnifiedProb) (β : RVec P.p) (j nnz : Nat)
    (rWs aWs : List (BitVec 64)) : Prop :=
  j ≤ P.p ∧ nnz ≤ j ∧ rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
      (P.y i - rangeSum 0 j (fun c => P.X i c * β c))

/-- Inner row-loop invariant for updating column `j` across rows `0..k` (4-way unrolled + tail). -/
@[expose] public def PrimalResColInnerInv (P : UnifiedProb) (β : RVec P.p) (j nnz k : Nat)
    (rWs aWs : List (BitVec 64)) : Prop :=
  rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    if i.val < k then
      PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) (nnz + 1)
        (P.y i - rangeSum 0 (j + 1) (fun c => P.X i c * β c))
    else
      PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
        (P.y i - rangeSum 0 j (fun c => P.X i c * β c))

private theorem u64_le_one : u64 ≤ 1 := by
  unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)

private theorem u64_lt_one : u64 < 1 := by
  have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by omega)
  rw [pow2Z_neg_one] at h1; unfold u64; grind

public theorem primalResRowState_init (yBit : BitVec 64) :
    PrimalResRowState yBit (yBit &&& ivAbsMask) 0 (f64ValRat yBit) := by
  refine ⟨f64ValRat yBit, (f64ValRat yBit).abs, rat_abs_nonneg _, Rat.le_refl,
    fun _ => rfl, fun _ => ?_⟩
  have hnn := rat_abs_nonneg (f64ValRat yBit)
  have hu0 := Rat.le_of_lt u64_pos
  have hu1 := u64_lt_one
  have hfrac : 0 ≤ u64 / (1 - u64) := rat_div_nonneg hu0 (by grind)
  have hmul : 0 ≤ (u64 / (1 - u64)) * (f64ValRat yBit).abs := Rat.mul_nonneg hfrac hnn
  rw [ivAbsMask, f64ValRat_fabs, ratPow_zero, ratPow_zero]
  refine ⟨hnn, ?_, by grind, ?_⟩
  · rw [show f64ValRat yBit - f64ValRat yBit = 0 by grind, rat_abs_eq]; simp; grind
  · rw [show f64ValRat yBit - f64ValRat yBit = 0 by grind, rat_abs_eq]; simp; grind

public theorem primalResRowState_step {rOld aOld xBit bBit pNew rNew aNew : BitVec 64}
    {nnz : Nat} {exactOld : Rat}
    (hOld : PrimalResRowState rOld aOld nnz exactOld)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d rOld) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResRowState rNew aNew (nnz + 1) (exactOld - f64ValRat xBit * f64ValRat bBit) := by
  rcases hOld with ⟨SpOld, PabsOld, hPnn, hSpAbs, _, hOldFin⟩
  let prodR : Rat := f64ValRat (f64Mul xBit bBit)
  refine ⟨SpOld - prodR, PabsOld + prodR.abs, by have := rat_abs_nonneg prodR; grind, ?_,
    fun h => by omega, fun ⟨hrNewF, haNewF⟩ => ?_⟩
  · have h1 := rat_abs_add_le SpOld (-prodR)
    rw [rat_abs_neg, show SpOld + -prodR = SpOld - prodR by grind] at h1
    grind
  · have hrEq : rNew = f64Sub rOld pNew := (floatResultRel_eq_pack_of_finite hrRel hrNewF).2
    have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
      (floatResultRel_eq_pack_of_finite haRel haNewF).2
    obtain ⟨hrOldF, hpF⟩ := f64IsFinite_operands_of_fsub (hrEq ▸ hrNewF)
    obtain ⟨haOldF, hpAbsF⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haNewF)
    have hpEq : pNew = f64Mul xBit bBit := (floatResultRel_eq_pack_of_finite hpRel hpF).2
    obtain ⟨hxF, hbF⟩ := f64IsFinite_operands_of_fmul (hpEq ▸ hpF)
    obtain ⟨haOldNN, hsumOld, habsOld, hprodOld⟩ := hOldFin ⟨hrOldF, haOldF⟩
    have haNewNN : 0 ≤ f64ValRat aNew := by
      rw [haEq]
      exact fadd_nonneg_of_nonneg haOldF hpAbsF (haEq ▸ haNewF) haOldNN
        (f64ValRat_nonneg_of_fabs pNew)
    have hsubErr := fsub_exact_subnormal_relErr hrOldF hpF (hrEq ▸ hrNewF)
    rw [← hrEq, hpEq] at hsubErr
    have haddErr := fadd_exact_subnormal_relErr haOldF hpAbsF (haEq ▸ haNewF)
    rw [← haEq, ivAbsMask, f64ValRat_fabs, hpEq] at haddErr
    have hsumNew : (f64ValRat rNew - (SpOld - prodR)).abs ≤
        (ratPow (1 + u64) (nnz + 1) - 1) * (PabsOld + prodR.abs) := by
      have hc := pureRelAdd_combine (dL := nnz) (dR := 0) (sL := f64ValRat rOld)
        (sR := -prodR) (E_L := SpOld) (E_R := -prodR) (A_L := PabsOld) (A_R := prodR.abs)
        (s := f64ValRat rNew) (Rat.le_of_lt u64_pos) hPnn (rat_abs_nonneg prodR) hSpAbs
        (by rw [rat_abs_neg]; exact Rat.le_refl) hsumOld
        (by rw [ratPow_zero, show -prodR - -prodR = 0 by grind, rat_abs_eq]; simp; grind)
        (by rw [show f64ValRat rOld + -prodR = f64ValRat rOld - prodR by grind]; exact hsubErr)
      rw [Nat.max_eq_left (Nat.zero_le _), show SpOld + -prodR = SpOld - prodR by grind] at hc
      exact hc
    have habsNew : ratPow (1 - u64) (nnz + 1) * (PabsOld + prodR.abs) ≤ f64ValRat aNew := by
      have hc := pureRelAbsAdd_combine (dL := nnz) (dR := 0) (aL := f64ValRat aOld)
        (aR := prodR.abs) (A_L := PabsOld) (A_R := prodR.abs) (a := f64ValRat aNew)
        (Rat.le_of_lt u64_pos) u64_le_one hPnn (rat_abs_nonneg prodR) habsOld
        (by rw [ratPow_zero]; grind) haddErr
      rw [Nat.max_eq_left (Nat.zero_le _)] at hc
      exact hc
    have hprodNew : ((SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit)).abs ≤
        (u64 / (1 - u64)) * (PabsOld + prodR.abs) +
        (((nnz + 1 : Nat) : Rat) / (1 - u64)) * eta64 := by
      have hmix := fmul_mixedRnErr hxF hbF (hpEq ▸ hpF)
      have hinv := mixedRnErr_inv_bound (Rat.le_of_lt u64_pos) u64_lt_one hmix
      have htri := rat_abs_add_le (SpOld - exactOld) (-(prodR - f64ValRat xBit * f64ValRat bBit))
      rw [rat_abs_neg,
        show SpOld - exactOld + -(prodR - f64ValRat xBit * f64ValRat bBit) =
          (SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit) by grind] at htri
      have hden : 1 - u64 ≠ 0 := by have := u64_lt_one; grind
      rw [Rat.natCast_add]
      change ((SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit)).abs ≤ _
      dsimp only [prodR] at htri hinv ⊢
      grind
    exact ⟨haNewNN, hsumNew, habsNew, hprodNew⟩

public theorem primalResRowState_zero_eq {rBit aBit : BitVec 64} {exactR : Rat}
    (h : PrimalResRowState rBit aBit 0 exactR)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true) :
    f64ValRat rBit = exactR ∧
    exactR.abs = f64ValRat (rBit &&& ivAbsMask) ∧
    ratSq exactR = ratSq (f64ValRat (rBit &&& ivAbsMask)) := by
  rcases h with ⟨Sp, Pabs, _, _, h0, hfin⟩
  have hsp : Sp = exactR := h0 rfl
  obtain ⟨_, hsum, _, _⟩ := hfin ⟨hrF, haF⟩
  rw [hsp, ratPow_zero, show (1 : Rat) - 1 = 0 by grind,
    show (0 : Rat) * Pabs = 0 by grind] at hsum
  have heq : f64ValRat rBit = exactR := by
    rw [rat_abs_le_iff] at hsum; grind
  refine ⟨heq, ?_, ?_⟩
  · rw [ivAbsMask, f64ValRat_fabs, heq]
  · rw [ivAbsMask, f64ValRat_fabs, heq, rat_abs_sq]

public theorem primalResRowState_rump_upper {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnzMax : nnz + 1 < 2 ^ 51)
    {rBit aBit ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_hi : BitVec 64}
    {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hdenPos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hetaHi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat aBit + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : (f64ValRat rBit).abs + f64ValRat err_i ≤ f64ValRat r_abs_hi) :
    exactR.abs ≤ f64ValRat r_abs_hi ∧ ratSq exactR ≤ ratSq (f64ValRat r_abs_hi) := by
  rcases hRow with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hrF, haF⟩
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) u64_le_one nnz
  have habsLin : (1 - (nnz : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  exact bwen_primal_res_rump_enclosure hnnz1 hnnzMax hPnn haNN hsum habsLin hprod
    hku h2ku hden hdenPos hcoeff hetaHi herr hrabs

public theorem primalResRowState_rump_lower {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnzMax : nnz + 1 < 2 ^ 51)
    {rBit aBit ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_lo : BitVec 64}
    {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hdenPos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hetaHi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat aBit + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : f64ValRat r_abs_lo ≤ (f64ValRat rBit).abs - f64ValRat err_i) :
    f64ValRat r_abs_lo ≤ exactR.abs ∧
    (0 ≤ f64ValRat r_abs_lo → ratSq (f64ValRat r_abs_lo) ≤ ratSq exactR) := by
  rcases hRow with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hrF, haF⟩
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) u64_le_one nnz
  have habsLin : (1 - (nnz : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  exact bwen_primal_res_rump_lower hnnz1 hnnzMax hPnn haNN hsum habsLin hprod
    hku h2ku hden hdenPos hcoeff hetaHi herr hrabs

public theorem primalResOuterInv_of_init {P : UnifiedProb} {β : RVec P.p}
    {yWs rWs aWs : List (BitVec 64)}
    (hrL : rWs.length = P.n) (haL : aWs.length = P.n)
    (hY : ∀ i : Fin P.n, f64ValRat (yWs.getD i.val 0#64) = P.y i)
    (hInit : ∀ i : Fin P.n,
      rWs.getD i.val 0#64 = yWs.getD i.val 0#64 ∧
      aWs.getD i.val 0#64 = (yWs.getD i.val 0#64) &&& ivAbsMask) :
    PrimalResOuterInv P β 0 0 rWs aWs := by
  refine ⟨Nat.zero_le _, Nat.le_refl _, hrL, haL, fun i => ?_⟩
  rw [rangeSum_empty, show P.y i - 0 = P.y i by grind, ← hY i, (hInit i).1, (hInit i).2]
  exact primalResRowState_init (yWs.getD i.val 0#64)

public theorem primalResOuterInv_step_zero {P : UnifiedProb} {β : RVec P.p}
    {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hInv : PrimalResOuterInv P β j nnz rWs aWs)
    (hb0 : β ⟨j, hj⟩ = 0) :
    PrimalResOuterInv P β (j + 1) nnz rWs aWs := by
  rcases hInv with ⟨_, hnnzLe, hrL, haL, hrows⟩
  refine ⟨by omega, by omega, hrL, haL, fun i => ?_⟩
  rw [rangeSum_step (Nat.zero_le j) hj, hb0,
    show P.X i ⟨j, hj⟩ * 0 = 0 by grind,
    show rangeSum 0 j (fun c => P.X i c * β c) + 0 =
      rangeSum 0 j (fun c => P.X i c * β c) by grind]
  exact hrows i

public theorem primalResColInnerInv_of_outer {P : UnifiedProb} {β : RVec P.p}
    {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hInv : PrimalResOuterInv P β j nnz rWs aWs) :
    PrimalResColInnerInv P β j nnz 0 rWs aWs := by
  rcases hInv with ⟨_, _, hrL, haL, hrows⟩
  refine ⟨hrL, haL, fun i => ?_⟩
  simp only [Nat.not_lt_zero, ↓reduceIte]
  exact hrows i

public theorem primalResColInnerInv_step1 {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rWs aWs : List (BitVec 64)}
    {xBit bBit pNew rNew aNew : BitVec 64}
    (hj : j < P.p) (hk : k < P.n)
    (hInv : PrimalResColInnerInv P β j nnz k rWs aWs)
    (hxVal : f64ValRat xBit = P.X ⟨k, hk⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD k 0#64)) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD k 0#64)) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResColInnerInv P β j nnz (k + 1) (rWs.set k rNew) (aWs.set k aNew) := by
  rcases hInv with ⟨hrL, haL, hrows⟩
  refine ⟨by simp [hrL], by simp [haL], fun i => ?_⟩
  by_cases hik : i.val = k
  · have hiEq : i = ⟨k, hk⟩ := Fin.ext hik
    subst hiEq
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [getD_set_self rWs k rNew 0#64 (by omega), getD_set_self aWs k aNew 0#64 (by omega)]
    have hprev := hrows ⟨k, hk⟩
    simp only [Nat.lt_irrefl, ↓reduceIte] at hprev
    have hstep := primalResRowState_step hprev hpRel hrRel haRel
    rw [hxVal, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj,
      show P.y ⟨k, hk⟩ - (rangeSum 0 j (fun c => P.X ⟨k, hk⟩ c * β c) +
        P.X ⟨k, hk⟩ ⟨j, hj⟩ * β ⟨j, hj⟩) =
        P.y ⟨k, hk⟩ - rangeSum 0 j (fun c => P.X ⟨k, hk⟩ c * β c) -
        P.X ⟨k, hk⟩ ⟨j, hj⟩ * β ⟨j, hj⟩ by grind]
    exact hstep
  · rw [getD_set_ne rWs k i.val rNew 0#64 hik, getD_set_ne aWs k i.val aNew 0#64 hik]
    have hprev := hrows i
    by_cases hlt : i.val < k
    · have hlt1 : i.val < k + 1 := by omega
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢
      exact hprev
    · have hlt1 : ¬(i.val < k + 1) := by omega
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢
      exact hprev

public theorem primalResColInnerInv_step4 {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rWs aWs : List (BitVec 64)}
    {x0 x1 x2 x3 bBit p0 p1 p2 p3 r0 r1 r2 r3 a0 a1 a2 a3 : BitVec 64}
    (hj : j < P.p) (hk3 : k + 3 < P.n)
    (hInv : PrimalResColInnerInv P β j nnz k rWs aWs)
    (hx0 : f64ValRat x0 = P.X ⟨k, by omega⟩ ⟨j, hj⟩)
    (hx1 : f64ValRat x1 = P.X ⟨k + 1, by omega⟩ ⟨j, hj⟩)
    (hx2 : f64ValRat x2 = P.X ⟨k + 2, by omega⟩ ⟨j, hj⟩)
    (hx3 : f64ValRat x3 = P.X ⟨k + 3, by omega⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x0) (unpackFloat .d bBit)) p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x1) (unpackFloat .d bBit)) p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2) (unpackFloat .d bBit)) p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x3) (unpackFloat .d bBit)) p3)
    (hr0 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD k 0#64)) (unpackFloat .d p0)) r0)
    (hr1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD (k + 1) 0#64)) (unpackFloat .d p1)) r1)
    (hr2 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD (k + 2) 0#64)) (unpackFloat .d p2)) r2)
    (hr3 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD (k + 3) 0#64)) (unpackFloat .d p3)) r3)
    (ha0 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD k 0#64)) (unpackFloat .d (p0 &&& ivAbsMask))) a0)
    (ha1 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD (k + 1) 0#64)) (unpackFloat .d (p1 &&& ivAbsMask))) a1)
    (ha2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD (k + 2) 0#64)) (unpackFloat .d (p2 &&& ivAbsMask))) a2)
    (ha3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD (k + 3) 0#64)) (unpackFloat .d (p3 &&& ivAbsMask))) a3) :
    PrimalResColInnerInv P β j nnz (k + 4)
      ((((rWs.set k r0).set (k + 1) r1).set (k + 2) r2).set (k + 3) r3)
      ((((aWs.set k a0).set (k + 1) a1).set (k + 2) a2).set (k + 3) a3) := by
  have h1 := primalResColInnerInv_step1 hj (by omega) hInv hx0 hbVal hp0 hr0 ha0
  have hr1' : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((rWs.set k r0).getD (k + 1) 0#64)) (unpackFloat .d p1)) r1 := by
    rwa [getD_set_ne rWs k (k + 1) r0 0#64 (by omega)]
  have ha1' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((aWs.set k a0).getD (k + 1) 0#64))
      (unpackFloat .d (p1 &&& ivAbsMask))) a1 := by
    rwa [getD_set_ne aWs k (k + 1) a0 0#64 (by omega)]
  have h2 := primalResColInnerInv_step1 hj (by omega) h1 hx1 hbVal hp1 hr1' ha1'
  have hr2' : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (((rWs.set k r0).set (k + 1) r1).getD (k + 2) 0#64))
      (unpackFloat .d p2)) r2 := by
    rwa [getD_set_ne _ (k + 1) (k + 2) r1 0#64 (by omega),
      getD_set_ne rWs k (k + 2) r0 0#64 (by omega)]
  have ha2' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (((aWs.set k a0).set (k + 1) a1).getD (k + 2) 0#64))
      (unpackFloat .d (p2 &&& ivAbsMask))) a2 := by
    rwa [getD_set_ne _ (k + 1) (k + 2) a1 0#64 (by omega),
      getD_set_ne aWs k (k + 2) a0 0#64 (by omega)]
  have h3 := primalResColInnerInv_step1 hj (by omega) h2 hx2 hbVal hp2 hr2' ha2'
  have hr3' : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((((rWs.set k r0).set (k + 1) r1).set (k + 2) r2).getD (k + 3) 0#64))
      (unpackFloat .d p3)) r3 := by
    rwa [getD_set_ne _ (k + 2) (k + 3) r2 0#64 (by omega),
      getD_set_ne _ (k + 1) (k + 3) r1 0#64 (by omega),
      getD_set_ne rWs k (k + 3) r0 0#64 (by omega)]
  have ha3' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((((aWs.set k a0).set (k + 1) a1).set (k + 2) a2).getD (k + 3) 0#64))
      (unpackFloat .d (p3 &&& ivAbsMask))) a3 := by
    rwa [getD_set_ne _ (k + 2) (k + 3) a2 0#64 (by omega),
      getD_set_ne _ (k + 1) (k + 3) a1 0#64 (by omega),
      getD_set_ne aWs k (k + 3) a0 0#64 (by omega)]
  exact primalResColInnerInv_step1 hj hk3 h3 hx3 hbVal hp3 hr3' ha3'

public theorem primalResOuterInv_of_col_done {P : UnifiedProb} {β : RVec P.p}
    {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hnnzLe : nnz ≤ j)
    (hCol : PrimalResColInnerInv P β j nnz P.n rWs aWs) :
    PrimalResOuterInv P β (j + 1) (nnz + 1) rWs aWs := by
  rcases hCol with ⟨hrL, haL, hrows⟩
  refine ⟨by omega, by omega, hrL, haL, fun i => ?_⟩
  have h := hrows i
  simp only [i.isLt, ↓reduceIte] at h
  exact h

public theorem primalResRowState_at_full {P : UnifiedProb} {β : RVec P.p}
    {nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hInv : PrimalResOuterInv P β P.p nnz rWs aWs) (i : Fin P.n) :
    PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz (P.res β i) := by
  have h := hInv.2.2.2.2 i
  rwa [rangeSum_full] at h

/-! ## 2. Pure Box-Feasibility, Fit-Term, Block-Penalty, & Join Helpers -/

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

private theorem loSat_of_fcmp_le {wLo bj : BitVec 64} {lo : Option Rat}
    (hdec : decodeLoBound wLo = some lo) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d wLo bj = true) : loSat lo (f64ValRat bj) := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite wLo = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    subst hdec; unfold loSat
    exact (fcmpLeaf_eq_rat_le hf hbF).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; subst hdec; trivial
    · cases hdec

private theorem hiSat_of_fcmp_le {wHi bj : BitVec 64} {hi : Option Rat}
    (hdec : decodeHiBound wHi = some hi) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d bj wHi = true) : hiSat hi (f64ValRat bj) := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite wHi = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    subst hdec; unfold hiSat
    exact (fcmpLeaf_eq_rat_le hbF hf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; subst hdec; trivial
    · cases hdec

private theorem finSum_prefix_step {m : Nat} (g : Nat) (hg : g < m)
    (f f' : Fin m → Rat) (hPrev : ∀ k : Fin m, k.val < g → f' k = f k) :
    finSum (fun k : Fin m => if k.val < g + 1 then f' k else 0) =
      finSum (fun k : Fin m => if k.val < g then f k else 0) + f' ⟨g, hg⟩ := by
  rw [← finSum_ite_eq ⟨g, hg⟩ (f' ⟨g, hg⟩), ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hkg : k = ⟨g, hg⟩
  · subst hkg; simp; grind
  · have hne : k.val ≠ g := fun h => hkg (Fin.ext h)
    by_cases hlt : k.val < g
    · simp [hlt, show k.val < g + 1 by omega, hkg, hPrev k hlt]; grind
    · simp [hlt, show ¬(k.val < g + 1) by omega, hkg]; grind

private theorem normBound_default (P : UnifiedProb) (β : RVec P.p) (g : Fin P.effNg) :
    let s := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
    0 ≤ s ∧ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq s := by
  dsimp only
  have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
    (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
  refine ⟨by grind, ?_⟩
  let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
  have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
  change a ≤ ratSq (a + 1); unfold ratSq; grind

private def PrimalRumpCoeffs (nnz : Nat) (coeff_hi eta_term_hi : BitVec 64) : Prop :=
  0 < nnz →
    ∃ ku_hi two_ku_hi denom_lo : BitVec 64,
      0 < f64ValRat denom_lo ∧
      ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi ∧
      2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi ∧
      f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi ∧
      (f64IsFinite coeff_hi = true → f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi) ∧
      (f64IsFinite eta_term_hi = true → (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)

private theorem primalFitRow_rump_step {nnz : Nat} (hnnz1 : 1 ≤ nnz) (hnnzMax : nnz + 1 < 2 ^ 51)
    {rBit aBit coeff_hi eta_term_hi ca err_i rAbsHi : BitVec 64} {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hCoeffs : PrimalRumpCoeffs nnz coeff_hi eta_term_hi)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hca : f64IsFinite ca = true → f64IsFinite coeff_hi = true ∧ f64IsFinite aBit = true ∧
      f64ValRat coeff_hi * f64ValRat aBit ≤ f64ValRat ca)
    (herr : f64IsFinite err_i = true → f64IsFinite ca = true ∧ f64IsFinite eta_term_hi = true ∧
      f64ValRat ca + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : f64IsFinite rAbsHi = true → f64IsFinite (rBit &&& ivAbsMask) = true ∧
      f64IsFinite err_i = true ∧
      f64ValRat (rBit &&& ivAbsMask) + f64ValRat err_i ≤ f64ValRat rAbsHi)
    (hrAbsF : f64IsFinite rAbsHi = true) :
    ratSq exactR ≤ ratSq (f64ValRat rAbsHi) := by
  obtain ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hku, h2ku, hden, hcoeff, heta⟩ :=
    hCoeffs (by omega)
  obtain ⟨_, herrF, hrabsLe⟩ := hrabs hrAbsF
  obtain ⟨hcaF, hetaF, herrLe⟩ := herr herrF
  obtain ⟨hcoeffF, _, hcaLe⟩ := hca hcaF
  rw [ivAbsMask, f64ValRat_fabs] at hrabsLe
  exact (primalResRowState_rump_upper hnnz1 hnnzMax hRow hrF haF hku h2ku hden hdenPos
    (hcoeff hcoeffF) (heta hetaF) (by grind) hrabsLe).2

private theorem primalFit_acc_step {P : UnifiedProb} {β : RVec P.p} {i : Nat} (hi : i < P.n)
    {r2Old rAbsHi sq r2New : BitVec 64}
    (hPrev : f64IsFinite r2Old = true →
      rangeSum 0 i (fun k => ratSq (P.res β k)) ≤ f64ValRat r2Old)
    (hRow : f64IsFinite rAbsHi = true → ratSq (P.res β ⟨i, hi⟩) ≤ ratSq (f64ValRat rAbsHi))
    (hsq : f64IsFinite sq = true → f64IsFinite rAbsHi = true ∧ f64IsFinite rAbsHi = true ∧
      f64ValRat rAbsHi * f64ValRat rAbsHi ≤ f64ValRat sq)
    (hadd : f64IsFinite r2New = true → f64IsFinite r2Old = true ∧ f64IsFinite sq = true ∧
      f64ValRat r2Old + f64ValRat sq ≤ f64ValRat r2New)
    (hNewF : f64IsFinite r2New = true) :
    rangeSum 0 (i + 1) (fun k => ratSq (P.res β k)) ≤ f64ValRat r2New := by
  obtain ⟨hr2OldF, hsqF, haddLe⟩ := hadd hNewF
  obtain ⟨hrAbsF, _, hsqLe⟩ := hsq hsqF
  have h1 := hPrev hr2OldF
  have h2 := hRow hrAbsF
  have hsqLe' : ratSq (f64ValRat rAbsHi) ≤ f64ValRat sq := hsqLe
  rw [rangeSum_step (Nat.zero_le i) hi]; grind

private theorem primalResColInnerInv_step4_pk {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rW aW pr0 pr1 pr2 pr3 pa0 pa1 pa2 pa3 : List (BitVec 64)}
    {x0 x1 x2 x3 bBit p0 p1 p2 p3 r0 r1 r2 r3 a0 a1 a2 a3 : BitVec 64}
    (hj : j < P.p) (hk3 : k + 3 < P.n)
    (hInv : PrimalResColInnerInv P β j nnz k rW aW)
    (hx0 : f64ValRat x0 = P.X ⟨k, by omega⟩ ⟨j, hj⟩)
    (hx1 : f64ValRat x1 = P.X ⟨k + 1, by omega⟩ ⟨j, hj⟩)
    (hx2 : f64ValRat x2 = P.X ⟨k + 2, by omega⟩ ⟨j, hj⟩)
    (hx3 : f64ValRat x3 = P.X ⟨k + 3, by omega⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x0) (unpackFloat .d bBit)) p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x1) (unpackFloat .d bBit)) p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2) (unpackFloat .d bBit)) p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x3) (unpackFloat .d bBit)) p3)
    (hpr0 : pr0 = rW.set k r0) (hpr1 : pr1 = pr0.set (k + 1) r1)
    (hpr2 : pr2 = pr1.set (k + 2) r2) (hpr3 : pr3 = pr2.set (k + 3) r3)
    (hpa0 : pa0 = aW.set k a0) (hpa1 : pa1 = pa0.set (k + 1) a1)
    (hpa2 : pa2 = pa1.set (k + 2) a2) (hpa3 : pa3 = pa2.set (k + 3) a3)
    (hr0 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rW[k]'(by have := hInv.1; omega))) (unpackFloat .d p0)) r0)
    (hr1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((rW.set k r0)[k + 1]'(by have := hInv.1; simp; omega)))
      (unpackFloat .d p1)) r1)
    (hr2 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr0.set (k + 1) r1)[k + 2]'(by have := hInv.1; simp [hpr0]; omega)))
      (unpackFloat .d p2)) r2)
    (hr3 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr1.set (k + 2) r2)[k + 3]'(by have := hInv.1; simp [hpr1, hpr0]; omega)))
      (unpackFloat .d p3)) r3)
    (ha0 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aW[k]'(by have := hInv.2.1; omega)))
      (unpackFloat .d (p0 &&& ivAbsMask))) a0)
    (ha1 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((aW.set k a0)[k + 1]'(by have := hInv.2.1; simp; omega)))
      (unpackFloat .d (p1 &&& ivAbsMask))) a1)
    (ha2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa0.set (k + 1) a1)[k + 2]'(by have := hInv.2.1; simp [hpa0]; omega)))
      (unpackFloat .d (p2 &&& ivAbsMask))) a2)
    (ha3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa1.set (k + 2) a2)[k + 3]'(by have := hInv.2.1; simp [hpa1, hpa0]; omega)))
      (unpackFloat .d (p3 &&& ivAbsMask))) a3) :
    PrimalResColInnerInv P β j nnz (k + 4) pr3 pa3 := by
  have hrL := hInv.1; have haL := hInv.2.1
  subst hpr3 hpr2 hpr1 hpr0 hpa3 hpa2 hpa1 hpa0
  rw [getElem_eq_getD rW 0#64 (by omega) rfl] at hr0
  rw [List.getElem_set_ne (by omega), getElem_eq_getD rW 0#64 (by omega) rfl] at hr1
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    getElem_eq_getD rW 0#64 (by omega) rfl] at hr2
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    List.getElem_set_ne (by omega), getElem_eq_getD rW 0#64 (by omega) rfl] at hr3
  rw [getElem_eq_getD aW 0#64 (by omega) rfl] at ha0
  rw [List.getElem_set_ne (by omega), getElem_eq_getD aW 0#64 (by omega) rfl] at ha1
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    getElem_eq_getD aW 0#64 (by omega) rfl] at ha2
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    List.getElem_set_ne (by omega), getElem_eq_getD aW 0#64 (by omega) rfl] at ha3
  exact primalResColInnerInv_step4 hj hk3 hInv hx0 hx1 hx2 hx3 hbVal
    hp0 hp1 hp2 hp3 hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3

private theorem primalCoordL1_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lpBit bjBit prod reg0 reg1 : BitVec 64}
    (hbPos : 0 < f64ValRat bjBit) (hbEq : f64ValRat bjBit = β c)
    (hlpEq : f64ValRat lpBit = P.lamPos c)
    (hprod : f64IsFinite prod = true → f64IsFinite lpBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat lpBit * f64ValRat bjBit ≤ f64ValRat prod)
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg0 + f64ValRat prod ≤ f64ValRat reg1)
    (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg0 = true ∧
    f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) ≤
      f64ValRat reg1 := by
  obtain ⟨h0F, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [hlpEq, hbEq] at hpLe
  rw [hbEq] at hbPos
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  have h1 : 0 ≤ β c := by grind
  have h2 : ¬(β c ≤ 0) := by grind
  simp only [h1, h2, ↓reduceIte]; grind

private theorem primalCoordL1_neg {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lnBit bjBit prod reg0 reg1 : BitVec 64}
    (hbNeg : f64ValRat bjBit < 0) (hbEq : f64ValRat bjBit = β c)
    (hlnEq : f64ValRat lnBit = P.lamNeg c)
    (hprod : f64IsFinite prod = true →
      f64IsFinite lnBit = true ∧ f64IsFinite (bjBit ^^^ 0x8000000000000000#64) = true ∧
      f64ValRat lnBit * f64ValRat (bjBit ^^^ 0x8000000000000000#64) ≤ f64ValRat prod)
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg0 + f64ValRat prod ≤ f64ValRat reg1)
    (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg0 = true ∧
    f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) ≤
      f64ValRat reg1 := by
  obtain ⟨h0F, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [f64ValRat_neg, hlnEq, hbEq] at hpLe
  rw [hbEq] at hbNeg
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  have h1 : ¬(0 ≤ β c) := by grind
  have h2 : β c ≤ 0 := by grind
  simp only [h1, h2, ↓reduceIte]; grind

private theorem primalCoordL1_zero {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    (hp0 : 0 < β c → P.lamPos c = 0) (hn0 : β c < 0 → P.lamNeg c = 0) :
    P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) = 0 := by
  unfold ratPosPart ratNegPart
  by_cases hgt : 0 < β c
  · have h1 : 0 ≤ β c := by grind
    have h2 : ¬(β c ≤ 0) := by grind
    simp only [h1, h2, ↓reduceIte, hp0 hgt]; grind
  · by_cases hlt : β c < 0
    · have h1 : ¬(0 ≤ β c) := by grind
      have h2 : β c ≤ 0 := by grind
      simp only [h1, h2, ↓reduceIte, hn0 hlt]; grind
    · have h0 : β c = 0 := by grind
      simp [h0]; grind

private theorem primalCoordRho_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {rhoBit bjBit b2 rb2 halfRb2 reg1 reg2 : BitVec 64}
    (hbEq : f64ValRat bjBit = β c) (hrhoEq : f64ValRat rhoBit = P.rho c)
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat bjBit * f64ValRat bjBit ≤ f64ValRat b2)
    (hrb2 : f64IsFinite rb2 = true → f64IsFinite rhoBit = true ∧ f64IsFinite b2 = true ∧
      f64ValRat rhoBit * f64ValRat b2 ≤ f64ValRat rb2)
    (hhalf : f64IsFinite halfRb2 = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite rb2 = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat rb2 ≤ f64ValRat halfRb2)
    (hadd : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧ f64IsFinite halfRb2 = true ∧
      f64ValRat reg1 + f64ValRat halfRb2 ≤ f64ValRat reg2)
    (h2F : f64IsFinite reg2 = true) :
    f64IsFinite reg1 = true ∧
    f64ValRat reg1 + (P.rho c / 2) * ratSq (β c) ≤ f64ValRat reg2 := by
  obtain ⟨h1F, hhrF, haddLe⟩ := hadd h2F
  obtain ⟨_, hrbF, hhalfLe⟩ := hhalf hhrF
  obtain ⟨_, hb2F, hrbLe⟩ := hrb2 hrbF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  rw [f64ValRat_half] at hhalfLe
  rw [hrhoEq] at hrbLe
  rw [hbEq] at hb2Le
  have h1 := Rat.mul_le_mul_of_nonneg_left hb2Le (P.hrho c)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show P.rho c * (β c * β c) ≤ f64ValRat rb2 by grind)
    hhalfNN
  refine ⟨h1F, ?_⟩
  unfold ratSq; grind

private theorem primalGroupBlock_elitist {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l1Hi l1Sq gwL1Sq halfGw regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .elitist) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64IsFinite regMid = true →
      f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hl1 : f64IsFinite l1Hi = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ f64ValRat l1Hi)
    (hl1Sq : f64IsFinite l1Sq = true → f64IsFinite l1Hi = true ∧ f64IsFinite l1Hi = true ∧
      f64ValRat l1Hi * f64ValRat l1Hi ≤ f64ValRat l1Sq)
    (hgwSq : f64IsFinite gwL1Sq = true → f64IsFinite gwBit = true ∧ f64IsFinite l1Sq = true ∧
      f64ValRat gwBit * f64ValRat l1Sq ≤ f64ValRat gwL1Sq)
    (hhalf : f64IsFinite halfGw = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite gwL1Sq = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat gwL1Sq ≤ f64ValRat halfGw)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite halfGw = true ∧
      f64ValRat regMid + f64ValRat halfGw ≤ f64ValRat regAfter)
    (hAfterF : f64IsFinite regAfter = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regAfter := by
  obtain ⟨hMidF, hHalfF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hGwSqF, hhalfLe⟩ := hhalf hHalfF
  obtain ⟨_, hL1SqF, hgwLe⟩ := hgwSq hGwSqF
  obtain ⟨hL1F, _, hl1SqLe⟩ := hl1Sq hL1SqF
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  have hl1Le := hl1 hL1F
  have hl1NN : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) :=
    rangeSum_nonneg fun c _ _ => rat_abs_nonneg (β c)
  have hSqLe : ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) ≤ f64ValRat l1Sq := by
    have h1 := rat_sq_le_sq_of_abs_le (a := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
      (b := f64ValRat l1Hi)
      (by rw [rat_abs_eq, rat_abs_eq]; simp [hl1NN, show 0 ≤ f64ValRat l1Hi by grind]; exact hl1Le)
    unfold ratSq at h1 ⊢; grind
  rw [hgwEq] at hgwLe; rw [f64ValRat_half] at hhalfLe
  have h1 := Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight gF)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (show P.gWeight gF * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) ≤
      f64ValRat gwL1Sq by grind) hhalfNN
  obtain ⟨hs0, hsSq⟩ := normBound_default P β gF
  refine ⟨hStartF, _, hs0, hsSq, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind]; grind

private theorem primalGroupBlock_sgl {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l2sqHi sqBit gwSq regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .groupSgl) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64IsFinite regMid = true →
      f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hl2 : f64IsFinite l2sqHi = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi)
    (hsq : f64IsFinite sqBit = true → f64IsFinite l2sqHi = true ∧ 0 ≤ f64ValRat l2sqHi ∧
      0 ≤ f64ValRat sqBit ∧ f64ValRat l2sqHi ≤ ratSq (f64ValRat sqBit))
    (hgw : f64IsFinite gwSq = true → f64IsFinite gwBit = true ∧ f64IsFinite sqBit = true ∧
      f64ValRat gwBit * f64ValRat sqBit ≤ f64ValRat gwSq)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite gwSq = true ∧
      f64ValRat regMid + f64ValRat gwSq ≤ f64ValRat regAfter)
    (hAfterF : f64IsFinite regAfter = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regAfter := by
  obtain ⟨hMidF, hGwF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hSqF, hgwLe⟩ := hgw hGwF
  obtain ⟨hL2F, _, hSqNN, hL2Sq⟩ := hsq hSqF
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  have hl2Le := hl2 hL2F
  rw [hgwEq] at hgwLe
  refine ⟨hStartF, f64ValRat sqBit, hSqNN, by grind, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind]; grind

private theorem primalGroupBlock_none {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {regStart regMid : BitVec 64}
    (hNone : P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (hBase : f64IsFinite regMid = true →
      f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hMidF : f64IsFinite regMid = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regMid := by
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  obtain ⟨hs0, hsSq⟩ := normBound_default P β gF
  refine ⟨hStartF, _, hs0, hsSq, ?_⟩
  unfold UnifiedProb.blockPen
  rcases hNone with hk | hw
  · rw [hk]; exact hBaseLe
  · cases P.gKind gF <;> simp only [hw] <;> grind

private theorem bwen_gkind_decode_cases {kd : BitVec 32} {kind : BlockKind}
    (hdec : decodeBlockKind kd.toNat = some kind) :
    (kd = 1#32 ↔ kind = .elitist) ∧ (kd = 2#32 ↔ kind = .groupSgl) ∧
    (kd ≠ 1#32 → kd ≠ 2#32 → kind = .bwen) := by
  unfold decodeBlockKind at hdec
  match h : kd.toNat with
  | 0 =>
    rw [h] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
    have hkd : kd = 0#32 := BitVec.eq_of_toNat_eq h
    subst hkd; decide
  | 1 =>
    rw [h] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
    have hkd : kd = 1#32 := BitVec.eq_of_toNat_eq h
    subst hkd; decide
  | 2 =>
    rw [h] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
    have hkd : kd = 2#32 := BitVec.eq_of_toNat_eq h
    subst hkd; decide
  | _ + 3 => rw [h] at hdec; cases hdec

private theorem fcmp_gt_zero_false_of_nonneg {w : BitVec 64} {v : Rat}
    (hF : f64IsFinite w = true) (hV : f64ValRat w = v) (hNN : 0 ≤ v)
    (hcf : fcmpLeaf .gt .d w 0#64 = false) : v = 0 := by
  by_cases h0 : v = 0
  · exact h0
  · exfalso
    have hpos : 0 < f64ValRat w := by rw [hV]; grind
    exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_gt_zero_iff hF).mpr hpos))

private theorem bv64_measure_sub1 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 ∧ (x + 1).toNat ≤ n ∧ n - (x + 1).toNat < n - x.toNat := by
  have h1 := bv64_add1_toNat x (by omega)
  exact ⟨h1, by rw [h1]; omega, by rw [h1]; omega⟩

private theorem bv64_measure_sub4 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n - n % 4) (hmod : x.toNat % 4 = 0) (hn : n < 2 ^ 64) :
    (x + 4).toNat = x.toNat + 4 ∧ x.toNat + 3 < n ∧
    (n - n % 4) - (x + 4).toNat < (n - n % 4) - x.toNat ∧
    (x + 4).toNat ≤ n - n % 4 ∧ (x + 4).toNat % 4 = 0 := by
  have h4 := bv64_add_toNat x 4 (by change x.toNat + 4 < 2 ^ 64; omega)
  have h4c : (4 : BitVec 64).toNat = 4 := rfl
  rw [h4c] at h4
  exact ⟨h4, by omega, by rw [h4]; omega, by rw [h4]; omega, by rw [h4]; omega⟩

private theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬a < b) : a = b := by
  omega

private theorem primalFit_finish {P : UnifiedProb} {β : RVec P.p} {r2_hi fit_hi : BitVec 64}
    (hr2Inv : f64IsFinite r2_hi = true →
      rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi)
    (hfitHi : f64IsFinite fit_hi = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite r2_hi = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat r2_hi ≤ f64ValRat fit_hi)
    (hfitF : f64IsFinite fit_hi = true) :
    (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi := by
  obtain ⟨_, hr2F, hmulLe⟩ := hfitHi hfitF
  have hr2Bd := hr2Inv hr2F
  rw [rangeSum_full] at hr2Bd
  rw [f64ValRat_half] at hmulLe
  unfold normSq; grind

private theorem primalL1_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l1Old l1New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64IsFinite l1Old = true → rangeSum g0 j (fun c => (β c).abs) ≤ f64ValRat l1Old)
    (hadd : f64IsFinite l1New = true →
      f64IsFinite l1Old = true ∧ f64IsFinite (bjBit &&& 0x7FFFFFFFFFFFFFFF#64) = true ∧
      f64ValRat l1Old + f64ValRat (bjBit &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat l1New)
    (hNewF : f64IsFinite l1New = true) :
    rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ f64ValRat l1New := by
  obtain ⟨hOldF, _, haddLe⟩ := hadd hNewF
  have hp := hPrev hOldF
  rw [f64ValRat_fabs, hbjV] at haddLe
  rw [rangeSum_step hg0 hj]; grind

private theorem primalL2_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l2Old b2 l2New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64IsFinite l2Old = true → rangeSum g0 j (fun c => ratSq (β c)) ≤ f64ValRat l2Old)
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat bjBit * f64ValRat bjBit ≤ f64ValRat b2)
    (hadd : f64IsFinite l2New = true → f64IsFinite l2Old = true ∧ f64IsFinite b2 = true ∧
      f64ValRat l2Old + f64ValRat b2 ≤ f64ValRat l2New)
    (hNewF : f64IsFinite l2New = true) :
    rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2New := by
  obtain ⟨hOldF, hb2F, haddLe⟩ := hadd hNewF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  have hp := hPrev hOldF
  rw [hbjV] at hb2Le
  have hb2Le' : ratSq (β ⟨j, hj⟩) ≤ f64ValRat b2 := hb2Le
  rw [rangeSum_step hg0 hj]; grind

private theorem primalLoop5a_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {regStart regC reg1 reg2 : BitVec 64}
    (hregC : f64IsFinite regC = true → f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum g0 j (fun c => P.penCoord c (β c)) ≤ f64ValRat regC)
    (hreg1 : f64IsFinite reg1 = true → f64IsFinite regC = true ∧
      f64ValRat regC + (P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) +
        P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩)) ≤ f64ValRat reg1)
    (hreg2 : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧
      f64ValRat reg1 + (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩) ≤ f64ValRat reg2)
    (h2F : f64IsFinite reg2 = true) :
    f64IsFinite regStart = true ∧
    f64ValRat regStart + rangeSum g0 (j + 1) (fun c => P.penCoord c (β c)) ≤ f64ValRat reg2 := by
  obtain ⟨h1F, hle2⟩ := hreg2 h2F
  obtain ⟨hCF, hle1⟩ := hreg1 h1F
  obtain ⟨hSF, hle0⟩ := hregC hCF
  rw [rangeSum_step hg0 hj]
  have hpen : P.penCoord ⟨j, hj⟩ (β ⟨j, hj⟩) =
      P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) + P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩) +
      (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩) := rfl
  rw [hpen]; exact ⟨hSF, by grind⟩

private theorem primalLoop5_step {P : UnifiedProb} {β : RVec P.p} {g : Nat} (hg : g < P.effNg)
    {reg_hi regAfter : BitVec 64}
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g →
          0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sβ k) else 0) ≤
          f64ValRat reg_hi)
    (hBlk : f64IsFinite regAfter = true →
      f64IsFinite reg_hi = true ∧
      ∃ s_g : Rat, 0 ≤ s_g ∧
        rangeSum (P.g0 ⟨g, hg⟩) (P.g1 ⟨g, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
        f64ValRat reg_hi + P.blockPen ⟨g, hg⟩ β s_g ≤ f64ValRat regAfter)
    (hAF : f64IsFinite regAfter = true) :
    ∃ sβ' : Fin P.effNg → Rat,
      (∀ k : Fin P.effNg, k.val < g + 1 →
        0 ≤ sβ' k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ' k)) ∧
      finSum (fun k : Fin P.effNg => if k.val < g + 1 then P.blockPen k β (sβ' k) else 0) ≤
        f64ValRat regAfter := by
  obtain ⟨hRegF, s_g, hs0, hsSq, hBlkLe⟩ := hBlk hAF
  obtain ⟨sβ, hsPrev, hSumPrev⟩ := hregInv hRegF
  let sβ' : Fin P.effNg → Rat := fun k => if k.val = g then s_g else sβ k
  refine ⟨sβ', fun k hk => ?_, ?_⟩
  · dsimp only [sβ']
    by_cases hkg : k.val = g
    · have hkEq : k = ⟨g, hg⟩ := Fin.ext hkg; subst hkEq
      simp only [↓reduceIte]; exact ⟨hs0, hsSq⟩
    · simp only [hkg, ↓reduceIte]; exact hsPrev k (by omega)
  · rw [finSum_prefix_step g hg (fun k => P.blockPen k β (sβ k))
      (fun k => P.blockPen k β (sβ' k))
      (fun k hk => by
        dsimp only [sβ']
        have hne : k.val ≠ g := by omega
        simp only [hne, ↓reduceIte])]
    have hSelf : sβ' ⟨g, hg⟩ = s_g := by dsimp only [sβ']; simp
    rw [hSelf]; grind

private theorem primalFinal_obj {P : UnifiedProb} {β : RVec P.p} {fit_hi reg_hi pHi : BitVec 64}
    (hFitBd : f64IsFinite fit_hi = true → (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi)
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < P.effNg →
          0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < P.effNg then P.blockPen k β (sβ k) else 0) ≤
          f64ValRat reg_hi)
    (hpHi : f64IsFinite pHi = true → f64IsFinite fit_hi = true ∧ f64IsFinite reg_hi = true ∧
      f64ValRat fit_hi + f64ValRat reg_hi ≤ f64ValRat pHi)
    (hpHiF : f64IsFinite pHi = true) :
    ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi := by
  obtain ⟨hfitF, hregF, haddLe⟩ := hpHi hpHiF
  have hFitLe := hFitBd hfitF
  obtain ⟨sβ, hsAll, hRegLe⟩ := hregInv hregF
  have hFull : finSum (fun k : Fin P.effNg =>
      if k.val < P.effNg then P.blockPen k β (sβ k) else 0) =
      finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) :=
    finSum_congr fun k => by simp [k.isLt]
  rw [hFull] at hRegLe
  exact ⟨sβ, fun k => hsAll k k.isLt, by unfold UnifiedProb.unifiedObj; grind⟩

private theorem primalCoordRho_zero_of_ne {bjBit : BitVec 64} {v rho : Rat}
    (hbF : f64IsFinite bjBit = true) (hbV : f64ValRat bjBit = v)
    (hcf : fcmpLeaf .ne .d bjBit 0#64 = false) : (rho / 2) * ratSq v = 0 := by
  have hv0 : v = 0 := by
    by_cases h0 : v = 0
    · exact h0
    · exfalso; exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_ne_zero_iff hbF).mpr (hbV ▸ h0)))
  rw [hv0]; unfold ratSq; grind

private theorem primalCoordRho_zero_of_rho0 {v rho : Rat} (h : rho = 0) :
    (rho / 2) * ratSq v = 0 := by
  rw [h]; grind

private theorem primalGroupBlock_none_of_not_el {P : UnifiedProb} (gF : Fin P.effNg)
    {kd : BitVec 32} {gw : BitVec 64}
    (hgwV : f64ValRat gw = P.gWeight gF)
    (hBwOf : kd ≠ 1#32 → kd ≠ 2#32 → P.gKind gF = .bwen)
    (hNotEl : ¬(kd = 1#32 ∧ 0 < f64ValRat gw)) (hNot2 : kd ≠ 2#32) :
    P.gKind gF = .bwen ∨ P.gWeight gF = 0 := by
  by_cases h1 : kd = 1#32
  · right
    have hle : f64ValRat gw ≤ 0 := by
      by_cases hp : 0 < f64ValRat gw
      · exact absurd ⟨h1, hp⟩ hNotEl
      · grind
    have := P.hgWeight gF; grind
  · left; exact hBwOf h1 hNot2

private theorem primal_effNg_lt64 (P : UnifiedProb) : P.effNg < 2 ^ 64 := by
  unfold UnifiedProb.effNg; have := P.hng; have := P.hp.2; unfold bwenMaxDim at this
  split <;> omega

/-! ## 3. FrameCalc WP Proof for `bwen_primal_upper` -/

set_option maxHeartbeats 1200000 in
/-- `bwen_primal_upper` satisfies `bwenPrimalUpperSpec` with zero `sorry`. -/
public theorem bwen_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, w2nWs, out0, R, hm, hVal, hbetaL, hw2nL, hQ⟩
  unfold Func.wp bwen_primal_upper_body
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  rcases hVal with ⟨hPn, hPp, hPng, _, _, _, _, _, _, _, _,
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL, hX, hY, hC, hGpos, hGzero⟩
  have hn1 : 1 ≤ P.n := P.hn.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hp1 : 1 ≤ P.p := P.hp.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hngLe : P.ng ≤ P.p := P.hng
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPnLt64 : P.n < 2 ^ 64 := by omega
  have hPpLt64 : P.p < 2 ^ 64 := by omega
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  let rWs0 : List (BitVec 64) := w2nWs.take P.n
  let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le (by omega)
  have haWs0L : aWs0.length = P.n := by simp [aWs0, hw2nL]; omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws
  have hmUnf0 :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        grpMem ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs0 ⋆ array64 (work2nPtr + ps.n * 8#64) aWs0 ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n (by omega),
      (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
    exact sep_cast hm (by dsimp only [grpMem, rWs0, aWs0]; ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
      have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
        (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
      have hmUnf := hmUnf0; clear hmUnf0
      have hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (errC : BitVec 64) (m' : Mem 64),
          rWs.length = P.n → aWs.length = P.n →
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            grpMem ⋆ array64 betaPtr betaWs ⋆
            array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
            array64 outPtr [out0.D_lo, ivPInfBits, out0.gap_hi, out0.rad_hi,
              out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, errC] ⋆ R) m' →
          Q (false, ()) m' := by
        intro rWs aWs errC m' hrL haL hm'
        refine hQ false (rWs ++ aWs) { out0 with P_hi := ivPInfBits, errCode := errC } m'
          (by simp [hrL, haL]; omega) ?_ (fun h => nomatch h)
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by dsimp only [grpMem]; ac_rfl)
      have hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
          rWs.length = P.n → aWs.length = P.n →
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            grpMem ⋆ array64 betaPtr betaWs ⋆
            array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
            array64 outPtr [out0.D_lo, pHi, out0.gap_hi, out0.rad_hi,
              out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) m' →
          (f64IsFinite pHi = true ∧
            (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
            P.BoxFeas β ∧
            ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi) →
          Q (true, ()) m' := by
        intro rWs aWs pHi m' hrL haL hm' hres
        refine hQ true (rWs ++ aWs) { out0 with P_hi := pHi } m'
          (by simp [hrL, haL]; omega) ?_ (fun _ => hres)
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by dsimp only [grpMem]; ac_rfl)
      -- Loop 1: verify finiteness + box feasibility of `beta[0..p)`
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ P.p ∧
          ∀ c : Fin P.p, c.val < j.toNat →
            f64IsFinite (betaWs.getD c.val 0#64) = true ∧
            loSat (P.lo c) (β c) ∧ hiSat (P.hi c) (β c))
        (fun (j, ()) => P.p - j.toNat)
        (fun Jb hJb => ?_) (fun Jb (j, ()) hinvB ihB => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      rcases hinvB with ⟨hjLe, hfeas⟩
      sym =>
        fsteps_nogrp
        · -- Loop 1 body: `if (!iv_is_finite(bj) || !(lo <= bj && bj <= hi))`
          fstep
          ftactic =>
            have hjLt : j.toNat < P.p := by omega
            have hRetJ : J () mem := by
              apply hJ () mem
              sym =>
                fsteps
                tactic =>
                  dsimp only [ivPInfBits, bwenErrPrimalInfeas] at hRetFalse ⊢
                  exact hRetFalse rWs0 aWs0 2#64 _ hrWs0L haWs0L (by framecalc)
            clear hJ
            sym =>
              fsteps
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic =>
                  have hj1 := bv64_add1_toNat j (by omega)
                  refine ⟨by rw [hj1]; omega, fun c hc => ?_⟩
                  rw [hj1] at hc
                  by_cases hcj : c.val = j.toNat
                  · have hcEq : c = ⟨j.toNat, hjLt⟩ := Fin.ext hcj; subst hcEq
                    have hgb : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                      getElem_eq_getD betaWs 0#64 (by omega) rfl
                    have hglo : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                      getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                    have hghi : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                      getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                    have hbf : f64IsFinite (betaWs.getD j.toNat 0#64) = true := by
                      rw [← hgb]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hlo : loSat (P.lo ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) := by
                      have hle : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64)
                          (betaWs.getD j.toNat 0#64) = true := by rw [← hglo, ← hgb]; assumption
                      exact loSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.1 hbf hle
                    have hhi : hiSat (P.hi ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) := by
                      have hle : fcmpLeaf .le .d (betaWs.getD j.toNat 0#64)
                          (pb.hiWs.getD j.toNat 0#64) = true := by rw [← hghi, ← hgb]; assumption
                      exact hiSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.2 hbf hle
                    exact ⟨hbf, hlo, hhi⟩
                  · exact hfeas c (by omega)
        -- Exit Loop 1 (`j = P.p`): Loop 2 initializes `r_hat[i] = y[i]`, `abs_hat[i] = |y[i]|`
        ftactic =>
          have hBoxFeas : P.BoxFeas β := fun c => (hfeas c (by omega)).2
          have hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true :=
            fun c => (hfeas c (by omega)).1
          obtain ⟨R_l2, hRl2Def⟩ : ∃ R_l2 : Mem 64 → Prop,
              R_l2 = (array64 ps.pX pb.xWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                grpMem ⋆ array64 betaPtr betaWs ⋆
                array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
                  out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
                R) := ⟨_, rfl⟩
          have hmL2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆ R_l2) mem := by
            rw [hRl2Def]; exact sep_cast hmUnf (by ac_rfl)
          clear hmUnf
          refine wp_loop_inv_mu (ts := [i64])
            (fun (i, ()) ml => i.toNat ≤ P.n ∧
              ∃ rWs aWs : List (BitVec 64),
                rWs.length = P.n ∧ aWs.length = P.n ∧
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                    ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                    ps.pGroupW] ⋆
                  array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l2) ml ∧
                ∀ k : Fin P.n, k.val < i.toNat →
                  rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
                  aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
            (fun (i, ()) => P.n - i.toNat)
            (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml hinv2 ih2 => ?_)
          · sym =>
              fsteps
              tactic =>
                exact ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmL2, fun _ h => by simp at h⟩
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
                  by simp [hrL], by simp [haL],
                  by dsimp only [ivAbsMask]; framecalc, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k.val = i.toNat
                · rw [hki, getD_set_self rWs i.toNat _ 0#64 (by omega),
                    getD_set_self aWs i.toNat _ 0#64 (by omega),
                    getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
                  exact ⟨rfl, rfl⟩
                · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki,
                    getD_set_ne aWs i.toNat k.val _ 0#64 hki]
                  exact hinit k (by omega)
            -- Exit Loop 2 (`i = P.n`): enter Loop 3 (`j < p`)
            ftactic =>
              have hInitAll : PrimalResOuterInv P β 0 0 rWs aWs :=
                primalResOuterInv_of_init hrL haL (fun k => (hY k).2)
                  (fun k => hinit k (by omega))
              obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
                  R_l3 = (array64 ps.pY pb.yWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    grpMem ⋆
                    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
                      out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount,
                      out0.errCode] ⋆ R) := ⟨_, rfl⟩
              have hmL3 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
                    ps.pGroupKind, ps.pGroupW] ⋆
                  array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                  array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
                rw [hRl2Def] at hml; rw [hRl3Def]; exact sep_cast hml (by ac_rfl)
              clear hml
              refine wp_loop_inv_mu (ts := [i64, i64])
                (fun (j3, nnz, ()) m3 =>
                  ∃ rWs3 aWs3 : List (BitVec 64),
                    PrimalResOuterInv P β j3.toNat nnz.toNat rWs3 aWs3 ∧
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                        ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                        ps.pGroupW] ⋆
                      array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                      array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
                (fun (j3, _, ()) => P.p - j3.toNat)
                (fun J3 hJ3 => ?_) (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
              · sym => fsteps; tactic => exact ⟨rWs, aWs, hInitAll, hmL3⟩
              clear hmL3
              rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
              have hjLe3 : j3.toNat ≤ P.p := hOut3.1
              have hnnzLe3 : nnz.toNat ≤ j3.toNat := hOut3.2.1
              have hrL3 : rWs3.length = P.n := hOut3.2.2.1
              have haL3 : aWs3.length = P.n := hOut3.2.2.2.1
              sym =>
                fsteps_nogrp
                · -- Loop 3 body: join point after `if (bj != 0.0)`
                  fstep
                  ftactic =>
                    have hjLt3 : j3.toNat < P.p := by omega
                    have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64))
                        (m' : Mem 64),
                        PrimalResOuterInv P β (j3.toNat + 1) nnz'.toNat rWs' aWs' →
                        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                            ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                            ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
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
                      · -- Branch `bj != 0.0`: Loop 3a (4-way unrolled) + Loop 3b (tail)
                        ftactic =>
                          have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 :=
                            bv64_add1_toNat nnz (by omega)
                          let n4 : Nat := (ps.n &&& ~~~3#64).toNat
                          have hn4Eq : n4 = P.n - P.n % 4 := by
                            dsimp only [n4]; rw [bv64_and_not3_toNat, hPn]
                          let xjOff : Nat := j3.toNat * P.n
                          have hxjMul : (j3 * ps.n).toNat = xjOff := by
                            rw [BitVec.toNat_mul, hPn]
                            have h1 := Nat.mul_le_mul (show j3.toNat ≤ 1048576 by omega)
                              (show P.n ≤ 1048576 by omega)
                            exact Nat.mod_eq_of_lt (by omega)
                          have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) =
                              ps.pX + (j3 * ps.n) * 8#64 :=
                            (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
                          have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
                            dsimp only [xjOff]
                            have h1 : (j3.toNat + 1) * P.n ≤ P.p * P.n :=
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
                            rw [hxjWsDef, hRxjDef,
                              array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
                          obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
                              R_in = (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                  ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                                Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
                          have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
                              array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
                            rw [hSliceEq] at hm3; rw [hRinDef]; exact sep_cast hm3 (by ac_rfl)
                          clear hm3
                          generalize hxjPtrDef :
                            ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
                          have hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
                              f64ValRat (xjWs[idx]'(by omega)) =
                                P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ := by
                            intro idx hi
                            have hget : xjWs[idx]'(by omega) =
                                pb.xWs.getD (xjOff + idx) 0#64 := by
                              simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
                              exact getElem_eq_getD pb.xWs 0#64 (by omega) rfl
                            rw [hget]; exact (hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩).2
                          have hgbj : f64ValRat (betaWs[j3.toNat]'(by omega)) =
                              β ⟨j3.toNat, hjLt3⟩ := by
                            rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
                          -- Loop 3a: 4-way unrolled `while (k < n4)`
                          refine wp_loop_inv_mu (ts := [i64])
                            (fun (k, ()) m3a =>
                              k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
                              ∃ rW aW : List (BitVec 64),
                                PrimalResColInnerInv P β j3.toNat nnz.toNat k.toNat rW aW ∧
                                (array64 xjPtr xjWs ⋆
                                  array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
                            (fun (k, ()) => n4 - k.toNat)
                            (fun J3a hJ3a => ?_) (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
                          · sym =>
                              fsteps
                              tactic =>
                                exact ⟨Nat.zero_le _, rfl, rWs3, aWs3,
                                  primalResColInnerInv_of_outer hOut3, hmIn0⟩
                          clear hmIn0
                          rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hCol, hm3a⟩
                          have hrWL : rW.length = P.n := hCol.1
                          have haWL : aW.length = P.n := hCol.2.1
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hkLt : k.toNat < P.n - P.n % 4 := by
                                  rw [← hn4Eq]; dsimp only [n4]; exact by assumption
                                have h4 := bv64_measure_sub4 hkLt hkMod4 hPnLt64
                                rw [hn4Eq]; exact h4.2.2.1
                            · tactic =>
                                rename_i p0 hp0 p1 hp1 p2 hp2 p3 hp3
                                  r0 hr0 _ pr0 hpr0 _ _
                                  r1 hr1 _ pr1 hpr1 _ _
                                  r2 hr2 _ pr2 hpr2 _ _
                                  r3 hr3 _ pr3 hpr3 _ _
                                  a0 ha0 _ pa0 hpa0 _ _
                                  a1 ha1 _ pa1 hpa1 _ _
                                  a2 ha2 _ pa2 hpa2 _ _
                                  ha3 _ pa3 hpa3 _ hmFin
                                have hkLt : k.toNat < P.n - P.n % 4 := by
                                  rw [← hn4Eq]; dsimp only [n4]; exact by assumption
                                obtain ⟨hk4, hk3, _, hk4Le, hk4Mod⟩ :=
                                  bv64_measure_sub4 hkLt hkMod4 hPnLt64
                                have hStep4 := primalResColInnerInv_step4_pk hjLt3 hk3 hCol
                                  (hxjGet k.toNat (Nat.lt_trans (Nat.lt_add_of_pos_right
                                    (by decide : 0 < 3)) hk3))
                                  (hxjGet (k.toNat + 1) (Nat.lt_trans (Nat.add_lt_add_left
                                    (by decide : 1 < 3) k.toNat) hk3))
                                  (hxjGet (k.toNat + 2) (Nat.lt_trans (Nat.add_lt_add_left
                                    (by decide : 2 < 3) k.toNat) hk3))
                                  (hxjGet (k.toNat + 3) hk3)
                                  hgbj hp0 hp1 hp2 hp3
                                  hpr0 hpr1 hpr2 hpr3 hpa0 hpa1 hpa2 hpa3
                                  hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
                                exact ⟨hn4Eq.symm ▸ hk4Le, hk4Mod, pr3, pa3,
                                  hk4.symm ▸ hStep4, sep_cast hmFin (by ac_rfl)⟩
                            -- Exit Loop 3a (`k = n4`): enter Loop 3b (tail `k < n`)
                            ftactic =>
                              refine wp_loop_inv_mu (ts := [i64])
                                (fun (kt, ()) m3b =>
                                  kt.toNat ≤ P.n ∧
                                  ∃ rWt aWt : List (BitVec 64),
                                    PrimalResColInnerInv P β j3.toNat nnz.toNat
                                      kt.toNat rWt aWt ∧
                                    (array64 xjPtr xjWs ⋆
                                      array64 work2nPtr rWt ⋆
                                      array64 aPtr aWt ⋆ R_in) m3b)
                                (fun (kt, ()) => P.n - kt.toNat)
                                (fun J3b hJ3b => ?_) (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
                              · sym =>
                                  fsteps
                                  tactic =>
                                    exact ⟨Nat.le_trans hkLe (hn4Eq ▸ Nat.sub_le P.n (P.n % 4)),
                                      rW, aW, hCol, hm3a⟩
                              clear hm3a
                              rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
                              have hrWtL : rWt.length = P.n := hColT.1
                              have haWtL : aWt.length = P.n := hColT.2.1
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hktLt : kt.toNat < P.n := hPn ▸ (by assumption)
                                    exact (bv64_measure_sub1 hktLt hPnLt64).2.2
                                · tactic =>
                                    rename_i pk hpk rk hrk _ pr hpr _ _
                                      hak _ pa hpa _ hmFin
                                    have hktLt : kt.toNat < P.n := hPn ▸ (by assumption)
                                    obtain ⟨hkt1, hkt1Le, _⟩ := bv64_measure_sub1 hktLt hPnLt64
                                    have hgr := getElem_eq_getD rWt 0#64
                                      (i := kt.toNat) (j := kt.toNat) (hrWtL.symm ▸ hktLt) rfl
                                    have hga := getElem_eq_getD aWt 0#64
                                      (i := kt.toNat) (j := kt.toNat) (haWtL.symm ▸ hktLt) rfl
                                    rw [hgr] at hrk; rw [hga] at hak
                                    have hStep1 := primalResColInnerInv_step1 hjLt3 hktLt hColT
                                      (hxjGet kt.toNat hktLt) hgbj hpk hrk hak
                                    subst hpr hpa
                                    exact ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1,
                                      sep_cast hmFin (by ac_rfl)⟩
                                -- Exit Loop 3b (`kt = P.n`): rejoin outer Loop 3!
                                tactic =>
                                  have hktNot : ¬kt.toNat < P.n := hPn ▸ (by assumption)
                                  have hktEq : kt.toNat = P.n := nat_eq_of_le_not_lt hktLe hktNot
                                  have hDone := primalResOuterInv_of_col_done
                                    hjLt3 hnnzLe3 (hktEq ▸ hColT)
                                  have hmBack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX,
                                        ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                        ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                                      array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                                      array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
                                    rw [hSliceEq]; rw [hRinDef] at hm3b
                                    exact sep_cast hm3b (by ac_rfl)
                                  exact hJcolOk (nnz + 1#64) rWt aWt m3b
                                    (hnnz1.symm ▸ hDone) hmBack
                      · -- Branch `bj == 0.0`: zero column, `β j = 0`, `nnz` unchanged
                        tactic =>
                          have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
                          have hgb : betaWs[j3.toNat]'(by omega) =
                              betaWs.getD j3.toNat 0#64 :=
                            getElem_eq_getD betaWs 0#64 (by omega) rfl
                          have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
                            by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0
                            · exact h0
                            · exfalso
                              have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
                              have hcf : fcmpLeaf .ne .d (betaWs[j3.toNat]'(by omega))
                                  0#64 = false := by assumption
                              rw [hgb] at hcf
                              exact Bool.false_ne_true (hcf.symm.trans h1)
                          exact hJcolOk nnz rWs3 aWs3 m3
                            (primalResOuterInv_step_zero hjLt3 hOut3 hbj0) hm3
                -- Exit Loop 3 (`j3 = P.p`): Rump coefficients + Loop 4 + Loop 5
                ftactic =>
                  have hj3Eq : j3.toNat = P.p := by omega
                  have hOutFull : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3 := hj3Eq ▸ hOut3
                  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
                  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 := by omega
                  have hm4 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
                        ps.pGroupKind, ps.pGroupW] ⋆
                      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                      array64 ps.pHi pb.hiWs ⋆ grpMem ⋆ array64 betaPtr betaWs ⋆
                      array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆
                      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
                        out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount,
                        out0.errCode] ⋆ R) m3 := by
                    rw [hRl3Def] at hm3; exact sep_cast hm3 (by ac_rfl)
                  clear hm3
                  -- Join after `if (nnz > 0ULL)` receiving `(coeff_hi, eta_term_hi)`
                  refine wp_join_same_eb (ts := [f64, f64])
                    (fun xs => PrimalRumpCoeffs nnz.toNat xs.1 xs.2.1)
                    (fun Jc hJc => ?_) (fun _ (coeff_hi, eta_term_hi, ()) hCoeffs => ?_)
                  · -- Entry: compute `coeff_hi`, `eta_term_hi` when `nnz > 0ULL`
                    sym =>
                      fsteps_nogrp
                      · fcall hMulHi; rename_i ku_hi hkuHi
                        fcall hMulHi; rename_i two_ku_hi h2kuHi
                        fcall hSubLo; rename_i denom_lo hdenLo
                        fsteps_nogrp
                        fstep
                        ftactic =>
                          have hNonfinC : J () m3 := by
                            apply hJ () m3
                            sym =>
                              fsteps
                              tactic =>
                                dsimp only [ivPInfBits] at hRetFalse ⊢
                                exact hRetFalse rWs3 aWs3 3#64 _ hrL3 haL3 (by framecalc)
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            fcall hDivHi; rename_i coeff_hi hcoeffHi
                            fsteps_nogrp
                            fcall hMulHi; rename_i eta_term_hi hetaHi
                            fsteps
                            tactic =>
                              have hdenF : f64IsFinite denom_lo = true :=
                                (f64IsFinite_iff_expMask denom_lo).mpr (by assumption)
                              have hdenPos : 0 < f64ValRat denom_lo :=
                                (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                              obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
                              obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
                              obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
                              have hnnz1Eq : (nnz + 1).toNat = nnz.toNat + 1 :=
                                bv64_add1_toNat nnz (by omega)
                              have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1) (by omega)
                              have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat (by omega)
                              change f64ValRat denom_lo ≤
                                f64ValRat 0x3FF0000000000000#64 - f64ValRat two_ku_hi at hdenLe
                              change f64ValRat 0x4000000000000000#64 * f64ValRat ku_hi ≤
                                f64ValRat two_ku_hi at h2kuLe
                              rw [f64ValRat_one] at hdenLe
                              rw [f64ValRat_two] at h2kuLe
                              change f64ValRat (f64OfInt ((nnz + 1).toNat : Int)) *
                                f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat ku_hi at hkuLe
                              rw [hnnz1Eq, hkfExact.2, f64ValRat_u64] at hkuLe
                              intro _
                              refine ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hkuLe, h2kuLe, hdenLe,
                                fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
                              have heLe := (hetaHi heF).2.2
                              change f64ValRat (f64OfInt (nnz.toNat : Int)) *
                                f64ValRat 1#64 ≤ f64ValRat eta_term_hi at heLe
                              rw [hnnzExact.2, f64ValRat_ivEta] at heLe
                              exact heLe
                      · tactic =>
                          have h0n : (0 : BitVec 64).toNat = 0 := rfl
                          have hnnz0 : nnz.toNat = 0 := by omega
                          intro h; exact absurd h (by omega)
                  -- Loop 4: `while (i < n)` accumulating `r2_hi`
                  peel_blocks
                  refine wp_loop_inv_same (ts := [i64, f64])
                    (fun (i4, r2_hi, ()) => i4.toNat ≤ P.n ∧
                      (f64IsFinite r2_hi = true →
                        rangeSum 0 i4.toNat (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi))
                    (fun (i4, _, ()) => P.n - i4.toNat)
                    (fun J4 hJ4 => ?_) (fun J4 (i4, r2_hi, ()) hinv4 ih4 => ?_)
                  · sym =>
                      fsteps
                      tactic =>
                        refine ⟨Nat.zero_le _, fun _ => ?_⟩
                        change rangeSum 0 0 _ ≤ f64ValRat 0#64
                        rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
                  rcases hinv4 with ⟨hi4Le, hr2Inv⟩
                  sym =>
                    fsteps_nogrp
                    · -- Loop 4 body: `!iv_is_finite(ri) || !iv_is_finite(ai)`
                      fstep
                      ftactic =>
                        have hi4Lt : i4.toNat < P.n := by omega
                        have hNonfinJ : J () m3 := by
                          apply hJ () m3
                          sym =>
                            fsteps
                            tactic =>
                              dsimp only [ivPInfBits] at hRetFalse ⊢
                              exact hRetFalse rWs3 aWs3 3#64 _ hrL3 haL3 (by framecalc)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hriF : f64IsFinite (rWs3[i4.toNat]'(by omega)) = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have haiF : f64IsFinite (aWs3[i4.toNat]'(by omega)) = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have hgr : rWs3[i4.toNat]'(by omega) = rWs3.getD i4.toNat 0#64 :=
                              getElem_eq_getD rWs3 0#64 (by omega) rfl
                            have hga : aWs3[i4.toNat]'(by omega) = aWs3.getD i4.toNat 0#64 :=
                              getElem_eq_getD aWs3 0#64 (by omega) rfl
                            have hRowI := primalResRowState_at_full hOutFull ⟨i4.toNat, hi4Lt⟩
                            rw [← hgr, ← hga] at hRowI
                            refine wp_join_same_eb (ts := [f64])
                              (fun xs => f64IsFinite xs.1 = true →
                                ratSq (P.res β ⟨i4.toNat, hi4Lt⟩) ≤ ratSq (f64ValRat xs.1))
                              (fun Jr hJr => ?_) (fun _ (rAbsHi, ()) hRowBd => ?_)
                            · sym =>
                                fsteps_nogrp
                                · fcall hMulHi; rename_i ca hca
                                  fcall hAddHi; rename_i errI herrI
                                  fcall hAddHi; rename_i rAbsHi hrAbsHi
                                  fsteps
                                  tactic =>
                                    have h0n : (0 : BitVec 64).toNat = 0 := rfl
                                    have hnnzPos : 1 ≤ nnz.toNat := by omega
                                    intro hrAbsF
                                    exact primalFitRow_rump_step hnnzPos hnnzMax hRowI hCoeffs
                                      hriF haiF hca herrI hrAbsHi hrAbsF
                                · tactic =>
                                    have h0n : (0 : BitVec 64).toNat = 0 := rfl
                                    have hnnz0 : nnz.toNat = 0 := by omega
                                    have hEq0 := primalResRowState_zero_eq (hnnz0 ▸ hRowI) hriF haiF
                                    intro _
                                    dsimp only [ivAbsMask] at hEq0
                                    rw [hEq0.2.2]; exact Rat.le_refl
                            sym =>
                              fcall hMulHi; rename_i sq hsq
                              fcall hAddHi; rename_i r2New hr2New
                              fsteps
                              · tactic =>
                                  have h1 := bv64_measure_sub1 hi4Lt hPnLt64; exact h1.2.2
                              · tactic =>
                                  obtain ⟨hi1, hi1Le, _⟩ := bv64_measure_sub1 hi4Lt hPnLt64
                                  exact ⟨hi1Le, fun hNewF =>
                                    hi1.symm ▸ primalFit_acc_step hi4Lt hr2Inv hRowBd hsq hr2New
                                      hNewF⟩
                    -- Exit Loop 4 (`i4 = P.n`): `fit_hi = f64_mul_hi(0.5, r2_hi)`
                    fcall hMulHi; rename_i fit_hi hfitHi
                    ftactic =>
                      have hi4Not : ¬i4.toNat < P.n := hPn ▸ (by assumption)
                      have hi4Eq : i4.toNat = P.n := nat_eq_of_le_not_lt hi4Le hi4Not
                      rw [hi4Eq] at hr2Inv
                      have hFitBd : f64IsFinite fit_hi = true →
                          (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi :=
                        primalFit_finish hr2Inv hfitHi
                      -- Join for `ng = bwen_eff_n_groups(prob)`
                      refine wp_join_same_eb (ts := [i64])
                        (fun xs => xs.1.toNat = P.effNg)
                        (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
                      · sym =>
                          fsteps
                          · tactic =>
                              have h0 : ps.nGroups = 0#64 := by assumption
                              have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
                              simp only [hP0, beq_self_eq_true, ↓reduceIte]; rfl
                          · tactic =>
                              have hne : ps.nGroups ≠ 0#64 := by assumption
                              have hPne : (P.ng == 0) = false :=
                                beq_false_of_ne fun h =>
                                  hne (BitVec.eq_of_toNat_eq (hPng.trans h))
                              simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                              exact hPng
                      -- Loop 5: `while (g < ng)` over blocks
                      peel_blocks
                      dsimp only at hngEq
                      refine wp_loop_inv_same (ts := [i64, f64, i64])
                        (fun (_, reg_hi, g, ()) => g.toNat ≤ P.effNg ∧
                          (f64IsFinite reg_hi = true →
                            ∃ sβ : Fin P.effNg → Rat,
                              (∀ k : Fin P.effNg, k.val < g.toNat →
                                0 ≤ sβ k ∧
                                rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
                              finSum (fun k : Fin P.effNg =>
                                if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤
                                f64ValRat reg_hi))
                        (fun (_, _, g, ()) => P.effNg - g.toNat)
                        (fun J5 hJ5 => ?_) (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            refine ⟨Nat.zero_le _, fun _ => ⟨fun _ => 0,
                              fun _ h => by simp at h, ?_⟩⟩
                            change finSum (fun k : Fin P.effNg =>
                              if k.val < 0 then P.blockPen k β 0 else 0) ≤ f64ValRat 0#64
                            rw [f64ValRat_zero,
                              finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp),
                              finSum_zero]
                            exact Rat.le_refl
                      rcases hinv5 with ⟨hgLe, hregInv⟩
                      sym =>
                        fsteps_nogrp
                        · -- Loop 5 body (`g < ng`): 4 group getters + Loop 5a + block penalty
                          ftactic =>
                            have hgLt : g.toNat < P.effNg := by
                              unfold UnifiedProb.effNg; rw [← hngEq]; assumption
                            let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
                            have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
                            have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
                            have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne => by
                              have : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
                              omega
                            have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by
                              rw [← hPng, h0]; rfl
                            have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
                              have hPngPos := hngPosIff hne
                              have h := hgLt; unfold UnifiedProb.effNg at h
                              have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
                              simp only [hneB, Bool.false_eq_true, ↓reduceIte] at h; exact h
                            -- Getter 1: `g0 = bwen_grp_start(prob, g)`
                            refine wp_join_same_eb (ts := [i64])
                              (fun xs => xs.1.toNat = P.g0 gF)
                              (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0Eq => ?_)
                            · by_cases hng0 : ps.nGroups = 0#64
                              · sym =>
                                  fsteps
                                  tactic =>
                                    have hP0 := hng0Iff hng0
                                    have hg0Val : gF.val = 0 := by
                                      have := gF.isLt; unfold UnifiedProb.effNg at this
                                      simp only [hP0, beq_self_eq_true, ↓reduceIte] at this
                                      omega
                                    have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
                                      Fin.ext (by simp [hg0Val])
                                    unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl
                              · have hPngPos := hngPosIff hng0
                                have ⟨hgpL, _, _⟩ := hgL hPngPos
                                have hgLtNg := hEffLt hng0
                                have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                simp only [hng0, ↓reduceIte] at hm4g
                                sym =>
                                  fsteps
                                  tactic =>
                                    rw [setWidth64_toNat_32,
                                      getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat)
                                        (j := g.toNat) (by omega) rfl]
                                    exact (hGpos hPngPos).1 gF.castSucc
                            -- Getter 2: `g1 = bwen_grp_end(prob, g)`
                            peel_blocks
                            dsimp only at hg0Eq
                            refine wp_join_same_eb (ts := [i64])
                              (fun xs => xs.1.toNat = P.g1 gF)
                              (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1Eq => ?_)
                            · by_cases hng0 : ps.nGroups = 0#64
                              · sym =>
                                  fsteps
                                  tactic =>
                                    have hP0 := hng0Iff hng0
                                    have hg0Val : gF.val = 0 := by
                                      have := gF.isLt; unfold UnifiedProb.effNg at this
                                      simp only [hP0, beq_self_eq_true, ↓reduceIte] at this
                                      omega
                                    have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                                      apply Fin.ext; unfold UnifiedProb.effNg
                                      simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true,
                                        ↓reduceIte]
                                    unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp]
                              · have hPngPos := hngPosIff hng0
                                have ⟨hgpL, _, _⟩ := hgL hPngPos
                                have hgLtNg := hEffLt hng0
                                have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                simp only [hng0, ↓reduceIte] at hm4g
                                sym =>
                                  fsteps
                                  tactic =>
                                    rw [setWidth64_toNat_32,
                                      getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1)
                                        (j := g.toNat + 1) (by omega) rfl]
                                    exact (hGpos hPngPos).1 gF.succ
                            -- Getter 3: `kd = bwen_grp_kind(prob, g)`
                            peel_blocks
                            dsimp only at hg1Eq
                            refine wp_join_same_eb (ts := [i32])
                              (fun xs => decodeBlockKind xs.1.toNat = some (P.gKind gF))
                              (fun Jkd hJkd => ?_) (fun _ (kd, ()) hkdDec => ?_)
                            · by_cases hng0 : ps.nGroups = 0#64
                              · sym =>
                                  fsteps
                                  tactic =>
                                    have hP0 := hng0Iff hng0
                                    rw [((hGzero hP0).2.2 gF).1]; rfl
                              · have hPngPos := hngPosIff hng0
                                have ⟨_, hgkL, _⟩ := hgL hPngPos
                                have hgLtNg := hEffLt hng0
                                have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                simp only [hng0, ↓reduceIte] at hm4g
                                sym =>
                                  fsteps
                                  tactic =>
                                    rw [getElem_eq_getD pb.gKindWs 0#32 (i := g.toNat)
                                      (j := g.toNat) (by omega) rfl]
                                    exact ((hGpos hPngPos).2 gF).1
                            -- Getter 4: `gw = bwen_grp_weight(prob, g)`
                            peel_blocks
                            dsimp only at hkdDec
                            refine wp_join_same_eb (ts := [f64])
                              (fun xs => f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
                              (fun Jgw hJgw => ?_) (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
                            · by_cases hng0 : ps.nGroups = 0#64
                              · sym =>
                                  fsteps
                                  tactic =>
                                    have hP0 := hng0Iff hng0
                                    refine ⟨f64IsFinite_zero, ?_⟩
                                    change f64ValRat 0#64 = P.gWeight gF
                                    rw [f64ValRat_zero, ((hGzero hP0).2.2 gF).2]
                              · have hPngPos := hngPosIff hng0
                                have ⟨_, _, hgwL⟩ := hgL hPngPos
                                have hgLtNg := hEffLt hng0
                                have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                simp only [hng0, ↓reduceIte] at hm4g
                                sym =>
                                  fsteps
                                  tactic =>
                                    rw [getElem_eq_getD pb.gWws 0#64 (i := g.toNat)
                                      (j := g.toNat) (by omega) rfl]
                                    exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩
                            -- Loop 5a: `while (j < g1)` accumulating coordinate + group norms
                            peel_blocks
                            dsimp only at hgwF hgwV
                            refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
                              (fun (j5a, regC, l1Hi, l2sqHi, ()) =>
                                P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
                                (f64IsFinite regC = true →
                                  f64IsFinite reg_hi = true ∧
                                  f64ValRat reg_hi +
                                    rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) ≤
                                    f64ValRat regC) ∧
                                (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1Hi = true →
                                  rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤
                                    f64ValRat l1Hi) ∧
                                (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sqHi = true →
                                  rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤
                                    f64ValRat l2sqHi))
                              (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
                              (fun J5a hJ5a => ?_)
                              (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  refine ⟨by omega, by omega,
                                    fun hF => by rw [hg0Eq, rangeSum_empty]; exact ⟨hF, by grind⟩,
                                    fun _ _ => ?_, fun _ _ => ?_⟩
                                  · change rangeSum (P.g0 gF) g0.toNat _ ≤ f64ValRat 0#64
                                    rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
                                  · change rangeSum (P.g0 gF) g0.toNat _ ≤ f64ValRat 0#64
                                    rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
                            rcases hinv5a with ⟨hj5aGe, hj5aLe, hregC, hl1C, hl2C⟩
                            sym =>
                              fsteps_nogrp
                              · -- Loop 5a body: Join A (`l1`), Join B (`rho`), Join C (`l1/l2sq`)
                                ftactic =>
                                  have hj5aLt : j5a.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
                                  have hj5aP : j5a.toNat < P.p := Nat.lt_of_lt_of_le hj5aLt hg1p
                                  let cF : Fin P.p := ⟨j5a.toNat, hj5aP⟩
                                  have hgb : betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP) =
                                      betaWs.getD j5a.toNat 0#64 :=
                                    getElem_eq_getD betaWs 0#64 (hbetaL.symm ▸ hj5aP) rfl
                                  have hbjF : f64IsFinite
                                      (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = true := by
                                    rw [hgb]; exact hBetaFin cF
                                  have hbjV : f64ValRat
                                      (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = β cF := by
                                    rw [hgb]
                                  have hC_j := hC cF
                                  let P_reg1 (reg1 : BitVec 64) : Prop :=
                                    f64IsFinite reg1 = true → f64IsFinite regC = true ∧
                                      f64ValRat regC + (P.lamPos cF * ratPosPart (β cF) +
                                        P.lamNeg cF * ratNegPart (β cF)) ≤ f64ValRat reg1
                                  -- Join A: `lam_pos` / `lam_neg`
                                  refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
                                    (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) hreg1 => ?_)
                                  · refine wp_join0_same_eb (0 < β cF → P.lamPos cF = 0)
                                      (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        · fcall hMulHi; rename_i prod hprod
                                          fcall hAddHi; rename_i reg1 hadd1
                                          fsteps
                                          tactic =>
                                            have hlpV : f64ValRat
                                                (pb.lpWs[j5a.toNat]'(hlpL.symm ▸ hj5aP)) =
                                                P.lamPos cF := by
                                              rw [getElem_eq_getD pb.lpWs 0#64
                                                (hlpL.symm ▸ hj5aP) rfl]
                                              exact hC_j.2.1
                                            have hbPos : 0 < f64ValRat
                                                (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) :=
                                              (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
                                            exact primalCoordL1_pos cF hbPos hbjV hlpV hprod hadd1
                                        · tactic =>
                                            intro _
                                            have hglp := getElem_eq_getD pb.lpWs 0#64
                                              (i := j5a.toNat) (j := j5a.toNat)
                                              (hlpL.symm ▸ hj5aP) rfl
                                            exact fcmp_gt_zero_false_of_nonneg
                                              (hglp.symm ▸ hC_j.1) (hglp.symm ▸ hC_j.2.1)
                                              (P.hlamPos cF) (by assumption)
                                        · tactic =>
                                            intro hgt; exfalso
                                            have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr
                                              (hbjV.symm ▸ hgt)
                                            have hcf : fcmpLeaf .gt .d
                                                (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP))
                                                0#64 = false := by assumption
                                            exact Bool.false_ne_true (hcf.symm.trans h1)
                                    peel_blocks
                                    refine wp_join_same_eb (ts := [f64])
                                      (fun xs => P_reg1 xs.1)
                                      (fun Jr1' hJr1' => ?_)
                                      (fun _ (reg1, ()) hreg1' => by
                                        peel_blocks; sym => fsteps; tactic => exact hreg1')
                                    sym =>
                                      fsteps_nogrp
                                      · fcall hMulHi; rename_i prod hprod
                                        fcall hAddHi; rename_i reg1 hadd1
                                        fsteps
                                        tactic =>
                                          have hlnV : f64ValRat
                                              (pb.lnWs[j5a.toNat]'(hlnL.symm ▸ hj5aP)) =
                                              P.lamNeg cF := by
                                            rw [getElem_eq_getD pb.lnWs 0#64
                                              (hlnL.symm ▸ hj5aP) rfl]
                                            exact hC_j.2.2.2.1
                                          have hbNeg : f64ValRat
                                              (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) < 0 :=
                                            (fcmpLeaf_lt_zero_iff hbjF).mp (by assumption)
                                          exact primalCoordL1_neg cF hbNeg hbjV hlnV hprod hadd1
                                      · tactic =>
                                          intro hCF
                                          have hgln := getElem_eq_getD pb.lnWs 0#64
                                            (i := j5a.toNat) (j := j5a.toNat)
                                            (hlnL.symm ▸ hj5aP) rfl
                                          have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun _ =>
                                            fcmp_gt_zero_false_of_nonneg (hgln.symm ▸ hC_j.2.2.1)
                                              (hgln.symm ▸ hC_j.2.2.2.1) (P.hlamNeg cF)
                                              (by assumption)
                                          rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]
                                          exact ⟨hCF, Rat.le_refl⟩
                                      · tactic =>
                                          intro hCF
                                          have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun hlt => by
                                            exfalso
                                            have h1 := (fcmpLeaf_lt_zero_iff hbjF).mpr
                                              (hbjV.symm ▸ hlt)
                                            have hcf : fcmpLeaf .lt .d
                                                (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP))
                                                0#64 = false := by assumption
                                            exact Bool.false_ne_true (hcf.symm.trans h1)
                                          rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]
                                          exact ⟨hCF, Rat.le_refl⟩
                                  -- Join B: `rho[j] > 0.0 && bj != 0.0`
                                  peel_blocks
                                  refine wp_join_same_eb (ts := [f64])
                                    (fun xs => f64IsFinite xs.1 = true →
                                      f64IsFinite reg1 = true ∧
                                      f64ValRat reg1 + (P.rho cF / 2) * ratSq (β cF) ≤
                                        f64ValRat xs.1)
                                    (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) hreg2 => ?_)
                                  · sym =>
                                      fsteps_nogrp
                                      · fcall hMulHi; rename_i b2 hb2
                                        fsteps_nogrp
                                        fcall hMulHi; rename_i rb2 hrb2
                                        fcall hMulHi; rename_i halfRb2 hhalfRb2
                                        fcall hAddHi; rename_i reg2 hadd2
                                        fsteps
                                        tactic =>
                                          have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'(by omega)) =
                                              P.rho cF := by
                                            rw [getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl]
                                            exact hC_j.2.2.2.2.2.1
                                          exact primalCoordRho_pos cF hbjV hrhoV hb2 hrb2
                                            hhalfRb2 hadd2
                                      · tactic =>
                                          intro h1F
                                          have hzero := primalCoordRho_zero_of_ne (rho := P.rho cF)
                                            hbjF hbjV (by assumption)
                                          rw [hzero, Rat.add_zero]; exact ⟨h1F, Rat.le_refl⟩
                                      · tactic =>
                                          intro h1F
                                          have hgrh := getElem_eq_getD pb.rhoWs 0#64
                                            (i := j5a.toNat) (j := j5a.toNat)
                                            (hrhoL.symm ▸ hj5aP) rfl
                                          have hrho0 := fcmp_gt_zero_false_of_nonneg
                                            (hgrh.symm ▸ hC_j.2.2.2.2.1)
                                            (hgrh.symm ▸ hC_j.2.2.2.2.2.1)
                                            (P.hrho cF) (by assumption)
                                          have hzero := primalCoordRho_zero_of_rho0 (v := β cF)
                                            hrho0
                                          rw [hzero, Rat.add_zero]; exact ⟨h1F, Rat.le_refl⟩
                                  -- Join C: `l1_hi` / `l2sq_hi`
                                  peel_blocks
                                  dsimp only at hreg2
                                  let P_grp (l1' l2sq' : BitVec 64) : Prop :=
                                    (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1' = true →
                                      rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤
                                        f64ValRat l1') ∧
                                    (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sq' = true →
                                      rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤
                                        f64ValRat l2sq')
                                  refine wp_join_same_eb (ts := [f64, f64])
                                    (fun xs => P_grp xs.1 xs.2.1)
                                    (fun Jc hJc => ?_) (fun _ (l1', l2sq', ()) ⟨hl1', hl2'⟩ => ?_)
                                  · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
                                      (fun Je2 hJe2 => ?_) (fun _ hNotEl => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        · fcall hAddHi; rename_i l1New hl1New
                                          fsteps
                                          tactic =>
                                            refine ⟨fun h1 hNewF =>
                                              primalL1_acc_step hj5aGe hj5aP hbjV (hl1C h1) hl1New
                                                hNewF, fun ⟨hkd2, _⟩ => ?_⟩
                                            have hkd1 : kd = 1#32 := by assumption
                                            rw [hkd1] at hkd2; cases hkd2
                                        · tactic =>
                                            intro ⟨_, hgwPos⟩
                                            have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos
                                            have hcf : fcmpLeaf .gt .d gw 0#64 = false :=
                                              by assumption
                                            exact Bool.false_ne_true (hcf.symm.trans h1)
                                        · tactic =>
                                            intro ⟨hkd1, _⟩; exact absurd hkd1 (by assumption)
                                    peel_blocks
                                    refine wp_join_same_eb (ts := [f64])
                                      (fun xs => P_grp l1Hi xs.1)
                                      (fun Jc' hJc' => ?_)
                                      (fun _ (l2sq', ()) hP => by peel_blocks; sym => fsteps)
                                    sym =>
                                      fsteps_nogrp
                                      · fcall hMulHi; rename_i b2 hb2
                                        fcall hAddHi; rename_i l2New hl2New
                                        fsteps
                                        tactic =>
                                          exact ⟨fun h => absurd h hNotEl, fun h2 hNewF =>
                                            primalL2_acc_step hj5aGe hj5aP hbjV (hl2C h2) hb2
                                              hl2New hNewF⟩
                                      · tactic =>
                                          refine ⟨fun h => absurd h hNotEl, fun ⟨_, hgwPos⟩ => ?_⟩
                                          exfalso
                                          have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos
                                          have hcf : fcmpLeaf .gt .d gw 0#64 = false :=
                                            by assumption
                                          exact Bool.false_ne_true (hcf.symm.trans h1)
                                      · tactic =>
                                          refine ⟨fun h => absurd h hNotEl, fun ⟨hkd2, _⟩ => ?_⟩
                                          exfalso; exact absurd hkd2 (by assumption)
                                  -- Re-enter Loop 5a with `(j5a + 1, reg2, l1', l2sq')`
                                  sym =>
                                    fsteps
                                    · tactic =>
                                        exact (bv64_measure_sub1 hj5aLt
                                          (Nat.lt_of_le_of_lt hg1p hPpLt64)).2.2
                                    · tactic =>
                                        obtain ⟨h1, h1Le, _⟩ := bv64_measure_sub1 hj5aLt
                                          (Nat.lt_of_le_of_lt hg1p hPpLt64)
                                        exact ⟨h1.symm ▸ Nat.le_succ_of_le hj5aGe, h1Le,
                                          fun h2F => h1.symm ▸ primalLoop5a_step hj5aGe hj5aP hregC
                                            hreg1 hreg2 h2F,
                                          h1.symm ▸ hl1', h1.symm ▸ hl2'⟩
                              -- Exit Loop 5a (`j5a = g1`): group penalty!
                              ftactic =>
                                have hj5aNot : ¬j5a.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
                                have hj5aEq : j5a.toNat = P.g1 gF :=
                                  nat_eq_of_le_not_lt hj5aLe hj5aNot
                                rw [hj5aEq] at hregC hl1C hl2C
                                have ⟨hElIff, hSglIff, hBwOf⟩ := bwen_gkind_decode_cases hkdDec
                                let P_blk (regAfter : BitVec 64) : Prop :=
                                  f64IsFinite regAfter = true →
                                    f64IsFinite reg_hi = true ∧
                                    ∃ s_g : Rat, 0 ≤ s_g ∧
                                      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
                                        ratSq s_g ∧
                                      f64ValRat reg_hi + P.blockPen gF β s_g ≤ f64ValRat regAfter
                                refine wp_join_same_eb (ts := [f64])
                                  (fun xs => P_blk xs.1)
                                  (fun Jb hJb => ?_) (fun _ (regAfter, ()) hBlk => ?_)
                                · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
                                    (fun Je hJe => ?_) (fun _ hNotEl => ?_)
                                  · sym =>
                                      fsteps_nogrp
                                      · fcall hMulHi; rename_i l1Sq hl1Sq
                                        fcall hMulHi; rename_i gwL1Sq hgwL1Sq
                                        fcall hMulHi; rename_i halfGw hhalfGw
                                        fcall hAddHi; rename_i regAfter haddA
                                        fsteps
                                        tactic =>
                                          have hkd1 : kd = 1#32 := by assumption
                                          have hgwPos : 0 < f64ValRat gw :=
                                            (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
                                          exact primalGroupBlock_elitist gF (hElIff.mp hkd1) hgwV
                                            hregC (hl1C ⟨hkd1, hgwPos⟩) hl1Sq hgwL1Sq hhalfGw haddA
                                      · tactic =>
                                          intro ⟨_, hgwPos⟩
                                          have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos
                                          have hcf : fcmpLeaf .gt .d gw 0#64 = false :=
                                            by assumption
                                          exact Bool.false_ne_true (hcf.symm.trans h1)
                                      · tactic =>
                                          intro ⟨hkd1, _⟩; exact absurd hkd1 (by assumption)
                                  peel_blocks
                                  refine wp_join_same_eb (ts := [f64])
                                    (fun xs => P_blk xs.1)
                                    (fun Jb' hJb' => ?_)
                                    (fun _ (regAfter, ()) hBlk' => by
                                      peel_blocks; sym => fsteps; tactic => exact hBlk')
                                  sym =>
                                    fsteps_nogrp
                                    · fcall hSqrtHi; rename_i sqBit hsqBit
                                      fcall hMulHi; rename_i gwSq hgwSq
                                      fcall hAddHi; rename_i regAfter haddA
                                      fsteps
                                      tactic =>
                                        have hkd2 : kd = 2#32 := by assumption
                                        have hgwPos : 0 < f64ValRat gw :=
                                          (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
                                        exact primalGroupBlock_sgl gF (hSglIff.mp hkd2) hgwV
                                          hregC (hl2C ⟨hkd2, hgwPos⟩) hsqBit hgwSq haddA
                                    · tactic =>
                                        have hgw0 : P.gWeight gF = 0 :=
                                          fcmp_gt_zero_false_of_nonneg hgwF hgwV (P.hgWeight gF)
                                            (by assumption)
                                        exact primalGroupBlock_none gF (Or.inr hgw0) hregC
                                    · tactic =>
                                        exact primalGroupBlock_none gF
                                          (primalGroupBlock_none_of_not_el gF hgwV hBwOf hNotEl
                                            (by assumption)) hregC
                                -- Re-enter Loop 5 with `(j5a, regAfter, g + 1)`
                                sym =>
                                  fsteps
                                  · tactic => exact (bv64_measure_sub1 hgLt hEffLt64).2.2
                                  · tactic =>
                                      obtain ⟨hg1, hg1Le, _⟩ := bv64_measure_sub1 hgLt hEffLt64
                                      exact ⟨hg1Le, fun hAF =>
                                        hg1.symm ▸ primalLoop5_step hgLt hregInv hBlk hAF⟩
                        -- Exit Loop 5 (`g = ng`): `P_hi = f64_add_hi(fit_hi, reg_hi)`
                        fcall hAddHi; rename_i pHi hpHi
                        fsteps
                        · tactic =>
                            have hpHiF : f64IsFinite pHi = true :=
                              (f64IsFinite_iff_expMask pHi).mpr (by assumption)
                            have hgNot : ¬g.toNat < P.effNg := by
                              unfold UnifiedProb.effNg; rw [← hngEq]; assumption
                            have hgEq : g.toNat = P.effNg := nat_eq_of_le_not_lt hgLe hgNot
                            rw [hgEq] at hregInv
                            exact hRetTrue rWs3 aWs3 pHi _ hrL3 haL3 (by framecalc)
                              ⟨hpHiF, hBetaFin, hBoxFeas,
                                primalFinal_obj hFitBd hregInv hpHi hpHiF⟩
                        · tactic =>
                            dsimp only [ivPInfBits] at hRetFalse ⊢
                            exact hRetFalse rWs3 aWs3 3#64 _ hrL3 haL3 (by framecalc)

#assert_std3 primalResRowState_init
#assert_std3 primalResRowState_step
#assert_std3 primalResRowState_zero_eq
#assert_std3 primalResRowState_rump_upper
#assert_std3 primalResRowState_rump_lower
#assert_std3 primalResColInnerInv_step1
#assert_std3 primalResColInnerInv_step4
#assert_std3 bwen_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
