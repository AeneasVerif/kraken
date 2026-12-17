/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Proofs.PrimalResMath`: Shared Primal Residual & Pure Helpers (`<= std3`)

Shared zero-duplication pure lemmas used by both `Checker/PrimalUpper.lean` and
`Solver/PrimalLower.lean`:
1. Per-row & column sparse residual Rump accumulation invariants (`PrimalResRowState`,
   `PrimalResOuterInv`, `PrimalResColInnerInv`) and their init/step/4-way/enclosure lemmas.
2. Shared `PrimalRumpCoeffs` predicate, box-feasibility decoders (`loSat_of_fcmp_le`,
   `hiSat_of_fcmp_le`), `finSum_prefix_step`, `bwen_gkind_decode_cases`, BitVec measure helpers
   (`bv64_measure_sub1`, `bv64_measure_sub4`), `nat_eq_of_le_not_lt`, `primal_effNg_lt64`,
   and entry-first join wrappers (`wp_join_same_eb`, `wp_join0_same_eb`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 1. Per-Row & Column Sparse Residual Rump Invariants -/

/-- Per-row Rump residual accumulation state after `nnz` nonzero column updates (`bwen_primal_upper`
and `bwen_vsolv_primal_lower`). Whenever `rBit` and `aBit` are finite, there exist exact
rounded-product sum `Sp` and abs-sum `Pabs` satisfying all preconditions of
`bwen_primal_res_rump_enclosure` and `bwen_primal_res_rump_lower` relative to `exactR`. -/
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

/-! ## 2. Shared Rump-Coefficient, Box-Feasibility, Block-Kind, & Join Helpers -/

@[expose] public def PrimalRumpCoeffs (nnz : Nat) (coeff_hi eta_term_hi : BitVec 64) : Prop :=
  0 < nnz →
    ∃ ku_hi two_ku_hi denom_lo : BitVec 64,
      0 < f64ValRat denom_lo ∧
      ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi ∧
      2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi ∧
      f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi ∧
      (f64IsFinite coeff_hi = true → f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi) ∧
      (f64IsFinite eta_term_hi = true → (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)

public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

public theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry

public theorem loSat_of_fcmp_le {wLo bj : BitVec 64} {lo : Option Rat}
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

public theorem hiSat_of_fcmp_le {wHi bj : BitVec 64} {hi : Option Rat}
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

public theorem finSum_prefix_step_congr {m : Nat} (g : Nat) (hg : g < m)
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

public theorem finSum_prefix_step {m : Nat} (g : Nat) (hg : g < m) (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin m => if k.val < g then f k else 0) + f ⟨g, hg⟩ :=
  finSum_prefix_step_congr g hg f f (fun _ _ => rfl)

public theorem bwen_gkind_decode_cases {kd : BitVec 32} {kind : BlockKind}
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

public theorem bv64_measure_sub1 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 ∧ (x + 1).toNat ≤ n ∧ n - (x + 1).toNat < n - x.toNat := by
  have h1 := bv64_add1_toNat x (by omega)
  exact ⟨h1, by rw [h1]; omega, by rw [h1]; omega⟩

public theorem bv64_measure_sub4 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n - n % 4) (hmod : x.toNat % 4 = 0) (hn : n < 2 ^ 64) :
    (x + 4).toNat = x.toNat + 4 ∧ x.toNat + 3 < n ∧
    (n - n % 4) - (x + 4).toNat < (n - n % 4) - x.toNat ∧
    (x + 4).toNat ≤ n - n % 4 ∧ (x + 4).toNat % 4 = 0 := by
  have h4 := bv64_add_toNat x 4 (by change x.toNat + 4 < 2 ^ 64; omega)
  have h4c : (4 : BitVec 64).toNat = 4 := rfl
  rw [h4c] at h4
  exact ⟨h4, by omega, by rw [h4]; omega, by rw [h4]; omega, by rw [h4]; omega⟩

public theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬a < b) : a = b := by
  omega

public theorem primal_effNg_lt64 (P : UnifiedProb) : P.effNg < 2 ^ 64 := by
  unfold UnifiedProb.effNg; have := P.hng; have := P.hp.2; unfold bwenMaxDim at this
  split <;> omega

/-! ## 3. Vectorized Primal Residual-Norm Helpers (`iv_dot_and_norm_f64`) -/

@[expose] public def PuNormCtx (n : Nat) (etaN inv1mcHi : BitVec 64) : Prop :=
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

public theorem pu_normSq_le {n : Nat} {a : RVec n}
    {a2 etaN inv1mcHi sumHi a2Hi : BitVec 64}
    (hctx : PuNormCtx n etaN inv1mcHi)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2 - normSq a).abs ≤ (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hSum : f64ValRat a2 + f64ValRat etaN ≤ f64ValRat sumHi)
    (hMul : f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat a2Hi) :
    normSq a ≤ f64ValRat a2Hi := by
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
  have h1mc_na : f64ValRat oneMcLo * normSq a ≤ f64ValRat a2 + f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_right honeMc hna_nn
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h1mc_na
    (rat_div_nonneg (a := (1 : Rat)) (by decide) honeMcPos)
  have h2 : (1 / f64ValRat oneMcLo) * (f64ValRat oneMcLo * normSq a) = normSq a := by
    have hne : f64ValRat oneMcLo ≠ 0 := by grind
    grind
  have hsum_nn : 0 ≤ f64ValRat a2 + f64ValRat etaN := by
    have := Rat.mul_nonneg (Rat.le_of_lt honeMcPos) hna_nn; grind
  have h3 := Rat.mul_le_mul_of_nonneg_right hinv hsum_nn
  have h4 := Rat.mul_le_mul_of_nonneg_left hSum hinvNN
  grind

public theorem primalResRowState_rump_vec_err {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnzMax : nnz + 1 < 2 ^ 51) {rBit aBit coeff_hi eta_term_hi : BitVec 64} {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hCoeffs : PrimalRumpCoeffs nnz coeff_hi eta_term_hi)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hcF : f64IsFinite coeff_hi = true) (heF : f64IsFinite eta_term_hi = true) :
    0 ≤ f64ValRat aBit ∧ 0 ≤ f64ValRat coeff_hi ∧ 0 ≤ f64ValRat eta_term_hi ∧
    exactR.abs ≤ (f64ValRat rBit).abs +
      (f64ValRat coeff_hi * f64ValRat aBit + f64ValRat eta_term_hi) := by
  obtain ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hku, h2ku, hden, hcoeff, heta⟩ :=
    hCoeffs (by omega)
  have hcoeffLe := hcoeff hcF
  have hetaLe := heta heF
  rcases hRow with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hrF, haF⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := by
    unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have hBern := one_sub_mul_le_pow hu0 hu1 nnz
  have habsLin : (1 - (nnz : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  have h2ku_lt1 : 2 * (((nnz + 1 : Nat) : Rat) * u64) < 1 := by
    have hlt51 := Rat.natCast_lt_natCast.mpr hnnzMax
    have hmul := rat_mul_pos
      (by grind : 0 < ((2 ^ 51 : Nat) : Rat) - ((nnz + 1 : Nat) : Rat)) u64_pos
    have hpow : ((2 ^ 51 : Nat) : Rat) * u64 = pow2Z (-2) := by
      unfold u64; rw [← pow2Z_ofNat_eq 51, ← pow2Z_add]; congr 1
    have hp2 : pow2Z (-2) = (1 : Rat) / 4 := by
      rw [show (-2 : Int) = -1 + -1 by omega, pow2Z_add, pow2Z_neg_one]; grind
    grind
  have hcf : (((nnz + 1 : Nat) : Rat) * u64) / (1 - 2 * (((nnz + 1 : Nat) : Rat) * u64)) ≤
      f64ValRat coeff_hi := by
    have hden_le : f64ValRat denom_lo ≤ 1 - 2 * (((nnz + 1 : Nat) : Rat) * u64) := by grind
    have hku_nn : 0 ≤ ((nnz + 1 : Nat) : Rat) * u64 :=
      Rat.mul_nonneg Rat.natCast_nonneg hu0
    have h1 := rat_one_div_le_one_div hdenPos hden_le
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hku_nn
    have h3 := Rat.mul_le_mul_of_nonneg_right hku
      (rat_div_nonneg (a := (1 : Rat)) (by decide) hdenPos)
    have he1 : (((nnz + 1 : Nat) : Rat) * u64) * (1 / (1 - 2 * (((nnz + 1 : Nat) : Rat) * u64))) =
        (((nnz + 1 : Nat) : Rat) * u64) / (1 - 2 * (((nnz + 1 : Nat) : Rat) * u64)) := by grind
    have he2 : (((nnz + 1 : Nat) : Rat) * u64) * (1 / f64ValRat denom_lo) =
        (((nnz + 1 : Nat) : Rat) * u64) / f64ValRat denom_lo := by grind
    have he3 : f64ValRat ku_hi * (1 / f64ValRat denom_lo) =
        f64ValRat ku_hi / f64ValRat denom_lo := by grind
    grind
  have hrump := rump_enclosure (k := nnz + 1) (m_prod := nnz)
    hu0 huHalf (Rat.le_of_lt eta64_pos) (by omega) h2ku_lt1 hPnn haNN
    (by simpa using hsum) (by simpa using habsLin) hprod
  have hcfMul := Rat.mul_le_mul_of_nonneg_right hcf haNN
  have htri := rat_abs_add_le (f64ValRat rBit) (exactR - f64ValRat rBit)
  have hneg : (exactR - f64ValRat rBit).abs = (f64ValRat rBit - exactR).abs := by
    rw [show exactR - f64ValRat rBit = -(f64ValRat rBit - exactR) by grind, rat_abs_neg]
  rw [show f64ValRat rBit + (exactR - f64ValRat rBit) = exactR by grind, hneg] at htri
  have hkuNN : 0 ≤ f64ValRat ku_hi := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := nnz + 1)) hu0; grind
  have hcNN : 0 ≤ f64ValRat coeff_hi :=
    Rat.le_trans (rat_div_nonneg hkuNN hdenPos) hcoeffLe
  have heNN : 0 ≤ f64ValRat eta_term_hi := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := nnz))
      (show (0 : Rat) ≤ 2 * eta64 by have := eta64_pos; grind)
    grind
  exact ⟨haNN, hcNN, heNN, by grind⟩

public theorem primalFit_vec_bound {n : Nat} {res rVec aVec : RVec n}
    {c t r2Base a2Hi rNorm aNorm sqrtN errNorm cross err2 r2Hi : Rat}
    (hr2Base : normSq rVec ≤ r2Base) (ha2Hi : normSq aVec ≤ a2Hi)
    (hc0 : 0 ≤ c) (ht0 : 0 ≤ t)
    (hRow : ∀ i : Fin n, 0 ≤ aVec i ∧ (res i).abs ≤ (rVec i).abs + (c * aVec i + t))
    (hrNorm0 : 0 ≤ rNorm) (hrNorm : r2Base ≤ ratSq rNorm)
    (haNorm0 : 0 ≤ aNorm) (haNorm : a2Hi ≤ ratSq aNorm)
    (hSqrtN0 : 0 ≤ sqrtN) (hSqrtN : (n : Rat) ≤ ratSq sqrtN)
    (hErrNorm : c * aNorm + sqrtN * t ≤ errNorm)
    (hCross : 2 * (rNorm * errNorm) ≤ cross)
    (hErr2 : ratSq errNorm ≤ err2)
    (hTot : r2Base + (cross + err2) ≤ r2Hi) :
    rangeSum 0 n (fun i => ratSq (res i)) ≤ r2Hi := by
  rw [rangeSum_full]
  let e : RVec n := fun i => c * aVec i + t
  have he0 : ∀ i : Fin n, 0 ≤ e i := fun i => by
    have := Rat.mul_nonneg hc0 (hRow i).1; dsimp only [e]; grind
  have hOnesSq : normSq (fun _ : Fin n => (1 : Rat)) ≤ ratSq sqrtN := by
    unfold normSq
    rw [finSum_congr (g := fun _ => (1 : Rat)) (fun _ => by unfold ratSq; grind), finSum_const]
    grind
  have haOne := finSum_abs_mul_le haNorm0 hSqrtN0 (Rat.le_trans ha2Hi haNorm) hOnesSq
  have hNormE_eq : normSq e =
      ratSq c * normSq aVec + (2 * c * t) * finSum (fun i => (aVec i * (1 : Rat)).abs) +
      (n : Rat) * ratSq t := by
    unfold normSq
    have hpt : ∀ i : Fin n, ratSq (e i) =
        ratSq c * ratSq (aVec i) + (2 * c * t) * (aVec i * (1 : Rat)).abs + ratSq t := by
      intro i
      have haI := (hRow i).1
      have habs1 : (aVec i * (1 : Rat)).abs = aVec i := by
        rw [show aVec i * (1 : Rat) = aVec i by grind, rat_abs_eq, ite_eq_left haI]
      rw [habs1]; dsimp only [e]; unfold ratSq; grind
    rw [finSum_congr hpt, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, finSum_const]
  have h2ctNN : 0 ≤ 2 * c * t := Rat.mul_nonneg (by grind) ht0
  have hErrNN : 0 ≤ errNorm := by
    have := Rat.mul_nonneg hc0 haNorm0; have := Rat.mul_nonneg hSqrtN0 ht0; grind
  have hNormE : normSq e ≤ ratSq errNorm := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ha2Hi haNorm) (ratSq_nonneg c)
    have h2 := Rat.mul_le_mul_of_nonneg_left haOne h2ctNN
    have h3 := Rat.mul_le_mul_of_nonneg_right hSqrtN (ratSq_nonneg t)
    have hsq : ratSq (c * aNorm + sqrtN * t) ≤ ratSq errNorm := by
      have h0 : 0 ≤ c * aNorm + sqrtN * t := by
        have := Rat.mul_nonneg hc0 haNorm0; have := Rat.mul_nonneg hSqrtN0 ht0; grind
      exact rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq, rat_abs_eq]; simp [h0, hErrNN, hErrNorm])
    have hexp : ratSq c * ratSq aNorm + 2 * c * t * (aNorm * sqrtN) + ratSq sqrtN * ratSq t =
        ratSq (c * aNorm + sqrtN * t) := by unfold ratSq; grind
    rw [hNormE_eq]; grind
  have hCrossCS := finSum_abs_mul_le hrNorm0 hErrNN (Rat.le_trans hr2Base hrNorm) hNormE
  have hResPt : ∀ i : Fin n,
      ratSq (res i) ≤ ratSq (rVec i) + 2 * (rVec i * e i).abs + ratSq (e i) := by
    intro i
    have hri := rat_abs_nonneg (rVec i)
    have hei := he0 i
    have hsq := rat_sq_le_sq_of_abs_le (a := res i) (b := (rVec i).abs + e i)
      (by rw [rat_abs_eq ((rVec i).abs + e i), ite_eq_left (by grind)]; exact (hRow i).2)
    have hmulAbs : (rVec i * e i).abs = (rVec i).abs * e i := by
      rw [rat_abs_mul, rat_abs_eq (e i), ite_eq_left hei]
    have hrSq : ratSq ((rVec i).abs) = ratSq (rVec i) := rat_abs_sq (rVec i)
    have hexp : ratSq ((rVec i).abs + e i) =
        ratSq ((rVec i).abs) + 2 * ((rVec i).abs * e i) + ratSq (e i) := by unfold ratSq; grind
    rw [hmulAbs, ← hrSq, ← hexp]; exact hsq
  have hSumLe := finSum_le hResPt
  rw [finSum_add, finSum_add, finSum_mul_left] at hSumLe
  have hNormRes : normSq res ≤ normSq rVec + 2 * finSum (fun i => (rVec i * e i).abs) + normSq e :=
    hSumLe
  have hCross2 : 2 * finSum (fun i => (rVec i * e i).abs) ≤ cross := by grind
  have hNormE2 : normSq e ≤ err2 := Rat.le_trans hNormE hErr2
  exact Rat.le_trans hNormRes (by grind)

public theorem primalFit_exactZero_bound {n : Nat} {res : RVec n}
    (h0 : ∀ i : Fin n, res i = 0) :
    rangeSum 0 n (fun i => ratSq (res i)) ≤ f64ValRat 0#64 := by
  rw [rangeSum_full, f64ValRat_zero,
    finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [h0 i]; unfold ratSq; grind),
    finSum_zero]
  exact Rat.le_refl

end LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
