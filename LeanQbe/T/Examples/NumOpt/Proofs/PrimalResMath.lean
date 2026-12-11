/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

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

end LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
