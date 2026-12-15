/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.McPrepCuts`: WP Proof for `l0c1_mc_prep_cuts` (`<= std3`)

Verifies `l0c1_mc_prep_cuts` (`bwen_l0_card_checker.h:1028-1063`), establishing `McPrepCutsPost`:
1. Exact `2^48` dyadic simplex weights `w_t = m_t * 2^-48` in `tile_f64[64 + t]` (`finSum w = 1`).
2. Copied cut vectors `θ_t` in `tile_theta[t * n .. (t + 1) * n)` with per-cut Cauchy-Schwarz
   radii `tile_f64[48 + t] ≥ n_coeff_hi * tau_hi` (`‖θ_t‖₂² ≤ tau_hi²`).
3. Aggregated Kelley data-fit lower bound `tile_f64[0] ≤ kelleyDataFit P.y w θ`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.McPrepCuts

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Math, Nat Micro-Kit, Dyadic Weight, & Loop-Invariant Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_add_lt {a b c d : Nat} (hb : b < c) (h : decide (a + c ≤ d) = true) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) (d_true h)
private theorem n_ne_add {a b c d x : Nat} (hb : b < c) (h : decide (a + c ≤ d) = true) :
    a + b ≠ d + x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (n_add_lt hb h) (Nat.le_add_right d x))
private theorem n_add_ne_left {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem n_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem n_add_pos_ne {a k : Nat} (h : decide (0 < a) = true) : a + k ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true h) (Nat.le_add_right a k))
private theorem n_mul8_lt64 {x : Nat} (h : x < 2 ^ 40) : 8 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (d_true rfl)) (d_true rfl)
private theorem list_row_take_len {α : Type} {xs : List α} {rows cols r : Nat}
    (hlen : xs.length = rows * cols) (hr : r < rows) :
    ((xs.drop (r * cols)).take cols).length = cols := by
  rw [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.succ_mul r cols ▸ Nat.mul_le_mul_right cols hr))

private def prefixSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => prefixSum f k + f k

private theorem prefixSum_congr {f g : Nat → Rat} :
    ∀ k : Nat, (∀ i < k, f i = g i) → prefixSum f k = prefixSum g k
  | 0, _ => rfl
  | k + 1, h => by
    unfold prefixSum
    rw [prefixSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem prefixSum_eq_finSum (f : Nat → Rat) :
    ∀ k : Nat, prefixSum f k = finSum (fun i : Fin k => f i.val)
  | 0 => rfl
  | k + 1 => by
    unfold prefixSum finSum
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    exact congrArg (· + f k) (prefixSum_eq_finSum f k)

private theorem csConsts_nCoeff_nonneg {n : Nat} {nCoeffHi etaN : BitVec 64}
    (h : CsConstsOk n nCoeffHi etaN) : 0 ≤ f64ValRat nCoeffHi := by
  rcases h with ⟨_, _, nuHi, denLo, _, _, hnu, _, hdenPos, hcoeff, _⟩
  have hnuNN : 0 ≤ f64ValRat nuHi := by
    have h1 : (0 : Rat) ≤ (n : Rat) * u64 :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
    grind
  exact Rat.le_trans (rat_div_nonneg hnuNN hdenPos) hcoeff

private theorem pow2_48_mul_pow2Z_neg48 :
    ((2 ^ 48 : Nat) : Rat) * pow2Z (-48) = 1 := by
  rw [← pow2Z_ofNat_eq 48, ← pow2Z_add]
  change pow2Z 0 = 1
  exact pow2Z_zero

private theorem one_lt_maxFinP : (1 : Rat) < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have hp : (1 : Rat) ≤ pow2Z 971 := by
    rw [← pow2Z_zero]; exact pow2Z_le_of_le (d_true rfl)
  have hm : (1 : Rat) < ((2 ^ 53 - 1 : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (d_true rfl)
  have hmul := Rat.mul_le_mul_of_nonneg_left hp (by grind : (0 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat))
  grind

private theorem mc_wt_exact {mt wt : BitVec 64}
    (h1 : 1 ≤ mt.toNat) (hhi : mt.toNat ≤ 2 ^ 48)
    (hrel : floatResultRel .d
      (UnpackedFloat.mul .binary64
        (unpackFloat .d (f64OfInt (mt.toNat : Int)))
        (unpackFloat .d 0x3CF0000000000000#64)) wt) :
    f64IsFinite wt = true ∧
    f64ValRat wt = (mt.toNat : Rat) * pow2Z (-48) ∧
    0 ≤ f64ValRat wt := by
  have hmt := uitofp64_exact_lt_2_53 mt.toNat (Nat.lt_of_le_of_lt hhi (d_true rfl))
  have ⟨hnan, hno⟩ := fmul_nearestOrOverflow hmt.1 f64IsFinite_pow2_neg48
  have hwtEq : wt = f64Mul (f64OfInt (mt.toNat : Int)) 0x3CF0000000000000#64 :=
    floatResultRel_eq_pack_of_res_not_nan hrel hnan
  have hprodNN : 0 ≤ (mt.toNat : Rat) * pow2Z (-48) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos (-48)))
  have hprodLe1 : (mt.toNat : Rat) * pow2Z (-48) ≤ 1 := by
    have hle := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hhi)
      (Rat.le_of_lt (pow2Z_pos (-48)))
    rwa [pow2_48_mul_pow2Z_neg48] at hle
  have habsLt :
      (f64ValRat (f64OfInt (mt.toNat : Int)) * f64ValRat 0x3CF0000000000000#64).abs <
        f64ValRat ivMaxFinP := by
    rw [hmt.2, f64ValRat_pow2_neg48, rat_abs_eq, ite_eq_left hprodNN]
    have h1lt := one_lt_maxFinP
    grind
  have hfinMul : f64IsFinite (f64Mul (f64OfInt (mt.toNat : Int)) 0x3CF0000000000000#64) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno habsLt
  have hvalMul := f64_u64_mul_pow2_neg48_exact h1 hhi hfinMul
  rw [← hwtEq] at hfinMul hvalMul
  exact ⟨hfinMul, hvalMul, by rw [hvalMul]; exact hprodNN⟩

private def McPrepLoopInv (P : UnifiedProb) (T : Nat) (nCoeffHi : BitVec 64)
    (tLim mSum : Nat) (barFit : BitVec 64)
    (th tf : List (BitVec 64)) : Prop :=
  tLim ≤ T ∧
  th.length = l0c1TileB * P.n ∧
  tf.length = 128 ∧
  mSum ≤ 2 ^ 48 ∧
  f64IsFinite barFit = true ∧
  (∀ k : Nat, k < tLim →
    let wk := tf.getD (64 + k) 0#64
    let ctk := tf.getD (48 + k) 0#64
    let θk : RVec P.n := fun i => f64ValRat (th.getD (k * P.n + i.val) 0#64)
    f64IsFinite wk = true ∧ 0 ≤ f64ValRat wk ∧
    f64IsFinite ctk = true ∧ 0 ≤ f64ValRat ctk ∧
    (∀ i : Fin P.n, f64IsFinite (th.getD (k * P.n + i.val) 0#64) = true) ∧
    ∃ tau_hi : BitVec 64,
      f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
      normSq θk ≤ ratSq (f64ValRat tau_hi) ∧
      f64ValRat nCoeffHi * f64ValRat tau_hi ≤ f64ValRat ctk) ∧
  prefixSum (fun k => f64ValRat (tf.getD (64 + k) 0#64)) tLim =
    (mSum : Rat) * pow2Z (-48) ∧
  f64ValRat barFit ≤
    prefixSum (fun k =>
      f64ValRat (tf.getD (64 + k) 0#64) *
        dataFitDual P.y (fun i => f64ValRat (th.getD (k * P.n + i.val) 0#64))) tLim

private theorem mcPrepLoopInv_init {P : UnifiedProb} {T : Nat} {nCoeffHi : BitVec 64}
    {th tf : List (BitVec 64)}
    (hthL : th.length = l0c1TileB * P.n) (htfL : tf.length = 128) :
    McPrepLoopInv P T nCoeffHi 0 0 0#64 th tf := by
  refine ⟨Nat.zero_le T, hthL, htfL, Nat.zero_le _, f64IsFinite_zero,
    fun _ hk => absurd hk (Nat.not_lt_zero _), ?_, ?_⟩
  · unfold prefixSum; grind
  · unfold prefixSum; rw [f64ValRat_zero]; exact Rat.le_refl

private theorem mcPrepLoopInv_step {P : UnifiedProb} {T : Nat} {nCoeffHi etaN : BitVec 64}
    {t mSum mt : Nat} {barFit barFit' wt ytLo ttHi halfTt fitT tauHi ctHi wf : BitVec 64}
    {th th' tf dthRow : List (BitVec 64)}
    (hCs : CsConstsOk P.n nCoeffHi etaN)
    (hTle : T ≤ l0c1TileB) (htLt : t < T) (hmNewLe : mSum + mt ≤ 2 ^ 48)
    (hInv : McPrepLoopInv P T nCoeffHi t mSum barFit th tf)
    (hth'L : th'.length = l0c1TileB * P.n)
    (hth'Get : ∀ k < l0c1TileB, ∀ i < P.n,
      th'.getD (k * P.n + i) 0#64 =
        if k = t then dthRow.getD i 0#64 else th.getD (k * P.n + i) 0#64)
    (hwtF : f64IsFinite wt = true) (hwtVal : f64ValRat wt = (mt : Rat) * pow2Z (-48))
    (hwtNN : 0 ≤ f64ValRat wt)
    (hdthFin : ∀ i : Fin P.n, f64IsFinite (dthRow.getD i.val 0#64) = true)
    (hytLe : f64ValRat ytLo ≤ dot P.y (fun i : Fin P.n => f64ValRat (dthRow.getD i.val 0#64)))
    (httGe : normSq (fun i : Fin P.n => f64ValRat (dthRow.getD i.val 0#64)) ≤ f64ValRat ttHi)
    (hHalfTt : f64IsFinite halfTt = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite ttHi = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi ≤ f64ValRat halfTt)
    (hFitT : f64IsFinite fitT = true →
      f64IsFinite ytLo = true ∧ f64IsFinite halfTt = true ∧
      f64ValRat fitT ≤ f64ValRat ytLo - f64ValRat halfTt)
    (hTauHi : f64IsFinite tauHi = true →
      f64IsFinite ttHi = true ∧ 0 ≤ f64ValRat ttHi ∧ 0 ≤ f64ValRat tauHi ∧
      f64ValRat ttHi ≤ ratSq (f64ValRat tauHi))
    (hCtHi : f64IsFinite ctHi = true →
      f64IsFinite nCoeffHi = true ∧ f64IsFinite tauHi = true ∧
      f64ValRat nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hWf : f64IsFinite wf = true →
      f64IsFinite wt = true ∧ f64IsFinite fitT = true ∧
      f64ValRat wf ≤ f64ValRat wt * f64ValRat fitT)
    (hBar' : f64IsFinite barFit' = true →
      f64IsFinite barFit = true ∧ f64IsFinite wf = true ∧
      f64ValRat barFit' ≤ f64ValRat barFit + f64ValRat wf)
    (hfitF : f64IsFinite fitT = true) (hctF : f64IsFinite ctHi = true)
    (hbar'F : f64IsFinite barFit' = true) :
    McPrepLoopInv P T nCoeffHi (t + 1) (mSum + mt) barFit' th'
      ((tf.set (64 + t) wt).set (48 + t) ctHi) := by
  rcases hInv with ⟨_, _, htfL, _, _, hPrev, hWSum, hFitSum⟩
  have ht16 : t < 16 := Nat.lt_of_lt_of_le htLt hTle
  let tf2 := (tf.set (64 + t) wt).set (48 + t) ctHi
  have htf2L : tf2.length = 128 := by simp [tf2, htfL]
  have hget64 : ∀ k < 16, tf2.getD (64 + k) 0#64 = if k = t then wt else tf.getD (64 + k) 0#64 := by
    intro k hk; dsimp only [tf2]
    rw [list_set_getD_eq _ _ _ _ _ (List.length_set.trans htfL ▸ n_add_lt ht16 rfl),
      ite_eq_right (n_ne_add ht16 rfl).symm,
      list_set_getD_eq _ _ _ _ _ (htfL ▸ n_add_lt ht16 rfl)]
    by_cases hkt : k = t <;> simp [hkt]
  have hget48 : ∀ k < 16, tf2.getD (48 + k) 0#64 = if k = t then ctHi else tf.getD (48 + k) 0#64 :=
    by
    intro k hk; dsimp only [tf2]
    rw [list_set_getD_eq _ _ _ _ _ (List.length_set.trans htfL ▸ n_add_lt ht16 rfl)]
    by_cases hkt : k = t
    · simp [hkt]
    · simp only [hkt, n_add_ne_left hkt, ↓reduceIte]
      rw [list_set_getD_eq _ _ _ _ _ (htfL ▸ n_add_lt ht16 rfl),
        ite_eq_right (n_ne_add hk rfl)]
  obtain ⟨_, hHalfF, hFitLe⟩ := hFitT hfitF
  obtain ⟨_, _, hHalfLe⟩ := hHalfTt hHalfF
  rw [f64ValRat_half] at hHalfLe
  obtain ⟨_, htauF, hCtLe⟩ := hCtHi hctF
  obtain ⟨_, _, htauNN, htauSq⟩ := hTauHi htauF
  have hctNN : 0 ≤ f64ValRat ctHi :=
    Rat.le_trans (Rat.mul_nonneg (csConsts_nCoeff_nonneg hCs) htauNN) hCtLe
  obtain ⟨_, hwfF, hBarLe⟩ := hBar' hbar'F
  obtain ⟨_, _, hWfLe⟩ := hWf hwfF
  have hθtEq : (fun i : Fin P.n => f64ValRat (th'.getD (t * P.n + i.val) 0#64)) =
      (fun i : Fin P.n => f64ValRat (dthRow.getD i.val 0#64)) := by
    funext i; rw [hth'Get t ht16 i.val i.isLt, ite_eq_left rfl]
  refine ⟨htLt, hth'L, htf2L, hmNewLe, hbar'F, ?_, ?_, ?_⟩
  · intro k hk
    have hk16 : k < 16 := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hk) ht16
    by_cases hkt : k = t
    · subst hkt
      rw [hget64 k hk16, hget48 k hk16, ite_eq_left rfl, ite_eq_left rfl]
      refine ⟨hwtF, hwtNN, hctF, hctNN, fun i => ?_,
        tauHi, htauF, htauNN, ?_, hCtLe⟩
      · rw [hth'Get k hk16 i.val i.isLt, ite_eq_left rfl]; exact hdthFin i
      · rw [hθtEq]; exact Rat.le_trans httGe htauSq
    · have hkOld : k < t := n_lt_of_lt_succ_ne hk hkt
      have hOld := hPrev k hkOld
      have hθkEq : (fun i : Fin P.n => f64ValRat (th'.getD (k * P.n + i.val) 0#64)) =
          (fun i : Fin P.n => f64ValRat (th.getD (k * P.n + i.val) 0#64)) := by
        funext i; rw [hth'Get k hk16 i.val i.isLt, ite_eq_right hkt]
      rw [hget64 k hk16, hget48 k hk16, ite_eq_right hkt, ite_eq_right hkt]
      refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, fun i => ?_, ?_⟩
      · rw [hth'Get k hk16 i.val i.isLt, ite_eq_right hkt]
        exact hOld.2.2.2.2.1 i
      · rw [hθkEq]; exact hOld.2.2.2.2.2
  · unfold prefixSum
    have hWS :
        prefixSum (fun k => f64ValRat (tf2.getD (64 + k) 0#64)) t =
          prefixSum (fun k => f64ValRat (tf.getD (64 + k) 0#64)) t :=
      prefixSum_congr t fun k hk => by
        rw [hget64 k (Nat.lt_trans hk ht16), ite_eq_right (Nat.ne_of_lt hk)]
    change prefixSum (fun k => f64ValRat (tf2.getD (64 + k) 0#64)) t +
      f64ValRat (tf2.getD (64 + t) 0#64) = _
    rw [hWS, hget64 t ht16, ite_eq_left rfl, hWSum, hwtVal, Rat.natCast_add]
    grind
  · unfold prefixSum
    have hPS :
        prefixSum (fun k =>
          f64ValRat (tf2.getD (64 + k) 0#64) *
            dataFitDual P.y (fun i => f64ValRat (th'.getD (k * P.n + i.val) 0#64))) t =
        prefixSum (fun k =>
          f64ValRat (tf.getD (64 + k) 0#64) *
            dataFitDual P.y (fun i => f64ValRat (th.getD (k * P.n + i.val) 0#64))) t :=
      prefixSum_congr t fun k hk => by
        have hk16 := Nat.lt_trans hk ht16
        have hkt := Nat.ne_of_lt hk
        rw [hget64 k hk16, ite_eq_right hkt]
        have hθk : (fun i : Fin P.n => f64ValRat (th'.getD (k * P.n + i.val) 0#64)) =
            (fun i : Fin P.n => f64ValRat (th.getD (k * P.n + i.val) 0#64)) := by
          funext i; rw [hth'Get k hk16 i.val i.isLt, ite_eq_right hkt]
        rw [hθk]
    change f64ValRat barFit' ≤
      prefixSum (fun k =>
        f64ValRat (tf2.getD (64 + k) 0#64) *
          dataFitDual P.y (fun i => f64ValRat (th'.getD (k * P.n + i.val) 0#64))) t +
      f64ValRat (tf2.getD (64 + t) 0#64) *
        dataFitDual P.y (fun i => f64ValRat (th'.getD (t * P.n + i.val) 0#64))
    rw [hPS, hget64 t ht16, ite_eq_left rfl, hθtEq]
    have hfitDual : f64ValRat fitT ≤
        dataFitDual P.y (fun i : Fin P.n => f64ValRat (dthRow.getD i.val 0#64)) := by
      unfold dataFitDual; grind
    have hmulLe := Rat.mul_le_mul_of_nonneg_left hfitDual hwtNN
    grind

private theorem mcPrepLoopInv_to_post {P : UnifiedProb} {T : Nat} {nCoeffHi barFit : BitVec 64}
    {th tf : List (BitVec 64)}
    (hT1 : 1 ≤ T) (hTle : T ≤ l0c1TileB)
    (hInv : McPrepLoopInv P T nCoeffHi T (2 ^ 48) barFit th tf) :
    McPrepCutsPost P T nCoeffHi th (tf.set 0 barFit) := by
  rcases hInv with ⟨_, _, htfL, _, hbarF, hAll, hWSum, hFitSum⟩
  have htf0Pos : 0 < tf.length := htfL ▸ d_true rfl
  have htf0 : (tf.set 0 barFit).getD 0 0#64 = barFit := by
    rw [list_set_getD_eq _ _ _ _ _ htf0Pos, ite_eq_left rfl]
  have htf64 : ∀ k < T, (tf.set 0 barFit).getD (64 + k) 0#64 = tf.getD (64 + k) 0#64 :=
    fun k _ => by rw [list_set_getD_eq _ _ _ _ _ htf0Pos, ite_eq_right (n_add_pos_ne rfl)]
  have htf48 : ∀ k < T, (tf.set 0 barFit).getD (48 + k) 0#64 = tf.getD (48 + k) 0#64 :=
    fun k _ => by rw [list_set_getD_eq _ _ _ _ _ htf0Pos, ite_eq_right (n_add_pos_ne rfl)]
  refine ⟨hT1, hTle, fun t => ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [htf64 t.val t.isLt, htf48 t.val t.isLt]
    exact hAll t.val t.isLt
  · have hW : prefixSum (fun k => f64ValRat ((tf.set 0 barFit).getD (64 + k) 0#64)) T =
        prefixSum (fun k => f64ValRat (tf.getD (64 + k) 0#64)) T :=
      prefixSum_congr T fun k hk => by rw [htf64 k hk]
    rw [← prefixSum_eq_finSum (fun k => f64ValRat ((tf.set 0 barFit).getD (64 + k) 0#64)) T,
      hW, hWSum, pow2_48_mul_pow2Z_neg48]
  · rw [htf0]; exact hbarF
  · unfold kelleyDataFit
    have hF :
        prefixSum (fun k =>
          f64ValRat ((tf.set 0 barFit).getD (64 + k) 0#64) *
            dataFitDual P.y (fun i => f64ValRat (th.getD (k * P.n + i.val) 0#64))) T =
        prefixSum (fun k =>
          f64ValRat (tf.getD (64 + k) 0#64) *
            dataFitDual P.y (fun i => f64ValRat (th.getD (k * P.n + i.val) 0#64))) T :=
      prefixSum_congr T fun k hk => by rw [htf64 k hk]
    rw [htf0, ← prefixSum_eq_finSum (fun k =>
      f64ValRat ((tf.set 0 barFit).getD (64 + k) 0#64) *
        dataFitDual P.y (fun i => f64ValRat (th.getD (k * P.n + i.val) 0#64))) T, hF]
    exact hFitSum

/-! ## 2. Sep-Logic Framing & Row-Split Helpers -/

private theorem sep_swap_left (P Q R : Mem 64 → Prop) :
    (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

private theorem lift_ro_from_R {P R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (Q ⋆ Rx) mR) :
    ∃ Rx, (Q ⋆ Rx) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨Rx, hRx⟩ := hro m2 h2
  refine ⟨P ⋆ Rx, ?_⟩
  have h12 : (P ⋆ (Q ⋆ Rx)) (m1 ∪ m2) := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩
  rwa [sep_swap_left] at h12

private theorem array64_row_split_mc {base : BitVec 64} {ws : List (BitVec 64)}
    {rows cols : Nat} {rBV cBV : BitVec 64}
    (hlen : ws.length = rows * cols) (hr : rBV.toNat < rows) (hcEq : cBV.toNat = cols)
    (hprod : rows * cols < 2 ^ 40) :
    array64 base ws =
      (array64 (base + rBV * cBV * 8#64) ((ws.drop (rBV.toNat * cols)).take cols) ⋆
        (array64 base (ws.take (rBV.toNat * cols)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)))
           (ws.drop (rBV.toNat * cols + cols)))) := by
  have h1 : rBV.toNat * cols ≤ ws.length := hlen ▸ Nat.mul_le_mul_right cols (Nat.le_of_lt hr)
  have h2 : rBV.toNat * cols + cols ≤ ws.length :=
    hlen ▸ (Nat.succ_mul rBV.toNat cols).symm ▸ Nat.mul_le_mul_right cols hr
  have hlt : rBV.toNat * cols < 2 ^ 40 := Nat.lt_of_le_of_lt (hlen ▸ h1) hprod
  have h2lt : rBV.toNat * cols + cols < 2 ^ 40 := Nat.lt_of_le_of_lt (hlen ▸ h2) hprod
  have hclt : cols < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_left cols _) h2lt
  have haddr : base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)) = base + rBV * cBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hcEq]
    rw [Nat.mod_eq_of_lt (n_mul8_lt64 hlt), Nat.mod_eq_of_lt (Nat.lt_trans hlt (d_true rfl)),
      show 8 % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.mul_comm _ 8 ▸ n_mul8_lt64 hlt), Nat.mul_comm]
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)) + BitVec.ofNat 64 (8 * cols) =
        base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (n_mul8_lt64 hlt), Nat.mod_eq_of_lt (n_mul8_lt64 hclt),
      Nat.mod_eq_of_lt (n_mul8_lt64 h2lt), ← Nat.mul_add, Nat.mod_eq_of_lt (n_mul8_lt64 h2lt)]
  rw [array64_split_at base ws (rBV.toNat * cols) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)))
      (ws.drop (rBV.toNat * cols)) cols (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, haddr2, haddr, sep_swap_left]

private theorem array64_row_rejoin_mc {base : BitVec 64} {ws rowNew : List (BitVec 64)}
    {rows cols : Nat} {rBV cBV : BitVec 64}
    (hlen : ws.length = rows * cols) (hrow : rowNew.length = cols)
    (hr : rBV.toNat < rows) (hcEq : cBV.toNat = cols) (hprod : rows * cols < 2 ^ 40) :
    let ws' := ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)
    ws'.length = rows * cols ∧
    (∀ k : Nat, k < rows → ∀ j : Nat, j < cols →
      ws'.getD (k * cols + j) 0#64 =
        if k = rBV.toNat then rowNew.getD j 0#64 else ws.getD (k * cols + j) 0#64) ∧
    (array64 (base + rBV * cBV * 8#64) rowNew ⋆
      (array64 base (ws.take (rBV.toNat * cols)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)))
         (ws.drop (rBV.toNat * cols + cols)))) = array64 base ws' := by
  have h1 : rBV.toNat * cols ≤ ws.length := hlen ▸ Nat.mul_le_mul_right cols (Nat.le_of_lt hr)
  have h2 : rBV.toNat * cols + cols ≤ ws.length :=
    hlen ▸ (Nat.succ_mul rBV.toNat cols).symm ▸ Nat.mul_le_mul_right cols hr
  have hlt1 : (ws.take (rBV.toNat * cols)).length = rBV.toNat * cols := List.length_take_of_le h1
  have hlen12 : (ws.take (rBV.toNat * cols) ++ rowNew).length = rBV.toNat * cols + cols := by
    rw [List.length_append, hlt1, hrow]
  have hlen' :
      (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).length =
        rows * cols := by
    rw [List.length_append, hlen12, List.length_drop, Nat.add_sub_of_le h2, hlen]
  refine ⟨hlen', ?_, ?_⟩
  · intro k _ j hj
    by_cases hlt : k < rBV.toNat
    · have hidx : k * cols + j < rBV.toNat * cols :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (Nat.succ_mul k cols ▸ Nat.mul_le_mul_right cols hlt)
      have hne : k ≠ rBV.toNat := Nat.ne_of_lt hlt
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hlen12 ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)),
        List.getElem?_append_left (hlt1 ▸ hidx), List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : k = rBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen12 ▸ Nat.add_lt_add_left hj _),
          List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq hlt1) (Nat.le_add_right _ _)),
          hlt1, Nat.add_sub_cancel_left]
      · have hgt : rBV.toNat < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hge : rBV.toNat * cols + cols ≤ k * cols + j :=
          Nat.le_trans (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right cols hgt) (Nat.le_add_right _ _)
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (hlen12 ▸ hge), hlen12, List.getElem?_drop,
          Nat.add_sub_of_le hge]
  · symm
    have hsp := array64_row_split_mc (base := base)
      (ws := ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols))
      hlen' hr hcEq hprod
    have htake : (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).take
        (rBV.toNat * cols) = ws.take (rBV.toNat * cols) := by
      rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.take_of_length_le (Nat.le_of_eq hlt1)]
    have hmid : ((ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).drop
        (rBV.toNat * cols)).take cols = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.drop_of_length_le (Nat.le_of_eq hlt1), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hrow.symm),
        List.take_of_length_le (Nat.le_of_eq hrow)]
    have hdrop : (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).drop
        (rBV.toNat * cols + cols) = ws.drop (rBV.toNat * cols + cols) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen12.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen12), List.nil_append]
    rw [htake, hmid, hdrop] at hsp; exact hsp

private def mcStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pTileAssign] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf,
      st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride,
      st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin] ⋆
    array64 (stPtr + 296#64) [st.etaN, st.minDLo])

private abbrev mcStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 288#64) st.nCoeffHi ⋆ mcStShield stPtr st

private theorem l0c1StMem_split_mc (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = mcStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi :=
  by
  unfold BwenL0C1StateMem BwenL0C1StateStruct.toWords BwenL0C1OutStruct.toWords
    mcStCells mcStShield Shield
  simp only [List.cons_append, List.nil_append]
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pTileAssign]
  let a3 := [st.pTileTheta, st.pTileF64]
  let a4 := [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta,
      st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride, st.poolLen,
      st.sp, st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin]
  let a5 := [st.nCoeffHi]
  let a6 := [st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ a6)))))) = _
  rw [array64_append, array64_append, array64_append, array64_append,
    array64_append, array64_append]
  have hl : a0.length = 4 ∧ a1.length = 3 ∧ a2.length = 8 ∧ a3.length = 2 ∧
      a4.length = 19 ∧ a5.length = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2]
  have hba1 : stPtr + BitVec.ofNat 64 (8 * 4) = stPtr + 32#64 := rfl
  have hba2 : stPtr + 32#64 + BitVec.ofNat 64 (8 * 3) = stPtr + 56#64 := by
    rw [BitVec.add_assoc]; rfl
  have hba3 : stPtr + 56#64 + BitVec.ofNat 64 (8 * 8) = stPtr + 120#64 := by
    rw [BitVec.add_assoc]; rfl
  have hba4 : stPtr + 120#64 + BitVec.ofNat 64 (8 * 2) = stPtr + 136#64 := by
    rw [BitVec.add_assoc]; rfl
  have hba5 : stPtr + 136#64 + BitVec.ofNat 64 (8 * 19) = stPtr + 288#64 := by
    rw [BitVec.add_assoc]; rfl
  have hba6 : stPtr + 288#64 + BitVec.ofNat 64 (8 * 1) = stPtr + 296#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hba1, hba2, hba3, hba4, hba5, hba6]
  have hc1 : array64 (stPtr + 32#64) a1 =
      (cell64 (stPtr + 32#64) st.cert.err_code ⋆
        (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi)) := by
    change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
      (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
        (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆ emp))) = _
    rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]
  have hc3 : array64 (stPtr + 120#64) a3 =
      (cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64) := by
    change (cell64 (stPtr + 120#64) st.pTileTheta ⋆
      (cell64 (stPtr + 120#64 + 8#64) st.pTileF64 ⋆ emp)) = _
    rw [sep_emp, show stPtr + 120#64 + 8#64 = stPtr + 128#64 by rw [BitVec.add_assoc]; rfl]
  have hc5 : array64 (stPtr + 288#64) a5 = cell64 (stPtr + 288#64) st.nCoeffHi := by
    change (cell64 (stPtr + 288#64) st.nCoeffHi ⋆ emp) = _; rw [sep_emp]
  rw [hc1, hc3, hc5]
  sep_perm!

private theorem l0c1StMem_join_mc (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    mcStCells stPtr st errC tlo thi =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_mc stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

/-! ## 3. Factored Post-Copy Cut Evaluation Sub-Proof (`mc_prep_after_copy_wp`) -/

private c0_subexpr! mcPrepAfterCopySub from l0c1_mc_prep_cuts_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_loop 1, body 0, to_jnz 1, jnzF]

private theorem mc_prep_after_copy_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    {probPtr tBV stPtr mSumBV barFit idxBV mt wt tlo thi dthPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct}
    {th tf dthR : List (BitVec 64)}
    {RprobSh RthRest RsbSh R : Mem 64 → Prop} {mI : Mem 64}
    {J1 : Cont [i64, f64, i64]}
    (hVal : ValidatedL0C1Prob ps pb P) (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hTle : tBV.toNat ≤ l0c1TileB) (hidxLt : idxBV.toNat < tBV.toNat)
    (hidx16 : idxBV.toNat < l0c1TileB) (hidx1 : (idxBV + 1).toNat = idxBV.toNat + 1)
    (hSumLe48 : mSumBV.toNat + mt.toNat ≤ 2 ^ 48)
    (hSumAdd : (mSumBV + mt).toNat = mSumBV.toNat + mt.toNat)
    (hwtF : f64IsFinite wt = true) (hwtVal : f64ValRat wt = (mt.toNat : Rat) * pow2Z (-48))
    (hwtNN : 0 ≤ f64ValRat wt)
    (hInv : McPrepLoopInv P tBV.toNat st0.nCoeffHi idxBV.toNat mSumBV.toNat barFit th tf)
    (hdthRL : dthR.length = P.n)
    (hdthPtr' : st0.pTileTheta + idxBV * ps.n * 8#64 = dthPtr)
    (hRthRest : RthRest = Shield (array64 st0.pTileTheta (th.take (idxBV.toNat * P.n)) ⋆
      array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (idxBV.toNat * P.n + P.n)))
        (th.drop (idxBV.toNat * P.n + P.n))))
    (hmI : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
        cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
        array64 dthPtr dthR ⋆ RthRest ⋆
        array64 st0.pTileF64 (tf.set (64 + idxBV.toNat) wt) ⋆ RsbSh ⋆ R) mI)
    (hErrFalse : ∀ (errC tlo' thi' : BitVec 64) (th' tf' : List (BitVec 64)) (m' : Mem 64),
      th'.length = l0c1TileB * P.n → tf'.length = 128 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo' ⋆ cell64 (stPtr + 48#64) thi' ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
        array64 st0.pTileTheta th' ⋆ array64 st0.pTileF64 tf' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (ih1 : ∀ (ys : BitVec 64 × BitVec 64 × BitVec 64 × PUnit) (m' : Mem 64),
      tBV.toNat - ys.2.2.1.toNat < tBV.toNat - idxBV.toNat →
      (∃ (tlo' thi' : BitVec 64) (th' tf' : List (BitVec 64)),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo' ⋆
          cell64 (stPtr + 48#64) thi' ⋆
          cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
          cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
          array64 st0.pTileTheta th' ⋆ array64 st0.pTileF64 tf' ⋆ RsbSh ⋆ R) m' ∧
        McPrepLoopInv P tBV.toNat st0.nCoeffHi ys.2.2.1.toNat ys.1.toNat ys.2.1 th' tf') →
      J1 ys m') :
    wp Γ Q X (mcPrepAfterCopySub probPtr stPtr ps.n st0.pTileF64 (J1, ())
      barFit idxBV (mSumBV + mt) wt dthPtr) mI := by
  unfold mcPrepAfterCopySub
  have hPn := hVal.hn; have hnM := hVal.hnM; have hyL := hVal.hyL
  have hn1M : P.n ≤ 1048576 := by unfold bwenMaxDim at hnM; exact hnM
  have hidx16' : idxBV.toNat < 16 := hidx16
  have hthL : th.length = l0c1TileB * P.n := hInv.2.1
  have htfL : tf.length = 128 := hInv.2.2.1
  let tf1 := tf.set (64 + idxBV.toNat) wt
  have htf1L : tf1.length = 128 := by simp [tf1, htfL]
  have hProdTile : l0c1TileB * P.n < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 hn1M) (d_true rfl)
  obtain ⟨hth1L, hth1Get, hThRej⟩ := array64_row_rejoin_mc
    (base := st0.pTileTheta) hthL hdthRL hidx16 hPn hProdTile
  let th1 := th.take (idxBV.toNat * P.n) ++ dthR ++ th.drop (idxBV.toNat * P.n + P.n)
  have hThRej' : (array64 dthPtr dthR ⋆ RthRest) = array64 st0.pTileTheta th1 := by
    rw [hRthRest]; dsimp only [th1]; unfold Shield; rw [← hdthPtr']; exact hThRej
  let Rmid : Mem 64 → Prop :=
    Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
      RthRest ⋆ array64 st0.pTileF64 tf1 ⋆ RsbSh ⋆ R)
  let Rcall : Mem 64 → Prop := array64 ps.pY pb.yWs ⋆ array64 dthPtr dthR ⋆ Rmid
  have hmICall : (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ Rcall) mI := by
    dsimp only [Rcall, Rmid, tf1]; unfold Shield; fperm hmI
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (ps.pY, dthPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
        (hDot (ps.pY, dthPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mI _ X
          ⟨pb.yWs, dthR, tlo, thi, Rcall, hmICall,
            fun mR hmR => ⟨⟨array64 dthPtr dthR ⋆ Rmid, by
                dsimp only [Rcall] at hmR; fperm hmR⟩,
              ⟨array64 ps.pY pb.yWs ⋆ Rmid, by
                dsimp only [Rcall] at hmR; fperm hmR⟩⟩,
            hyL.trans hPn.symm, hdthRL.trans hPn.symm,
            Nat.lt_of_le_of_lt (hPn ▸ hn1M) (d_true rfl),
            fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩)
      cases ok1
      · have hm1U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
            cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ytLo ⋆
            cell64 (stPtr + 48#64) ytHi ⋆
            cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
            cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
            array64 st0.pTileTheta th1 ⋆ array64 st0.pTileF64 tf1 ⋆ RsbSh ⋆ R) m1 := by
          rw [← hThRej']
          dsimp only [Rcall, Rmid] at hm1; unfold Shield at hm1; fperm hm1
        clear hm1
        sym => fsteps; tactic => exact hErrFalse 5#64 ytLo ytHi th1 tf1 _ hth1L htf1L (by fperm)
      obtain ⟨_, _, _, hytLeRaw, _⟩ := hok1 rfl
      let Rnorm : Mem 64 → Prop := array64 ps.pY pb.yWs ⋆ Rmid
      have hm1Norm : (cell64 (stPtr + 40#64) ytLo ⋆ cell64 (stPtr + 48#64) ytHi ⋆
          array64 dthPtr dthR ⋆ Rnorm) m1 := by
        dsimp only [Rcall] at hm1; dsimp only [Rnorm]; fperm hm1
      clear hm1 hmICall
      sym =>
        fsteps
        ftactic =>
          refine head_wp_call
            (vs := (dthPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
            (hNorm (dthPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m1 _ X
              ⟨dthR, ytLo, ytHi, Rnorm, hm1Norm, hdthRL.trans hPn.symm,
                Nat.lt_of_le_of_lt (hPn ▸ hn1M) (d_true rfl),
                fun ok2 ttLo ttHi m2 hm2Raw hok2 => ?_⟩)
          have hm2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
              cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
              cell64 (stPtr + 48#64) ttHi ⋆
              cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
              cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
              array64 st0.pTileTheta th1 ⋆ array64 st0.pTileF64 tf1 ⋆ RsbSh ⋆ R) m2 := by
            rw [← hThRej']
            dsimp only [Rnorm, Rmid] at hm2Raw; unfold Shield at hm2Raw; fperm hm2Raw
          clear hm2Raw hm1Norm
          cases ok2
          · sym => fsteps; tactic =>
              exact hErrFalse 5#64 ttLo ttHi th1 tf1 _ hth1L htf1L (by fperm)
          obtain ⟨_, _, _, hdthFinRaw, _, httGeRaw⟩ := hok2 rfl
          have hdthFin : ∀ i : Fin P.n, f64IsFinite (dthR.getD i.val 0#64) = true :=
            fun i => hdthFinRaw ⟨i.val, hPn.symm ▸ i.isLt⟩
          have hDotEq :
              dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
                (fun i : Fin ps.n.toNat => f64ValRat (dthR.getD i.val 0#64)) =
              dot P.y (fun i : Fin P.n => f64ValRat (dthR.getD i.val 0#64)) := by
            unfold dot
            have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                finSum (fun i : Fin n' =>
                  f64ValRat (pb.yWs.getD i.val 0#64) * f64ValRat (dthR.getD i.val 0#64)) =
                finSum (fun i : Fin P.n => P.y i * f64ValRat (dthR.getD i.val 0#64)) := by
              intro n' hnE; subst hnE
              exact finSum_congr fun i => by rw [(hVal.hyFin i).2]
            exact hfn ps.n.toNat hPn
          have hNormEq :
              normSq (fun i : Fin ps.n.toNat => f64ValRat (dthR.getD i.val 0#64)) =
              normSq (fun i : Fin P.n => f64ValRat (dthR.getD i.val 0#64)) := by
            unfold normSq
            have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                finSum (fun i : Fin n' => ratSq (f64ValRat (dthR.getD i.val 0#64))) =
                finSum (fun i : Fin P.n => ratSq (f64ValRat (dthR.getD i.val 0#64))) := by
              intro n' hnE; subst hnE; rfl
            exact hfn ps.n.toNat hPn
          rw [hDotEq] at hytLeRaw; rw [hNormEq] at httGeRaw
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i halfTt hHalfTt
            fcall hSubLo; rename_i fitT hFitT
            fsteps_nogrp
            fcall hSqrtHi; rename_i tauHi hTauHi
            fcall hMulHi; rename_i ctHi hCtHi
            fstep
            ftactic =>
              have hJnf1 : J () m2 := by
                apply hJ () m2; sym => fsteps_nogrp; tactic =>
                  exact hErrFalse 5#64 ttLo ttHi th1 tf1 _ hth1L htf1L (by fperm)
              clear hJ
              sym =>
                fsteps_nogrp
                fcall hMulLo; rename_i wf hWf
                fcall hAddLo; rename_i barFit' hBar'
                fsteps_nogrp
                · -- All finite: termination measure for `ih1`
                  tactic => rw [hidx1]; exact n_sub_succ_lt hidxLt
                · -- All finite: invariant for `ih1`
                  tactic =>
                    have hfitF : f64IsFinite fitT = true :=
                      (f64IsFinite_iff_expMask fitT).mpr (by assumption)
                    have hctF : f64IsFinite ctHi = true :=
                      (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
                    have hbar'F : f64IsFinite barFit' = true :=
                      (f64IsFinite_iff_expMask barFit').mpr (by assumption)
                    refine ⟨ttLo, ttHi, th1, tf1.set (48 + idxBV.toNat) ctHi, ?_, ?_⟩
                    · rw [Nat.add_comm 48 idxBV.toNat]; fperm!
                    · rw [hidx1, hSumAdd]
                      exact mcPrepLoopInv_step hCs hTle hidxLt hSumLe48 hInv hth1L hth1Get
                        hwtF hwtVal hwtNN hdthFin hytLeRaw httGeRaw hHalfTt hFitT hTauHi hCtHi
                        hWf hBar' hfitF hctF hbar'F
                · -- `!iv_is_finite(bar_fit')`
                  tactic =>
                    refine hErrFalse 5#64 ttLo ttHi th1 (tf1.set (48 + idxBV.toNat) ctHi) _
                      hth1L (by simp [htf1L]) ?_
                    rw [Nat.add_comm 48 idxBV.toNat]; fperm!

/-! ## 4. Main WP Theorem: `l0c1_mc_prep_cuts_wp` -/

public section

theorem l0c1_mc_prep_cuts_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, l0c1McPrepCutsSpec xs m Q X →
      Func.wp Γ l0c1_mc_prep_cuts_body xs m Q X := by
  rintro ⟨probPtr, wIntsPtr, thWordsPtr, tBV, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, wIntWs, thWs, st0, sb0, R, hm, hRo, hVal, hT1, hTle, hwL, hthInL, hsbWf, hCs, hQ⟩
  unfold Func.wp l0c1_mc_prep_cuts_body
  have hPn := hVal.hn; have hnM := hVal.hnM
  have hn1M : P.n ≤ 1048576 := by unfold bwenMaxDim at hnM; exact hnM
  have hT16 : tBV.toNat ≤ 16 := by unfold l0c1TileB at hTle; exact hTle
  have hProdTile : l0c1TileB * P.n < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 hn1M) (d_true rfl)
  have hProdIn : tBV.toNat * P.n < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hT16 hn1M) (d_true rfl)
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPack : ∀ (errC tlo thi : BitVec 64) (th tf : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
        array64 st0.pTileTheta th ⋆ array64 st0.pTileF64 tf ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with tileThetaWs := th, tileF64Ws := tf } ⋆ R) m' := by
    intro errC tlo thi th tf m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_mc stPtr st0 errC tlo thi]
    dsimp only [mcStCells, RprobSh, RsbSh] at hm' ⊢; unfold Shield at hm'
    fperm hm'
  have hMkWf : ∀ (th tf : List (BitVec 64)),
      th.length = l0c1TileB * P.n → tf.length = 128 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with tileThetaWs := th, tileF64Ws := tf } := by
    intro th tf h1 h2
    exact ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
      hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, h1, h2,
      hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrFalse : ∀ (errC tlo' thi' : BitVec 64) (th' tf' : List (BitVec 64)) (m' : Mem 64),
      th'.length = l0c1TileB * P.n → tf'.length = 128 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo' ⋆ cell64 (stPtr + 48#64) thi' ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
        array64 st0.pTileTheta th' ⋆ array64 st0.pTileF64 tf' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro errC tlo' thi' th' tf' m' hth'L htf'L hm'
    exact hQ false
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo', tmp_hi := thi' } }
      { sb0 with tileThetaWs := th', tileF64Ws := tf' } m'
      hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hMkWf th' tf' hth'L htf'L) (hPack errC tlo' thi' th' tf' m' hm') (fun h => nomatch h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆
      cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_mc] at hm
    dsimp only [mcStCells, RprobSh, RsbSh] at hm ⊢; unfold Shield
    fperm hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, f64, i64])
        (fun (mSumBV, barFit, idxBV, ()) mT =>
          ∃ (tlo thi : BitVec 64) (th tf : List (BitVec 64)),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
              cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
              cell64 (stPtr + 48#64) thi ⋆
              cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
              cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
              array64 st0.pTileTheta th ⋆ array64 st0.pTileF64 tf ⋆ RsbSh ⋆ R) mT ∧
            McPrepLoopInv P tBV.toNat st0.nCoeffHi idxBV.toNat mSumBV.toNat barFit th tf)
        (fun (_, _, idxBV, ()) _ => tBV.toNat - idxBV.toNat)
        (fun J1 hJ1 => by
          sym => fsteps; tactic =>
            exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, sb0.tileThetaWs, sb0.tileF64Ws, hmU,
              mcPrepLoopInv_init hsbWf.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.1⟩)
        (fun J1 (mSumBV, barFit, idxBV, ()) mT ⟨tlo, thi, th, tf, hmT, hInv⟩ ih1 => ?_)
      have hidxLe : idxBV.toNat ≤ tBV.toNat := hInv.1
      have hthL : th.length = l0c1TileB * P.n := hInv.2.1
      have htfL : tf.length = 128 := hInv.2.2.1
      have hmSumLe : mSumBV.toNat ≤ 2 ^ 48 := hInv.2.2.2.1
      by_cases hDone : tBV.toNat ≤ idxBV.toNat
      · -- Exit loop (`t == T`): check `m_sum == 2^48`, store `tf[0] = bar_fit`, return `true`!
        have hidxEq : idxBV.toNat = tBV.toNat := Nat.le_antisymm hidxLe hDone
        sym =>
          fsteps_nogrp
          · tactic => exact hErrFalse 8#64 tlo thi th tf _ hthL htfL (by fperm)
          · tactic =>
              have hmEq : mSumBV.toNat = 2 ^ 48 := by
                have hne : mSumBV = (1#64 : BitVec 64) <<< 48#64 := by assumption
                rw [hne]; decide
              rw [hidxEq, hmEq] at hInv
              exact hQ true
                { st0 with cert := { st0.cert with tmp_lo := tlo, tmp_hi := thi } }
                { sb0 with tileThetaWs := th, tileF64Ws := tf.set 0 barFit } _
                hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                (hMkWf th (tf.set 0 barFit) hthL (by simp [htfL]))
                (hPack st0.cert.err_code tlo thi th (tf.set 0 barFit) _ (by fperm!))
                (fun _ => mcPrepLoopInv_to_post hT1 hTle hInv)
      · -- Body (`t < T`)
        have hidxLt : idxBV.toNat < tBV.toNat := Nat.lt_of_not_ge hDone
        have hidx16 : idxBV.toNat < l0c1TileB := Nat.lt_of_lt_of_le hidxLt hTle
        have hidx1 := bv64_add1_toNat idxBV (Nat.lt_trans (Nat.succ_lt_succ hidx16) (d_true rfl))
        have hRwEx : ∃ Rw, (array64 wIntsPtr wIntWs ⋆ Rw) mT :=
          lift_ro_from_R (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
            cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
            cell64 (stPtr + 48#64) thi ⋆
            cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
            cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
            array64 st0.pTileTheta th ⋆ array64 st0.pTileF64 tf ⋆ RsbSh)
            (fperm% hmT) (fun mR hmR => (hRo mR hmR).1)
        obtain ⟨Rw, hRw⟩ := hRwEx
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJbad : J () mT := by
              apply hJ () mT; sym => fsteps_nogrp; tactic =>
                exact hErrFalse 8#64 tlo thi th tf _ hthL htfL (by fperm)
            clear hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                -- Validated `mt`: `1 ≤ mt ≤ 2^48` and `mSum + mt ≤ 2^48`!
                rename_i hmtNe0 hmtLeRaw hWtRel mTf1 pk hpk hpkL hmTf1
                let mt := wIntWs[idxBV.toNat]'(hwL ▸ hidxLt)
                have hmtPos : 1 ≤ mt.toNat :=
                  Nat.pos_of_ne_zero fun h0 => hmtNe0 (BitVec.eq_of_toNat_eq h0)
                have hmtLe48 : mt.toNat ≤ 2 ^ 48 := hmtLeRaw
                have hSumLe48 : mSumBV.toNat + mt.toNat ≤ 2 ^ 48 :=
                  Nat.add_comm mt.toNat mSumBV.toNat ▸ Nat.add_le_of_le_sub hmSumLe hc
                have hSumAdd : (mSumBV + mt).toNat = mSumBV.toNat + mt.toNat := by
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hSumLe48 (d_true rfl))]
                obtain ⟨hwtF, hwtVal, hwtNN⟩ := mc_wt_exact hmtPos hmtLe48 hWtRel
                let tf1 := tf.set (64 + idxBV.toNat) r
                have hpkEq : pk = tf1 := by
                  dsimp only [tf1]; rw [hpk, Nat.add_comm idxBV.toNat 64]
                rw [hpkEq] at hmTf1
                have hThSplit := array64_row_split_mc (base := st0.pTileTheta)
                  hthL hidx16 hPn hProdTile
                have hSrcSplit := array64_row_split_mc (base := thWordsPtr)
                  hthInL hidxLt hPn hProdIn
                let dthInit := (th.drop (idxBV.toNat * P.n)).take P.n
                let srcRow := (thWs.drop (idxBV.toNat * P.n)).take P.n
                have hdthInitL : dthInit.length = P.n := list_row_take_len hthL hidx16
                have hsrcRowL : srcRow.length = P.n := list_row_take_len hthInL hidxLt
                let RthRest : Mem 64 → Prop :=
                  Shield (array64 st0.pTileTheta (th.take (idxBV.toNat * P.n)) ⋆
                    array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (idxBV.toNat * P.n + P.n)))
                      (th.drop (idxBV.toNat * P.n + P.n)))
                let RcopySh : Mem 64 → Prop :=
                  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                      ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
                    cell64 (stPtr + 48#64) thi ⋆
                    cell64 (stPtr + 120#64) st0.pTileTheta ⋆
                    cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
                    RthRest ⋆ array64 st0.pTileF64 tf1 ⋆ RsbSh)
                have hSrcRo : ∀ mR, R mR →
                    ∃ Rs, (array64 (thWordsPtr + idxBV * ps.n * 8#64) srcRow ⋆ Rs) mR := by
                  intro mR hmR
                  obtain ⟨Rt, hRt⟩ := (hRo mR hmR).2
                  rw [hSrcSplit] at hRt; dsimp only [srcRow]
                  exact ⟨(array64 thWordsPtr (thWs.take (idxBV.toNat * P.n)) ⋆
                    array64 (thWordsPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.n + P.n)))
                      (thWs.drop (idxBV.toNat * P.n + P.n))) ⋆ Rt, fperm% hRt⟩
                have h8eq : (8#64 : BitVec 64) = 8 := rfl
                try rw [h8eq]
                generalize hdthPtr : st0.pTileTheta + idxBV * ps.n * 8 = dthPtr
                generalize hsrcPtr : thWordsPtr + idxBV * ps.n * 8 = srcPtr
                have hdthPtr' : st0.pTileTheta + idxBV * ps.n * 8#64 = dthPtr := hdthPtr
                have hsrcPtr' : thWordsPtr + idxBV * ps.n * 8#64 = srcPtr := hsrcPtr
                rw [hdthPtr'] at hThSplit
                rw [hsrcPtr'] at hSrcRo
                refine wp_loop_inv (ts := [i64])
                  (fun (iBV, ()) mI =>
                    ∃ dthR : List (BitVec 64),
                      (array64 dthPtr dthR ⋆ RcopySh ⋆ R) mI ∧
                      dthR.length = P.n ∧ iBV.toNat ≤ P.n)
                  (fun (iBV, ()) _ => P.n - iBV.toNat)
                  (fun Ji hJi => by
                    sym => fsteps; tactic =>
                      refine ⟨dthInit, ?_, hdthInitL, Nat.zero_le _⟩
                      have h1 : array64 st0.pTileTheta th = (array64 dthPtr dthInit ⋆ RthRest) :=
                        by dsimp only [dthInit, RthRest]; unfold Shield; exact hThSplit
                      rw [h1] at hmTf1
                      dsimp only [RcopySh]; unfold Shield; fperm hmTf1)
                  (fun Ji (iBV, ()) mI ⟨dthR, hmI, hdthRL, hiLe⟩ ihi => ?_)
                by_cases hiDone : P.n ≤ iBV.toNat
                · -- Exit inner copy loop → delegate to `mc_prep_after_copy_wp`!
                  have hmIExp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                        ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
                      cell64 (stPtr + 48#64) thi ⋆
                      cell64 (stPtr + 120#64) st0.pTileTheta ⋆
                      cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ mcStShield stPtr st0 ⋆
                      array64 dthPtr dthR ⋆ RthRest ⋆
                      array64 st0.pTileF64 (tf.set (64 + idxBV.toNat) r) ⋆ RsbSh ⋆ R) mI := by
                    dsimp only [RcopySh, tf1] at hmI; unfold Shield at hmI; fperm hmI
                  sym =>
                    fstep
                    fstep
                    ftactic =>
                      fsplit_wp (mc_prep_after_copy_wp hAddLo hSubLo hMulLo hMulHi hSqrtHi hDot
                        hNorm hVal hCs hTle hidxLt hidx16 hidx1 hSumLe48 hSumAdd hwtF hwtVal hwtNN
                        hInv hdthRL hdthPtr' rfl hmIExp hErrFalse ih1)
                · -- Inner copy loop body (`i < n`): `dth[i] = c0_bits_to_f64(src[i])`
                  have hiLt : iBV.toNat < P.n := Nat.lt_of_not_ge hiDone
                  have hi1 := bv64_add1_toNat iBV
                    (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hiLt hn1M)) (d_true rfl))
                  have hRsEx : ∃ Rs, (array64 srcPtr srcRow ⋆ Rs) mI :=
                    lift_ro_from_R (P := array64 dthPtr dthR ⋆ RcopySh) hmI hSrcRo
                  obtain ⟨Rs, hRs⟩ := hRsEx
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hi1]; exact n_sub_succ_lt hiLt
                    · tactic =>
                        rename_i pk2 hpk2 _ hmPost
                        exact ⟨pk2, fperm% hmPost,
                          by rw [hpk2, List.length_set, hdthRL], hi1 ▸ hiLt⟩

end

#assert_std3 l0c1_mc_prep_cuts_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.McPrepCuts
