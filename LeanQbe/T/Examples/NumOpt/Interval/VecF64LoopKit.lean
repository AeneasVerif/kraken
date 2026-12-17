/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge3
public import LeanQbe.T.Logic.FrameCalc.HeadRules
public import Init.Data.Rat.Lemmas
import LeanQbe.T.Examples.NumOpt.Proofs.Common
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.VecF64LoopKit`: Width-Polymorphic SIMD Loop-Invariant Kit (`<= std3`)

Reusable width-polymorphic (`d : Nat`, supporting `v2f64`/`v4f64`/`v8f64` and `1x`/`2x`
unrolling) proof kit for vectorized FMA dot-reductions and packed-slice array updates:
1. `VecFmaTreeInv` / `VecFmaDotInv`: generic `L`-lane strided FMA dot invariant,
   `vecFmaDotInv_init`, `vecFmaDotInv_step1`, `vecFmaDotInv_step2`,
   `vecFmaTreeInv_halve` / `vecFmaDotInv_halve`, and `vecFmaTreeInv_to_fmaTailInv`.
2. `VecFmaNonneg`: lane-wise nonnegativity companion for fused dot+norm loops
   (`vecFmaNonneg_step`, `vecFmaNonneg_halve`).
3. `PrefixInv` & `vecPrefixInv_splice_step`: generic packed-slice array update step
   for `bwen_vsolv_axpy` and `bwen_primal_upper`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit

open LeanQbe.T FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec LeanQbe.T.Examples.NumOpt.Proofs

public section

/-! ## 1. Range-Fold Helpers & FMA Error Arithmetic -/

/-- Sum of `f 0 + f 1 + ... + f (m - 1)` via `List.foldl`. -/
@[expose] public def rangeFold (f : Nat → Rat) (m : Nat) : Rat :=
  (List.range m).foldl (fun acc k => acc + f k) 0

public theorem rangeFold_zero (f : Nat → Rat) : rangeFold f 0 = 0 := rfl

public theorem rangeFold_succ (f : Nat → Rat) (m : Nat) :
    rangeFold f (m + 1) = rangeFold f m + f m := by
  unfold rangeFold
  rw [List.range_succ, List.foldl_append]
  rfl

public theorem rangeFold_abs_le_sum (f : Nat → Rat) :
    ∀ m : Nat, 0 ≤ rangeFold (fun k => (f k).abs) m ∧
      (rangeFold f m).abs ≤ rangeFold (fun k => (f k).abs) m
  | 0 => by simp [rangeFold_zero]
  | m + 1 => by
    obtain ⟨hnn, habs⟩ := rangeFold_abs_le_sum f m
    rw [rangeFold_succ, rangeFold_succ]
    have h1 := rat_abs_nonneg (f m)
    have h2 := rat_abs_add_le (rangeFold f m) (f m)
    exact ⟨by grind, by grind⟩

/-- Combining even and odd strided sums collapses stride `2 * S` into stride `S`. -/
public theorem rangeFold_halve (f : Nat → Rat) (S l : Nat) :
    ∀ m : Nat,
      rangeFold (fun k => f (2 * S * k + l)) m +
        rangeFold (fun k => f (2 * S * k + (S + l))) m =
      rangeFold (fun k => f (S * k + l)) (2 * m)
  | 0 => by simp [rangeFold_zero]; grind
  | m + 1 => by
    have ih := rangeFold_halve f S l m
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [rangeFold_succ, rangeFold_succ, h2, rangeFold_succ, rangeFold_succ, ← ih]
    have h1 : S * (2 * m) + l = 2 * S * m + l := by grind
    have h3 : S * (2 * m + 1) + l = 2 * S * m + (S + l) := by grind
    rw [h1, h3]; grind

private theorem fma_c_eta_step {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ 1 + u)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) by rw [ratPow_succ]; grind] at h2
  rw [Rat.natCast_add]; grind

private theorem fma_lane_step_sound {aBit bBit sOld sNew : BitVec 64}
    {E0 A0 c0 : Rat} {d0 : Nat}
    (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit) (unpackFloat .d sOld)) sNew)
    (hsNewF : f64IsFinite sNew = true)
    (hPrev : f64IsFinite sOld = true →
      (f64ValRat sOld - E0).abs ≤ (ratPow (1 + u64) d0 - 1) * A0 + c0 * eta64) :
    f64IsFinite aBit = true ∧ f64IsFinite bBit = true ∧ f64IsFinite sOld = true ∧
    (f64ValRat sNew - (E0 + f64ValRat aBit * f64ValRat bBit)).abs ≤
      (ratPow (1 + u64) (d0 + 1) - 1) * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) +
      ((1 + u64) * c0 + 1) * eta64 := by
  have hsEq : sNew = f64Fma aBit bBit sOld := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  obtain ⟨haF, hbF, hsOldF⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsNewF)
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hA0 hE0 (hPrev hsOldF)
    (hsEq ▸ ffma_mixedRnErr haF hbF hsOldF (hsEq ▸ hsNewF))
  exact ⟨haF, hbF, hsOldF, hstep⟩

/-- Depth bound after `k` halvings from `q ≥ 1` chunks: `q + k ≤ 2 ^ k * q`. -/
public theorem vecFma_halve_depth_le (k q : Nat) (hq : 1 ≤ q) : q + k ≤ 2 ^ k * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) * q = 2 ^ k * q + 2 ^ k * q := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.two_mul]
    have hge1 : 1 ≤ 2 ^ k * q := by
      have := Nat.two_pow_pos k
      exact Nat.mul_pos this hq
    omega

/-! ## 2. Generic `L`-Lane Strided FMA Dot & Reduction-Tree Invariants -/

/-- Generic `L`-lane strided FMA reduction-tree invariant at error depth `depth`. -/
@[expose] public def VecFmaTreeInv (L depth : Nat) (as bs : List (BitVec 64)) (nL : Nat)
    (laneVal : Fin L → BitVec 64) (i : BitVec 64) : Prop :=
  0 < L ∧ i.toNat ≤ nL ∧ i.toNat % L = 0 ∧
  let q := i.toNat / L
  let fa (k : Nat) : Rat := f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  (i.toNat = 0 → ∀ l : Fin L, laneVal l = 0#64) ∧
  ((∀ l : Fin L, f64IsFinite (laneVal l) = true) →
    (∀ k < i.toNat,
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∀ l : Fin L, ∃ c : Rat, c ≤ (q : Rat) * ratPow (1 + u64) depth ∧
      (f64ValRat (laneVal l) - rangeFold (fun k => fa (L * k + l.val)) q).abs ≤
        (ratPow (1 + u64) depth - 1) *
          rangeFold (fun k => (fa (L * k + l.val)).abs) q + c * eta64)

/-- Generic `L`-lane strided FMA dot-loop invariant (`depth = i.toNat / L`). -/
@[expose] public def VecFmaDotInv (L : Nat) (as bs : List (BitVec 64)) (nL : Nat)
    (laneVal : Fin L → BitVec 64) (i : BitVec 64) : Prop :=
  VecFmaTreeInv L (i.toNat / L) as bs nL laneVal i

/-- Scalar FMA tail-loop invariant (matches `Iv64.fmaTailInv` and `Float64ModelBridge3`). -/
@[expose] public def FmaTailInv (as bs : List (BitVec 64)) (n : Nat)
    (s : BitVec 64) (i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let E := rangeFold fa i.toNat
  let A := rangeFold (fun k => (fa k).abs) i.toNat
  f64IsFinite s = true →
    (∀ k < i.toNat,
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ d c_eta, d ≤ i.toNat ∧ c_eta ≤ (i.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - E).abs ≤ (ratPow (1 + u64) d - 1) * A + c_eta * eta64

/-- Concatenate two `2^d`-lane `f64` vectors into a `2^(d+1)`-lane accessor. -/
@[expose] public def pairLane (d : Nat) (v0 v1 : Val (Ty.vec d f64))
    (l : Fin (2 ^ (d + 1))) : BitVec 64 :=
  if l.val < 2 ^ d then lane d v0 l.val else lane d v1 (l.val - 2 ^ d)

public theorem pairLane_eq_lane_succ (k : Nat) (v : Val (Ty.vec (k + 1) f64)) :
    pairLane k v.1 v.2 = fun l => lane (k + 1) v l.val := by
  funext l; rfl

/-- Initial `VecFmaDotInv` at `i = 0#64` with all lanes zero. -/
public theorem vecFmaDotInv_init {L : Nat} (hL : 0 < L)
    (as bs : List (BitVec 64)) (nL : Nat) :
    VecFmaDotInv L as bs nL (fun _ => 0#64) 0#64 := by
  refine ⟨hL, Nat.zero_le _, Nat.zero_mod _, fun _ _ => rfl, fun _ => ?_⟩
  refine ⟨fun k hk => by simp at hk, fun _ => ⟨0, by simp [ratPow_zero], ?_⟩⟩
  simp [rangeFold_zero, f64ValRat_zero, ratPow_zero]; grind

private theorem vecFmaDotInv_step_lanes {k : Nat} {as bs : List (BitVec 64)} {nL : Nat}
    {laneOld laneNew : Fin (2 ^ k) → BitVec 64} {i : BitVec 64}
    (hk : k ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ k = 0) (hnL64 : nL < 2 ^ 64)
    (hInv : VecFmaDotInv (2 ^ k) as bs nL laneOld i)
    (hRel : ∀ l : Fin (2 ^ k), floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + l.val) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + l.val) 0#64))
      (unpackFloat .d (laneOld l))) (laneNew l)) :
    VecFmaDotInv (2 ^ k) as bs nL laneNew (i + BitVec.ofNat 64 (2 ^ k)) := by
  rcases hInv with ⟨hLpos, hiLe, hiMod, _, hfinPrev⟩
  have hnLeq : nL - nL % 2 ^ k = nL := by omega
  have hmeas := bv64_measure_sub_pow2 hk (by omega : i.toNat < nL - nL % 2 ^ k) hiMod hnL64
  rw [hnLeq] at hmeas
  obtain ⟨hiAdd, _, _, hiAddLe, hiAddMod⟩ := hmeas
  have hqStep : (i + BitVec.ofNat 64 (2 ^ k)).toNat / 2 ^ k = i.toNat / 2 ^ k + 1 := by
    rw [hiAdd, Nat.add_div_right _ hLpos]
  refine ⟨hLpos, hiAddLe, hiAddMod, fun h0 => by rw [hiAdd] at h0; omega, fun hfinNew => ?_⟩
  have hfinOld : ∀ l : Fin (2 ^ k), f64IsFinite (laneOld l) = true := fun l =>
    (f64IsFinite_operands_of_ffma
      ((floatResultRel_eq_pack_of_finite (hRel l) (hfinNew l)).2 ▸ hfinNew l)).2.2
  obtain ⟨hfinK, hLanes⟩ := hfinPrev hfinOld
  let q := i.toNat / 2 ^ k
  have hLq : 2 ^ k * q = i.toNat := by
    have := Nat.div_add_mod i.toNat (2 ^ k)
    rw [hiMod, Nat.add_zero] at this
    exact this
  let fa : Nat → Rat := fun m => f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64)
  refine ⟨fun m hm => ?_, fun l => ?_⟩
  · rw [hiAdd] at hm
    by_cases hlt : m < i.toNat
    · exact hfinK m hlt
    · let l : Fin (2 ^ k) := ⟨m - i.toNat, by omega⟩
      have hmEq : i.toNat + l.val = m := by dsimp [l]; omega
      have hrl := hRel l
      rw [hmEq] at hrl
      have hEq := (floatResultRel_eq_pack_of_finite hrl (hfinNew l)).2
      have hops := f64IsFinite_operands_of_ffma (hEq ▸ hfinNew l)
      exact ⟨hops.1, hops.2.1⟩
  · obtain ⟨c, hc, hbd⟩ := hLanes l
    have hB := rangeFold_abs_le_sum (fun m => fa (2 ^ k * m + l.val)) q
    have hS := fma_lane_step_sound hB.1 hB.2 (hRel l) (hfinNew l) (fun _ => hbd)
    refine ⟨(1 + u64) * c + 1, ?_, ?_⟩
    · rw [hqStep]
      exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc
    · rw [hqStep, rangeFold_succ, rangeFold_succ, hLq]
      exact hS.2.2.2

/-- Single-vector `Ty.vec d f64` FMA loop step (`L = 2^d`): closes all `2^d` lanes in 1 call. -/
public theorem vecFmaDotInv_step1 {d : Nat} {as bs : List (BitVec 64)} {nL : Nat}
    {va vb acc acc' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hd : d ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ d = 0) (hnL64 : nL < 2 ^ 64)
    (hInv : VecFmaDotInv (2 ^ d) as bs nL (fun l => lane d acc l.val) i)
    (hRel : vecFloatRel3 UnpackedFloat.fma d va vb acc acc')
    (hva : ∀ l : Fin (2 ^ d), lane d va l.val = as.getD (i.toNat + l.val) 0#64)
    (hvb : ∀ l : Fin (2 ^ d), lane d vb l.val = bs.getD (i.toNat + l.val) 0#64) :
    VecFmaDotInv (2 ^ d) as bs nL (fun l => lane d acc' l.val)
      (i + BitVec.ofNat 64 (2 ^ d)) := by
  refine vecFmaDotInv_step_lanes hd hiLt hnLMod hnL64 hInv fun l => ?_
  have h := vecFloatRel3_lane UnpackedFloat.fma d va vb acc acc' hRel l.val
  rwa [hva l, hvb l] at h

/-- 2x-unrolled `Ty.vec d f64` FMA loop step (`L = 2^(d+1)`): closes all `2^(d+1)` lanes. -/
public theorem vecFmaDotInv_step2 {d : Nat} {as bs : List (BitVec 64)} {nL : Nat}
    {va0 vb0 acc0 acc0' va1 vb1 acc1 acc1' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hd : d + 1 ≤ 63) (hiLt : i.toNat < nL) (hnLMod : nL % 2 ^ (d + 1) = 0) (hnL64 : nL < 2 ^ 64)
    (hInv : VecFmaDotInv (2 ^ (d + 1)) as bs nL (pairLane d acc0 acc1) i)
    (hRel0 : vecFloatRel3 UnpackedFloat.fma d va0 vb0 acc0 acc0')
    (hRel1 : vecFloatRel3 UnpackedFloat.fma d va1 vb1 acc1 acc1')
    (hva0 : ∀ l : Fin (2 ^ d), lane d va0 l.val = as.getD (i.toNat + l.val) 0#64)
    (hvb0 : ∀ l : Fin (2 ^ d), lane d vb0 l.val = bs.getD (i.toNat + l.val) 0#64)
    (hva1 : ∀ l : Fin (2 ^ d), lane d va1 l.val = as.getD (i.toNat + 2 ^ d + l.val) 0#64)
    (hvb1 : ∀ l : Fin (2 ^ d), lane d vb1 l.val = bs.getD (i.toNat + 2 ^ d + l.val) 0#64) :
    VecFmaDotInv (2 ^ (d + 1)) as bs nL (pairLane d acc0' acc1')
      (i + BitVec.ofNat 64 (2 ^ (d + 1))) := by
  refine vecFmaDotInv_step_lanes hd hiLt hnLMod hnL64 hInv fun l => ?_
  unfold pairLane
  by_cases hlt : l.val < 2 ^ d
  · simp only [hlt, ↓reduceIte]
    have h := vecFloatRel3_lane UnpackedFloat.fma d va0 vb0 acc0 acc0' hRel0 l.val
    rwa [hva0 ⟨l.val, hlt⟩, hvb0 ⟨l.val, hlt⟩] at h
  · simp only [hlt, ↓reduceIte]
    have hlt1 : l.val - 2 ^ d < 2 ^ d := by
      have hlLt : l.val < 2 ^ (d + 1) := l.isLt
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      omega
    have h := vecFloatRel3_lane UnpackedFloat.fma d va1 vb1 acc1 acc1' hRel1 (l.val - 2 ^ d)
    have hidx : i.toNat + 2 ^ d + (l.val - 2 ^ d) = i.toNat + l.val := by omega
    rw [hva1 ⟨l.val - 2 ^ d, hlt1⟩, hvb1 ⟨l.val - 2 ^ d, hlt1⟩, hidx] at h
    exact h

/-- Inductive halving step (`2^(k+1) → 2^k`): matches `vadd acc0 acc1` and every level of
`c0_v{4,8}f64_hsum`. -/
public theorem vecFmaTreeInv_halve {k depth : Nat} {as bs : List (BitVec 64)} {nL : Nat}
    {vLo vHi vSum : Val (Ty.vec k f64)} {i : BitVec 64}
    (hInv : VecFmaTreeInv (2 ^ (k + 1)) depth as bs nL (pairLane k vLo vHi) i)
    (hRel : vecFloatRel2 UnpackedFloat.add k vLo vHi vSum) :
    VecFmaTreeInv (2 ^ k) (depth + 1) as bs nL (fun l => lane k vSum l.val) i := by
  rcases hInv with ⟨_, hiLe, hiMod, hz0, hfinPrev⟩
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : 2 ^ (k + 1) * (i.toNat / 2 ^ (k + 1)) = i.toNat := by
    have := Nat.div_add_mod i.toNat (2 ^ (k + 1))
    rw [hiMod, Nat.add_zero] at this
    exact this
  have heq : i.toNat = 2 ^ k * (2 * (i.toNat / 2 ^ (k + 1))) := by
    rw [← hdiv, hpow2]; grind
  have hiModK : i.toNat % 2 ^ k = 0 := by
    rw [heq, Nat.mul_mod_right]
  have hq2 : i.toNat / 2 ^ k = 2 * (i.toNat / 2 ^ (k + 1)) := by
    conv => lhs; rw [heq]
    exact Nat.mul_div_cancel_left _ hpowPos
  refine ⟨hpowPos, hiLe, hiModK, ?_, ?_⟩
  · intro hi0 l
    have hlo : lane k vLo l.val = 0#64 := by
      have h := hz0 hi0 ⟨l.val, by omega⟩
      simpa [pairLane, l.isLt] using h
    have hhi : lane k vHi l.val = 0#64 := by
      have h := hz0 hi0 ⟨2 ^ k + l.val, by omega⟩
      have hnot : ¬(2 ^ k + l.val < 2 ^ k) := by omega
      simpa [pairLane, hnot, Nat.add_sub_cancel_left] using h
    have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val
    rw [hlo, hhi] at hr
    exact (floatResultRel_eq_pack_of_res_not_nan hr (by decide)).trans (by decide)
  · intro hfinSum
    have hfinPair : ∀ l : Fin (2 ^ (k + 1)), f64IsFinite (pairLane k vLo vHi l) = true := by
      intro l
      unfold pairLane
      by_cases hlt : l.val < 2 ^ k
      · simp only [hlt, ↓reduceIte]
        have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val
        have hsf : f64IsFinite (lane k vSum l.val) = true := hfinSum ⟨l.val, hlt⟩
        have heq : lane k vSum l.val = f64Add (lane k vLo l.val) (lane k vHi l.val) :=
          (floatResultRel_eq_pack_of_finite hr hsf).2
        exact (f64IsFinite_operands_of_fadd (heq ▸ hsf)).1
      · simp only [hlt, ↓reduceIte]
        have hlt1 : l.val - 2 ^ k < 2 ^ k := by omega
        have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel (l.val - 2 ^ k)
        have hsf : f64IsFinite (lane k vSum (l.val - 2 ^ k)) = true :=
          hfinSum ⟨l.val - 2 ^ k, hlt1⟩
        have heq : lane k vSum (l.val - 2 ^ k) =
            f64Add (lane k vLo (l.val - 2 ^ k)) (lane k vHi (l.val - 2 ^ k)) :=
          (floatResultRel_eq_pack_of_finite hr hsf).2
        exact (f64IsFinite_operands_of_fadd (heq ▸ hsf)).2
    obtain ⟨hfinK, hLanes⟩ := hfinPrev hfinPair
    refine ⟨hfinK, fun l => ?_⟩
    let q := i.toNat / 2 ^ (k + 1)
    let fa : Nat → Rat := fun m => f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64)
    have hltLo : l.val < 2 ^ (k + 1) := by omega
    have hltHi : 2 ^ k + l.val < 2 ^ (k + 1) := by omega
    obtain ⟨cLo, hcLo, hbdLo⟩ := hLanes ⟨l.val, hltLo⟩
    obtain ⟨cHi, hcHi, hbdHi⟩ := hLanes ⟨2 ^ k + l.val, hltHi⟩
    have hnot : ¬(2 ^ k + l.val < 2 ^ k) := by omega
    simp only [pairLane, l.isLt, ↓reduceIte] at hbdLo
    simp only [pairLane, hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hbdHi
    have hr := vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val
    have hsf : f64IsFinite (lane k vSum l.val) = true := hfinSum l
    have hEq : lane k vSum l.val = f64Add (lane k vLo l.val) (lane k vHi l.val) :=
      (floatResultRel_eq_pack_of_finite hr hsf).2
    obtain ⟨hloF, hhiF⟩ := f64IsFinite_operands_of_fadd (hEq ▸ hsf)
    have hB0 := rangeFold_abs_le_sum (fun m => fa (2 ^ (k + 1) * m + l.val)) q
    have hB1 := rangeFold_abs_le_sum (fun m => fa (2 ^ (k + 1) * m + (2 ^ k + l.val))) q
    have hcomb := fmaAdd_combine_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
      hB0.1 hB1.1 hB0.2 hB1.2 hbdLo hbdHi
      (hEq ▸ fadd_exact_subnormal_relErr hloF hhiF (hEq ▸ hsf))
    rw [Nat.max_self] at hcomb
    refine ⟨(1 + u64) * (cLo + cHi), ?_, ?_⟩
    · rw [hq2, Rat.natCast_mul]
      have hsum : cLo + cHi ≤ ((2 : Nat) : Rat) * (q : Rat) * ratPow (1 + u64) depth := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_left hsum (by have := u64_pos; grind : 0 ≤ 1 + u64)
      rw [ratPow_succ]; grind
    · rw [hq2]
      have hE := rangeFold_halve fa (2 ^ k) l.val q
      have hA := rangeFold_halve (fun m => (fa m).abs) (2 ^ k) l.val q
      rw [← hpow2] at hE hA
      rw [← hE, ← hA]
      exact hcomb

/-- Halving step directly from `VecFmaDotInv`. -/
public theorem vecFmaDotInv_halve {k : Nat} {as bs : List (BitVec 64)} {nL : Nat}
    {vLo vHi vSum : Val (Ty.vec k f64)} {i : BitVec 64}
    (hInv : VecFmaDotInv (2 ^ (k + 1)) as bs nL (pairLane k vLo vHi) i)
    (hRel : vecFloatRel2 UnpackedFloat.add k vLo vHi vSum) :
    VecFmaTreeInv (2 ^ k) (i.toNat / 2 ^ (k + 1) + 1) as bs nL
      (fun l => lane k vSum l.val) i :=
  vecFmaTreeInv_halve hInv hRel

/-- `VecFmaTreeInv` is monotone in `depth`. -/
public theorem vecFmaTreeInv_mono {L d1 d2 : Nat} {as bs : List (BitVec 64)} {nL : Nat}
    {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hd : d1 ≤ d2) (hInv : VecFmaTreeInv L d1 as bs nL laneVal i) :
    VecFmaTreeInv L d2 as bs nL laneVal i := by
  rcases hInv with ⟨hL, hiLe, hiMod, hz0, hfin⟩
  refine ⟨hL, hiLe, hiMod, hz0, fun hfinL => ?_⟩
  obtain ⟨hfinK, hLanes⟩ := hfin hfinL
  have hpow : ratPow (1 + u64) d1 ≤ ratPow (1 + u64) d2 :=
    ratPow_mono_of_ge_one (by have := u64_pos; grind) hd
  refine ⟨hfinK, fun l => ?_⟩
  obtain ⟨c, hc, hbd⟩ := hLanes l
  have hAnn := (rangeFold_abs_le_sum
    (fun k => f64ValRat (as.getD (L * k + l.val) 0#64) *
      f64ValRat (bs.getD (L * k + l.val) 0#64)) (i.toNat / L)).1
  have hqnn : (0 : Rat) ≤ ((i.toNat / L : Nat) : Rat) := Rat.natCast_nonneg
  have hc2 : ((i.toNat / L : Nat) : Rat) * ratPow (1 + u64) d1 ≤
      ((i.toNat / L : Nat) : Rat) * ratPow (1 + u64) d2 :=
    Rat.mul_le_mul_of_nonneg_left hpow hqnn
  have hterm : (ratPow (1 + u64) d1 - 1) *
      rangeFold (fun k => (f64ValRat (as.getD (L * k + l.val) 0#64) *
        f64ValRat (bs.getD (L * k + l.val) 0#64)).abs) (i.toNat / L) ≤
      (ratPow (1 + u64) d2 - 1) *
      rangeFold (fun k => (f64ValRat (as.getD (L * k + l.val) 0#64) *
        f64ValRat (bs.getD (L * k + l.val) 0#64)).abs) (i.toNat / L) :=
    Rat.mul_le_mul_of_nonneg_right (by grind) hAnn
  exact ⟨c, Rat.le_trans hc hc2, by grind⟩

private theorem rangeFold_split4 (f : Nat → Rat) :
    ∀ q : Nat,
      (rangeFold (fun k => f (4 * k + 0)) q + rangeFold (fun k => f (4 * k + 1)) q) +
      (rangeFold (fun k => f (4 * k + 2)) q + rangeFold (fun k => f (4 * k + 3)) q) =
      rangeFold f (4 * q)
  | 0 => by simp [rangeFold_zero]; grind
  | q + 1 => by
    have ih := rangeFold_split4 f q
    have h4 : 4 * (q + 1) = (((4 * q + 1) + 1) + 1) + 1 := by omega
    rw [rangeFold_succ, rangeFold_succ, rangeFold_succ, rangeFold_succ, h4,
      rangeFold_succ, rangeFold_succ, rangeFold_succ, rangeFold_succ, ← ih]
    simp only [Nat.add_zero]; grind

/-- 4-lane horizontal sum `((s0 + s1) + (s2 + s3))` matching `c0_v4f64_hsum` and the lower half
of `c0_v8f64_hsum`. -/
public theorem vecFmaTreeInv4_hsum {depth : Nat} {as bs : List (BitVec 64)} {nL : Nat}
    {v : Val (Ty.vec 2 f64)} {a01 a23 r i : BitVec 64}
    (hInv : VecFmaTreeInv 4 depth as bs nL (fun l => lane 2 v l.val) i)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 0)) (unpackFloat .d (lane 2 v 1))) a01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 2)) (unpackFloat .d (lane 2 v 3))) a23)
    (hr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) r) :
    VecFmaTreeInv 1 (depth + 2) as bs nL (fun _ => r) i := by
  rcases hInv with ⟨_, hiLe, hiMod, hz0, hfinPrev⟩
  have h4q : 4 * (i.toNat / 4) = i.toNat := by omega
  refine ⟨Nat.zero_lt_one, hiLe, Nat.mod_one _, ?_, ?_⟩
  · intro hi0 _
    have h0 : lane 2 v 0 = 0#64 := hz0 hi0 ⟨0, by decide⟩
    have h1 : lane 2 v 1 = 0#64 := hz0 hi0 ⟨1, by decide⟩
    have h2 : lane 2 v 2 = 0#64 := hz0 hi0 ⟨2, by decide⟩
    have h3 : lane 2 v 3 = 0#64 := hz0 hi0 ⟨3, by decide⟩
    rw [h0, h1] at h01; rw [h2, h3] at h23
    have ha01 : a01 = 0#64 :=
      (floatResultRel_eq_pack_of_res_not_nan h01 (by decide)).trans (by decide)
    have ha23 : a23 = 0#64 :=
      (floatResultRel_eq_pack_of_res_not_nan h23 (by decide)).trans (by decide)
    rw [ha01, ha23] at hr
    exact (floatResultRel_eq_pack_of_res_not_nan hr (by decide)).trans (by decide)
  · intro hfinR
    have hrF : f64IsFinite r = true := hfinR ⟨0, by decide⟩
    have hrEq : r = f64Add a01 a23 := (floatResultRel_eq_pack_of_finite hr hrF).2
    obtain ⟨ha01F, ha23F⟩ := f64IsFinite_operands_of_fadd (hrEq ▸ hrF)
    have ha01Eq : a01 = f64Add (lane 2 v 0) (lane 2 v 1) :=
      (floatResultRel_eq_pack_of_finite h01 ha01F).2
    have ha23Eq : a23 = f64Add (lane 2 v 2) (lane 2 v 3) :=
      (floatResultRel_eq_pack_of_finite h23 ha23F).2
    obtain ⟨h0F, h1F⟩ := f64IsFinite_operands_of_fadd (ha01Eq ▸ ha01F)
    obtain ⟨h2F, h3F⟩ := f64IsFinite_operands_of_fadd (ha23Eq ▸ ha23F)
    have hfin4 : ∀ l : Fin 4, f64IsFinite (lane 2 v l.val) = true := fun ⟨l, hl⟩ => by
      match l, hl with
      | 0, _ => exact h0F | 1, _ => exact h1F | 2, _ => exact h2F | 3, _ => exact h3F
    obtain ⟨hfinK, hLanes⟩ := hfinPrev hfin4
    refine ⟨hfinK, fun l => ?_⟩
    have hl0 : l.val = 0 := by omega
    let q := i.toNat / 4
    let fa : Nat → Rat := fun m => f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64)
    obtain ⟨c0, hc0, hbd0⟩ := hLanes ⟨0, by decide⟩
    obtain ⟨c1, hc1, hbd1⟩ := hLanes ⟨1, by decide⟩
    obtain ⟨c2, hc2, hbd2⟩ := hLanes ⟨2, by decide⟩
    obtain ⟨c3, hc3, hbd3⟩ := hLanes ⟨3, by decide⟩
    have hB0 := rangeFold_abs_le_sum (fun m => fa (4 * m + 0)) q
    have hB1 := rangeFold_abs_le_sum (fun m => fa (4 * m + 1)) q
    have hB2 := rangeFold_abs_le_sum (fun m => fa (4 * m + 2)) q
    have hB3 := rangeFold_abs_le_sum (fun m => fa (4 * m + 3)) q
    have h01c := fmaAdd_combine_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
      hB0.1 hB1.1 hB0.2 hB1.2 hbd0 hbd1
      (ha01Eq ▸ fadd_exact_subnormal_relErr h0F h1F (ha01Eq ▸ ha01F))
    have h23c := fmaAdd_combine_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
      hB2.1 hB3.1 hB2.2 hB3.2 hbd2 hbd3
      (ha23Eq ▸ fadd_exact_subnormal_relErr h2F h3F (ha23Eq ▸ ha23F))
    rw [Nat.max_self] at h01c h23c
    have hB01a : 0 ≤ rangeFold (fun m => (fa (4 * m + 0)).abs) q +
        rangeFold (fun m => (fa (4 * m + 1)).abs) q := by grind
    have hB23a : 0 ≤ rangeFold (fun m => (fa (4 * m + 2)).abs) q +
        rangeFold (fun m => (fa (4 * m + 3)).abs) q := by grind
    have hB01e : (rangeFold (fun m => fa (4 * m + 0)) q +
        rangeFold (fun m => fa (4 * m + 1)) q).abs ≤
        rangeFold (fun m => (fa (4 * m + 0)).abs) q +
        rangeFold (fun m => (fa (4 * m + 1)).abs) q :=
      Rat.le_trans (rat_abs_add_le _ _) (by grind)
    have hB23e : (rangeFold (fun m => fa (4 * m + 2)) q +
        rangeFold (fun m => fa (4 * m + 3)) q).abs ≤
        rangeFold (fun m => (fa (4 * m + 2)).abs) q +
        rangeFold (fun m => (fa (4 * m + 3)).abs) q :=
      Rat.le_trans (rat_abs_add_le _ _) (by grind)
    have hrc := fmaAdd_combine_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
      hB01a hB23a hB01e hB23e h01c h23c
      (hrEq ▸ fadd_exact_subnormal_relErr ha01F ha23F (hrEq ▸ hrF))
    rw [Nat.max_self] at hrc
    refine ⟨(1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)), ?_, ?_⟩
    · simp only [Nat.div_one]
      have h1 : c0 + c1 + (c2 + c3) ≤ (4 : Rat) * (q : Rat) * ratPow (1 + u64) depth := by grind
      have hu1 : (0 : Rat) ≤ 1 + u64 := by have := u64_pos; grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hu1
      have h3 := Rat.mul_le_mul_of_nonneg_left h2 hu1
      have hq4 : (i.toNat : Rat) = (4 : Rat) * (q : Rat) := by
        rw [← h4q, Rat.natCast_mul]; rfl
      rw [hq4, ratPow_succ, ratPow_succ]; grind
    · simp only [Nat.div_one, Nat.one_mul, hl0, Nat.add_zero]
      have hE := rangeFold_split4 fa q
      have hA := rangeFold_split4 (fun m => (fa m).abs) q
      rw [h4q] at hE hA
      change (f64ValRat r - rangeFold fa i.toNat).abs ≤
        (ratPow (1 + u64) (depth + 2) - 1) * rangeFold (fun m => (fa m).abs) i.toNat + _
      rw [← hE, ← hA]
      exact hrc

/-- Base case `L = 1`: lands directly in scalar `FmaTailInv`. -/
public theorem vecFmaTreeInv_to_fmaTailInv {depth n nL : Nat}
    {as bs : List (BitVec 64)} {s i : BitVec 64}
    (hnL : nL ≤ n)
    (h : VecFmaTreeInv 1 depth as bs nL (fun _ => s) i)
    (hd : 0 < i.toNat → depth ≤ i.toNat) :
    FmaTailInv as bs n s i := by
  rcases h with ⟨_, hiLe, _, hz0, hfin⟩
  refine ⟨by omega, fun hsf => ?_⟩
  obtain ⟨hfinK, hLanes⟩ := hfin (fun _ => hsf)
  by_cases hi0 : i.toNat = 0
  · have hsz : s = 0#64 := hz0 hi0 ⟨0, by omega⟩
    refine ⟨hfinK, 0, 0, Nat.zero_le _, by simp [hi0], ?_⟩
    rw [hi0, hsz]; simp [rangeFold_zero, f64ValRat_zero, ratPow_zero]; grind
  · obtain ⟨c, hc, hbd⟩ := hLanes ⟨0, by omega⟩
    simp only [Nat.div_one, Nat.one_mul, Nat.add_zero] at hc hbd
    exact ⟨hfinK, depth, c, hd (by omega), hc, hbd⟩

/-! ## 3. Nonnegativity Companion for Fused Dot+Norm Loops -/

/-- All `2^d` lanes of `v` satisfy `f64IsNonnegOrPosInfOrNaN`. -/
@[expose] public def VecFmaNonneg (d : Nat) (v : Val (Ty.vec d f64)) : Prop :=
  ∀ l : Fin (2 ^ d), f64IsNonnegOrPosInfOrNaN (lane d v l.val)

private theorem f64Fma_self_nonneg_rel {a sOld sNew : BitVec 64}
    (hsOld : f64IsNonnegOrPosInfOrNaN sOld)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d a) (unpackFloat .d sOld)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right
    unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := by cases hb : isFloatNaN .d sNew <;> simp_all
    have hEq : sNew = f64Fma a a sOld := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [hEq]
    exact f64Fma_self_nonneg_closed a hsOld

private theorem f64Add_nonneg_rel {a b sNew : BitVec 64}
    (ha : f64IsNonnegOrPosInfOrNaN a) (hb : f64IsNonnegOrPosInfOrNaN b)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a) (unpackFloat .d b)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right
    unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := by cases hb' : isFloatNaN .d sNew <;> simp_all
    have hEq : sNew = f64Add a b := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [hEq]
    exact f64Add_nonneg_closed ha hb

/-- Self-FMA `fma(va, va, acc)` preserves `VecFmaNonneg` across all `2^d` lanes. -/
public theorem vecFmaNonneg_step {d : Nat} {va acc acc' : Val (Ty.vec d f64)}
    (hAcc : VecFmaNonneg d acc)
    (hRel : vecFloatRel3 UnpackedFloat.fma d va va acc acc') :
    VecFmaNonneg d acc' := fun l =>
  f64Fma_self_nonneg_rel (hAcc l) (vecFloatRel3_lane UnpackedFloat.fma d va va acc acc' hRel l.val)

/-- Vector addition `fadd(vLo, vHi)` preserves `VecFmaNonneg` across all `2^k` lanes. -/
public theorem vecFmaNonneg_halve {k : Nat} {vLo vHi vSum : Val (Ty.vec k f64)}
    (hLo : VecFmaNonneg k vLo) (hHi : VecFmaNonneg k vHi)
    (hRel : vecFloatRel2 UnpackedFloat.add k vLo vHi vSum) :
    VecFmaNonneg k vSum := fun l =>
  f64Add_nonneg_rel (hLo l) (hHi l) (vecFloatRel2_lane UnpackedFloat.add k vLo vHi vSum hRel l.val)

/-- 4-lane horizontal sum `((s0 + s1) + (s2 + s3))` preserves `f64IsNonnegOrPosInfOrNaN`. -/
public theorem vecFmaNonneg_hsum4 {v : Val (Ty.vec 2 f64)} {a01 a23 r : BitVec 64}
    (hv : VecFmaNonneg 2 v)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 0)) (unpackFloat .d (lane 2 v 1))) a01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 2)) (unpackFloat .d (lane 2 v 3))) a23)
    (hr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) r) :
    f64IsNonnegOrPosInfOrNaN r :=
  f64Add_nonneg_rel
    (f64Add_nonneg_rel (hv ⟨0, by decide⟩) (hv ⟨1, by decide⟩) h01)
    (f64Add_nonneg_rel (hv ⟨2, by decide⟩) (hv ⟨3, by decide⟩) h23) hr

/-! ## 4. Generic Packed-Slice Array Update Invariant -/

/-- Generic prefix-update invariant for in-place `array64` loops (`axpy`, `primal_upper`). -/
@[expose] public def PrefixInv (ElemOk : Nat → BitVec 64 → Prop) (orig : List (BitVec 64))
    (n k : Nat) (cur : List (BitVec 64)) : Prop :=
  cur.length = n ∧
  ∀ idx : Fin n,
    if idx.val < k then ElemOk idx.val (cur.getD idx.val 0#64)
    else cur.getD idx.val 0#64 = orig.getD idx.val 0#64

/-- Packed-slice `array64` update step after `stepStoreVecF64`. -/
public theorem vecPrefixInv_splice_step {d n i : Nat}
    {ElemOk : Nat → BitVec 64 → Prop} {orig cur : List (BitVec 64)}
    {r : Val (Ty.vec d f64)}
    (hi : i + 2 ^ d ≤ n)
    (hInv : PrefixInv ElemOk orig n i cur)
    (hSlice : ∀ l : Fin (2 ^ d), ElemOk (i + l.val) (lane d r l.val)) :
    PrefixInv ElemOk orig n (i + 2 ^ d)
      (cur.take i ++ vecF64ToList d r ++ cur.drop (i + 2 ^ d)) := by
  rcases hInv with ⟨hLen, hEl⟩
  have hNewLen : (cur.take i ++ vecF64ToList d r ++ cur.drop (i + 2 ^ d)).length = n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, hLen, Nat.min_eq_left (Nat.le_trans (Nat.le_add_right i (2 ^ d)) hi)]
    omega
  refine ⟨hNewLen, fun idx => ?_⟩
  rw [array64_splice_vecF64_getD (by omega) (by omega)]
  by_cases hmid : i ≤ idx.val ∧ idx.val < i + 2 ^ d
  · simp only [hmid, ↓reduceIte]
    have hsub : idx.val - i < 2 ^ d := by omega
    have h := hSlice ⟨idx.val - i, hsub⟩
    have hidx : i + (idx.val - i) = idx.val := by omega
    rwa [hidx] at h
  · simp only [hmid, ↓reduceIte]
    have hprev := hEl idx
    by_cases hlt : idx.val < i
    · have hlt2 : idx.val < i + 2 ^ d := Nat.lt_of_lt_of_le hlt (Nat.le_add_right i (2 ^ d))
      simp only [hlt, hlt2, ↓reduceIte] at hprev ⊢
      exact hprev
    · have hnot2 : ¬(idx.val < i + 2 ^ d) := by omega
      simp only [hlt, hnot2, ↓reduceIte] at hprev ⊢
      exact hprev

end

#assert_std3 rangeFold_zero
#assert_std3 rangeFold_succ
#assert_std3 rangeFold_abs_le_sum
#assert_std3 rangeFold_halve
#assert_std3 vecFma_halve_depth_le
#assert_std3 pairLane_eq_lane_succ
#assert_std3 vecFmaDotInv_init
#assert_std3 vecFmaDotInv_step1
#assert_std3 vecFmaDotInv_step2
#assert_std3 vecFmaTreeInv_halve
#assert_std3 vecFmaDotInv_halve
#assert_std3 vecFmaTreeInv_mono
#assert_std3 vecFmaTreeInv4_hsum
#assert_std3 vecFmaTreeInv_to_fmaTailInv
#assert_std3 vecFmaNonneg_step
#assert_std3 vecFmaNonneg_halve
#assert_std3 vecFmaNonneg_hsum4
#assert_std3 vecPrefixInv_splice_step

end LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
