/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers

/-!
# `NumOpt.Proofs.L0CardChecker.TileColStepHelpers`: Pure Slicing & Leaf-Scan Helpers (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Helpers: Array Slicing, Bitmasks, Cauchy-Schwarz Enclosure, & Leaf Scan Step -/

theorem array64_tile4_split {base : BitVec 64} {ws : List (BitVec 64)}
    {n : Nat} {t0BV nBV : BitVec 64}
    (hlen : ws.length = l0c1TileB * n) (ht0 : t0BV.toNat + 4 ≤ l0c1TileB)
    (hnEq : nBV.toNat = n) (hnM : n ≤ bwenMaxDim) :
    let th0 := (ws.drop (t0BV.toNat * n)).take n
    let th1 := (ws.drop ((t0BV.toNat + 1) * n)).take n
    let th2 := (ws.drop ((t0BV.toNat + 2) * n)).take n
    let th3 := (ws.drop ((t0BV.toNat + 3) * n)).take n
    th0.length = n ∧ th1.length = n ∧ th2.length = n ∧ th3.length = n ∧
    array64 base ws =
      (array64 (base + t0BV * nBV * 8#64) (th0 ++ th1 ++ th2 ++ th3) ⋆
        (array64 base (ws.take (t0BV.toNat * n)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * ((t0BV.toNat + 4) * n)))
           (ws.drop ((t0BV.toNat + 4) * n)))) := by
  have h1 : t0BV.toNat * n ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right n (by omega)
  have h4 : (t0BV.toNat + 4) * n ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right n ht0
  have hprod : l0c1TileB * n < 2 ^ 40 := by unfold l0c1TileB bwenMaxDim at *; omega
  have hlenK : ∀ k : Nat, k < 4 → ((ws.drop ((t0BV.toNat + k) * n)).take n).length = n := by
    intro k hk; simp only [List.length_take, List.length_drop, hlen]
    have : (t0BV.toNat + k + 1) * n ≤ l0c1TileB * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.succ_mul] at this; omega
  have hcat : (ws.drop (t0BV.toNat * n)).take (4 * n) =
      ((ws.drop (t0BV.toNat * n)).take n ++ (ws.drop ((t0BV.toNat + 1) * n)).take n ++
       (ws.drop ((t0BV.toNat + 2) * n)).take n ++ (ws.drop ((t0BV.toNat + 3) * n)).take n) := by
    have hstep : ∀ (a k : Nat),
        (ws.drop (a * n)).take ((k + 1) * n) =
          (ws.drop (a * n)).take n ++ (ws.drop ((a + 1) * n)).take (k * n) := by
      intro a k
      rw [show (k + 1) * n = n + k * n from by rw [Nat.succ_mul]; omega,
        List.take_add, List.drop_drop,
        show a * n + n = (a + 1) * n from (Nat.succ_mul a n).symm]
    rw [show 4 * n = (3 + 1) * n from rfl, hstep,
      show 3 * n = (2 + 1) * n from rfl, hstep,
      show 2 * n = (1 + 1) * n from rfl, hstep,
      show 1 * n = n from Nat.one_mul n]
    simp only [List.append_assoc, show t0BV.toNat + 1 + 1 = t0BV.toNat + 2 from rfl,
      show t0BV.toNat + 2 + 1 = t0BV.toNat + 3 from rfl]
  refine ⟨hlenK 0 (by omega), hlenK 1 (by omega), hlenK 2 (by omega), hlenK 3 (by omega), ?_⟩
  have haddr : base + BitVec.ofNat 64 (8 * (t0BV.toNat * n)) = base + t0BV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    have h8 : 8 % 2 ^ 64 = 8 := rfl
    have hlt : t0BV.toNat * n < 2 ^ 40 := by
      have := Nat.mul_le_mul_right n (show t0BV.toNat ≤ l0c1TileB by omega); omega
    rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (t0BV.toNat * n)) + BitVec.ofNat 64 (8 * (4 * n)) =
        base + BitVec.ofNat 64 (8 * ((t0BV.toNat + 4) * n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h4e : t0BV.toNat * n + 4 * n = (t0BV.toNat + 4) * n := (Nat.add_mul _ _ _).symm
    have hlt1 : 8 * (t0BV.toNat * n) < 2 ^ 64 := by
      have := Nat.mul_le_mul_right n (show t0BV.toNat ≤ l0c1TileB by omega); omega
    have hlt2 : 8 * (4 * n) < 2 ^ 64 := by unfold bwenMaxDim at hnM; omega
    have hlt3 : 8 * ((t0BV.toNat + 4) * n) < 2 ^ 64 := by
      have := Nat.mul_le_mul_right n ht0; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hlt3]; omega
  rw [array64_split_at base ws (t0BV.toNat * n) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (t0BV.toNat * n)))
      (ws.drop (t0BV.toNat * n)) (4 * n) (by
        simp only [List.length_drop]; rw [Nat.add_mul] at h4;
        omega),
    List.drop_drop, show t0BV.toNat * n + 4 * n = (t0BV.toNat + 4) *
      n from (Nat.add_mul _ _ _).symm,
    haddr2, haddr, hcat]
  ac_rfl

theorem array64_row_split_16 {base : BitVec 64} {ws : List (BitVec 64)}
    {n : Nat} {tBV nBV : BitVec 64}
    (hlen : ws.length = l0c1TileB * n) (ht : tBV.toNat < l0c1TileB)
    (hnEq : nBV.toNat = n) (hnM : n ≤ bwenMaxDim) :
    array64 base ws =
      (array64 (base + tBV * nBV * 8#64) ((ws.drop (tBV.toNat * n)).take n) ⋆
        (array64 base (ws.take (tBV.toNat * n)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (tBV.toNat * n + n)))
           (ws.drop (tBV.toNat * n + n)))) := by
  have h1 : tBV.toNat * n ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right n (Nat.le_of_lt ht)
  have h2 : tBV.toNat * n + n ≤ ws.length := by
    rw [hlen, show tBV.toNat * n + n = (tBV.toNat + 1) * n from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right n ht
  have hprod : l0c1TileB * n < 2 ^ 40 := by unfold l0c1TileB bwenMaxDim at *; omega
  have hlt : tBV.toNat * n < 2 ^ 40 := by omega
  have haddr : base + BitVec.ofNat 64 (8 * (tBV.toNat * n)) = base + tBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    have h8 : 8 % 2 ^ 64 = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (tBV.toNat * n)) + BitVec.ofNat 64 (8 * n) =
        base + BitVec.ofNat 64 (8 * (tBV.toNat * n + n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [array64_split_at base ws (tBV.toNat * n) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (tBV.toNat * n)))
      (ws.drop (tBV.toNat * n)) n (by simp; omega),
    List.drop_drop, haddr2, haddr]
  ac_rfl

theorem array64_slice4_split {base : BitVec 64} {ws : List (BitVec 64)}
    {t0BV : BitVec 64} (hlen : ws.length = 128) (ht0 : t0BV.toNat + 4 ≤ 16) :
    array64 base ws =
      (array64 (base + (112#64 + t0BV) * 8#64) ((ws.drop (112 + t0BV.toNat)).take 4) ⋆
        (array64 base (ws.take (112 + t0BV.toNat)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
           (ws.drop (112 + t0BV.toNat + 4)))) := by
  have haddr : base + BitVec.ofNat 64 (8 * (112 + t0BV.toNat)) =
      base + (112#64 + t0BV) * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (112 + t0BV.toNat)) + BitVec.ofNat 64 (8 * 4) =
        base + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [array64_split_at base ws (112 + t0BV.toNat) (by omega),
    array64_split_at (base + BitVec.ofNat 64 (8 * (112 + t0BV.toNat)))
      (ws.drop (112 + t0BV.toNat)) 4 (by rw [List.length_drop, hlen]; omega),
    List.drop_drop, haddr2, haddr]
  rw [sep_comm (array64 base _), sep_assoc, sep_comm (array64 base _)]

theorem array64_slice4_rejoin {base : BitVec 64} {ws out4 : List (BitVec 64)}
    {t0BV : BitVec 64} (hlen : ws.length = 128) (hoL : out4.length = 4)
    (ht0 : t0BV.toNat + 4 ≤ 16) :
    let ws' := ws.take (112 + t0BV.toNat) ++ out4 ++ ws.drop (112 + t0BV.toNat + 4)
    ws'.length = 128 ∧
    (∀ k < 128, ws'.getD k 0#64 =
      if 112 + t0BV.toNat ≤ k ∧ k < 112 + t0BV.toNat + 4
      then out4.getD (k - (112 + t0BV.toNat)) 0#64
      else ws.getD k 0#64) ∧
    (array64 (base + (112#64 + t0BV) * 8#64) out4 ⋆
      (array64 base (ws.take (112 + t0BV.toNat)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
         (ws.drop (112 + t0BV.toNat + 4)))) = array64 base ws' := by
  have hlen' : (ws.take (112 + t0BV.toNat) ++ out4 ++ ws.drop (112 + t0BV.toNat + 4)).length =
    128 := by
    simp only [List.length_append, List.length_take, List.length_drop, hoL, hlen]; omega
  have hlt1 : (ws.take (112 + t0BV.toNat)).length = 112 + t0BV.toNat := by simp [hlen]; omega
  refine ⟨hlen', ?_, ?_⟩
  · intro k hk
    by_cases h1 : k < 112 + t0BV.toNat
    · have hnot : ¬(112 + t0BV.toNat ≤ k ∧ k < 112 + t0BV.toNat + 4) := by omega
      simp only [hnot, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by
          simp [hlt1,
          hoL]; omega : k < (ws.take (112 + t0BV.toNat) ++ out4).length),
        List.getElem?_append_left (by omega : k < (ws.take (112 + t0BV.toNat)).length),
        List.getElem?_take, h1, ↓reduceIte]
    · by_cases h2 : k < 112 + t0BV.toNat + 4
      · have hin : 112 + t0BV.toNat ≤ k ∧ k < 112 + t0BV.toNat + 4 := by omega
        rw [ite_eq_left (by simp [hin])]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlt1, hoL]; omega),
          List.getElem?_append_right (by omega), hlt1]
      · have hnot : ¬(112 + t0BV.toNat ≤ k ∧ k < 112 + t0BV.toNat + 4) := by omega
        simp only [hnot, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by
            simp [hlt1,
            hoL]; omega : (ws.take (112 + t0BV.toNat) ++ out4).length ≤ k),
          List.length_append, hlt1, hoL, List.getElem?_drop,
          show 112 + t0BV.toNat + 4 + (k - (112 + t0BV.toNat + 4)) = k by omega]
  · symm
    have hsp := array64_slice4_split (base := base)
      (ws := ws.take (112 + t0BV.toNat) ++ out4 ++ ws.drop (112 + t0BV.toNat + 4)) hlen' ht0
    have htk : (ws.take (112 + t0BV.toNat) ++ out4 ++ ws.drop (112 + t0BV.toNat + 4)).take
        (112 + t0BV.toNat) = ws.take (112 + t0BV.toNat) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hmid : ((ws.take (112 + t0BV.toNat) ++ out4 ++ ws.drop (112 + t0BV.toNat + 4)).drop
        (112 + t0BV.toNat)).take 4 = out4 := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega),
        List.nil_append, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
    have hdrp : (ws.take (112 + t0BV.toNat) ++ out4 ++ ws.drop (112 + t0BV.toNat + 4)).drop
        (112 + t0BV.toNat + 4) = ws.drop (112 + t0BV.toNat + 4) := by
      have hlen12 : (ws.take (112 + t0BV.toNat) ++ out4).length = 112 + t0BV.toNat + 4 := by
        simp [hlt1, hoL]
      rw [List.drop_append, hlen12, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append]
    rw [htk, hmid, hdrp] at hsp; exact hsp

theorem actMask_bit_implies_group4_nz {actMask : BitVec 64} {t0 t : Nat}
    (ht0 : t0 + 4 ≤ 16) (ht : t0 ≤ t ∧ t < t0 + 4)
    (hbit : ((actMask >>> t) &&& 1#64) = 1#64) :
    (actMask &&& (15#64 <<< t0)) ≠ 0#64 := by
  intro hz
  have h1 := congrArg (fun bv => bv.getLsbD 0) hbit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one, Nat.add_zero] at h1
  have hmt : actMask.getLsbD t = true := by simpa [show t < 64 by omega] using h1
  have h2 := congrArg (fun bv => bv.getLsbD t) hz
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hmt,
    Bool.true_and] at h2
  have h15 : (15#64).getLsbD (t - t0) = true := by
    have hd : t - t0 = 0 ∨ t - t0 = 1 ∨ t - t0 = 2 ∨ t - t0 = 3 := by omega
    rcases hd with h | h | h | h <;> rw [h] <;> decide
  have hlt64 : t < 64 := by omega
  have hnotlt : decide (t < t0) = false := decide_eq_false (by omega)
  simp [hlt64, hnotlt, h15] at h2

theorem bit_test_ne_zero_iff {actMask : BitVec 64} {t : Nat} :
    (((actMask >>> t) &&& 1#64) ≠ 0#64) ↔ (((actMask >>> t) &&& 1#64) = 1#64) := by
  constructor
  · intro hne
    apply BitVec.eq_of_getLsbD_eq; intro b
    cases b with
    | zero =>
      simp only [BitVec.getLsbD_one]
      cases hv : ((actMask >>> t) &&& 1#64).getLsbD 0
      · exfalso; apply hne
        apply BitVec.eq_of_getLsbD_eq; intro k
        cases k with
        | zero => simpa using hv
        | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      · simp
    | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  · intro h1; rw [h1]; decide

theorem cs_err_hi_bound {nCoeffHi etaN cnJ tauHi ctHi prod errHi : BitVec 64}
    (hcn0 : 0 ≤ f64ValRat cnJ)
    (hctLe : f64ValRat nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hprodLe : f64ValRat cnJ * f64ValRat ctHi ≤ f64ValRat prod)
    (herrLe : f64ValRat prod + f64ValRat etaN ≤ f64ValRat errHi) :
    f64ValRat nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat etaN ≤ f64ValRat errHi := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hctLe hcn0
  grind

/-- Per-slot FMA dot enclosure guarantee recorded by Phase 2 (`l0c1_dot4_tile`). -/
@[expose] def Dot4SlotOk (P : UnifiedProb) (pb : L0C1ProbBufs) (sb0 : L0C1Bufs)
    (jF : Fin P.p) (t : Nat) (s : BitVec 64) : Prop :=
  f64IsFinite s = true →
    let xVec : RVec P.n := fun i => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)
    let θ : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64)
    ∀ (ca cb nu_hi denom_lo coeff_hi eta_n errHi : BitVec 64),
      0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
      normSq xVec ≤ ratSq (f64ValRat ca) → normSq θ ≤ ratSq (f64ValRat cb) →
      (P.n : Rat) * u64 ≤ f64ValRat nu_hi →
      f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi → 0 < f64ValRat denom_lo →
      f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi →
      ((P.n : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat eta_n →
      f64ValRat coeff_hi * (f64ValRat ca * f64ValRat cb) + f64ValRat eta_n ≤ f64ValRat errHi →
      (f64ValRat s - dot xVec θ).abs ≤ f64ValRat errHi

/-- Single-leaf slice of `TileColScanInv` (so Phase 3 updates leaf `t` without touching `k ≠ t`). -/
@[expose] def TileColScanLeafInv (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps : Nat) (compId : Fin P.p → Nat) (K jLim : Nat) (sb : L0C1Bufs) (t : Nat) : Prop :=
  let stride := bwenAlign8 P.p
  let nd := decodeL0C1Node P.p stride sb.tileAssignBs (sb.tileU64Ws.drop 16) t
  let θ : RVec P.n := fun i => f64ValRat (sb.tileThetaWs.getD (t * P.n + i.val) 0#64)
  let mu := f64ValRat (sb.tileF64Ws.getD t 0#64)
  let k1 := (sb.tileU64Ws.getD t 0#64).toNat
  (∀ i : Fin P.n, f64IsFinite (sb.tileThetaWs.getD (t * P.n + i.val) 0#64) = true) ∧
  f64IsFinite (sb.tileF64Ws.getD t 0#64) = true ∧ 0 ≤ mu ∧ k1 ≤ K ∧
  f64IsFinite (sb.tileF64Ws.getD (32 + t) 0#64) = true ∧
  f64ValRat (sb.tileF64Ws.getD (32 + t) 0#64) ≤ dot P.y θ - (1 / 2) * normSq θ ∧
  f64IsFinite (sb.tileF64Ws.getD (48 + t) 0#64) = true ∧
  0 ≤ f64ValRat (sb.tileF64Ws.getD (48 + t) 0#64) ∧
  f64IsFinite (sb.tileF64Ws.getD (64 + t) 0#64) = true ∧
  f64IsFinite (sb.tileF64Ws.getD (80 + t) 0#64) = true ∧
  f64ValRat (sb.tileF64Ws.getD (96 + t) 0#64) = 0 ∧
  ∃ C : Fin P.p → Rat,
    (∀ j : Fin P.p, j.val < jLim → nd.raw j ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + C j) ∧
    f64ValRat (sb.tileF64Ws.getD (64 + t) 0#64) ≤
      rangeSum 0 jLim (fun j => if nd.raw j = 2#8 then lam0 j else 0) ∧
    (if l0c1HasCompDist flags then
       ((K - k1 : Nat) : Rat) * mu +
         rangeSum 0 jLim (fun j => if nd.raw j = 2#8 then C j else 0) ≤
           f64ValRat (sb.tileF64Ws.getD (80 + t) 0#64) ∧
       ∀ c : Nat, c < nComps →
         f64IsFinite (sb.tileClGWs.getD (t * P.p + c) 0#64) = true ∧
         0 ≤ f64ValRat (sb.tileClGWs.getD (t * P.p + c) 0#64) ∧
         ∀ j : Fin P.p, j.val < jLim → compId j = c → nd.raw j = 0#8 →
           C j - lam0 j - mu ≤ f64ValRat (sb.tileClGWs.getD (t * P.p + c) 0#64)
     else
       ((K - k1 : Nat) : Rat) * mu +
         rangeSum 0 jLim (fun j =>
           if nd.raw j = 1#8 then 0
           else if nd.raw j = 2#8 then C j
           else max 0 (C j - lam0 j - mu)) ≤
           f64ValRat (sb.tileF64Ws.getD (80 + t) 0#64)) ∧
    (nd.mm ≠ 0#64 → ∀ g : Fin 64,
      (sb.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat =
        finCount (fun j : Fin P.p => decide (j.val < jLim) && (nd.raw j == BitVec.ofNat 8 (3 +
          g.val))) ∧
      (0 < (sb.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat →
        f64IsFinite (sb.tileMpMaxWs.getD (t * 64 + g.val) 0#64) = true ∧
        ∀ j : Fin P.p, j.val < jLim → nd.raw j = BitVec.ofNat 8 (3 + g.val) →
          C j - lam0 j ≤ f64ValRat (sb.tileMpMaxWs.getD (t * 64 + g.val) 0#64)))

theorem tileColScanLeafInv_congr {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat} {K jLim t : Nat} {sb1 sb2 : L0C1Bufs}
    (hTa : sb2.tileAssignBs = sb1.tileAssignBs)
    (hTh : sb2.tileThetaWs = sb1.tileThetaWs)
    (hTu : sb2.tileU64Ws = sb1.tileU64Ws)
    (hTf0 : sb2.tileF64Ws.getD t 0#64 = sb1.tileF64Ws.getD t 0#64)
    (hTf32 : sb2.tileF64Ws.getD (32 + t) 0#64 = sb1.tileF64Ws.getD (32 + t) 0#64)
    (hTf48 : sb2.tileF64Ws.getD (48 + t) 0#64 = sb1.tileF64Ws.getD (48 + t) 0#64)
    (hTf64 : sb2.tileF64Ws.getD (64 + t) 0#64 = sb1.tileF64Ws.getD (64 + t) 0#64)
    (hTf80 : sb2.tileF64Ws.getD (80 + t) 0#64 = sb1.tileF64Ws.getD (80 + t) 0#64)
    (hTf96 : sb2.tileF64Ws.getD (96 + t) 0#64 = sb1.tileF64Ws.getD (96 + t) 0#64)
    (hCl : ∀ c < nComps, sb2.tileClGWs.getD (t * P.p + c) 0#64 = sb1.tileClGWs.getD (t * P.p +
      c) 0#64)
    (hMm : ∀ g : Fin 64, sb2.tileMpMaxWs.getD (t * 64 + g.val) 0#64 = sb1.tileMpMaxWs.getD (t * 64 +
      g.val) 0#64)
    (hMc : ∀ g : Fin 64, sb2.tileMpCntWs.getD (t * 64 + g.val) 0#64 = sb1.tileMpCntWs.getD (t * 64 +
      g.val) 0#64)
    (h : TileColScanLeafInv P lam0 flags nComps compId K jLim sb1 t) :
    TileColScanLeafInv P lam0 flags nComps compId K jLim sb2 t := by
  unfold TileColScanLeafInv at h ⊢
  rw [hTa, hTh, hTu, hTf0, hTf32, hTf48, hTf64, hTf80, hTf96]
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, C, hC, hfl, hmode, hmp⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, C, hC, hfl, ?_, ?_⟩
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode ⊢
      exact ⟨hmode.1, fun c hc => by rw [hCl c hc]; exact hmode.2 c hc⟩
    · rw [ite_eq_right hcd] at hmode ⊢; exact hmode
  · intro hmm g; rw [hMc g, hMm g]; exact hmp hmm g

theorem finCount_lt_step_eq {p j : Nat} (hj : j < p) (q : Fin p → Bool) :
    finCount (fun k : Fin p => decide (k.val < j + 1) && q k) =
      finCount (fun k : Fin p => decide (k.val < j) && q k) + (if q ⟨j, hj⟩ then 1 else 0) := by
  have hrat : (finCount (fun k : Fin p => decide (k.val < j + 1) && q k) : Rat) =
      (finCount (fun k : Fin p => decide (k.val < j) && q k) : Rat) +
        (if q ⟨j, hj⟩ then (1 : Rat) else 0) := by
    rw [finCount_cast_rat, finCount_cast_rat,
      show (if q ⟨j, hj⟩ then (1 : Rat) else 0) =
        finSum (fun k : Fin p => if k = ⟨j, hj⟩ then (if q ⟨j,
          hj⟩ then (1 : Rat) else 0) else 0) from
        (finSum_ite_eq ⟨j, hj⟩ _).symm, ← finSum_add]
    refine finSum_congr fun k => ?_
    by_cases hk : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hk; subst hkf
      cases hq : q ⟨j, hj⟩ <;> simp [Rat.add_zero, Rat.zero_add]
    · have hne : k ≠ ⟨j, hj⟩ := fun h => hk (congrArg Fin.val h)
      have hiff : (k.val < j + 1) ↔ (k.val < j) := by omega
      simp [hne, hiff, Rat.add_zero]
  have hcast : ((finCount (fun k : Fin p => decide (k.val < j) && q k) +
      (if q ⟨j, hj⟩ then 1 else 0) : Nat) : Rat) =
      (finCount (fun k : Fin p => decide (k.val < j) && q k) : Rat) +
        (if q ⟨j, hj⟩ then (1 : Rat) else 0) := by
    cases q ⟨j, hj⟩ <;> simp [Rat.natCast_add, Rat.add_zero]
  exact Rat.natCast_inj.mp (hrat.trans hcast.symm)

theorem rangeSum_congr_lt {p jLim : Nat} {f g : Fin p → Rat}
    (h : ∀ k : Fin p, k.val < jLim → f k = g k) :
    rangeSum 0 jLim f = rangeSum 0 jLim g := by
  unfold rangeSum; refine finSum_congr fun k => ?_
  by_cases hk : k.val < jLim
  · simp [hk, h k hk]
  · simp [hk]

theorem tileColScanLeafInv_skip_fixed0 {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat} {K j t : Nat} {sb : L0C1Bufs}
    (hj : j < P.p)
    (h : TileColScanLeafInv P lam0 flags nComps compId K j sb t)
    (hf0 : sb.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8 = 1#8) :
    TileColScanLeafInv P lam0 flags nComps compId K (j + 1) sb t := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, C, hC, hfl, hmode, hmp⟩
  have hraw : (decodeL0C1Node P.p (bwenAlign8 P.p) sb.tileAssignBs (sb.tileU64Ws.drop 16) t).raw ⟨j,
    hj⟩ = 1#8 := hf0
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, C, ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hraw hne
    · exact hC k (by omega) hne
  · rw [rangeSum_step (Nat.zero_le j) hj]; simp only [hraw, show (1#8 : BitVec 8) ≠ 2#8 by decide,
      ↓reduceIte, Rat.add_zero]; exact hfl
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode ⊢
      refine ⟨by rw [rangeSum_step (Nat.zero_le j) hj]; simp only [hraw,
        show (1#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte, Rat.add_zero]; exact hmode.1,
        fun c hc => ?_⟩
      obtain ⟨hcF, hc0, hcLe⟩ := hmode.2 c hc
      refine ⟨hcF, hc0, fun k hk hck h0 => ?_⟩
      by_cases hkj : k.val = j
      · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hraw] at h0;
        exact absurd h0 (by decide)
      · exact hcLe k (by omega) hck h0
    · rw [ite_eq_right hcd] at hmode ⊢
      rw [rangeSum_step (Nat.zero_le j) hj]; simp only [hraw, ↓reduceIte, Rat.add_zero]; exact hmode
  · intro hmm g
    obtain ⟨hcnt, hmax⟩ := hmp hmm g
    have hneG : (decodeL0C1Node P.p (bwenAlign8 P.p) sb.tileAssignBs (sb.tileU64Ws.drop 16) t).raw
      ⟨j, hj⟩ ≠
        BitVec.ofNat 8 (3 + g.val) := by rw [hraw]; exact (bv8_3_add_ne g).2.1.symm
    refine ⟨by rw [finCount_lt_step_eq hj]; simp [hneG]; exact hcnt, fun hpos => ?_⟩
    obtain ⟨hmF, hmLe⟩ := hmax hpos
    refine ⟨hmF, fun k hk hkg => ?_⟩
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hkg hneG
    · exact hmLe k (by omega) hkg

theorem tileColScanLeafInv_step_active {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat} {K j t : Nat}
    {sb1 sb2 : L0C1Bufs} {cjBit : BitVec 64}
    (hj : j < P.p)
    (hprev : TileColScanLeafInv P lam0 flags nComps compId K j sb1 t)
    (hTa : sb2.tileAssignBs = sb1.tileAssignBs)
    (hTh : sb2.tileThetaWs = sb1.tileThetaWs)
    (hTu : sb2.tileU64Ws = sb1.tileU64Ws)
    (hTf0 : sb2.tileF64Ws.getD t 0#64 = sb1.tileF64Ws.getD t 0#64)
    (hTf32 : sb2.tileF64Ws.getD (32 + t) 0#64 = sb1.tileF64Ws.getD (32 + t) 0#64)
    (hTf48 : sb2.tileF64Ws.getD (48 + t) 0#64 = sb1.tileF64Ws.getD (48 + t) 0#64)
    (hTf96 : sb2.tileF64Ws.getD (96 + t) 0#64 = sb1.tileF64Ws.getD (96 + t) 0#64)
    (hflF : f64IsFinite (sb2.tileF64Ws.getD (64 + t) 0#64) = true)
    (hchF : f64IsFinite (sb2.tileF64Ws.getD (80 + t) 0#64) = true)
    (hCjBd : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      P.xtVec (fun i => f64ValRat (sb1.tileThetaWs.getD (t * P.n + i.val) 0#64)) ⟨j, hj⟩ * z ≤
        P.penCoord ⟨j, hj⟩ z + f64ValRat cjBit)
    (hFlStep : f64ValRat (sb2.tileF64Ws.getD (64 + t) 0#64) ≤
      f64ValRat (sb1.tileF64Ws.getD (64 + t) 0#64) +
        (if sb1.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8 = 2#8 then lam0 ⟨j, hj⟩ else 0))
    (hModeStep :
      let ast := sb1.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8
      let mu := f64ValRat (sb1.tileF64Ws.getD t 0#64)
      if l0c1HasCompDist flags then
        f64ValRat (sb1.tileF64Ws.getD (80 + t) 0#64) +
          (if ast = 2#8 then f64ValRat cjBit else 0) ≤
          f64ValRat (sb2.tileF64Ws.getD (80 + t) 0#64) ∧
        ∀ c : Nat, c < nComps →
          f64IsFinite (sb2.tileClGWs.getD (t * P.p + c) 0#64) = true ∧
          f64ValRat (sb1.tileClGWs.getD (t * P.p + c) 0#64) ≤
            f64ValRat (sb2.tileClGWs.getD (t * P.p + c) 0#64) ∧
          (compId ⟨j, hj⟩ = c → ast = 0#8 →
            f64ValRat cjBit - lam0 ⟨j, hj⟩ - mu ≤ f64ValRat (sb2.tileClGWs.getD (t * P.p + c) 0#64))
      else
        f64ValRat (sb1.tileF64Ws.getD (80 + t) 0#64) +
          (if ast = 1#8 then 0
           else if ast = 2#8 then f64ValRat cjBit
           else max 0 (f64ValRat cjBit - lam0 ⟨j, hj⟩ - mu)) ≤
          f64ValRat (sb2.tileF64Ws.getD (80 + t) 0#64))
    (hMpStep :
      let ast := sb1.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8
      sb1.tileU64Ws.getD (16 + t) 0#64 ≠ 0#64 → ∀ g : Fin 64,
        (sb2.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat =
          (sb1.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat +
            (if ast == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
        (ast = BitVec.ofNat 8 (3 + g.val) →
          f64IsFinite (sb2.tileMpMaxWs.getD (t * 64 + g.val) 0#64) = true ∧
          f64ValRat cjBit - lam0 ⟨j, hj⟩ ≤ f64ValRat (sb2.tileMpMaxWs.getD (t * 64 + g.val) 0#64) ∧
          (0 < (sb1.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat →
            f64ValRat (sb1.tileMpMaxWs.getD (t * 64 + g.val) 0#64) ≤
              f64ValRat (sb2.tileMpMaxWs.getD (t * 64 + g.val) 0#64))) ∧
        (ast ≠ BitVec.ofNat 8 (3 + g.val) →
          sb2.tileMpMaxWs.getD (t * 64 + g.val) 0#64 = sb1.tileMpMaxWs.getD (t * 64 +
            g.val) 0#64)) :
    TileColScanLeafInv P lam0 flags nComps compId K (j + 1) sb2 t := by
  rcases hprev with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, h11, C, hC, hfl, hmode, hmp⟩
  let C' : Fin P.p → Rat := fun k => if k.val = j then f64ValRat cjBit else C k
  unfold TileColScanLeafInv
  rw [hTa, hTh, hTu, hTf0, hTf32, hTf48, hTf96]
  have hraw : (decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs (sb1.tileU64Ws.drop 16) t).raw
    ⟨j, hj⟩ =
      sb1.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8 := rfl
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, hflF, hchF, h11, C', ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
      dsimp only [C']; simp only [↓reduceIte]; exact hCjBd
    · dsimp only [C']; simp only [hkj, ↓reduceIte]; exact hC k (by omega) hne
  · rw [rangeSum_step (Nat.zero_le j) hj, hraw]
    change f64ValRat (sb2.tileF64Ws.getD (64 + t) 0#64) ≤ _
    exact Rat.le_trans hFlStep (by grind)
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode hModeStep ⊢
      refine ⟨?_, fun c hc => ?_⟩
      · rw [rangeSum_step (Nat.zero_le j) hj]
        rw [rangeSum_congr_lt (f := fun k => if (decodeL0C1Node P.p (bwenAlign8 P.p)
          sb1.tileAssignBs
            (sb1.tileU64Ws.drop 16) t).raw k = 2#8 then C' k else 0)
            (g := fun k => if (decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs
            (sb1.tileU64Ws.drop 16) t).raw k = 2#8 then C k else 0)
            (fun k hk => by dsimp only [C']; simp [show k.val ≠ j by omega])]
        dsimp only [C']; simp only [↓reduceIte, hraw]
        have h1' := hmode.1; have h2' := hModeStep.1
        change _ ≤ f64ValRat (sb2.tileF64Ws.getD (80 + t) 0#64) at h2'
        grind
      · obtain ⟨hcF1, hc01, hcLe1⟩ := hmode.2 c hc
        obtain ⟨hcF2, hcMono, hcCur⟩ := hModeStep.2 c hc
        refine ⟨hcF2, Rat.le_trans hc01 hcMono, fun k hk hck h0 => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
          dsimp only [C']; simp only [↓reduceIte]
          exact hcCur hck h0
        · dsimp only [C']; simp only [hkj, ↓reduceIte]
          exact Rat.le_trans (hcLe1 k (by omega) hck h0) hcMono
    · rw [ite_eq_right hcd] at hmode hModeStep ⊢
      rw [rangeSum_step (Nat.zero_le j) hj]
      rw [rangeSum_congr_lt
          (f := fun k =>
            let r := (decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs (sb1.tileU64Ws.drop 16)
              t).raw k
            if r = 1#8 then 0 else if r = 2#8 then C' k else max 0 (C' k - lam0 k -
              f64ValRat (sb1.tileF64Ws.getD t 0#64)))
          (g := fun k =>
            let r := (decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs (sb1.tileU64Ws.drop 16)
              t).raw k
            if r = 1#8 then 0 else if r = 2#8 then C k else max 0 (C k - lam0 k -
              f64ValRat (sb1.tileF64Ws.getD t 0#64)))
          (fun k hk => by dsimp only [C']; simp [show k.val ≠ j by omega])]
      dsimp only [C']; simp only [↓reduceIte, hraw]
      grind
  · intro hmm g
    have hmm' : sb1.tileU64Ws.getD (16 + t) 0#64 ≠ 0#64 := by
      simpa [decodeL0C1Node, list_getD_drop_eq] using hmm
    obtain ⟨hcnt1, hmax1⟩ := hmp hmm g
    obtain ⟨hcnt2, heqG, hneG⟩ := hMpStep hmm' g
    refine ⟨?_, fun hpos => ?_⟩
    · rw [finCount_lt_step_eq hj, hcnt2, hcnt1]; rfl
    · by_cases hmatch : sb1.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8 = BitVec.ofNat 8 (3 +
        g.val)
      · obtain ⟨hmF2, hCur, hMono⟩ := heqG hmatch
        refine ⟨hmF2, fun k hk hkg => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
          dsimp only [C']; simp only [↓reduceIte]; exact hCur
        · dsimp only [C']; simp only [hkj, ↓reduceIte]
          have hpos1 : 0 < (sb1.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat := by
            rw [hcnt1]
            have hlt' : k.val < j := by omega
            have hq : (decide (k.val < j) && ((decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs
                (sb1.tileU64Ws.drop 16) t).raw k == BitVec.ofNat 8 (3 + g.val))) = true := by
              simp [hlt', hkg]
            refine Classical.byContradiction fun h0 => ?_
            have hz : finCount (fun k' : Fin P.p => decide (k'.val < j) &&
                ((decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs
                  (sb1.tileU64Ws.drop 16) t).raw k' == BitVec.ofNat 8 (3 + g.val))) = 0 := by omega
            have hrat : (0 : Rat) = finSum (fun k' : Fin P.p =>
                if (decide (k'.val < j) && ((decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs
                  (sb1.tileU64Ws.drop 16) t).raw k' == BitVec.ofNat 8 (3 + g.val))) = true
                then (1 : Rat) else 0) := by
              rw [← finCount_cast_rat, hz]; rfl
            have hge1 : (1 : Rat) ≤ finSum (fun k' : Fin P.p =>
                if (decide (k'.val < j) && ((decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs
                  (sb1.tileU64Ws.drop 16) t).raw k' == BitVec.ofNat 8 (3 + g.val))) = true
                then (1 : Rat) else 0) :=
              calc (1 : Rat) = finSum (fun k' : Fin P.p => if k' = k then (1 : Rat) else 0) :=
                  (finSum_ite_eq k (1 : Rat)).symm
                _ ≤ _ := finSum_le fun k' => by
                  by_cases hkk : k' = k
                  · subst hkk; simp [hq]
                  · simp [hkk]; split <;> decide
            grind
          exact Rat.le_trans ((hmax1 hpos1).2 k (by omega) hkg) (hMono hpos1)
      · have hbeqF : (sb1.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8 == BitVec.ofNat 8 (3 +
          g.val)) = false :=
          beq_false_of_ne hmatch
        rw [hbeqF] at hcnt2; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt2
        have hpos1 : 0 < (sb1.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat := by
          rw [hcnt2] at hpos; exact hpos
        rw [hneG hmatch]
        obtain ⟨hmF1, hmLe1⟩ := hmax1 hpos1
        refine ⟨hmF1, fun k hk hkg => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hkg hmatch
        · dsimp only [C']; simp only [hkj, ↓reduceIte]; exact hmLe1 k (by omega) hkg

/-! ## 2. Compact 15-Cell State Split & `l0c1_tile_col_step_wp` -/

@[expose] def colStepStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 96#64) [st.pStackAssign, st.pStackMm] ⋆
    array64 (stPtr + 136#64) [st.pTileU64] ⋆
    array64 (stPtr + 168#64) [st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents] ⋆
    array64 (stPtr + 240#64) [st.poolLen, st.sp] ⋆
    array64 (stPtr + 264#64) [st.curPos, st.leavesChecked, st.deltaMin, st.nCoeffHi] ⋆
    array64 (stPtr + 304#64) [st.minDLo])

abbrev colStepStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 112#64) st.pTileAssign ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
  cell64 (stPtr + 152#64) st.pTileMpMax ⋆ cell64 (stPtr + 160#64) st.pTileMpCnt ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 256#64) st.tileCnt ⋆ cell64 (stPtr + 296#64) st.etaN ⋆
  colStepStShield stPtr st

theorem l0c1StMem_split_colStep (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      colStepStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi := by
  unfold BwenL0C1StateMem colStepStCells colStepStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n]
  let a3 := [st.pColNormHi, st.pColNormOk]
  let a4 := [st.pStackAssign, st.pStackMm]
  let a5 := [st.pTileAssign, st.pTileTheta, st.pTileF64]
  let a6 := [st.pTileU64]
  let a7 := [st.pTileClG, st.pTileMpMax, st.pTileMpCnt]
  let a8 := [st.pCjBuf, st.pTmpBeta]
  let a9 := [st.flags]
  let a10 := [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents]
  let a11 := [st.stride]
  let a12 := [st.poolLen, st.sp]
  let a13 := [st.tileCnt]
  let a14 := [st.curPos, st.leavesChecked, st.deltaMin, st.nCoeffHi]
  let a15 := [st.etaN]
  let a16 := [st.minDLo]
  let pL := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8
  let pR := a9 ++ a10 ++ a11 ++ a12 ++ a13 ++ a14 ++ a15 ++ a16
  have hpL : pL.length = 23 := rfl
  change array64 stPtr (pL ++ pR) = _
  rw [array64_append, hpL]
  have hLeft : array64 stPtr pL =
      (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
        cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
        array64 (stPtr + 56#64) a2 ⋆ cell64 (stPtr + 80#64) st.pColNormHi ⋆
        cell64 (stPtr + 88#64) st.pColNormOk ⋆ array64 (stPtr + 96#64) a4 ⋆
        cell64 (stPtr + 112#64) st.pTileAssign ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
        cell64 (stPtr + 128#64) st.pTileF64 ⋆ array64 (stPtr + 136#64) a6 ⋆
        cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
        cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ array64 (stPtr + 168#64) a8) := by
    dsimp only [pL]; repeat rw [array64_append]
    have hl : a0.length = 4 ∧ a1.length = 3 ∧ a2.length = 3 ∧ a3.length = 2 ∧ a4.length = 2 ∧
        a5.length = 3 ∧ a6.length = 1 ∧ a7.length = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hl]
    have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 =
        (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
          cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
      change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
        (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
          (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆ emp))) = _
      rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 3))) a3 =
        (cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk) := by
      change (cell64 (stPtr + 80#64) st.pColNormHi ⋆ (cell64 (stPtr + 80#64 + 8#64) st.pColNormOk ⋆
        emp)) = _
      rw [sep_emp, show stPtr + 80#64 + 8#64 = stPtr + 88#64 by rw [BitVec.add_assoc]; rfl]
    have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 3 + 2 + 2))) a5 =
        (cell64 (stPtr + 112#64) st.pTileAssign ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
          cell64 (stPtr + 128#64) st.pTileF64) := by
      change (cell64 (stPtr + 112#64) st.pTileAssign ⋆
        (cell64 (stPtr + 112#64 + 8#64) st.pTileTheta ⋆
          (cell64 (stPtr + 112#64 + 8#64 + 8#64) st.pTileF64 ⋆ emp))) = _
      rw [sep_emp, show stPtr + 112#64 + 8#64 = stPtr + 120#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 120#64 + 8#64 = stPtr + 128#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 3 + 2 + 2 + 3 + 1))) a7 =
        (cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
          cell64 (stPtr + 160#64) st.pTileMpCnt) := by
      change (cell64 (stPtr + 144#64) st.pTileClG ⋆
        (cell64 (stPtr + 144#64 + 8#64) st.pTileMpMax ⋆
          (cell64 (stPtr + 144#64 + 8#64 + 8#64) st.pTileMpCnt ⋆ emp))) = _
      rw [sep_emp, show stPtr + 144#64 + 8#64 = stPtr + 152#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 152#64 + 8#64 = stPtr + 160#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    rw [hc1, hc3, hc5, hc7]
    change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 56#64) a2 ⋆ _ ⋆ array64 (stPtr + 96#64) a4 ⋆ _ ⋆
      array64 (stPtr + 136#64) a6 ⋆ _ ⋆ array64 (stPtr + 168#64) a8) = _
    ac_rfl
  have hRight : array64 (stPtr + BitVec.ofNat 64 (8 * 23)) pR =
      (cell64 (stPtr + 184#64) st.flags ⋆ array64 (stPtr + 192#64) a10 ⋆
        cell64 (stPtr + 232#64) st.stride ⋆ array64 (stPtr + 240#64) a12 ⋆
        cell64 (stPtr + 256#64) st.tileCnt ⋆ array64 (stPtr + 264#64) a14 ⋆
        cell64 (stPtr + 296#64) st.etaN ⋆ array64 (stPtr + 304#64) a16) := by
    dsimp only [pR]; repeat rw [array64_append]
    have hr : a9.length = 1 ∧ a10.length = 5 ∧ a11.length = 1 ∧ a12.length = 2 ∧
        a13.length = 1 ∧ a14.length = 4 ∧ a15.length = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hr]
    have hbase : stPtr + BitVec.ofNat 64 (8 * 23) = stPtr + 184#64 := rfl
    rw [hbase]
    have hc9 : array64 (stPtr + 184#64) a9 = cell64 (stPtr + 184#64) st.flags := by
      change (cell64 (stPtr + 184#64) st.flags ⋆ emp) = _; rw [sep_emp]
    have hc11 : array64 (stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5))) a11 = cell64 (stPtr +
      232#64) st.stride := by
      rw [show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5)) = stPtr +
        232#64 by rw [BitVec.add_assoc]; rfl]
      change (cell64 (stPtr + 232#64) st.stride ⋆ emp) = _; rw [sep_emp]
    have hc13 : array64 (stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5 + 1 + 2))) a13 =
      cell64 (stPtr + 256#64) st.tileCnt := by
      rw [show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5 + 1 + 2)) = stPtr +
        256#64 by rw [BitVec.add_assoc]; rfl]
      change (cell64 (stPtr + 256#64) st.tileCnt ⋆ emp) = _; rw [sep_emp]
    have hc15 : array64 (stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5 + 1 + 2 + 1 + 4))) a15 =
      cell64 (stPtr + 296#64) st.etaN := by
      rw [show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5 + 1 + 2 + 1 + 4)) = stPtr +
        296#64 by rw [BitVec.add_assoc]; rfl]
      change (cell64 (stPtr + 296#64) st.etaN ⋆ emp) = _; rw [sep_emp]
    rw [hc9, hc11, hc13, hc15,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * 1) = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5 + 1)) = stPtr + 240#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5 + 1 + 2 + 1)) = stPtr + 264#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 5 + 1 + 2 + 1 + 4 + 1)) = stPtr + 304#64 by
        rw [BitVec.add_assoc]; rfl]
  rw [hLeft, hRight]; ac_rfl

theorem l0c1StMem_join_colStep (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    colStepStCells stPtr st errC tlo thi =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_colStep stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm


end


namespace Kit

open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers.Kit
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit

public theorem n_lt4_cases {a : Nat} (h : a < 4) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  match a with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

private theorem rat_abs_sub_le {a b e : Rat} (h : Rat.abs (a - b) ≤ e) :
    a - e ≤ b ∧ b ≤ a + e := by
  have ⟨h1, h2⟩ := rat_abs_le_iff.mp h
  refine ⟨?_, ?_⟩
  · have h3 := Rat.add_le_add_right (c := b - e).mpr h2
    rw [show a - b + (b - e) = a - e by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.add_assoc (-b) b, Rat.neg_add_cancel, Rat.zero_add],
      show e + (b - e) = b by
        rw [Rat.sub_eq_add_neg, Rat.add_comm b, ← Rat.add_assoc,
          Rat.add_neg_cancel, Rat.zero_add]] at h3
    exact h3
  · have h3 := Rat.add_le_add_right (c := b + e).mpr h1
    rw [show -e + (b + e) = b by
        rw [Rat.add_comm b e, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add],
      show a - b + (b + e) = a + e by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-b) b,
          Rat.neg_add_cancel, Rat.zero_add]] at h3
    exact h3

public theorem mc_dot4_batch_slot_ok {P : UnifiedProb} {pb : L0C1ProbBufs} {sb0 : L0C1Bufs}
    {n' t0 t : Nat} {jF : Fin P.p} {out' : List (BitVec 64)}
    (hPn : n' = P.n) (htLo : t0 ≤ t) (htHi : t < t0 + 4)
    (hDot4Post : ∀ k : Fin 4, f64IsFinite (out'.getD k.val 0#64) = true →
      (∀ i : Fin n',
        f64IsFinite (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite ((match k.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64) = true) ∧
      ∀ ca cb nuHi denLo coeffHi etaN errHi : BitVec 64,
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin n' =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin n' => f64ValRat ((match k.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (n' : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((n' : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        Rat.abs (f64ValRat (out'.getD k.val 0#64) -
          dot (fun i : Fin n' =>
              f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
            (fun i : Fin n' => f64ValRat ((match k.val with
              | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
              | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
              | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
              | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64))) ≤
          f64ValRat errHi) :
    Dot4SlotOk P pb sb0 jF t (out'.getD (t - t0) 0#64) := by
  let k4 : Fin 4 := ⟨t - t0, Nat.sub_lt_left_of_lt_add htLo (Nat.add_comm t0 4 ▸ htHi)⟩
  dsimp only [Dot4SlotOk]
  intro hsF ca cb nuHi denLo coeffHi etaN errHi hca0 hcb0 hcaN hcbN hnu hden hdenP hco heta herr
  have hpost := (hDot4Post k4 hsF).2 ca cb nuHi denLo coeffHi etaN errHi hca0 hcb0
  have hfn : ∀ (m : Nat) (hm : m = P.n),
      (normSq (fun i : Fin m =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
        ratSq (f64ValRat ca) →
       normSq (fun i : Fin m => f64ValRat ((match k4.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) ≤
        ratSq (f64ValRat cb) →
       Rat.abs (f64ValRat (out'.getD k4.val 0#64) -
         dot (fun i : Fin m =>
             f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
           (fun i : Fin m => f64ValRat ((match k4.val with
             | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
             | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
             | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
             | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64))) ≤
         f64ValRat errHi) →
      Rat.abs (f64ValRat (out'.getD k4.val 0#64) -
        dot (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64))
          (fun i : Fin P.n => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64))) ≤
        f64ValRat errHi := by
    intro m hm; subst hm; intro hUse
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) =
        (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) :=
      funext fun i => by rw [col_take_getD i.isLt]
    have htEq : t = t0 + k4.val := (Nat.add_sub_of_le htLo).symm
    have hbE : (fun i : Fin P.n => f64ValRat ((match k4.val with
        | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
        | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
        | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
        | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) =
        (fun i : Fin P.n => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64)) := by
      funext i
      rcases n_lt4_cases k4.isLt with h | h | h | h <;>
        (simp only [h]; rw [col_take_getD i.isLt, htEq, h]; try rw [Nat.add_zero])
    rw [hxE, hbE] at hUse; exact hUse hcaN hcbN
  exact hfn n' hPn fun h1 h2 =>
    hpost h1 h2 (by rw [hPn]; exact hnu) hden hdenP hco (by rw [hPn]; exact heta) herr
public theorem mc_dot4_v_enc {P : UnifiedProb} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {jF : Fin P.p} {tN : Nat}
    {cnJ tauHi errHi sBit vLo vHi : BitVec 64}
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (hxVecEq : (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) = P.col jF)
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) ≤ ratSq (f64ValRat tauHi))
    (hSlot : Dot4SlotOk P pb sb0 jF tN sBit)
    (hsF : f64IsFinite sBit = true) (herrF : f64IsFinite errHi = true)
    (herrBd : f64IsFinite errHi = true →
      f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
        f64ValRat errHi)
    (hVLo : f64IsFinite vLo = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat vLo ≤ f64ValRat sBit - f64ValRat errHi)
    (hVHi : f64IsFinite vHi = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat sBit + f64ValRat errHi ≤ f64ValRat vHi)
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true) :
    f64ValRat vLo ≤ P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ≤ f64ValRat vHi := by
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  have habs := hSlot hsF cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN errHi
    hcnJNN htau0 (by rw [hxVecEq]; exact hcnJNorm) htauNorm
    hnu hden hdenP hcoeff heta (herrBd herrF)
  rw [hxVecEq] at habs
  obtain ⟨_, _, hloLe⟩ := hVLo hvLoF
  obtain ⟨_, _, hhiGe⟩ := hVHi hvHiF
  have habs2 := rat_abs_sub_le habs
  exact ⟨Rat.le_trans hloLe habs2.1, Rat.le_trans habs2.2 hhiGe⟩
public theorem mc_dot_norm_enc {P : UnifiedProb} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {jF : Fin P.p} {tN : Nat} {cnJ tauHi errHi dLo dHi : BitVec 64}
    (hVal : ValidatedL0C1Prob ps pb P) (hPn : ps.n.toNat = P.n)
    (hxJFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jF.val * P.n + i.val) 0#64) = true)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) ≤ ratSq (f64ValRat tauHi))
    (herrBd : f64IsFinite errHi = true →
      f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
        f64ValRat errHi)
    (herrFPos : 0 < ps.n.toNat → f64IsFinite errHi = true)
    (hposD : 0 < ps.n.toNat →
      ∀ ca cb nuHi denLo coeffHi etaN,
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (ps.n.toNat : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((ps.n.toNat : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        f64ValRat dLo ≤ dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat =>
            f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ∧
        dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat =>
            f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ≤
          f64ValRat dHi) :
    f64ValRat dLo ≤ P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ≤ f64ValRat dHi := by
  have hn1 := hVal.hn1
  have herrF : f64IsFinite errHi = true := herrFPos (hPn.symm ▸ hn1)
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  let θt : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)
  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
      let aV : RVec n' := fun i =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)
      let bV : RVec n' := fun i =>
        f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)
      normSq aV ≤ ratSq (f64ValRat cnJ) ∧ normSq bV ≤ ratSq (f64ValRat tauHi) ∧
      dot aV bV = P.xtVec θt jF := by
    intro n' hnE; subst hnE
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) = P.col jF :=
      funext fun i => by rw [col_take_getD i.isLt, hVal.hxVal i jF (hxJFin i)]; rfl
    have hbE : (fun i : Fin P.n =>
        f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) = θt :=
      funext fun i => by rw [col_take_getD i.isLt]
    dsimp only; rw [hxE, hbE]; exact ⟨hcnJNorm, htauNorm, rfl⟩
  obtain ⟨hcaN', hcbN', hdotE⟩ := hfn ps.n.toNat hPn
  have hres := hposD (hPn.symm ▸ hn1) cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN
    hcnJNN htau0 hcaN' hcbN' (by rw [hPn]; exact hnu) hden hdenP hcoeff
    (by rw [hPn]; exact heta) (herrBd herrF)
  rwa [hdotE] at hres
public theorem mc_pack_prob {probPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {m0 : Mem 64} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
      Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)) m0 ↔
    L0C1ProbMem probPtr ps pb m0 := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords Shield; sep_perm!

end Kit

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
