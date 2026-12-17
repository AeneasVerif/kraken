/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Checker.PrimalUpperBase`: Rump Residual & Reg WP Helpers (`<= std3`)

Shared residual accumulation invariants, pure bounds, and `pu_reg_wp` helper supporting
`LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpper`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

namespace PrimalUpperBase
end PrimalUpperBase
open PrimalUpperBase
/-! ## 1. Pure Nat/Rat Helpers, Direct WP Wrappers & Fit/Block Upper-Bound Lemmas -/

private theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

public theorem PrimalUpperBase.rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

public theorem PrimalUpperBase.rat_add_le_add
    {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_right c h1) (rat_add_le_left b h2)

private theorem rat_half_mul_eq (r x : Rat) : (1 / 2 : Rat) * (r * x) = (r / 2) * x := by
  rw [Rat.div_def 1 2, Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm (2 : Rat)⁻¹ r, ← Rat.div_def]

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

public theorem PrimalUpperBase.nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

public theorem PrimalUpperBase.nat_lt3_0 {k n : Nat} (h : k + 3 < n) : k < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_right k 3) h

public theorem PrimalUpperBase.nat_lt3_1 {k n : Nat} (h : k + 3 < n) : k + 1 < n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) k) h

public theorem PrimalUpperBase.nat_lt3_2 {k n : Nat} (h : k + 3 < n) : k + 2 < n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) k) h

public theorem PrimalUpperBase.nat_mul_step_le {k n s : Nat} (hkm : k % s = 0)
    (hkl : k < n - n % s) : k + s ≤ n - n % s := by
  have hk : k = s * (k / s) := by
    have h := Nat.div_add_mod k s; rw [hkm, Nat.add_zero] at h; exact h.symm
  have hn : n - n % s = s * (n / s) := by
    have h := Nat.div_add_mod n s; exact Nat.sub_eq_of_eq_add h.symm
  rw [hk, hn] at hkl ⊢
  have hlt : k / s < n / s := Nat.lt_of_mul_lt_mul_left hkl
  have hle : k / s + 1 ≤ n / s := hlt
  have h1 := Nat.mul_le_mul_left s hle
  rwa [Nat.mul_add, Nat.mul_one] at h1

public theorem PrimalUpperBase.nat_add_mod_zero {k s : Nat} (h : k % s = 0) : (k + s) % s = 0 := by
  rw [Nat.add_mod_right, h]

public theorem PrimalUpperBase.nat_sub_step_lt
    {k m s : Nat} (hs : 0 < s) (hkl : k < m) : m - (k + s) < m - k :=
  Nat.sub_lt_sub_left hkl (Nat.lt_add_of_pos_right hs)

public theorem PrimalUpperBase.nat_mod_sub_le_half {n s : Nat} : n - n % (2 * s) ≤ n - n % s := by
  have h1 : n - n % (2 * s) = 2 * s * (n / (2 * s)) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod n (2 * s)).symm
  have h2 : n - n % s = s * (n / s) := Nat.sub_eq_of_eq_add (Nat.div_add_mod n s).symm
  rw [h1, h2, Nat.mul_comm 2 s, Nat.mul_assoc]
  exact Nat.mul_le_mul_left s (by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm 2]; exact Nat.div_mul_le_self (n / s) 2)

public theorem PrimalUpperBase.nat_mod_of_mul2 {k s : Nat} (h : k % (2 * s) = 0) : k % s = 0 := by
  have hk : k = 2 * s * (k / (2 * s)) := by
    have hd := Nat.div_add_mod k (2 * s); rw [h, Nat.add_zero] at hd; exact hd.symm
  rw [hk, Nat.mul_comm 2 s, Nat.mul_assoc, Nat.mul_mod_right]

public theorem PrimalUpperBase.nat_dim_lt_pow64 {n : Nat} (hn : n ≤ bwenMaxDim) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hn (by decide)

public theorem PrimalUpperBase.bv64_add1_max
    {j : BitVec 64} {n : Nat} (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) :
    (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))

public theorem PrimalUpperBase.bv64_add_small {k : BitVec 64} {s n : Nat} (hks : k.toNat + s ≤ n)
    (hn : n < 2 ^ 64) : (k + BitVec.ofNat 64 s).toNat = k.toNat + s := by
  have hlt : k.toNat + s < 2 ^ 64 := Nat.lt_of_le_of_lt hks hn
  have hs : s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left s k.toNat) hlt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hlt]

private theorem normBound_default (P : UnifiedProb) (β : RVec P.p) (g : Fin P.effNg) :
    let s := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
    0 ≤ s ∧ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq s := by
  dsimp only
  have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
    (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
  refine ⟨Rat.add_nonneg hnn (by decide : (0 : Rat) ≤ 1), ?_⟩
  let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
  have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
  change a ≤ ratSq (a + 1); unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_one, Rat.one_mul]
  have h0 : 0 ≤ a * a + a + 1 :=
    Rat.add_nonneg (Rat.add_nonneg ha2 hnn) (by decide : (0 : Rat) ≤ 1)
  have hle := rat_add_le_left a h0; rw [Rat.add_zero] at hle
  have hre : a + (a * a + a + 1) = a * a + a + (a + 1) := by
    rw [Rat.add_comm a (a * a + a + 1), Rat.add_assoc (a * a + a) 1 a, Rat.add_comm (1 : Rat) a]
  rwa [hre] at hle

public theorem PrimalUpperBase.primalResColInnerInv_step4_pk {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rW aW pr0 pr1 pr2 pr3 pa0 pa1 pa2 pa3 : List (BitVec 64)}
    {x0 x1 x2 x3 bBit p0 p1 p2 p3 r0 r1 r2 r3 a0 a1 a2 a3 : BitVec 64}
    (hj : j < P.p) (hk3 : k + 3 < P.n) (hInv : PrimalResColInnerInv P β j nnz k rW aW)
    (hx0 : f64ValRat x0 = P.X ⟨k, nat_lt3_0 hk3⟩ ⟨j, hj⟩)
    (hx1 : f64ValRat x1 = P.X ⟨k + 1, nat_lt3_1 hk3⟩ ⟨j, hj⟩)
    (hx2 : f64ValRat x2 = P.X ⟨k + 2, nat_lt3_2 hk3⟩ ⟨j, hj⟩)
    (hx3 : f64ValRat x3 = P.X ⟨k + 3, hk3⟩ ⟨j, hj⟩) (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hp0 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d x0) (unpackFloat .d bBit)) p0)
    (hp1 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d x1) (unpackFloat .d bBit)) p1)
    (hp2 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d x2) (unpackFloat .d bBit)) p2)
    (hp3 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d x3) (unpackFloat .d bBit)) p3)
    (hpr0 : pr0 = rW.set k r0) (hpr1 : pr1 = pr0.set (k + 1) r1)
    (hpr2 : pr2 = pr1.set (k + 2) r2) (hpr3 : pr3 = pr2.set (k + 3) r3)
    (hpa0 : pa0 = aW.set k a0) (hpa1 : pa1 = pa0.set (k + 1) a1)
    (hpa2 : pa2 = pa1.set (k + 2) a2) (hpa3 : pa3 = pa2.set (k + 3) a3)
    (hr0 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rW[k]'(hInv.1.symm ▸ nat_lt3_0 hk3))) (unpackFloat .d p0)) r0)
    (hr1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((rW.set k r0)[k + 1]'(by rw [List.length_set, hInv.1]; exact nat_lt3_1 hk3)))
      (unpackFloat .d p1)) r1)
    (hr2 : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d
      ((pr0.set (k + 1) r1)[k + 2]'(by
        rw [List.length_set, hpr0, List.length_set, hInv.1]; exact nat_lt3_2 hk3)))
      (unpackFloat .d p2)) r2)
    (hr3 : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d
      ((pr1.set (k + 2) r2)[k + 3]'(by
        rw [List.length_set, hpr1, List.length_set, hpr0, List.length_set, hInv.1]; exact hk3)))
      (unpackFloat .d p3)) r3)
    (ha0 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aW[k]'(hInv.2.1.symm ▸ nat_lt3_0 hk3)))
      (unpackFloat .d (p0 &&& ivAbsMask))) a0)
    (ha1 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d
      ((aW.set k a0)[k + 1]'(by rw [List.length_set, hInv.2.1]; exact nat_lt3_1 hk3)))
      (unpackFloat .d (p1 &&& ivAbsMask))) a1)
    (ha2 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d
      ((pa0.set (k + 1) a1)[k + 2]'(by
        rw [List.length_set, hpa0, List.length_set, hInv.2.1]; exact nat_lt3_2 hk3)))
      (unpackFloat .d (p2 &&& ivAbsMask))) a2)
    (ha3 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d
      ((pa1.set (k + 2) a2)[k + 3]'(by
        rw [List.length_set, hpa1, List.length_set, hpa0, List.length_set, hInv.2.1]; exact hk3)))
      (unpackFloat .d (p3 &&& ivAbsMask))) a3) :
    PrimalResColInnerInv P β j nnz (k + 4) pr3 pa3 := by
  have hrL := hInv.1; have haL := hInv.2.1
  have hne01 : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
  have hne02 : k ≠ k + 2 := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  have hne03 : k ≠ k + 3 := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3))
  have hne12 : k + 1 ≠ k + 2 := Nat.ne_of_lt (Nat.lt_succ_self (k + 1))
  have hne13 : k + 1 ≠ k + 3 := Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 3) k)
  have hne23 : k + 2 ≠ k + 3 := Nat.ne_of_lt (Nat.lt_succ_self (k + 2))
  subst hpr3 hpr2 hpr1 hpr0 hpa3 hpa2 hpa1 hpa0
  rw [getElem_eq_getD rW 0#64 (hrL.symm ▸ nat_lt3_0 hk3) rfl] at hr0
  rw [List.getElem_set_ne hne01, getElem_eq_getD rW 0#64 (hrL.symm ▸ nat_lt3_1 hk3) rfl] at hr1
  rw [List.getElem_set_ne hne12, List.getElem_set_ne hne02,
    getElem_eq_getD rW 0#64 (hrL.symm ▸ nat_lt3_2 hk3) rfl] at hr2
  rw [List.getElem_set_ne hne23, List.getElem_set_ne hne13, List.getElem_set_ne hne03,
    getElem_eq_getD rW 0#64 (hrL.symm ▸ hk3) rfl] at hr3
  rw [getElem_eq_getD aW 0#64 (haL.symm ▸ nat_lt3_0 hk3) rfl] at ha0
  rw [List.getElem_set_ne hne01, getElem_eq_getD aW 0#64 (haL.symm ▸ nat_lt3_1 hk3) rfl] at ha1
  rw [List.getElem_set_ne hne12, List.getElem_set_ne hne02,
    getElem_eq_getD aW 0#64 (haL.symm ▸ nat_lt3_2 hk3) rfl] at ha2
  rw [List.getElem_set_ne hne23, List.getElem_set_ne hne13, List.getElem_set_ne hne03,
    getElem_eq_getD aW 0#64 (haL.symm ▸ hk3) rfl] at ha3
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
  rw [hlpEq, hbEq] at hpLe; rw [hbEq] at hbPos
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  rw [ite_eq_left (Rat.le_of_lt hbPos), ite_eq_right (Rat.not_le.mpr hbPos),
    Rat.mul_zero, Rat.add_zero]
  exact Rat.le_trans (rat_add_le_left (f64ValRat reg0) hpLe) haddLe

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
  rw [f64ValRat_neg, hlnEq, hbEq] at hpLe; rw [hbEq] at hbNeg
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  rw [ite_eq_right (Rat.not_le.mpr hbNeg), ite_eq_left (Rat.le_of_lt hbNeg),
    Rat.mul_zero, Rat.zero_add]
  exact Rat.le_trans (rat_add_le_left (f64ValRat reg0) hpLe) haddLe

private theorem primalCoordL1_zero {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    (hp0 : 0 < β c → P.lamPos c = 0) (hn0 : β c < 0 → P.lamNeg c = 0) :
    P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) = 0 := by
  unfold ratPosPart ratNegPart
  by_cases hgt : 0 < β c
  · rw [ite_eq_left (Rat.le_of_lt hgt), ite_eq_right (Rat.not_le.mpr hgt),
      hp0 hgt, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  · by_cases hlt : β c < 0
    · rw [ite_eq_right (Rat.not_le.mpr hlt), ite_eq_left (Rat.le_of_lt hlt),
        hn0 hlt, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    · have h0 : β c = 0 := Rat.le_antisymm (Rat.not_lt.mp hgt) (Rat.not_lt.mp hlt)
      rw [h0, ite_eq_left Rat.le_refl, Rat.mul_zero, Rat.neg_zero,
        ite_eq_left Rat.le_refl, Rat.mul_zero, Rat.add_zero]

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
  rw [f64ValRat_half] at hhalfLe; rw [hrhoEq] at hrbLe; rw [hbEq] at hb2Le
  have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hb2Le (P.hrho c)) hrbLe
  have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1
    (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))) hhalfLe
  rw [rat_half_mul_eq] at h2
  exact ⟨h1F, Rat.le_trans (rat_add_le_left (f64ValRat reg1) h2) haddLe⟩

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
      (by rw [rat_abs_eq, rat_abs_eq, ite_eq_left hl1NN,
        ite_eq_left (Rat.le_trans hl1NN hl1Le)]; exact hl1Le)
    exact Rat.le_trans h1 hl1SqLe
  rw [hgwEq] at hgwLe; rw [f64ValRat_half] at hhalfLe
  have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight gF)) hgwLe
  have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1
    (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))) hhalfLe
  rw [rat_half_mul_eq] at h2
  obtain ⟨hs0, hsSq⟩ := normBound_default P β gF
  refine ⟨hStartF, _, hs0, hsSq, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind, ← Rat.add_assoc]
  exact Rat.le_trans (rat_add_le_add hBaseLe h2) haddLe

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
  refine ⟨hStartF, f64ValRat sqBit, hSqNN, Rat.le_trans hl2Le hL2Sq, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind, ← Rat.add_assoc]
  exact Rat.le_trans (rat_add_le_add hBaseLe hgwLe) haddLe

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
  · cases P.gKind gF <;>
      simp only [hw, Rat.div_def, Rat.zero_mul, Rat.add_zero] <;> exact hBaseLe

private theorem fcmp_gt_zero_false_of_nonneg {w : BitVec 64} {v : Rat}
    (hF : f64IsFinite w = true) (hV : f64ValRat w = v) (hNN : 0 ≤ v)
    (hcf : fcmpLeaf .gt .d w 0#64 = false) : v = 0 := by
  by_cases h0 : v = 0
  · exact h0
  · exfalso
    have hpos : 0 < f64ValRat w := hV.symm ▸ Rat.lt_of_le_of_ne hNN (Ne.symm h0)
    exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_gt_zero_iff hF).mpr hpos))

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
  rw [rangeSum_full] at hr2Bd; rw [f64ValRat_half] at hmulLe
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hr2Bd
    (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))) hmulLe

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
  rw [rangeSum_step hg0 hj]
  exact Rat.le_trans (rat_add_le_right _ hp) haddLe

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
  rw [rangeSum_step hg0 hj]
  exact Rat.le_trans (rat_add_le_add hp hb2Le) haddLe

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
  rw [hpen, ← Rat.add_assoc, ← Rat.add_assoc]
  exact ⟨hSF, Rat.le_trans (rat_add_le_right _ (Rat.le_trans (rat_add_le_right _ hle0) hle1)) hle2⟩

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
    · simp only [hkg, ↓reduceIte]
      exact hsPrev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkg)
  · rw [finSum_prefix_step_congr g hg (fun k => P.blockPen k β (sβ k))
      (fun k => P.blockPen k β (sβ' k))
      (fun k hk => by dsimp only [sβ']; simp only [Nat.ne_of_lt hk, ↓reduceIte])]
    have hSelf : sβ' ⟨g, hg⟩ = s_g := by dsimp only [sβ']; simp
    rw [hSelf]
    exact Rat.le_trans (rat_add_le_right _ hSumPrev) hBlkLe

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
  exact ⟨sβ, fun k => hsAll k k.isLt, Rat.le_trans (rat_add_le_add hFitLe hRegLe) haddLe⟩

private theorem primalCoordRho_zero_of_ne {bjBit : BitVec 64} {v rho : Rat}
    (hbF : f64IsFinite bjBit = true) (hbV : f64ValRat bjBit = v)
    (hcf : fcmpLeaf .ne .d bjBit 0#64 = false) : (rho / 2) * ratSq v = 0 := by
  have hv0 : v = 0 := by
    by_cases h0 : v = 0
    · exact h0
    · exfalso; exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_ne_zero_iff hbF).mpr (hbV ▸ h0)))
  rw [hv0]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero]

private theorem primalCoordRho_zero_of_rho0 {v rho : Rat} (h : rho = 0) :
    (rho / 2) * ratSq v = 0 := by
  rw [h, Rat.div_def, Rat.zero_mul, Rat.zero_mul]

private theorem primalGroupBlock_none_of_not_el {P : UnifiedProb} (gF : Fin P.effNg)
    {kd : BitVec 32} {gw : BitVec 64}
    (hgwV : f64ValRat gw = P.gWeight gF)
    (hBwOf : kd ≠ 1#32 → kd ≠ 2#32 → P.gKind gF = .bwen)
    (hNotEl : ¬(kd = 1#32 ∧ 0 < f64ValRat gw)) (hNot2 : kd ≠ 2#32) :
    P.gKind gF = .bwen ∨ P.gWeight gF = 0 := by
  by_cases h1 : kd = 1#32
  · right
    have hle : f64ValRat gw ≤ 0 := Rat.not_lt.mp fun hp => hNotEl ⟨h1, hp⟩
    rw [hgwV] at hle
    exact Rat.le_antisymm hle (P.hgWeight gF)
  · left; exact hBwOf h1 hNot2

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) & Direct WP/Memory Helpers -/

namespace PrimalUpperBase

c0_subexpr! puResSub from bwen_primal_upper_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

c0_subexpr! puFitSub from puResSub at
  [to_group, body 0, to_jnz, jnzF]

c0_subexpr! puRegSub from puFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_group, body 0]

end PrimalUpperBase

private c0_subexpr! puGrpInnerSub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

public theorem PrimalUpperBase.lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | n + 4, hl => exact absurd hl (Nat.not_lt.mpr (Nat.le_add_left 4 n))

public theorem PrimalUpperBase.lane_splatV8 (x : BitVec 64) (l : Fin 8) :
    lane 3 ((((x, x), (x, x)), ((x, x), (x, x))) : Val (Ty.vec 3 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | n + 8, hl => exact absurd hl (Nat.not_lt.mpr (Nat.le_add_left 8 n))

public theorem PrimalUpperBase.primalResColInnerInv_stepVec
    {d : Nat} {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {xjWs rW aW : List (BitVec 64)} {bBit : BitVec 64}
    {vbj vp vr' va' : Val (Ty.vec d f64)}
    (hj : j < P.p) (hk : k + 2 ^ d ≤ P.n) (hxjL : xjWs.length = P.n)
    (hCol : PrimalResColInnerInv P β j nnz k rW aW)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hvbj : ∀ l : Fin (2 ^ d), lane d vbj l.val = bBit)
    (hpRel : vecFloatRel2 UnpackedFloat.mul d
      (vecF64OfList d ((xjWs.drop k).take (2 ^ d))) vbj vp)
    (hrRel : vecFloatRel2 UnpackedFloat.sub d
      (vecF64OfList d ((rW.drop k).take (2 ^ d))) vp vr')
    (haRel : vecFloatRel2 UnpackedFloat.add d
      (vecF64OfList d ((aW.drop k).take (2 ^ d)))
      (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) d vp) va') :
    PrimalResColInnerInv P β j nnz (k + 2 ^ d)
      (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d))
      (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)) := by
  rcases hCol with ⟨hrL, haL, hrows⟩
  have hkle : k ≤ P.n := Nat.le_trans (Nat.le_add_right k (2 ^ d)) hk
  have hNewR : (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, hrL, Nat.min_eq_left hkle, Nat.add_sub_cancel' hk]
  have hNewA : (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, haL, Nat.min_eq_left hkle, Nat.add_sub_cancel' hk]
  refine ⟨hNewR, hNewA, fun idx => ?_⟩
  rw [array64_splice_vecF64_getD (hrL.symm ▸ hk) (hrL.symm ▸ idx.isLt),
    array64_splice_vecF64_getD (haL.symm ▸ hk) (haL.symm ▸ idx.isLt)]
  by_cases hmid : k ≤ idx.val ∧ idx.val < k + 2 ^ d
  · simp only [hmid, and_self, ↓reduceIte]
    have hlLt : idx.val - k < 2 ^ d := Nat.sub_lt_left_of_lt_add hmid.1 hmid.2
    let l : Fin (2 ^ d) := ⟨idx.val - k, hlLt⟩
    have hidxEq : k + l.val = idx.val := Nat.add_sub_of_le hmid.1
    have hprev := hrows idx
    have hnot : ¬(idx.val < k) := Nat.not_lt.mpr hmid.1
    simp only [hnot, ↓reduceIte] at hprev
    have hp := vecFloatRel2_lane UnpackedFloat.mul d _ vbj vp hpRel l.val
    have hr := vecFloatRel2_lane UnpackedFloat.sub d _ vp vr' hrRel l.val
    have ha := vecFloatRel2_lane UnpackedFloat.add d _ _ va' haRel l.val
    rw [lane_vecF64OfList_slice (hxjL.symm ▸ hk) l.isLt, hvbj l, hidxEq] at hp
    rw [lane_vecF64OfList_slice (hrL.symm ▸ hk) l.isLt, hidxEq] at hr
    rw [lane_vecF64OfList_slice (haL.symm ▸ hk) l.isLt, vecF64Map_lane, hidxEq] at ha
    have hstep := primalResRowState_step hprev hp hr ha
    have hxEq : xjWs.getD idx.val 0#64 = xjWs[idx.val]'(hxjL.symm ▸ idx.isLt) :=
      (getElem_eq_getD xjWs 0#64 (hxjL.symm ▸ idx.isLt) rfl).symm
    rw [hxEq, hxjGet idx.val idx.isLt, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj,
      show P.y idx - (rangeSum 0 j (fun c => P.X idx c * β c) + P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩) =
        P.y idx - rangeSum 0 j (fun c => P.X idx c * β c) - P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩ by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]]
    exact hstep
  · simp only [hmid, ↓reduceIte]
    have hprev := hrows idx
    by_cases hlt : idx.val < k
    · have hlt2 : idx.val < k + 2 ^ d := Nat.lt_of_lt_of_le hlt (Nat.le_add_right k (2 ^ d))
      simp only [hlt, hlt2, ↓reduceIte] at hprev ⊢; exact hprev
    · have hnot2 : ¬(idx.val < k + 2 ^ d) := fun h => hmid ⟨Nat.not_lt.mp hlt, h⟩
      simp only [hlt, hnot2, ↓reduceIte] at hprev ⊢; exact hprev

public theorem PrimalUpperBase.wp_jnz_t
    {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

public theorem PrimalUpperBase.wp_jnz_f
    {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

public theorem PrimalUpperBase.wp_jnz_split
    {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

public theorem PrimalUpperBase.wp_ld
    {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

public theorem PrimalUpperBase.wp_call_addHi
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val f64} {k : Tup Val [f64] → Expr Val Cont rs} {hint}
    (h : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hk : ∀ r : BitVec 64, (f64IsFinite r = true → f64IsFinite a.val = true ∧
      f64IsFinite b.val = true ∧ f64ValRat a.val + f64ValRat b.val ≤ f64ValRat r) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [f64, f64]) (bs := [f64]) "f64_add_hi" (a, b, ()) k hint) m :=
  head_wp_call rfl (h (a.val, b.val, ()) m _ X fun r hr => hk r hr)

public theorem PrimalUpperBase.wp_call_subLo
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val f64} {k : Tup Val [f64] → Expr Val Cont rs} {hint}
    (h : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hk : ∀ r : BitVec 64, (f64IsFinite r = true → f64IsFinite a.val = true ∧
      f64IsFinite b.val = true ∧ f64ValRat r ≤ f64ValRat a.val - f64ValRat b.val) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [f64, f64]) (bs := [f64]) "f64_sub_lo" (a, b, ()) k hint) m :=
  head_wp_call rfl (h (a.val, b.val, ()) m _ X fun r hr => hk r hr)

public theorem PrimalUpperBase.wp_call_mulHi
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val f64} {k : Tup Val [f64] → Expr Val Cont rs} {hint}
    (h : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hk : ∀ r : BitVec 64, (f64IsFinite r = true → f64IsFinite a.val = true ∧
      f64IsFinite b.val = true ∧ f64ValRat a.val * f64ValRat b.val ≤ f64ValRat r) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [f64, f64]) (bs := [f64]) "f64_mul_hi" (a, b, ()) k hint) m :=
  head_wp_call rfl (h (a.val, b.val, ()) m _ X fun r hr => hk r hr)

public theorem PrimalUpperBase.wp_call_divHi
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val f64} {k : Tup Val [f64] → Expr Val Cont rs} {hint}
    (h : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hk : ∀ r : BitVec 64, (f64IsFinite r = true → f64IsFinite a.val = true ∧
      f64IsFinite b.val = true ∧ f64ValRat b.val ≠ 0 ∧
      f64ValRat a.val / f64ValRat b.val ≤ f64ValRat r) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [f64, f64]) (bs := [f64]) "f64_div_hi" (a, b, ()) k hint) m :=
  head_wp_call rfl (h (a.val, b.val, ()) m _ X fun r hr => hk r hr)

public theorem PrimalUpperBase.wp_call_sqrtHi
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : Arg Val f64} {k : Tup Val [f64] → Expr Val Cont rs} {hint}
    (h : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hk : ∀ r : BitVec 64, (f64IsFinite r = true → f64IsFinite x.val = true ∧
      0 ≤ f64ValRat x.val ∧ 0 ≤ f64ValRat r ∧ f64ValRat x.val ≤ ratSq (f64ValRat r)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [f64]) (bs := [f64]) "f64_sqrt_hi" (x, ()) k hint) m :=
  head_wp_call rfl (h (x.val, ()) m _ X fun r hr => hk r hr)

private theorem array64_replace_slice {a : BitVec 64} {xs ys : List (BitVec 64)} {off len : Nat}
    (hfit : off + len ≤ xs.length) (hylen : ys.length = len) :
    array64 a (xs.take off ++ ys ++ xs.drop (off + len)) =
      (array64 (a + BitVec.ofNat 64 (8 * off)) ys ⋆
        (array64 a (xs.take off) ⋆
          array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)))) := by
  have h1 : (xs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right off len) hfit)
  rw [array64_append, array64_append, h1, List.length_append, h1, hylen]
  funext m; exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

public theorem PrimalUpperBase.a8
    (a i : BitVec 64) : a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) :=
  addr_mul8 a i i.toNat rfl

public theorem PrimalUpperBase.a8o (a i : BitVec 64) (k : Nat) :
    a + i * 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (i.toNat + k)) := by
  rw [a8 a i, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

public theorem PrimalUpperBase.a8a (a i : BitVec 64) (k : Nat) (h : i.toNat + k < 2 ^ 64) :
    a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k i.toNat) h
  exact addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h])

private theorem a4 (a i : BitVec 64) : a + i * 4#64 = a + BitVec.ofNat 64 (4 * i.toNat) :=
  congrArg (a + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

public theorem PrimalUpperBase.ldV
    {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) := by
  rw [hp]; rw [array64_slice_out a xs off (2 ^ d) hi, sep_assoc] at h
  have hlen : ((xs.drop off).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hi)]
  exact loadVal_vecF64_of_array64 h hlen hw

public theorem PrimalUpperBase.stV
    {Γ : Env} {rs : List Ty} {d : Nat} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} (v : Val (Ty.vec d f64))
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m', (array64 a (xs.take off ++ vecF64ToList d v ++ xs.drop (off + 2 ^ d)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := Ty.vec d f64) (Arg.var v) (Arg.var p) cont) m := by
  rw [array64_slice_out a xs off (2 ^ d) hi, sep_assoc] at h
  have hlen : ((xs.drop off).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hi)]
  refine ⟨hp ▸ storeOk_vecF64_of_array64 h hlen hw, hk _ ?_⟩
  dsimp only [Arg.val]; rw [hp, array64_replace_slice hi (vecF64ToList_length d v), sep_assoc]
  exact storeMem_vecF64_array64 h hlen hw v

public theorem PrimalUpperBase.ldF (a : BitVec 64) (off : Nat)
    {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length) : loadVal m f64 p = some xs[off] := by
  rw [hp]; rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

public theorem PrimalUpperBase.stF
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64) (off : Nat)
    {p : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ R) m)
    (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) (Arg.var v) (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private theorem store_f64_arr64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

@[expose] public def PrimalUpperBase.PuMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
      out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) m

public theorem PrimalUpperBase.wp_pu_ld_out_tmpHi
    {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * 5))
    (hk : wp Γ Q X (k out0.tmp_hi) m) : wp Γ Q X (.load f64 a k) m := by
  unfold PuMem at hm
  have hmOut : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ _) m := fperm% hm
  exact ⟨out0.tmp_hi, ha ▸ loadVal_array64 (i := 5) (by dsimp only [List.length]; decide) hmOut, hk⟩

private theorem puMem_grp_pos {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R)) m := by
  unfold PuMem at hm; simp only [hne, ↓reduceIte] at hm; exact fperm% hm

private theorem wp_pu_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (idx : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupPtr + idx * 4#64)
    (hi : idx.toNat < pb.gPtrWs.length) (hk : wp Γ Q X (k (pb.gPtrWs[idx.toNat]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gPtrWs[idx.toNat]'hi, (ha.trans (a4 ps.pGroupPtr idx)) ▸
    loadVal_array (t := i32) (by decide) hi (fperm% (puMem_grp_pos hm hne)), hk⟩

private theorem wp_pu_ld_gKind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupKind + g * 4#64)
    (hg : g.toNat < pb.gKindWs.length) (hk : wp Γ Q X (k (pb.gKindWs[g.toNat]'hg)) m) :
    wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gKindWs[g.toNat]'hg, (ha.trans (a4 ps.pGroupKind g)) ▸
    loadVal_array (t := i32) (by decide) hg (fperm% (puMem_grp_pos hm hne)), hk⟩

private theorem wp_pu_ld_gW {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupW + g * 8#64)
    (hg : g.toNat < pb.gWws.length) (hk : wp Γ Q X (k (pb.gWws[g.toNat]'hg)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨pb.gWws[g.toNat]'hg, (ha.trans (a8 ps.pGroupW g)) ▸
    loadVal_array64 hg (fperm% (puMem_grp_pos hm hne)), hk⟩

public theorem PrimalUpperBase.wp_pu_st_out_phi
    {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * 1))
    (hk : ∀ m', PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold PuMem at hm
  have hmOut : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ _) m := fperm% hm
  obtain ⟨hok, hst⟩ := store_f64_arr64 (i := 1) v.val (by dsimp only [List.length]; decide) hmOut
  refine ⟨ha ▸ hok, hk _ ?_⟩
  unfold PuMem; exact fperm% (ha ▸ hst)

public theorem PrimalUpperBase.wp_pu_st_out_err
    {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * 8))
    (hk : ∀ m', PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with errCode := v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold PuMem at hm
  have hmOut : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ _) m := fperm% hm
  obtain ⟨hok, hst⟩ := store_array64 (i := 8) v.val (by dsimp only [List.length]; decide) hmOut
  refine ⟨ha ▸ hok, hk _ ?_⟩
  unfold PuMem; exact fperm% (ha ▸ hst)

private theorem pu_grp_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hgLt : g.toNat < P.effNg)
    (hg0Eq : g0.toNat = P.g0 ⟨g.toNat, hgLt⟩)
    (hg1Eq : g1.toNat = P.g1 ⟨g.toNat, hgLt⟩)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat →
          0 ≤ sβ k ∧
          rangeSum (P.g0 k) (P.g1 k)
            (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤
            ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg =>
          if k.val < g.toNat then
            P.blockPen k (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
          else 0) ≤ f64ValRat reg_hi)
    (ih5 : ∀ (xs : Tup Val [i64, f64, i64]),
      P.effNg - xs.2.2.1.toNat < P.effNg - g.toNat →
      (xs.2.2.1.toNat ≤ P.effNg ∧
        (f64IsFinite xs.2.1 = true →
          ∃ sβ : Fin P.effNg → Rat,
            (∀ k : Fin P.effNg, k.val < xs.2.2.1.toNat →
              0 ≤ sβ k ∧
              rangeSum (P.g0 k) (P.g1 k)
                (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤
                ratSq (sβ k)) ∧
            finSum (fun k : Fin P.effNg =>
              if k.val < xs.2.2.1.toNat then
                P.blockPen k (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
              else 0) ≤ f64ValRat xs.2.1)) →
      J5 xs m3) :
    wp Γ Q X (puGrpInnerSub probPtr betaPtr (J5, ()) reg_hi g g0 g1 kd gw) m3 := by
  unfold puGrpInnerSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _,
    _, _, hlpL, hlnL, hrhoL, _, _, _, _, _, hC, _, _⟩
  have hPpLt64 : P.p < 2 ^ 64 := nat_dim_lt_pow64 P.hp.2
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  have hmProb : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ _) m3 := fperm% hm4u
  have hLdLp : loadVal m3 i64 (probPtr + 40#64) = some ps.pLamPos :=
    loadVal_array64 (i := 5) (by dsimp only [List.length]; decide) hmProb
  have hLdLn : loadVal m3 i64 (probPtr + 48#64) = some ps.pLamNeg :=
    loadVal_array64 (i := 6) (by dsimp only [List.length]; decide) hmProb
  have hLdRho : loadVal m3 i64 (probPtr + 56#64) = some ps.pRho :=
    loadVal_array64 (i := 7) (by dsimp only [List.length]; decide) hmProb
  have hmBeta : (array64 betaPtr betaWs ⋆ _) m3 := fperm% hm4u
  have hmLp : (array64 ps.pLamPos pb.lpWs ⋆ _) m3 := fperm% hm4u
  have hmLn : (array64 ps.pLamNeg pb.lnWs ⋆ _) m3 := fperm% hm4u
  have hmRho : (array64 ps.pRho pb.rhoWs ⋆ _) m3 := fperm% hm4u
  clear hm4 hm4u hmProb
  fsteps_straight; refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, l1Hi, l2sqHi, ()) =>
      P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
      (f64IsFinite regC = true → f64IsFinite reg_hi = true ∧
        f64ValRat reg_hi + rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) ≤
          f64ValRat regC) ∧
      (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1Hi = true →
        rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤ f64ValRat l1Hi) ∧
      (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sqHi = true →
        rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi))
    (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
    (fun J5a hJ5a => by
      fsteps_straight; refine hJ5a (g0, reg_hi, 0#64, 0#64, ())
        ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ Nat.le_of_lt hg01,
        fun hF => by rw [hg0Eq, rangeSum_empty, Rat.add_zero]; exact ⟨hF, Rat.le_refl⟩,
        fun _ _ => by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        fun _ _ => by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl⟩)
    (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
  rcases hinv5a with ⟨hj5aGe, hj5aLe, hregC, hl1C, hl2C⟩
  fsteps_straight; refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hj5aLt : j5a.toNat < P.g1 gF := hg1Eq ▸ decide_eq_true_iff.mp hjLtB
    have hj5aP : j5a.toNat < P.p := Nat.lt_of_lt_of_le hj5aLt hg1p
    have hjBeta : j5a.toNat < betaWs.length := hbetaL.symm ▸ hj5aP
    have hjLp : j5a.toNat < pb.lpWs.length := hlpL.symm ▸ hj5aP
    have hjLn : j5a.toNat < pb.lnWs.length := hlnL.symm ▸ hj5aP
    have hjRho : j5a.toNat < pb.rhoWs.length := hrhoL.symm ▸ hj5aP
    let cF : Fin P.p := ⟨j5a.toNat, hj5aP⟩
    have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
    have hbjF : f64IsFinite (betaWs[j5a.toNat]'hjBeta) = true := hgb.symm ▸ hBetaFin cF
    have hbjV : f64ValRat (betaWs[j5a.toNat]'hjBeta) = β cF := by rw [hgb]
    have hC_j := hC cF
    let P_reg1 (reg1 : BitVec 64) : Prop :=
      f64IsFinite reg1 = true → f64IsFinite regC = true ∧
        f64ValRat regC + (P.lamPos cF * ratPosPart (β cF) +
          P.lamNeg cF * ratNegPart (β cF)) ≤ f64ValRat reg1
    fsteps_straight
    refine wp_ld (ldF betaPtr j5a.toNat (a8 _ j5a) hmBeta hjBeta) ?_; fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
      (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) hreg1 => ?_)
    · fsteps_straight
      refine wp_join0_same_eb (0 < β cF → P.lamPos cF = 0)
        (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hgtB => ?_) (fun hgtF => by
          fsteps_straight; exact hJe1 fun hgt => False.elim <| Bool.false_ne_true
            (hgtF.symm.trans ((fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt))))
        fsteps_straight; refine wp_ld hLdLp ?_; fsteps_straight
        refine wp_ld (ldF ps.pLamPos j5a.toNat (a8 _ j5a) hmLp hjLp) ?_; fsteps_straight
        have hglp := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
        refine wp_jnz_split (fun _ => ?_) (fun hlpF => by
          fsteps_straight; exact hJe1 fun _ => fcmp_gt_zero_false_of_nonneg (hglp.symm ▸ hC_j.1)
            (hglp.symm ▸ hC_j.2.1) (P.hlamPos cF) hlpF)
        fsteps_straight; refine wp_ld hLdLp ?_; fsteps_straight
        refine wp_ld (ldF ps.pLamPos j5a.toNat (a8 _ j5a) hmLp hjLp) ?_; fsteps_straight
        refine wp_call_mulHi hMulHi fun prod hprod => ?_; fsteps_straight
        refine wp_call_addHi hAddHi fun reg1 hadd1 => ?_; fsteps_straight
        exact hJr1 (reg1, ()) (primalCoordL1_pos cF ((fcmpLeaf_gt_zero_iff hbjF).mp hgtB)
          hbjV (hglp.symm ▸ hC_j.2.1) hprod hadd1)
      · dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
          (fun Jr1' hJr1' => ?_)
          (fun _ (reg1, ()) hreg1' => by
            dsimp only [Blocks.get] at *; fsteps_straight; exact hJr1 (reg1, ()) hreg1')
        fsteps_straight; refine wp_jnz_split (fun hltB => ?_) (fun hltF => by
          fsteps_straight; refine hJr1' (regC, ()) fun hCF => ?_
          have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun hlt => False.elim <| Bool.false_ne_true
            (hltF.symm.trans ((fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ hlt)))
          rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]; exact ⟨hCF, Rat.le_refl⟩)
        fsteps_straight; refine wp_ld hLdLn ?_; fsteps_straight
        refine wp_ld (ldF ps.pLamNeg j5a.toNat (a8 _ j5a) hmLn hjLn) ?_; fsteps_straight
        have hgln := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
        refine wp_jnz_split (fun _ => ?_) (fun hlnF => by
          fsteps_straight; refine hJr1' (regC, ()) fun hCF => ?_
          have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun _ =>
            fcmp_gt_zero_false_of_nonneg (hgln.symm ▸ hC_j.2.2.1)
              (hgln.symm ▸ hC_j.2.2.2.1) (P.hlamNeg cF) hlnF
          rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]; exact ⟨hCF, Rat.le_refl⟩)
        fsteps_straight; refine wp_ld hLdLn ?_; fsteps_straight
        refine wp_ld (ldF ps.pLamNeg j5a.toNat (a8 _ j5a) hmLn hjLn) ?_; fsteps_straight
        refine wp_call_mulHi hMulHi fun prod hprod => ?_; fsteps_straight
        refine wp_call_addHi hAddHi fun reg1 hadd1 => ?_; fsteps_straight
        exact hJr1' (reg1, ()) (primalCoordL1_neg cF ((fcmpLeaf_lt_zero_iff hbjF).mp hltB)
          hbjV (hgln.symm ▸ hC_j.2.2.2.1) hprod hadd1)
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true → f64IsFinite reg1 = true ∧
        f64ValRat reg1 + (P.rho cF / 2) * ratSq (β cF) ≤ f64ValRat xs.1)
      (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) hreg2 => ?_)
    · fsteps_straight; refine wp_ld hLdRho ?_; fsteps_straight
      refine wp_ld (ldF ps.pRho j5a.toNat (a8 _ j5a) hmRho hjRho) ?_; fsteps_straight
      have hgrh := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
      refine wp_jnz_split (fun _ => ?_) (fun hrhoF => by
        fsteps_straight; refine hJr2 (reg1, ()) fun h1F => ?_
        have hrho0 := fcmp_gt_zero_false_of_nonneg (hgrh.symm ▸ hC_j.2.2.2.2.1)
          (hgrh.symm ▸ hC_j.2.2.2.2.2.1) (P.hrho cF) hrhoF
        rw [primalCoordRho_zero_of_rho0 (v := β cF) hrho0, Rat.add_zero]; exact ⟨h1F, Rat.le_refl⟩)
      fsteps_straight; refine wp_jnz_split (fun _ => ?_) (fun hneF => by
        fsteps_straight; refine hJr2 (reg1, ()) fun h1F => ?_
        rw [primalCoordRho_zero_of_ne (rho := P.rho cF) hbjF hbjV hneF, Rat.add_zero]
        exact ⟨h1F, Rat.le_refl⟩)
      fsteps_straight; refine wp_call_mulHi hMulHi fun b2 hb2 => ?_; fsteps_straight
      refine wp_ld hLdRho ?_; fsteps_straight
      refine wp_ld (ldF ps.pRho j5a.toNat (a8 _ j5a) hmRho hjRho) ?_; fsteps_straight
      refine wp_call_mulHi hMulHi fun rb2 hrb2 => ?_; fsteps_straight
      refine wp_call_mulHi hMulHi fun halfRb2 hhalfRb2 => ?_; fsteps_straight
      refine wp_call_addHi hAddHi fun reg2 hadd2 => ?_; fsteps_straight
      exact hJr2 (reg2, ()) (primalCoordRho_pos cF hbjV (hgrh.symm ▸ hC_j.2.2.2.2.2.1)
        hb2 hrb2 hhalfRb2 hadd2)
    dsimp only [Blocks.get] at *; fsteps_straight
    let P_grp (l1' l2sq' : BitVec 64) : Prop :=
      (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1' = true →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤ f64ValRat l1') ∧
      (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sq' = true →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2sq')
    refine wp_join_same_eb (ts := [f64, f64]) (fun xs => P_grp xs.1 xs.2.1)
      (fun Jc hJc => ?_) (fun _ (l1', l2sq', ()) ⟨hl1', hl2'⟩ => ?_)
    · fsteps_straight
      refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
        (fun Je2 hJe2 => ?_) (fun _ hNotEl => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hkd1B => ?_) (fun hkd1F => by
          fsteps_straight
          exact hJe2 fun ⟨h1, _⟩ => Bool.false_ne_true (hkd1F.symm.trans (beq_iff_eq.mpr h1)))
        fsteps_straight; refine wp_jnz_split (fun _ => ?_) (fun hgwF' => by
          fsteps_straight; exact hJe2 fun ⟨_, hp⟩ =>
            Bool.false_ne_true (hgwF'.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hp)))
        fsteps_straight; refine wp_call_addHi hAddHi fun l1New hl1New => ?_; fsteps_straight
        exact hJc (l1New, l2sqHi, ())
          ⟨fun h1 hNewF => primalL1_acc_step hj5aGe hj5aP hbjV (hl1C h1) hl1New hNewF,
           fun ⟨hkd2, _⟩ => by have h1 := beq_iff_eq.mp hkd1B; rw [h1] at hkd2; cases hkd2⟩
      · dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_grp l1Hi xs.1)
          (fun Jc' hJc' => ?_)
          (fun _ (l2sq', ()) hP => by
            dsimp only [Blocks.get] at *; fsteps_straight; exact hJc (l1Hi, l2sq', ()) hP)
        fsteps_straight; refine wp_jnz_split (fun _ => ?_) (fun hkd2F => by
          fsteps_straight; exact hJc' (l2sqHi, ()) ⟨fun h => absurd h hNotEl, fun ⟨h2, _⟩ =>
            absurd h2 (fun h => Bool.false_ne_true (hkd2F.symm.trans (beq_iff_eq.mpr h)))⟩)
        fsteps_straight; refine wp_jnz_split (fun _ => ?_) (fun hgwF' => by
          fsteps_straight; exact hJc' (l2sqHi, ()) ⟨fun h => absurd h hNotEl, fun ⟨_, hp⟩ =>
            False.elim
              (Bool.false_ne_true (hgwF'.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hp)))⟩)
        fsteps_straight; refine wp_call_mulHi hMulHi fun b2 hb2 => ?_; fsteps_straight
        refine wp_call_addHi hAddHi fun l2New hl2New => ?_; fsteps_straight
        exact hJc' (l2New, ()) ⟨fun h => absurd h hNotEl, fun h2 hNewF =>
          primalL2_acc_step hj5aGe hj5aP hbjV (hl2C h2) hb2 hl2New hNewF⟩
    dsimp only [Blocks.get] at *; fsteps_straight
    obtain ⟨h1, h1Le, h1Dec⟩ := bv64_measure_sub1 hj5aLt (Nat.lt_of_le_of_lt hg1p hPpLt64)
    exact ih5a (j5a + 1#64, reg2, l1', l2sq', ()) h1Dec
      ⟨h1.symm ▸ Nat.le_succ_of_le hj5aGe, h1Le,
       fun h2F => h1.symm ▸ primalLoop5a_step hj5aGe hj5aP hregC hreg1 hreg2 h2F,
       h1.symm ▸ hl1', h1.symm ▸ hl2'⟩
  · have hj5aEq : j5a.toNat = P.g1 gF :=
      Nat.le_antisymm hj5aLe (Nat.not_lt.mp (hg1Eq ▸ decide_eq_false_iff_not.mp hjGeB))
    rw [hj5aEq] at hregC hl1C hl2C
    have ⟨hElIff, hSglIff, hBwOf⟩ := bwen_gkind_decode_cases hkdDec
    let P_blk (regAfter : BitVec 64) : Prop :=
      f64IsFinite regAfter = true → f64IsFinite reg_hi = true ∧
        ∃ s_g : Rat, 0 ≤ s_g ∧
          rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
          f64ValRat reg_hi + P.blockPen gF β s_g ≤ f64ValRat regAfter
    fsteps_straight; refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
      (fun Jb hJb => ?_) (fun _ (regAfter, ()) hBlk => ?_)
    · fsteps_straight
      refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
        (fun Je hJe => ?_) (fun _ hNotEl => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hkd1B => ?_) (fun hkd1F => by
          fsteps_straight
          exact hJe fun ⟨h1, _⟩ => Bool.false_ne_true (hkd1F.symm.trans (beq_iff_eq.mpr h1)))
        fsteps_straight; refine wp_jnz_split (fun hgwPB => ?_) (fun hgwPF => by
          fsteps_straight; exact hJe fun ⟨_, hp⟩ =>
            Bool.false_ne_true (hgwPF.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hp)))
        fsteps_straight; refine wp_call_mulHi hMulHi fun l1Sq hl1Sq => ?_; fsteps_straight
        refine wp_call_mulHi hMulHi fun gwL1Sq hgwL1Sq => ?_; fsteps_straight
        refine wp_call_mulHi hMulHi fun halfGw hhalfGw => ?_; fsteps_straight
        refine wp_call_addHi hAddHi fun regAfter haddA => ?_; fsteps_straight
        have hkd1 : kd = 1#32 := beq_iff_eq.mp hkd1B
        have hgwPos : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwPB
        exact hJb (regAfter, ()) (primalGroupBlock_elitist gF (hElIff.mp hkd1) hgwV
          hregC (hl1C ⟨hkd1, hgwPos⟩) hl1Sq hgwL1Sq hhalfGw haddA)
      · dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
          (fun Jb' hJb' => ?_)
          (fun _ (regAfter, ()) hBlk' => by
            dsimp only [Blocks.get] at *; fsteps_straight; exact hJb (regAfter, ()) hBlk')
        fsteps_straight; refine wp_jnz_split (fun hkd2B => ?_) (fun hkd2F => by
          fsteps_straight; have hNot2 : kd ≠ 2#32 := fun h =>
            Bool.false_ne_true (hkd2F.symm.trans (beq_iff_eq.mpr h))
          exact hJb' (regC, ())
            (primalGroupBlock_none gF (primalGroupBlock_none_of_not_el gF hgwV hBwOf hNotEl hNot2)
              hregC))
        fsteps_straight; refine wp_jnz_split (fun hgwPB => ?_) (fun hgwPF => by
          fsteps_straight; have hgw0 : P.gWeight gF = 0 :=
            fcmp_gt_zero_false_of_nonneg hgwF hgwV (P.hgWeight gF) hgwPF
          exact hJb' (regC, ()) (primalGroupBlock_none gF (Or.inr hgw0) hregC))
        fsteps_straight; refine wp_call_sqrtHi hSqrtHi fun sqBit hsqBit => ?_; fsteps_straight
        refine wp_call_mulHi hMulHi fun gwSq hgwSq => ?_; fsteps_straight
        refine wp_call_addHi hAddHi fun regAfter haddA => ?_; fsteps_straight
        have hkd2 : kd = 2#32 := beq_iff_eq.mp hkd2B
        have hgwPos : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwPB
        exact hJb' (regAfter, ()) (primalGroupBlock_sgl gF (hSglIff.mp hkd2) hgwV
          hregC (hl2C ⟨hkd2, hgwPos⟩) hsqBit hgwSq haddA)
    dsimp only [Blocks.get] at *; fsteps_straight
    obtain ⟨hg1, hg1Le, hgDec⟩ := bv64_measure_sub1 hgLt hEffLt64
    exact ih5 (j5a, regAfter, g + 1#64, ()) hgDec
      ⟨hg1Le, fun hAF => hg1.symm ▸ primalLoop5_step hgLt hregInv hBlk hAF⟩

public theorem PrimalUpperBase.pu_reg_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hr2Inv : f64IsFinite r2_hi = true →
      rangeSum 0 P.n (fun k => ratSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) k)) ≤
        f64ValRat r2_hi)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  unfold puRegSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hgL, _, _, _, hGpos, hGzero⟩
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  have hmProb : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ _) m3 := fperm% hm4u
  have hLdP : loadVal m3 i64 (probPtr + 8#64) = some ps.p :=
    loadVal_array64 (i := 1) (by dsimp only [List.length]; decide) hmProb
  have hLdNg : loadVal m3 i64 (probPtr + 16#64) = some ps.nGroups :=
    loadVal_array64 (i := 2) (by dsimp only [List.length]; decide) hmProb
  have hLdGp : loadVal m3 i64 (probPtr + 80#64) = some ps.pGroupPtr :=
    loadVal_array64 (i := 10) (by dsimp only [List.length]; decide) hmProb
  have hLdGk : loadVal m3 i64 (probPtr + 88#64) = some ps.pGroupKind :=
    loadVal_array64 (i := 11) (by dsimp only [List.length]; decide) hmProb
  have hLdGw : loadVal m3 i64 (probPtr + 96#64) = some ps.pGroupW :=
    loadVal_array64 (i := 12) (by dsimp only [List.length]; decide) hmProb
  clear hm4u hmProb
  fsteps_straight; refine wp_call_mulHi hMulHi fun fit_hi hfitHi => ?_; fsteps_straight
  have hFitBd : f64IsFinite fit_hi = true → (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi :=
    primalFit_finish hr2Inv hfitHi
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => by
      fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
      refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
      · fsteps_straight; have hP0 : P.ng = 0 := by rw [← hPng, beq_iff_eq.mp h0B]; rfl
        refine hJng (1#64, ()) ?_
        unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]; rfl
      · fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        have hne : ps.nGroups ≠ 0#64 := fun h =>
          Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
        have hPne : (P.ng == 0) = false :=
          beq_false_of_ne fun h => hne (BitVec.eq_of_toNat_eq (hPng.trans h))
        refine hJng (ps.nGroups, ()) ?_
        unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; exact hPng)
    (fun _ (ng, ()) hngEq => ?_)
  dsimp only [Blocks.get] at hngEq ⊢; fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64, i64])
    (fun (_, reg_hi, g, ()) => g.toNat ≤ P.effNg ∧
      (f64IsFinite reg_hi = true →
        ∃ sβ : Fin P.effNg → Rat,
          (∀ k : Fin P.effNg, k.val < g.toNat →
            0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
          finSum (fun k : Fin P.effNg =>
            if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤ f64ValRat reg_hi))
    (fun (_, _, g, ()) => P.effNg - g.toNat)
    (fun J5 hJ5 => by
      fsteps_straight; refine hJ5 (j3, 0#64, 0#64, ())
        ⟨Nat.zero_le _, fun _ => ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩⟩
      change finSum (fun k : Fin P.effNg =>
        if k.val < 0 then P.blockPen k β 0 else 0) ≤ f64ValRat 0#64
      rw [f64ValRat_zero, finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
      exact Rat.le_refl)
    (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
  rcases hinv5 with ⟨hgLe, hregInv⟩
  fsteps_straight; refine wp_jnz_split (fun hgLtB => ?_) (fun hgGeB => ?_)
  · have hgLt : g.toNat < P.effNg := hngEq ▸ decide_eq_true_iff.mp hgLtB
    let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
    have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne =>
      Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq (hPng.trans h))
    have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by rw [← hPng, h0]; rfl
    have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
      have h := hgLt; unfold UnifiedProb.effNg at h
      have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt (hngPosIff hne))
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at h; exact h
    have hg0ValOf0 : ps.nGroups = 0#64 → gF.val = 0 := fun h0 => by
      have h := gF.isLt; unfold UnifiedProb.effNg at h
      simp only [hng0Iff h0, beq_self_eq_true, ↓reduceIte] at h
      exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
    have hg1Nat : (g + 1#64).toNat = g.toNat + 1 :=
      bv64_add1_toNat g (Nat.lt_of_le_of_lt hgLt hEffLt64)
    fsteps_straight; refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
      (fun Jg0 hJg0 => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
        · fsteps_straight; have h0 : ps.nGroups = 0#64 := beq_iff_eq.mp h0B
          have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hg0ValOf0 h0])
          refine hJg0 (0#64, ()) ?_; unfold UnifiedProb.g0; rw [hEq0, (hGzero (hng0Iff h0)).1]; rfl
        · fsteps_straight
          have hne : ps.nGroups ≠ 0#64 := fun h =>
            Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
          have hPngPos := hngPosIff hne
          have hgpI : g.toNat < pb.gPtrWs.length :=
            (hgL hPngPos).1.symm ▸ Nat.lt_succ_of_lt (hEffLt hne)
          refine wp_ld hLdGp ?_; fsteps_straight
          refine wp_pu_ld_gPtr g hm4 hne rfl hgpI ?_; fsteps_straight
          refine hJg0 _ ?_
          rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgpI rfl]
          exact (hGpos hPngPos).1 gF.castSucc)
      (fun _ (g0, ()) hg0Eq => ?_)
    dsimp only [Blocks.get] at hg0Eq ⊢; fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
      (fun Jg1 hJg1 => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
        · fsteps_straight; have h0 : ps.nGroups = 0#64 := beq_iff_eq.mp h0B
          refine wp_ld hLdP ?_; fsteps_straight
          have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
            apply Fin.ext; unfold UnifiedProb.effNg
            simp only [Fin.val_succ, hg0ValOf0 h0, hng0Iff h0, beq_self_eq_true, ↓reduceIte]
          refine hJg1 (ps.p, ()) ?_
          unfold UnifiedProb.g1; rw [hEqS, (hGzero (hng0Iff h0)).2.1, hPp]
        · fsteps_straight
          have hne : ps.nGroups ≠ 0#64 := fun h =>
            Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
          have hPngPos := hngPosIff hne
          have hgp1 : (g + 1#64).toNat < pb.gPtrWs.length :=
            hg1Nat.symm ▸ (hgL hPngPos).1.symm ▸ Nat.succ_lt_succ (hEffLt hne)
          refine wp_ld hLdGp ?_; fsteps_straight
          refine wp_pu_ld_gPtr (g + 1#64) hm4 hne rfl hgp1 ?_; fsteps_straight
          refine hJg1 _ ?_
          rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgp1 hg1Nat]
          exact (hGpos hPngPos).1 gF.succ)
      (fun _ (g1, ()) hg1Eq => ?_)
    dsimp only [Blocks.get] at hg1Eq ⊢; fsteps_straight
    refine wp_join_same_eb (ts := [i32]) (fun xs => decodeBlockKind xs.1.toNat = some (P.gKind gF))
      (fun Jkd hJkd => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
        · fsteps_straight; refine hJkd (0#32, ()) ?_
          rw [((hGzero (hng0Iff (beq_iff_eq.mp h0B))).2.2 gF).1]; rfl
        · fsteps_straight
          have hne : ps.nGroups ≠ 0#64 := fun h =>
            Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
          have hPngPos := hngPosIff hne
          have hgkI : g.toNat < pb.gKindWs.length := (hgL hPngPos).2.1.symm ▸ hEffLt hne
          refine wp_ld hLdGk ?_; fsteps_straight
          refine wp_pu_ld_gKind g hm4 hne rfl hgkI ?_; fsteps_straight
          refine hJkd _ ?_
          rw [getElem_eq_getD pb.gKindWs 0#32 hgkI rfl]; exact ((hGpos hPngPos).2 gF).1)
      (fun _ (kd, ()) hkdDec => ?_)
    dsimp only [Blocks.get] at hkdDec ⊢; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
      (fun Jgw hJgw => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
        · fsteps_straight; refine hJgw (0#64, ()) ⟨f64IsFinite_zero, ?_⟩
          change f64ValRat 0#64 = P.gWeight gF
          rw [f64ValRat_zero, ((hGzero (hng0Iff (beq_iff_eq.mp h0B))).2.2 gF).2]
        · fsteps_straight
          have hne : ps.nGroups ≠ 0#64 := fun h =>
            Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
          have hPngPos := hngPosIff hne
          have hgwI : g.toNat < pb.gWws.length := (hgL hPngPos).2.2.symm ▸ hEffLt hne
          refine wp_ld hLdGw ?_; fsteps_straight
          refine wp_pu_ld_gW g hm4 hne rfl hgwI ?_; fsteps_straight
          refine hJgw _ ?_
          rw [getElem_eq_getD pb.gWws 0#64 hgwI rfl]
          exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩)
      (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
    dsimp only [Blocks.get] at hgwF hgwV ⊢
    fsplit_wp (pu_grp_inner_wp hAddHi hMulHi hSqrtHi hVal0 hbetaL hBetaFin hm4
      hgLt hg0Eq hg1Eq hkdDec hgwF hgwV hregInv ih5)
  · fsteps_straight
    refine wp_call_addHi hAddHi fun pHi hpHi => ?_; fsteps_straight
    fguard => hFinT hFinF
    · fsteps_straight
      refine wp_pu_st_out_phi hm4 rfl fun m' hm' => ?_; fsteps_straight
      have hpHiF : f64IsFinite pHi = true := (f64IsFinite_iff_expMask pHi).mpr hFinT
      have hgEq : g.toNat = P.effNg :=
        Nat.le_antisymm hgLe (Nat.not_lt.mp (hngEq ▸ decide_eq_false_iff_not.mp hgGeB))
      rw [hgEq] at hregInv
      exact hRetTrue rWs3 aWs3 pHi m' hrL3 haL3 hm'
        ⟨hpHiF, hBetaFin, hBoxFeas, primalFinal_obj hFitBd hregInv hpHi hpHiF⟩
    · fsteps_straight
      refine wp_pu_st_out_err hm4 rfl fun m1 hm1 => ?_; fsteps_straight
      refine wp_pu_st_out_phi hm1 rfl fun m2 hm2 => ?_; fsteps_straight
      exact hRetFalse rWs3 aWs3 3#64 m2 hrL3 haL3 hm2


end LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
