/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Spec.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp

/-!
# FrameCalc V2.10 Core WP Proofs for Phase 3d 2D CAD Certifier
  (`BRep/Query/Proofs/Cad2DCertCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proofs for the `10` core dyadic
interval helper functions (`1`–`8c`, out of `22` total) of `BRep/Query/Src/Cad2DCert.lean`:
1. `bq_cad2d_div_floor_2s_wp`
2. `bq_cad2d_div_ceil_2s_wp`
3. `bq_cad2d_pow_nonneg_lo_wp`
4. `bq_cad2d_pow_nonneg_hi_wp`
5. `bq_cad2d_pow_lo_wp`
6. `bq_cad2d_pow_hi_wp`
7. `bq_cad2d_iv_mul_lo_wp`
8. `bq_cad2d_iv_mul_hi_wp`
9. `bq_cad2d_acc_lo_step_wp`
10. `bq_cad2d_acc_hi_step_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (bv64_and1_eq_zero_iff bv64_ofNat_eq_ofInt_qc
  bv_ofNat_toNat_lt ite_false_c2 ite_true_c2 slt_false_toInt)
open LeanQbe.T.Examples.BRep.Query.Proofs (mul_bound_prod)

namespace Cad2DCertKit

open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.BRep.Query.Ref LeanQbe.T.Examples.BRep.Query.Spec
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit
open scoped LeanQbe.T.FC

public theorem barArr_at_bv_ce {p : BitVec 64} {bs : List Cad2DBarrierModel} {m : Mem 64}
    (hArr : Cad2DBarrierArrayAt p bs m) (k : BitVec 64) (hk : k.toNat < bs.length) :
    Cad2DBarrierAt (p + k * (32 : BitVec 64)) (bs[k.toNat]'hk) m := by
  rw [bv64_mul32_bz]; exact hArr.2 k.toNat hk
public theorem bv64_add1_toNat_c2 {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]
public theorem bv64_mul64_cf (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul_ofInt_c2 (a b : BitVec 64) :
    a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := a), ← BitVec.ofInt_toInt (x := b)]
  exact (BitVec.ofInt_mul (n := 64) (x := a.toInt) (y := b.toInt)).symm
public theorem bv64_neg_ofInt_c2 (v : Int) :
    -(BitVec.ofInt 64 v) = BitVec.ofInt 64 (-v) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_neg, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega
public theorem bv64_ofInt_toInt_c2 {v : Int} (hv : cad2dInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold cad2dInI64Range at hv; omega
public theorem bv64_pack_hi_cf (n s : Nat) (hn : n < 2 ^ 32) (hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) >>> 32#64).toNat = s := by
  have hShift : (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) >>> 32#64) =
      (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32) := rfl
  rw [hShift]
  have h1 : (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32) =
      BitVec.ofNat 64 s := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat]
    by_cases hk : k < 32
    · have hnt : n.testBit (32 + k) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub : 32 + k - 32 = k := by omega
      simp [show 32 + k < 64 by omega, show 32 ≤ 32 + k by omega, hsub, hnt,
        show k < 64 by omega]
    · have hst : s.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
      by_cases hk64 : 32 + k < 64
      · have hsub : 32 + k - 32 = k := by omega
        have hnt : n.testBit (32 + k) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hk64, hsub, hst, hnt]
      · simp [hk64, hst]
  rw [h1, bv_ofNat_toNat_lt (by omega)]
public theorem bv64_pack_lo_cf (n s : Nat) (hn : n < 2 ^ 32) (_hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) &&&
      0xFFFFFFFF#64).toNat = n := by
  have h1 : (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) &&&
      0xFFFFFFFF#64) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    have hMask : (0xFFFFFFFF#64 : BitVec 64).getLsbD k = decide (k < 32) := by
      have hEq : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      rw [hEq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 32
      · simp [hk, show k < 64 by omega]
      · simp [hk]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hMask]
    by_cases hk : k < 32
    · simp [hk, show k < 64 by omega]
    · have hnt : n.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hk, hnt]
  rw [h1, bv_ofNat_toNat_lt (by omega)]
public theorem bv64_sle_false_c2 {a b : BitVec 64} (h : a.sle b = false) :
    b.toInt < a.toInt := by
  have hle := BitVec.sle_iff_toInt_le (x := a) (y := b)
  rw [h] at hle
  have hnot : ¬ (a.toInt ≤ b.toInt) := fun hc => by cases hle.mpr hc
  omega
public theorem bv64_sle_true_c2 {a b : BitVec 64} (h : a.sle b = true) :
    a.toInt ≤ b.toInt :=
  BitVec.sle_iff_toInt_le.mp h
public theorem cad2dInI64Range_of_bounds {v : Int}
    (hlo : -9223372036854775808 ≤ v) (hhi : v < 9223372036854775808) :
    cad2dInI64Range v := by
  unfold cad2dInI64Range
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  rw [h63]; exact ⟨hlo, hhi⟩
public theorem termArr_slice_ce {p : BitVec 64} {pool : List Cad2DTermModel} {m : Mem 64}
    (hArr : Cad2DTermArrayAt p pool m) {off len : Nat}
    (hOff : off ≤ pool.length) (hLen : len ≤ pool.length - off) :
    Cad2DTermArrayAt (p + BitVec.ofNat 64 off * (32 : BitVec 64))
      (cad2dSliceTerms pool off len) m ∧
    (cad2dSliceTerms pool off len).length = len := by
  have hSlen : (cad2dSliceTerms pool off len).length = len := by
    unfold cad2dSliceTerms; rw [List.length_take, List.length_drop]; omega
  refine ⟨⟨by have := hArr.1; omega, fun i hi => ?_⟩, hSlen⟩
  have hIdx : off + i < pool.length := by omega
  have hGet : (cad2dSliceTerms pool off len)[i]'hi = pool[off + i]'hIdx := by
    simp only [cad2dSliceTerms, List.getElem_take, List.getElem_drop]
  rw [hGet]
  have hAddr : p + BitVec.ofNat 64 off * (32 : BitVec 64) + BitVec.ofNat 64 (32 * i) =
      p + BitVec.ofNat 64 (32 * (off + i)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hP := hArr.1
    rw [BitVec.toNat_add, BitVec.toNat_mul,
      bv_ofNat_toNat_lt (by omega), show (32 : BitVec 64).toNat = 32 from rfl,
      bv_ofNat_toNat_lt (by omega), bv_ofNat_toNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hAddr]; exact hArr.2 (off + i) hIdx
public theorem bv64_ofInt_eq_iff_ce {a b : Int}
    (ha : cad2dInI64Range a) (hb : cad2dInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rwa [bv64_ofInt_toInt_c2 ha, bv64_ofInt_toInt_c2 hb] at hi
  · intro h; subst h; rfl
public theorem evalRaw_in_i64_cf (terms : List Cad2DTermModel) (s : Nat)
    (xLo xHi yLo yHi : Int) :
    cad2dInI64Range (cad2dEvalBivIvRaw terms s xLo xHi yLo yHi) := by
  rcases evalBivIvRaw_cases terms s xLo xHi yLo yHi with h | h | h <;> rw [h] <;>
    exact cad2dInI64Range_of_bounds (by decide) (by decide)

end Cad2DCertKit

open LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertKit (bv64_add1_toNat_c2 bv64_mul_ofInt_c2
  bv64_neg_ofInt_c2 bv64_ofInt_toInt_c2 bv64_sle_false_c2 bv64_sle_true_c2
  cad2dInI64Range_of_bounds)

/-! ## 1. Private BitVec & Bounds Helpers -/

private theorem nat_in_i64_c2 {n : Nat} (hn : n < 9223372036854775808) :
    cad2dInI64Range (n : Int) :=
  cad2dInI64Range_of_bounds (Int.le_trans (by decide) (Int.natCast_nonneg n))
    (Int.ofNat_lt.mpr hn)

private theorem neg_nat_in_i64_c2 {n : Nat} (hn : n ≤ 9223372036854775808) :
    cad2dInI64Range (-(n : Int)) := by
  have hle : (n : Int) ≤ (9223372036854775808 : Nat) := Int.ofNat_le.mpr hn
  have hnn : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  exact cad2dInI64Range_of_bounds (by omega) (by omega)

private theorem bv64_neg_toInt_c2 {x : BitVec 64} (hx : -2 ^ 63 < x.toInt) :
    (-x).toInt = -x.toInt := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := x), bv64_neg_ofInt_c2]
  have hlt : x.toInt < 2 ^ 63 := BitVec.toInt_lt
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  have hn63 : (-2 ^ 63 : Int) = -9223372036854775808 := by decide
  rw [hn63] at hx; rw [h63] at hlt
  exact bv64_ofInt_toInt_c2 (cad2dInI64Range_of_bounds (v := -x.toInt) (by omega) (by omega))

private theorem bv64_mul_toInt_c2 {a b : BitVec 64}
    (hb : -cad2dMaxProd ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ cad2dMaxProd) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [bv64_mul_ofInt_c2]
  exact bv64_ofInt_toInt_c2 (by unfold cad2dInI64Range cad2dMaxProd at *; omega)

private theorem bv64_toNat_of_nonneg_c2 {x : BitVec 64} (hx : 0 ≤ x.toInt) :
    x.toNat = x.toInt.toNat := by
  have h1 := BitVec.toInt_eq_toNat_cond x
  have hlt := x.isLt
  split at h1 <;> omega

private theorem bv64_neg_toNat_of_neg_c2 {x : BitVec 64} (hx : x.toInt < 0)
    (hmin : -2 ^ 63 < x.toInt) :
    (-x).toNat = (-x.toInt).toNat := by
  have h0 : 0 ≤ (-x).toInt := by rw [bv64_neg_toInt_c2 hmin]; omega
  rw [bv64_toNat_of_nonneg_c2 h0, bv64_neg_toInt_c2 hmin]

private theorem bv64_shl1_toNat_c2 {s : BitVec 64} (hs : s.toNat ≤ 16) :
    ((1 : BitVec 64) <<< (s.toNat % 64)).toNat = 2 ^ s.toNat := by
  rw [Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft]
  have hpow : 2 ^ s.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
  have h16 : (2 ^ 16 : Nat) = 65536 := by decide
  rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_shl1_eq_ofInt_c2 {s : BitVec 64} (hs : s.toNat ≤ 16) :
    ((1 : BitVec 64) <<< (s.toNat % 64)) = BitVec.ofInt 64 ((2 ^ s.toNat : Nat) : Int) := by
  rw [← bv64_ofNat_eq_ofInt_qc]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_shl1_toNat_c2 hs, bv_ofNat_toNat_lt]
  have hpow : 2 ^ s.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
  have h16 : (2 ^ 16 : Nat) = 65536 := by decide
  omega

private theorem bv64_ushr_toNat_c2 {u s : BitVec 64} (hs : s.toNat < 64) :
    (u >>> (s.toNat % 64)).toNat = u.toNat / 2 ^ s.toNat := by
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem cad2dDivFloor2s_in_i64 (p : Int) (s : Nat) :
    cad2dInI64Range (cad2dDivFloor2s p s) := by
  unfold cad2dDivFloor2s
  by_cases hG : (s > cad2dMaxShift || p < -cad2dMaxProd || p > cad2dMaxProd) = true
  · rw [ite_true_c2 hG]; unfold cad2dIvErr; exact cad2dInI64Range_of_bounds (by omega) (by omega)
  · rw [ite_false_c2 hG]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hG
    have hs : s ≤ cad2dMaxShift := by omega
    have hpLo : -cad2dMaxProd ≤ p := by omega
    have hpHi : p ≤ cad2dMaxProd := by omega
    unfold cad2dMaxProd at hpLo hpHi
    unfold cad2dMaxShift at hs
    split
    · exact cad2dInI64Range_of_bounds (by omega) (by omega)
    · split
      · have h1 : p.toNat / 2 ^ s ≤ p.toNat := Nat.div_le_self _ _
        exact nat_in_i64_c2 (by omega)
      · have h1 : ((-p).toNat + (2 ^ s - 1)) / 2 ^ s ≤ (-p).toNat + (2 ^ s - 1) :=
          Nat.div_le_self _ _
        have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
        have h16 : (2 ^ 16 : Nat) = 65536 := by decide
        exact neg_nat_in_i64_c2 (by omega)

private theorem cad2dDivCeil2s_in_i64 (p : Int) (s : Nat) :
    cad2dInI64Range (cad2dDivCeil2s p s) := by
  unfold cad2dDivCeil2s
  by_cases hG : (s > cad2dMaxShift || p < -cad2dMaxProd || p > cad2dMaxProd) = true
  · rw [ite_true_c2 hG]; unfold cad2dIvErr; exact cad2dInI64Range_of_bounds (by omega) (by omega)
  · rw [ite_false_c2 hG]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hG
    have hs : s ≤ cad2dMaxShift := by omega
    have hpLo : -cad2dMaxProd ≤ p := by omega
    have hpHi : p ≤ cad2dMaxProd := by omega
    unfold cad2dMaxProd at hpLo hpHi
    unfold cad2dMaxShift at hs
    split
    · exact cad2dInI64Range_of_bounds (by omega) (by omega)
    · split
      · have h1 : (p.toNat + (2 ^ s - 1)) / 2 ^ s ≤ p.toNat + (2 ^ s - 1) :=
          Nat.div_le_self _ _
        have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
        have h16 : (2 ^ 16 : Nat) = 65536 := by decide
        exact nat_in_i64_c2 (by omega)
      · have h1 : (-p).toNat / 2 ^ s ≤ (-p).toNat := Nat.div_le_self _ _
        exact neg_nat_in_i64_c2 (by omega)

private theorem cad2dPowNonnegLoLoop_in_i64 (a : Int) (s : Nat) :
    ∀ (k : Nat) (acc : Int), cad2dInI64Range acc →
      cad2dInI64Range (cad2dPowNonnegLoLoop a s k acc)
  | 0, _, h => h
  | k + 1, acc, _ => by
    simp only [cad2dPowNonnegLoLoop]
    split
    · unfold cad2dInI64Range cad2dIvErr; omega
    · rename_i hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
      apply cad2dPowNonnegLoLoop_in_i64 a s k
      unfold cad2dInI64Range cad2dMaxIv at *; omega

private theorem cad2dPowNonnegHiLoop_in_i64 (a : Int) (s : Nat) :
    ∀ (k : Nat) (acc : Int), cad2dInI64Range acc →
      cad2dInI64Range (cad2dPowNonnegHiLoop a s k acc)
  | 0, _, h => h
  | k + 1, acc, _ => by
    simp only [cad2dPowNonnegHiLoop]
    split
    · unfold cad2dInI64Range cad2dIvErr; omega
    · rename_i hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
      apply cad2dPowNonnegHiLoop_in_i64 a s k
      unfold cad2dInI64Range cad2dMaxIv at *; omega

private theorem cad2dPowNonnegLo_in_i64 (a : Int) (e s : Nat) :
    cad2dInI64Range (cad2dPowNonnegLo a e s) := by
  unfold cad2dPowNonnegLo
  by_cases hG : (a < 0 || a > cad2dMaxIv || e > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_c2 hG]; unfold cad2dInI64Range cad2dIvErr; omega
  · rw [ite_false_c2 hG]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hG
    have hs : s ≤ cad2dMaxShift := by omega
    unfold cad2dMaxShift at hs
    apply cad2dPowNonnegLoLoop_in_i64
    have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
    have h16 : (2 ^ 16 : Nat) = 65536 := by decide
    exact nat_in_i64_c2 (by omega)

private theorem cad2dPowNonnegHi_in_i64 (a : Int) (e s : Nat) :
    cad2dInI64Range (cad2dPowNonnegHi a e s) := by
  unfold cad2dPowNonnegHi
  by_cases hG : (a < 0 || a > cad2dMaxIv || e > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_c2 hG]; unfold cad2dInI64Range cad2dIvErr; omega
  · rw [ite_false_c2 hG]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hG
    have hs : s ≤ cad2dMaxShift := by omega
    unfold cad2dMaxShift at hs
    apply cad2dPowNonnegHiLoop_in_i64
    have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
    have h16 : (2 ^ 16 : Nat) = 65536 := by decide
    exact nat_in_i64_c2 (by omega)

/-! ## 2. `bq_cad2d_div_floor_2s_wp` (`1`) & `bq_cad2d_div_ceil_2s_wp` (`2`) -/

public theorem bq_cad2d_div_floor_2s_wp (Γ : Env) :
    ∀ xs m Q X, bqCad2dDivFloor2sSpec xs m Q X →
      Func.wp Γ bq_cad2d_div_floor_2s.body xs m Q X := by
  dsimp [bq_cad2d_div_floor_2s]
  rintro ⟨pBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dDivFloor2sSpec] at hQ
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hNegP : (-(1152921504606846976 : BitVec 64)).toInt = -cad2dMaxProd := by decide
  have hPosP : (1152921504606846976 : BitVec 64).toInt = cad2dMaxProd := by decide
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  unfold Func.wp bq_cad2d_div_floor_2s_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hG : (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivFloor2s at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : pBv.toInt < -cad2dMaxProd := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegP] at h
        have hG : (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivFloor2s at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : pBv.toInt > cad2dMaxProd := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosP] at h
        have hG : (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivFloor2s at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hS0 : shiftBv.toNat = 0 := by rw [(by assumption : shiftBv = 0#64)]; rfl
        have hSlt : shiftBv.toNat ≤ cad2dMaxShift := by omega
        have hPlo : -cad2dMaxProd ≤ pBv.toInt := by
          have h := slt_false_toInt (a := pBv) (b := -(1152921504606846976 : BitVec 64))
            (by assumption)
          rw [hNegP] at h; omega
        have hPhi : pBv.toInt ≤ cad2dMaxProd := by
          have h := slt_false_toInt (a := (1152921504606846976 : BitVec 64)) (b := pBv)
            (by assumption)
          rw [hPosP] at h; omega
        have hG : ¬ (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivFloor2s at hQ; rw [ite_false_c2 hG, hS0] at hQ
        have hbeq : ((0 : Nat) == 0) = true := rfl
        rw [ite_true_c2 hbeq, BitVec.ofInt_toInt] at hQ; exact hQ
    · ftactic =>
        have hSlt : shiftBv.toNat ≤ cad2dMaxShift := by omega
        have hSnz : shiftBv.toNat ≠ 0 := fun h0 =>
          (by assumption : shiftBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change shiftBv.toNat = 0; exact h0))
        have hPlo : -cad2dMaxProd ≤ pBv.toInt := by
          have h := slt_false_toInt (a := pBv) (b := -(1152921504606846976 : BitVec 64))
            (by assumption)
          rw [hNegP] at h; omega
        have hPhi : pBv.toInt ≤ cad2dMaxProd := by
          have h := slt_false_toInt (a := (1152921504606846976 : BitVec 64)) (b := pBv)
            (by assumption)
          rw [hPosP] at h; omega
        have hPnn : 0 ≤ pBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := pBv) (by assumption)
          rw [h0I] at h; omega
        have hG : ¬ (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbeq : ¬ ((shiftBv.toNat == 0) = true) := by simp [hSnz]
        have hEq : pBv >>> (shiftBv.toNat % 64) =
          BitVec.ofInt 64 (cad2dDivFloor2s pBv.toInt shiftBv.toNat) := by
          unfold cad2dDivFloor2s
          rw [ite_false_c2 hG, ite_false_c2 hbeq, ite_true_c2 hPnn, ← bv64_ofNat_eq_ofInt_qc]
          apply BitVec.eq_of_toNat_eq
          rw [bv64_ushr_toNat_c2 (by unfold cad2dMaxShift at hSlt; omega),
            bv64_toNat_of_nonneg_c2 hPnn, bv_ofNat_toNat_lt]
          have h1 : pBv.toInt.toNat / 2 ^ shiftBv.toNat ≤ pBv.toInt.toNat := Nat.div_le_self _ _
          unfold cad2dMaxProd at hPhi; omega
        rw [hEq]; exact hQ
    · ftactic =>
        have hSlt : shiftBv.toNat ≤ cad2dMaxShift := by omega
        have hSnz : shiftBv.toNat ≠ 0 := fun h0 =>
          (by assumption : shiftBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change shiftBv.toNat = 0; exact h0))
        have hPlo : -cad2dMaxProd ≤ pBv.toInt := by
          have h := slt_false_toInt (a := pBv) (b := -(1152921504606846976 : BitVec 64))
            (by assumption)
          rw [hNegP] at h; omega
        have hPhi : pBv.toInt ≤ cad2dMaxProd := by
          have h := slt_false_toInt (a := (1152921504606846976 : BitVec 64)) (b := pBv)
            (by assumption)
          rw [hPosP] at h; omega
        have hPneg : pBv.toInt < 0 := by
          have h := bv64_sle_false_c2 (a := 0) (b := pBv) (by assumption)
          rw [h0I] at h; omega
        have hG : ¬ (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbeq : ¬ ((shiftBv.toNat == 0) = true) := by simp [hSnz]
        have hNotNn : ¬ (0 ≤ pBv.toInt) := by omega
        have hEq : -((-pBv + (((1 : BitVec 64) <<< (shiftBv.toNat % 64)) - 1)) >>>
            (shiftBv.toNat % 64)) =
            BitVec.ofInt 64 (cad2dDivFloor2s pBv.toInt shiftBv.toNat) := by
          unfold cad2dDivFloor2s
          rw [ite_false_c2 hG, ite_false_c2 hbeq, ite_false_c2 hNotNn, ← bv64_neg_ofInt_c2,
            ← bv64_ofNat_eq_ofInt_qc]
          congr 1; apply BitVec.eq_of_toNat_eq
          have hpowPos : 0 < 2 ^ shiftBv.toNat := Nat.pow_pos (by decide)
          have hpowLe : 2 ^ shiftBv.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hSlt
          have h16 : (2 ^ 16 : Nat) = 65536 := by decide
          have hMask : (((1 : BitVec 64) <<< (shiftBv.toNat % 64)) - 1).toNat =
            2 ^ shiftBv.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                (by rw [bv64_shl1_toNat_c2 hSlt]; change 1 ≤ _; omega)),
              bv64_shl1_toNat_c2 hSlt]; rfl
          have hMin : -2 ^ 63 < pBv.toInt := by unfold cad2dMaxProd at hPlo; omega
          have hMag := bv64_neg_toNat_of_neg_c2 hPneg hMin
          have hSum : (-pBv + (((1 : BitVec 64) <<< (shiftBv.toNat % 64)) - 1)).toNat =
              (-pBv.toInt).toNat + (2 ^ shiftBv.toNat - 1) := by
            rw [BitVec.toNat_add, hMag, hMask, Nat.mod_eq_of_lt]
            unfold cad2dMaxProd at hPlo; omega
          rw [bv64_ushr_toNat_c2 (by unfold cad2dMaxShift at hSlt; omega), hSum,
            bv_ofNat_toNat_lt]
          have h1 : ((-pBv.toInt).toNat + (2 ^ shiftBv.toNat - 1)) / 2 ^ shiftBv.toNat ≤
              (-pBv.toInt).toNat + (2 ^ shiftBv.toNat - 1) := Nat.div_le_self _ _
          unfold cad2dMaxProd at hPlo; omega
        rw [hEq]; exact hQ

public theorem bq_cad2d_div_ceil_2s_wp (Γ : Env) :
    ∀ xs m Q X, bqCad2dDivCeil2sSpec xs m Q X →
      Func.wp Γ bq_cad2d_div_ceil_2s.body xs m Q X := by
  dsimp [bq_cad2d_div_ceil_2s]
  rintro ⟨pBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dDivCeil2sSpec] at hQ
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hNegP : (-(1152921504606846976 : BitVec 64)).toInt = -cad2dMaxProd := by decide
  have hPosP : (1152921504606846976 : BitVec 64).toInt = cad2dMaxProd := by decide
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  unfold Func.wp bq_cad2d_div_ceil_2s_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hG : (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivCeil2s at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : pBv.toInt < -cad2dMaxProd := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegP] at h
        have hG : (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivCeil2s at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : pBv.toInt > cad2dMaxProd := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosP] at h
        have hG : (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivCeil2s at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hS0 : shiftBv.toNat = 0 := by rw [(by assumption : shiftBv = 0#64)]; rfl
        have hPlo : -cad2dMaxProd ≤ pBv.toInt := by
          have h := slt_false_toInt (a := pBv) (b := -(1152921504606846976 : BitVec 64))
            (by assumption)
          rw [hNegP] at h; omega
        have hPhi : pBv.toInt ≤ cad2dMaxProd := by
          have h := slt_false_toInt (a := (1152921504606846976 : BitVec 64)) (b := pBv)
            (by assumption)
          rw [hPosP] at h; omega
        have hG : ¬ (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dDivCeil2s at hQ; rw [ite_false_c2 hG, hS0] at hQ
        have hbeq : ((0 : Nat) == 0) = true := rfl
        rw [ite_true_c2 hbeq, BitVec.ofInt_toInt] at hQ; exact hQ
    · ftactic =>
        have hSlt : shiftBv.toNat ≤ cad2dMaxShift := by omega
        have hSnz : shiftBv.toNat ≠ 0 := fun h0 =>
          (by assumption : shiftBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change shiftBv.toNat = 0; exact h0))
        have hPlo : -cad2dMaxProd ≤ pBv.toInt := by
          have h := slt_false_toInt (a := pBv) (b := -(1152921504606846976 : BitVec 64))
            (by assumption)
          rw [hNegP] at h; omega
        have hPhi : pBv.toInt ≤ cad2dMaxProd := by
          have h := slt_false_toInt (a := (1152921504606846976 : BitVec 64)) (b := pBv)
            (by assumption)
          rw [hPosP] at h; omega
        have hPnn : 0 ≤ pBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := pBv) (by assumption)
          rw [h0I] at h; omega
        have hG : ¬ (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbeq : ¬ ((shiftBv.toNat == 0) = true) := by simp [hSnz]
        have hEq : (pBv + (((1 : BitVec 64) <<< (shiftBv.toNat % 64)) - 1)) >>>
            (shiftBv.toNat % 64) =
            BitVec.ofInt 64 (cad2dDivCeil2s pBv.toInt shiftBv.toNat) := by
          unfold cad2dDivCeil2s
          rw [ite_false_c2 hG, ite_false_c2 hbeq, ite_true_c2 hPnn, ← bv64_ofNat_eq_ofInt_qc]
          apply BitVec.eq_of_toNat_eq
          have hpowPos : 0 < 2 ^ shiftBv.toNat := Nat.pow_pos (by decide)
          have hpowLe : 2 ^ shiftBv.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hSlt
          have h16 : (2 ^ 16 : Nat) = 65536 := by decide
          have hMask : (((1 : BitVec 64) <<< (shiftBv.toNat % 64)) - 1).toNat =
            2 ^ shiftBv.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                (by rw [bv64_shl1_toNat_c2 hSlt]; change 1 ≤ _; omega)),
              bv64_shl1_toNat_c2 hSlt]; rfl
          have hSum : (pBv + (((1 : BitVec 64) <<< (shiftBv.toNat % 64)) - 1)).toNat =
              pBv.toInt.toNat + (2 ^ shiftBv.toNat - 1) := by
            rw [BitVec.toNat_add, bv64_toNat_of_nonneg_c2 hPnn, hMask, Nat.mod_eq_of_lt]
            unfold cad2dMaxProd at hPhi; omega
          rw [bv64_ushr_toNat_c2 (by unfold cad2dMaxShift at hSlt; omega), hSum,
            bv_ofNat_toNat_lt]
          have h1 : (pBv.toInt.toNat + (2 ^ shiftBv.toNat - 1)) / 2 ^ shiftBv.toNat ≤
              pBv.toInt.toNat + (2 ^ shiftBv.toNat - 1) := Nat.div_le_self _ _
          unfold cad2dMaxProd at hPhi; omega
        rw [hEq]; exact hQ
    · ftactic =>
        have hSlt : shiftBv.toNat ≤ cad2dMaxShift := by omega
        have hSnz : shiftBv.toNat ≠ 0 := fun h0 =>
          (by assumption : shiftBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change shiftBv.toNat = 0; exact h0))
        have hPlo : -cad2dMaxProd ≤ pBv.toInt := by
          have h := slt_false_toInt (a := pBv) (b := -(1152921504606846976 : BitVec 64))
            (by assumption)
          rw [hNegP] at h; omega
        have hPhi : pBv.toInt ≤ cad2dMaxProd := by
          have h := slt_false_toInt (a := (1152921504606846976 : BitVec 64)) (b := pBv)
            (by assumption)
          rw [hPosP] at h; omega
        have hPneg : pBv.toInt < 0 := by
          have h := bv64_sle_false_c2 (a := 0) (b := pBv) (by assumption)
          rw [h0I] at h; omega
        have hG : ¬ (shiftBv.toNat > cad2dMaxShift || pBv.toInt < -cad2dMaxProd ||
            pBv.toInt > cad2dMaxProd) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbeq : ¬ ((shiftBv.toNat == 0) = true) := by simp [hSnz]
        have hNotNn : ¬ (0 ≤ pBv.toInt) := by omega
        have hEq : -((-pBv) >>> (shiftBv.toNat % 64)) =
            BitVec.ofInt 64 (cad2dDivCeil2s pBv.toInt shiftBv.toNat) := by
          unfold cad2dDivCeil2s
          rw [ite_false_c2 hG, ite_false_c2 hbeq, ite_false_c2 hNotNn, ← bv64_neg_ofInt_c2,
            ← bv64_ofNat_eq_ofInt_qc]
          congr 1; apply BitVec.eq_of_toNat_eq
          have hMin : -2 ^ 63 < pBv.toInt := by unfold cad2dMaxProd at hPlo; omega
          rw [bv64_ushr_toNat_c2 (by unfold cad2dMaxShift at hSlt; omega),
            bv64_neg_toNat_of_neg_c2 hPneg hMin, bv_ofNat_toNat_lt]
          have h1 : (-pBv.toInt).toNat / 2 ^ shiftBv.toNat ≤ (-pBv.toInt).toNat :=
            Nat.div_le_self _ _
          unfold cad2dMaxProd at hPlo; omega
        rw [hEq]; exact hQ

#assert_std3 bq_cad2d_div_floor_2s_wp
#assert_std3 bq_cad2d_div_ceil_2s_wp

/-! ## 3. `bq_cad2d_pow_nonneg_lo_wp` (`3`) & `bq_cad2d_pow_nonneg_hi_wp` (`4`) -/

public theorem bq_cad2d_pow_nonneg_lo_wp (Γ : Env)
    (hFl : Γ.Has "bq_cad2d_div_floor_2s" bqCad2dDivFloor2sSpec) :
    ∀ xs m Q X, bqCad2dPowNonnegLoSpec xs m Q X →
      Func.wp Γ bq_cad2d_pow_nonneg_lo.body xs m Q X := by
  dsimp [bq_cad2d_pow_nonneg_lo]
  rintro ⟨aBv, expBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dPowNonnegLoSpec] at hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have hMaxIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hMaxDeg : (8 : BitVec 64).toNat = cad2dMaxDeg := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  unfold Func.wp bq_cad2d_pow_nonneg_lo_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : aBv.toInt < 0 := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [h0I] at h
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : aBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hMaxIv] at h
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    ftactic =>
      have ha0 : 0 ≤ aBv.toInt := by
        have h := slt_false_toInt (a := aBv) (b := 0) (by assumption)
        rw [h0I] at h; omega
      have haMax : aBv.toInt ≤ cad2dMaxIv := by
        have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := aBv) (by assumption)
        rw [hMaxIv] at h; omega
      have heLe : expBv.toNat ≤ cad2dMaxDeg := by omega
      have hsLe : shiftBv.toNat ≤ cad2dMaxShift := by omega
      have hNotG : ¬ (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
          expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hTarget : cad2dPowNonnegLo aBv.toInt expBv.toNat shiftBv.toNat =
          cad2dPowNonnegLoLoop aBv.toInt shiftBv.toNat expBv.toNat
            ((2 ^ shiftBv.toNat : Nat) : Int) := by
        unfold cad2dPowNonnegLo; rw [ite_false_c2 hNotG]
      floop_inv
        (inv := fun (acc, i, ()) ml =>
          ml = m ∧ i.toNat ≤ expBv.toNat ∧ 0 ≤ acc.toInt ∧ acc.toInt ≤ cad2dMaxIv ∧
          cad2dPowNonnegLoLoop aBv.toInt shiftBv.toNat (expBv.toNat - i.toNat) acc.toInt =
            cad2dPowNonnegLo aBv.toInt expBv.toNat shiftBv.toNat)
        (μ := fun (_, i, ()) => expBv.toNat - i.toNat)
      · fjump
        have hInitEq : ((1 : BitVec 64) <<< (shiftBv.toNat % 64)).toInt =
            ((2 ^ shiftBv.toNat : Nat) : Int) := by
          rw [bv64_shl1_eq_ofInt_c2 hsLe]
          have hpow : 2 ^ shiftBv.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hsLe
          have h16 : (2 ^ 16 : Nat) = 65536 := by decide
          exact bv64_ofInt_toInt_c2 (nat_in_i64_c2 (by omega))
        have hpow : 2 ^ shiftBv.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hsLe
        have h16 : (2 ^ 16 : Nat) = 65536 := by decide
        have h0N : (0 : BitVec 64).toNat = 0 := rfl
        refine ⟨rfl, by rw [h0N]; omega, by rw [hInitEq]; exact Int.natCast_nonneg _,
          by rw [hInitEq]; unfold cad2dMaxIv; omega, ?_⟩
        rw [hInitEq, h0N, Nat.sub_zero, hTarget]
      · rename_i ih hiLe hAcc0 hAccMax hEqLoop
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < expBv.toNat := by omega
              have hProdB := mul_bound_prod (a := acc.toInt) (b := aBv.toInt)
                (by unfold cad2dMaxIv at *; omega) hAccMax
                (by unfold cad2dMaxIv at *; omega) haMax
              have hProdToInt : (acc * aBv).toInt = acc.toInt * aBv.toInt := by
                rw [bv64_mul_ofInt_c2]
                exact bv64_ofInt_toInt_c2 (by unfold cad2dInI64Range cad2dMaxProd at *; omega)
              have hStepUnf : cad2dPowNonnegLoLoop aBv.toInt shiftBv.toNat
                  (expBv.toNat - i.toNat) acc.toInt =
                  let nxt := cad2dDivFloor2s (acc.toInt * aBv.toInt) shiftBv.toNat
                  if nxt < 0 || nxt > cad2dMaxIv then cad2dIvErr
                  else cad2dPowNonnegLoLoop aBv.toInt shiftBv.toNat
                    (expBv.toNat - (i.toNat + 1)) nxt := by
                have hSub : expBv.toNat - i.toNat = (expBv.toNat - (i.toNat + 1)) + 1 := by omega
                rw [hSub]; rfl
              apply wp_call_of_spec; apply hFl
              dsimp only [vals, Arg.val, bqCad2dDivFloor2sSpec]
              rw [hProdToInt]
              let nxt := cad2dDivFloor2s (acc.toInt * aBv.toInt) shiftBv.toNat
              have hNxtI64 := cad2dDivFloor2s_in_i64 (acc.toInt * aBv.toInt) shiftBv.toNat
              have hNxtToInt : (BitVec.ofInt 64 nxt).toInt = nxt := bv64_ofInt_toInt_c2 hNxtI64
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hNeg : nxt < 0 := by
                      have h := BitVec.slt_iff_toInt_lt.mp (by assumption)
                      rwa [hNxtToInt, h0I] at h
                    have hBad : (nxt < 0 || nxt > cad2dMaxIv) = true := by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                    rw [hStepUnf, ite_true_c2 hBad] at hEqLoop
                    rw [hErr, hEqLoop]; exact hQ
                · ftactic =>
                    have hGt : nxt > cad2dMaxIv := by
                      have h := BitVec.slt_iff_toInt_lt.mp (by assumption)
                      rwa [hNxtToInt, hMaxIv] at h
                    have hBad : (nxt < 0 || nxt > cad2dMaxIv) = true := by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                    rw [hStepUnf, ite_true_c2 hBad] at hEqLoop
                    rw [hErr, hEqLoop]; exact hQ
                · ftactic =>
                    have hi1 := bv64_add1_toNat_c2 (x := i) (by unfold cad2dMaxDeg at heLe; omega)
                    rw [hi1]; omega
                · ftactic =>
                    have hNxt0 : 0 ≤ nxt := by
                      have h := slt_false_toInt (a := BitVec.ofInt 64 nxt) (b := 0)
                        (by assumption)
                      rw [hNxtToInt, h0I] at h; omega
                    have hNxtMax : nxt ≤ cad2dMaxIv := by
                      have h := slt_false_toInt (a := (1073741824 : BitVec 64))
                        (b := BitVec.ofInt 64 nxt) (by assumption)
                      rw [hNxtToInt, hMaxIv] at h; omega
                    have hNotBad : ¬ (nxt < 0 || nxt > cad2dMaxIv) = true := by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                    rw [hStepUnf, ite_false_c2 hNotBad] at hEqLoop
                    have hi1 := bv64_add1_toNat_c2 (x := i) (by unfold cad2dMaxDeg at heLe; omega)
                    exact ⟨rfl, by rw [hi1]; omega, by rw [hNxtToInt]; exact hNxt0,
                      by rw [hNxtToInt]; exact hNxtMax, by rw [hi1, hNxtToInt]; exact hEqLoop⟩
          · ftactic =>
              have hiEq : expBv.toNat - i.toNat = 0 := by omega
              rw [hiEq] at hEqLoop
              simp only [cad2dPowNonnegLoLoop] at hEqLoop
              rw [← hEqLoop, BitVec.ofInt_toInt] at hQ; exact hQ

public theorem bq_cad2d_pow_nonneg_hi_wp (Γ : Env)
    (hCl : Γ.Has "bq_cad2d_div_ceil_2s" bqCad2dDivCeil2sSpec) :
    ∀ xs m Q X, bqCad2dPowNonnegHiSpec xs m Q X →
      Func.wp Γ bq_cad2d_pow_nonneg_hi.body xs m Q X := by
  dsimp [bq_cad2d_pow_nonneg_hi]
  rintro ⟨aBv, expBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dPowNonnegHiSpec] at hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have hMaxIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hMaxDeg : (8 : BitVec 64).toNat = cad2dMaxDeg := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  unfold Func.wp bq_cad2d_pow_nonneg_hi_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : aBv.toInt < 0 := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [h0I] at h
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : aBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hMaxIv] at h
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowNonnegHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    ftactic =>
      have ha0 : 0 ≤ aBv.toInt := by
        have h := slt_false_toInt (a := aBv) (b := 0) (by assumption)
        rw [h0I] at h; omega
      have haMax : aBv.toInt ≤ cad2dMaxIv := by
        have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := aBv) (by assumption)
        rw [hMaxIv] at h; omega
      have heLe : expBv.toNat ≤ cad2dMaxDeg := by omega
      have hsLe : shiftBv.toNat ≤ cad2dMaxShift := by omega
      have hNotG : ¬ (aBv.toInt < 0 || aBv.toInt > cad2dMaxIv ||
          expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hTarget : cad2dPowNonnegHi aBv.toInt expBv.toNat shiftBv.toNat =
          cad2dPowNonnegHiLoop aBv.toInt shiftBv.toNat expBv.toNat
            ((2 ^ shiftBv.toNat : Nat) : Int) := by
        unfold cad2dPowNonnegHi; rw [ite_false_c2 hNotG]
      floop_inv
        (inv := fun (acc, i, ()) ml =>
          ml = m ∧ i.toNat ≤ expBv.toNat ∧ 0 ≤ acc.toInt ∧ acc.toInt ≤ cad2dMaxIv ∧
          cad2dPowNonnegHiLoop aBv.toInt shiftBv.toNat (expBv.toNat - i.toNat) acc.toInt =
            cad2dPowNonnegHi aBv.toInt expBv.toNat shiftBv.toNat)
        (μ := fun (_, i, ()) => expBv.toNat - i.toNat)
      · fjump
        have hInitEq : ((1 : BitVec 64) <<< (shiftBv.toNat % 64)).toInt =
            ((2 ^ shiftBv.toNat : Nat) : Int) := by
          rw [bv64_shl1_eq_ofInt_c2 hsLe]
          have hpow : 2 ^ shiftBv.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hsLe
          have h16 : (2 ^ 16 : Nat) = 65536 := by decide
          exact bv64_ofInt_toInt_c2 (nat_in_i64_c2 (by omega))
        have hpow : 2 ^ shiftBv.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hsLe
        have h16 : (2 ^ 16 : Nat) = 65536 := by decide
        have h0N : (0 : BitVec 64).toNat = 0 := rfl
        refine ⟨rfl, by rw [h0N]; omega, by rw [hInitEq]; exact Int.natCast_nonneg _,
          by rw [hInitEq]; unfold cad2dMaxIv; omega, ?_⟩
        rw [hInitEq, h0N, Nat.sub_zero, hTarget]
      · rename_i ih hiLe hAcc0 hAccMax hEqLoop
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < expBv.toNat := by omega
              have hProdB := mul_bound_prod (a := acc.toInt) (b := aBv.toInt)
                (by unfold cad2dMaxIv at *; omega) hAccMax
                (by unfold cad2dMaxIv at *; omega) haMax
              have hProdToInt : (acc * aBv).toInt = acc.toInt * aBv.toInt := by
                rw [bv64_mul_ofInt_c2]
                exact bv64_ofInt_toInt_c2 (by unfold cad2dInI64Range cad2dMaxProd at *; omega)
              have hStepUnf : cad2dPowNonnegHiLoop aBv.toInt shiftBv.toNat
                  (expBv.toNat - i.toNat) acc.toInt =
                  let nxt := cad2dDivCeil2s (acc.toInt * aBv.toInt) shiftBv.toNat
                  if nxt < 0 || nxt > cad2dMaxIv then cad2dIvErr
                  else cad2dPowNonnegHiLoop aBv.toInt shiftBv.toNat
                    (expBv.toNat - (i.toNat + 1)) nxt := by
                have hSub : expBv.toNat - i.toNat = (expBv.toNat - (i.toNat + 1)) + 1 := by omega
                rw [hSub]; rfl
              apply wp_call_of_spec; apply hCl
              dsimp only [vals, Arg.val, bqCad2dDivCeil2sSpec]
              rw [hProdToInt]
              let nxt := cad2dDivCeil2s (acc.toInt * aBv.toInt) shiftBv.toNat
              have hNxtI64 := cad2dDivCeil2s_in_i64 (acc.toInt * aBv.toInt) shiftBv.toNat
              have hNxtToInt : (BitVec.ofInt 64 nxt).toInt = nxt := bv64_ofInt_toInt_c2 hNxtI64
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hNeg : nxt < 0 := by
                      have h := BitVec.slt_iff_toInt_lt.mp (by assumption)
                      rwa [hNxtToInt, h0I] at h
                    have hBad : (nxt < 0 || nxt > cad2dMaxIv) = true := by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                    rw [hStepUnf, ite_true_c2 hBad] at hEqLoop
                    rw [hErr, hEqLoop]; exact hQ
                · ftactic =>
                    have hGt : nxt > cad2dMaxIv := by
                      have h := BitVec.slt_iff_toInt_lt.mp (by assumption)
                      rwa [hNxtToInt, hMaxIv] at h
                    have hBad : (nxt < 0 || nxt > cad2dMaxIv) = true := by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                    rw [hStepUnf, ite_true_c2 hBad] at hEqLoop
                    rw [hErr, hEqLoop]; exact hQ
                · ftactic =>
                    have hi1 := bv64_add1_toNat_c2 (x := i) (by unfold cad2dMaxDeg at heLe; omega)
                    rw [hi1]; omega
                · ftactic =>
                    have hNxt0 : 0 ≤ nxt := by
                      have h := slt_false_toInt (a := BitVec.ofInt 64 nxt) (b := 0)
                        (by assumption)
                      rw [hNxtToInt, h0I] at h; omega
                    have hNxtMax : nxt ≤ cad2dMaxIv := by
                      have h := slt_false_toInt (a := (1073741824 : BitVec 64))
                        (b := BitVec.ofInt 64 nxt) (by assumption)
                      rw [hNxtToInt, hMaxIv] at h; omega
                    have hNotBad : ¬ (nxt < 0 || nxt > cad2dMaxIv) = true := by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                    rw [hStepUnf, ite_false_c2 hNotBad] at hEqLoop
                    have hi1 := bv64_add1_toNat_c2 (x := i) (by unfold cad2dMaxDeg at heLe; omega)
                    exact ⟨rfl, by rw [hi1]; omega, by rw [hNxtToInt]; exact hNxt0,
                      by rw [hNxtToInt]; exact hNxtMax, by rw [hi1, hNxtToInt]; exact hEqLoop⟩
          · ftactic =>
              have hiEq : expBv.toNat - i.toNat = 0 := by omega
              rw [hiEq] at hEqLoop
              simp only [cad2dPowNonnegHiLoop] at hEqLoop
              rw [← hEqLoop, BitVec.ofInt_toInt] at hQ; exact hQ

#assert_std3 bq_cad2d_pow_nonneg_lo_wp
#assert_std3 bq_cad2d_pow_nonneg_hi_wp

/-! ## 4. `bq_cad2d_pow_lo_wp` (`5`) & `bq_cad2d_pow_hi_wp` (`6`) -/

public theorem bq_cad2d_pow_lo_wp (Γ : Env)
    (hNnLo : Γ.Has "bq_cad2d_pow_nonneg_lo" bqCad2dPowNonnegLoSpec)
    (hNnHi : Γ.Has "bq_cad2d_pow_nonneg_hi" bqCad2dPowNonnegHiSpec) :
    ∀ xs m Q X, bqCad2dPowLoSpec xs m Q X →
      Func.wp Γ bq_cad2d_pow_lo.body xs m Q X := by
  dsimp [bq_cad2d_pow_lo]
  rintro ⟨loBv, hiBv, expBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dPowLoSpec] at hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hMaxDeg : (8 : BitVec 64).toNat = cad2dMaxDeg := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  unfold Func.wp bq_cad2d_pow_lo_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : loBv.toInt > hiBv.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : loBv.toInt < -cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegIv] at h
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : hiBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosIv] at h
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have he0 : expBv.toNat = 0 := by rw [(by assumption : expBv = 0#64)]; rfl
        have hsLe : shiftBv.toNat ≤ cad2dMaxShift := by omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowLo at hQ; rw [ite_false_c2 hNotG, he0] at hQ
        have hbeq : ((0 : Nat) == 0) = true := rfl
        rw [ite_true_c2 hbeq, ← bv64_shl1_eq_ofInt_c2 hsLe] at hQ; exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hEv : expBv.toNat % 2 = 0 := (bv64_and1_eq_zero_iff expBv).mp (by assumption)
        have hLo0 : 0 ≤ loBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : (expBv.toNat % 2 == 0) = true := beq_iff_eq.mpr hEv
        apply wp_call_of_spec; apply hNnLo
        dsimp only [vals, Arg.val, bqCad2dPowNonnegLoSpec]
        unfold cad2dPowLo at hQ
        rw [ite_false_c2 hNotG, ite_false_c2 hbe0,
          ite_true_c2 hbev, ite_true_c2 hLo0] at hQ
        exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hEv : expBv.toNat % 2 = 0 := (bv64_and1_eq_zero_iff expBv).mp (by assumption)
        have hLoNeg : ¬ (0 ≤ loBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hHiLe : hiBv.toInt ≤ 0 := by
          have h := bv64_sle_true_c2 (a := hiBv) (b := 0) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : (expBv.toNat % 2 == 0) = true := beq_iff_eq.mpr hEv
        have hNegHi : (-hiBv).toInt = -hiBv.toInt :=
          bv64_neg_toInt_c2 (by unfold cad2dMaxIv at hLoB; omega)
        apply wp_call_of_spec; apply hNnLo
        dsimp only [vals, Arg.val, bqCad2dPowNonnegLoSpec]
        rw [hNegHi]
        unfold cad2dPowLo at hQ
        rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_true_c2 hbev,
          ite_false_c2 hLoNeg, ite_true_c2 hHiLe] at hQ
        exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hEv : expBv.toNat % 2 = 0 := (bv64_and1_eq_zero_iff expBv).mp (by assumption)
        have hLoNeg : ¬ (0 ≤ loBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hHiGt : ¬ (hiBv.toInt ≤ 0) := by
          have h := bv64_sle_false_c2 (a := hiBv) (b := 0) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : (expBv.toNat % 2 == 0) = true := beq_iff_eq.mpr hEv
        unfold cad2dPowLo at hQ
        rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_true_c2 hbev,
          ite_false_c2 hLoNeg, ite_false_c2 hHiGt] at hQ
        exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hOdd : expBv.toNat % 2 ≠ 0 := fun h0 =>
          (by assumption : (expBv &&& 1#64) ≠ 0#64) ((bv64_and1_eq_zero_iff expBv).mpr h0)
        have hLo0 : 0 ≤ loBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : ¬ ((expBv.toNat % 2 == 0) = true) := by simp [hOdd]
        apply wp_call_of_spec; apply hNnLo
        dsimp only [vals, Arg.val, bqCad2dPowNonnegLoSpec]
        unfold cad2dPowLo at hQ
        rw [ite_false_c2 hNotG, ite_false_c2 hbe0,
          ite_false_c2 hbev, ite_true_c2 hLo0] at hQ
        exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hOdd : expBv.toNat % 2 ≠ 0 := fun h0 =>
          (by assumption : (expBv &&& 1#64) ≠ 0#64) ((bv64_and1_eq_zero_iff expBv).mpr h0)
        have hLoNeg : ¬ (0 ≤ loBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : ¬ ((expBv.toNat % 2 == 0) = true) := by simp [hOdd]
        have hNegLo : (-loBv).toInt = -loBv.toInt :=
          bv64_neg_toInt_c2 (by unfold cad2dMaxIv at hLoB; omega)
        apply wp_call_of_spec; apply hNnHi
        dsimp only [vals, Arg.val, bqCad2dPowNonnegHiSpec]
        rw [hNegLo]
        let hm := cad2dPowNonnegHi (-loBv.toInt) expBv.toNat shiftBv.toNat
        have hHmToInt : (BitVec.ofInt 64 hm).toInt = hm :=
          bv64_ofInt_toInt_c2 (cad2dPowNonnegHi_in_i64 _ _ _)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNeg : hm < 0 := by
                have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hHmToInt, h0I] at h
              have hBad : (hm < 0 || hm > cad2dMaxIv) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              unfold cad2dPowLo at hQ
              rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_false_c2 hbev,
                ite_false_c2 hLoNeg] at hQ
              dsimp only at hQ; rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
          · ftactic =>
              have hGt : hm > cad2dMaxIv := by
                have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hHmToInt, hPosIv] at h
              have hBad : (hm < 0 || hm > cad2dMaxIv) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              unfold cad2dPowLo at hQ
              rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_false_c2 hbev,
                ite_false_c2 hLoNeg] at hQ
              dsimp only at hQ; rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
          · ftactic =>
              have hHm0 : 0 ≤ hm := by
                have h := slt_false_toInt (a := BitVec.ofInt 64 hm) (b := 0) (by assumption)
                rw [hHmToInt, h0I] at h; omega
              have hHmMax : hm ≤ cad2dMaxIv := by
                have h := slt_false_toInt (a := (1073741824 : BitVec 64))
                  (b := BitVec.ofInt 64 hm) (by assumption)
                rw [hHmToInt, hPosIv] at h; omega
              have hNotBad : ¬ (hm < 0 || hm > cad2dMaxIv) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              unfold cad2dPowLo at hQ
              rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_false_c2 hbev,
                ite_false_c2 hLoNeg] at hQ
              dsimp only at hQ
              rw [ite_false_c2 hNotBad, ← bv64_neg_ofInt_c2] at hQ; exact hQ

public theorem bq_cad2d_pow_hi_wp (Γ : Env)
    (hNnLo : Γ.Has "bq_cad2d_pow_nonneg_lo" bqCad2dPowNonnegLoSpec)
    (hNnHi : Γ.Has "bq_cad2d_pow_nonneg_hi" bqCad2dPowNonnegHiSpec) :
    ∀ xs m Q X, bqCad2dPowHiSpec xs m Q X →
      Func.wp Γ bq_cad2d_pow_hi.body xs m Q X := by
  dsimp [bq_cad2d_pow_hi]
  rintro ⟨loBv, hiBv, expBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dPowHiSpec] at hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hMaxDeg : (8 : BitVec 64).toNat = cad2dMaxDeg := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  unfold Func.wp bq_cad2d_pow_hi_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : loBv.toInt > hiBv.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : loBv.toInt < -cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegIv] at h
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : hiBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosIv] at h
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv || hiBv.toInt > cad2dMaxIv ||
            expBv.toNat > cad2dMaxDeg || shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have he0 : expBv.toNat = 0 := by rw [(by assumption : expBv = 0#64)]; rfl
        have hsLe : shiftBv.toNat ≤ cad2dMaxShift := by omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dPowHi at hQ; rw [ite_false_c2 hNotG, he0] at hQ
        have hbeq : ((0 : Nat) == 0) = true := rfl
        rw [ite_true_c2 hbeq, ← bv64_shl1_eq_ofInt_c2 hsLe] at hQ; exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hEv : expBv.toNat % 2 = 0 := (bv64_and1_eq_zero_iff expBv).mp (by assumption)
        have hLo0 : 0 ≤ loBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : (expBv.toNat % 2 == 0) = true := beq_iff_eq.mpr hEv
        apply wp_call_of_spec; apply hNnHi
        dsimp only [vals, Arg.val, bqCad2dPowNonnegHiSpec]
        unfold cad2dPowHi at hQ
        rw [ite_false_c2 hNotG, ite_false_c2 hbe0,
          ite_true_c2 hbev, ite_true_c2 hLo0] at hQ
        exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hEv : expBv.toNat % 2 = 0 := (bv64_and1_eq_zero_iff expBv).mp (by assumption)
        have hLoNeg : ¬ (0 ≤ loBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hHiLe : hiBv.toInt ≤ 0 := by
          have h := bv64_sle_true_c2 (a := hiBv) (b := 0) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : (expBv.toNat % 2 == 0) = true := beq_iff_eq.mpr hEv
        have hNegLo : (-loBv).toInt = -loBv.toInt :=
          bv64_neg_toInt_c2 (by unfold cad2dMaxIv at hLoB; omega)
        apply wp_call_of_spec; apply hNnHi
        dsimp only [vals, Arg.val, bqCad2dPowNonnegHiSpec]
        rw [hNegLo]
        unfold cad2dPowHi at hQ
        rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_true_c2 hbev,
          ite_false_c2 hLoNeg, ite_true_c2 hHiLe] at hQ
        exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hEv : expBv.toNat % 2 = 0 := (bv64_and1_eq_zero_iff expBv).mp (by assumption)
        have hLoNeg : ¬ (0 ≤ loBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := loBv) (by assumption)
          rw [h0I] at h; omega
        have hHiGt : ¬ (hiBv.toInt ≤ 0) := by
          have h := bv64_sle_false_c2 (a := hiBv) (b := 0) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : (expBv.toNat % 2 == 0) = true := beq_iff_eq.mpr hEv
        have hNegLo : (-loBv).toInt = -loBv.toInt :=
          bv64_neg_toInt_c2 (by unfold cad2dMaxIv at hLoB; omega)
        apply wp_join_group (ts := [i64])
          (P := fun (mag, ()) ml =>
            ml = m ∧ mag.toInt = if hiBv.toInt > -loBv.toInt then hiBv.toInt else -loBv.toInt)
        · rintro _J ⟨mag, ⟨⟩⟩ ml ⟨rfl, hMag⟩
          dsimp only [Blocks.get]
          apply wp_call_of_spec; apply hNnHi
          dsimp only [vals, Arg.val, bqCad2dPowNonnegHiSpec]
          rw [hMag]
          unfold cad2dPowHi at hQ
          rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_true_c2 hbev,
            ite_false_c2 hLoNeg, ite_false_c2 hHiGt] at hQ
          exact hQ
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgt : hiBv.toInt > -loBv.toInt := by
                  have h := BitVec.slt_iff_toInt_lt.mp (by assumption : (-loBv).slt hiBv = true)
                  rwa [hNegLo] at h
                exact ⟨rfl, by rw [ite_true_c2 hgt]⟩
            · ftactic =>
                have hle : ¬ (hiBv.toInt > -loBv.toInt) := by
                  have h := slt_false_toInt (a := -loBv) (b := hiBv) (by assumption)
                  rw [hNegLo] at h; omega
                exact ⟨rfl, by rw [ite_false_c2 hle, hNegLo]⟩
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hOdd : expBv.toNat % 2 ≠ 0 := fun h0 =>
          (by assumption : (expBv &&& 1#64) ≠ 0#64) ((bv64_and1_eq_zero_iff expBv).mpr h0)
        have hHi0 : 0 ≤ hiBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := hiBv) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : ¬ ((expBv.toNat % 2 == 0) = true) := by simp [hOdd]
        apply wp_call_of_spec; apply hNnHi
        dsimp only [vals, Arg.val, bqCad2dPowNonnegHiSpec]
        unfold cad2dPowHi at hQ
        rw [ite_false_c2 hNotG, ite_false_c2 hbe0,
          ite_false_c2 hbev, ite_true_c2 hHi0] at hQ
        exact hQ
    · ftactic =>
        have hLoHi : loBv.toInt ≤ hiBv.toInt :=
          slt_false_toInt (a := hiBv) (b := loBv) (by assumption)
        have hLoB : -cad2dMaxIv ≤ loBv.toInt := by
          have h := slt_false_toInt (a := loBv) (b := -(1073741824 : BitVec 64)) (by assumption)
          rw [hNegIv] at h; omega
        have hHiB : hiBv.toInt ≤ cad2dMaxIv := by
          have h := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := hiBv) (by assumption)
          rw [hPosIv] at h; omega
        have heNe : expBv.toNat ≠ 0 := fun h0 =>
          (by assumption : expBv ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by change expBv.toNat = 0; exact h0))
        have hOdd : expBv.toNat % 2 ≠ 0 := fun h0 =>
          (by assumption : (expBv &&& 1#64) ≠ 0#64) ((bv64_and1_eq_zero_iff expBv).mpr h0)
        have hHiNeg : ¬ (0 ≤ hiBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := hiBv) (by assumption)
          rw [h0I] at h; omega
        have hNotG : ¬ (loBv.toInt > hiBv.toInt || loBv.toInt < -cad2dMaxIv ||
            hiBv.toInt > cad2dMaxIv || expBv.toNat > cad2dMaxDeg ||
            shiftBv.toNat > cad2dMaxShift) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hbe0 : ¬ ((expBv.toNat == 0) = true) := by simp [heNe]
        have hbev : ¬ ((expBv.toNat % 2 == 0) = true) := by simp [hOdd]
        have hNegHi : (-hiBv).toInt = -hiBv.toInt :=
          bv64_neg_toInt_c2 (by unfold cad2dMaxIv at hLoB; omega)
        apply wp_call_of_spec; apply hNnLo
        dsimp only [vals, Arg.val, bqCad2dPowNonnegLoSpec]
        rw [hNegHi]
        let lm := cad2dPowNonnegLo (-hiBv.toInt) expBv.toNat shiftBv.toNat
        have hLmToInt : (BitVec.ofInt 64 lm).toInt = lm :=
          bv64_ofInt_toInt_c2 (cad2dPowNonnegLo_in_i64 _ _ _)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNeg : lm < 0 := by
                have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hLmToInt, h0I] at h
              have hBad : (lm < 0 || lm > cad2dMaxIv) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              unfold cad2dPowHi at hQ
              rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_false_c2 hbev,
                ite_false_c2 hHiNeg] at hQ
              dsimp only at hQ; rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
          · ftactic =>
              have hGt : lm > cad2dMaxIv := by
                have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hLmToInt, hPosIv] at h
              have hBad : (lm < 0 || lm > cad2dMaxIv) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              unfold cad2dPowHi at hQ
              rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_false_c2 hbev,
                ite_false_c2 hHiNeg] at hQ
              dsimp only at hQ; rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
          · ftactic =>
              have hLm0 : 0 ≤ lm := by
                have h := slt_false_toInt (a := BitVec.ofInt 64 lm) (b := 0) (by assumption)
                rw [hLmToInt, h0I] at h; omega
              have hLmMax : lm ≤ cad2dMaxIv := by
                have h := slt_false_toInt (a := (1073741824 : BitVec 64))
                  (b := BitVec.ofInt 64 lm) (by assumption)
                rw [hLmToInt, hPosIv] at h; omega
              have hNotBad : ¬ (lm < 0 || lm > cad2dMaxIv) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              unfold cad2dPowHi at hQ
              rw [ite_false_c2 hNotG, ite_false_c2 hbe0, ite_false_c2 hbev,
                ite_false_c2 hHiNeg] at hQ
              dsimp only at hQ
              rw [ite_false_c2 hNotBad, ← bv64_neg_ofInt_c2] at hQ; exact hQ

#assert_std3 bq_cad2d_pow_lo_wp
#assert_std3 bq_cad2d_pow_hi_wp

/-! ## 5. `bq_cad2d_iv_mul_lo_wp` (`7`) & `bq_cad2d_iv_mul_hi_wp` (`8`) -/

public theorem bq_cad2d_iv_mul_lo_wp (Γ : Env)
    (hFl : Γ.Has "bq_cad2d_div_floor_2s" bqCad2dDivFloor2sSpec) :
    ∀ xs m Q X, bqCad2dIvMulLoSpec xs m Q X →
      Func.wp Γ bq_cad2d_iv_mul_lo.body xs m Q X := by
  dsimp [bq_cad2d_iv_mul_lo]
  rintro ⟨aloBv, ahiBv, bloBv, bhiBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dIvMulLoSpec] at hQ
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  unfold Func.wp bq_cad2d_iv_mul_lo_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : aloBv.toInt > ahiBv.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : bloBv.toInt > bhiBv.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : aloBv.toInt < -cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : ahiBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : bloBv.toInt < -cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : bhiBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulLo at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    ftactic =>
      have hAB : aloBv.toInt ≤ ahiBv.toInt ∧ bloBv.toInt ≤ bhiBv.toInt ∧
          -cad2dMaxIv ≤ aloBv.toInt ∧ ahiBv.toInt ≤ cad2dMaxIv ∧
          -cad2dMaxIv ≤ bloBv.toInt ∧ bhiBv.toInt ≤ cad2dMaxIv := by
        have h1 := slt_false_toInt (a := ahiBv) (b := aloBv) (by assumption)
        have h2 := slt_false_toInt (a := bhiBv) (b := bloBv) (by assumption)
        have h3 := slt_false_toInt (a := aloBv) (b := -(1073741824 : BitVec 64)) (by assumption)
        have h4 := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := ahiBv) (by assumption)
        have h5 := slt_false_toInt (a := bloBv) (b := -(1073741824 : BitVec 64)) (by assumption)
        have h6 := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := bhiBv) (by assumption)
        rw [hNegIv] at h3 h5; rw [hPosIv] at h4 h6; omega
      have hNotG : ¬ (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
          shiftBv.toNat > cad2dMaxShift ||
          aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
          bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hp0 := mul_bound_prod (a := aloBv.toInt) (b := bloBv.toInt)
        hAB.2.2.1 (by omega) hAB.2.2.2.2.1 (by omega)
      have hp1 := mul_bound_prod (a := aloBv.toInt) (b := bhiBv.toInt)
        hAB.2.2.1 (by omega) (by omega) hAB.2.2.2.2.2
      have hp2 := mul_bound_prod (a := ahiBv.toInt) (b := bloBv.toInt)
        (by omega) hAB.2.2.2.1 hAB.2.2.2.2.1 (by omega)
      have hp3 := mul_bound_prod (a := ahiBv.toInt) (b := bhiBv.toInt)
        (by omega) hAB.2.2.2.1 (by omega) hAB.2.2.2.2.2
      have ht0 : (aloBv * bloBv).toInt = aloBv.toInt * bloBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      have ht1 : (aloBv * bhiBv).toInt = aloBv.toInt * bhiBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      have ht2 : (ahiBv * bloBv).toInt = ahiBv.toInt * bloBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      have ht3 : (ahiBv * bhiBv).toInt = ahiBv.toInt * bhiBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      let p0 := aloBv.toInt * bloBv.toInt
      let p1 := aloBv.toInt * bhiBv.toInt
      let p2 := ahiBv.toInt * bloBv.toInt
      let p3 := ahiBv.toInt * bhiBv.toInt
      let mn1 := if p1 < p0 then p1 else p0
      let mn2 := if p2 < mn1 then p2 else mn1
      let mn3 := if p3 < mn2 then p3 else mn2
      apply wp_join_group (ts := [i64]) (P := fun (m1, ()) ml => ml = m ∧ m1.toInt = mn1)
      · rintro _J1 ⟨m1, ⟨⟩⟩ ml1 ⟨rfl, hm1⟩
        dsimp only [Blocks.get]
        apply wp_join_group (ts := [i64]) (P := fun (m2, ()) ml2 => ml2 = ml1 ∧ m2.toInt = mn2)
        · rintro _J2 ⟨m2, ⟨⟩⟩ ml2 ⟨rfl, hm2⟩
          apply wp_join_group (ts := [i64]) (P := fun (m3, ()) ml3 => ml3 = ml2 ∧ m3.toInt = mn3)
          · rintro _J3 ⟨m3, ⟨⟩⟩ ml ⟨rfl, hm3⟩
            apply wp_call_of_spec; apply hFl
            dsimp only [vals, Arg.val, bqCad2dDivFloor2sSpec]
            rw [hm3]
            let r := cad2dDivFloor2s mn3 shiftBv.toNat
            have hRToInt : (BitVec.ofInt 64 r).toInt = r :=
              bv64_ofInt_toInt_c2 (cad2dDivFloor2s_in_i64 _ _)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : r < -cad2dMaxIv := by
                    have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hRToInt, hNegIv] at h
                  have hBad : (r < -cad2dMaxIv || r > cad2dMaxIv) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                  unfold cad2dIvMulLo at hQ; rw [ite_false_c2 hNotG] at hQ; dsimp only at hQ
                  rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
              · ftactic =>
                  have hgt : r > cad2dMaxIv := by
                    have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hRToInt, hPosIv] at h
                  have hBad : (r < -cad2dMaxIv || r > cad2dMaxIv) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                  unfold cad2dIvMulLo at hQ; rw [ite_false_c2 hNotG] at hQ; dsimp only at hQ
                  rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
              · ftactic =>
                  have hRlo : -cad2dMaxIv ≤ r := by
                    have h := slt_false_toInt (a := BitVec.ofInt 64 r)
                      (b := -(1073741824 : BitVec 64)) (by assumption)
                    rw [hRToInt, hNegIv] at h; omega
                  have hRhi : r ≤ cad2dMaxIv := by
                    have h := slt_false_toInt (a := (1073741824 : BitVec 64))
                      (b := BitVec.ofInt 64 r) (by assumption)
                    rw [hRToInt, hPosIv] at h; omega
                  have hNotBad : ¬ (r < -cad2dMaxIv || r > cad2dMaxIv) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                  unfold cad2dIvMulLo at hQ; rw [ite_false_c2 hNotG] at hQ; dsimp only at hQ
                  rw [ite_false_c2 hNotBad] at hQ; exact hQ
          · intro J3 hJ3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : p3 < mn2 := by
                    have h := BitVec.slt_iff_toInt_lt.mp
                      (by assumption : (ahiBv * bhiBv).slt m2 = true)
                    rwa [ht3, hm2] at h
                  exact ⟨rfl, by rw [ht3]; dsimp [mn3]; rw [ite_true_c2 hlt]⟩
              · ftactic =>
                  have hge : ¬ (p3 < mn2) := by
                    have h := slt_false_toInt (a := ahiBv * bhiBv) (b := m2) (by assumption)
                    rw [ht3, hm2] at h; omega
                  exact ⟨rfl, by rw [hm2]; dsimp [mn3]; rw [ite_false_c2 hge]⟩
        · intro J2 hJ2
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt : p2 < mn1 := by
                  have h := BitVec.slt_iff_toInt_lt.mp
                    (by assumption : (ahiBv * bloBv).slt m1 = true)
                  rwa [ht2, hm1] at h
                exact ⟨rfl, by rw [ht2]; dsimp [mn2]; rw [ite_true_c2 hlt]⟩
            · ftactic =>
                have hge : ¬ (p2 < mn1) := by
                  have h := slt_false_toInt (a := ahiBv * bloBv) (b := m1) (by assumption)
                  rw [ht2, hm1] at h; omega
                exact ⟨rfl, by rw [hm1]; dsimp [mn2]; rw [ite_false_c2 hge]⟩
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : p1 < p0 := by
                have h := BitVec.slt_iff_toInt_lt.mp
                  (by assumption : (aloBv * bhiBv).slt (aloBv * bloBv) = true)
                rwa [ht1, ht0] at h
              exact ⟨rfl, by rw [ht1]; dsimp [mn1]; rw [ite_true_c2 hlt]⟩
          · ftactic =>
              have hge : ¬ (p1 < p0) := by
                have h := slt_false_toInt (a := aloBv * bhiBv) (b := aloBv * bloBv)
                  (by assumption)
                rw [ht1, ht0] at h; omega
              exact ⟨rfl, by rw [ht0]; dsimp [mn1]; rw [ite_false_c2 hge]⟩

public theorem bq_cad2d_iv_mul_hi_wp (Γ : Env)
    (hCl : Γ.Has "bq_cad2d_div_ceil_2s" bqCad2dDivCeil2sSpec) :
    ∀ xs m Q X, bqCad2dIvMulHiSpec xs m Q X →
      Func.wp Γ bq_cad2d_iv_mul_hi.body xs m Q X := by
  dsimp [bq_cad2d_iv_mul_hi]
  rintro ⟨aloBv, ahiBv, bloBv, bhiBv, shiftBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dIvMulHiSpec] at hQ
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hErr : (4611686018427387904 : BitVec 64) = BitVec.ofInt 64 cad2dIvErr := rfl
  unfold Func.wp bq_cad2d_iv_mul_hi_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : aloBv.toInt > ahiBv.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : bloBv.toInt > bhiBv.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : aloBv.toInt < -cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : ahiBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hlt : bloBv.toInt < -cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hNegIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    · ftactic =>
        have hgt : bhiBv.toInt > cad2dMaxIv := by
          have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hPosIv] at h
        have hG : (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
            shiftBv.toNat > cad2dMaxShift ||
            aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
            bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        unfold cad2dIvMulHi at hQ; rw [ite_true_c2 hG, ← hErr] at hQ; exact hQ
    ftactic =>
      have hAB : aloBv.toInt ≤ ahiBv.toInt ∧ bloBv.toInt ≤ bhiBv.toInt ∧
          -cad2dMaxIv ≤ aloBv.toInt ∧ ahiBv.toInt ≤ cad2dMaxIv ∧
          -cad2dMaxIv ≤ bloBv.toInt ∧ bhiBv.toInt ≤ cad2dMaxIv := by
        have h1 := slt_false_toInt (a := ahiBv) (b := aloBv) (by assumption)
        have h2 := slt_false_toInt (a := bhiBv) (b := bloBv) (by assumption)
        have h3 := slt_false_toInt (a := aloBv) (b := -(1073741824 : BitVec 64)) (by assumption)
        have h4 := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := ahiBv) (by assumption)
        have h5 := slt_false_toInt (a := bloBv) (b := -(1073741824 : BitVec 64)) (by assumption)
        have h6 := slt_false_toInt (a := (1073741824 : BitVec 64)) (b := bhiBv) (by assumption)
        rw [hNegIv] at h3 h5; rw [hPosIv] at h4 h6; omega
      have hNotG : ¬ (aloBv.toInt > ahiBv.toInt || bloBv.toInt > bhiBv.toInt ||
          shiftBv.toNat > cad2dMaxShift ||
          aloBv.toInt < -cad2dMaxIv || ahiBv.toInt > cad2dMaxIv ||
          bloBv.toInt < -cad2dMaxIv || bhiBv.toInt > cad2dMaxIv) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hp0 := mul_bound_prod (a := aloBv.toInt) (b := bloBv.toInt)
        hAB.2.2.1 (by omega) hAB.2.2.2.2.1 (by omega)
      have hp1 := mul_bound_prod (a := aloBv.toInt) (b := bhiBv.toInt)
        hAB.2.2.1 (by omega) (by omega) hAB.2.2.2.2.2
      have hp2 := mul_bound_prod (a := ahiBv.toInt) (b := bloBv.toInt)
        (by omega) hAB.2.2.2.1 hAB.2.2.2.2.1 (by omega)
      have hp3 := mul_bound_prod (a := ahiBv.toInt) (b := bhiBv.toInt)
        (by omega) hAB.2.2.2.1 (by omega) hAB.2.2.2.2.2
      have ht0 : (aloBv * bloBv).toInt = aloBv.toInt * bloBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      have ht1 : (aloBv * bhiBv).toInt = aloBv.toInt * bhiBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      have ht2 : (ahiBv * bloBv).toInt = ahiBv.toInt * bloBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      have ht3 : (ahiBv * bhiBv).toInt = ahiBv.toInt * bhiBv.toInt := by
        exact bv64_mul_toInt_c2 (by omega)
      let p0 := aloBv.toInt * bloBv.toInt
      let p1 := aloBv.toInt * bhiBv.toInt
      let p2 := ahiBv.toInt * bloBv.toInt
      let p3 := ahiBv.toInt * bhiBv.toInt
      let mx1 := if p1 > p0 then p1 else p0
      let mx2 := if p2 > mx1 then p2 else mx1
      let mx3 := if p3 > mx2 then p3 else mx2
      apply wp_join_group (ts := [i64]) (P := fun (m1, ()) ml => ml = m ∧ m1.toInt = mx1)
      · rintro _J1 ⟨m1, ⟨⟩⟩ ml1 ⟨rfl, hm1⟩
        dsimp only [Blocks.get]
        apply wp_join_group (ts := [i64]) (P := fun (m2, ()) ml2 => ml2 = ml1 ∧ m2.toInt = mx2)
        · rintro _J2 ⟨m2, ⟨⟩⟩ ml2 ⟨rfl, hm2⟩
          apply wp_join_group (ts := [i64]) (P := fun (m3, ()) ml3 => ml3 = ml2 ∧ m3.toInt = mx3)
          · rintro _J3 ⟨m3, ⟨⟩⟩ ml ⟨rfl, hm3⟩
            apply wp_call_of_spec; apply hCl
            dsimp only [vals, Arg.val, bqCad2dDivCeil2sSpec]
            rw [hm3]
            let r := cad2dDivCeil2s mx3 shiftBv.toNat
            have hRToInt : (BitVec.ofInt 64 r).toInt = r :=
              bv64_ofInt_toInt_c2 (cad2dDivCeil2s_in_i64 _ _)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : r < -cad2dMaxIv := by
                    have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hRToInt, hNegIv] at h
                  have hBad : (r < -cad2dMaxIv || r > cad2dMaxIv) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                  unfold cad2dIvMulHi at hQ; rw [ite_false_c2 hNotG] at hQ; dsimp only at hQ
                  rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
              · ftactic =>
                  have hgt : r > cad2dMaxIv := by
                    have h := BitVec.slt_iff_toInt_lt.mp (by assumption); rwa [hRToInt, hPosIv] at h
                  have hBad : (r < -cad2dMaxIv || r > cad2dMaxIv) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                  unfold cad2dIvMulHi at hQ; rw [ite_false_c2 hNotG] at hQ; dsimp only at hQ
                  rw [ite_true_c2 hBad, ← hErr] at hQ; exact hQ
              · ftactic =>
                  have hRlo : -cad2dMaxIv ≤ r := by
                    have h := slt_false_toInt (a := BitVec.ofInt 64 r)
                      (b := -(1073741824 : BitVec 64)) (by assumption)
                    rw [hRToInt, hNegIv] at h; omega
                  have hRhi : r ≤ cad2dMaxIv := by
                    have h := slt_false_toInt (a := (1073741824 : BitVec 64))
                      (b := BitVec.ofInt 64 r) (by assumption)
                    rw [hRToInt, hPosIv] at h; omega
                  have hNotBad : ¬ (r < -cad2dMaxIv || r > cad2dMaxIv) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                  unfold cad2dIvMulHi at hQ; rw [ite_false_c2 hNotG] at hQ; dsimp only at hQ
                  rw [ite_false_c2 hNotBad] at hQ; exact hQ
          · intro J3 hJ3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgt : p3 > mx2 := by
                    have h := BitVec.slt_iff_toInt_lt.mp
                      (by assumption : m2.slt (ahiBv * bhiBv) = true)
                    rwa [ht3, hm2] at h
                  exact ⟨rfl, by rw [ht3]; dsimp [mx3]; rw [ite_true_c2 hgt]⟩
              · ftactic =>
                  have hle : ¬ (p3 > mx2) := by
                    have h := slt_false_toInt (a := m2) (b := ahiBv * bhiBv) (by assumption)
                    rw [ht3, hm2] at h; omega
                  exact ⟨rfl, by rw [hm2]; dsimp [mx3]; rw [ite_false_c2 hle]⟩
        · intro J2 hJ2
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgt : p2 > mx1 := by
                  have h := BitVec.slt_iff_toInt_lt.mp
                    (by assumption : m1.slt (ahiBv * bloBv) = true)
                  rwa [ht2, hm1] at h
                exact ⟨rfl, by rw [ht2]; dsimp [mx2]; rw [ite_true_c2 hgt]⟩
            · ftactic =>
                have hle : ¬ (p2 > mx1) := by
                  have h := slt_false_toInt (a := m1) (b := ahiBv * bloBv) (by assumption)
                  rw [ht2, hm1] at h; omega
                exact ⟨rfl, by rw [hm1]; dsimp [mx2]; rw [ite_false_c2 hle]⟩
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgt : p1 > p0 := by
                have h := BitVec.slt_iff_toInt_lt.mp
                  (by assumption : (aloBv * bloBv).slt (aloBv * bhiBv) = true)
                rwa [ht1, ht0] at h
              exact ⟨rfl, by rw [ht1]; dsimp [mx1]; rw [ite_true_c2 hgt]⟩
          · ftactic =>
              have hle : ¬ (p1 > p0) := by
                have h := slt_false_toInt (a := aloBv * bloBv) (b := aloBv * bhiBv)
                  (by assumption)
                rw [ht1, ht0] at h; omega
              exact ⟨rfl, by rw [ht0]; dsimp [mx1]; rw [ite_false_c2 hle]⟩

#assert_std3 bq_cad2d_iv_mul_lo_wp
#assert_std3 bq_cad2d_iv_mul_hi_wp

/-! ## 6. `bq_cad2d_acc_lo_step_wp` (`8b`) & `bq_cad2d_acc_hi_step_wp` (`8c`) -/

private theorem bv64_add_mul_ofInt_c2 (a c v : BitVec 64) :
    a + c * v = BitVec.ofInt 64 (a.toInt + c.toInt * v.toInt) := by
  rw [bv64_mul_ofInt_c2]
  conv => lhs; rw [← BitVec.ofInt_toInt (x := a)]
  exact (BitVec.ofInt_add (n := 64) (x := a.toInt) (y := c.toInt * v.toInt)).symm

public theorem bq_cad2d_acc_lo_step_wp (Γ : Env) :
    ∀ xs m Q X, bqCad2dAccLoStepSpec xs m Q X →
      Func.wp Γ bq_cad2d_acc_lo_step.body xs m Q X := by
  dsimp [bq_cad2d_acc_lo_step]
  rintro ⟨accBv, cBv, mloBv, mhiBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dAccLoStepSpec] at hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  unfold Func.wp bq_cad2d_acc_lo_step_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc0 : 0 ≤ cBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := cBv) (by assumption); rwa [h0I] at h
        rw [ite_true_c2 hc0, ← bv64_add_mul_ofInt_c2] at hQ; exact hQ
    · ftactic =>
        have hcNeg : ¬ (0 ≤ cBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := cBv) (by assumption); rw [h0I] at h; omega
        rw [ite_false_c2 hcNeg, ← bv64_add_mul_ofInt_c2] at hQ; exact hQ

public theorem bq_cad2d_acc_hi_step_wp (Γ : Env) :
    ∀ xs m Q X, bqCad2dAccHiStepSpec xs m Q X →
      Func.wp Γ bq_cad2d_acc_hi_step.body xs m Q X := by
  dsimp [bq_cad2d_acc_hi_step]
  rintro ⟨accBv, cBv, mloBv, mhiBv, ⟨⟩⟩ m Q X hQ
  dsimp only [bqCad2dAccHiStepSpec] at hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  unfold Func.wp bq_cad2d_acc_hi_step_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc0 : 0 ≤ cBv.toInt := by
          have h := bv64_sle_true_c2 (a := 0) (b := cBv) (by assumption); rwa [h0I] at h
        rw [ite_true_c2 hc0, ← bv64_add_mul_ofInt_c2] at hQ; exact hQ
    · ftactic =>
        have hcNeg : ¬ (0 ≤ cBv.toInt) := by
          have h := bv64_sle_false_c2 (a := 0) (b := cBv) (by assumption); rw [h0I] at h; omega
        rw [ite_false_c2 hcNeg, ← bv64_add_mul_ofInt_c2] at hQ; exact hQ

#assert_std3 bq_cad2d_acc_lo_step_wp
#assert_std3 bq_cad2d_acc_hi_step_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
