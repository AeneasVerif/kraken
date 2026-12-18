/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Spec.Tier0
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.FlatLemmas
import Init.Grind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind

/-!
# FrameCalc V2 WP Proofs — Core Pure-GPR Tier 0 Kernels (`BRep/Proofs/Tier0BaseWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `fperm`, `set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs for:
* `brep_f64_bits_to_key_wp`
* `brep_key_to_f64_bits_wp`
* `brep_fb64_set_indet_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

namespace Tier0BaseKit

open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

public theorem addc64_false_nat (x y : BitVec 64) :
    (x + y).toNat + (if decide (2 ^ 64 ≤ x.toNat + y.toNat) then 2 ^ 64 else 0) =
      x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat
  · have hlt : x.toNat + y.toNat - 2 ^ 64 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt, decide_eq_true h, ite_eq_left rfl]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h, ite_eq_right (by decide)]
    omega
public theorem array64_six_eq (p w0 w1 w2 w3 w4 w5 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) := by
  simp only [array64, sep_emp]; sep_perm!
public theorem bv24_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (24 * a) + BitVec.ofNat 64 (24 * b) =
      p + BitVec.ofNat 64 (24 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
public theorem bv24_mul_eq (k : BitVec 64) :
    k * (24 : BitVec 64) = BitVec.ofNat 64 (24 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; simp [Nat.mul_comm]
public theorem bv24_zero (p : BitVec 64) : p + BitVec.ofNat 64 (24 * 0) = p := by simp
public theorem bv32_eq_nat {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) : x = y := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
public theorem bv32_ofNat_eq_iff_tn {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; subst h; rfl
public theorem bv32_sext64_toInt (e : BitVec 32) :
    (BitVec.signExtend 64 e).toInt = e.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]
public theorem bv32_zext64_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
public theorem bv32_zext64_toNat_m (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
public theorem bv64_abs_pair (x : BitVec 64) (_hx : x.toInt.natAbs < 2 ^ 63) :
    let neg : BitVec 64 := if x.toInt < 0 then 1#64 else 0#64
    let abs : BitVec 64 := if x.toInt < 0 then 0#64 - x else x
    abs.toNat = x.toInt.natAbs ∧
    (if neg ≠ 0#64 then -(Int.ofNat abs.toNat) else Int.ofNat abs.toNat) = x.toInt := by
  dsimp only
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hxt := BitVec.toInt_eq_toNat_cond x
  have hlt := x.isLt
  by_cases hneg : x.toInt < 0
  · simp only [hneg, ↓reduceIte, BitVec.zero_sub, BitVec.toNat_neg, Int.ofNat_eq_natCast]
    have hpos : 0 < x.toNat := by split at hxt <;> omega
    have hmod : (2 ^ 64 - x.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod, ite_eq_left (show (1#64 : BitVec 64) ≠ 0#64 by decide)]
    split at hxt <;> omega
  · simp only [hneg, ↓reduceIte, ne_eq, not_true_eq_false, Int.ofNat_eq_natCast]
    split at hxt <;> omega
public theorem bv64_add_mul32 (p : BitVec 64) (n : Nat) :
    p + 32#64 + BitVec.ofNat 64 (32 * n) = p + BitVec.ofNat 64 (32 * (n + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_succ, Nat.add_comm]
public theorem bv64_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right a b) h),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left b a) h), Nat.mod_eq_of_lt h]
public theorem bv64_add_stride (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * k) = base + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
public theorem bv64_and1_eq_zero_iff (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at hn
    exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
    exact h
public theorem bv64_and_msb_ne_zero_iff (k : BitVec 64) :
    ((k &&& 0x8000000000000000#64) != 0#64) = decide (2 ^ 63 ≤ k.toNat) := by
  have hlt := k.isLt
  have hmsb : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
  have hbit : ∀ i : Fin 64,
      (0x8000000000000000#64 : BitVec 64).getLsbD i.val = decide (i.val = 63) := by decide
  have h63 : k.getLsbD 63 = decide (2 ^ 63 ≤ k.toNat) := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases h : 2 ^ 63 ≤ k.toNat
    · have hd : k.toNat / 2 ^ 63 = 1 := by omega
      simp [h, hd]
    · have hd : k.toNat / 2 ^ 63 = 0 := by omega
      simp [h, hd]
  by_cases h : 2 ^ 63 ≤ k.toNat
  · simp only [h, decide_true, bne_iff_ne]
    intro heq
    have h63' := congrArg (fun x : BitVec 64 => x.getLsbD 63) heq
    simp only [BitVec.getLsbD_and, hbit ⟨63, by decide⟩, decide_true, Bool.and_true,
      h63, h] at h63'
    exact absurd h63' (by decide)
  · simp only [h, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hbit ⟨i, hi⟩]
    by_cases hi63 : i = 63
    · subst hi63; simp only [decide_true, Bool.and_true, h63, h, decide_false, BitVec.getLsbD_zero]
    · simp only [hi63, decide_false, Bool.and_false, BitVec.getLsbD_zero]
public theorem bv64_clz_lt_64 {x : BitVec 64} (hne : x ≠ 0#64) :
    x.clz.toNat < 64 ∧ 2 ^ 63 ≤ x.toNat * 2 ^ x.clz.toNat ∧ x.toNat * 2 ^ x.clz.toNat < 2 ^ 64 := by
  have hxpos : x.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hclz : x.clz.toNat = 64 - (x.toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]
    have hne' : x ≠ 0 := hne
    simp only [hne', ↓reduceIte]
  have hlg : x.toNat.log2 < 64 := (Nat.log2_lt hxpos).mpr x.isLt
  have hlb : 2 ^ x.toNat.log2 ≤ x.toNat := (Nat.le_log2 hxpos).mp (Nat.le_refl _)
  have hub : x.toNat < 2 ^ (x.toNat.log2 + 1) := (Nat.log2_lt hxpos).mp (Nat.lt_succ_self _)
  have hexp1 : x.toNat.log2 + x.clz.toNat = 63 := by omega
  have hexp2 : (x.toNat.log2 + 1) + x.clz.toNat = 64 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · calc 2 ^ 63 = 2 ^ x.toNat.log2 * 2 ^ x.clz.toNat := by rw [← Nat.pow_add, hexp1]
      _ ≤ x.toNat * 2 ^ x.clz.toNat := Nat.mul_le_mul_right _ hlb
  · calc x.toNat * 2 ^ x.clz.toNat < 2 ^ (x.toNat.log2 + 1) * 2 ^ x.clz.toNat :=
        Nat.mul_lt_mul_of_pos_right hub (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← Nat.pow_add, hexp2]
public theorem bv64_mul16_eq_prof (base i : BitVec 64) :
    base + i * (16 : BitVec 64) = base + BitVec.ofNat 64 (16 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul32_bz (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul8_eq_prof (base i : BitVec 64) :
    base + i * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul_eq (p k : BitVec 64) (c : Nat) :
    p + k * BitVec.ofNat 64 c = p + BitVec.ofNat 64 (c * k.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_mul_mod]
public theorem bv64_ofInt_add_bz (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) a b).symm
public theorem bv64_ofInt_mul_bz (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) a b).symm
public theorem bv64_ofInt_sub_bz (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]
public theorem bv64_ofInt_toInt_eq_b3 (x : BitVec 64) :
    BitVec.ofInt 64 x.toInt = x := BitVec.ofInt_toInt
public theorem bv64_ofNat_eq_ofInt_qc (n : Nat) : BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega)
public theorem bv64_op2_of_le2 {op : BitVec 64} (hle : op.toNat ≤ 2)
    (hne0 : op ≠ 0#64) (hne1 : op ≠ 1#64) : op = 2#64 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : op.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
  have h1 : op.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
  change op.toNat = 2
  match h : op.toNat with
  | 0 => exact absurd h h0
  | 1 => exact absurd h h1
  | 2 => rfl
  | _ + 3 =>
      exact absurd (h ▸ hle) (Nat.not_le_of_gt
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))
public theorem bv64_or_eq_zero_iff_b3 (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun v => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at this ⊢; exact this.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun v => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at this ⊢; exact this.2
  · rintro ⟨rfl, rfl⟩; decide
public theorem bv64_pos_of_ne {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
public theorem bv64_pow2_sub1_mask {s : BitVec 64} (hs : s.toNat < 64) :
    ((1#64 <<< s) - 1#64).toNat = 2 ^ s.toNat - 1 := by
  have hpow : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hpos : 0 < 2 ^ s.toNat := Nat.two_pow_pos s.toNat
  have hsh : (1#64 <<< s).toNat = 2 ^ s.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsh]; show 1 ≤ 2 ^ s.toNat; omega), hsh]
  rfl
public theorem bv64_shr1_toNat (x : BitVec 64) : (x >>> (1 : BitVec 64)).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
public theorem bv64_ushr_toNat (x s : BitVec 64) :
    (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
public theorem bv64_zero_sub_ofInt_b3 (a : Int) :
    0#64 - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 a = _
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega
public theorem bv_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt hx]
public theorem bv_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
public theorem bv_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
public theorem bv_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
public theorem dyadic_add_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e + dyadicVal m2 e = dyadicVal (m1 + m2) e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_add]; grind
public theorem dyadic_mono_exp {m : Int} (hm : 0 ≤ m) {e1 e2 : Int} (he : e1 ≤ e2) :
    dyadicVal m e1 ≤ dyadicVal m e2 := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow]
  have hz : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
    have hdiff : e2 = e1 + ((e2 - e1).toNat : Int) := by omega
    rw [hdiff, Rat.zpow_add (by decide), Rat.zpow_natCast]
    have hge1 : (1 : Rat) ≤ (2 : Rat) ^ (e2 - e1).toNat := by
      have hnat : 1 ≤ 2 ^ (e2 - e1).toNat := Nat.one_le_two_pow
      simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hnat
    have := Rat.mul_le_mul_of_nonneg_left hge1
      (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat)) (by decide) (n := e1)))
    rwa [Rat.mul_one] at this
  exact Rat.mul_le_mul_of_nonneg_left hz (Rat.intCast_nonneg.mpr hm)
public theorem dyadic_mono_mant {m1 m2 : Int} (h : m1 ≤ m2) (e : Int) :
    dyadicVal m1 e ≤ dyadicVal m2 e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h)
    (Rat.le_of_lt (Rat.zpow_pos (by decide)))
public theorem dyadic_neg_mant (m e : Int) :
    dyadicVal (-m) e = -dyadicVal m e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_neg]; grind
public theorem dyadic_shift_int (m : Int) (s : Nat) (e : Int) :
    dyadicVal (m * ((2 ^ s : Nat) : Int)) e = dyadicVal m (e + (s : Int)) := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  rw [h2, ← Rat.zpow_natCast, Rat.zpow_add (by decide)]
  grind
public theorem dyadic_sub_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e - dyadicVal m2 e = dyadicVal (m1 - m2) e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_sub]; grind
public theorem eq0_of_le1 {n : Nat} (hle : n ≤ 1) (hne : n ≠ 1) : n = 0 := by omega
public theorem eq1_of_le1 {n : Nat} (hle : n ≤ 1) (hne : n ≠ 0) : n = 1 := by omega
public theorem fail0_iff {P : Prop} (h : ¬ P) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun hc => absurd hc (by decide), fun hp => absurd hp h⟩
public theorem fail6_iff_prof {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩
public theorem fb64Slot_store {p : BitVec 64} (w : Fb64Word) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p w.mid_m) i32 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) i32 (p + 12#64) ∧
    (Fb64WordAt p w ⋆ R)
      (storeMem (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m)
        i32 (p + 12#64) w.exp) := by
  obtain ⟨m1, m2, hu, hd, ⟨m0, r0, e0, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p m0 ⋆ cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hf0 : (cell64 p m0 ⋆ (cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0 ⋆ R)) m := by fperm h0
  obtain ⟨hok0, hm1'⟩ := store_cell64 w.mid_m hf0
  have hf1 : (cell (t := i32) (p + 8#64) r0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 12#64) e0 ⋆ R))
      (storeMem m i64 p w.mid_m) := by fperm hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell (t := i32) w.rad_m (by decide) hf1
  have hf2 : (cell (t := i32) (p + 12#64) e0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 8#64) w.rad_m ⋆ R))
      (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) := by fperm hm2'
  obtain ⟨hok2, hm3'⟩ := store_cell (t := i32) w.exp (by decide) hf2
  refine ⟨hok0, hok1, hok2, ?_⟩
  unfold Fb64WordAt
  fperm hm3'
public theorem fb64WordAt_reads {p : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : w.Wf) (h : (Fb64WordAt p w ⋆ R) m) : Fb64Reads m p w := by
  unfold Fb64WordAt at h
  have h1 : (cell64 p w.mid_m ⋆
      (cell (t := i32) (p + 8#64) w.rad_m ⋆ cell (t := i32) (p + 12#64) w.exp ⋆ R)) m := by
    fperm h
  have h2 : (cell (t := i32) (p + 8#64) w.rad_m ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 12#64) w.exp ⋆ R)) m := by
    fperm h
  have h3 : (cell (t := i32) (p + 12#64) w.exp ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 8#64) w.rad_m ⋆ R)) m := by
    fperm h
  exact ⟨loadVal_cell64 h1, loadVal_cell (by decide) h2, loadVal_cell (by decide) h3, hwf⟩
public theorem fb64WordAt_to_slot {p : BitVec 64} {w : Fb64Word} {m : Mem 64}
    (h : Fb64WordAt p w m) : Fb64Slot p m :=
  ⟨w.mid_m, w.rad_m, w.exp, h⟩
public theorem fb64_exact_zero_eq_zero {w : Fb64Word} {x : CReal}
    (henc : w.Encloses x) (hm0 : w.mid_m = 0#64) (hr0 : w.rad_m = 0#32) :
    x = (0 : CReal) := by
  have hfin : w.rad_m ≠ fb64IndetRad := by rw [hr0]; decide
  have hb := henc.resolve_left hfin
  rw [hm0, hr0] at hb
  have hmI : (0#64 : BitVec 64).toInt = 0 := rfl
  have hrN : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [hmI, hrN] at hb
  have h0 : dyadicVal (0 - Int.ofNat 0) w.exp.toInt = 0 := by
    change dyadicVal 0 w.exp.toInt = 0; exact dyadicVal_zero _
  have h1 : dyadicVal (0 + Int.ofNat 0) w.exp.toInt = 0 := by
    change dyadicVal 0 w.exp.toInt = 0; exact dyadicVal_zero _
  rw [h0, h1] at hb
  exact CReal.le_antisymm hb.2 hb.1
public theorem filter_take_len_le {α : Type} (p : α → Bool) (xs : List α) (i : Nat) :
    ((xs.take i).filter p).length ≤ i :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
public theorem filter_take_succ_len {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]
public theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]; exact Int.mul_nonneg h' h'
public theorem ite_false_c2 {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl
public theorem ite_true_c2 {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction
public theorem loadVal_array8_i32 {p : BitVec 64} {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array (t := i32) p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m) :
    loadVal m i32 p = some v0 ∧ loadVal m i32 (p + 4#64) = some v1 ∧
    loadVal m i32 (p + 8#64) = some v2 ∧ loadVal m i32 (p + 12#64) = some v3 ∧
    loadVal m i32 (p + 16#64) = some v4 ∧ loadVal m i32 (p + 20#64) = some v5 ∧
    loadVal m i32 (p + 24#64) = some v6 ∧ loadVal m i32 (p + 28#64) = some v7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 0) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 1) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 2) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 3) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 4) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 5) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 6) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 7) (by decide) (by simp) h
public theorem n_lt64_of_56 {n : Nat} (h : n < 2 ^ 56) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
public theorem n_lt64_of_58 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
public theorem n_mul8_le64 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))
public theorem n_pred_lt {a b : Nat} (h0 : 0 < a) (hle : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.zero_lt_one) hle
public theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
public theorem nat_lt_of_lt_succ_ne_v2 {k i : Nat} (h : k < i + 1) (hne : k ≠ i) : k < i := by omega
public theorem nat_or_disjoint_shift {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = b * 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have hpow : 2 ^ k = 2 * 2 ^ (k - 1 - i) * 2 ^ i := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
    have hmul2 : b * (2 * 2 ^ (k - 1 - i)) = 2 * (b * 2 ^ (k - 1 - i)) := by
      rw [Nat.mul_left_comm]
    have hb0 : (b * 2 ^ k).testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos i), hmul2]
      rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
    rw [hb0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm, hpow, ← Nat.mul_assoc,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), hmul2]
    have hmod : (a / 2 ^ i + 2 * (b * 2 ^ (k - 1 - i))) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.mul_comm 2, Nat.add_mul_mod_self_right]
    rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
  · have ha0 : a.testBit i = false := by
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
    rw [ha0, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv1 : (b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
    have hdiv2 : (b * 2 ^ k + a) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv1, hdiv2]
public theorem nat_pos_of_bv64_ne_v2 {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : 0 < n :=
  Nat.pos_of_ne_zero fun hz => h (by rw [hz])
public theorem nat_sub_succ_lt_v2 {i n : Nat} (h : i < n) : n - (i + 1) < n - i := by omega
public theorem nfp_prec_double_bounds {prec lim' : BitVec 64}
    (hPrecPos : 0 < prec.toNat) (hLimHi : lim'.toNat ≤ 2 ^ 62)
    (hNotGt : ¬ (lim' >>> (1 : BitVec 64)).toNat < prec.toNat) :
    (prec <<< (1 : BitVec 64)).toNat = 2 * prec.toNat ∧
    0 < (prec <<< (1 : BitVec 64)).toNat ∧
    (prec <<< (1 : BitVec 64)).toNat < 2 ^ 63 ∧
    2 ^ 63 - (prec <<< (1 : BitVec 64)).toNat < 2 ^ 63 - prec.toNat := by
  have hShr : (lim' >>> (1 : BitVec 64)).toNat = lim'.toNat / 2 := by
    change (lim' >>> (1 : Nat)).toNat = lim'.toNat / 2
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hShr] at hNotGt
  have hLeHalf : prec.toNat ≤ lim'.toNat / 2 := Nat.le_of_not_lt hNotGt
  have h2pLe : 2 * prec.toNat ≤ 2 ^ 62 :=
    Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 2 hLeHalf) (Nat.mul_div_le lim'.toNat 2)) hLimHi
  have h2pLt63 : 2 * prec.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt h2pLe (by decide)
  have hEq : (prec <<< (1 : BitVec 64)).toNat = 2 * prec.toNat := by
    change (prec <<< (1 : Nat)).toNat = 2 * prec.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans h2pLt63 (by decide))]
  have hPLt2P : prec.toNat < 2 * prec.toNat := by
    rw [Nat.two_mul]; exact Nat.lt_add_of_pos_left hPrecPos
  refine ⟨hEq, hEq ▸ Nat.mul_pos (by decide) hPrecPos, hEq ▸ h2pLt63, ?_⟩
  rw [hEq]; exact Nat.sub_lt_sub_left (Nat.lt_trans hPLt2P h2pLt63) hPLt2P
public theorem nfp_sep_lift_l {P P' R : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m0, P m0 → P' m0) (hm : (P ⋆ R) m) : (P' ⋆ R) m :=
  sep_mono h hm
public theorem ofNat64_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
public theorem region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩; simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  have h2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h1] at hxs; fperm hxs
public theorem sep_mono_right {P Q Q' : Mem 64 → Prop} {m : Mem 64}
    (f : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P ⋆ Q') m := by
  rw [sep_comm] at h ⊢; exact sep_mono f h
public theorem shift128_ge64_bit_eq {lo hi v_pmask : BitVec 64} {k : Nat}
    (hpmaskAnd : (hi &&& v_pmask).toNat = hi.toNat % 2 ^ k) :
    (if lo ≠ 0#64 ∨ (hi &&& v_pmask) ≠ 0#64 then (1#64 : BitVec 64) else 0#64).toNat =
      if lo ≠ 0#64 ∨ hi.toNat % 2 ^ k ≠ 0 then 1 else 0 := by
  have hiff : (hi &&& v_pmask) ≠ 0#64 ↔ hi.toNat % 2 ^ k ≠ 0 := by
    constructor
    · intro h h0; apply h; exact BitVec.eq_of_toNat_eq (by rw [hpmaskAnd, h0]; rfl)
    · intro h h0; apply h; have := congrArg BitVec.toNat h0; rwa [hpmaskAnd] at this
  by_cases h : lo ≠ 0#64 ∨ (hi &&& v_pmask) ≠ 0#64
  · rw [ite_eq_left h, ite_eq_left (h.imp id hiff.mp)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (h'.imp id hiff.mpr))]; rfl
public theorem slt_false_toInt {a b : BitVec 64} (h : a.slt b = false) : b.toInt ≤ a.toInt :=
  Int.not_lt.mp fun hlt => Bool.false_ne_true (h.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
public theorem u128_div_ge64 {lo hi : BitVec 64} {s2 : Nat} :
    (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (64 + s2) = hi.toNat / 2 ^ s2 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
public theorem u128_mod_ge64_ne_zero_iff {lo hi : BitVec 64} {s2 : Nat} :
    (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ (64 + s2) ≠ 0 ↔
      lo ≠ 0#64 ∨ hi.toNat % 2 ^ s2 ≠ 0 := by
  have hlt := lo.isLt
  have hpow : 2 ^ (64 + s2) = 2 ^ s2 * 2 ^ 64 := by rw [Nat.pow_add, Nat.mul_comm]
  have hdm : hi.toNat = (hi.toNat / 2 ^ s2) * 2 ^ s2 + hi.toNat % 2 ^ s2 := by
    have := Nat.div_add_mod hi.toNat (2 ^ s2); rw [Nat.mul_comm] at this; exact this.symm
  have hmod : (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ (64 + s2) =
      (hi.toNat % 2 ^ s2) * 2 ^ 64 + lo.toNat := by
    have hremLt : (hi.toNat % 2 ^ s2) * 2 ^ 64 + lo.toNat < 2 ^ (64 + s2) := by
      have hm := Nat.mod_lt hi.toNat (Nat.two_pow_pos s2)
      rw [hpow]
      have : (hi.toNat % 2 ^ s2 + 1) * 2 ^ 64 ≤ 2 ^ s2 * 2 ^ 64 :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hsplit : hi.toNat * 2 ^ 64 + lo.toNat =
        ((hi.toNat % 2 ^ s2) * 2 ^ 64 + lo.toNat) + (hi.toNat / 2 ^ s2) * 2 ^ (64 + s2) := by
      rw [hpow]
      conv => lhs; rw [hdm]
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
  rw [hmod]
  constructor
  · intro hnz
    by_cases hlo : lo = 0#64
    · right; intro h0; apply hnz; rw [hlo, h0]; rfl
    · exact Or.inl hlo
  · intro h h0
    rcases h with hlo | hhi
    · apply hlo; exact BitVec.eq_of_toNat_eq (by change lo.toNat = 0; omega)
    · apply hhi
      have hmul0 : (hi.toNat % 2 ^ s2) * 2 ^ 64 = 0 := Nat.eq_zero_of_add_eq_zero_right h0
      exact (Nat.mul_eq_zero.mp hmul0).resolve_right (by decide)
public theorem u128_mod_lt64 {lo hi : BitVec 64} {s : Nat} (hs : s < 64) :
    (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ s = lo.toNat % 2 ^ s := by
  have hpow : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
public theorem umul128_hi_lo_eq (x y : BitVec 64) :
    (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)).toNat * 2 ^ 64 + (x * y).toNat =
      x.toNat * y.toNat := by
  have hlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := by
    have hx := x.isLt; have hy := y.isLt
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt hx hy)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_mul, Nat.mul_comm _ (2 ^ 64)]
  exact Nat.div_add_mod (x.toNat * y.toNat) (2 ^ 64)
public theorem wp_call_spec {Γ : Env} {fn : Sym} {as bs rs : List Ty}
    {S : Spec as bs} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    (h : Γ.Has fn S) (hs : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m :=
  wp_call_of_spec args k (h _ _ _ _ hs)
public theorem wp_join1_pure {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))
public theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩
public theorem wp_ld64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (h : (cell64 p v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, loadVal_cell64 h, hk⟩
public theorem wp_load32_m {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩
public theorem wp_load64_bz {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩
public theorem wp_load64_sr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩
public theorem wp_load_of_loadVal {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (.var a) k) m :=
  ⟨v, h, hk⟩
public theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {k : Expr Val Cont rs}
    (v : BitVec 64) (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
public theorem wp_st64_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Val i64} {p : BitVec 64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (Arg.imm v) (Arg.var p) k) m := ⟨hs, hk⟩
public theorem wp_st64_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Val i64} {p : BitVec 64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (Arg.var v) (Arg.var p) k) m := ⟨hs, hk⟩
public theorem wp_st_2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
public theorem bv24_step (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (24 * k) + 24#64 = p + BitVec.ofNat 64 (24 * (k + 1)) := by
  have h := bv24_add p k 1; simpa using h
public theorem bv32_zext64_eq_iff {a : Nat} (ha : a < 2 ^ 32) (b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [bv32_zext64_toNat_m _ ha] at this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_m _ ha]; exact h
public theorem bv32_zext64_eq_v2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) :
    a = b := by
  have h1 := congrArg BitVec.toNat heq
  rw [bv32_zext64_toNat_m _ ha, bv32_zext64_toNat_m _ hb] at h1; exact h1
public theorem zext32_eq_const_iff {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_m _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h1
    exact h1
  · intro h; subst h; apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_m _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
public theorem zext32_eq_iff_prof {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_m a ha, bv32_zext64_toNat_m b hb] at hn
    exact hn
  · intro h; subst h; rfl
public theorem zext32_eq_toNat {x : Nat} {y : BitVec 64} (hx : x < 2 ^ 32)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = y) : x = y.toNat := by
  have h1 := congrArg BitVec.toNat h
  rwa [bv32_zext64_toNat_m x hx] at h1
public theorem zext32_le {x k : Nat} (hx : x < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 x)).toNat ≤ k) : x ≤ k := by
  rwa [bv32_zext64_toNat_m x hx] at h
public theorem zext32_ne_nat_se {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 64)
    (hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ BitVec.ofNat 64 c) : a ≠ c := by
  intro h; apply hne; apply BitVec.eq_of_toNat_eq
  rw [bv32_zext64_toNat_m _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h
public theorem bv64_and_mask_toNat (x : BitVec 64) {s : BitVec 64} (hs : s.toNat < 64) :
    (x &&& ((1#64 <<< s) - 1#64)).toNat = x.toNat % 2 ^ s.toNat := by
  rw [BitVec.toNat_and, bv64_pow2_sub1_mask hs, Nat.and_two_pow_sub_one_eq_mod]
public theorem bv64_eq0_nat_b3 {n : Nat} (hn : n < 2 ^ 64)
    (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have h1 := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_lt hn] at h1
public theorem bv64_eq_const_iff_mc {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hb] at hn
  · intro h; subst h; rfl
public theorem bv64_eq_ofNat_bv {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 64)
    (h : BitVec.ofNat 64 a = b) : a = b.toNat := by
  have h1 := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_lt ha] at h1
public theorem bv64_eq_ofNat_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h1 := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hb] at h1
public theorem bv_ofNat_sub1_toNat {n : Nat} (h0 : 0 < n) (h64 : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
  rw [bv_sub1_toNat (by rw [bv_ofNat_toNat_lt h64]; exact h0), bv_ofNat_toNat_lt h64]
public theorem bv64_shrd128_toNat {lo hi s : BitVec 64}
    (hsPos : 0 < s.toNat) (hsLt : s.toNat < 64)
    (hhiFit : hi.toNat * 2 ^ (64 - s.toNat) < 2 ^ 64) :
    ((lo >>> (s.toNat % 64)) ||| (hi <<< ((64 - s).toNat % 64))).toNat =
      (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ s.toNat := by
  have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt
  have hsub : (64#64 - s).toNat = 64 - s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change s.toNat ≤ 64; omega)]; rfl
  have hsubMod : (64 - s).toNat % 64 = 64 - s.toNat := by
    change (64#64 - s).toNat % 64 = 64 - s.toNat
    rw [hsub, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, hsMod, hsubMod, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hhiFit]
  have hloDiv : lo.toNat / 2 ^ s.toNat < 2 ^ (64 - s.toNat) := by
    have hlt := lo.isLt
    have hmul : 2 ^ s.toNat * 2 ^ (64 - s.toNat) = 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    exact Nat.div_lt_of_lt_mul (by rw [hmul]; exact hlt)
  rw [nat_or_disjoint_shift hloDiv]
  have hpow : 2 ^ 64 = 2 ^ (64 - s.toNat) * 2 ^ s.toNat := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.mul_assoc, Nat.add_comm (hi.toNat * 2 ^ (64 - s.toNat) * 2 ^ s.toNat),
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos s.toNat), Nat.add_comm]
public theorem sep_mono_both {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (fp : ∀ m', P m' → P' m') (fq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m :=
  sep_mono fp (sep_mono_right fq h)
public theorem bv64_mask_nz_bit {x s : BitVec 64} (hsLt : s.toNat < 64)
    (h : (x &&& ((1 : BitVec 64) <<< (s.toNat % 64) - 1)) ≠ 0#64) :
    (1 : BitVec 64).toNat = if x.toNat % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
  have hmask : (1 : BitVec 64) <<< (s.toNat % 64) - 1 = (1#64 <<< s) - 1#64 := by
    rw [Nat.mod_eq_of_lt hsLt, BitVec.shiftLeft_eq']; rfl
  have h1 : (x &&& ((1#64 <<< s) - 1#64)) ≠ 0#64 := by rw [← hmask]; exact h
  have h2 : x.toNat % 2 ^ s.toNat ≠ 0 := fun h0 =>
    h1 (BitVec.eq_of_toNat_eq (by rw [bv64_and_mask_toNat x hsLt, h0]; rfl))
  rw [ite_eq_left h2]; rfl
public theorem bv64_mask_z_bit {x s : BitVec 64} (hsLt : s.toNat < 64)
    (h : (x &&& ((1 : BitVec 64) <<< (s.toNat % 64) - 1)) = 0#64) :
    (0 : BitVec 64).toNat = if x.toNat % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
  have hmask : (1 : BitVec 64) <<< (s.toNat % 64) - 1 = (1#64 <<< s) - 1#64 := by
    rw [Nat.mod_eq_of_lt hsLt, BitVec.shiftLeft_eq']; rfl
  have h1 : (x &&& ((1#64 <<< s) - 1#64)) = 0#64 := by rw [← hmask]; exact h
  have h2 : x.toNat % 2 ^ s.toNat = 0 := by
    have := congrArg BitVec.toNat h1; rwa [bv64_and_mask_toNat x hsLt] at this
  rw [ite_eq_right (fun hn => hn h2)]; rfl
public theorem bv64_shift_ceil_step (am rad s : BitVec 64)
    (hsPos : 0 < s.toNat) (hsLt : s.toNat < 64) :
    let mask := (1#64 <<< s) - 1#64
    let rem := am &&& mask
    let rLo := (rad &&& mask) + rem
    let rNz : BitVec 64 := if (rLo &&& mask) ≠ 0#64 then 1#64 else 0#64
    let rad' := (rad >>> s) + (rLo >>> s) + rNz
    let rLoN := rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat
    (am >>> s).toNat = am.toNat / 2 ^ s.toNat ∧
    rad'.toNat = rad.toNat / 2 ^ s.toNat + rLoN / 2 ^ s.toNat +
      (if rLoN % 2 ^ s.toNat ≠ 0 then 1 else 0) ∧
    rad'.toNat ≤ rad.toNat + 2 := by
  dsimp only
  have hpowPos : 0 < 2 ^ s.toNat := Nat.two_pow_pos s.toNat
  have hpowLe63 : 2 ^ s.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowGe2 : 2 ≤ 2 ^ s.toNat := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s.toNat := Nat.pow_le_pow_right (by decide) hsPos
  have hamM : (am &&& ((1#64 <<< s) - 1#64)).toNat = am.toNat % 2 ^ s.toNat :=
    bv64_and_mask_toNat am hsLt
  have hradM : (rad &&& ((1#64 <<< s) - 1#64)).toNat = rad.toNat % 2 ^ s.toNat :=
    bv64_and_mask_toNat rad hsLt
  have hamModLt : am.toNat % 2 ^ s.toNat < 2 ^ s.toNat := Nat.mod_lt _ hpowPos
  have hradModLt : rad.toNat % 2 ^ s.toNat < 2 ^ s.toNat := Nat.mod_lt _ hpowPos
  have h264 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
  have hrLoSum : rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat < 2 ^ 64 := by omega
  have hrLoN : ((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))).toNat =
      rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat := by
    rw [BitVec.toNat_add, hradM, hamM, Nat.mod_eq_of_lt hrLoSum]
  have hrLoDiv :
      (((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) >>> s).toNat =
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat := by
    rw [bv64_ushr_toNat, hrLoN]
  have hrLoDivLe1 :
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat ≤ 1 := by
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hrLoMod : (((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) &&&
      ((1#64 <<< s) - 1#64)).toNat =
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) % 2 ^ s.toNat := by
    rw [bv64_and_mask_toNat _ hsLt, hrLoN]
  have hrNzEq : (if ((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) &&&
        ((1#64 <<< s) - 1#64) ≠ 0#64 then (1#64 : BitVec 64) else 0#64).toNat =
      if (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
    by_cases h0 : (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) % 2 ^ s.toNat = 0
    · have hbv : ((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) &&&
          ((1#64 <<< s) - 1#64) = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrLoMod, h0]; rfl)
      rw [ite_eq_right (fun h => absurd hbv h), ite_eq_right (fun h => absurd h0 h)]; rfl
    · have hbv : ((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) &&&
          ((1#64 <<< s) - 1#64) ≠ 0#64 := fun heq =>
        h0 (by have := congrArg BitVec.toNat heq; rw [hrLoMod] at this; exact this)
      rw [ite_eq_left hbv, ite_eq_left h0]; rfl
  have hradDiv : (rad >>> s).toNat = rad.toNat / 2 ^ s.toNat := bv64_ushr_toNat rad s
  have hradDivLt : rad.toNat / 2 ^ s.toNat < 2 ^ 63 := by
    have hlt := rad.isLt
    have hmul : 2 ^ 63 * 2 ≤ 2 ^ 63 * 2 ^ s.toNat := Nat.mul_le_mul_left _ hpowGe2
    exact Nat.div_lt_of_lt_mul (by omega)
  have hradDivLe : rad.toNat / 2 ^ s.toNat ≤ rad.toNat := Nat.div_le_self _ _
  have hnzLe1 :
      (if (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) % 2 ^ s.toNat ≠ 0
        then 1 else 0) ≤ 1 := by
    split <;> omega
  have hmod1 : (rad.toNat / 2 ^ s.toNat +
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat) % 2 ^ 64 =
      rad.toNat / 2 ^ s.toNat +
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have hsumLt : rad.toNat / 2 ^ s.toNat +
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat +
      (if (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) % 2 ^ s.toNat ≠ 0
        then 1 else 0) < 2 ^ 64 := by
    omega
  have hradEq : ((rad >>> s) +
      (((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) >>> s) +
      if ((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) &&&
          ((1#64 <<< s) - 1#64) ≠ 0#64 then 1#64 else 0#64).toNat =
      rad.toNat / 2 ^ s.toNat +
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat +
      if (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) % 2 ^ s.toNat ≠ 0
        then 1 else 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hradDiv, hrLoDiv, hrNzEq, hmod1,
      Nat.mod_eq_of_lt hsumLt]
  exact ⟨bv64_ushr_toNat am s, hradEq, by rw [hradEq]; omega⟩

end Tier0BaseKit

open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (fb64Slot_store)

/-! ## 1. Monotonic IEEE-754 Order-Key Bijection (`brep_f64_bits_to_key`, `brep_key_to_f64_bits`) -/

public theorem brep_f64_bits_to_key_wp (Γ : Env) :
    ∀ xs m Q X, brepF64BitsToKeySpec xs m Q X → Func.wp Γ brep_f64_bits_to_key.body xs m Q X := by
  dsimp [brep_f64_bits_to_key]
  rintro ⟨u, ⟨⟩⟩ m Q X hQ
  dsimp only [brepF64BitsToKeySpec] at hQ
  unfold Func.wp brep_f64_bits_to_key_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : (u &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = true := beq_iff_eq.mpr hc
        simpa [f64BitsToKey, h0] using hQ
    · ftactic =>
        have h0 : (u &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((u &&& 0x8000000000000000#64) != 0#64) = true := bne_iff_ne.mpr hc
        have hnot : u ^^^ 0xFFFFFFFFFFFFFFFF#64 = ~~~u := by
          change u ^^^ BitVec.allOnes 64 = ~~~u; exact BitVec.xor_allOnes
        simpa [f64BitsToKey, h0, h1, hnot] using hQ
    · ftactic =>
        have h0 : (u &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((u &&& 0x8000000000000000#64) != 0#64) = false := by
          change ((u &&& 0x8000000000000000#64) != 0#64) = false
          rw [bne_eq_false_iff_eq]; exact hc
        simpa [f64BitsToKey, h0, h1] using hQ

public theorem brep_key_to_f64_bits_wp (Γ : Env) :
    ∀ xs m Q X, brepKeyToF64BitsSpec xs m Q X → Func.wp Γ brep_key_to_f64_bits.body xs m Q X := by
  dsimp [brep_key_to_f64_bits]
  rintro ⟨k, ⟨⟩⟩ m Q X hQ
  dsimp only [brepKeyToF64BitsSpec] at hQ
  unfold Func.wp brep_key_to_f64_bits_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : (k == 0x8000000000000000#64) = true := beq_iff_eq.mpr hc
        simpa [keyToF64Bits, h0] using hQ
    · ftactic =>
        have h0 : (k == 0x8000000000000000#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((k &&& 0x8000000000000000#64) != 0#64) = true := bne_iff_ne.mpr hc
        simpa [keyToF64Bits, h0, h1] using hQ
    · ftactic =>
        have h0 : (k == 0x8000000000000000#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((k &&& 0x8000000000000000#64) != 0#64) = false := by
          rw [bne_eq_false_iff_eq]; exact hc
        have hnot : k ^^^ 0xFFFFFFFFFFFFFFFF#64 = ~~~k := by
          change k ^^^ BitVec.allOnes 64 = ~~~k; exact BitVec.xor_allOnes
        simpa [keyToF64Bits, h0, h1, hnot] using hQ

/-! ## 2. `brep_fb64_set_indet` -/

public theorem brep_fb64_set_indet_wp (Γ : Env) :
    ∀ xs m Q X, brepFb64SetIndetSpec xs m Q X → Func.wp Γ brep_fb64_set_indet.body xs m Q X := by
  dsimp [brep_fb64_set_indet]
  rintro ⟨resPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp brep_fb64_set_indet_body
  let w : Fb64Word := ⟨0#64, fb64IndetRad, 0#32⟩
  obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store w hm
  sym =>
    fsteps
    tactic =>
      exact ⟨hok0, hok1, hok2, hQ w _ (Or.inl rfl) (fun _ => Or.inl rfl) hm'⟩

#assert_std3 brep_f64_bits_to_key_wp
#assert_std3 brep_key_to_f64_bits_wp
#assert_std3 brep_fb64_set_indet_wp

end LeanQbe.T.Examples.BRep.Proofs
