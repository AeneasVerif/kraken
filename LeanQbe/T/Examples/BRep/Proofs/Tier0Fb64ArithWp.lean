/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Spec.Tier0
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64AddMulWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — `Fb64` Ball Squaring & Key-Interval Conversion
  (`BRep/Proofs/Tier0Fb64ArithWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`/`fsteps_nogrp`, `fperm`, `wp_call_of_spec`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
WP proofs for:
* `brep_fb64_sqr_wp` (fn 15)
* `brep_fb64_from_key_interval_wp` (fn 16, including exact flat `[x, x]` and symmetric `[-a, +a]`
  fast paths!)

(`brep_fb64_add_wp`, `brep_fb64_sub_wp`, and `brep_fb64_mul_wp` live in
`BRep/Proofs/Tier0Fb64AddMulWp.lean`.)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.jnzGrindPrune true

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

/-! ## Private Join, Separation, BitVec & 128-Bit Shift Helpers -/

private theorem wp_load_of_loadVal {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (.var a) k) m :=
  ⟨v, h, hk⟩

private theorem wp_join1_pure {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem bv32_sext64_toInt (e : BitVec 32) :
    (BitVec.signExtend 64 e).toInt = e.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]

private theorem bv32_zext64_toNat (r : BitVec 32) :
    (BitVec.setWidth 64 r).toNat = r.toNat := by
  have hr := r.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_abs_pair (x : BitVec 64) (_hx : x.toInt.natAbs < 2 ^ 63) :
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

private theorem bv64_pow2_sub1_mask {s : BitVec 64} (hs : s.toNat < 64) :
    ((1#64 <<< s) - 1#64).toNat = 2 ^ s.toNat - 1 := by
  have hpow : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hpos : 0 < 2 ^ s.toNat := Nat.two_pow_pos s.toNat
  have hsh : (1#64 <<< s).toNat = 2 ^ s.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsh]; show 1 ≤ 2 ^ s.toNat; omega), hsh]
  rfl

private theorem bv64_and_mask_toNat (x : BitVec 64) {s : BitVec 64} (hs : s.toNat < 64) :
    (x &&& ((1#64 <<< s) - 1#64)).toNat = x.toNat % 2 ^ s.toNat := by
  rw [BitVec.toNat_and, bv64_pow2_sub1_mask hs, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_ushr_toNat (x s : BitVec 64) :
    (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_shift_ceil_step (am rad s : BitVec 64)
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

private theorem bv64_clz_lt_64 {x : BitVec 64} (hne : x ≠ 0#64) :
    x.clz.toNat < 64 ∧ 2 ^ 63 ≤ x.toNat * 2 ^ x.clz.toNat ∧
    x.toNat * 2 ^ x.clz.toNat < 2 ^ 64 := by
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

private theorem umul128_hi_lo_eq (a b : BitVec 64) :
    (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat * 2 ^ 64 +
      (a * b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul]
  have hhi : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  rw [Nat.mod_eq_of_lt hhi]
  exact Nat.div_add_mod' (a.toNat * b.toNat) (2 ^ 64)

private theorem addc64_false_nat (x y : BitVec 64) :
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

private theorem nat_or_disjoint_shift {a b k : Nat} (ha : a < 2 ^ k) :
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

private theorem bv64_shrd128_toNat {lo hi s : BitVec 64}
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

private theorem u128_mod_lt64 {lo hi : BitVec 64} {s : Nat} (hs : s < 64) :
    (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ s = lo.toNat % 2 ^ s := by
  have hpow : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]

private theorem u128_div_ge64 {lo hi : BitVec 64} {s2 : Nat} :
    (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (64 + s2) = hi.toNat / 2 ^ s2 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]

private theorem u128_mod_ge64_ne_zero_iff {lo hi : BitVec 64} {s2 : Nat} :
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

private structure Shift128Ok (_plo phi elo ehi s : BitVec 64) : Prop where
  zero : s.toNat = 0 → phi = 0#64 ∧ ehi = 0#64
  lt64 : 0 < s.toNat → s.toNat < 64 →
    phi.toNat * 2 ^ (64 - s.toNat) < 2 ^ 64 ∧
    ehi.toNat * 2 ^ (64 - s.toNat) < 2 ^ 64 ∧
    ehi.toNat * 2 ^ (64 - s.toNat) + elo.toNat / 2 ^ s.toNat ≤ 2 ^ 63
  ge64 : 64 ≤ s.toNat → s.toNat < 120 → ehi.toNat / 2 ^ (s.toNat - 64) ≤ 2 ^ 63

private theorem shift128_of_clz {plo phi elo ehi s : BitVec 64}
    (hehiB : ehi.toNat < 2 ^ 60)
    (hsP : phi ≠ 0#64 → 68 - phi.clz.toNat ≤ s.toNat)
    (hsE : ehi ≠ 0#64 → 98 - ehi.clz.toNat ≤ s.toNat) :
    Shift128Ok plo phi elo ehi s := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs0
    constructor
    · by_cases h : phi = 0#64
      · exact h
      · have := bv64_clz_lt_64 h; have := hsP h; omega
    · by_cases h : ehi = 0#64
      · exact h
      · have := bv64_clz_lt_64 h; have := hsE h; omega
  · intro hsPos hsLt
    have hphiFit : phi.toNat * 2 ^ (64 - s.toNat) < 2 ^ 64 := by
      by_cases h : phi = 0#64
      · rw [h]; simp
      · have hb := bv64_clz_lt_64 h; have hsp := hsP h
        have hpow : 2 ^ (64 - s.toNat) ≤ 2 ^ phi.clz.toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hb.2.2
    have hehiFit : ehi.toNat * 2 ^ (64 - s.toNat) < 2 ^ 64 ∧
        ehi.toNat * 2 ^ (64 - s.toNat) + elo.toNat / 2 ^ s.toNat ≤ 2 ^ 63 := by
      by_cases h : ehi = 0#64
      · rw [h]; simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
        refine ⟨by decide, ?_⟩
        have h2 : 2 ≤ 2 ^ s.toNat := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ s.toNat := Nat.pow_le_pow_right (by decide) hsPos
        have hmul : 2 ^ 63 * 2 ≤ 2 ^ 63 * 2 ^ s.toNat := Nat.mul_le_mul_left _ h2
        have hlt := elo.isLt
        have h264 : 2 ^ 64 = 2 ^ 63 * 2 := by decide
        exact Nat.le_of_lt (Nat.div_lt_of_lt_mul (by omega))
      · have hb := bv64_clz_lt_64 h; have hse := hsE h
        have hpow : 2 ^ (64 - s.toNat) * 2 ^ 34 ≤ 2 ^ ehi.clz.toNat := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hehi30 : ehi.toNat * 2 ^ (64 - s.toNat) < 2 ^ 30 := by
          have h1 : ehi.toNat * (2 ^ (64 - s.toNat) * 2 ^ 34) < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hb.2.2
          rw [← Nat.mul_assoc] at h1
          have : 2 ^ 64 = 2 ^ 30 * 2 ^ 34 := by decide
          omega
        have helo29 : elo.toNat / 2 ^ s.toNat < 2 ^ 29 := by
          have h2 : 2 ^ 35 ≤ 2 ^ s.toNat := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : 2 ^ 29 * 2 ^ 35 ≤ 2 ^ 29 * 2 ^ s.toNat := Nat.mul_le_mul_left _ h2
          have hlt := elo.isLt
          have h264 : 2 ^ 64 = 2 ^ 29 * 2 ^ 35 := by decide
          exact Nat.div_lt_of_lt_mul (by omega)
        have hbound : 2 ^ 30 + 2 ^ 29 ≤ 2 ^ 63 := by decide
        have hbound64 : 2 ^ 30 < 2 ^ 64 := by decide
        omega
    exact ⟨hphiFit, hehiFit.1, hehiFit.2⟩
  · intro _ _
    have h1 := Nat.div_le_self ehi.toNat (2 ^ (s.toNat - 64))
    have h2 : 2 ^ 60 ≤ 2 ^ 63 := by decide
    omega

private structure Shift128Post (plo phi elo ehi s m_out rem_nz r_out : BitVec 64) : Prop where
  hmOut : m_out.toNat = (phi.toNat * 2 ^ 64 + plo.toNat) / 2 ^ s.toNat
  hremOut : rem_nz.toNat =
    (if (phi.toNat * 2 ^ 64 + plo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0)
  hrOut : r_out.toNat = (ehi.toNat * 2 ^ 64 + elo.toNat) / 2 ^ s.toNat +
    (if (ehi.toNat * 2 ^ 64 + elo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0)
  hrNoOv : r_out.toNat + rem_nz.toNat < 2 ^ 64

private theorem shift128_post_zero {plo phi elo ehi s : BitVec 64}
    (hok : Shift128Ok plo phi elo ehi s) (hs0 : s = 0#64) :
    Shift128Post plo phi elo ehi s plo 0#64 elo := by
  have hsN : s.toNat = 0 := by rw [hs0]; rfl
  obtain ⟨hphi0, hehi0⟩ := hok.zero hsN
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hsN, hphi0, hehi0, elo.isLt, Nat.mod_one]

private theorem shift128_post_lt64 {plo phi elo ehi s rem_nz r_nz : BitVec 64}
    (hok : Shift128Ok plo phi elo ehi s) (hsPos : 0 < s.toNat) (hsLt : s.toNat < 64)
    (hrem : rem_nz.toNat = if plo.toNat % 2 ^ s.toNat ≠ 0 then 1 else 0)
    (hrnz : r_nz.toNat = if elo.toNat % 2 ^ s.toNat ≠ 0 then 1 else 0) :
    Shift128Post plo phi elo ehi s
      ((plo >>> (s.toNat % 64)) ||| (phi <<< ((64 - s).toNat % 64)))
      rem_nz
      (((elo >>> (s.toNat % 64)) ||| (ehi <<< ((64 - s).toNat % 64))) + r_nz) := by
  obtain ⟨hphiFit, hehiFit, hsumE⟩ := hok.lt64 hsPos hsLt
  have hm := bv64_shrd128_toNat (lo := plo) hsPos hsLt hphiFit
  have hr := bv64_shrd128_toNat (lo := elo) hsPos hsLt hehiFit
  have hmodP := u128_mod_lt64 (lo := plo) (hi := phi) hsLt
  have hmodE := u128_mod_lt64 (lo := elo) (hi := ehi) hsLt
  have hEDiv : (ehi.toNat * 2 ^ 64 + elo.toNat) / 2 ^ s.toNat =
      ehi.toNat * 2 ^ (64 - s.toNat) + elo.toNat / 2 ^ s.toNat := by
    have hpow : 2 ^ 64 = 2 ^ (64 - s.toNat) * 2 ^ s.toNat := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos s.toNat), Nat.add_comm]
  have hrnzLe : r_nz.toNat ≤ 1 := by rw [hrnz]; split <;> omega
  have hremLe : rem_nz.toNat ≤ 1 := by rw [hrem]; split <;> omega
  have h264 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
  have hrSum : (((elo >>> (s.toNat % 64)) ||| (ehi <<< ((64 - s).toNat % 64))) + r_nz).toNat =
      (ehi.toNat * 2 ^ 64 + elo.toNat) / 2 ^ s.toNat +
        (if (ehi.toNat * 2 ^ 64 + elo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0) := by
    rw [BitVec.toNat_add, hr, hrnz, hmodE, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hm, by rw [hrem, hmodP], hrSum, by rw [hrSum, hmodE]; omega⟩

private theorem bv64_mask_nz_bit {x s : BitVec 64} (hsLt : s.toNat < 64)
    (h : (x &&& ((1 : BitVec 64) <<< (s.toNat % 64) - 1)) ≠ 0#64) :
    (1 : BitVec 64).toNat = if x.toNat % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
  have hmask : (1 : BitVec 64) <<< (s.toNat % 64) - 1 = (1#64 <<< s) - 1#64 := by
    rw [Nat.mod_eq_of_lt hsLt, BitVec.shiftLeft_eq']; rfl
  have h1 : (x &&& ((1#64 <<< s) - 1#64)) ≠ 0#64 := by rw [← hmask]; exact h
  have h2 : x.toNat % 2 ^ s.toNat ≠ 0 := fun h0 =>
    h1 (BitVec.eq_of_toNat_eq (by rw [bv64_and_mask_toNat x hsLt, h0]; rfl))
  rw [ite_eq_left h2]; rfl

private theorem bv64_mask_z_bit {x s : BitVec 64} (hsLt : s.toNat < 64)
    (h : (x &&& ((1 : BitVec 64) <<< (s.toNat % 64) - 1)) = 0#64) :
    (0 : BitVec 64).toNat = if x.toNat % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
  have hmask : (1 : BitVec 64) <<< (s.toNat % 64) - 1 = (1#64 <<< s) - 1#64 := by
    rw [Nat.mod_eq_of_lt hsLt, BitVec.shiftLeft_eq']; rfl
  have h1 : (x &&& ((1#64 <<< s) - 1#64)) = 0#64 := by rw [← hmask]; exact h
  have h2 : x.toNat % 2 ^ s.toNat = 0 := by
    have := congrArg BitVec.toNat h1; rwa [bv64_and_mask_toNat x hsLt] at this
  rw [ite_eq_right (fun hn => hn h2)]; rfl

private theorem shift128_post_ge64 {plo phi elo ehi s rem_nz r_nz : BitVec 64}
    (hok : Shift128Ok plo phi elo ehi s) (hsGe : 64 ≤ s.toNat) (hsLt : s.toNat < 120)
    (hrem : rem_nz.toNat = if plo ≠ 0#64 ∨ phi.toNat % 2 ^ (s.toNat - 64) ≠ 0 then 1 else 0)
    (hrnz : r_nz.toNat = if elo ≠ 0#64 ∨ ehi.toNat % 2 ^ (s.toNat - 64) ≠ 0 then 1 else 0) :
    Shift128Post plo phi elo ehi s
      (phi >>> ((s - 64).toNat % 64))
      rem_nz
      ((ehi >>> ((s - 64).toNat % 64)) + r_nz) := by
  have hehiLe := hok.ge64 hsGe hsLt
  generalize hs2Def : s.toNat - 64 = s2 at hehiLe hrem hrnz
  have hs2 : (s - 64#64).toNat = s2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ s.toNat; omega), ← hs2Def]; rfl
  have hs2Mod : (s - 64).toNat % 64 = s2 := by
    change (s - 64#64).toNat % 64 = s2
    rw [hs2, Nat.mod_eq_of_lt (by omega)]
  have hsEq : s.toNat = 64 + s2 := by omega
  have hm : (phi >>> ((s - 64).toNat % 64)).toNat =
      (phi.toNat * 2 ^ 64 + plo.toNat) / 2 ^ s.toNat := by
    rw [hs2Mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsEq, u128_div_ge64]
  have hrDiv : (ehi >>> ((s - 64).toNat % 64)).toNat =
      (ehi.toNat * 2 ^ 64 + elo.toNat) / 2 ^ s.toNat := by
    rw [hs2Mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsEq, u128_div_ge64]
  have hmodP := u128_mod_ge64_ne_zero_iff (lo := plo) (hi := phi) (s2 := s2)
  have hmodE := u128_mod_ge64_ne_zero_iff (lo := elo) (hi := ehi) (s2 := s2)
  have hremEq : rem_nz.toNat =
      if (phi.toNat * 2 ^ 64 + plo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
    rw [hrem, hsEq]
    by_cases h : (phi.toNat * 2 ^ 64 + plo.toNat) % 2 ^ (64 + s2) ≠ 0
    · rw [ite_eq_left h, ite_eq_left (hmodP.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hmodP.mpr h'))]
  have hrnzEq : r_nz.toNat =
      if (ehi.toNat * 2 ^ 64 + elo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
    rw [hrnz, hsEq]
    by_cases h : (ehi.toNat * 2 ^ 64 + elo.toNat) % 2 ^ (64 + s2) ≠ 0
    · rw [ite_eq_left h, ite_eq_left (hmodE.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hmodE.mpr h'))]
  have h264 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
  have hrnzLe : r_nz.toNat ≤ 1 := by rw [hrnzEq]; split <;> omega
  have hremLe : rem_nz.toNat ≤ 1 := by rw [hremEq]; split <;> omega
  have hdivLe : (ehi.toNat * 2 ^ 64 + elo.toNat) / 2 ^ s.toNat ≤ 2 ^ 63 := by
    rw [hsEq, u128_div_ge64]; exact hehiLe
  have hrSum : ((ehi >>> ((s - 64).toNat % 64)) + r_nz).toNat =
      (ehi.toNat * 2 ^ 64 + elo.toNat) / 2 ^ s.toNat +
        (if (ehi.toNat * 2 ^ 64 + elo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0) := by
    rw [BitVec.toNat_add, hrDiv, hrnzEq, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hm, hremEq, hrSum, by rw [hrSum]; omega⟩

private theorem shift128_ge64_bit_eq {lo hi v_pmask : BitVec 64} {k : Nat}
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

private theorem bv64_u128_mul2_toNat {lo hi : BitVec 64} (hhi : hi.toNat < 2 ^ 60) :
    let rhi := (hi <<< (1 : Nat)) ||| (lo >>> (63 : Nat))
    let rlo := lo <<< (1 : Nat)
    rhi.toNat ≤ 2 * hi.toNat + 1 ∧
    rhi.toNat * 2 ^ 64 + rlo.toNat = 2 * (hi.toNat * 2 ^ 64 + lo.toNat) := by
  dsimp only
  have hlt := lo.isLt
  have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
  have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hlo63 : (lo >>> (63 : Nat)).toNat = lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi1 : (hi <<< (1 : Nat)).toNat = 2 * hi.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hrhiN :
      ((hi <<< (1 : Nat)) ||| (lo >>> (63 : Nat))).toNat = 2 * hi.toNat + lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_or, hhi1, hlo63, Nat.or_comm, Nat.mul_comm 2 hi.toNat]
    have hbit : lo.toNat / 2 ^ 63 < 2 ^ 1 := by omega
    have h := nat_or_disjoint_shift (a := lo.toNat / 2 ^ 63) (b := hi.toNat) (k := 1) hbit
    simpa [Nat.mul_comm] using h
  have hrloN : (lo <<< (1 : Nat)).toNat = (2 * lo.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hrhiN, hrloN]
  exact ⟨by omega, by omega⟩

/-! ## 1. `brep_fb64_sqr_wp` (fn 15) -/

private structure SqrRawPost (wa : Fb64Word) (mlo mhi rlo rhi exp_adj : BitVec 64) : Prop where
  hrhiLt : rhi.toNat < 2 ^ 60
  hexpAdjB : exp_adj.toInt = -1 ∨ exp_adj.toInt = 0
  henc : ∀ x : CReal, wa.Encloses x →
    CReal.ofRat (dyadicVal (Int.ofNat (mhi.toNat * 2 ^ 64 + mlo.toNat) -
      Int.ofNat (rhi.toNat * 2 ^ 64 + rlo.toNat))
      (wa.exp.toInt + wa.exp.toInt + exp_adj.toInt)) ≤ x * x ∧
    x * x ≤ CReal.ofRat (dyadicVal (Int.ofNat (mhi.toNat * 2 ^ 64 + mlo.toNat) +
      Int.ofNat (rhi.toNat * 2 ^ 64 + rlo.toNat))
      (wa.exp.toInt + wa.exp.toInt + exp_adj.toInt))

private theorem bv64_sqr_exp_sum {ae : BitVec 32} {s exp_adj : BitVec 64}
    (haeB : Int.ofNat ae.toInt.natAbs ≤ fb64MaxExp)
    (hs120 : s.toNat < 120)
    (hadj : exp_adj.toInt = -1 ∨ exp_adj.toInt = 0) :
    let e := BitVec.signExtend 64 ae + BitVec.signExtend 64 ae + s + exp_adj
    e.toInt = ae.toInt + ae.toInt + exp_adj.toInt + Int.ofNat s.toNat ∧
    Int.ofNat e.toInt.natAbs ≤ 2 ^ 40 := by
  dsimp only
  have hmaxE : fb64MaxExp = 536870912 := by decide
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
  rw [hmaxE] at haeB; simp only [Int.ofNat_eq_natCast] at haeB
  have haeI := bv32_sext64_toInt ae
  have hsI : s.toInt = Int.ofNat s.toNat := by
    have h := BitVec.toInt_eq_toNat_cond s
    have hlt : 2 * s.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h
    simpa [Int.ofNat_eq_natCast] using h
  have h1 : (BitVec.signExtend 64 ae + BitVec.signExtend 64 ae).toInt = ae.toInt + ae.toInt := by
    rw [BitVec.toInt_add, haeI, Int.bmod_eq_of_le (by omega) (by omega)]
  have h2 : (BitVec.signExtend 64 ae + BitVec.signExtend 64 ae + s).toInt =
      ae.toInt + ae.toInt + Int.ofNat s.toNat := by
    rw [BitVec.toInt_add, h1, hsI]; simp only [Int.ofNat_eq_natCast]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have h3 : (BitVec.signExtend 64 ae + BitVec.signExtend 64 ae + s + exp_adj).toInt =
      ae.toInt + ae.toInt + exp_adj.toInt + Int.ofNat s.toNat := by
    rw [BitVec.toInt_add, h2]; simp only [Int.ofNat_eq_natCast]
    rcases hadj with ha | ha <;> rw [ha, Int.bmod_eq_of_le (by omega) (by omega)] <;> omega
  exact ⟨h3, by rw [h3]; simp only [Int.ofNat_eq_natCast]; rcases hadj with ha | ha <;> omega⟩

private theorem sqr_gt_raw_post {wa : Fb64Word} {v_ma c1v : BitVec 64}
    (hWfA : wa.Wf) (hfinA : wa.rad_m ≠ fb64IndetRad)
    (hmaEq : v_ma.toNat = wa.mid_m.toInt.natAbs)
    (hgtC : wa.rad_m.toNat < v_ma.toNat)
    (hc1v : c1v = if decide (2 ^ 64 ≤ (v_ma * v_ma).toNat +
      (BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m).toNat)
      then 1#64 else 0#64) :
    SqrRawPost wa
      (v_ma * v_ma + BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m +
        BitVec.ofNat 64 false.toNat)
      (BitVec.ofNat 64 (v_ma.toNat * v_ma.toNat / 2 ^ 64) + c1v)
      ((v_ma * BitVec.setWidth 64 wa.rad_m) <<< (1 : Nat))
      ((BitVec.ofNat 64 (v_ma.toNat * (BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64) <<<
        (1 : Nat)) ||| ((v_ma * BitVec.setWidth 64 wa.rad_m) >>> (63 : Nat)))
      (BitVec.signExtend 64 (0 : BitVec 32)) := by
  have hA' := hWfA.resolve_left hfinA
  have hmaxM : fb64MaxMid = 1152921504606846975 := by decide
  have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
  have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hmA : v_ma.toNat < 2 ^ 60 := by
    have := hA'.1; rw [hmaxM] at this; simp only [Int.ofNat_eq_natCast] at this; omega
  have hraB : wa.rad_m.toNat ≤ 0x3FFFFFFF := by rw [← hmaxR]; exact hA'.2.1
  have hraZ := bv32_zext64_toNat wa.rad_m
  have hr2Eq : (BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m).toNat =
      wa.rad_m.toNat * wa.rad_m.toNat := by
    rw [BitVec.toNat_mul, hraZ, Nat.mod_eq_of_lt]
    have h1 : wa.rad_m.toNat < 2 ^ 30 := by omega
    have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
    have h3 : 2 ^ 30 * 2 ^ 30 < 2 ^ 64 := by decide
    omega
  have hp2 := umul128_hi_lo_eq v_ma v_ma
  have hp2hiLt : (BitVec.ofNat 64 (v_ma.toNat * v_ma.toNat / 2 ^ 64)).toNat < 2 ^ 56 := by
    have h1 := Nat.mul_lt_mul_of_lt_of_lt hmA hmA
    have h2 : 2 ^ 60 * 2 ^ 60 = 2 ^ 56 * 2 ^ 64 := by decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.div_lt_of_lt_mul (by omega)
  have hc1Le : c1v.toNat ≤ 1 := by rw [hc1v]; split <;> decide
  have h256 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
  have hmhiN : (BitVec.ofNat 64 (v_ma.toNat * v_ma.toNat / 2 ^ 64) + c1v).toNat =
      (BitVec.ofNat 64 (v_ma.toNat * v_ma.toNat / 2 ^ 64)).toNat + c1v.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hc1Mul : c1v.toNat * 2 ^ 64 =
      if decide (2 ^ 64 ≤ (v_ma * v_ma).toNat +
        (BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m).toNat)
      then 2 ^ 64 else 0 := by
    rw [hc1v]; split <;> rfl
  have haddC := addc64_false_nat (v_ma * v_ma)
    (BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m)
  have hmloClean : (v_ma * v_ma + BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m +
      BitVec.ofNat 64 false.toNat) =
      v_ma * v_ma + BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m := by
    have h0 : BitVec.ofNat 64 false.toNat = 0#64 := rfl
    rw [h0, BitVec.add_zero]
  have hM_eq : (BitVec.ofNat 64 (v_ma.toNat * v_ma.toNat / 2 ^ 64) + c1v).toNat * 2 ^ 64 +
      (v_ma * v_ma + BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m +
        BitVec.ofNat 64 false.toNat).toNat =
      wa.mid_m.toInt.natAbs * wa.mid_m.toInt.natAbs + wa.rad_m.toNat * wa.rad_m.toNat := by
    rw [hmloClean, hmhiN, Nat.add_mul, hc1Mul, Nat.add_assoc,
      Nat.add_comm (if decide (2 ^ 64 ≤ (v_ma * v_ma).toNat +
        (BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m).toNat) then 2 ^ 64 else 0),
      haddC, ← Nat.add_assoc, hp2, hr2Eq, hmaEq]
  have hmr := umul128_hi_lo_eq v_ma (BitVec.setWidth 64 wa.rad_m)
  have hmrhiLt :
      (BitVec.ofNat 64 (v_ma.toNat * (BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64)).toNat <
      2 ^ 26 := by
    have h1 : (BitVec.setWidth 64 wa.rad_m).toNat < 2 ^ 30 := by omega
    have h2 := Nat.mul_lt_mul_of_lt_of_lt hmA h1
    have h3 : 2 ^ 60 * 2 ^ 30 = 2 ^ 26 * 2 ^ 64 := by decide
    have h4 : 2 ^ 26 < 2 ^ 64 := by decide
    have hdiv : v_ma.toNat * (BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64 < 2 ^ 26 :=
      Nat.div_lt_of_lt_mul (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hdiv
  have h26Lt60 : 2 ^ 26 < 2 ^ 60 := by decide
  have hmul2 := bv64_u128_mul2_toNat
    (lo := v_ma * BitVec.setWidth 64 wa.rad_m)
    (hi := BitVec.ofNat 64 (v_ma.toNat * (BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64))
    (Nat.lt_trans hmrhiLt h26Lt60)
  dsimp only at hmul2
  have hR_eq : ((BitVec.ofNat 64 (v_ma.toNat * (BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64) <<<
      (1 : Nat)) ||| ((v_ma * BitVec.setWidth 64 wa.rad_m) >>> (63 : Nat))).toNat * 2 ^ 64 +
      ((v_ma * BitVec.setWidth 64 wa.rad_m) <<< (1 : Nat)).toNat =
      2 * wa.mid_m.toInt.natAbs * wa.rad_m.toNat := by
    rw [hmul2.2, hmr, hraZ, hmaEq, Nat.mul_assoc]
  have hrhiLt : ((BitVec.ofNat 64 (v_ma.toNat * (BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64) <<<
      (1 : Nat)) ||| ((v_ma * BitVec.setWidth 64 wa.rad_m) >>> (63 : Nat))).toNat < 2 ^ 60 := by
    have h26 : (2 ^ 26 : Nat) = 67108864 := by decide
    have := hmul2.1; omega
  refine ⟨hrhiLt, Or.inr (by decide), fun x hx => ?_⟩
  have hbx := hx.resolve_left hfinA
  have hraw := fb64_sqr_encloses_raw hbx.1 hbx.2
  dsimp only at hraw
  have hnotle : ¬ wa.mid_m.toInt.natAbs ≤ wa.rad_m.toNat := by omega
  rw [ite_eq_right hnotle] at hraw
  have hexp : wa.exp.toInt + wa.exp.toInt + (BitVec.signExtend 64 (0 : BitVec 32)).toInt =
      wa.exp.toInt + wa.exp.toInt := by
    have : (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := by decide
    omega
  rw [hM_eq, hR_eq, hexp]
  exact hraw

public theorem brep_fb64_sqr_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64SqrSpec xs m Q X → Func.wp Γ brep_fb64_sqr.body xs m Q X := by
  dsimp [brep_fb64_sqr]
  rintro ⟨resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨wa, R, ⟨hldAM, hldAR, hldAE, hWfA⟩, hmSlot, hQ⟩
  have hCallIndet :
      wp Γ Q X (.call "brep_fb64_set_indet" (as := [i64]) (bs := []) (Arg.var resPtr, ())
        (fun _ => .ret ())) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' => ?_⟩
    exact hQ w m' hwf (fun x _ => henc (x * x)) hm'
  unfold Func.wp brep_fb64_sqr_body
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAM ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAR ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAE ?_
    fsteps_nogrp
    · tactic => exact hCallIndet
    ftactic =>
      have hfinA : wa.rad_m ≠ fb64IndetRad := hc
      have hA := hWfA.resolve_left hfinA
      have ham63 : wa.mid_m.toInt.natAbs < 2 ^ 63 := by
        have h1 : fb64MaxMid = 1152921504606846975 := by decide
        have h2 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
        have h := hA.1; rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
      obtain ⟨v_ma, hv_ma⟩ :
          ∃ x : BitVec 64, x = if wa.mid_m.toInt < 0 then 0#64 - wa.mid_m else wa.mid_m :=
        ⟨_, rfl⟩
      have hmaEq : v_ma.toNat = wa.mid_m.toInt.natAbs := by
        rw [hv_ma]; exact (bv64_abs_pair wa.mid_m ham63).1
      refine wp_join1_pure v_ma ?_ ?_; rotate_left
    · ftactic => intro Jma hJma
      fsteps
      · tactic =>
          have heq : v_ma = 0#64 - wa.mid_m :=
            hv_ma.trans (ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc))
          rw [heq] at hJma; simpa using hJma
      · tactic =>
          have hnlt : ¬ wa.mid_m.toInt < 0 := fun h =>
            absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          have heq : v_ma = wa.mid_m := hv_ma.trans (ite_eq_right hnlt)
          rw [heq] at hJma; simpa using hJma
    ftactic =>
      intro _
      refine FC.Ext.wp_join_same
        (fun xs => SqrRawPost wa xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1) ?_ ?_; rotate_left
    · ftactic => intro Jraw hJraw
      fsteps_nogrp
      · tactic =>
          have hA' := hWfA.resolve_left hfinA
          have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
          have hraB : wa.rad_m.toNat ≤ 0x3FFFFFFF := by rw [← hmaxR]; exact hA'.2.1
          have hraZ := bv32_zext64_toNat wa.rad_m
          have hleN : v_ma.toNat ≤ wa.rad_m.toNat := by
            have hmod : wa.rad_m.toNat % 2 ^ 64 = wa.rad_m.toNat :=
              Nat.mod_eq_of_lt (Nat.lt_trans wa.rad_m.isLt (show 2 ^ 32 < 2 ^ 64 by decide))
            omega
          have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
          have hhiN : (v_ma + BitVec.setWidth 64 wa.rad_m).toNat = v_ma.toNat + wa.rad_m.toNat := by
            rw [BitVec.toNat_add, hraZ, Nat.mod_eq_of_lt (by omega)]
          have hmulEq :=
            umul128_hi_lo_eq (v_ma + BitVec.setWidth 64 wa.rad_m)
              (v_ma + BitVec.setWidth 64 wa.rad_m)
          have hrhi0 : (BitVec.ofNat 64 ((v_ma + BitVec.setWidth 64 wa.rad_m).toNat *
              (v_ma + BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64)).toNat < 2 ^ 60 := by
            have hlt1 : (v_ma + BitVec.setWidth 64 wa.rad_m).toNat < 2 ^ 31 := by omega
            have hlt2 : (v_ma + BitVec.setWidth 64 wa.rad_m).toNat *
                (v_ma + BitVec.setWidth 64 wa.rad_m).toNat < 2 ^ 64 := by
              have h1 := Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt1
              have h2 : 2 ^ 31 * 2 ^ 31 < 2 ^ 64 := by decide
              omega
            rw [Nat.div_eq_of_lt hlt2]; decide
          refine ⟨hrhi0, Or.inl (by decide), fun x hx => ?_⟩
          have hbx := hx.resolve_left hfinA
          have hraw := fb64_sqr_encloses_raw hbx.1 hbx.2
          dsimp only at hraw
          have hleM : wa.mid_m.toInt.natAbs ≤ wa.rad_m.toNat := by omega
          rw [ite_eq_left hleM] at hraw
          have hexp : wa.exp.toInt + wa.exp.toInt +
              (BitVec.signExtend 64 (-1 : BitVec 32)).toInt = wa.exp.toInt + wa.exp.toInt - 1 := by
            have : (BitVec.signExtend 64 (-1 : BitVec 32)).toInt = -1 := by decide
            omega
          rw [hmulEq, hhiN, hmaEq, hexp]
          exact hraw
      · ftactic =>
          have hgtC : wa.rad_m.toNat < v_ma.toNat := by
            have hraZ := bv32_zext64_toNat wa.rad_m; omega
          obtain ⟨c1v, hc1v⟩ : ∃ x : BitVec 64,
              x = if decide (2 ^ 64 ≤ (v_ma * v_ma).toNat +
                (BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wa.rad_m).toNat)
                then 1#64 else 0#64 := ⟨_, rfl⟩
          refine wp_join1_pure c1v ?_ ?_; rotate_left
        · ftactic => intro Jc1 hJc1
          fsteps
          · tactic =>
              have heq : c1v = 1#64 := hc1v.trans (ite_eq_left (by
                simpa [BitVec.toNat_mul, bv32_zext64_toNat,
                  Nat.mod_eq_of_lt (Nat.lt_trans wa.rad_m.isLt (show 2 ^ 32 < 2 ^ 64 by decide))]
                  using hc))
              rw [heq] at hJc1; simpa using hJc1
          · tactic =>
              have heq : c1v = 0#64 := hc1v.trans (ite_eq_right (by
                simpa [BitVec.toNat_mul, bv32_zext64_toNat,
                  Nat.mod_eq_of_lt (Nat.lt_trans wa.rad_m.isLt (show 2 ^ 32 < 2 ^ 64 by decide))]
                  using hc))
              rw [heq] at hJc1; simpa using hJc1
        ftactic => intro _
        fsteps
        tactic => exact sqr_gt_raw_post hWfA hfinA hmaEq hgtC hc1v
    ftactic =>
      intro _ ⟨mlo, mhi, rlo, rhi, exp_adj, ⟨⟩⟩ hRaw
      dsimp only at hRaw
      obtain ⟨hrhiLt, hexpAdjB, hRawEnc⟩ := hRaw
      clear hmaEq hv_ma v_ma ham63
      refine FC.Ext.wp_join_same
        (fun xs => mhi ≠ 0#64 → 68 - mhi.clz.toNat ≤ xs.1.toNat) ?_ ?_; rotate_left
    · ftactic => intro Jsp hJsp
      fsteps
      · tactic =>
          intro h; have hclz := (bv64_clz_lt_64 h).1
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change mhi.clz.toNat ≤ 68; omega)]
          exact Nat.le_refl _
      · tactic => intro h; exact False.elim (h (by assumption))
      · tactic => intro h; exact False.elim (h (by assumption))
    ftactic => intro _ ⟨sP, ⟨⟩⟩ hsP; dsimp only at hsP
    fsteps_nogrp
    ftactic =>
      refine FC.Ext.wp_join_same
        (fun xs => rhi ≠ 0#64 → 98 - rhi.clz.toNat ≤ xs.1.toNat) ?_ ?_; rotate_left
    · ftactic => intro Jse hJse
      fsteps
      · tactic =>
          intro h; have hclz := (bv64_clz_lt_64 h).1
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change rhi.clz.toNat ≤ 98; omega)]
          exact Nat.le_refl _
      · tactic => intro h; exact False.elim (h (by assumption))
      · tactic => intro h; exact False.elim (h (by assumption))
    ftactic => intro _ ⟨sE, ⟨⟩⟩ hsE; dsimp only at hsE
    fsteps_nogrp
    ftactic =>
      refine FC.Ext.wp_join_same (fun xs => Shift128Ok mlo mhi rlo rhi xs.1) ?_ ?_; rotate_left
    · ftactic => intro Jmax hJmax
      fsteps
      · tactic =>
          exact shift128_of_clz hrhiLt (fun h => Nat.le_trans (hsP h) (Nat.le_of_lt hc)) hsE
      · tactic =>
          exact shift128_of_clz hrhiLt hsP (fun h => Nat.le_trans (hsE h) (by omega))
    ftactic => intro _ ⟨s, ⟨⟩⟩ hsOk; dsimp only at hsOk
    fsteps_nogrp
    · tactic => exact hCallIndet
    ftactic =>
      have hs120 : s.toNat < 120 := by
        have h120 : (120 : BitVec 64).toNat = 120 := rfl; rw [h120] at hc; omega
      refine FC.Ext.wp_join_same
        (fun xs => Shift128Post mlo mhi rlo rhi s xs.1 xs.2.1 xs.2.2.1) ?_ ?_; rotate_left
    · ftactic => intro Jsh hJsh
      fsteps_nogrp
      · tactic => exact shift128_post_zero hsOk hc
      · ftactic =>
          have hsNe0 : s ≠ 0#64 := hc
          have hsPos : 0 < s.toNat :=
            Nat.pos_of_ne_zero fun h0 => hsNe0 (BitVec.eq_of_toNat_eq h0)
          refine FC.Ext.wp_join_same
            (fun xs => Shift128Post mlo mhi rlo rhi s xs.1 xs.2.1 xs.2.2.1)
            (fun _ _ h => hJsh _ h) ?_
          intro Jsh2 hJsh2
        fsteps_nogrp
        · ftactic =>
            have hsLt64 : s.toNat < 64 := by
              have h64 : (64 : BitVec 64).toNat = 64 := rfl; rw [h64] at hc; exact hc
          fsteps
          · tactic =>
              rename_i hremC
              exact shift128_post_lt64 hsOk hsPos hsLt64
                (bv64_mask_nz_bit hsLt64 hremC) (bv64_mask_nz_bit hsLt64 hc)
          · tactic =>
              rename_i hremC
              exact shift128_post_lt64 hsOk hsPos hsLt64
                (bv64_mask_nz_bit hsLt64 hremC) (bv64_mask_z_bit hsLt64 hc)
          · tactic =>
              rename_i hremC
              exact shift128_post_lt64 hsOk hsPos hsLt64
                (bv64_mask_z_bit hsLt64 hremC) (bv64_mask_nz_bit hsLt64 hc)
          · tactic =>
              rename_i hremC
              exact shift128_post_lt64 hsOk hsPos hsLt64
                (bv64_mask_z_bit hsLt64 hremC) (bv64_mask_z_bit hsLt64 hc)
        · ftactic =>
            have hsGe64 : 64 ≤ s.toNat := by
              have h64 : (64 : BitVec 64).toNat = 64 := rfl; rw [h64] at hc; omega
            have hs2Eq : (s - 64#64).toNat = s.toNat - 64 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ s.toNat; omega)]; rfl
            have hs2Lt64 : (s - 64#64).toNat < 64 := by omega
            obtain ⟨v_pmask, hv_pmask⟩ : ∃ x : BitVec 64,
                x = if 0 < (s - 64#64).toNat then (1#64 <<< (s - 64#64)) - 1#64 else 0#64 :=
              ⟨_, rfl⟩
            have hpmaskAnd : ∀ x : BitVec 64,
                (x &&& v_pmask).toNat = x.toNat % 2 ^ (s.toNat - 64) := by
              intro x; rw [hv_pmask]
              by_cases hpos : 0 < (s - 64#64).toNat
              · rw [ite_eq_left hpos, bv64_and_mask_toNat x hs2Lt64, hs2Eq]
              · rw [ite_eq_right hpos]
                have h0 : s.toNat - 64 = 0 := by omega
                rw [h0]; simp [Nat.mod_one]
            refine wp_join1_pure v_pmask ?_ ?_; rotate_left
          · ftactic =>
              intro Jpm hJpm
              have hs2Mod : (s - 64#64).toNat % 64 = (s - 64#64).toNat :=
                Nat.mod_eq_of_lt hs2Lt64
            fsteps
            · tactic =>
                have hpos : 0 < (s - 64#64).toNat := by
                  have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hc; exact hc
                have heq : v_pmask = (1#64 <<< (s - 64#64)) - 1#64 :=
                  hv_pmask.trans (ite_eq_left hpos)
                have hsh : (1 : BitVec 64) <<< ((s - 64).toNat % 64) - 1 =
                    (1#64 <<< (s - 64#64)) - 1#64 := by
                  change (1#64 <<< ((s - 64#64).toNat % 64)) - 1#64 = _
                  rw [hs2Mod, BitVec.shiftLeft_eq']
                rw [heq, ← hsh] at hJpm; exact hJpm
            · tactic =>
                have hnot : ¬ 0 < (s - 64#64).toNat := by
                  have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hc; exact hc
                have heq : v_pmask = 0#64 := hv_pmask.trans (ite_eq_right hnot)
                rw [heq] at hJpm; exact hJpm
          ftactic =>
            intro _
            obtain ⟨v_rem, hv_rem⟩ : ∃ x : BitVec 64,
                x = if mlo ≠ 0#64 ∨ (mhi &&& v_pmask) ≠ 0#64 then 1#64 else 0#64 := ⟨_, rfl⟩
            obtain ⟨v_rnz, hv_rnz⟩ : ∃ x : BitVec 64,
                x = if rlo ≠ 0#64 ∨ (rhi &&& v_pmask) ≠ 0#64 then 1#64 else 0#64 := ⟨_, rfl⟩
          fsteps_nogrp
          ftactic => refine wp_join1_pure v_rem ?_ ?_; rotate_left
          · ftactic => intro Jrem hJrem
            fsteps
            · tactic =>
                have heq : v_rem = 1#64 := hv_rem.trans (ite_eq_left (Or.inl hc))
                rw [heq] at hJrem; simpa using hJrem
            · tactic =>
                have heq : v_rem = 1#64 := hv_rem.trans (ite_eq_left (Or.inr hc))
                rw [heq] at hJrem; simpa using hJrem
            · tactic =>
                rename_i hmlo0
                have h : ¬ (mlo ≠ 0#64 ∨ (mhi &&& v_pmask) ≠ 0#64) := fun h' =>
                  h'.elim (fun h1 => h1 hmlo0) (fun h2 => h2 hc)
                have heq : v_rem = 0#64 := hv_rem.trans (ite_eq_right h)
                rw [heq] at hJrem; simpa using hJrem
          ftactic => intro _
          fsteps_nogrp
          ftactic => refine wp_join1_pure v_rnz ?_ ?_; rotate_left
          · ftactic => intro Jrnz hJrnz
            fsteps
            · tactic =>
                have heq : v_rnz = 1#64 := hv_rnz.trans (ite_eq_left (Or.inl hc))
                rw [heq] at hJrnz; simpa using hJrnz
            · tactic =>
                have heq : v_rnz = 1#64 := hv_rnz.trans (ite_eq_left (Or.inr hc))
                rw [heq] at hJrnz; simpa using hJrnz
            · tactic =>
                rename_i hrlo0
                have h : ¬ (rlo ≠ 0#64 ∨ (rhi &&& v_pmask) ≠ 0#64) := fun h' =>
                  h'.elim (fun h1 => h1 hrlo0) (fun h2 => h2 hc)
                have heq : v_rnz = 0#64 := hv_rnz.trans (ite_eq_right h)
                rw [heq] at hJrnz; simpa using hJrnz
          ftactic => intro _
          fsteps
          tactic =>
            exact shift128_post_ge64 hsOk hsGe64 hs120
              (by rw [hv_rem]; exact shift128_ge64_bit_eq (hpmaskAnd mhi))
              (by rw [hv_rnz]; exact shift128_ge64_bit_eq (hpmaskAnd rhi))
    ftactic =>
      intro _ ⟨m_out, rem_nz, r_out, ⟨⟩⟩ hPost
      dsimp only at hPost
      obtain ⟨hmOut, hremOut, hrOut, hrNoOv⟩ := hPost
    fsteps_nogrp
    tactic =>
      have hexpSqr := bv64_sqr_exp_sum (hWfA.resolve_left hfinA).2.2 hs120 hexpAdjB
      dsimp only at hexpSqr
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hPack _ m _ X ⟨R, hexpSqr.2, hmSlot, fun w m' hwf henc hm' => ?_⟩
      refine hQ w m' hwf (fun x hx => ?_) hm'
      have hraw := hRawEnc x hx
      have hsplit := fb64_encloses_of_shift_up_split_ceil
        (x := x * x) (neg := false)
        (am := mhi.toNat * 2 ^ 64 + mlo.toNat)
        (rad := rhi.toNat * 2 ^ 64 + rlo.toNat)
        (s := s.toNat) (e := wa.exp.toInt + wa.exp.toInt + exp_adj.toInt)
        (by simpa using hraw.1)
        (by simpa using hraw.2)
      dsimp only at hsplit
      have hradTot : (r_out + rem_nz).toNat =
          ((rhi.toNat * 2 ^ 64 + rlo.toNat) / 2 ^ s.toNat +
            if (rhi.toNat * 2 ^ 64 + rlo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0) +
          if (mhi.toNat * 2 ^ 64 + mlo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hrNoOv, hrOut, hremOut]
      refine henc (x * x) ?_ ?_
      · rw [hmOut, hradTot, hexpSqr.1]; simpa using hsplit.1
      · rw [hmOut, hradTot, hexpSqr.1]; simpa using hsplit.2

/-! ## 2. `brep_fb64_from_key_interval_wp` (fn 16) -/

private theorem fb64WordAt_to_slot {p : BitVec 64} {w : Fb64Word} {m : Mem 64}
    (h : Fb64WordAt p w m) : Fb64Slot p m :=
  ⟨w.mid_m, w.rad_m, w.exp, h⟩

private theorem fb64WordAt_reads {p : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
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

private theorem fb64ArraySlot4_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64ArraySlot p 4 ⋆ R) m) :
    (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆ Fb64Slot (p + 32#64) ⋆ Fb64Slot (p + 48#64) ⋆ R) m := by
  have h16 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have h48 : p + 16#64 + 16#64 + 16#64 = p + 48#64 := by bv_omega
  unfold Fb64ArraySlot Fb64ArraySlot Fb64ArraySlot Fb64ArraySlot Fb64ArraySlot at h
  rw [h48, h16] at h
  fperm h

private theorem fb64ArraySlot4_repack {p : BitVec 64} {w0 w1 w2 w3 : Fb64Word}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64WordAt p w0 ⋆ Fb64WordAt (p + 16#64) w1 ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64WordAt (p + 48#64) w3 ⋆ R) m) :
    (Fb64ArraySlot p 4 ⋆ R) m := by
  have h16 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have h48 : p + 16#64 + 16#64 + 16#64 = p + 48#64 := by bv_omega
  have h0' : (Fb64WordAt p w0 ⋆ (Fb64WordAt (p + 16#64) w1 ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64WordAt (p + 48#64) w3 ⋆ R)) m := by fperm h
  have h0 : (Fb64Slot p ⋆ (Fb64WordAt (p + 16#64) w1 ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64WordAt (p + 48#64) w3 ⋆ R)) m :=
    sep_mono (fun _ hx => fb64WordAt_to_slot hx) h0'
  have h1' : (Fb64WordAt (p + 16#64) w1 ⋆ (Fb64Slot p ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64WordAt (p + 48#64) w3 ⋆ R)) m := by fperm h0
  have h1 : (Fb64Slot (p + 16#64) ⋆ (Fb64Slot p ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64WordAt (p + 48#64) w3 ⋆ R)) m :=
    sep_mono (fun _ hx => fb64WordAt_to_slot hx) h1'
  have h2' : (Fb64WordAt (p + 32#64) w2 ⋆ (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆
      Fb64WordAt (p + 48#64) w3 ⋆ R)) m := by fperm h1
  have h2 : (Fb64Slot (p + 32#64) ⋆ (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆
      Fb64WordAt (p + 48#64) w3 ⋆ R)) m :=
    sep_mono (fun _ hx => fb64WordAt_to_slot hx) h2'
  have h3' : (Fb64WordAt (p + 48#64) w3 ⋆ (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆
      Fb64Slot (p + 32#64) ⋆ R)) m := by fperm h2
  have hS : (Fb64Slot (p + 48#64) ⋆ (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆
      Fb64Slot (p + 32#64) ⋆ R)) m :=
    sep_mono (fun _ hx => fb64WordAt_to_slot hx) h3'
  unfold Fb64ArraySlot Fb64ArraySlot Fb64ArraySlot Fb64ArraySlot Fb64ArraySlot
  rw [h48, h16]
  fperm hS

private theorem dyadic_add_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e + dyadicVal m2 e = dyadicVal (m1 + m2) e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_add]; grind

private theorem dyadic_sub_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e - dyadicVal m2 e = dyadicVal (m1 - m2) e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_sub]; grind

private theorem dyadic_neg_mant (m e : Int) :
    dyadicVal (-m) e = -dyadicVal m e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_neg]; grind

private theorem dyadic_mono_mant {m1 m2 : Int} (h : m1 ≤ m2) (e : Int) :
    dyadicVal m1 e ≤ dyadicVal m2 e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h)
    (Rat.le_of_lt (Rat.zpow_pos (by decide)))

private theorem dyadic_mono_exp {m : Int} (hm : 0 ≤ m) {e1 e2 : Int} (he : e1 ≤ e2) :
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

private theorem dyadic_shift_int (m : Int) (s : Nat) (e : Int) :
    dyadicVal (m * ((2 ^ s : Nat) : Int)) e = dyadicVal m (e + (s : Int)) := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  rw [h2, ← Rat.zpow_natCast, Rat.zpow_add (by decide)]
  grind

private theorem dyadic_le_one_of_gap61 {m : Int} {e1 e2 : Int}
    (hm : m ≤ ((2 ^ 61 : Nat) : Int)) (hgap : e1 + 61 ≤ e2) :
    dyadicVal m e1 ≤ dyadicVal 1 e2 := by
  have h1 := dyadic_mono_mant hm e1
  have h2 : dyadicVal ((2 ^ 61 : Nat) : Int) e1 = dyadicVal 1 (e1 + 61) := by
    simpa [Int.one_mul] using dyadic_shift_int 1 61 e1
  rw [h2] at h1
  exact Rat.le_trans h1 (dyadic_mono_exp (by omega) hgap)

private theorem dyadic_neg_one_le_of_gap61 {m : Int} {e1 e2 : Int}
    (hm : -((2 ^ 61 : Nat) : Int) ≤ m) (hgap : e1 + 61 ≤ e2) :
    dyadicVal (-1) e2 ≤ dyadicVal m e1 := by
  have h1 := dyadic_le_one_of_gap61 (m := -m) (by omega) hgap
  rw [dyadic_neg_mant] at h1
  rw [dyadic_neg_mant]
  grind

private theorem dyadic_ceil_shift_le {hr d : Nat} {de emax : Int}
    (hexp : de + (d : Int) = emax) :
    dyadicVal (Int.ofNat hr) de ≤
      dyadicVal (Int.ofNat (hr / 2 ^ d + if hr % 2 ^ d ≠ 0 then 1 else 0)) emax := by
  have hpow : 0 < 2 ^ d := Nat.two_pow_pos d
  have hdiv := Nat.div_add_mod hr (2 ^ d)
  rw [Nat.mul_comm] at hdiv
  have hmod := Nat.mod_lt hr hpow
  have hleNat : hr ≤ (hr / 2 ^ d + if hr % 2 ^ d ≠ 0 then 1 else 0) * 2 ^ d := by
    split <;> rw [Nat.add_mul] <;> omega
  have hleInt : (hr : Int) ≤
      ((hr / 2 ^ d + if hr % 2 ^ d ≠ 0 then 1 else 0 : Nat) : Int) * ((2 ^ d : Nat) : Int) := by
    simpa [Int.natCast_mul] using Int.ofNat_le.mpr hleNat
  have h1 := dyadic_mono_mant hleInt de
  rw [dyadic_shift_int, hexp] at h1
  simpa [Int.ofNat_eq_natCast] using h1

private theorem fb64_encloses_of_point {w : Fb64Word} {a x : CReal}
    (hw : w.Encloses a) (hlo : a ≤ x) (hhi : x ≤ a) : w.Encloses x := by
  rcases hw with hind | ⟨h1, h2⟩
  · exact Or.inl hind
  · exact Or.inr ⟨CReal.le_trans h1 hlo, CReal.le_trans hhi h2⟩

private theorem from_key_sym_bounds {loK hiK : BitVec 64} {w2 w3 : Fb64Word}
    {v_sm hr0 de : BitVec 64} {x : CReal}
    (hfin2 : w2.rad_m ≠ fb64IndetRad) (hfin3 : w3.rad_m ≠ fb64IndetRad)
    (hencSum : w2.Encloses (CReal.ofRat (keyToRat loK) + CReal.ofRat (keyToRat hiK)))
    (hencDiff : w3.Encloses (CReal.ofRat (keyToRat hiK) - CReal.ofRat (keyToRat loK)))
    (hsmEq : v_sm.toNat = w2.mid_m.toInt.natAbs)
    (hsm0 : v_sm = 0#64) (hsr0 : BitVec.setWidth 64 w2.rad_m = 0#64)
    (hhr0Eq : hr0.toNat = w3.mid_m.toInt.natAbs + w3.rad_m.toNat)
    (hdeI : de.toInt = w3.exp.toInt - 1)
    (hxlo : CReal.ofRat (keyToRat loK) ≤ x) (hxhi : x ≤ CReal.ofRat (keyToRat hiK)) :
    let m0 : Int := if (0 : BitVec 64) ≠ 0#64 then -(Int.ofNat (0 : BitVec 64).toNat)
      else Int.ofNat (0 : BitVec 64).toNat
    CReal.ofRat (dyadicVal (m0 - Int.ofNat hr0.toNat) de.toInt) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (m0 + Int.ofNat hr0.toNat) de.toInt) := by
  dsimp only
  have hS := hencSum.resolve_left hfin2
  have hD := hencDiff.resolve_left hfin3
  have hraw := fb64_from_key_interval_encloses_raw hxlo hxhi hS.1 hS.2 hD.2
  dsimp only at hraw
  have hm2z : w2.mid_m.toInt = 0 := by
    have h0 : v_sm.toNat = 0 := by rw [hsm0]; rfl
    omega
  have hr2z : w2.rad_m.toNat = 0 := by
    have h0 : (BitVec.setWidth 64 w2.rad_m).toNat = 0 := by rw [hsr0]; rfl
    rw [bv32_zext64_toNat] at h0; exact h0
  have h0m : (if (0 : BitVec 64) ≠ 0#64 then -(Int.ofNat (0 : BitVec 64).toNat)
      else Int.ofNat (0 : BitVec 64).toNat) = 0 := by decide
  rw [h0m, hhr0Eq, hdeI]
  rw [hm2z, hr2z] at hraw
  have hz1 : dyadicVal (0 - Int.ofNat 0) (w2.exp.toInt - 1) = 0 := by
    change dyadicVal 0 (w2.exp.toInt - 1) = 0; exact dyadicVal_zero _
  have hz2 : dyadicVal (0 + Int.ofNat 0) (w2.exp.toInt - 1) = 0 := by
    change dyadicVal 0 (w2.exp.toInt - 1) = 0; exact dyadicVal_zero _
  rw [hz1, hz2] at hraw
  have hloEq : dyadicVal (0 - Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat))
      (w3.exp.toInt - 1) =
      0 - dyadicVal (Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat)) (w3.exp.toInt - 1) := by
    rw [← dyadic_sub_same_exp, dyadicVal_zero]
  have hhiEq : dyadicVal (0 + Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat))
      (w3.exp.toInt - 1) =
      0 + dyadicVal (Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat)) (w3.exp.toInt - 1) := by
    simp only [Int.zero_add, Rat.zero_add]
  rw [hloEq, hhiEq]; exact hraw

private theorem from_key_far_bounds {loK hiK : BitVec 64} {w2 w3 : Fb64Word}
    {hr0 de : BitVec 64} {x : CReal}
    (hwf2 : w2.Wf) (hfin2 : w2.rad_m ≠ fb64IndetRad) (hfin3 : w3.rad_m ≠ fb64IndetRad)
    (hencSum : w2.Encloses (CReal.ofRat (keyToRat loK) + CReal.ofRat (keyToRat hiK)))
    (hencDiff : w3.Encloses (CReal.ofRat (keyToRat hiK) - CReal.ofRat (keyToRat loK)))
    (hgapDe : (w2.exp.toInt - 1) + 61 ≤ w3.exp.toInt - 1)
    (hhr0Eq : hr0.toNat = w3.mid_m.toInt.natAbs + w3.rad_m.toNat)
    (hhr1N : (hr0 + (1 : BitVec 64)).toNat = hr0.toNat + 1)
    (hdeI : de.toInt = w3.exp.toInt - 1)
    (hxlo : CReal.ofRat (keyToRat loK) ≤ x) (hxhi : x ≤ CReal.ofRat (keyToRat hiK)) :
    let m0 : Int := if (0 : BitVec 64) ≠ 0#64 then -(Int.ofNat (0 : BitVec 64).toNat)
      else Int.ofNat (0 : BitVec 64).toNat
    CReal.ofRat (dyadicVal (m0 - Int.ofNat (hr0 + (1 : BitVec 64)).toNat) de.toInt) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (m0 + Int.ofNat (hr0 + (1 : BitVec 64)).toNat) de.toInt) := by
  dsimp only
  have hS := hencSum.resolve_left hfin2
  have hD := hencDiff.resolve_left hfin3
  have hraw := fb64_from_key_interval_encloses_raw hxlo hxhi hS.1 hS.2 hD.2
  dsimp only at hraw
  have hW2' := hwf2.resolve_left hfin2
  have hmaxM : fb64MaxMid = 1152921504606846975 := by decide
  have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
  have h261I : ((2 ^ 61 : Nat) : Int) = 2305843009213693952 := by decide
  have hm2 := hW2'.1; rw [hmaxM] at hm2; simp only [Int.ofNat_eq_natCast] at hm2
  have hr2 := hW2'.2.1; rw [hmaxR] at hr2
  have hsumUb : dyadicVal (w2.mid_m.toInt + Int.ofNat w2.rad_m.toNat) (w2.exp.toInt - 1) ≤
      dyadicVal 1 (w3.exp.toInt - 1) :=
    dyadic_le_one_of_gap61 (by simp only [Int.ofNat_eq_natCast]; omega) hgapDe
  have hsumLb : dyadicVal (-1) (w3.exp.toInt - 1) ≤
      dyadicVal (w2.mid_m.toInt - Int.ofNat w2.rad_m.toNat) (w2.exp.toInt - 1) :=
    dyadic_neg_one_le_of_gap61 (by simp only [Int.ofNat_eq_natCast]; omega) hgapDe
  have h0 : (if (0 : BitVec 64) ≠ 0#64 then -(Int.ofNat (0 : BitVec 64).toNat)
      else Int.ofNat (0 : BitVec 64).toNat) = 0 := by decide
  constructor
  · refine CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr ?_) hraw.1
    rw [h0, hhr1N, hhr0Eq, hdeI]
    have heq : dyadicVal (0 - Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat + 1))
        (w3.exp.toInt - 1) =
        dyadicVal (-1) (w3.exp.toInt - 1) -
          dyadicVal (Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat)) (w3.exp.toInt - 1) := by
      rw [dyadic_sub_same_exp]; congr 1; simp only [Int.ofNat_eq_natCast]; omega
    rw [heq]; grind
  · refine CReal.le_trans hraw.2 ((CReal.ofRat_le_iff _ _).mpr ?_)
    rw [h0, hhr1N, hhr0Eq, hdeI]
    have heq : dyadicVal (0 + Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat + 1))
        (w3.exp.toInt - 1) =
        dyadicVal 1 (w3.exp.toInt - 1) +
          dyadicVal (Int.ofNat (w3.mid_m.toInt.natAbs + w3.rad_m.toNat)) (w3.exp.toInt - 1) := by
      rw [dyadic_add_same_exp]; congr 1; simp only [Int.ofNat_eq_natCast]; omega
    rw [heq]; grind

private structure ShiftSmSrPost (w2 : Fb64Word) (sneg emax sm' sr' : BitVec 64) : Prop where
  hsrLt : sr'.toNat < 2 ^ 32
  hlo : dyadicVal ((if sneg ≠ 0#64 then -(Int.ofNat sm'.toNat) else Int.ofNat sm'.toNat) -
      Int.ofNat sr'.toNat) emax.toInt ≤
      dyadicVal (w2.mid_m.toInt - Int.ofNat w2.rad_m.toNat) (w2.exp.toInt - 1)
  hhi : dyadicVal (w2.mid_m.toInt + Int.ofNat w2.rad_m.toNat) (w2.exp.toInt - 1) ≤
      dyadicVal ((if sneg ≠ 0#64 then -(Int.ofNat sm'.toNat) else Int.ofNat sm'.toNat) +
      Int.ofNat sr'.toNat) emax.toInt

private theorem shiftSmSr_pos_step {w2 : Fb64Word} {v_sneg v_sm v_emax se rnz : BitVec 64}
    (hr2B : (BitVec.setWidth 64 w2.rad_m).toNat ≤ 2 ^ 30)
    (hsmSign : (if v_sneg ≠ 0#64 then -(Int.ofNat v_sm.toNat) else Int.ofNat v_sm.toNat) =
      w2.mid_m.toInt)
    (hdsPos : 0 < (v_emax - se).toNat) (hdsLt64 : (v_emax - se).toNat < 64)
    (hdsExp : (w2.exp.toInt - 1) + Int.ofNat (v_emax - se).toNat = v_emax.toInt)
    (hrnz : rnz = if ((((BitVec.setWidth 64 w2.rad_m) &&& ((1#64 <<< (v_emax - se)) - 1#64)) +
        (v_sm &&& ((1#64 <<< (v_emax - se)) - 1#64))) &&&
        ((1#64 <<< (v_emax - se)) - 1#64)) ≠ 0#64 then 1#64 else 0#64) :
    let d := v_emax - se
    let mask := (1 : BitVec 64) <<< (d.toNat % 64) - 1
    ShiftSmSrPost w2 v_sneg v_emax (v_sm >>> (d.toNat % 64))
      ((BitVec.setWidth 64 w2.rad_m >>> (d.toNat % 64)) +
       (((BitVec.setWidth 64 w2.rad_m &&& mask) + (v_sm &&& mask)) >>> (d.toNat % 64)) + rnz) := by
  dsimp only
  let d := v_emax - se
  have hmaskDef : (1 : BitVec 64) <<< (d.toNat % 64) - 1 = (1#64 <<< d) - 1#64 := by
    rw [Nat.mod_eq_of_lt hdsLt64, BitVec.shiftLeft_eq']; rfl
  have hstep := bv64_shift_ceil_step v_sm (BitVec.setWidth 64 w2.rad_m) d hdsPos hdsLt64
  dsimp only at hstep
  have hshM : (v_sm >>> (d.toNat % 64)).toNat = v_sm.toNat / 2 ^ d.toNat := by
    rw [Nat.mod_eq_of_lt hdsLt64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hrEq' : ((BitVec.setWidth 64 w2.rad_m >>> (d.toNat % 64)) +
      ((((BitVec.setWidth 64 w2.rad_m) &&& ((1 : BitVec 64) <<< (d.toNat % 64) - 1)) +
        (v_sm &&& ((1 : BitVec 64) <<< (d.toNat % 64) - 1))) >>> (d.toNat % 64)) + rnz).toNat =
      w2.rad_m.toNat / 2 ^ d.toNat +
        (w2.rad_m.toNat % 2 ^ d.toNat + v_sm.toNat % 2 ^ d.toNat) / 2 ^ d.toNat +
        if (w2.rad_m.toNat % 2 ^ d.toNat + v_sm.toNat % 2 ^ d.toNat) % 2 ^ d.toNat ≠ 0
          then 1 else 0 := by
    have h2 := hstep.2.1
    rw [hmaskDef, Nat.mod_eq_of_lt hdsLt64, hrnz]
    rw [show BitVec.setWidth 64 w2.rad_m >>> d.toNat =
        BitVec.setWidth 64 w2.rad_m >>> d from (BitVec.ushiftRight_eq' ..).symm]
    rw [show (((BitVec.setWidth 64 w2.rad_m) &&& (1#64 <<< d - 1#64)) +
        (v_sm &&& (1#64 <<< d - 1#64))) >>> d.toNat =
        (((BitVec.setWidth 64 w2.rad_m) &&& (1#64 <<< d - 1#64)) +
        (v_sm &&& (1#64 <<< d - 1#64))) >>> d from (BitVec.ushiftRight_eq' ..).symm]
    rw [bv32_zext64_toNat] at h2
    exact h2
  have hrBound : ((BitVec.setWidth 64 w2.rad_m >>> (d.toNat % 64)) +
      ((((BitVec.setWidth 64 w2.rad_m) &&& ((1 : BitVec 64) <<< (d.toNat % 64) - 1)) +
        (v_sm &&& ((1 : BitVec 64) <<< (d.toNat % 64) - 1))) >>> (d.toNat % 64)) +
      rnz).toNat < 2 ^ 32 := by
    rw [hrEq']
    have hpow := Nat.two_pow_pos d.toNat
    have h1 := Nat.div_le_self w2.rad_m.toNat (2 ^ d.toNat)
    have h2 : (w2.rad_m.toNat % 2 ^ d.toNat + v_sm.toNat % 2 ^ d.toNat) / 2 ^ d.toNat ≤ 1 := by
      have ha := Nat.mod_lt w2.rad_m.toNat hpow
      have hb := Nat.mod_lt v_sm.toNat hpow
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have h3 : w2.rad_m.toNat ≤ 2 ^ 30 := by rw [← bv32_zext64_toNat]; exact hr2B
    split <;> omega
  have hceil := fb64_encloses_of_shift_up_ceil
    (x := CReal.ofRat (dyadicVal (w2.mid_m.toInt - Int.ofNat w2.rad_m.toNat) (w2.exp.toInt - 1)))
    (neg := decide (v_sneg ≠ 0#64)) (am := v_sm.toNat) (rad := w2.rad_m.toNat)
    (s := (v_emax - se).toNat) (e := w2.exp.toInt - 1)
    (by simp only [decide_eq_true_eq, hsmSign]; exact CReal.le_refl _)
    (by simp only [decide_eq_true_eq, hsmSign]
        exact (CReal.ofRat_le_iff _ _).mpr
          (dyadic_mono_mant (by simp only [Int.ofNat_eq_natCast]; omega) _))
  have hceil2 := fb64_encloses_of_shift_up_ceil
    (x := CReal.ofRat (dyadicVal (w2.mid_m.toInt + Int.ofNat w2.rad_m.toNat) (w2.exp.toInt - 1)))
    (neg := decide (v_sneg ≠ 0#64)) (am := v_sm.toNat) (rad := w2.rad_m.toNat)
    (s := (v_emax - se).toNat) (e := w2.exp.toInt - 1)
    (by simp only [decide_eq_true_eq, hsmSign]
        exact (CReal.ofRat_le_iff _ _).mpr
          (dyadic_mono_mant (by simp only [Int.ofNat_eq_natCast]; omega) _))
    (by simp only [decide_eq_true_eq, hsmSign]; exact CReal.le_refl _)
  dsimp only at hceil hceil2
  dsimp only [d] at hshM hrEq'
  refine ⟨hrBound, ?_, ?_⟩
  · rw [hshM, hrEq', ← hdsExp]
    simp only [decide_eq_true_eq] at hceil
    exact (CReal.ofRat_le_iff _ _).mp hceil.1
  · rw [hshM, hrEq', ← hdsExp]
    simp only [decide_eq_true_eq] at hceil2
    exact (CReal.ofRat_le_iff _ _).mp hceil2.2

private structure ShiftHrPost (hr0 : BitVec 64) (de emax hr' : BitVec 64) : Prop where
  hhrLt : hr'.toNat < 2 ^ 61
  hle : dyadicVal (Int.ofNat hr0.toNat) de.toInt ≤ dyadicVal (Int.ofNat hr'.toNat) emax.toInt

private theorem shiftHr_pos_nz {hr0 de v_emax : BitVec 64}
    (hhr0Lt : hr0.toNat < 2 ^ 61)
    (hdhPos : 0 < (v_emax - de).toNat) (hdhLt64 : (v_emax - de).toNat < 64)
    (hdhExp : de.toInt + ((v_emax - de).toNat : Int) = v_emax.toInt)
    (hc : (hr0 &&& ((1 : BitVec 64) <<< ((v_emax - de).toNat % 64) - 1)) ≠ 0#64) :
    ShiftHrPost hr0 de v_emax ((hr0 >>> ((v_emax - de).toNat % 64)) + (1 : BitVec 64)) := by
  have hmaskDef : (1 : BitVec 64) <<< ((v_emax - de).toNat % 64) - 1 =
      (1#64 <<< (v_emax - de)) - 1#64 := by
    rw [Nat.mod_eq_of_lt hdhLt64, BitVec.shiftLeft_eq']; rfl
  have h1 : (hr0 &&& ((1#64 <<< (v_emax - de)) - 1#64)) ≠ 0#64 := by rw [← hmaskDef]; exact hc
  have hmodNz : hr0.toNat % 2 ^ (v_emax - de).toNat ≠ 0 := fun h0 =>
    h1 (BitVec.eq_of_toNat_eq (by rw [bv64_and_mask_toNat hr0 hdhLt64, h0]; rfl))
  have hsh : (hr0 >>> ((v_emax - de).toNat % 64)).toNat = hr0.toNat / 2 ^ (v_emax - de).toNat := by
    rw [Nat.mod_eq_of_lt hdhLt64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpow2 : 2 ≤ 2 ^ (v_emax - de).toNat := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (v_emax - de).toNat := Nat.pow_le_pow_right (by decide) hdhPos
  have hdivLt : hr0.toNat / 2 ^ (v_emax - de).toNat < 2 ^ 60 := by
    have h261 : 2 ^ 61 = 2 ^ 60 * 2 := by decide
    have hmul := Nat.mul_le_mul_left (2 ^ 60) hpow2
    exact Nat.div_lt_of_lt_mul (by omega)
  have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
  have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hsum : ((hr0 >>> ((v_emax - de).toNat % 64)) + (1 : BitVec 64)).toNat =
      hr0.toNat / 2 ^ (v_emax - de).toNat + 1 := by
    rw [BitVec.toNat_add, hsh, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hsum]; omega, ?_⟩
  rw [hsum]
  have hdl := dyadic_ceil_shift_le (hr := hr0.toNat) hdhExp
  rw [ite_eq_left hmodNz] at hdl; exact hdl

private theorem shiftHr_pos_z {hr0 de v_emax : BitVec 64}
    (hhr0Lt : hr0.toNat < 2 ^ 61) (hdhLt64 : (v_emax - de).toNat < 64)
    (hdhExp : de.toInt + ((v_emax - de).toNat : Int) = v_emax.toInt)
    (hc : (hr0 &&& ((1 : BitVec 64) <<< ((v_emax - de).toNat % 64) - 1)) = 0#64) :
    ShiftHrPost hr0 de v_emax ((hr0 >>> ((v_emax - de).toNat % 64)) + (0 : BitVec 64)) := by
  have hmaskDef : (1 : BitVec 64) <<< ((v_emax - de).toNat % 64) - 1 =
      (1#64 <<< (v_emax - de)) - 1#64 := by
    rw [Nat.mod_eq_of_lt hdhLt64, BitVec.shiftLeft_eq']; rfl
  have h1 : (hr0 &&& ((1#64 <<< (v_emax - de)) - 1#64)) = 0#64 := by rw [← hmaskDef]; exact hc
  have hmod0 : hr0.toNat % 2 ^ (v_emax - de).toNat = 0 := by
    have := congrArg BitVec.toNat h1; rwa [bv64_and_mask_toNat hr0 hdhLt64] at this
  have hsh : (hr0 >>> ((v_emax - de).toNat % 64)).toNat = hr0.toNat / 2 ^ (v_emax - de).toNat := by
    rw [Nat.mod_eq_of_lt hdhLt64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hdivLe : hr0.toNat / 2 ^ (v_emax - de).toNat ≤ hr0.toNat := Nat.div_le_self _ _
  have hsum : ((hr0 >>> ((v_emax - de).toNat % 64)) + (0 : BitVec 64)).toNat =
      hr0.toNat / 2 ^ (v_emax - de).toNat := by
    change ((hr0 >>> ((v_emax - de).toNat % 64)) + 0#64).toNat = _
    rw [BitVec.add_zero, hsh]
  refine ⟨by rw [hsum]; omega, ?_⟩
  rw [hsum]
  have hdl := dyadic_ceil_shift_le (hr := hr0.toNat) hdhExp
  rw [ite_eq_right (fun h => h hmod0), Nat.add_zero] at hdl; exact hdl

private theorem from_key_pack_bounds {loK hiK : BitVec 64} {w2 w3 : Fb64Word}
    {v_sneg v_emax de hr0 sm' sr' hr' : BitVec 64} {x : CReal}
    (hfin2 : w2.rad_m ≠ fb64IndetRad) (hfin3 : w3.rad_m ≠ fb64IndetRad)
    (hencSum : w2.Encloses (CReal.ofRat (keyToRat loK) + CReal.ofRat (keyToRat hiK)))
    (hencDiff : w3.Encloses (CReal.ofRat (keyToRat hiK) - CReal.ofRat (keyToRat loK)))
    (hhr0Eq : hr0.toNat = w3.mid_m.toInt.natAbs + w3.rad_m.toNat)
    (hdeI : de.toInt = w3.exp.toInt - 1)
    (hSmSr : ShiftSmSrPost w2 v_sneg v_emax sm' sr')
    (hHrPost : ShiftHrPost hr0 de v_emax hr')
    (hxlo : CReal.ofRat (keyToRat loK) ≤ x) (hxhi : x ≤ CReal.ofRat (keyToRat hiK)) :
    let m : Int := if v_sneg ≠ 0#64 then -(Int.ofNat sm'.toNat) else Int.ofNat sm'.toNat
    CReal.ofRat (dyadicVal (m - Int.ofNat (sr' + hr').toNat) v_emax.toInt) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (m + Int.ofNat (sr' + hr').toNat) v_emax.toInt) := by
  dsimp only
  obtain ⟨hsr'Lt, hsmLo, hsmHi⟩ := hSmSr
  obtain ⟨hhr'Lt, hhrLe⟩ := hHrPost
  have hradSum : (sr' + hr').toNat = sr'.toNat + hr'.toNat := by
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hS := hencSum.resolve_left hfin2
  have hD := hencDiff.resolve_left hfin3
  have hraw := fb64_from_key_interval_encloses_raw hxlo hxhi hS.1 hS.2 hD.2
  dsimp only at hraw
  rw [← hhr0Eq, ← hdeI] at hraw
  constructor
  · refine CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr ?_) hraw.1
    rw [hradSum]
    have heq : dyadicVal
        ((if v_sneg ≠ 0#64 then -(Int.ofNat sm'.toNat) else Int.ofNat sm'.toNat) -
          Int.ofNat (sr'.toNat + hr'.toNat)) v_emax.toInt =
        dyadicVal ((if v_sneg ≠ 0#64 then -(Int.ofNat sm'.toNat) else Int.ofNat sm'.toNat) -
          Int.ofNat sr'.toNat) v_emax.toInt - dyadicVal (Int.ofNat hr'.toNat) v_emax.toInt := by
      rw [dyadic_sub_same_exp]; congr 1; simp only [Int.ofNat_eq_natCast]; omega
    rw [heq]; grind
  · refine CReal.le_trans hraw.2 ((CReal.ofRat_le_iff _ _).mpr ?_)
    rw [hradSum]
    have heq : dyadicVal
        ((if v_sneg ≠ 0#64 then -(Int.ofNat sm'.toNat) else Int.ofNat sm'.toNat) +
          Int.ofNat (sr'.toNat + hr'.toNat)) v_emax.toInt =
        dyadicVal ((if v_sneg ≠ 0#64 then -(Int.ofNat sm'.toNat) else Int.ofNat sm'.toNat) +
          Int.ofNat sr'.toNat) v_emax.toInt + dyadicVal (Int.ofNat hr'.toNat) v_emax.toInt := by
      rw [dyadic_add_same_exp]; congr 1; simp only [Int.ofNat_eq_natCast]; omega
    rw [heq]; grind

private theorem bv64_exp_sub_bounds {se de v_emax e : BitVec 64}
    (hseB : Int.ofNat se.toInt.natAbs ≤ 536870913)
    (hdeB : Int.ofNat de.toInt.natAbs ≤ 536870913)
    (hv_emax : v_emax = if de.toInt < se.toInt then se else de)
    (he_cases : e = se ∨ e = de) (hle : e.toInt ≤ v_emax.toInt) :
    (v_emax - e).toInt = v_emax.toInt - e.toInt ∧
    (v_emax - e).toNat = (v_emax.toInt - e.toInt).toNat := by
  have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have h264N : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hsubI : (v_emax - e).toInt = v_emax.toInt - e.toInt := by
    rw [BitVec.toInt_sub, Int.bmod_eq_of_le] <;>
    · simp only [Int.ofNat_eq_natCast] at hseB hdeB
      have hvm : v_emax.toInt = se.toInt ∨ v_emax.toInt = de.toInt := by
        rw [hv_emax]; split
        · left; rfl
        · right; rfl
      rcases he_cases with rfl | rfl <;> omega
  have htoNat : (v_emax - e).toNat = (v_emax.toInt - e.toInt).toNat := by
    have h := BitVec.toInt_eq_toNat_cond (v_emax - e)
    split at h <;> omega
  exact ⟨hsubI, htoNat⟩

public theorem brep_fb64_from_key_interval_wp (Γ : Env)
    (hKeyToF64 : Γ.Has "brep_key_to_f64_bits" brepKeyToF64BitsSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64FromKeyIntervalSpec xs m Q X →
      Func.wp Γ brep_fb64_from_key_interval.body xs m Q X := by
  dsimp [brep_fb64_from_key_interval]
  rintro ⟨resPtr, loK, hiK, scrPtr, ⟨⟩⟩ m Q X
    ⟨R, hloFin, hhiFin, _, hm0, hQ⟩
  have hloBitsFin : f64BitsIsFinite (keyToF64Bits loK) = true := by
    unfold keyIsFinite at hloFin; rw [Bool.and_eq_true] at hloFin; exact hloFin.2
  have hhiBitsFin : f64BitsIsFinite (keyToF64Bits hiK) = true := by
    unfold keyIsFinite at hhiFin; rw [Bool.and_eq_true] at hhiFin; exact hhiFin.2
  unfold Func.wp brep_fb64_from_key_interval_body
  sym =>
    fsteps_nogrp
    · -- Fast path 1: flat interval `lo_k == hi_k`
      tactic =>
        have hEq : loK = hiK := hc
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hKeyToF64 _ m _ X ?_
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hFromF64 _ m _ X
          ⟨Fb64ArraySlot scrPtr 4 ⋆ R, by fperm hm0, fun w m' hwf hencFin _ hm' => ?_⟩
        refine hQ w m' hwf (fun x hxlo hxhi => ?_) (by fperm hm')
        rw [← hEq] at hxhi
        exact fb64_encloses_of_point (hencFin hloBitsFin) hxlo hxhi
    ftactic =>
      have hmUnp : (Fb64Slot resPtr ⋆ Fb64Slot scrPtr ⋆ Fb64Slot (scrPtr + 16#64) ⋆
          Fb64Slot (scrPtr + 32#64) ⋆ Fb64Slot (scrPtr + 48#64) ⋆ R) m := by
        have h1 : (Fb64ArraySlot scrPtr 4 ⋆ (Fb64Slot resPtr ⋆ R)) m := by fperm hm0
        have h2 := fb64ArraySlot4_unpack h1
        fperm h2
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hKeyToF64 _ m _ X ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hFromF64 _ m _ X
        ⟨Fb64Slot resPtr ⋆ Fb64Slot (scrPtr + 16#64) ⋆ Fb64Slot (scrPtr + 32#64) ⋆
          Fb64Slot (scrPtr + 48#64) ⋆ R,
          by fperm hmUnp, fun w0 m1 hwf0 henc0Fin _ hm1 => ?_⟩
      have henc0 : w0.Encloses (CReal.ofRat (keyToRat loK)) := henc0Fin hloBitsFin
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hKeyToF64 _ m1 _ X ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hFromF64 _ m1 _ X
        ⟨Fb64Slot resPtr ⋆ Fb64WordAt scrPtr w0 ⋆ Fb64Slot (scrPtr + 32#64) ⋆
          Fb64Slot (scrPtr + 48#64) ⋆ R,
          by fperm hm1, fun w1 m2 hwf1 henc1Fin _ hm2 => ?_⟩
      have henc1 : w1.Encloses (CReal.ofRat (keyToRat hiK)) := henc1Fin hhiBitsFin
    fsteps_nogrp
    ftactic =>
      have hrd0 : Fb64Reads m2 scrPtr w0 := fb64WordAt_reads hwf0
        (show (Fb64WordAt scrPtr w0 ⋆ (Fb64Slot resPtr ⋆ Fb64WordAt (scrPtr + 16#64) w1 ⋆
          Fb64Slot (scrPtr + 32#64) ⋆ Fb64Slot (scrPtr + 48#64) ⋆ R)) m2 by fperm hm2)
      have hrd1 : Fb64Reads m2 (scrPtr + 16#64) w1 := fb64WordAt_reads hwf1
        (show (Fb64WordAt (scrPtr + 16#64) w1 ⋆ (Fb64Slot resPtr ⋆ Fb64WordAt scrPtr w0 ⋆
          Fb64Slot (scrPtr + 32#64) ⋆ Fb64Slot (scrPtr + 48#64) ⋆ R)) m2 by fperm hm2)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hAdd _ m2 _ X
        ⟨w0, w1, Fb64Slot resPtr ⋆ Fb64WordAt scrPtr w0 ⋆ Fb64WordAt (scrPtr + 16#64) w1 ⋆
          Fb64Slot (scrPtr + 48#64) ⋆ R,
          hrd0, hrd1, by fperm hm2, fun w2 m3 hwf2 henc2 hm3 => ?_⟩
    fsteps_nogrp
    ftactic =>
      have hrd0' : Fb64Reads m3 scrPtr w0 := fb64WordAt_reads hwf0
        (show (Fb64WordAt scrPtr w0 ⋆ (Fb64Slot resPtr ⋆ Fb64WordAt (scrPtr + 16#64) w1 ⋆
          Fb64WordAt (scrPtr + 32#64) w2 ⋆ Fb64Slot (scrPtr + 48#64) ⋆ R)) m3 by fperm hm3)
      have hrd1' : Fb64Reads m3 (scrPtr + 16#64) w1 := fb64WordAt_reads hwf1
        (show (Fb64WordAt (scrPtr + 16#64) w1 ⋆ (Fb64Slot resPtr ⋆ Fb64WordAt scrPtr w0 ⋆
          Fb64WordAt (scrPtr + 32#64) w2 ⋆ Fb64Slot (scrPtr + 48#64) ⋆ R)) m3 by fperm hm3)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hSub _ m3 _ X
        ⟨w1, w0, Fb64Slot resPtr ⋆ Fb64WordAt scrPtr w0 ⋆ Fb64WordAt (scrPtr + 16#64) w1 ⋆
          Fb64WordAt (scrPtr + 32#64) w2 ⋆ R,
          hrd1', hrd0', by fperm hm3, fun w3 m4 hwf3 henc3 hm4 => ?_⟩
      have hRd2 : Fb64Reads m4 (scrPtr + 32#64) w2 := fb64WordAt_reads hwf2
        (show (Fb64WordAt (scrPtr + 32#64) w2 ⋆ (Fb64Slot resPtr ⋆ Fb64WordAt scrPtr w0 ⋆
          Fb64WordAt (scrPtr + 16#64) w1 ⋆ Fb64WordAt (scrPtr + 48#64) w3 ⋆ R)) m4 by fperm hm4)
      have hRd3 : Fb64Reads m4 (scrPtr + 48#64) w3 := fb64WordAt_reads hwf3
        (show (Fb64WordAt (scrPtr + 48#64) w3 ⋆ (Fb64Slot resPtr ⋆ Fb64WordAt scrPtr w0 ⋆
          Fb64WordAt (scrPtr + 16#64) w1 ⋆ Fb64WordAt (scrPtr + 32#64) w2 ⋆ R)) m4 by fperm hm4)
      obtain ⟨hld2M, hld2R, hld2E, _⟩ := hRd2
      obtain ⟨hld3M, hld3R, hld3E, _⟩ := hRd3
      have hm4Rep : (Fb64Slot resPtr ⋆ (Fb64ArraySlot scrPtr 4 ⋆ R)) m4 := by
        have hA4 : (Fb64ArraySlot scrPtr 4 ⋆ (Fb64Slot resPtr ⋆ R)) m4 :=
          fb64ArraySlot4_repack
            (show (Fb64WordAt scrPtr w0 ⋆ Fb64WordAt (scrPtr + 16#64) w1 ⋆
              Fb64WordAt (scrPtr + 32#64) w2 ⋆ Fb64WordAt (scrPtr + 48#64) w3 ⋆
              (Fb64Slot resPtr ⋆ R)) m4 by fperm hm4)
        fperm hA4
      have hCallIndet :
          wp Γ Q X (.call "brep_fb64_set_indet" (as := [i64]) (bs := []) (Arg.var resPtr, ())
            (fun _ => Expr.ret (rs := []) PUnit.unit)) m4 := by
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ m4 _ X ⟨Fb64ArraySlot scrPtr 4 ⋆ R, hm4Rep, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun x _ _ => henc x) (by fperm hm')
      have hencSum : w2.Encloses (CReal.ofRat (keyToRat loK) + CReal.ofRat (keyToRat hiK)) :=
        henc2 _ _ henc0 henc1
      have hencDiff : w3.Encloses (CReal.ofRat (keyToRat hiK) - CReal.ofRat (keyToRat loK)) :=
        henc3 _ _ henc1 henc0
      dsimp only
      refine FC.Ext.wp_join0_same True ?_ ?_
    · tactic => intro _ _; exact hCallIndet
    ftactic => intro Jind hJind
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld2R ?_
    fsteps_nogrp
    · tactic => exact trivial
    ftactic => have hfin2 : w2.rad_m ≠ fb64IndetRad := hc
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld3R ?_
    fsteps_nogrp
    · tactic => exact trivial
    ftactic => have hfin3 : w3.rad_m ≠ fb64IndetRad := hc
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld2E ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld3E ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld2M ?_
    fsteps_nogrp
    ftactic =>
      have hW2 := hwf2.resolve_left hfin2
      have hW3 := hwf3.resolve_left hfin3
      have hmaxM : fb64MaxMid = 1152921504606846975 := by decide
      have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
      have hsm63 : w2.mid_m.toInt.natAbs < 2 ^ 63 := by
        have := hW2.1; rw [hmaxM] at this; simp only [Int.ofNat_eq_natCast] at this; omega
      have hdm63 : w3.mid_m.toInt.natAbs < 2 ^ 63 := by
        have := hW3.1; rw [hmaxM] at this; simp only [Int.ofNat_eq_natCast] at this; omega
      obtain ⟨v_sneg, hv_sneg⟩ :
          ∃ x : BitVec 64, x = if w2.mid_m.toInt < 0 then 1#64 else 0#64 := ⟨_, rfl⟩
      obtain ⟨v_sm, hv_sm⟩ :
          ∃ x : BitVec 64, x = if w2.mid_m.toInt < 0 then 0#64 - w2.mid_m else w2.mid_m :=
        ⟨_, rfl⟩
      obtain ⟨v_dabs, hv_dabs⟩ :
          ∃ x : BitVec 64, x = if w3.mid_m.toInt < 0 then 0#64 - w3.mid_m else w3.mid_m :=
        ⟨_, rfl⟩
      have hsmEq : v_sm.toNat = w2.mid_m.toInt.natAbs := by
        rw [hv_sm]; exact (bv64_abs_pair w2.mid_m hsm63).1
      have hsmSign :
          (if v_sneg ≠ 0#64 then -(Int.ofNat v_sm.toNat) else Int.ofNat v_sm.toNat) =
          w2.mid_m.toInt := by
        have hpair := bv64_abs_pair w2.mid_m hsm63
        rw [hv_sneg, hv_sm]; dsimp only at hpair; exact hpair.2
      have hdabsEq : v_dabs.toNat = w3.mid_m.toInt.natAbs := by
        rw [hv_dabs]; exact (bv64_abs_pair w3.mid_m hdm63).1
      refine wp_join1_pure v_sneg ?_ ?_; rotate_left
    · ftactic => intro Jsneg hJsneg
      fsteps
      · tactic =>
          have heq : v_sneg = 1#64 := hv_sneg.trans (ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc))
          rw [heq] at hJsneg; simpa using hJsneg
      · tactic =>
          have hnlt : ¬ w2.mid_m.toInt < 0 := fun h =>
            absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          have heq : v_sneg = 0#64 := hv_sneg.trans (ite_eq_right hnlt)
          rw [heq] at hJsneg; simpa using hJsneg
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_sm ?_ ?_; rotate_left
    · ftactic => intro Jsm hJsm
      fsteps
      · tactic =>
          have hlt : w2.mid_m.toInt < 0 := by
            by_cases h : w2.mid_m.toInt < 0
            · exact h
            · exfalso; apply hc; rw [hv_sneg, ite_eq_right h]; rfl
          have heq : v_sm = 0#64 - w2.mid_m := hv_sm.trans (ite_eq_left hlt)
          rw [heq] at hJsm; simpa using hJsm
      · tactic =>
          have hnlt : ¬ w2.mid_m.toInt < 0 := fun h => by
            have hne : v_sneg ≠ 0#64 := by rw [hv_sneg, ite_eq_left h]; decide
            exact hne hc
          have heq : v_sm = w2.mid_m := hv_sm.trans (ite_eq_right hnlt)
          rw [heq] at hJsm; simpa using hJsm
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld2R ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld3M ?_
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_dabs ?_ ?_; rotate_left
    · ftactic => intro Jda hJda
      fsteps
      · tactic =>
          have heq : v_dabs = 0#64 - w3.mid_m :=
            hv_dabs.trans (ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc))
          rw [heq] at hJda; simpa using hJda
      · tactic =>
          have hnlt : ¬ w3.mid_m.toInt < 0 := fun h =>
            absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          have heq : v_dabs = w3.mid_m := hv_dabs.trans (ite_eq_right hnlt)
          rw [heq] at hJda; simpa using hJda
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hld3R ?_
    fsteps_nogrp
    ftactic =>
      generalize hseD : BitVec.signExtend 64 w2.exp - 1#64 = se
      generalize hdeD : BitVec.signExtend 64 w3.exp - 1#64 = de
      generalize hhrD : v_dabs + BitVec.setWidth 64 w3.rad_m = hr0
      have hW2' := hwf2.resolve_left hfin2
      have hW3' := hwf3.resolve_left hfin3
      have hmaxM : fb64MaxMid = 1152921504606846975 := by decide
      have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
      have hmaxE : fb64MaxExp = 536870912 := by decide
      have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by decide
      have h264N : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
      have h261N : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
      have h240I : (2 ^ 40 : Int) = 1099511627776 := by decide
      have hseI : se.toInt = w2.exp.toInt - 1 := by
        rw [← hseD, BitVec.toInt_sub, bv32_sext64_toInt w2.exp]
        have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
        have he2 := hW2'.2.2; rw [hmaxE] at he2; simp only [Int.ofNat_eq_natCast] at he2
        rw [h1, Int.bmod_eq_of_le (by omega) (by omega)]
      have hdeI : de.toInt = w3.exp.toInt - 1 := by
        rw [← hdeD, BitVec.toInt_sub, bv32_sext64_toInt w3.exp]
        have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
        have he3 := hW3'.2.2; rw [hmaxE] at he3; simp only [Int.ofNat_eq_natCast] at he3
        rw [h1, Int.bmod_eq_of_le (by omega) (by omega)]
      have hseB : Int.ofNat se.toInt.natAbs ≤ 536870913 := by
        have he2 := hW2'.2.2; rw [hmaxE] at he2; simp only [Int.ofNat_eq_natCast] at he2 ⊢; omega
      have hdeB : Int.ofNat de.toInt.natAbs ≤ 536870913 := by
        have he3 := hW3'.2.2; rw [hmaxE] at he3; simp only [Int.ofNat_eq_natCast] at he3 ⊢; omega
      have hde40 : Int.ofNat de.toInt.natAbs ≤ 2 ^ 40 := by
        simp only [Int.ofNat_eq_natCast] at hdeB ⊢; omega
      have hhr0Eq : hr0.toNat = w3.mid_m.toInt.natAbs + w3.rad_m.toNat := by
        have hm3 := hW3'.1; rw [hmaxM] at hm3; simp only [Int.ofNat_eq_natCast] at hm3
        have hr3 := hW3'.2.1; rw [hmaxR] at hr3
        rw [← hhrD, BitVec.toNat_add, hdabsEq, bv32_zext64_toNat, Nat.mod_eq_of_lt (by omega)]
      have hhr0Lt : hr0.toNat < 2 ^ 61 := by
        have hm3 := hW3'.1; rw [hmaxM] at hm3; simp only [Int.ofNat_eq_natCast] at hm3
        have hr3 := hW3'.2.1; rw [hmaxR] at hr3; omega
      clear hseD hdeD hhrD hW2' hW3' hmaxM hmaxR hmaxE h264I h264N h261N h240I
      -- Fast path 2: exact symmetric `sm == 0 && sr == 0`
      refine FC.Ext.wp_join0_same True ?_ ?_; rotate_left
    · ftactic => intro Jcont hJcont
      fsteps_nogrp
      · -- `v_sm = 0#64` and `sr = 0#64` => `brep_fb64_pack(res, 0, 0, hr0, de)`
        tactic =>
          rename_i hsm0
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hPack _ m4 _ X
            ⟨Fb64ArraySlot scrPtr 4 ⋆ R, hde40, hm4Rep, fun w m' hwf henc hm' => ?_⟩
          refine hQ w m' hwf (fun x hxlo hxhi => ?_) (by fperm hm')
          have hb := from_key_sym_bounds hfin2 hfin3 hencSum hencDiff hsmEq hsm0 hc
            hhr0Eq hdeI hxlo hxhi
          exact henc x hb.1 hb.2
      · tactic => exact trivial
      · tactic => exact trivial
    ftactic =>
      intro _ _
      obtain ⟨v_emax, hv_emax⟩ :
          ∃ x : BitVec 64, x = if de.toInt < se.toInt then se else de := ⟨_, rfl⟩
      have hemaxGeS : se.toInt ≤ v_emax.toInt := by rw [hv_emax]; split <;> omega
      have hemaxGeD : de.toInt ≤ v_emax.toInt := by rw [hv_emax]; split <;> omega
      have hemaxB : Int.ofNat v_emax.toInt.natAbs ≤ 2 ^ 40 := by
        have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
        rw [hv_emax]; simp only [Int.ofNat_eq_natCast] at hseB hdeB ⊢; split <;> omega
      refine wp_join1_pure v_emax ?_ ?_; rotate_left
    · ftactic => intro Jemax hJemax
      fsteps
      · tactic =>
          have heq : v_emax = se := hv_emax.trans (ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc))
          rw [heq] at hJemax; exact hJemax
      · tactic =>
          have hnlt : ¬ de.toInt < se.toInt := fun h =>
            absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          have heq : v_emax = de := hv_emax.trans (ite_eq_right hnlt)
          rw [heq] at hJemax; exact hJemax
    ftactic =>
      intro _
      obtain ⟨hdsInt, hdsNat⟩ :=
        bv64_exp_sub_bounds hseB hdeB hv_emax (Or.inl rfl) hemaxGeS
    fsteps_nogrp
    · tactic =>
        -- Branch `emax - se >= 61`
        have hgap61 : se.toInt + 61 ≤ v_emax.toInt := by
          have h61 : (BitVec.ofNat 64 61).toInt = 61 := by decide
          have hle := BitVec.sle_iff_toInt_le.mp hc
          rw [h61, hdsInt] at hle; omega
        have hemaxEqDe : v_emax.toInt = de.toInt := by
          by_cases hlt : de.toInt < se.toInt
          · have heq : v_emax = se := hv_emax.trans (ite_eq_left hlt)
            rw [heq] at hgap61; omega
          · have heq : v_emax = de := hv_emax.trans (ite_eq_right hlt)
            rw [heq]
        have hgapDe : (w2.exp.toInt - 1) + 61 ≤ w3.exp.toInt - 1 := by omega
        have hhr1N : (hr0 + (1 : BitVec 64)).toNat = hr0.toNat + 1 := by
          have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
          have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPack _ m4 _ X
          ⟨Fb64ArraySlot scrPtr 4 ⋆ R, hde40, hm4Rep, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun x hxlo hxhi => ?_) (by fperm hm')
        have hb := from_key_far_bounds hwf2 hfin2 hfin3 hencSum hencDiff hgapDe hhr0Eq hhr1N hdeI
          hxlo hxhi
        exact henc x hb.1 hb.2
    ftactic =>
      have hdsLt61 : (v_emax - se).toNat < 61 := by
        have h61 : (BitVec.ofNat 64 61).toInt = 61 := by decide
        have hlt : ¬ (BitVec.ofNat 64 61).toInt ≤ (v_emax - se).toInt := fun h =>
          absurd (BitVec.sle_iff_toInt_le.mpr h) (by rw [hc]; decide)
        omega
      have hdsExp : (w2.exp.toInt - 1) + Int.ofNat (v_emax - se).toNat = v_emax.toInt := by
        simp only [Int.ofNat_eq_natCast]; omega
      refine FC.Ext.wp_join_same (fun xs => ShiftSmSrPost w2 v_sneg v_emax xs.1 xs.2.1) ?_ ?_
      rotate_left
    · ftactic => intro Jsm2 hJsm2
      fsteps_nogrp
      · ftactic =>
          have hdsPos : 0 < (v_emax - se).toNat := by
            have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hc; exact hc
          have hdsLt64 : (v_emax - se).toNat < 64 := by omega
          have hW2' := hwf2.resolve_left hfin2
          have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
          have hr2B : (BitVec.setWidth 64 w2.rad_m).toNat ≤ 2 ^ 30 := by
            rw [bv32_zext64_toNat]; have := hW2'.2.1; rw [hmaxR] at this; omega
          have hmaskDef : (1 : BitVec 64) <<< ((v_emax - se).toNat % 64) - 1 =
              (1#64 <<< (v_emax - se)) - 1#64 := by
            rw [Nat.mod_eq_of_lt hdsLt64, BitVec.shiftLeft_eq']; rfl
        fsteps
        · tactic =>
            have hnz : ((((BitVec.setWidth 64 w2.rad_m) &&& ((1#64 <<< (v_emax - se)) - 1#64)) +
                (v_sm &&& ((1#64 <<< (v_emax - se)) - 1#64))) &&&
                ((1#64 <<< (v_emax - se)) - 1#64)) ≠ 0#64 := by rw [← hmaskDef]; exact hc
            exact shiftSmSr_pos_step hr2B hsmSign hdsPos hdsLt64 hdsExp
              (by rw [ite_eq_left hnz]; rfl)
        · tactic =>
            have hz : ((((BitVec.setWidth 64 w2.rad_m) &&& ((1#64 <<< (v_emax - se)) - 1#64)) +
                (v_sm &&& ((1#64 <<< (v_emax - se)) - 1#64))) &&&
                ((1#64 <<< (v_emax - se)) - 1#64)) = 0#64 := by rw [← hmaskDef]; exact hc
            exact shiftSmSr_pos_step hr2B hsmSign hdsPos hdsLt64 hdsExp
              (by rw [ite_eq_right (fun h => h hz)]; rfl)
      · tactic =>
          have hds0 : (v_emax - se).toNat = 0 := by
            have h0 : (0 : BitVec 64).toNat = 0 := rfl
            rw [h0, ← BitVec.toNat_sub] at hc; omega
          have heEq : v_emax.toInt = w2.exp.toInt - 1 := by
            rw [hds0] at hdsExp; simp only [Int.ofNat_eq_natCast] at hdsExp; omega
          refine ⟨by rw [bv32_zext64_toNat]; exact w2.rad_m.isLt, ?_, ?_⟩
          · rw [hsmSign, bv32_zext64_toNat, heEq]; exact Rat.le_refl
          · rw [hsmSign, bv32_zext64_toNat, heEq]; exact Rat.le_refl
    ftactic =>
      intro _ ⟨sm', sr', ⟨⟩⟩ hSmSr
      dsimp only at hSmSr
      obtain ⟨hdhInt, hdhNat⟩ :=
        bv64_exp_sub_bounds hseB hdeB hv_emax (Or.inr rfl) hemaxGeD
      refine FC.Ext.wp_join_same (fun xs => ShiftHrPost hr0 de v_emax xs.1) ?_ ?_; rotate_left
    · ftactic => intro Jhr hJhr
      fsteps_nogrp
      · ftactic =>
          have hdhGe61 : 61 ≤ (v_emax - de).toNat := by
            dsimp only [lift2] at hc
            have h61 : (61 : BitVec 64).toNat = 61 := rfl; rw [h61] at hc; exact hc
          have hgap : de.toInt + 61 ≤ v_emax.toInt := by omega
        fsteps
        · tactic =>
            refine ⟨by decide, dyadic_le_one_of_gap61
              (by simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr (Nat.le_of_lt hhr0Lt))
              hgap⟩
        · tactic =>
            have h0 : hr0.toNat = 0 := by rw [hc]; rfl
            refine ⟨by decide, ?_⟩
            rw [h0]; change dyadicVal 0 de.toInt ≤ dyadicVal 0 v_emax.toInt
            rw [dyadicVal_zero, dyadicVal_zero]; exact Rat.le_refl
      · ftactic =>
          have hdhLt61 : (v_emax - de).toNat < 61 := by
            dsimp only [lift2] at hc
            have h61 : (61 : BitVec 64).toNat = 61 := rfl; rw [h61] at hc; omega
          have hdhLt64 : (v_emax - de).toNat < 64 := by omega
          have hdhExp : de.toInt + ((v_emax - de).toNat : Int) = v_emax.toInt := by omega
          refine FC.Ext.wp_join_same (fun xs => ShiftHrPost hr0 de v_emax xs.1)
            (fun _ _ h => hJhr _ h) ?_
          intro Jhr2 hJhr2
        fsteps_nogrp
        · ftactic =>
            have hdhPos : 0 < (v_emax - de).toNat := by
              dsimp only [lift2] at hc
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hc; exact hc
          fsteps
          · tactic =>
              dsimp only [lift2] at hc ⊢
              exact shiftHr_pos_nz hhr0Lt hdhPos hdhLt64 hdhExp hc
          · tactic =>
              dsimp only [lift2] at hc ⊢
              exact shiftHr_pos_z hhr0Lt hdhLt64 hdhExp hc
        · tactic =>
            dsimp only [lift2] at hc
            have hdh0 : (v_emax - de).toNat = 0 := by
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hc; omega
            have heEq : v_emax.toInt = de.toInt := by omega
            refine ⟨hhr0Lt, by rw [heEq]; exact Rat.le_refl⟩
    ftactic =>
      intro _ ⟨hr', ⟨⟩⟩ hHrPost
      dsimp only at hHrPost
    fsteps_nogrp
    tactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hPack _ m4 _ X
        ⟨Fb64ArraySlot scrPtr 4 ⋆ R, hemaxB, hm4Rep, fun w m' hwf henc hm' => ?_⟩
      refine hQ w m' hwf (fun x hxlo hxhi => ?_) (by fperm hm')
      have hb := from_key_pack_bounds hfin2 hfin3 hencSum hencDiff hhr0Eq hdeI hSmSr hHrPost
        hxlo hxhi
      exact henc x hb.1 hb.2

#assert_std3 brep_fb64_sqr_wp
#assert_std3 brep_fb64_from_key_interval_wp

end LeanQbe.T.Examples.BRep.Proofs
