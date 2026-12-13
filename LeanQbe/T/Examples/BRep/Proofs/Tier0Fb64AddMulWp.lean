/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Spec.Tier0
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
# FrameCalc V2 WP Proofs — `Fb64` Ball Addition, Subtraction, & Multiplication
  (`BRep/Proofs/Tier0Fb64AddMulWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`/`fsteps_nogrp`, `fperm`, `wp_call_of_spec`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
WP proofs for:
* `brep_fb64_add_wp` (fn 12)
* `brep_fb64_sub_wp` (fn 13)
* `brep_fb64_mul_wp` (fn 14)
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

private theorem fb64Slot_store {p : BitVec 64} (w : Fb64Word) {R : Mem 64 → Prop} {m : Mem 64}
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

private theorem fb64_exact_zero_eq_zero {w : Fb64Word} {x : CReal}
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

/-! ## Shared `add`/`sub` Raw Math Helpers -/

private theorem bv64_add_diff_toInt {ae be : BitVec 64}
    (hae : Int.ofNat ae.toInt.natAbs ≤ fb64MaxExp)
    (hbe : Int.ofNat be.toInt.natAbs ≤ fb64MaxExp)
    (hle : be.toInt ≤ ae.toInt) :
    (ae - be).toInt = ae.toInt - be.toInt ∧
    (ae - be).toNat = (ae.toInt - be.toInt).toNat := by
  have hmax : fb64MaxExp = 536870912 := by decide
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  rw [hmax] at hae hbe
  simp only [Int.ofNat_eq_natCast] at hae hbe
  have h1 : (ae - be).toInt = ae.toInt - be.toInt := by
    rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨h1, ?_⟩
  have hxt := BitVec.toInt_eq_toNat_cond (ae - be)
  have hlt := (ae - be).isLt
  have h264N : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  split at hxt <;> omega

private theorem bv64_sum_mid_toInt {am bm : BitVec 64}
    (ha : Int.ofNat am.toInt.natAbs ≤ fb64MaxMid)
    (hb : Int.ofNat bm.toInt.natAbs ≤ fb64MaxMid) :
    (am + bm).toInt = am.toInt + bm.toInt ∧
    (am + bm).toInt.natAbs < 2 ^ 63 := by
  have hmax : fb64MaxMid = 1152921504606846975 := by decide
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  rw [hmax] at ha hb
  simp only [Int.ofNat_eq_natCast] at ha hb
  have h1 : (am + bm).toInt = am.toInt + bm.toInt := by
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  exact ⟨h1, by omega⟩

private theorem bv64_add_rad_no_overflow {r1 r2 : BitVec 64}
    (h1 : r1.toNat ≤ 0x3FFFFFFF) (h2 : r2.toNat ≤ 0x3FFFFFFF + 2) :
    (r1 + r2).toNat = r1.toNat + r2.toNat := by
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem fb64_add_far_radSum {ar br : BitVec 32} {bm : BitVec 64}
    (harB : ar.toNat ≤ fb64MaxRad) :
    let v_extra : BitVec 64 := if bm = 0#64 ∧ br = 0#32 then 0#64 else 1#64
    (BitVec.setWidth 64 ar + v_extra).toNat =
      ar.toNat + if bm.toInt = 0 ∧ br.toNat = 0 then 0 else 1 := by
  dsimp only
  have harZ := bv32_zext64_toNat ar
  have hbrZ : br = 0#32 ↔ br.toNat = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have hbmZ : bm = 0#64 ↔ bm.toInt = 0 := by
    have hxt := BitVec.toInt_eq_toNat_cond bm
    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; change bm.toNat = 0; split at hxt <;> omega
  have hexN : (if bm = 0#64 ∧ br = 0#32 then (0#64 : BitVec 64) else 1#64).toNat =
      if bm.toInt = 0 ∧ br.toNat = 0 then 0 else 1 := by
    by_cases h : bm = 0#64 ∧ br = 0#32
    · have h' : bm.toInt = 0 ∧ br.toNat = 0 := ⟨hbmZ.mp h.1, hbrZ.mp h.2⟩
      rw [ite_eq_left h, ite_eq_left h']; rfl
    · have h' : ¬ (bm.toInt = 0 ∧ br.toNat = 0) :=
        fun ⟨h1, h2⟩ => h ⟨hbmZ.mpr h1, hbrZ.mpr h2⟩
      rw [ite_eq_right h, ite_eq_right h']; rfl
  have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
  rw [hmaxR] at harB
  have hexLe : (if bm = 0#64 ∧ br = 0#32 then (0#64 : BitVec 64) else 1#64).toNat ≤ 1 := by
    split <;> decide
  rw [bv64_add_rad_no_overflow (by omega) (by omega), harZ, hexN]

private theorem fb64_add_aligned_math {bm ae be : BitVec 64} {br : BitVec 32}
    (hleE : be.toInt ≤ ae.toInt)
    (hbmB : Int.ofNat bm.toInt.natAbs ≤ fb64MaxMid)
    (hbrB : br.toNat ≤ fb64MaxRad)
    (hdiffN : (ae - be).toNat = (ae.toInt - be.toInt).toNat)
    (hudLt64 : (ae - be).toNat < 64) :
    let ud := ae - be
    let v_bneg : BitVec 64 := if bm.toInt < 0 then 1#64 else 0#64
    let v_babs : BitVec 64 := if bm.toInt < 0 then 0#64 - bm else bm
    let bm_s := v_babs >>> ud
    let br64 := BitVec.setWidth 64 br
    let mask := (1#64 <<< ud) - 1#64
    let rLo := (br64 &&& mask) + (v_babs &&& mask)
    let rNz : BitVec 64 := if (rLo &&& mask) ≠ 0#64 then 1#64 else 0#64
    let v_br_s : BitVec 64 := if 0 < ud.toNat then (br64 >>> ud) + (rLo >>> ud) + rNz else br64
    let v_bm_signed : BitVec 64 := if v_bneg ≠ 0#64 then 0#64 - bm_s else bm_s
    Int.ofNat v_bm_signed.toInt.natAbs ≤ fb64MaxMid ∧
    v_br_s.toNat ≤ 0x3FFFFFFF + 2 ∧
    ∀ v : CReal,
      CReal.ofRat (dyadicVal (bm.toInt - Int.ofNat br.toNat) be.toInt) ≤ v →
      v ≤ CReal.ofRat (dyadicVal (bm.toInt + Int.ofNat br.toNat) be.toInt) →
      CReal.ofRat (dyadicVal (v_bm_signed.toInt - Int.ofNat v_br_s.toNat) ae.toInt) ≤ v ∧
      v ≤ CReal.ofRat (dyadicVal (v_bm_signed.toInt + Int.ofNat v_br_s.toNat) ae.toInt) := by
  dsimp only
  let ud := ae - be
  let v_bneg : BitVec 64 := if bm.toInt < 0 then 1#64 else 0#64
  let v_babs : BitVec 64 := if bm.toInt < 0 then 0#64 - bm else bm
  let bm_s := v_babs >>> ud
  let br64 := BitVec.setWidth 64 br
  let mask := (1#64 <<< ud) - 1#64
  let rLo := (br64 &&& mask) + (v_babs &&& mask)
  let rNz : BitVec 64 := if (rLo &&& mask) ≠ 0#64 then 1#64 else 0#64
  let v_br_s : BitVec 64 := if 0 < ud.toNat then (br64 >>> ud) + (rLo >>> ud) + rNz else br64
  let v_bm_signed : BitVec 64 := if v_bneg ≠ 0#64 then 0#64 - bm_s else bm_s
  have hbm63 : bm.toInt.natAbs < 2 ^ 63 := by
    have h1 : fb64MaxMid = 1152921504606846975 := by decide
    have h2 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
    rw [h1] at hbmB; simp only [Int.ofNat_eq_natCast] at hbmB; omega
  have hbabs := bv64_abs_pair bm hbm63
  dsimp only at hbabs
  have hbm_s_le : bm_s.toNat ≤ bm.toInt.natAbs := by
    dsimp only [bm_s]; rw [bv64_ushr_toNat, hbabs.1]; exact Nat.div_le_self _ _
  have hbm_signed_I : v_bm_signed.toInt =
      (if bm.toInt < 0 then -(Int.ofNat bm_s.toNat) else Int.ofNat bm_s.toNat) ∧
      Int.ofNat v_bm_signed.toInt.natAbs ≤ fb64MaxMid := by
    have hmaxM : fb64MaxMid = 1152921504606846975 := by decide
    have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
    rw [hmaxM] at hbmB ⊢; simp only [Int.ofNat_eq_natCast] at hbmB ⊢
    have hbm_sI : bm_s.toInt = Int.ofNat bm_s.toNat := by
      have h := BitVec.toInt_eq_toNat_cond bm_s
      have hlt : 2 * bm_s.toNat < 2 ^ 64 := by omega
      simp only [hlt, ↓reduceIte] at h
      simpa [Int.ofNat_eq_natCast] using h
    dsimp only [v_bm_signed, v_bneg]
    by_cases hneg : bm.toInt < 0
    · simp only [hneg, ↓reduceIte]
      rw [ite_eq_left (show (1#64 : BitVec 64) ≠ 0#64 by decide)]
      rw [BitVec.zero_sub, BitVec.toInt_neg, hbm_sI]
      have hb : (-(bm_s.toNat : Int)).bmod (2 ^ 64) = -(bm_s.toNat : Int) :=
        Int.bmod_eq_of_le (by omega) (by omega)
      simp only [Int.ofNat_eq_natCast] at hb ⊢
      rw [hb]; exact ⟨rfl, by omega⟩
    · simp only [hneg, ↓reduceIte, ne_eq, not_true_eq_false, hbm_sI]
      simp only [Int.ofNat_eq_natCast]; exact ⟨trivial, by omega⟩
  have hbr_s_bound : v_br_s.toNat ≤ 0x3FFFFFFF + 2 := by
    have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
    rw [hmaxR] at hbrB
    have hbrZ := bv32_zext64_toNat br
    dsimp only [v_br_s]
    by_cases hpos : 0 < ud.toNat
    · rw [ite_eq_left hpos]
      have hst := bv64_shift_ceil_step v_babs br64 ud hpos hudLt64
      dsimp only at hst
      have hle := hst.2.2
      dsimp only [br64] at hle ⊢
      rw [hbrZ] at hle
      exact Nat.le_trans hle (by omega)
    · rw [ite_eq_right hpos, hbrZ]; omega
  have hsmB : (if decide (bm.toInt < 0) = true then -Int.ofNat v_babs.toNat
      else Int.ofNat v_babs.toNat) = bm.toInt := by
    have h2 := hbabs.2
    by_cases h : bm.toInt < 0
    · simp only [v_babs, h, decide_true, ↓reduceIte] at h2 ⊢
      rw [ite_eq_left (show (1#64 : BitVec 64) ≠ 0#64 by decide)] at h2; exact h2
    · simp only [v_babs, h, decide_false, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact h2
  refine ⟨hbm_signed_I.2, hbr_s_bound, fun v hvlo hvhi => ?_⟩
  have hbrZ := bv32_zext64_toNat br
  by_cases hpos : 0 < ud.toNat
  · have hst := bv64_shift_ceil_step v_babs br64 ud hpos hudLt64
    dsimp only at hst
    have hceil := fb64_encloses_of_shift_up_ceil
      (x := v) (neg := decide (bm.toInt < 0))
      (am := v_babs.toNat) (rad := br64.toNat) (s := ud.toNat) (e := be.toInt)
      (by rw [hsmB, hbrZ]; exact hvlo)
      (by rw [hsmB, hbrZ]; exact hvhi)
    dsimp only at hceil
    have haeEq : be.toInt + Int.ofNat ud.toNat = ae.toInt := by
      dsimp only [ud]; rw [hdiffN]; simp only [Int.ofNat_eq_natCast]; omega
    have hbrSEq : v_br_s.toNat =
        br64.toNat / 2 ^ ud.toNat +
        (br64.toNat % 2 ^ ud.toNat + v_babs.toNat % 2 ^ ud.toNat) / 2 ^ ud.toNat +
        if (br64.toNat % 2 ^ ud.toNat + v_babs.toNat % 2 ^ ud.toNat) % 2 ^ ud.toNat ≠ 0
          then 1 else 0 := by
      dsimp only [v_br_s]; rw [ite_eq_left hpos]; exact hst.2.1
    have hbmSEq : v_bm_signed.toInt =
        if decide (bm.toInt < 0) = true then -Int.ofNat (v_babs.toNat / 2 ^ ud.toNat)
        else Int.ofNat (v_babs.toNat / 2 ^ ud.toNat) := by
      rw [hbm_signed_I.1]
      have : bm_s.toNat = v_babs.toNat / 2 ^ ud.toNat := hst.1
      rw [this]; by_cases h : bm.toInt < 0 <;> simp [h]
    rw [hbmSEq, hbrSEq, ← haeEq]; exact hceil
  · have hud0 : ud.toNat = 0 := by omega
    have haeEq : ae.toInt = be.toInt := by
      dsimp only [ud] at hud0; rw [hdiffN] at hud0; omega
    have hbrSEq : v_br_s.toNat = br.toNat := by
      dsimp only [v_br_s]; rw [ite_eq_right hpos]; exact hbrZ
    have hbmSEq : v_bm_signed.toInt = bm.toInt := by
      rw [hbm_signed_I.1]
      have hbm0 : bm_s.toNat = v_babs.toNat := by
        dsimp only [bm_s]; rw [bv64_ushr_toNat, hud0, Nat.pow_zero, Nat.div_one]
      rw [hbm0]
      by_cases h : bm.toInt < 0 <;> simpa [h] using hsmB
    rw [hbmSEq, hbrSEq, haeEq]; exact ⟨hvlo, hvhi⟩

private theorem fb64_add_brs_eq (br64 v_babs ud c : BitVec 64) (hudLt64 : ud.toNat < 64) :
    let mask := (1#64 <<< ud) - 1#64
    let rLo := (br64 &&& mask) + (v_babs &&& mask)
    br64 >>> (ud.toNat % 64) +
      ((br64 &&& (1 : BitVec 64) <<< (ud.toNat % 64) - 1) +
       (v_babs &&& (1 : BitVec 64) <<< (ud.toNat % 64) - 1)) >>> (ud.toNat % 64) + c =
      (br64 >>> ud) + (rLo >>> ud) + c := by
  dsimp only
  have hudMod : ud.toNat % 64 = ud.toNat := Nat.mod_eq_of_lt hudLt64
  have hmask : (1 : BitVec 64) <<< (ud.toNat % 64) - 1 = (1#64 <<< ud) - 1#64 := by
    rw [hudMod, BitVec.shiftLeft_eq']; rfl
  rw [hmask, hudMod, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq']

/-! ## 1. `brep_fb64_add_wp` (fn 12) -/

public theorem brep_fb64_add_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64AddSpec xs m Q X → Func.wp Γ brep_fb64_add.body xs m Q X := by
  dsimp [brep_fb64_add]
  rintro ⟨resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨wa, wb, R, ⟨hldAM, hldAR, hldAE, hWfA⟩, ⟨hldBM, hldBR, hldBE, hWfB⟩, hmSlot, hQ⟩
  have hCallIndet :
      wp Γ Q X (.call "brep_fb64_set_indet" (as := [i64]) (bs := []) (Arg.var resPtr, ())
        (fun _ => .ret ())) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' => ?_⟩
    exact hQ w m' hwf (fun x y _ _ => henc (x + y)) hm'
  let SwapInv (am : BitVec 64) (ar : BitVec 32) (ae : BitVec 64)
      (bm : BitVec 64) (br : BitVec 32) (be : BitVec 64) : Prop :=
    be.toInt ≤ ae.toInt ∧
    Int.ofNat am.toInt.natAbs ≤ fb64MaxMid ∧ ar.toNat ≤ fb64MaxRad ∧
    Int.ofNat ae.toInt.natAbs ≤ fb64MaxExp ∧
    Int.ofNat bm.toInt.natAbs ≤ fb64MaxMid ∧ br.toNat ≤ fb64MaxRad ∧
    Int.ofNat be.toInt.natAbs ≤ fb64MaxExp ∧
    ∀ x y : CReal, wa.Encloses x → wb.Encloses y →
      ∃ u v : CReal, u + v = x + y ∧
        CReal.ofRat (dyadicVal (am.toInt - Int.ofNat ar.toNat) ae.toInt) ≤ u ∧
        u ≤ CReal.ofRat (dyadicVal (am.toInt + Int.ofNat ar.toNat) ae.toInt) ∧
        CReal.ofRat (dyadicVal (bm.toInt - Int.ofNat br.toNat) be.toInt) ≤ v ∧
        v ≤ CReal.ofRat (dyadicVal (bm.toInt + Int.ofNat br.toNat) be.toInt)
  unfold Func.wp brep_fb64_add_body
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAM ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAR ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAE ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBM ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBR ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBE ?_
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same True ?_ ?_
    · tactic => intro _ _; exact hCallIndet
    ftactic => intro Jind hJind
    fsteps_nogrp
    · tactic => exact trivial
    · tactic => exact trivial
    ftactic =>
      rename_i hfinA
      have hfinB : wb.rad_m ≠ fb64IndetRad := hc
      have hA := hWfA.resolve_left hfinA
      have hB := hWfB.resolve_left hfinB
      have haeI := bv32_sext64_toInt wa.exp
      have hbeI := bv32_sext64_toInt wb.exp
      refine FC.Ext.wp_join0_same True ?_ ?_; rotate_left
    · ftactic => intro Jza hJza
      fsteps
      · tactic =>
          rename_i har0
          have ham0 : wa.mid_m = 0#64 := hc
          obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store wb hmSlot
          exact ⟨hok0, hok1, hok2, hQ wb _ hWfB (fun x y hx hy => by
            have hx0 := fb64_exact_zero_eq_zero hx ham0 har0
            rw [hx0, CReal.zero_add]; exact hy) hm'⟩
      · tactic => exact trivial
      · tactic => exact trivial
    ftactic => intro _ _
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same True ?_ ?_; rotate_left
    · ftactic => intro Jzb hJzb
      fsteps
      · tactic =>
          rename_i hbr0
          have hbm0 : wb.mid_m = 0#64 := hc
          obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store wa hmSlot
          exact ⟨hok0, hok1, hok2, hQ wa _ hWfA (fun x y hx hy => by
            have hy0 := fb64_exact_zero_eq_zero hy hbm0 hbr0
            rw [hy0, CReal.add_zero]; exact hx) hm'⟩
      · tactic => exact trivial
      · tactic => exact trivial
    ftactic => intro _ _
    fsteps_nogrp
    ftactic =>
      refine FC.Ext.wp_join_same
        (fun xs => SwapInv xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 xs.2.2.2.2.2.1) ?_ ?_
      rotate_left
    · ftactic => intro Jsw hJsw
      fsteps
      · tactic =>
          have hA := hWfA.resolve_left hfinA; have hB := hWfB.resolve_left hfinB
          have hlt : (BitVec.signExtend 64 wa.exp).toInt <
              (BitVec.signExtend 64 wb.exp).toInt := BitVec.slt_iff_toInt_lt.mp hc
          refine ⟨by omega, hB.1, hB.2.1, by rw [hbeI]; exact hB.2.2,
            hA.1, hA.2.1, by rw [haeI]; exact hA.2.2, fun x y hx hy => ?_⟩
          have hbx := hx.resolve_left hfinA; have hby := hy.resolve_left hfinB
          refine ⟨y, x, CReal.add_comm y x, by rw [hbeI]; exact hby.1,
            by rw [hbeI]; exact hby.2, by rw [haeI]; exact hbx.1, by rw [haeI]; exact hbx.2⟩
      · tactic =>
          have hA := hWfA.resolve_left hfinA; have hB := hWfB.resolve_left hfinB
          have hle : (BitVec.signExtend 64 wb.exp).toInt ≤
              (BitVec.signExtend 64 wa.exp).toInt := by
            have hnlt : ¬ (BitVec.signExtend 64 wa.exp).toInt <
                (BitVec.signExtend 64 wb.exp).toInt := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            omega
          refine ⟨hle, hA.1, hA.2.1, by rw [haeI]; exact hA.2.2,
            hB.1, hB.2.1, by rw [hbeI]; exact hB.2.2, fun x y hx hy => ?_⟩
          have hbx := hx.resolve_left hfinA; have hby := hy.resolve_left hfinB
          refine ⟨x, y, rfl, by rw [haeI]; exact hbx.1, by rw [haeI]; exact hbx.2,
            by rw [hbeI]; exact hby.1, by rw [hbeI]; exact hby.2⟩
    ftactic =>
      intro _ ⟨am, ar, ae, bm, br, be, ⟨⟩⟩ hSw
      dsimp only at hSw
      rcases hSw with ⟨hleE, hamB, harB, haeB, hbmB, hbrB, hbeB, hPair⟩
      obtain ⟨hdiffI, hdiffN⟩ := bv64_add_diff_toInt haeB hbeB hleE
      have hae40 : Int.ofNat ae.toInt.natAbs ≤ 2 ^ 40 := by
        have h1 : fb64MaxExp = 536870912 := by decide
        have h2 : (2 ^ 40 : Int) = 1099511627776 := by decide
        rw [h1] at haeB; omega
    fsteps_nogrp
    · ftactic =>
        -- Branch 1: `diff >= 61` (far-exponent)
        have hgap : be.toInt + 61 ≤ ae.toInt := by
          have hle61 : (BitVec.ofNat 64 61).toInt ≤ (ae - be).toInt :=
            BitVec.sle_iff_toInt_le.mp hc
          have h61 : (BitVec.ofNat 64 61).toInt = 61 := by decide
          omega
        let v_extra : BitVec 64 := if bm = 0#64 ∧ br = 0#32 then 0#64 else 1#64
        let v_neg : BitVec 64 := if am.toInt < 0 then 1#64 else 0#64
        let v_aabs : BitVec 64 := if am.toInt < 0 then 0#64 - am else am
        have ham63 : am.toInt.natAbs < 2 ^ 63 := by
          have h1 : fb64MaxMid = 1152921504606846975 := by decide
          have h2 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
          rw [h1] at hamB; simp only [Int.ofNat_eq_natCast] at hamB; omega
        have habs := bv64_abs_pair am ham63
        dsimp only at habs
        refine wp_join1_pure v_extra ?_ ?_; rotate_left
      · ftactic => intro Jex hJex
        fsteps
        · tactic =>
            rename_i hbm0
            have heq : v_extra = 0#64 := ite_eq_left ⟨hbm0, hc⟩
            rw [heq] at hJex; simpa using hJex
        · tactic =>
            have heq : v_extra = 1#64 := ite_eq_right (fun h => hc h.2)
            rw [heq] at hJex; simpa using hJex
        · tactic =>
            have heq : v_extra = 1#64 := ite_eq_right (fun h => hc h.1)
            rw [heq] at hJex; simpa using hJex
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_neg ?_ ?_; rotate_left
      · ftactic => intro Jneg hJneg
        fsteps
        · tactic =>
            have heq : v_neg = 1#64 := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJneg; simpa using hJneg
        · tactic =>
            have hnlt : ¬ am.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_neg = 0#64 := ite_eq_right hnlt
            rw [heq] at hJneg; simpa using hJneg
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_aabs ?_ ?_; rotate_left
      · ftactic => intro Jaabs hJaabs
        fsteps
        · tactic =>
            have heq : v_aabs = 0#64 - am := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJaabs; simpa using hJaabs
        · tactic =>
            have hnlt : ¬ am.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_aabs = am := ite_eq_right hnlt
            rw [heq] at hJaabs; simpa using hJaabs
      ftactic => intro _
      fsteps_nogrp
      tactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPack _ m _ X ⟨R, hae40, hmSlot, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun x y hx hy => ?_) hm'
        obtain ⟨u, v, huv, hulo, huhi, hvlo, hvhi⟩ := hPair x y hx hy
        have hfar := fb64_add_encloses_far hgap hbmB hbrB hulo huhi hvlo hvhi
        dsimp only at hfar
        have habs := bv64_abs_pair am ham63
        dsimp only at habs
        have hradSum := fb64_add_far_radSum (br := br) (bm := bm) harB
        rw [← huv]
        refine henc (u + v) ?_ ?_
        · rw [habs.2, hradSum]; exact hfar.1
        · rw [habs.2, hradSum]; exact hfar.2
    · ftactic =>
        -- Branch 2: `0 ≤ diff < 61` (aligned addition)
        have hudLt61 : (ae - be).toNat < 61 := by
          have h61 : (BitVec.ofNat 64 61).toInt = 61 := by decide
          have hnle : ¬ (BitVec.ofNat 64 61).toInt ≤ (ae - be).toInt := fun h =>
            absurd (BitVec.sle_iff_toInt_le.mpr h) (by rw [hc]; decide)
          omega
        have hudLt64 : (ae - be).toNat < 64 := by omega
        have hudMod : (ae - be).toNat % 64 = (ae - be).toNat := Nat.mod_eq_of_lt hudLt64
        let ud := ae - be
        let v_bneg : BitVec 64 := if bm.toInt < 0 then 1#64 else 0#64
        let v_babs : BitVec 64 := if bm.toInt < 0 then 0#64 - bm else bm
        refine wp_join1_pure v_bneg ?_ ?_; rotate_left
      · ftactic => intro Jbneg hJbneg
        fsteps
        · tactic =>
            have heq : v_bneg = 1#64 := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJbneg; simpa using hJbneg
        · tactic =>
            have hnlt : ¬ bm.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_bneg = 0#64 := ite_eq_right hnlt
            rw [heq] at hJbneg; simpa using hJbneg
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_babs ?_ ?_; rotate_left
      · ftactic => intro Jbabs hJbabs
        fsteps
        · tactic =>
            have heq : v_babs = 0#64 - bm := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJbabs; simpa using hJbabs
        · tactic =>
            have hnlt : ¬ bm.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_babs = bm := ite_eq_right hnlt
            rw [heq] at hJbabs; simpa using hJbabs
      ftactic =>
        intro _
        let bm_s := v_babs >>> ud
        let br64 := BitVec.setWidth 64 br
        let mask := (1#64 <<< ud) - 1#64
        let rLo := (br64 &&& mask) + (v_babs &&& mask)
        let rNz : BitVec 64 := if (rLo &&& mask) ≠ 0#64 then 1#64 else 0#64
        let v_br_s : BitVec 64 :=
          if 0 < ud.toNat then (br64 >>> ud) + (rLo >>> ud) + rNz else br64
        let v_bm_signed : BitVec 64 := if v_bneg ≠ 0#64 then 0#64 - bm_s else bm_s
        obtain ⟨hbm_signed_B, hbr_s_bound, hv_aligned⟩ :=
          fb64_add_aligned_math hleE hbmB hbrB hdiffN hudLt64
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_br_s ?_ ?_; rotate_left
      · ftactic =>
          intro Jbrs hJbrs
          have hmaskDef : (1 : BitVec 64) <<< (ud.toNat % 64) - 1 = mask := by
            rw [hudMod]; dsimp only [mask]; rw [BitVec.shiftLeft_eq']; rfl
          have hbrs1 := fb64_add_brs_eq br64 v_babs ud 1#64 hudLt64
          have hbrs0 := fb64_add_brs_eq br64 v_babs ud 0#64 hudLt64
        fsteps
        · tactic =>
            rename_i hpos0
            have hpos : 0 < ud.toNat := by
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hpos0; exact hpos0
            have hne : (rLo &&& mask) ≠ 0#64 := by
              dsimp only [rLo, br64]; rw [← hmaskDef]; exact hc
            have heq : v_br_s = (br64 >>> ud) + (rLo >>> ud) + 1#64 := by
              dsimp only [v_br_s]; rw [ite_eq_left hpos]; dsimp only [rNz]; rw [ite_eq_left hne]
            rw [heq, ← hbrs1] at hJbrs; exact hJbrs
        · tactic =>
            rename_i hpos0
            have hpos : 0 < ud.toNat := by
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hpos0; exact hpos0
            have heq0 : (rLo &&& mask) = 0#64 := by
              dsimp only [rLo, br64]; rw [← hmaskDef]; exact hc
            have heq : v_br_s = (br64 >>> ud) + (rLo >>> ud) + 0#64 := by
              dsimp only [v_br_s]; rw [ite_eq_left hpos]; dsimp only [rNz]
              rw [ite_eq_right (fun h => h heq0)]
            rw [heq, ← hbrs0] at hJbrs; exact hJbrs
        · tactic =>
            have hnot : ¬ 0 < ud.toNat := by
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hc; exact hc
            have heq : v_br_s = br64 := ite_eq_right hnot
            rw [heq] at hJbrs; simpa [br64] using hJbrs
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_bm_signed ?_ ?_; rotate_left
      · ftactic =>
          intro Jbms hJbms
          have hbmsEq :
              v_babs >>> ((18446744073709551616 - be.toNat + ae.toNat) % 64) = bm_s := by
            have h1 : (18446744073709551616 - be.toNat + ae.toNat) % 64 = ud.toNat % 64 := by
              dsimp only [ud]; rw [BitVec.toNat_sub]; omega
            rw [h1, hudMod]; dsimp only [bm_s]; rw [BitVec.ushiftRight_eq']
        fsteps
        · tactic =>
            have heq : v_bm_signed = 0#64 - bm_s := ite_eq_left hc
            rw [heq, ← hbmsEq] at hJbms; simpa using hJbms
        · tactic =>
            have heq : v_bm_signed = bm_s := ite_eq_right (fun h => h hc)
            rw [heq, ← hbmsEq] at hJbms; simpa using hJbms
      ftactic =>
        intro _
        obtain ⟨hsumI, hsum63⟩ := bv64_sum_mid_toInt hamB hbm_signed_B
        let v_sum := am + v_bm_signed
        let v_sneg : BitVec 64 := if v_sum.toInt < 0 then 1#64 else 0#64
        let v_sabs : BitVec 64 := if v_sum.toInt < 0 then 0#64 - v_sum else v_sum
        have hsabs := bv64_abs_pair v_sum hsum63
        dsimp only at hsabs
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_sneg ?_ ?_; rotate_left
      · ftactic => intro Jsneg hJsneg
        fsteps
        · tactic =>
            have heq : v_sneg = 1#64 := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJsneg; simpa using hJsneg
        · tactic =>
            have hnlt : ¬ v_sum.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_sneg = 0#64 := ite_eq_right hnlt
            rw [heq] at hJsneg; simpa using hJsneg
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_sabs ?_ ?_; rotate_left
      · ftactic => intro Jsabs hJsabs
        fsteps
        · tactic =>
            have heq : v_sabs = 0#64 - v_sum := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJsabs; simpa using hJsabs
        · tactic =>
            have hnlt : ¬ v_sum.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_sabs = v_sum := ite_eq_right hnlt
            rw [heq] at hJsabs; simpa using hJsabs
      ftactic => intro _
      fsteps_nogrp
      tactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPack _ m _ X ⟨R, hae40, hmSlot, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun x y hx hy => ?_) hm'
        obtain ⟨u, v, huv, hulo, huhi, hvlo, hvhi⟩ := hPair x y hx hy
        obtain ⟨hvlo', hvhi'⟩ := hv_aligned v hvlo hvhi
        have hadd := fb64_add_encloses_raw hulo huhi hvlo' hvhi'
        have hradSum : (BitVec.setWidth 64 ar + v_br_s).toNat = ar.toNat + v_br_s.toNat := by
          have harZ := bv32_zext64_toNat ar
          have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
          rw [hmaxR] at harB
          rw [bv64_add_rad_no_overflow (by omega) hbr_s_bound, harZ]
        have hsabs := bv64_abs_pair v_sum hsum63
        dsimp only at hsabs
        rw [← huv]
        refine henc (u + v) ?_ ?_
        · rw [hsabs.2, hsumI, hradSum]; exact hadd.1
        · rw [hsabs.2, hsumI, hradSum]; exact hadd.2

/-! ## 2. `brep_fb64_sub_wp` (fn 13) -/

public theorem brep_fb64_sub_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64SubSpec xs m Q X → Func.wp Γ brep_fb64_sub.body xs m Q X := by
  dsimp [brep_fb64_sub]
  rintro ⟨resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨wa, wb, R, ⟨hldAM, hldAR, hldAE, hWfA⟩, ⟨hldBM, hldBR, hldBE, hWfB⟩, hmSlot, hQ⟩
  have hCallIndet :
      wp Γ Q X (.call "brep_fb64_set_indet" (as := [i64]) (bs := []) (Arg.var resPtr, ())
        (fun _ => .ret ())) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' => ?_⟩
    exact hQ w m' hwf (fun x y _ _ => henc (x - y)) hm'
  let SwapInv (am : BitVec 64) (ar : BitVec 32) (ae : BitVec 64)
      (bm : BitVec 64) (br : BitVec 32) (be : BitVec 64) : Prop :=
    be.toInt ≤ ae.toInt ∧
    Int.ofNat am.toInt.natAbs ≤ fb64MaxMid ∧ ar.toNat ≤ fb64MaxRad ∧
    Int.ofNat ae.toInt.natAbs ≤ fb64MaxExp ∧
    Int.ofNat bm.toInt.natAbs ≤ fb64MaxMid ∧ br.toNat ≤ fb64MaxRad ∧
    Int.ofNat be.toInt.natAbs ≤ fb64MaxExp ∧
    ∀ x y : CReal, wa.Encloses x → wb.Encloses y →
      ∃ u v : CReal, u + v = x - y ∧
        CReal.ofRat (dyadicVal (am.toInt - Int.ofNat ar.toNat) ae.toInt) ≤ u ∧
        u ≤ CReal.ofRat (dyadicVal (am.toInt + Int.ofNat ar.toNat) ae.toInt) ∧
        CReal.ofRat (dyadicVal (bm.toInt - Int.ofNat br.toNat) be.toInt) ≤ v ∧
        v ≤ CReal.ofRat (dyadicVal (bm.toInt + Int.ofNat br.toNat) be.toInt)
  unfold Func.wp brep_fb64_sub_body
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAM ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAR ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAE ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBM ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBR ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBE ?_
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same True ?_ ?_
    · tactic => intro _ _; exact hCallIndet
    ftactic => intro Jind hJind
    fsteps_nogrp
    · tactic => exact trivial
    · tactic => exact trivial
    ftactic =>
      rename_i hfinA
      have hfinB : wb.rad_m ≠ fb64IndetRad := hc
      have hA := hWfA.resolve_left hfinA
      have hB := hWfB.resolve_left hfinB
      have haeI := bv32_sext64_toInt wa.exp
      have hbeI := bv32_sext64_toInt wb.exp
      have hnbmB : Int.ofNat (0#64 - wb.mid_m).toInt.natAbs ≤ fb64MaxMid := by
        have hmaxM : fb64MaxMid = 1152921504606846975 := by decide
        have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
        have h1 := hB.1; rw [hmaxM] at h1 ⊢
        simp only [Int.ofNat_eq_natCast] at h1 ⊢
        rw [BitVec.zero_sub, BitVec.toInt_neg, Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      refine FC.Ext.wp_join0_same True ?_ ?_; rotate_left
    · ftactic => intro Jzb hJzb
      fsteps
      · tactic =>
          rename_i hbr0
          have hbm0 : wb.mid_m = 0#64 := hc
          obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store wa hmSlot
          exact ⟨hok0, hok1, hok2, hQ wa _ hWfA (fun x y hx hy => by
            have hy0 := fb64_exact_zero_eq_zero hy hbm0 hbr0
            have hsub0 : x - y = x := by rw [hy0]; grind
            rw [hsub0]; exact hx) hm'⟩
      · tactic => exact trivial
      · tactic => exact trivial
    ftactic => intro _ _
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same True ?_ ?_; rotate_left
    · ftactic => intro Jza hJza
      fsteps
      · tactic =>
          rename_i har0
          have ham0 : wa.mid_m = 0#64 := hc
          let wneg : Fb64Word := ⟨0#64 - wb.mid_m, wb.rad_m, wb.exp⟩
          have hB := hWfB.resolve_left hfinB
          have hWfNeg : wneg.Wf := Or.inr ⟨hnbmB, hB.2.1, hB.2.2⟩
          obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store wneg hmSlot
          exact ⟨hok0, hok1, hok2, hQ wneg _ hWfNeg (fun x y hx hy => by
            have hx0 := fb64_exact_zero_eq_zero hx ham0 har0
            rw [CReal.sub_eq_add_neg, hx0, CReal.zero_add]
            exact fb64_neg_encloses hWfB hy hfinB) hm'⟩
      · tactic => exact trivial
      · tactic => exact trivial
    ftactic => intro _ _
    fsteps_nogrp
    ftactic =>
      refine FC.Ext.wp_join_same
        (fun xs => SwapInv xs.1 xs.2.1 xs.2.2.2.2.1 xs.2.2.2.1 xs.2.2.1 xs.2.2.2.2.2.1) ?_ ?_
      rotate_left
    · ftactic => intro Jsw hJsw
      fsteps
      · tactic =>
          have hA := hWfA.resolve_left hfinA; have hB := hWfB.resolve_left hfinB
          have hlt : (BitVec.signExtend 64 wa.exp).toInt <
              (BitVec.signExtend 64 wb.exp).toInt := BitVec.slt_iff_toInt_lt.mp hc
          refine ⟨by omega, hnbmB, hB.2.1, by rw [hbeI]; exact hB.2.2,
            hA.1, hA.2.1, by rw [haeI]; exact hA.2.2, fun x y hx hy => ?_⟩
          have hbx := hx.resolve_left hfinA
          have hny := (fb64_neg_encloses hWfB hy hfinB).resolve_left hfinB
          refine ⟨-y, x, by rw [CReal.add_comm, CReal.sub_eq_add_neg],
            by rw [hbeI]; exact hny.1, by rw [hbeI]; exact hny.2,
            by rw [haeI]; exact hbx.1, by rw [haeI]; exact hbx.2⟩
      · tactic =>
          have hA := hWfA.resolve_left hfinA; have hB := hWfB.resolve_left hfinB
          have hle : (BitVec.signExtend 64 wb.exp).toInt ≤
              (BitVec.signExtend 64 wa.exp).toInt := by
            have hnlt : ¬ (BitVec.signExtend 64 wa.exp).toInt <
                (BitVec.signExtend 64 wb.exp).toInt := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            omega
          refine ⟨hle, hA.1, hA.2.1, by rw [haeI]; exact hA.2.2,
            hnbmB, hB.2.1, by rw [hbeI]; exact hB.2.2, fun x y hx hy => ?_⟩
          have hbx := hx.resolve_left hfinA
          have hny := (fb64_neg_encloses hWfB hy hfinB).resolve_left hfinB
          refine ⟨x, -y, (CReal.sub_eq_add_neg x y).symm,
            by rw [haeI]; exact hbx.1, by rw [haeI]; exact hbx.2,
            by rw [hbeI]; exact hny.1, by rw [hbeI]; exact hny.2⟩
    ftactic =>
      intro _ ⟨am, ar, br, bm, ae, be, ⟨⟩⟩ hSw
      dsimp only at hSw
      rcases hSw with ⟨hleE, hamB, harB, haeB, hbmB, hbrB, hbeB, hPair⟩
      obtain ⟨hdiffI, hdiffN⟩ := bv64_add_diff_toInt haeB hbeB hleE
      have hae40 : Int.ofNat ae.toInt.natAbs ≤ 2 ^ 40 := by
        have h1 : fb64MaxExp = 536870912 := by decide
        have h2 : (2 ^ 40 : Int) = 1099511627776 := by decide
        rw [h1] at haeB; omega
    fsteps_nogrp
    · ftactic =>
        -- Branch 1: `diff >= 61` (far-exponent)
        have hgap : be.toInt + 61 ≤ ae.toInt := by
          have hle61 : (BitVec.ofNat 64 61).toInt ≤ (ae - be).toInt :=
            BitVec.sle_iff_toInt_le.mp hc
          have h61 : (BitVec.ofNat 64 61).toInt = 61 := by decide
          omega
        let v_extra : BitVec 64 := if bm = 0#64 ∧ br = 0#32 then 0#64 else 1#64
        let v_neg : BitVec 64 := if am.toInt < 0 then 1#64 else 0#64
        let v_aabs : BitVec 64 := if am.toInt < 0 then 0#64 - am else am
        have ham63 : am.toInt.natAbs < 2 ^ 63 := by
          have h1 : fb64MaxMid = 1152921504606846975 := by decide
          have h2 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
          rw [h1] at hamB; simp only [Int.ofNat_eq_natCast] at hamB; omega
        have habs := bv64_abs_pair am ham63
        dsimp only at habs
        refine wp_join1_pure v_extra ?_ ?_; rotate_left
      · ftactic => intro Jex hJex
        fsteps
        · tactic =>
            rename_i hbm0
            have heq : v_extra = 0#64 := ite_eq_left ⟨hbm0, hc⟩
            rw [heq] at hJex; simpa using hJex
        · tactic =>
            have heq : v_extra = 1#64 := ite_eq_right (fun h => hc h.2)
            rw [heq] at hJex; simpa using hJex
        · tactic =>
            have heq : v_extra = 1#64 := ite_eq_right (fun h => hc h.1)
            rw [heq] at hJex; simpa using hJex
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_neg ?_ ?_; rotate_left
      · ftactic => intro Jneg hJneg
        fsteps
        · tactic =>
            have heq : v_neg = 1#64 := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJneg; simpa using hJneg
        · tactic =>
            have hnlt : ¬ am.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_neg = 0#64 := ite_eq_right hnlt
            rw [heq] at hJneg; simpa using hJneg
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_aabs ?_ ?_; rotate_left
      · ftactic => intro Jaabs hJaabs
        fsteps
        · tactic =>
            have heq : v_aabs = 0#64 - am := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJaabs; simpa using hJaabs
        · tactic =>
            have hnlt : ¬ am.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_aabs = am := ite_eq_right hnlt
            rw [heq] at hJaabs; simpa using hJaabs
      ftactic => intro _
      fsteps_nogrp
      tactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPack _ m _ X ⟨R, hae40, hmSlot, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun x y hx hy => ?_) hm'
        obtain ⟨u, v, huv, hulo, huhi, hvlo, hvhi⟩ := hPair x y hx hy
        have hfar := fb64_add_encloses_far hgap hbmB hbrB hulo huhi hvlo hvhi
        dsimp only at hfar
        have habs := bv64_abs_pair am ham63
        dsimp only at habs
        have hradSum := fb64_add_far_radSum (br := br) (bm := bm) harB
        rw [← huv]
        refine henc (u + v) ?_ ?_
        · rw [habs.2, hradSum]; exact hfar.1
        · rw [habs.2, hradSum]; exact hfar.2
    · ftactic =>
        -- Branch 2: `0 ≤ diff < 61` (aligned subtraction)
        have hudLt61 : (ae - be).toNat < 61 := by
          have h61 : (BitVec.ofNat 64 61).toInt = 61 := by decide
          have hnle : ¬ (BitVec.ofNat 64 61).toInt ≤ (ae - be).toInt := fun h =>
            absurd (BitVec.sle_iff_toInt_le.mpr h) (by rw [hc]; decide)
          omega
        have hudLt64 : (ae - be).toNat < 64 := by omega
        have hudMod : (ae - be).toNat % 64 = (ae - be).toNat := Nat.mod_eq_of_lt hudLt64
        let ud := ae - be
        let v_bneg : BitVec 64 := if bm.toInt < 0 then 1#64 else 0#64
        let v_babs : BitVec 64 := if bm.toInt < 0 then 0#64 - bm else bm
        refine wp_join1_pure v_bneg ?_ ?_; rotate_left
      · ftactic => intro Jbneg hJbneg
        fsteps
        · tactic =>
            have heq : v_bneg = 1#64 := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJbneg; simpa using hJbneg
        · tactic =>
            have hnlt : ¬ bm.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_bneg = 0#64 := ite_eq_right hnlt
            rw [heq] at hJbneg; simpa using hJbneg
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_babs ?_ ?_; rotate_left
      · ftactic => intro Jbabs hJbabs
        fsteps
        · tactic =>
            have heq : v_babs = 0#64 - bm := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJbabs; simpa using hJbabs
        · tactic =>
            have hnlt : ¬ bm.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_babs = bm := ite_eq_right hnlt
            rw [heq] at hJbabs; simpa using hJbabs
      ftactic =>
        intro _
        let bm_s := v_babs >>> ud
        let br64 := BitVec.setWidth 64 br
        let mask := (1#64 <<< ud) - 1#64
        let rLo := (br64 &&& mask) + (v_babs &&& mask)
        let rNz : BitVec 64 := if (rLo &&& mask) ≠ 0#64 then 1#64 else 0#64
        let v_br_s : BitVec 64 :=
          if 0 < ud.toNat then (br64 >>> ud) + (rLo >>> ud) + rNz else br64
        let v_bm_signed : BitVec 64 := if v_bneg ≠ 0#64 then 0#64 - bm_s else bm_s
        obtain ⟨hbm_signed_B, hbr_s_bound, hv_aligned⟩ :=
          fb64_add_aligned_math hleE hbmB hbrB hdiffN hudLt64
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_br_s ?_ ?_; rotate_left
      · ftactic =>
          intro Jbrs hJbrs
          have hmaskDef : (1 : BitVec 64) <<< (ud.toNat % 64) - 1 = mask := by
            rw [hudMod]; dsimp only [mask]; rw [BitVec.shiftLeft_eq']; rfl
          have hbrs1 := fb64_add_brs_eq br64 v_babs ud 1#64 hudLt64
          have hbrs0 := fb64_add_brs_eq br64 v_babs ud 0#64 hudLt64
        fsteps
        · tactic =>
            rename_i hpos0
            have hpos : 0 < ud.toNat := by
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hpos0; exact hpos0
            have hne : (rLo &&& mask) ≠ 0#64 := by
              dsimp only [rLo, br64]; rw [← hmaskDef]; exact hc
            have heq : v_br_s = (br64 >>> ud) + (rLo >>> ud) + 1#64 := by
              dsimp only [v_br_s]; rw [ite_eq_left hpos]; dsimp only [rNz]; rw [ite_eq_left hne]
            rw [heq, ← hbrs1] at hJbrs; exact hJbrs
        · tactic =>
            rename_i hpos0
            have hpos : 0 < ud.toNat := by
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hpos0; exact hpos0
            have heq0 : (rLo &&& mask) = 0#64 := by
              dsimp only [rLo, br64]; rw [← hmaskDef]; exact hc
            have heq : v_br_s = (br64 >>> ud) + (rLo >>> ud) + 0#64 := by
              dsimp only [v_br_s]; rw [ite_eq_left hpos]; dsimp only [rNz]
              rw [ite_eq_right (fun h => h heq0)]
            rw [heq, ← hbrs0] at hJbrs; exact hJbrs
        · tactic =>
            have hnot : ¬ 0 < ud.toNat := by
              have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hc; exact hc
            have heq : v_br_s = br64 := ite_eq_right hnot
            rw [heq] at hJbrs; simpa [br64] using hJbrs
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_bm_signed ?_ ?_; rotate_left
      · ftactic =>
          intro Jbms hJbms
          have hbmsEq :
              v_babs >>> ((18446744073709551616 - be.toNat + ae.toNat) % 64) = bm_s := by
            have h1 : (18446744073709551616 - be.toNat + ae.toNat) % 64 = ud.toNat % 64 := by
              dsimp only [ud]; rw [BitVec.toNat_sub]; omega
            rw [h1, hudMod]; dsimp only [bm_s]; rw [BitVec.ushiftRight_eq']
        fsteps
        · tactic =>
            have heq : v_bm_signed = 0#64 - bm_s := ite_eq_left hc
            rw [heq, ← hbmsEq] at hJbms; simpa using hJbms
        · tactic =>
            have heq : v_bm_signed = bm_s := ite_eq_right (fun h => h hc)
            rw [heq, ← hbmsEq] at hJbms; simpa using hJbms
      ftactic =>
        intro _
        obtain ⟨hsumI, hsum63⟩ := bv64_sum_mid_toInt hamB hbm_signed_B
        let v_sum := am + v_bm_signed
        let v_sneg : BitVec 64 := if v_sum.toInt < 0 then 1#64 else 0#64
        let v_sabs : BitVec 64 := if v_sum.toInt < 0 then 0#64 - v_sum else v_sum
        have hsabs := bv64_abs_pair v_sum hsum63
        dsimp only at hsabs
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_sneg ?_ ?_; rotate_left
      · ftactic => intro Jsneg hJsneg
        fsteps
        · tactic =>
            have heq : v_sneg = 1#64 := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJsneg; simpa using hJsneg
        · tactic =>
            have hnlt : ¬ v_sum.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_sneg = 0#64 := ite_eq_right hnlt
            rw [heq] at hJsneg; simpa using hJsneg
      ftactic => intro _
      fsteps_nogrp
      ftactic => refine wp_join1_pure v_sabs ?_ ?_; rotate_left
      · ftactic => intro Jsabs hJsabs
        fsteps
        · tactic =>
            have heq : v_sabs = 0#64 - v_sum := ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc)
            rw [heq] at hJsabs; simpa using hJsabs
        · tactic =>
            have hnlt : ¬ v_sum.toInt < 0 := fun h =>
              absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
            have heq : v_sabs = v_sum := ite_eq_right hnlt
            rw [heq] at hJsabs; simpa using hJsabs
      ftactic => intro _
      fsteps_nogrp
      tactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPack _ m _ X ⟨R, hae40, hmSlot, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun x y hx hy => ?_) hm'
        obtain ⟨u, v, huv, hulo, huhi, hvlo, hvhi⟩ := hPair x y hx hy
        obtain ⟨hvlo', hvhi'⟩ := hv_aligned v hvlo hvhi
        have hadd := fb64_add_encloses_raw hulo huhi hvlo' hvhi'
        have hradSum : (BitVec.setWidth 64 ar + v_br_s).toNat = ar.toNat + v_br_s.toNat := by
          have harZ := bv32_zext64_toNat ar
          have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
          rw [hmaxR] at harB
          rw [bv64_add_rad_no_overflow (by omega) hbr_s_bound, harZ]
        have hsabs := bv64_abs_pair v_sum hsum63
        dsimp only at hsabs
        rw [← huv]
        refine henc (u + v) ?_ ?_
        · rw [hsabs.2, hsumI, hradSum]; exact hadd.1
        · rw [hsabs.2, hsumI, hradSum]; exact hadd.2

/-! ## Shared 128-Bit Shift & Multiplication Helpers -/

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

private theorem bv64_mul_sign_eq (am bm : BitVec 64) :
    let aneg : BitVec 64 := if am.toInt < 0 then 1#64 else 0#64
    let bneg : BitVec 64 := if bm.toInt < 0 then 1#64 else 0#64
    (if (aneg ^^^ bneg) ≠ 0#64 then -(Int.ofNat (am.toInt.natAbs * bm.toInt.natAbs))
     else Int.ofNat (am.toInt.natAbs * bm.toInt.natAbs)) = am.toInt * bm.toInt := by
  dsimp only
  by_cases ha : am.toInt < 0 <;> by_cases hb : bm.toInt < 0
  · simp only [ha, hb, ↓reduceIte, BitVec.xor_self, ne_eq, not_true_eq_false, Int.ofNat_eq_natCast]
    have h1 : am.toInt = -(am.toInt.natAbs : Int) := by omega
    have h2 : bm.toInt = -(bm.toInt.natAbs : Int) := by omega
    conv => rhs; rw [h1, h2]
    rw [Int.neg_mul_neg, Int.natCast_mul]
  · simp only [ha, hb, ↓reduceIte, BitVec.xor_zero, ne_eq,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, not_false_eq_true, Int.ofNat_eq_natCast]
    have h1 : am.toInt = -(am.toInt.natAbs : Int) := by omega
    have h2 : bm.toInt = (bm.toInt.natAbs : Int) := by omega
    conv => rhs; rw [h1, h2]
    rw [Int.neg_mul, Int.natCast_mul]
  · simp only [ha, hb, ↓reduceIte, BitVec.zero_xor, ne_eq,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, not_false_eq_true, Int.ofNat_eq_natCast]
    have h1 : am.toInt = (am.toInt.natAbs : Int) := by omega
    have h2 : bm.toInt = -(bm.toInt.natAbs : Int) := by omega
    conv => rhs; rw [h1, h2]
    rw [Int.mul_neg, Int.natCast_mul]
  · simp only [ha, hb, ↓reduceIte, BitVec.xor_self, ne_eq, not_true_eq_false, Int.ofNat_eq_natCast]
    have h1 : am.toInt = (am.toInt.natAbs : Int) := by omega
    have h2 : bm.toInt = (bm.toInt.natAbs : Int) := by omega
    conv => rhs; rw [h1, h2]
    rw [Int.natCast_mul]

private theorem nat_add_rearr1 (a b c d e : Nat) :
    (a + b + c) + (d + e) = (a + b) + (d + c) + e := by omega

private theorem nat_add_rearr2 (a b c d e : Nat) :
    (a + b) + (c + d) + e = (a + c) + (b + d) + e := by omega

private theorem mul_err_u128_eq (ma mb : BitVec 64) (ar br : BitVec 32)
    (hmaB : ma.toNat < 2 ^ 60) (hmbB : mb.toNat < 2 ^ 60)
    (harB : ar.toNat ≤ fb64MaxRad) (hbrB : br.toNat ≤ fb64MaxRad) :
    let ra64 := BitVec.setWidth 64 ar
    let rb64 := BitVec.setWidth 64 br
    let e1lo := ma * rb64
    let e2lo := mb * ra64
    let elo1 := e1lo + e2lo
    let e3 := ra64 * rb64
    let c1v : BitVec 64 := if decide (2 ^ 64 ≤ e1lo.toNat + e2lo.toNat) then 1#64 else 0#64
    let c2v : BitVec 64 := if decide (2 ^ 64 ≤ elo1.toNat + e3.toNat) then 1#64 else 0#64
    let elo := elo1 + e3
    let ehi := BitVec.ofNat 64 (ma.toNat * rb64.toNat / 2 ^ 64) +
      BitVec.ofNat 64 (mb.toNat * ra64.toNat / 2 ^ 64) + c1v + c2v
    ehi.toNat * 2 ^ 64 + elo.toNat =
      ma.toNat * br.toNat + mb.toNat * ar.toNat + ar.toNat * br.toNat ∧
    ehi.toNat < 2 ^ 60 := by
  dsimp only
  let ra64 := BitVec.setWidth 64 ar
  let rb64 := BitVec.setWidth 64 br
  let e1lo := ma * rb64
  let e2lo := mb * ra64
  let elo1 := e1lo + e2lo
  let e3 := ra64 * rb64
  let c1v : BitVec 64 := if decide (2 ^ 64 ≤ e1lo.toNat + e2lo.toNat) then 1#64 else 0#64
  let c2v : BitVec 64 := if decide (2 ^ 64 ≤ elo1.toNat + e3.toNat) then 1#64 else 0#64
  have h1 := umul128_hi_lo_eq ma rb64
  have h2 := umul128_hi_lo_eq mb ra64
  have ha1 := addc64_false_nat e1lo e2lo
  have ha2 := addc64_false_nat elo1 e3
  have hraZ := bv32_zext64_toNat ar
  have hrbZ := bv32_zext64_toNat br
  have hmaxR : fb64MaxRad = 0x3FFFFFFF := rfl
  have hrA : ra64.toNat < 2 ^ 30 := by rw [hmaxR] at harB; dsimp only [ra64]; rw [hraZ]; omega
  have hrB : rb64.toNat < 2 ^ 30 := by rw [hmaxR] at hbrB; dsimp only [rb64]; rw [hrbZ]; omega
  have he3Eq : e3.toNat = ra64.toNat * rb64.toNat := by
    dsimp only [e3]; rw [BitVec.toNat_mul]
    have hlt : ra64.toNat * rb64.toNat < 2 ^ 64 := by
      calc ra64.toNat * rb64.toNat < 2 ^ 30 * 2 ^ 30 := Nat.mul_lt_mul'' hrA hrB
        _ < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt hlt
  have hpow90 : 2 ^ 60 * 2 ^ 30 = 2 ^ 64 * 2 ^ 26 :=
    calc 2 ^ 60 * 2 ^ 30 = 2 ^ (60 + 30) := (Nat.pow_add 2 60 30).symm
      _ = 2 ^ (64 + 26) := rfl
      _ = 2 ^ 64 * 2 ^ 26 := Nat.pow_add 2 64 26
  have hhi1Lt : (BitVec.ofNat 64 (ma.toNat * rb64.toNat / 2 ^ 64)).toNat < 2 ^ 26 := by
    have hprod : ma.toNat * rb64.toNat < 2 ^ 60 * 2 ^ 30 := Nat.mul_lt_mul'' hmaB hrB
    have hdiv : ma.toNat * rb64.toNat / 2 ^ 64 < 2 ^ 26 :=
      Nat.div_lt_of_lt_mul (by rw [← hpow90]; exact hprod)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hdiv (by decide))]; exact hdiv
  have hhi2Lt : (BitVec.ofNat 64 (mb.toNat * ra64.toNat / 2 ^ 64)).toNat < 2 ^ 26 := by
    have hprod : mb.toNat * ra64.toNat < 2 ^ 60 * 2 ^ 30 := Nat.mul_lt_mul'' hmbB hrA
    have hdiv : mb.toNat * ra64.toNat / 2 ^ 64 < 2 ^ 26 :=
      Nat.div_lt_of_lt_mul (by rw [← hpow90]; exact hprod)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hdiv (by decide))]; exact hdiv
  have hc1Le : c1v.toNat ≤ 1 := by dsimp only [c1v]; split <;> decide
  have hc2Le : c2v.toNat ≤ 1 := by dsimp only [c2v]; split <;> decide
  have hc1Eq :
      c1v.toNat * 2 ^ 64 = if decide (2 ^ 64 ≤ e1lo.toNat + e2lo.toNat) then 2 ^ 64 else 0 := by
    dsimp only [c1v]; split <;> decide
  have hc2Eq :
      c2v.toNat * 2 ^ 64 = if decide (2 ^ 64 ≤ elo1.toNat + e3.toNat) then 2 ^ 64 else 0 := by
    dsimp only [c2v]; split <;> decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h226 : (2 ^ 26 : Nat) = 67108864 := by decide
  have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
  have hehiN : (BitVec.ofNat 64 (ma.toNat * rb64.toNat / 2 ^ 64) +
      BitVec.ofNat 64 (mb.toNat * ra64.toNat / 2 ^ 64) + c1v + c2v).toNat =
      (BitVec.ofNat 64 (ma.toNat * rb64.toNat / 2 ^ 64)).toNat +
      (BitVec.ofNat 64 (mb.toNat * ra64.toNat / 2 ^ 64)).toNat + c1v.toNat + c2v.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have htot : (BitVec.ofNat 64 (ma.toNat * rb64.toNat / 2 ^ 64) +
      BitVec.ofNat 64 (mb.toNat * ra64.toNat / 2 ^ 64) + c1v + c2v).toNat * 2 ^ 64 +
      (elo1 + e3).toNat =
      ma.toNat * rb64.toNat + mb.toNat * ra64.toNat + ra64.toNat * rb64.toNat := by
    rw [hehiN, Nat.add_mul, Nat.add_mul, Nat.add_mul, hc1Eq, hc2Eq, ← he3Eq]
    dsimp only [elo1, e1lo, e2lo] at ha1 ha2 ⊢
    have hstep1 :
        (BitVec.ofNat 64 (ma.toNat * rb64.toNat / 2 ^ 64)).toNat * 2 ^ 64 +
        (BitVec.ofNat 64 (mb.toNat * ra64.toNat / 2 ^ 64)).toNat * 2 ^ 64 +
        (if decide (2 ^ 64 ≤ (ma * rb64).toNat + (mb * ra64).toNat) then 2 ^ 64 else 0) +
        (if decide (2 ^ 64 ≤ (ma * rb64 + mb * ra64).toNat + e3.toNat) then 2 ^ 64 else 0) +
        (ma * rb64 + mb * ra64 + e3).toNat =
        ((BitVec.ofNat 64 (ma.toNat * rb64.toNat / 2 ^ 64)).toNat * 2 ^ 64 +
         (BitVec.ofNat 64 (mb.toNat * ra64.toNat / 2 ^ 64)).toNat * 2 ^ 64 +
         (if decide (2 ^ 64 ≤ (ma * rb64).toNat + (mb * ra64).toNat) then 2 ^ 64 else 0)) +
        ((ma * rb64 + mb * ra64 + e3).toNat +
         if decide (2 ^ 64 ≤ (ma * rb64 + mb * ra64).toNat + e3.toNat) then 2 ^ 64 else 0) := by
      rw [Nat.add_assoc,
        Nat.add_comm (if decide (2 ^ 64 ≤ (ma * rb64 + mb * ra64).toNat + e3.toNat)
          then 2 ^ 64 else 0)]
    rw [hstep1, ha2, nat_add_rearr1, ha1, nat_add_rearr2, h1, h2]
  refine ⟨?_, by rw [hehiN]; omega⟩
  dsimp only [ra64, rb64] at htot
  rw [htot, hraZ, hrbZ]

private theorem bv64_mul_exp_sum {ae be : BitVec 32} {s : BitVec 64}
    (haeB : Int.ofNat ae.toInt.natAbs ≤ fb64MaxExp)
    (hbeB : Int.ofNat be.toInt.natAbs ≤ fb64MaxExp)
    (hs120 : s.toNat < 120) :
    let e := BitVec.signExtend 64 ae + BitVec.signExtend 64 be + s
    e.toInt = ae.toInt + be.toInt + Int.ofNat s.toNat ∧
    Int.ofNat e.toInt.natAbs ≤ 2 ^ 40 := by
  dsimp only
  have hmaxE : fb64MaxExp = 536870912 := by decide
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
  rw [hmaxE] at haeB hbeB; simp only [Int.ofNat_eq_natCast] at haeB hbeB
  have haeI := bv32_sext64_toInt ae
  have hbeI := bv32_sext64_toInt be
  have hsI : s.toInt = Int.ofNat s.toNat := by
    have h := BitVec.toInt_eq_toNat_cond s
    have hlt : 2 * s.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h
    simpa [Int.ofNat_eq_natCast] using h
  have h1 : (BitVec.signExtend 64 ae + BitVec.signExtend 64 be).toInt = ae.toInt + be.toInt := by
    rw [BitVec.toInt_add, haeI, hbeI, Int.bmod_eq_of_le (by omega) (by omega)]
  have h2 : (BitVec.signExtend 64 ae + BitVec.signExtend 64 be + s).toInt =
      ae.toInt + be.toInt + Int.ofNat s.toNat := by
    rw [BitVec.toInt_add, h1, hsI]; simp only [Int.ofNat_eq_natCast]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  exact ⟨h2, by rw [h2]; simp only [Int.ofNat_eq_natCast]; omega⟩

private theorem fb64_mul_pack_bounds {wa wb : Fb64Word}
    {plo phi elo ehi s negV m_out rem_nz r_out : BitVec 64} {x y : CReal}
    (hfinA : wa.rad_m ≠ fb64IndetRad) (hfinB : wb.rad_m ≠ fb64IndetRad)
    (hx : wa.Encloses x) (hy : wb.Encloses y)
    (hP_eq : phi.toNat * 2 ^ 64 + plo.toNat = wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs)
    (hE_eq : ehi.toNat * 2 ^ 64 + elo.toNat =
      wa.mid_m.toInt.natAbs * wb.rad_m.toNat + wb.mid_m.toInt.natAbs * wa.rad_m.toNat +
      wa.rad_m.toNat * wb.rad_m.toNat)
    (hsignMul :
      (if negV ≠ 0#64 then -(Int.ofNat (wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs))
       else Int.ofNat (wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs)) =
      wa.mid_m.toInt * wb.mid_m.toInt)
    (hPost : Shift128Post plo phi elo ehi s m_out rem_nz r_out)
    (hexp : (BitVec.signExtend 64 wa.exp + BitVec.signExtend 64 wb.exp + s).toInt =
      wa.exp.toInt + wb.exp.toInt + Int.ofNat s.toNat) :
    let sm : Int := if negV ≠ 0#64 then -(Int.ofNat m_out.toNat) else Int.ofNat m_out.toNat
    let e : Int := (BitVec.signExtend 64 wa.exp + BitVec.signExtend 64 wb.exp + s).toInt
    CReal.ofRat (dyadicVal (sm - Int.ofNat (r_out + rem_nz).toNat) e) ≤ x * y ∧
    x * y ≤ CReal.ofRat (dyadicVal (sm + Int.ofNat (r_out + rem_nz).toNat) e) := by
  dsimp only
  obtain ⟨hmOut, hremOut, hrOut, hrNoOv⟩ := hPost
  have hbx := hx.resolve_left hfinA
  have hby := hy.resolve_left hfinB
  have hraw := fb64_mul_encloses_raw hbx.1 hbx.2 hby.1 hby.2
  dsimp only at hraw
  have hdec : (if (decide (negV ≠ 0#64)) = true then
        -(Int.ofNat (wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs))
      else Int.ofNat (wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs)) =
      wa.mid_m.toInt * wb.mid_m.toInt := by
    simp only [decide_eq_true_eq]; exact hsignMul
  have hsplit := fb64_encloses_of_shift_up_split_ceil
    (x := x * y) (neg := decide (negV ≠ 0#64))
    (am := phi.toNat * 2 ^ 64 + plo.toNat)
    (rad := ehi.toNat * 2 ^ 64 + elo.toNat)
    (s := s.toNat) (e := wa.exp.toInt + wb.exp.toInt)
    (by rw [hP_eq, hE_eq, hdec]; exact hraw.1)
    (by rw [hP_eq, hE_eq, hdec]; exact hraw.2)
  dsimp only at hsplit
  have hradTot : (r_out + rem_nz).toNat =
      ((ehi.toNat * 2 ^ 64 + elo.toNat) / 2 ^ s.toNat +
        if (ehi.toNat * 2 ^ 64 + elo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0) +
      if (phi.toNat * 2 ^ 64 + plo.toNat) % 2 ^ s.toNat ≠ 0 then 1 else 0 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hrNoOv, hrOut, hremOut]
  rw [hmOut, hradTot, hexp]
  exact ⟨by simpa using hsplit.1, by simpa using hsplit.2⟩

/-! ## 3. `brep_fb64_mul_wp` (fn 14) -/

public theorem brep_fb64_mul_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64MulSpec xs m Q X → Func.wp Γ brep_fb64_mul.body xs m Q X := by
  dsimp [brep_fb64_mul]
  rintro ⟨resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨wa, wb, R, ⟨hldAM, hldAR, hldAE, hWfA⟩, ⟨hldBM, hldBR, hldBE, hWfB⟩, hmSlot, hQ⟩
  have hCallIndet :
      wp Γ Q X (.call "brep_fb64_set_indet" (as := [i64]) (bs := []) (Arg.var resPtr, ())
        (fun _ => .ret ())) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' => ?_⟩
    exact hQ w m' hwf (fun x y _ _ => henc (x * y)) hm'
  unfold Func.wp brep_fb64_mul_body
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAM ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAR ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldAE ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBM ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBR ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldBE ?_
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same True ?_ ?_
    · tactic => intro _ _; exact hCallIndet
    ftactic => intro Jind hJind
    fsteps_nogrp
    · tactic => exact trivial
    · tactic => exact trivial
    ftactic =>
      rename_i hfinA
      have hfinB : wb.rad_m ≠ fb64IndetRad := hc
      have hA := hWfA.resolve_left hfinA
      have hB := hWfB.resolve_left hfinB
      have ham63 : wa.mid_m.toInt.natAbs < 2 ^ 63 := by
        have h1 : fb64MaxMid = 1152921504606846975 := by decide
        have h2 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
        have h := hA.1; rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
      have hbm63 : wb.mid_m.toInt.natAbs < 2 ^ 63 := by
        have h1 : fb64MaxMid = 1152921504606846975 := by decide
        have h2 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
        have h := hB.1; rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
      obtain ⟨v_aneg, hv_aneg⟩ :
          ∃ x : BitVec 64, x = if wa.mid_m.toInt < 0 then 1#64 else 0#64 := ⟨_, rfl⟩
      obtain ⟨v_bneg, hv_bneg⟩ :
          ∃ x : BitVec 64, x = if wb.mid_m.toInt < 0 then 1#64 else 0#64 := ⟨_, rfl⟩
      obtain ⟨v_ma, hv_ma⟩ :
          ∃ x : BitVec 64, x = if wa.mid_m.toInt < 0 then 0#64 - wa.mid_m else wa.mid_m :=
        ⟨_, rfl⟩
      obtain ⟨v_mb, hv_mb⟩ :
          ∃ x : BitVec 64, x = if wb.mid_m.toInt < 0 then 0#64 - wb.mid_m else wb.mid_m :=
        ⟨_, rfl⟩
      have hmaEq : v_ma.toNat = wa.mid_m.toInt.natAbs := by
        rw [hv_ma]; exact (bv64_abs_pair wa.mid_m ham63).1
      have hmbEq : v_mb.toNat = wb.mid_m.toInt.natAbs := by
        rw [hv_mb]; exact (bv64_abs_pair wb.mid_m hbm63).1
      refine wp_join1_pure v_aneg ?_ ?_; rotate_left
    · ftactic => intro Janeg hJaneg
      fsteps
      · tactic =>
          have heq : v_aneg = 1#64 := hv_aneg.trans (ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc))
          rw [heq] at hJaneg; simpa using hJaneg
      · tactic =>
          have hnlt : ¬ wa.mid_m.toInt < 0 := fun h =>
            absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          have heq : v_aneg = 0#64 := hv_aneg.trans (ite_eq_right hnlt)
          rw [heq] at hJaneg; simpa using hJaneg
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_bneg ?_ ?_; rotate_left
    · ftactic => intro Jbneg hJbneg
      fsteps
      · tactic =>
          have heq : v_bneg = 1#64 := hv_bneg.trans (ite_eq_left (BitVec.slt_iff_toInt_lt.mp hc))
          rw [heq] at hJbneg; simpa using hJbneg
      · tactic =>
          have hnlt : ¬ wb.mid_m.toInt < 0 := fun h =>
            absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
          have heq : v_bneg = 0#64 := hv_bneg.trans (ite_eq_right hnlt)
          rw [heq] at hJbneg; simpa using hJbneg
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_ma ?_ ?_; rotate_left
    · ftactic => intro Jma hJma
      fsteps
      · tactic =>
          have ha : wa.mid_m.toInt < 0 := by
            by_cases h : wa.mid_m.toInt < 0
            · exact h
            · exfalso; apply hc; rw [hv_aneg, ite_eq_right h]; rfl
          have heq : v_ma = 0#64 - wa.mid_m := hv_ma.trans (ite_eq_left ha)
          rw [heq] at hJma; simpa using hJma
      · tactic =>
          have ha : ¬ wa.mid_m.toInt < 0 := fun h => by
            have hne : v_aneg ≠ 0#64 := by rw [hv_aneg, ite_eq_left h]; decide
            exact hne hc
          have heq : v_ma = wa.mid_m := hv_ma.trans (ite_eq_right ha)
          rw [heq] at hJma; simpa using hJma
    ftactic => intro _
    fsteps_nogrp
    ftactic => refine wp_join1_pure v_mb ?_ ?_; rotate_left
    · ftactic => intro Jmb hJmb
      fsteps
      · tactic =>
          have hb : wb.mid_m.toInt < 0 := by
            by_cases h : wb.mid_m.toInt < 0
            · exact h
            · exfalso; apply hc; rw [hv_bneg, ite_eq_right h]; rfl
          have heq : v_mb = 0#64 - wb.mid_m := hv_mb.trans (ite_eq_left hb)
          rw [heq] at hJmb; simpa using hJmb
      · tactic =>
          have hb : ¬ wb.mid_m.toInt < 0 := fun h => by
            have hne : v_bneg ≠ 0#64 := by rw [hv_bneg, ite_eq_left h]; decide
            exact hne hc
          have heq : v_mb = wb.mid_m := hv_mb.trans (ite_eq_right hb)
          rw [heq] at hJmb; simpa using hJmb
    ftactic => intro _
    fsteps_nogrp
    ftactic =>
      obtain ⟨c1v, hc1v⟩ : ∃ x : BitVec 64,
          x = if decide (2 ^ 64 ≤ (v_ma * BitVec.setWidth 64 wb.rad_m).toNat +
            (v_mb * BitVec.setWidth 64 wa.rad_m).toNat) then 1#64 else 0#64 := ⟨_, rfl⟩
      refine wp_join1_pure c1v ?_ ?_; rotate_left
    · ftactic => intro Jc1 hJc1
      fsteps
      · tactic =>
          have heq : c1v = 1#64 := hc1v.trans (ite_eq_left (by simpa [BitVec.toNat_mul] using hc))
          rw [heq] at hJc1; simpa using hJc1
      · tactic =>
          have heq : c1v = 0#64 := hc1v.trans (ite_eq_right (by simpa [BitVec.toNat_mul] using hc))
          rw [heq] at hJc1; simpa using hJc1
    ftactic => intro _
    fsteps_nogrp
    ftactic =>
      obtain ⟨c2v, hc2v⟩ : ∃ x : BitVec 64,
          x = if decide (2 ^ 64 ≤ (v_ma * BitVec.setWidth 64 wb.rad_m +
            v_mb * BitVec.setWidth 64 wa.rad_m).toNat +
            (BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wb.rad_m).toNat)
            then 1#64 else 0#64 := ⟨_, rfl⟩
      refine wp_join1_pure c2v ?_ ?_; rotate_left
    · ftactic => intro Jc2 hJc2
      fsteps
      · tactic =>
          have heq : c2v = 1#64 := hc2v.trans (ite_eq_left (by
            simpa [BitVec.toNat_mul, BitVec.toNat_add, bv32_zext64_toNat,
              Nat.mod_eq_of_lt (Nat.lt_trans wa.rad_m.isLt (show 2 ^ 32 < 2 ^ 64 by decide)),
              Nat.mod_eq_of_lt (Nat.lt_trans wb.rad_m.isLt (show 2 ^ 32 < 2 ^ 64 by decide))]
              using hc))
          rw [heq] at hJc2; simpa using hJc2
      · tactic =>
          have heq : c2v = 0#64 := hc2v.trans (ite_eq_right (by
            simpa [BitVec.toNat_mul, BitVec.toNat_add, bv32_zext64_toNat,
              Nat.mod_eq_of_lt (Nat.lt_trans wa.rad_m.isLt (show 2 ^ 32 < 2 ^ 64 by decide)),
              Nat.mod_eq_of_lt (Nat.lt_trans wb.rad_m.isLt (show 2 ^ 32 < 2 ^ 64 by decide))]
              using hc))
          rw [heq] at hJc2; simpa using hJc2
    ftactic => intro _
    fsteps_nogrp
    ftactic =>
      generalize hploD : v_ma * v_mb = plo
      generalize hphiD : BitVec.ofNat 64 (v_ma.toNat * v_mb.toNat / 2 ^ 64) = phi
      generalize heloD :
        v_ma * BitVec.setWidth 64 wb.rad_m +
        v_mb * BitVec.setWidth 64 wa.rad_m +
        BitVec.ofNat 64 false.toNat +
        BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wb.rad_m +
        BitVec.ofNat 64 false.toNat = elo
      generalize hehiD :
        BitVec.ofNat 64 (v_ma.toNat * (BitVec.setWidth 64 wb.rad_m).toNat / 2 ^ 64) +
        BitVec.ofNat 64 (v_mb.toNat * (BitVec.setWidth 64 wa.rad_m).toNat / 2 ^ 64) +
        c1v + c2v = ehi
      generalize hnegD : v_aneg ^^^ v_bneg = negV
      have hA' := hWfA.resolve_left hfinA
      have hB' := hWfB.resolve_left hfinB
      have hP_eq : phi.toNat * 2 ^ 64 + plo.toNat =
          wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs := by
        rw [← hphiD, ← hploD, umul128_hi_lo_eq, hmaEq, hmbEq]
      obtain ⟨hE_eq, hEhiLt⟩ : ehi.toNat * 2 ^ 64 + elo.toNat =
          wa.mid_m.toInt.natAbs * wb.rad_m.toNat +
          wb.mid_m.toInt.natAbs * wa.rad_m.toNat +
          wa.rad_m.toNat * wb.rad_m.toNat ∧ ehi.toNat < 2 ^ 60 := by
        have hmaxM : fb64MaxMid = 1152921504606846975 := by decide
        have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
        have hmA : v_ma.toNat < 2 ^ 60 := by
          have := hA'.1; rw [hmaxM] at this; simp only [Int.ofNat_eq_natCast] at this; omega
        have hmB : v_mb.toNat < 2 ^ 60 := by
          have := hB'.1; rw [hmaxM] at this; simp only [Int.ofNat_eq_natCast] at this; omega
        have herr := mul_err_u128_eq v_ma v_mb wa.rad_m wb.rad_m hmA hmB hA'.2.1 hB'.2.1
        dsimp only at herr
        have heloEq : elo = v_ma * BitVec.setWidth 64 wb.rad_m +
            v_mb * BitVec.setWidth 64 wa.rad_m +
            BitVec.setWidth 64 wa.rad_m * BitVec.setWidth 64 wb.rad_m := by
          rw [← heloD]
          have h0 : BitVec.ofNat 64 false.toNat = 0#64 := rfl
          rw [h0, BitVec.add_zero, BitVec.add_zero]
        rw [← hehiD, heloEq, hc1v, hc2v, ← hmaEq, ← hmbEq]
        exact herr
      have hsignMul :
          (if negV ≠ 0#64 then -(Int.ofNat (wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs))
           else Int.ofNat (wa.mid_m.toInt.natAbs * wb.mid_m.toInt.natAbs)) =
          wa.mid_m.toInt * wb.mid_m.toInt := by
        rw [← hnegD, hv_aneg, hv_bneg]; exact bv64_mul_sign_eq wa.mid_m wb.mid_m
      clear hploD hphiD heloD hehiD hnegD hc2v c2v hc1v c1v
        hmbEq hmaEq hv_mb v_mb hv_ma v_ma hv_bneg v_bneg hv_aneg v_aneg hbm63 ham63 hA' hB'
      refine FC.Ext.wp_join_same
        (fun xs => phi ≠ 0#64 → 68 - phi.clz.toNat ≤ xs.1.toNat) ?_ ?_; rotate_left
    · ftactic => intro Jsp hJsp
      fsteps
      · tactic =>
          intro h; have hclz := (bv64_clz_lt_64 h).1
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change phi.clz.toNat ≤ 68; omega)]
          exact Nat.le_refl _
      · tactic => intro h; exact False.elim (h (by assumption))
      · tactic => intro h; exact False.elim (h (by assumption))
    ftactic => intro _ ⟨sP, ⟨⟩⟩ hsP; dsimp only at hsP
    fsteps_nogrp
    ftactic =>
      refine FC.Ext.wp_join_same
        (fun xs => ehi ≠ 0#64 → 98 - ehi.clz.toNat ≤ xs.1.toNat) ?_ ?_; rotate_left
    · ftactic => intro Jse hJse
      fsteps
      · tactic =>
          intro h; have hclz := (bv64_clz_lt_64 h).1
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change ehi.clz.toNat ≤ 98; omega)]
          exact Nat.le_refl _
      · tactic => intro h; exact False.elim (h (by assumption))
      · tactic => intro h; exact False.elim (h (by assumption))
    ftactic => intro _ ⟨sE, ⟨⟩⟩ hsE; dsimp only at hsE
    fsteps_nogrp
    ftactic =>
      refine FC.Ext.wp_join_same (fun xs => Shift128Ok plo phi elo ehi xs.1) ?_ ?_; rotate_left
    · ftactic => intro Jmax hJmax
      fsteps
      · tactic =>
          exact shift128_of_clz hEhiLt (fun h => Nat.le_trans (hsP h) (Nat.le_of_lt hc)) hsE
      · tactic =>
          exact shift128_of_clz hEhiLt hsP (fun h => Nat.le_trans (hsE h) (by omega))
    ftactic => intro _ ⟨s, ⟨⟩⟩ hsOk; dsimp only at hsOk
    fsteps_nogrp
    · tactic => exact hCallIndet
    ftactic =>
      have hs120 : s.toNat < 120 := by
        have h120 : (120 : BitVec 64).toNat = 120 := rfl; rw [h120] at hc; omega
      refine FC.Ext.wp_join_same
        (fun xs => Shift128Post plo phi elo ehi s xs.1 xs.2.1 xs.2.2.1) ?_ ?_; rotate_left
    · ftactic => intro Jsh hJsh
      fsteps_nogrp
      · tactic => exact shift128_post_zero hsOk hc
      · ftactic =>
          have hsNe0 : s ≠ 0#64 := hc
          have hsPos : 0 < s.toNat :=
            Nat.pos_of_ne_zero fun h0 => hsNe0 (BitVec.eq_of_toNat_eq h0)
          refine FC.Ext.wp_join_same
            (fun xs => Shift128Post plo phi elo ehi s xs.1 xs.2.1 xs.2.2.1)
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
                x = if plo ≠ 0#64 ∨ (phi &&& v_pmask) ≠ 0#64 then 1#64 else 0#64 := ⟨_, rfl⟩
            obtain ⟨v_rnz, hv_rnz⟩ : ∃ x : BitVec 64,
                x = if elo ≠ 0#64 ∨ (ehi &&& v_pmask) ≠ 0#64 then 1#64 else 0#64 := ⟨_, rfl⟩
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
                rename_i hplo0
                have h : ¬ (plo ≠ 0#64 ∨ (phi &&& v_pmask) ≠ 0#64) := fun h' =>
                  h'.elim (fun h1 => h1 hplo0) (fun h2 => h2 hc)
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
                rename_i helo0
                have h : ¬ (elo ≠ 0#64 ∨ (ehi &&& v_pmask) ≠ 0#64) := fun h' =>
                  h'.elim (fun h1 => h1 helo0) (fun h2 => h2 hc)
                have heq : v_rnz = 0#64 := hv_rnz.trans (ite_eq_right h)
                rw [heq] at hJrnz; simpa using hJrnz
          ftactic => intro _
          fsteps
          tactic =>
            exact shift128_post_ge64 hsOk hsGe64 hs120
              (by rw [hv_rem]; exact shift128_ge64_bit_eq (hpmaskAnd phi))
              (by rw [hv_rnz]; exact shift128_ge64_bit_eq (hpmaskAnd ehi))
    ftactic =>
      intro _ ⟨m_out, rem_nz, r_out, ⟨⟩⟩ hPost
      dsimp only at hPost
    fsteps_nogrp
    tactic =>
      have hexpMul := bv64_mul_exp_sum (hWfA.resolve_left hfinA).2.2
        (hWfB.resolve_left hfinB).2.2 hs120
      dsimp only at hexpMul
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hPack _ m _ X ⟨R, hexpMul.2, hmSlot, fun w m' hwf henc hm' => ?_⟩
      refine hQ w m' hwf (fun x y hx hy => ?_) hm'
      have hb := fb64_mul_pack_bounds hfinA hfinB hx hy hP_eq hE_eq hsignMul hPost hexpMul.1
      exact henc (x * y) hb.1 hb.2

#assert_std3 brep_fb64_add_wp
#assert_std3 brep_fb64_sub_wp
#assert_std3 brep_fb64_mul_wp

end LeanQbe.T.Examples.BRep.Proofs
