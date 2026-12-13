/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Spec.Tier0
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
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
# FrameCalc V2 WP Proofs — Core `Fb64` Ball Kernels (`BRep/Proofs/Tier0Fb64CoreWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`/`fsteps_nogrp`, `fperm`, `wp_call_of_spec`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
WP proofs for:
* `brep_fb64_pack_wp` (fn 7)
* `brep_fb64_from_i64_wp` (fn 8)
* `brep_fb64_from_f64_bits_wp` (fn 9)
* `brep_fb64_neg_wp` (fn 10)
* `brep_fb64_sgn_wp` (fn 11)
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

/-! ## Private Separation, BitVec & `clz64` Helpers -/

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
      cell (t := i32) (p + 12#64) e0 ⋆ R)) m := by
    fperm h0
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

private theorem wp_join1_pure {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem bv64_pow2_sub1_mask {s : BitVec 64} (hs : s.toNat < 64) :
    ((1#64 <<< s) - 1#64).toNat = 2 ^ s.toNat - 1 := by
  have hpow : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hpos : 0 < 2 ^ s.toNat := Nat.two_pow_pos s.toNat
  have hsh : (1#64 <<< s).toNat = 2 ^ s.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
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
    rad'.toNat ≤ 2 ^ 63 + 1 := by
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
  have hrLoSum : rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat < 2 ^ 64 := by
    have : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  have hrLoN : ((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))).toNat =
      rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat := by
    rw [BitVec.toNat_add, hradM, hamM, Nat.mod_eq_of_lt hrLoSum]
  have hrLoDiv :
      (((rad &&& ((1#64 <<< s) - 1#64)) + (am &&& ((1#64 <<< s) - 1#64))) >>> s).toNat =
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat := by
    rw [bv64_ushr_toNat, hrLoN]
  have hrLoDivLe1 :
      (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) / 2 ^ s.toNat ≤ 1 := by
    have : rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat < 2 * 2 ^ s.toNat := by omega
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
    have h2 : 2 ^ 64 = 2 ^ 63 * 2 := by decide
    have hmul : 2 ^ 63 * 2 ≤ 2 ^ 63 * 2 ^ s.toNat := Nat.mul_le_mul_left _ hpowGe2
    exact Nat.div_lt_of_lt_mul (by omega)
  have hnzLe1 :
      (if (rad.toNat % 2 ^ s.toNat + am.toNat % 2 ^ s.toNat) % 2 ^ s.toNat ≠ 0
        then 1 else 0) ≤ 1 := by
    split <;> omega
  have h264 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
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

private theorem bv64_shift_one_step (am rad : BitVec 64) (hrad : rad.toNat ≤ 2 ^ 63 + 1) :
    (am >>> (1#64 : BitVec 64)).toNat = am.toNat / 2 ∧
    ((rad + (am &&& 1#64) + 1#64) >>> (1#64 : BitVec 64)).toNat =
      (rad.toNat + am.toNat % 2 + 1) / 2 := by
  have ham1 : (am &&& 1#64).toNat = am.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hremLe : am.toNat % 2 ≤ 1 := by omega
  have h264 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
  refine ⟨by rw [bv64_ushr_toNat]; rfl, ?_⟩
  rw [bv64_ushr_toNat, BitVec.toNat_add, BitVec.toNat_add, ham1,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_clz_lt_64 {x : BitVec 64} (hne : x ≠ 0#64) :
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

private theorem bv64_clz_ge_of_lt_pow {x : BitVec 64} {k : Nat} (hne : x ≠ 0#64)
    (hlt : x.toNat < 2 ^ k) (hk : k ≤ 64) :
    64 - k ≤ x.clz.toNat ∧ x.clz.toNat < 64 ∧ x.toNat * 2 ^ x.clz.toNat < 2 ^ 64 := by
  have hb := bv64_clz_lt_64 hne
  refine ⟨?_, hb.1, hb.2.2⟩
  by_cases hge : 64 - k ≤ x.clz.toNat
  · exact hge
  · exfalso
    have hle : x.clz.toNat ≤ 63 - k := by omega
    have hpow : 2 ^ x.clz.toNat ≤ 2 ^ (63 - k) := Nat.pow_le_pow_right (by decide) hle
    have hmul : x.toNat * 2 ^ x.clz.toNat < 2 ^ k * 2 ^ (63 - k) := by
      calc x.toNat * 2 ^ x.clz.toNat ≤ x.toNat * 2 ^ (63 - k) := Nat.mul_le_mul_left _ hpow
        _ < 2 ^ k * 2 ^ (63 - k) := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
    rw [← Nat.pow_add, show k + (63 - k) = 63 by omega] at hmul
    omega

private theorem bv64_shl_no_overflow_of_clz {x ls : BitVec 64} {c : Nat}
    (hx : x ≠ 0#64) (hc : c ≤ x.clz.toNat) (hls : ls.toNat ≤ x.clz.toNat - c) :
    (x <<< ls).toNat = x.toNat * 2 ^ ls.toNat := by
  have hb := bv64_clz_lt_64 hx
  have hle : ls.toNat ≤ x.clz.toNat := by omega
  have hpow : 2 ^ ls.toNat ≤ 2 ^ x.clz.toNat := Nat.pow_le_pow_right (by decide) hle
  have hlt : x.toNat * 2 ^ ls.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hb.2.2
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private theorem bv64_exp_add_nat_toInt {exp s : BitVec 64}
    (hexp : Int.ofNat exp.toInt.natAbs ≤ 2 ^ 40) (hs : s.toNat < 64) :
    (exp + s).toInt = exp.toInt + Int.ofNat s.toNat ∧
    Int.ofNat (exp + s).toInt.natAbs ≤ 2 ^ 40 + 64 := by
  have hsI : s.toInt = Int.ofNat s.toNat := by
    have h := BitVec.toInt_eq_toNat_cond s
    have hlt : 2 * s.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h
    simpa [Int.ofNat_eq_natCast] using h
  have hpow : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
  have heq : (exp + s).toInt = exp.toInt + Int.ofNat s.toNat := by
    rw [BitVec.toInt_add, hsI]
    simp only [Int.ofNat_eq_natCast] at hexp ⊢
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨heq, ?_⟩
  rw [heq]; simp only [Int.ofNat_eq_natCast] at hexp ⊢; omega

private theorem bv64_exp_sub_nat_toInt {exp ls : BitVec 64}
    (hexp : Int.ofNat exp.toInt.natAbs ≤ 2 ^ 40) (hls : ls.toNat < 64) :
    (exp - ls).toInt = exp.toInt - Int.ofNat ls.toNat ∧
    Int.ofNat (exp - ls).toInt.natAbs ≤ 2 ^ 41 := by
  have hlsI : ls.toInt = Int.ofNat ls.toNat := by
    have h := BitVec.toInt_eq_toNat_cond ls
    have hlt : 2 * ls.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h
    simpa [Int.ofNat_eq_natCast] using h
  have hpow : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
  have h241 : (2 ^ 41 : Int) = 2199023255552 := by decide
  have heq : (exp - ls).toInt = exp.toInt - Int.ofNat ls.toNat := by
    rw [BitVec.toInt_sub, hlsI]
    simp only [Int.ofNat_eq_natCast] at hexp ⊢
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨heq, ?_⟩
  rw [heq]; simp only [Int.ofNat_eq_natCast] at hexp ⊢; omega

private theorem bv64_setWidth32_toInt_of_bounds {exp : BitVec 64}
    (hlo : -fb64MaxExp ≤ exp.toInt) (hhi : exp.toInt ≤ fb64MaxExp) :
    (exp.setWidth 32).toInt = exp.toInt := by
  have hmaxExp : fb64MaxExp = 1 <<< 29 := rfl
  have hmaxExpV : (1 <<< 29 : Int) = 536870912 := by decide
  rw [hmaxExp, hmaxExpV] at hlo hhi
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hxt := BitVec.toInt_eq_toNat_cond exp
  have hlt := exp.isLt
  rw [BitVec.toInt_setWidth]
  change (exp.toNat : Int).bmod 4294967296 = exp.toInt
  rw [Int.bmod_def]
  split at hxt <;> split <;> omega

private theorem bv64_pack_final_word (neg am rad exp : BitVec 64)
    (ham : am.toNat < 2 ^ 60) (hrad : rad.toNat ≤ 0x3FFFFFFF)
    (hexpLo : -fb64MaxExp ≤ exp.toInt) (hexpHi : exp.toInt ≤ fb64MaxExp) :
    let mid_m : BitVec 64 := if neg ≠ 0#64 then 0#64 - am else am
    let w : Fb64Word := ⟨mid_m, rad.setWidth 32, exp.setWidth 32⟩
    w.Wf ∧
    w.rad_m ≠ fb64IndetRad ∧
    w.mid_m.toInt = (if neg ≠ 0#64 then -(Int.ofNat am.toNat) else Int.ofNat am.toNat) ∧
    w.rad_m.toNat = rad.toNat ∧
    w.exp.toInt = exp.toInt := by
  dsimp only
  have hmaxMid : fb64MaxMid = (1 <<< 60) - 1 := rfl
  have hmaxMidV : ((1 <<< 60 : Int) - 1) = 1152921504606846975 := by decide
  have hmaxRad : fb64MaxRad = 0x3FFFFFFF := rfl
  have hmaxExp : fb64MaxExp = 1 <<< 29 := rfl
  have hmaxExpV : (1 <<< 29 : Int) = 536870912 := by decide
  have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have hamI : am.toInt = Int.ofNat am.toNat := by
    have h := BitVec.toInt_eq_toNat_cond am
    have hlt : 2 * am.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h
    simpa [Int.ofNat_eq_natCast] using h
  have hmidI : (if neg ≠ 0#64 then 0#64 - am else am).toInt =
      if neg ≠ 0#64 then -(Int.ofNat am.toNat) else Int.ofNat am.toNat := by
    split
    · rw [BitVec.zero_sub, BitVec.toInt_neg, hamI]
      simp only [Int.ofNat_eq_natCast]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    · exact hamI
  have hradN : (rad.setWidth 32).toNat = rad.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hradNe : rad.setWidth 32 ≠ fb64IndetRad := by
    intro heq
    have := congrArg BitVec.toNat heq
    rw [hradN] at this
    change rad.toNat = 0xFFFFFFFF at this
    omega
  have hexpI : (exp.setWidth 32).toInt = exp.toInt :=
    bv64_setWidth32_toInt_of_bounds hexpLo hexpHi
  refine ⟨Or.inr ⟨?_, ?_, ?_⟩, hradNe, hmidI, hradN, hexpI⟩
  · rw [hmidI, hmaxMid, hmaxMidV]; split <;> simp only [Int.ofNat_eq_natCast] <;> omega
  · rw [hradN, hmaxRad]; exact hrad
  · rw [hexpI]; rw [hmaxExp, hmaxExpV] at hexpLo hexpHi ⊢; simp only [Int.ofNat_eq_natCast]; omega

/-! ## 1. `brep_fb64_pack_wp` (fn 7) -/

public theorem brep_fb64_pack_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec) :
    ∀ xs m Q X, brepFb64PackSpec xs m Q X → Func.wp Γ brep_fb64_pack.body xs m Q X := by
  dsimp [brep_fb64_pack]
  rintro ⟨resPtr, neg, am, rad, exp, ⟨⟩⟩ m Q X ⟨R, hexpB, hmSlot, hQ⟩
  let signedM : Int := if neg ≠ 0#64 then -(Int.ofNat am.toNat) else Int.ofNat am.toNat
  let InvPack (am' rad' exp' : BitVec 64) : Prop :=
    Int.ofNat exp'.toInt.natAbs ≤ 2 ^ 41 ∧
    ∀ x : CReal,
      CReal.ofRat (dyadicVal (signedM - Int.ofNat rad.toNat) exp.toInt) ≤ x →
      x ≤ CReal.ofRat (dyadicVal (signedM + Int.ofNat rad.toNat) exp.toInt) →
      let sm' : Int := if neg ≠ 0#64 then -(Int.ofNat am'.toNat) else Int.ofNat am'.toNat
      CReal.ofRat (dyadicVal (sm' - Int.ofNat rad'.toNat) exp'.toInt) ≤ x ∧
      x ≤ CReal.ofRat (dyadicVal (sm' + Int.ofNat rad'.toNat) exp'.toInt)
  have hCallIndet :
      wp Γ Q X (.call "brep_fb64_set_indet" (as := [i64]) (bs := []) (Arg.var resPtr, ())
        (fun _ => .ret ())) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' => ?_⟩
    exact hQ w m' hwf (fun x _ _ => henc x) hm'
  unfold Func.wp brep_fb64_pack_body
  sym =>
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same True ?_ ?_; rotate_left
    · ftactic => intro Jz hJz
      fsteps
      · tactic =>
          rename_i ham0
          have hrad0 : rad = 0#64 := hc
          let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
          obtain ⟨hok0, hok1, hok2, hm0⟩ := fb64Slot_store w0 hmSlot
          refine ⟨hok0, hok1, hok2, hQ w0 _ ?_ (fun x hxlo hxhi => ?_) hm0⟩
          · right; refine ⟨by decide, by decide, by decide⟩
          · right
            have ham0' : am = 0#64 := ham0
            rw [ham0', hrad0] at hxlo hxhi
            have hzero : (if ¬neg = 0#64 then -Int.ofNat (0#64 : BitVec 64).toNat
                else Int.ofNat (0#64 : BitVec 64).toNat) = 0 := by split <;> rfl
            rw [hzero] at hxlo hxhi
            change CReal.ofRat (dyadicVal (0 - 0) exp.toInt) ≤ x at hxlo
            change x ≤ CReal.ofRat (dyadicVal (0 + 0) exp.toInt) at hxhi
            rw [Int.sub_zero, dyadicVal_zero] at hxlo
            rw [Int.add_zero, dyadicVal_zero] at hxhi
            simpa [w0, dyadicVal_zero] using And.intro hxlo hxhi
      · tactic => exact trivial
      · tactic => exact trivial
    ftactic => intro _ _
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join_same_uncond ?_ ?_; rotate_left
    · ftactic => intro Js1 hJs1
      fsteps
    ftactic => intro _ ⟨s1, ⟨⟩⟩
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join_same_uncond ?_ ?_; rotate_left
    · ftactic => intro Js2 hJs2
      fsteps
    ftactic => intro _ ⟨s, ⟨⟩⟩
    fsteps_nogrp
    ftactic =>
      refine FC.Ext.wp_join_same (fun xs => InvPack xs.1 xs.2.1 xs.2.2.1) ?_ ?_; rotate_left
    · ftactic => intro Jpost hJpost
      fsteps_nogrp
      · tactic => exact hCallIndet
      · ftactic =>
          rename_i hsPos0
          have hsPos : 0 < s.toNat := by
            have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [h0] at hsPos0; exact hsPos0
          have hsLt : s.toNat < 64 := by
            have h64 : (64 : BitVec 64).toNat = 64 := rfl; rw [h64] at hc; omega
          have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hsLt
          let mask := (1#64 <<< s) - 1#64
          let rem := am &&& mask
          let rLo := (rad &&& mask) + rem
          let rNz : BitVec 64 := if (rLo &&& mask) ≠ 0#64 then 1#64 else 0#64
          have hmaskDef : (1 : BitVec 64) <<< (s.toNat % 64) - 1 = mask := by
            rw [hsMod]; dsimp only [mask]; rw [BitVec.shiftLeft_eq']; rfl
          refine wp_join1_pure rNz ?_ ?_; rotate_left
        · ftactic => intro Jnz hJnz
          fsteps
          · tactic =>
              have hne : (rLo &&& mask) ≠ 0#64 := by
                dsimp only [rLo, rem]; rw [← hmaskDef]; exact hc
              have heq : rNz = 1#64 := ite_eq_left hne
              rw [heq] at hJnz; simpa using hJnz
          · tactic =>
              have heq0 : (rLo &&& mask) = 0#64 := by
                dsimp only [rLo, rem]; rw [← hmaskDef]; exact hc
              have heq : rNz = 0#64 := ite_eq_right (fun h => h heq0)
              rw [heq] at hJnz; simpa using hJnz
        ftactic =>
          intro _
          have hstep := bv64_shift_ceil_step am rad s hsPos hsLt
          dsimp only at hstep
          obtain ⟨hamS, hradS, hradLe⟩ := hstep
          obtain ⟨hexpS, hexpSB⟩ := bv64_exp_add_nat_toInt hexpB hsLt
          let am1 := am >>> s
          let rad1 := (rad >>> s) + (rLo >>> s) + rNz
          let exp1 := exp + s
          have hInv1 : InvPack am1 rad1 exp1 := by
            refine ⟨by
              have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
              have h241 : (2 ^ 41 : Int) = 2199023255552 := by decide
              dsimp only [exp1]
              simp only [Int.ofNat_eq_natCast] at hexpSB ⊢; omega,
              fun x hxlo hxhi => ?_⟩
            have hceil := fb64_encloses_of_shift_up_ceil
              (x := x) (neg := decide (neg ≠ 0#64))
              (am := am.toNat) (rad := rad.toNat) (s := s.toNat) (e := exp.toInt)
              (by simpa [signedM] using hxlo) (by simpa [signedM] using hxhi)
            dsimp only at hceil ⊢
            rw [hamS, hradS, hexpS]; simpa using hceil
          have ham1Eq : am >>> (s.toNat % 64) = am1 := by
            rw [hsMod]; dsimp only [am1]; rw [BitVec.ushiftRight_eq']
          have hrad1Eq : rad >>> (s.toNat % 64) +
              ((rad &&& (1 : BitVec 64) <<< (s.toNat % 64) - 1) +
               (am &&& (1 : BitVec 64) <<< (s.toNat % 64) - 1)) >>> (s.toNat % 64) +
              rNz = rad1 := by
            rw [hmaskDef, hsMod]; dsimp only [rad1, rLo, rem]
            rw [BitVec.ushiftRight_eq', BitVec.ushiftRight_eq']
          sym =>
            fsteps
            · tactic =>
                have h1 := bv64_shift_one_step am1 rad1 hradLe
                have hexp2 : (exp1 + 1#64).toInt = exp1.toInt + 1 ∧
                    Int.ofNat (exp1 + 1#64).toInt.natAbs ≤ 2 ^ 41 := by
                  have hpow : (2 ^ 64 : Int) = 18446744073709551616 := by decide
                  have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
                  have h241 : (2 ^ 41 : Int) = 2199023255552 := by decide
                  have h1I : (1#64 : BitVec 64).toInt = 1 := by decide
                  dsimp only [exp1] at hexpSB ⊢
                  have heq : (exp + s + 1#64).toInt = (exp + s).toInt + 1 := by
                    rw [BitVec.toInt_add, h1I]
                    simp only [Int.ofNat_eq_natCast] at hexpSB
                    rw [Int.bmod_eq_of_le (by omega) (by omega)]
                  refine ⟨heq, ?_⟩
                  rw [heq]; simp only [Int.ofNat_eq_natCast] at hexpSB ⊢; omega
                rw [ham1Eq, hrad1Eq]
                refine ⟨hexp2.2, fun x hxlo hxhi => ?_⟩
                have hprev := hInv1.2 x hxlo hxhi
                have hone := fb64_encloses_of_shift_up_one
                  (x := x) (neg := decide (neg ≠ 0#64))
                  (am := am1.toNat) (rad := rad1.toNat) (e := exp1.toInt)
                  (by simpa using hprev.1) (by simpa using hprev.2)
                dsimp only at hone ⊢
                have hshA : (am1 >>> (1 : Nat)).toNat = am1.toNat / 2 := by
                  simpa [BitVec.ushiftRight_eq'] using h1.1
                have hshR : ((rad1 + (am1 &&& 1) + 1) >>> (1 : Nat)).toNat =
                    (rad1.toNat + am1.toNat % 2 + 1) / 2 := by
                  simpa [BitVec.ushiftRight_eq'] using h1.2
                have hexpEq : (exp + s + BitVec.ofNat 64 1).toInt = exp1.toInt + 1 := hexp2.1
                rw [hshA, hshR, hexpEq]; simpa using hone
            · tactic => rw [ham1Eq, hrad1Eq]; exact hInv1
      · ftactic =>
          have hInv0 : InvPack am rad exp := by
            refine ⟨by
              have h240 : (2 ^ 40 : Int) = 1099511627776 := by decide
              have h241 : (2 ^ 41 : Int) = 2199023255552 := by decide
              simp only [Int.ofNat_eq_natCast] at hexpB ⊢; omega,
              fun x hxlo hxhi => ⟨hxlo, hxhi⟩⟩
          have hLeftStep : ∀ (ls : BitVec 64),
              am ≠ 0#64 → am.toNat < 2 ^ 59 → rad.toNat < 2 ^ 29 →
              ls.toNat ≤ am.clz.toNat - 4 →
              (rad ≠ 0#64 → ls.toNat ≤ rad.clz.toNat - 34) →
              InvPack (am <<< (ls.toNat % 64)) (rad <<< (ls.toNat % 64)) (exp - ls) := by
            intro ls hamNe hamLt59 hradLt hlsLeM hlsLeR
            have hclzM := bv64_clz_ge_of_lt_pow hamNe hamLt59 (by decide)
            have hlsLt64 : ls.toNat < 64 := by omega
            have hlsMod : ls.toNat % 64 = ls.toNat := Nat.mod_eq_of_lt hlsLt64
            have hamSh : (am <<< (ls.toNat % 64)).toNat = am.toNat * 2 ^ ls.toNat := by
              rw [hlsMod, ← BitVec.shiftLeft_eq']
              exact bv64_shl_no_overflow_of_clz hamNe (by omega) hlsLeM
            have hradSh : (rad <<< (ls.toNat % 64)).toNat = rad.toNat * 2 ^ ls.toNat := by
              rw [hlsMod, ← BitVec.shiftLeft_eq']
              by_cases hrad0 : rad = 0#64
              · subst hrad0; simp
              · exact bv64_shl_no_overflow_of_clz hrad0
                  (by have := bv64_clz_ge_of_lt_pow hrad0 hradLt (by decide); omega)
                  (hlsLeR hrad0)
            obtain ⟨hexpSh, hexpShB⟩ := bv64_exp_sub_nat_toInt hexpB hlsLt64
            refine ⟨hexpShB, fun x hxlo hxhi => ?_⟩
            have hleft := fb64_encloses_of_shift_left
              (x := x) (m := signedM) (rad := rad.toNat) (ls := ls.toNat) (e := exp.toInt)
              hxlo hxhi
            dsimp only; rw [hamSh, hradSh, hexpSh]
            have hsm : (if neg ≠ 0#64 then -(Int.ofNat (am.toNat * 2 ^ ls.toNat))
                else Int.ofNat (am.toNat * 2 ^ ls.toNat)) =
                signedM * ((2 ^ ls.toNat : Nat) : Int) := by
              dsimp only [signedM]
              split <;> simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.neg_mul]
            rw [hsm]; exact hleft
          sym =>
            fsteps
            all_goals tactic =>
              first
              | exact hInv0
              | (have hamNe : am ≠ 0#64 := ‹am ≠ 0›
                 have hamLt59 : am.toNat < 2 ^ 59 := by
                   have h59 : (576460752303423488 : BitVec 64).toNat = 2 ^ 59 := by decide
                   have hlt := ‹am.toNat < (576460752303423488 : BitVec 64).toNat›; omega
                 have hradLt29 : rad.toNat < 2 ^ 29 := by
                   have h29 : (536870912 : BitVec 64).toNat = 2 ^ 29 := by decide
                   have hlt := ‹rad.toNat < (536870912 : BitVec 64).toNat›; omega
                 have hclzM := bv64_clz_ge_of_lt_pow hamNe hamLt59 (by decide)
                 have hmN : (am.clz - 4#64).toNat = am.clz.toNat - 4 := by
                   rw [BitVec.toNat_sub_of_le
                     (by rw [BitVec.le_def]; change 4 ≤ am.clz.toNat; omega)]
                   rfl
                 first
                 | (have hrad0 : rad = 0#64 := ‹rad = 0›
                    exact hLeftStep (am.clz - 4#64) hamNe hamLt59 hradLt29 (by omega)
                      (fun h => absurd hrad0 h))
                 | (have hradNe : rad ≠ 0#64 := ‹rad ≠ 0›
                    have hclzR := bv64_clz_ge_of_lt_pow hradNe hradLt29 (by decide)
                    have hrN : (rad.clz - 34#64).toNat = rad.clz.toNat - 34 := by
                      rw [BitVec.toNat_sub_of_le
                        (by rw [BitVec.le_def]; change 34 ≤ rad.clz.toNat; omega)]
                      rfl
                    first
                    | (have hlt : (am.clz - 4#64).toNat < (rad.clz - 34#64).toNat := by
                         have := ‹(am.clz - 4).toNat < (rad.clz - 34).toNat›; exact this
                       exact hLeftStep (am.clz - 4#64) hamNe hamLt59 hradLt29 (by omega)
                         (fun _ => by omega))
                    | (have hnlt : ¬ (am.clz - 4#64).toNat < (rad.clz - 34#64).toNat := by
                         have := ‹¬ (am.clz - 4).toNat < (rad.clz - 34).toNat›; exact this
                       exact hLeftStep (rad.clz - 34#64) hamNe hamLt59 hradLt29 (by omega)
                         (fun _ => by omega))))
    ftactic =>
      intro _ ⟨am', rad', exp', ⟨⟩⟩ hInv
      rcases hInv with ⟨_, hEnc'⟩
    fsteps_nogrp
    ftactic => refine FC.Ext.wp_join0_same True ?_ ?_
    · tactic => intro _ _; exact hCallIndet
    ftactic => intro Jind hJind
    fsteps_nogrp
    · tactic => exact trivial
    · tactic => exact trivial
    · tactic => exact trivial
    · tactic => exact trivial
    ftactic =>
      rename_i hgtE hltE hgeA
      have hmaxExpV : fb64MaxExp = 536870912 := by decide
      have heHi : exp'.toInt ≤ fb64MaxExp := by
        have h : ¬ (536870912#64 : BitVec 64).toInt < exp'.toInt := fun hlt =>
          absurd (BitVec.slt_iff_toInt_lt.mpr hlt) (by rw [hgtE]; decide)
        rw [hmaxExpV]; change ¬ (536870912 : Int) < exp'.toInt at h; omega
      have heLo : -fb64MaxExp ≤ exp'.toInt := by
        have hse :
            BitVec.signExtend 64 (0 - 536870912#32) = BitVec.ofInt 64 (-536870912) := by decide
        have hltE' : exp'.slt (BitVec.ofInt 64 (-536870912)) = false := by simpa [hse] using hltE
        have h : ¬ exp'.toInt < (BitVec.ofInt 64 (-536870912)).toInt := fun hlt =>
          absurd (BitVec.slt_iff_toInt_lt.mpr hlt) (by rw [hltE']; decide)
        rw [hmaxExpV]
        have hv : (BitVec.ofInt 64 (-536870912)).toInt = -536870912 := by decide
        rw [hv] at h; omega
      have hamLt : am'.toNat < 2 ^ 60 := by
        have h260 : (1152921504606846976 : BitVec 64).toNat = 2 ^ 60 := by decide
        rw [h260] at hgeA; omega
      have hradLe : rad'.toNat ≤ 0x3FFFFFFF := by
        have hrC : (1073741823 : BitVec 64).toNat = 0x3FFFFFFF := by decide
        rw [hrC] at hc; omega
      have hfin := bv64_pack_final_word neg am' rad' exp' hamLt hradLe heLo heHi
      dsimp only at hfin
      rcases hfin with ⟨hwf, _, hmidI, hradN, hexpI⟩
      let mid_m : BitVec 64 := if neg ≠ 0#64 then 0#64 - am' else am'
      let w : Fb64Word := ⟨mid_m, rad'.setWidth 32, exp'.setWidth 32⟩
      obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store w hmSlot
      refine wp_join1_pure mid_m ?_ ?_; rotate_left
    · ftactic => intro Jm hJm
      fsteps
      · tactic =>
          have heq : mid_m = 0#64 - am' := ite_eq_left hc
          rw [heq] at hJm; simpa using hJm
      · tactic =>
          have heq : mid_m = am' := ite_eq_right (fun h => h hc)
          rw [heq] at hJm; simpa using hJm
    ftactic => intro _
    fsteps
    tactic =>
      refine ⟨hok0, hok1, hok2, hQ w _ hwf (fun x hxlo hxhi => ?_) hm'⟩
      have hb := hEnc' x hxlo hxhi
      right; dsimp only [w]; rw [hmidI, hradN, hexpI]; exact hb

/-! ## 2. `brep_fb64_from_i64_wp` (fn 8) -/

private theorem bv64_from_i64_signedM (x : BitVec 64) :
    let neg : BitVec 64 := if x.toInt < 0 then 1#64 else 0#64
    let am : BitVec 64 := if x.toInt < 0 then 0#64 - x else x
    (if neg ≠ 0#64 then -(Int.ofNat am.toNat) else Int.ofNat am.toNat) = x.toInt := by
  dsimp only
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hxt := BitVec.toInt_eq_toNat_cond x
  have hlt := x.isLt
  by_cases hneg : x.toInt < 0
  · simp only [hneg, ↓reduceIte, ne_eq, show (1#64 : BitVec 64) ≠ 0#64 by decide, not_false_eq_true,
      BitVec.zero_sub, BitVec.toNat_neg, Int.ofNat_eq_natCast]
    split at hxt <;> omega
  · simp only [hneg, ↓reduceIte, ne_eq, not_true_eq_false, Int.ofNat_eq_natCast]
    split at hxt <;> omega

public theorem brep_fb64_from_i64_wp (Γ : Env)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64FromI64Spec xs m Q X → Func.wp Γ brep_fb64_from_i64.body xs m Q X := by
  dsimp [brep_fb64_from_i64]
  rintro ⟨resPtr, x, ⟨⟩⟩ m Q X ⟨R, hmSlot, hQ⟩
  let v_neg : BitVec 64 := if x.toInt < 0 then 1#64 else 0#64
  let v_am : BitVec 64 := if x.toInt < 0 then 0#64 - x else x
  unfold Func.wp brep_fb64_from_i64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join1_pure v_neg ?_ ?_
      · intro _
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join1_pure v_am ?_ ?_
            · intro _
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine hPack _ m _ X ⟨R, by decide, hmSlot, fun w m' hwf henc hm' => ?_⟩
                  refine hQ w m' hwf ?_ hm'
                  have hsm := bv64_from_i64_signedM x
                  dsimp only at hsm
                  have h0 : dyadicVal x.toInt 0 = (x.toInt : Rat) := by
                    rw [dyadicVal_eq_zpow]; simp
                  have hlo : CReal.ofRat (dyadicVal
                      ((if v_neg ≠ 0#64 then -(Int.ofNat v_am.toNat) else Int.ofNat v_am.toNat) -
                        Int.ofNat (0#64 : BitVec 64).toNat) (0#64 : BitVec 64).toInt) ≤
                      CReal.ofRat x.toInt := by
                    rw [hsm]; change CReal.ofRat (dyadicVal (x.toInt - 0) 0) ≤ _
                    rw [Int.sub_zero, h0]; exact CReal.le_refl _
                  have hhi : CReal.ofRat x.toInt ≤ CReal.ofRat (dyadicVal
                      ((if v_neg ≠ 0#64 then -(Int.ofNat v_am.toNat) else Int.ofNat v_am.toNat) +
                        Int.ofNat (0#64 : BitVec 64).toNat) (0#64 : BitVec 64).toInt) := by
                    rw [hsm]; change _ ≤ CReal.ofRat (dyadicVal (x.toInt + 0) 0)
                    rw [Int.add_zero, h0]; exact CReal.le_refl _
                  exact henc _ hlo hhi
            · intro Jam hJam
              sym =>
                fsteps
                · tactic =>
                    have hlt : x.toInt < 0 := BitVec.slt_iff_toInt_lt.mp hc
                    simpa [v_am, hlt] using hJam
                · tactic =>
                    have hnlt : ¬ x.toInt < 0 := fun h =>
                      absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
                    simpa [v_am, hnlt] using hJam
      · intro Jneg hJneg
        sym =>
          fsteps
          · tactic =>
              have hlt : x.toInt < 0 := BitVec.slt_iff_toInt_lt.mp hc
              simpa [v_neg, hlt] using hJneg
          · tactic =>
              have hnlt : ¬ x.toInt < 0 := fun h =>
                absurd (BitVec.slt_iff_toInt_lt.mpr h) (by rw [hc]; decide)
              simpa [v_neg, hnlt] using hJneg

/-! ## 3. `brep_fb64_from_f64_bits_wp` (fn 9) -/

private theorem bv64_or_pow52_toNat {frac : BitVec 64} (h : frac.toNat < 2 ^ 52) :
    (0x0010000000000000#64 ||| frac).toNat = (1 <<< 52) + frac.toNat := by
  rw [BitVec.toNat_or, show (0x0010000000000000#64 : BitVec 64).toNat = 2 ^ 52 by decide,
    show (1 <<< 52 : Nat) = 2 ^ 52 by decide]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < 52
  · have hne : decide (52 = i) = false := by simp; omega
    rw [hne, Bool.false_or]
    have hsplit : 2 ^ 52 = 2 * 2 ^ (51 - i) * 2 ^ i := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm, hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hmod : (frac.toNat / 2 ^ i + 2 * 2 ^ (51 - i)) % 2 = (frac.toNat / 2 ^ i) % 2 := by omega
    rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
  · by_cases heq : i = 52
    · subst heq
      simp only [decide_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hd : (2 ^ 52 + frac.toNat) / 2 ^ 52 = 1 := by omega
      rw [hd]; decide
    · have hne : decide (52 = i) = false := by simp; omega
      rw [hne, Bool.false_or]
      have hpow : 2 ^ 53 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : frac.toNat < 2 ^ i := by omega
      have h2 : 2 ^ 52 + frac.toNat < 2 ^ i := by omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

public theorem brep_fb64_from_f64_bits_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64FromF64BitsSpec xs m Q X →
      Func.wp Γ brep_fb64_from_f64_bits.body xs m Q X := by
  dsimp [brep_fb64_from_f64_bits]
  rintro ⟨resPtr, bits, ⟨⟩⟩ m Q X ⟨R, hmSlot, hQ⟩
  let neg := bits >>> (63 : Nat)
  let bexp := (bits >>> (52 : Nat)) &&& 0x7FF#64
  let frac := bits &&& 0xFFFFFFFFFFFFF#64
  have hneg_iff : (neg ≠ 0#64) ↔ f64SignBit bits = true := by
    unfold f64SignBit; simp [neg, bne_iff_ne]
  have hbexp_eq : bexp.toNat = f64ExpBits bits := rfl
  have hfrac_eq : frac.toNat = f64FracBits bits := rfl
  have hbexp_le : bexp.toNat ≤ 2047 := by
    dsimp only [bexp]
    rw [BitVec.toNat_and, show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt (bits >>> (52 : Nat)).toNat (show 0 < 2 ^ 11 by decide)
    omega
  have hfrac_lt : frac.toNat < 2 ^ 52 := by
    dsimp only [frac]
    rw [BitVec.toNat_and, show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt bits.toNat (by decide)
  unfold Func.wp brep_fb64_from_f64_bits_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- Branch 1: `bexp == 0x7FF`: non-finite -> `set_indet`
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' => ?_⟩
        exact hQ w m' hwf (fun _ => henc _) (fun _ => henc) hm'
    · ftactic =>
        -- Branch 2: `bexp != 0x7FF, bexp == 0, frac == 0`: exact zero `⟨0, 0, 0⟩`
        rename_i hbNe2047 hbEq0
        have hbexpNe : bexp.toNat ≠ 2047 := fun h => hbNe2047 (BitVec.eq_of_toNat_eq h)
        have hfin : f64BitsIsFinite bits = true := by
          unfold f64BitsIsFinite; rw [decide_eq_true_eq, ← hbexp_eq]; omega
        have hbexp0 : f64ExpBits bits = 0 := by
          rw [← hbexp_eq]; change (bits >>> 52 &&& 2047).toNat = 0; rw [hbEq0]; rfl
        have hfrac0 : f64FracBits bits = 0 := by rw [← hfrac_eq]; exact congrArg BitVec.toNat hc
        let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
        obtain ⟨hok0, hok1, hok2, hm0⟩ := fb64Slot_store w0 hmSlot
        sym =>
          fsteps
          tactic =>
            refine ⟨hok0, hok1, hok2,
              hQ w0 _ ?_ ?_ (fun hf => absurd hfin (by rw [hf]; decide)) hm0⟩
            · right; refine ⟨by decide, by decide, by decide⟩
            · intro _; right
              have hrat0 : f64BitsToRat bits = 0 := by
                unfold f64BitsToRat; simp [hbexp0, hfrac0, dyadicVal_zero]
              rw [hrat0]
              simpa [w0, dyadicVal_zero] using
                And.intro (CReal.le_refl (CReal.ofRat 0)) (CReal.le_refl (CReal.ofRat 0))
    · ftactic =>
        -- Branch 3: `bexp != 0x7FF, bexp == 0, frac != 0`: subnormal
        rename_i hbNe2047 hbEq0
        have hbexpNe : bexp.toNat ≠ 2047 := fun h => hbNe2047 (BitVec.eq_of_toNat_eq h)
        have hfin : f64BitsIsFinite bits = true := by
          unfold f64BitsIsFinite; rw [decide_eq_true_eq, ← hbexp_eq]; omega
        have hbexp0 : f64ExpBits bits = 0 := by
          rw [← hbexp_eq]; change (bits >>> 52 &&& 2047).toNat = 0; rw [hbEq0]; rfl
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPack _ m _ X ⟨R, by decide, hmSlot, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun _ => ?_) (fun hf => absurd hfin (by rw [hf]; decide)) hm'
        have hrat : dyadicVal (if neg ≠ 0#64 then -(Int.ofNat frac.toNat) else Int.ofNat frac.toNat)
            (BitVec.signExtend 64 (-1074#32)).toInt = f64BitsToRat bits := by
          have hs1074 : (BitVec.signExtend 64 (-1074#32)).toInt = -1074 := by decide
          rw [hs1074]
          unfold f64BitsToRat
          simp only [hbexp0, beq_self_eq_true, ↓reduceIte, ← hfrac_eq]
          by_cases hs : f64SignBit bits = true
          · have hne : neg ≠ 0#64 := hneg_iff.mpr hs
            rw [ite_eq_left hne, ite_eq_left hs]
            rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_neg, Rat.neg_mul]
          · have heq : ¬ neg ≠ 0#64 := fun h => hs (hneg_iff.mp h)
            rw [ite_eq_right heq, ite_eq_right hs]
        refine henc _ ?_ ?_
        · change CReal.ofRat (dyadicVal
            ((if neg ≠ 0#64 then -(Int.ofNat frac.toNat) else Int.ofNat frac.toNat) - 0)
            (BitVec.signExtend 64 (-1074#32)).toInt) ≤ _
          rw [Int.sub_zero, hrat]; exact CReal.le_refl _
        · change _ ≤ CReal.ofRat (dyadicVal
            ((if neg ≠ 0#64 then -(Int.ofNat frac.toNat) else Int.ofNat frac.toNat) + 0)
            (BitVec.signExtend 64 (-1074#32)).toInt)
          rw [Int.add_zero, hrat]; exact CReal.le_refl _
    · ftactic =>
        -- Branch 4: `bexp != 0x7FF, bexp != 0`: normal -> `pack(res, neg, 2^52 | frac, ...)`
        rename_i hbNe2047
        have hbexpNe : bexp.toNat ≠ 2047 := fun h => hbNe2047 (BitVec.eq_of_toNat_eq h)
        have hfin : f64BitsIsFinite bits = true := by
          unfold f64BitsIsFinite; rw [decide_eq_true_eq, ← hbexp_eq]; omega
        have hbexpNz : f64ExpBits bits ≠ 0 := fun h =>
          hc (BitVec.eq_of_toNat_eq (by change bexp.toNat = 0; rw [hbexp_eq, h]))
        have hexpI : (bexp - 1075#64).toInt = Int.ofNat (f64ExpBits bits) - 1075 := by
          have hbI : bexp.toInt = Int.ofNat (f64ExpBits bits) := by
            have h := BitVec.toInt_eq_toNat_cond bexp
            have hlt : 2 * bexp.toNat < 2 ^ 64 := by omega
            simp only [hlt, ↓reduceIte] at h
            simpa [hbexp_eq, Int.ofNat_eq_natCast] using h
          have h1075 : (1075#64 : BitVec 64).toInt = 1075 := by decide
          have hpow : (2 ^ 64 : Int) = 18446744073709551616 := by decide
          rw [BitVec.toInt_sub, hbI, h1075]
          simp only [Int.ofNat_eq_natCast]
          rw [Int.bmod_eq_of_le (by omega) (by omega)]
        have hexpB : Int.ofNat (bexp - 1075#64).toInt.natAbs ≤ 2 ^ 40 := by
          rw [hexpI]; have : (2 ^ 40 : Int) = 1099511627776 := by decide
          simp only [Int.ofNat_eq_natCast]; omega
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPack _ m _ X ⟨R, hexpB, hmSlot, fun w m' hwf henc hm' => ?_⟩
        refine hQ w m' hwf (fun _ => ?_) (fun hf => absurd hfin (by rw [hf]; decide)) hm'
        have hor := bv64_or_pow52_toNat hfrac_lt
        have hrat : dyadicVal
            (if neg ≠ 0#64 then -(Int.ofNat (0x0010000000000000#64 ||| frac).toNat)
             else Int.ofNat (0x0010000000000000#64 ||| frac).toNat)
            (bexp - 1075#64).toInt = f64BitsToRat bits := by
          rw [hor, hexpI, hfrac_eq]
          unfold f64BitsToRat
          have hb0f : (f64ExpBits bits == 0) = false := beq_eq_false_iff_ne.mpr hbexpNz
          simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
          by_cases hs : f64SignBit bits = true
          · have hne : neg ≠ 0#64 := hneg_iff.mpr hs
            rw [ite_eq_left hne, ite_eq_left hs]
            rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_neg, Rat.neg_mul]
          · have heq : ¬ neg ≠ 0#64 := fun h => hs (hneg_iff.mp h)
            rw [ite_eq_right heq, ite_eq_right hs]
        refine henc _ ?_ ?_
        · change CReal.ofRat (dyadicVal
            ((if neg ≠ 0#64 then -(Int.ofNat (0x0010000000000000#64 ||| frac).toNat)
              else Int.ofNat (0x0010000000000000#64 ||| frac).toNat) - 0)
            (bexp - 1075#64).toInt) ≤ _
          rw [Int.sub_zero, hrat]; exact CReal.le_refl _
        · change _ ≤ CReal.ofRat (dyadicVal
            ((if neg ≠ 0#64 then -(Int.ofNat (0x0010000000000000#64 ||| frac).toNat)
              else Int.ofNat (0x0010000000000000#64 ||| frac).toNat) + 0)
            (bexp - 1075#64).toInt)
          rw [Int.add_zero, hrat]; exact CReal.le_refl _

/-! ## 4. `brep_fb64_neg_wp` (fn 10) -/

public theorem brep_fb64_neg_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec) :
    ∀ xs m Q X, brepFb64NegSpec xs m Q X → Func.wp Γ brep_fb64_neg.body xs m Q X := by
  dsimp [brep_fb64_neg]
  rintro ⟨resPtr, aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, hldR, hldE, hWfA⟩, hmSlot, hQ⟩
  unfold Func.wp brep_fb64_neg_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldM, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, hldR, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨_, hldE, ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' => ?_⟩
                    exact hQ w m' hwf (fun x _ => henc (-x)) hm'
                · ftactic =>
                    have hfin : wa.rad_m ≠ fb64IndetRad := hc
                    let w : Fb64Word := ⟨0#64 - wa.mid_m, wa.rad_m, wa.exp⟩
                    have hWfW : w.Wf := by
                      have hw := hWfA.resolve_left hfin
                      have hmaxMid : fb64MaxMid = (1 <<< 60) - 1 := rfl
                      have hmaxMidV : ((1 <<< 60 : Int) - 1) = 1152921504606846975 := by decide
                      have hpow : (2 ^ 64 : Int) = 18446744073709551616 := by decide
                      have hmB := hw.1; rw [hmaxMid, hmaxMidV] at hmB
                      have hnegI : (0#64 - wa.mid_m).toInt = -wa.mid_m.toInt := by
                        rw [BitVec.zero_sub, BitVec.toInt_neg]
                        simp only [Int.ofNat_eq_natCast] at hmB
                        rw [Int.bmod_eq_of_le (by omega) (by omega)]
                      right
                      refine ⟨?_, hw.2.1, hw.2.2⟩
                      dsimp only [w]; rw [hnegI, Int.natAbs_neg]; exact hw.1
                    obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store w hmSlot
                    sym =>
                      fsteps
                      tactic =>
                        exact ⟨hok0, hok1, hok2, hQ w _ hWfW
                          (fun x hx => fb64_neg_encloses hWfA hx hfin) hm'⟩

/-! ## 5. `brep_fb64_sgn_wp` (fn 11) -/

private theorem bv32_setWidth64_toInt (r : BitVec 32) :
    (r.setWidth 64).toInt = Int.ofNat r.toNat ∧
    (0#64 - r.setWidth 64).toInt = -(Int.ofNat r.toNat) := by
  have hrLt := r.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have htoN : (r.setWidth 64).toNat = r.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h1 : (r.setWidth 64).toInt = Int.ofNat r.toNat := by
    have h := BitVec.toInt_eq_toNat_cond (r.setWidth 64)
    have hlt : 2 * (r.setWidth 64).toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h
    simpa [htoN, Int.ofNat_eq_natCast] using h
  refine ⟨h1, ?_⟩
  rw [BitVec.zero_sub, BitVec.toInt_neg, h1]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

public theorem brep_fb64_sgn_wp (Γ : Env) :
    ∀ xs m Q X, brepFb64SgnSpec xs m Q X → Func.wp Γ brep_fb64_sgn.body xs m Q X := by
  dsimp [brep_fb64_sgn]
  rintro ⟨aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, hldR, _, _⟩, _, hQ⟩
  unfold Func.wp brep_fb64_sgn_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldR, ?_⟩
      sym =>
        fsteps_nogrp
        · tactic => exact Or.inl rfl
        · tactic => intro h; exact absurd h (by decide)
        · tactic => intro h; exact absurd h (by decide)
        · ftactic =>
            have hfin : wa.rad_m ≠ fb64IndetRad := hc
            obtain ⟨hrI, hnrI⟩ := bv32_setWidth64_toInt wa.rad_m
            refine ⟨_, hldM, ?_⟩
            sym =>
              fsteps_nogrp
              · tactic => exact Or.inr (Or.inl rfl)
              · tactic =>
                  intro _ x hx
                  have hgt : Int.ofNat wa.rad_m.toNat < wa.mid_m.toInt := by
                    have h := BitVec.slt_iff_toInt_lt.mp hc; rwa [hrI] at h
                  exact fb64_sgn_pos_sound hx hfin hgt
              · tactic => intro h; exact absurd h (by decide)
              · tactic => exact Or.inr (Or.inr rfl)
              · tactic => intro h; exact absurd h (by decide)
              · tactic =>
                  intro _ x hx
                  have hlt : wa.mid_m.toInt < -(Int.ofNat wa.rad_m.toNat) := by
                    have h := BitVec.slt_iff_toInt_lt.mp hc; rwa [hnrI] at h
                  exact fb64_sgn_neg_sound hx hfin hlt
              · tactic => exact Or.inl rfl
              · tactic => intro h; exact absurd h (by decide)
              · tactic => intro h; exact absurd h (by decide)

#assert_std3 brep_fb64_pack_wp
#assert_std3 brep_fb64_from_i64_wp
#assert_std3 brep_fb64_from_f64_bits_wp
#assert_std3 brep_fb64_neg_wp
#assert_std3 brep_fb64_sgn_wp

end LeanQbe.T.Examples.BRep.Proofs
