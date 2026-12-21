/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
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

/-!
# FrameCalc V2.10 Core WP Proofs (`1`–`7`, Layer 1) for Stage V4a Analytic Boolean Engine
  (`BRep/Proofs/VKernelAnalyticBoolCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all public decls prefixed `vkab*`)
WP proofs for Layer 1 core functions (`1`–`7`):
1. `vkab_umul64_hi_wp`
2. `vkab_mul128_hi_wp`
3. `vkab_mul_u64_i64_hi_wp`
4. `vkab_cmp_mul128_wp`
5. `vkab_i128_add_mul64_wp`
6. `vkab_check_surf_wp`
7. `vkab_eval_surf_sign_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Load/Store, BitVec, & Separation-Logic Helpers (`vkab*`) -/

/-- Opaque wrapper preventing `fsteps_nogrp` from eagerly applying postconditions. -/
public def VkabHoldPost (P : Prop) : Prop := P

public theorem vkab_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkab_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkab_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkab_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkab_wp_store32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkab_wp_store32_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v.val)) :
    wp Γ Q X (Expr.store (t := i32) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkab_loadVal_cell32 {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell (t := i32) a v ⋆ R) m) : loadVal m i32 a = some v :=
  loadVal_cell (t := i32) (by decide) h

public theorem vkab_store_cell32 {a : BitVec 64} {v0 : BitVec 32} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell (t := i32) a v0 ⋆ R) m) :
    storeOk m i32 a ∧ (cell (t := i32) a v ⋆ R) (storeMem m i32 a v) :=
  store_cell (t := i32) v (by decide) h

public theorem vkab_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem vkab_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkab_bv64_ofInt_toInt {v : Int} (hv : vkabInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkab_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkab_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkab_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem vkab_bv64_ofInt_eq_iff {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [vkab_bv64_ofInt_toInt ha, vkab_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem vkab_bv64_shift_le_iff {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkab_bv64_ofInt_toInt hv
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  generalize hn : (BitVec.ofInt 64 v).toNat = n at htoInt ⊢
  have hlt64 : n < 2 ^ 64 := hn ▸ (BitVec.ofInt 64 v).isLt
  split at htoInt
  case isTrue h2 =>
    subst htoInt
    have hn63 : n < 2 ^ 63 :=
      Nat.lt_of_mul_lt_mul_left (a := 2) (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact h2)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hn63 hB) (by decide)),
        Nat.two_mul, Nat.add_le_add_iff_right]
    exact ⟨fun h => ⟨by omega, Int.ofNat_le.mpr h⟩, fun h => Int.ofNat_le.mp h.2⟩
  case isFalse h2 =>
    subst htoInt
    have hn63 : 2 ^ 63 ≤ n :=
      Nat.le_of_mul_le_mul_left (c := 2)
        (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact Nat.le_of_not_lt h2) (by decide)
    by_cases hwrap : n + B < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hwrap]; refine ⟨fun _ => by omega, fun _ => by omega⟩
    · have hwle : 2 ^ 64 ≤ n + B := Nat.le_of_not_lt hwrap
      have hsubLt : n + B - 2 ^ 64 < B := by omega
      rw [Nat.mod_eq_sub_mod hwle,
          Nat.mod_eq_of_lt (Nat.lt_trans hsubLt (Nat.lt_trans hB (by decide)))]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

public theorem vkab_bv64_shift_ok {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [vkab_bv64_ofNat_toNat (by omega), vkab_bv64_ofNat_toNat (by omega)] at h
  exact (vkab_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem vkab_bv64_shift_fail {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [vkab_bv64_ofNat_toNat (by omega), vkab_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((vkab_bv64_shift_le_iff hv hB).mpr hb) h

public theorem vkab_fail3_iff {P : Prop} (hN : ¬ P) :
    BitVec.ofNat 64 vkabErrDegenerate = BitVec.ofNat 64 vkabOk ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem vkab_fail5_iff {P : Prop} (hN : ¬ P) :
    BitVec.ofNat 64 vkabErrCapacity = BitVec.ofNat 64 vkabOk ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem vkab_fail6_iff {P : Prop} (hN : ¬ P) :
    BitVec.ofNat 64 vkabErrCertFail = BitVec.ofNat 64 vkabOk ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

/-! ## 2. Exact 128-Bit Pure-GPR Arithmetic WP Proofs (`1`–`5`) -/

/-- 1. `brep_vkab_umul64_hi`: exact unsigned 64×64 high 64 bits. -/
public theorem vkab_umul64_hi_wp (Γ : Env) :
    ∀ xs m Q X, vkabUmul64HiSpec xs m Q X → Func.wp Γ brep_vkab_umul64_hi.body xs m Q X := by
  dsimp [brep_vkab_umul64_hi, vkabUmul64HiSpec]
  rintro ⟨ua, ub, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkab_umul64_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmask : ∀ x : BitVec 64, (x &&& 4294967295#64).toNat = x.toNat % 2 ^ 32 := fun x => by
        rw [BitVec.toNat_and, show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have hshr : ∀ x : BitVec 64, (x >>> (32#64 : BitVec 64)).toNat = x.toNat / 2 ^ 32 :=
        fun x => by
          change (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have ha0 : (ua &&& 4294967295#64).toNat = ua.toNat % 2 ^ 32 := hmask ua
      have ha1 : (ua >>> (32#64 : BitVec 64)).toNat = ua.toNat / 2 ^ 32 := hshr ua
      have hb0 : (ub &&& 4294967295#64).toNat = ub.toNat % 2 ^ 32 := hmask ub
      have hb1 : (ub >>> (32#64 : BitVec 64)).toNat = ub.toNat / 2 ^ 32 := hshr ub
      have ha0L : ua.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hb0L : ub.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have ha1L : ua.toNat / 2 ^ 32 < 2 ^ 32 := by have := ua.isLt; omega
      have hb1L : ub.toNat / 2 ^ 32 < 2 ^ 32 := by have := ub.isLt; omega
      have hmProd : ∀ x y : BitVec 64, x.toNat < 2 ^ 32 → y.toNat < 2 ^ 32 →
          (x * y).toNat = x.toNat * y.toNat := fun x y hx hy => by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' hx hy)]
      have hp00 : ((ua &&& 4294967295#64) * (ub &&& 4294967295#64)).toNat =
          (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) := by
        rw [hmProd _ _ (by omega) (by omega), ha0, hb0]
      have hp01 : ((ua &&& 4294967295#64) * (ub >>> (32#64 : BitVec 64))).toNat =
          (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) := by
        rw [hmProd _ _ (by omega) (by omega), ha0, hb1]
      have hp10 : ((ua >>> (32#64 : BitVec 64)) * (ub &&& 4294967295#64)).toNat =
          (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) := by
        rw [hmProd _ _ (by omega) (by omega), ha1, hb0]
      have hp11 : ((ua >>> (32#64 : BitVec 64)) * (ub >>> (32#64 : BitVec 64))).toNat =
          (ua.toNat / 2 ^ 32) * (ub.toNat / 2 ^ 32) := by
        rw [hmProd _ _ (by omega) (by omega), ha1, hb1]
      have hEx := vkab_umul64_hi_exact ua.toNat ub.toNat ua.isLt ub.isLt
      have hGoalEq :
          ((ua >>> (32 : Nat)) * (ub >>> (32 : Nat)) +
           (((ua &&& (4294967295 : BitVec 64)) * (ub >>> (32 : Nat))) >>> (32 : Nat)) +
           (((ua >>> (32 : Nat)) * (ub &&& (4294967295 : BitVec 64))) >>> (32 : Nat)) +
           ((((((ua &&& (4294967295 : BitVec 64)) *
                (ub &&& (4294967295 : BitVec 64))) >>> (32 : Nat)) +
             (((ua &&& (4294967295 : BitVec 64)) * (ub >>> (32 : Nat))) &&&
               (4294967295 : BitVec 64)) +
             (((ua >>> (32 : Nat)) * (ub &&& (4294967295 : BitVec 64))) &&&
               (4294967295 : BitVec 64))) >>>
             (32 : Nat)))) =
          BitVec.ofNat 64 (vkabUmul64Hi ua.toNat ub.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have hshrN : ∀ x : BitVec 64, (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32 := fun x => by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        simp only [BitVec.toNat_add, show (4294967295 : BitVec 64) = 4294967295#64 from rfl,
          hshrN, hmask, show ua >>> (32 : Nat) = ua >>> 32#64 from rfl,
          show ub >>> (32 : Nat) = ub >>> 32#64 from rfl, hp00, hp01, hp10, hp11]
        have h1 : (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 < 2 ^ 32 :=
          Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha0L hb0L)
        have h2 : (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) % 2 ^ 32 < 2 ^ 32 :=
          Nat.mod_lt _ (by decide)
        have h3 : (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 :=
          Nat.mod_lt _ (by decide)
        have h4 : (ua.toNat / 2 ^ 32) * (ub.toNat / 2 ^ 32) < 2 ^ 64 :=
          Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' ha1L hb1L) (by decide)
        have h5 : (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) / 2 ^ 32 < 2 ^ 32 :=
          Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha0L hb1L)
        have h6 : (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 < 2 ^ 32 :=
          Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1L hb0L)
        have hMidLt : ((ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 +
            (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) % 2 ^ 32 +
            (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) % 2 ^ 32) < 2 ^ 64 := by omega
        have hSumLt := hEx.2
        have hEq := hEx.1
        rw [Nat.mod_eq_of_lt (by omega :
              (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 +
              (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) % 2 ^ 32 < 2 ^ 64),
            Nat.mod_eq_of_lt hMidLt,
            Nat.mod_eq_of_lt (by omega :
              (ua.toNat / 2 ^ 32) * (ub.toNat / 2 ^ 32) +
              (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) / 2 ^ 32 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega :
              (ua.toNat / 2 ^ 32) * (ub.toNat / 2 ^ 32) +
              (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) / 2 ^ 32 +
              (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 < 2 ^ 64),
            Nat.mod_eq_of_lt hSumLt, hEq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by rw [← hEq]; exact hSumLt)]
      rw [hGoalEq]; exact hQ

/-- 2. `brep_vkab_mul128_hi`: exact signed 64×64 high 64 bits (Hacker's Delight). -/
public theorem vkab_mul128_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkab_umul64_hi" vkabUmul64HiSpec) :
    ∀ xs m Q X, vkabMul128HiSpec xs m Q X → Func.wp Γ brep_vkab_mul128_hi.body xs m Q X := by
  dsimp [brep_vkab_mul128_hi, vkabMul128HiSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  have hEx := (vkab_mul128_hi_exact a b).1
  have h0eq : (0#64 : BitVec 64) = (0 : BitVec 64) := rfl
  unfold Func.wp brep_vkab_mul128_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, vkabUmul64HiSpec]
      let uhi := BitVec.ofNat 64 (vkabUmul64Hi a.toNat b.toNat)
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (h1, ()) ml => ml = m ∧ h1 = if a.slt 0#64 then uhi - b else uhi)
          · rintro _J1 ⟨h1, ⟨⟩⟩ ml ⟨hml, rfl⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_join_group (ts := [i64])
                  (P := fun (h2, ()) ml2 =>
                    ml2 = m ∧ h2 = if b.slt 0#64 then (if a.slt 0#64 then uhi - b else uhi) - a
                      else (if a.slt 0#64 then uhi - b else uhi))
                · rintro _J2 ⟨h2, ⟨⟩⟩ ml2 ⟨hml2, rfl⟩
                  sym =>
                    fsteps_nogrp
                    ftactic => rw [hml2, hEx]; exact hQ
                · intro _J2 _hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨hml, by rw [h0eq, hc]; rfl⟩
                    · ftactic => exact ⟨hml, by rw [h0eq, hc]; rfl⟩
          · intro _J1 _hJ1
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, by rw [h0eq, hc]; rfl⟩
              · ftactic => exact ⟨rfl, by rw [h0eq, hc]; rfl⟩

/-- 3. `brep_vkab_mul_u64_i64_hi`: exact unsigned-64 × signed-64 high 64 bits. -/
public theorem vkab_mul_u64_i64_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkab_umul64_hi" vkabUmul64HiSpec) :
    ∀ xs m Q X, vkabMulU64I64HiSpec xs m Q X →
      Func.wp Γ brep_vkab_mul_u64_i64_hi.body xs m Q X := by
  dsimp [brep_vkab_mul_u64_i64_hi, vkabMulU64I64HiSpec]
  rintro ⟨ux, c, ⟨⟩⟩ m Q X hQ
  have hEx := (vkab_mul_u64_i64_hi_exact ux c).1
  have h0eq : (0#64 : BitVec 64) = (0 : BitVec 64) := rfl
  unfold Func.wp brep_vkab_mul_u64_i64_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, vkabUmul64HiSpec]
      let uhi := BitVec.ofNat 64 (vkabUmul64Hi ux.toNat c.toNat)
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (h1, ()) ml => ml = m ∧ h1 = if c.slt 0#64 then uhi - ux else uhi)
          · rintro _J ⟨h1, ⟨⟩⟩ ml ⟨hml, rfl⟩
            sym =>
              fsteps_nogrp
              ftactic => rw [hml, hEx]; exact hQ
          · intro _J _hJ
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, by rw [h0eq, hc]; rfl⟩
              · ftactic => exact ⟨rfl, by rw [h0eq, hc]; rfl⟩

/-- 4. `brep_vkab_cmp_mul128`: exact overflow-free 128-bit `sign(a*b - c*d)`. -/
public theorem vkab_cmp_mul128_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkab_mul128_hi" vkabMul128HiSpec) :
    ∀ xs m Q X, vkabCmpMul128Spec xs m Q X → Func.wp Γ brep_vkab_cmp_mul128.body xs m Q X := by
  dsimp [brep_vkab_cmp_mul128, vkabCmpMul128Spec]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X hQ
  have hEx := vkab_cmp_mul128_exact a b c d
  have hQm1 : BitVec.ofInt 64 (-1) = (0#64 : BitVec 64) - 1#64 := rfl
  unfold Func.wp brep_vkab_cmp_mul128_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulHi
      dsimp only [vals, Arg.val, vkabMul128HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMulHi
          dsimp only [vals, Arg.val, vkabMul128HiSpec]
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [← hEx] at hQ; simp only [hc, ↓reduceIte] at hQ; exact hQ
            · ftactic =>
                rename_i h1f
                rw [← hEx] at hQ; simp only [h1f, hc, Bool.false_eq_true, ↓reduceIte] at hQ
                exact hQ
            · ftactic =>
                rename_i h1f h2f
                have hlt : a * b < c * d := by
                  rw [BitVec.lt_def, BitVec.toNat_mul, BitVec.toNat_mul]; exact hc
                rw [← hEx] at hQ; simp only [h1f, h2f, hlt, Bool.false_eq_true, ↓reduceIte] at hQ
                exact hQ
            · ftactic =>
                rename_i h1f h2f h3f
                have hnl : ¬ (a * b < c * d) := fun h =>
                  h3f (by rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                have hgt : c * d < a * b := by
                  rw [BitVec.lt_def, BitVec.toNat_mul, BitVec.toNat_mul]; exact hc
                rw [← hEx] at hQ
                simp only [h1f, h2f, hnl, hgt, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
            · ftactic =>
                rename_i h1f h2f h3f
                have hnl : ¬ (a * b < c * d) := fun h =>
                  h3f (by rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                have hng : ¬ (c * d < a * b) := fun h =>
                  hc (by rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                rw [← hEx] at hQ
                simp only [h1f, h2f, hnl, hng, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ

/-- 5. `brep_vkab_i128_add_mul64`: exact signed 128-bit FMA `acc += (alo, ahi) * c`. -/
public theorem vkab_i128_add_mul64_wp (Γ : Env)
    (hMulUI : Γ.Has "brep_vkab_mul_u64_i64_hi" vkabMulU64I64HiSpec) :
    ∀ xs m Q X, vkabI128AddMul64Spec xs m Q X →
      Func.wp Γ brep_vkab_i128_add_mul64.body xs m Q X := by
  dsimp [brep_vkab_i128_add_mul64]
  rintro ⟨accPtr, alo, ahi, c, ⟨⟩⟩ m Q X ⟨acc, R, hMem, htotLo, htotHi, hahLo, hahHi, hQ⟩
  have hHold : VkabHoldPost (∀ m' : Mem 64,
      (VkabI128At accPtr (vkabI128OfInt
        (vkabI128Val acc + (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) * c.toInt)) ⋆ R) m' →
      Q (BitVec.ofNat 64 vkabOk, ()) m') := hQ
  clear hQ
  rcases sep_iff.mp hMem with ⟨m1, m2, hu, hdj, ⟨hloLt, hhiR, hCells⟩, hR⟩
  have hmCell : (cell64 accPtr (BitVec.ofNat 64 acc.lo) ⋆
      cell64 (accPtr + 8#64) (BitVec.ofInt 64 acc.hi) ⋆ R) m := by
    have h1 : ((cell64 accPtr (BitVec.ofNat 64 acc.lo) ⋆
        cell64 (accPtr + 8#64) (BitVec.ofInt 64 acc.hi)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, hCells, hR⟩
    fperm h1
  have lLo : loadVal m i64 accPtr = some (BitVec.ofNat 64 acc.lo) :=
    loadVal_cell64 (fperm% hmCell : (cell64 accPtr _ ⋆ _) m)
  have hEx := vkab_i128_add_mul64_exact acc alo ahi c hloLt hhiR htotLo htotHi ⟨hahLo, hahHi⟩
  have hOf := vkab_i128OfInt_val htotLo htotHi
  unfold Func.wp brep_vkab_i128_add_mul64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulUI
      dsimp only [vals, Arg.val, vkabMulU64I64HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          let plo := alo * c
          let phi := ahi * c +
            BitVec.ofInt 64 (Int.ediv ((alo.toNat : Int) * c.toInt) (2 ^ 64 : Int))
          let oldLo := BitVec.ofNat 64 acc.lo
          let nlo := oldLo + plo
          apply wp_join_group (ts := [i64])
            (P := fun (car, ()) ml =>
              m = ml ∧ car = if nlo < oldLo then 1#64 else 0#64)
          · rintro _J ⟨car, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            obtain ⟨stLo, hm1⟩ := store_cell64 nlo
              (fperm% hmCell : (cell64 accPtr (BitVec.ofNat 64 acc.lo) ⋆ _) m)
            have lHi : loadVal (storeMem m i64 accPtr nlo) i64 (accPtr + 8#64) =
                some (BitVec.ofInt 64 acc.hi) :=
              loadVal_cell64 (fperm% hm1 : (cell64 (accPtr + 8#64) _ ⋆ _) _)
            let nhi := BitVec.ofInt 64 acc.hi + phi + (if nlo < oldLo then 1#64 else 0#64)
            obtain ⟨stHi, hm2⟩ := store_cell64 nhi
              (fperm% hm1 : (cell64 (accPtr + 8#64) (BitVec.ofInt 64 acc.hi) ⋆ _) _)
            dsimp only [Blocks.get]
            apply vkab_wp_store64 stLo
            sym =>
              fsteps_nogrp
              ftactic =>
                have hA : (cell64 accPtr (BitVec.ofNat 64 (vkabI128OfInt
                    (vkabI128Val acc + (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) *
                      c.toInt)).lo) ⋆
                    cell64 (accPtr + 8#64) (BitVec.ofInt 64 (vkabI128OfInt
                    (vkabI128Val acc + (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) *
                      c.toInt)).hi) ⋆ R)
                    (storeMem (storeMem m i64 accPtr nlo) i64 (accPtr + 8#64) nhi) := by
                  rw [← hEx.1, ← hEx.2]; fperm hm2
                obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ :=
                  sep_iff.mp (fperm% hA : ((cell64 accPtr _ ⋆ cell64 (accPtr + 8#64) _) ⋆ R) _)
                exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hOf.2.1, hOf.2.2, hCa⟩, hRb⟩
          · intro _J _hJ
            have hModEq : (acc.lo + alo.toNat * c.toNat) % 2 ^ 64 = nlo.toNat := by
              dsimp only [nlo, oldLo, plo]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.add_mod]
            have hOldEq : acc.lo % 2 ^ 64 = oldLo.toNat := by
              dsimp only [oldLo]; rw [BitVec.toNat_ofNat]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : nlo < oldLo := by
                    rw [BitVec.lt_def, ← hModEq, ← hOldEq]; exact hc
                  exact ⟨rfl, by simp [hlt]⟩
              · ftactic =>
                  have hnl : ¬ (nlo < oldLo) := fun h =>
                    hc (by rw [hModEq, hOldEq]; exact BitVec.lt_def.mp h)
                  exact ⟨rfl, by simp [hnl]⟩

/-! ## 3. Analytic Surface Validator & Implicit Sign/Grad WP Proofs (`6`–`8`) -/

private theorem vkab_bv64_add_mul_in62 {v B : Int} (h : -B ≤ v ∧ v ≤ B) (hB : B ≤ 2 ^ 62) :
    vkabInI64 v := by unfold vkabInI64; omega

private theorem vkab_surf_in_range_prod {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

private theorem vkab_check_surf_orth_of_bv {s : VkabSurfModel}
    (hscHi : s.frameScale ≤ 1024)
    (huxB : vkabInFrame s.ux) (huyB : vkabInFrame s.uy) (huzB : vkabInFrame s.uz)
    (hvxB : vkabInFrame s.vx) (hvyB : vkabInFrame s.vy) (hvzB : vkabInFrame s.vz)
    (hwxB : vkabInFrame s.wx) (hwyB : vkabInFrame s.wy) (hwzB : vkabInFrame s.wz)
    (huuE : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.ux +
            BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.uy +
            BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (hvvE : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.vx +
            BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.vy +
            BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (hwwE : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.wx +
            BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.wy +
            BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.wz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (huvE : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vx +
            BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vy +
            BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vz = 0)
    (hvwE : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.wx +
            BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.wy +
            BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.wz = 0)
    (hwuE : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.ux +
            BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.uy +
            BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.uz = 0)
    (hdetE : (BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vz -
              BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vy) * BitVec.ofInt 64 s.wx +
             (BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vx -
              BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vz) * BitVec.ofInt 64 s.wy +
             (BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vy -
              BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vx) * BitVec.ofInt 64 s.wz =
             BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale *
               BitVec.ofNat 64 s.frameScale) :
    let sc : Int := (s.frameScale : Int)
    s.ux * s.ux + s.uy * s.uy + s.uz * s.uz = sc * sc ∧
    s.vx * s.vx + s.vy * s.vy + s.vz * s.vz = sc * sc ∧
    s.wx * s.wx + s.wy * s.wy + s.wz * s.wz = sc * sc ∧
    s.ux * s.vx + s.uy * s.vy + s.uz * s.vz = 0 ∧
    s.vx * s.wx + s.vy * s.wy + s.vz * s.wz = 0 ∧
    s.wx * s.ux + s.wy * s.uy + s.wz * s.uz = 0 ∧
    (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz = sc * sc * sc := by
  let scI : Int := (s.frameScale : Int)
  have hscEq : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 scI := rfl
  have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have hscB : -1024 ≤ scI ∧ scI ≤ 1024 := by dsimp only [scI]; omega
  have huxB' : -1024 ≤ s.ux ∧ s.ux ≤ 1024 := huxB
  have huyB' : -1024 ≤ s.uy ∧ s.uy ≤ 1024 := huyB
  have huzB' : -1024 ≤ s.uz ∧ s.uz ≤ 1024 := huzB
  have hvxB' : -1024 ≤ s.vx ∧ s.vx ≤ 1024 := hvxB
  have hvyB' : -1024 ≤ s.vy ∧ s.vy ≤ 1024 := hvyB
  have hvzB' : -1024 ≤ s.vz ∧ s.vz ≤ 1024 := hvzB
  have hwxB' : -1024 ≤ s.wx ∧ s.wx ≤ 1024 := hwxB
  have hwyB' : -1024 ≤ s.wy ∧ s.wy ≤ 1024 := hwyB
  have hwzB' : -1024 ≤ s.wz ∧ s.wz ≤ 1024 := hwzB
  have hs2B := vkab_surf_in_range_prod hscB hscB
  have hs3B := vkab_surf_in_range_prod hs2B hscB
  have huuB : -(3 * 1048576) ≤ s.ux * s.ux + s.uy * s.uy + s.uz * s.uz ∧
      s.ux * s.ux + s.uy * s.uy + s.uz * s.uz ≤ 3 * 1048576 := by
    have := vkab_surf_in_range_prod huxB' huxB'
    have := vkab_surf_in_range_prod huyB' huyB'
    have := vkab_surf_in_range_prod huzB' huzB'; omega
  have hvvB : -(3 * 1048576) ≤ s.vx * s.vx + s.vy * s.vy + s.vz * s.vz ∧
      s.vx * s.vx + s.vy * s.vy + s.vz * s.vz ≤ 3 * 1048576 := by
    have := vkab_surf_in_range_prod hvxB' hvxB'
    have := vkab_surf_in_range_prod hvyB' hvyB'
    have := vkab_surf_in_range_prod hvzB' hvzB'; omega
  have hwwB : -(3 * 1048576) ≤ s.wx * s.wx + s.wy * s.wy + s.wz * s.wz ∧
      s.wx * s.wx + s.wy * s.wy + s.wz * s.wz ≤ 3 * 1048576 := by
    have := vkab_surf_in_range_prod hwxB' hwxB'
    have := vkab_surf_in_range_prod hwyB' hwyB'
    have := vkab_surf_in_range_prod hwzB' hwzB'; omega
  have huvB : -(3 * 1048576) ≤ s.ux * s.vx + s.uy * s.vy + s.uz * s.vz ∧
      s.ux * s.vx + s.uy * s.vy + s.uz * s.vz ≤ 3 * 1048576 := by
    have := vkab_surf_in_range_prod huxB' hvxB'
    have := vkab_surf_in_range_prod huyB' hvyB'
    have := vkab_surf_in_range_prod huzB' hvzB'; omega
  have hvwB : -(3 * 1048576) ≤ s.vx * s.wx + s.vy * s.wy + s.vz * s.wz ∧
      s.vx * s.wx + s.vy * s.wy + s.vz * s.wz ≤ 3 * 1048576 := by
    have := vkab_surf_in_range_prod hvxB' hwxB'
    have := vkab_surf_in_range_prod hvyB' hwyB'
    have := vkab_surf_in_range_prod hvzB' hwzB'; omega
  have hwuB : -(3 * 1048576) ≤ s.wx * s.ux + s.wy * s.uy + s.wz * s.uz ∧
      s.wx * s.ux + s.wy * s.uy + s.wz * s.uz ≤ 3 * 1048576 := by
    have := vkab_surf_in_range_prod hwxB' huxB'
    have := vkab_surf_in_range_prod hwyB' huyB'
    have := vkab_surf_in_range_prod hwzB' huzB'; omega
  have hdetB : -(6 * 1073741824) ≤
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ∧
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ≤ 6 * 1073741824 := by
    have h1 := vkab_surf_in_range_prod huyB' hvzB'
    have h2 := vkab_surf_in_range_prod huzB' hvyB'
    have h3 := vkab_surf_in_range_prod huzB' hvxB'
    have h4 := vkab_surf_in_range_prod huxB' hvzB'
    have h5 := vkab_surf_in_range_prod huxB' hvyB'
    have h6 := vkab_surf_in_range_prod huyB' hvxB'
    have ha := vkab_surf_in_range_prod (a := s.uy * s.vz - s.uz * s.vy)
      (A := 2 * 1048576) (by omega) hwxB'
    have hb := vkab_surf_in_range_prod (a := s.uz * s.vx - s.ux * s.vz)
      (A := 2 * 1048576) (by omega) hwyB'
    have hc' := vkab_surf_in_range_prod (a := s.ux * s.vy - s.uy * s.vx)
      (A := 2 * 1048576) (by omega) hwzB'
    omega
  rw [hscEq] at huuE hvvE hwwE hdetE
  rw [h0Eq] at huvE hvwE hwuE
  simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add] at huuE hvvE hwwE huvE hvwE hwuE
  simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add, vkab_bv64_ofInt_sub] at hdetE
  exact
    ⟨(vkab_bv64_ofInt_eq_iff (vkab_bv64_add_mul_in62 huuB (by decide))
       (vkab_bv64_add_mul_in62 hs2B (by decide))).mp huuE,
     (vkab_bv64_ofInt_eq_iff (vkab_bv64_add_mul_in62 hvvB (by decide))
       (vkab_bv64_add_mul_in62 hs2B (by decide))).mp hvvE,
     (vkab_bv64_ofInt_eq_iff (vkab_bv64_add_mul_in62 hwwB (by decide))
       (vkab_bv64_add_mul_in62 hs2B (by decide))).mp hwwE,
     (vkab_bv64_ofInt_eq_iff (vkab_bv64_add_mul_in62 huvB (by decide))
       ⟨by decide, by decide⟩).mp huvE,
     (vkab_bv64_ofInt_eq_iff (vkab_bv64_add_mul_in62 hvwB (by decide))
       ⟨by decide, by decide⟩).mp hvwE,
     (vkab_bv64_ofInt_eq_iff (vkab_bv64_add_mul_in62 hwuB (by decide))
       ⟨by decide, by decide⟩).mp hwuE,
     (vkab_bv64_ofInt_eq_iff (vkab_bv64_add_mul_in62 hdetB (by decide))
       (vkab_bv64_add_mul_in62 hs3B (by decide))).mp hdetE⟩

/-- 6. `brep_vkab_check_surf`: fail-closed validator for 128-byte `BrepVkabSurf`. -/
public theorem vkab_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, vkabCheckSurfSpec xs m Q X → Func.wp Γ brep_vkab_check_surf.body xs m Q X := by
  dsimp [brep_vkab_check_surf, vkabCheckSurfSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hNe0, s, hS, hQ⟩)
  · unfold Func.wp brep_vkab_check_surf_body
    sym => fsteps_nogrp
  · have hHold : VkabHoldPost (∀ rc : BitVec 64,
        (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate) →
        (rc = BitVec.ofNat 64 vkabOk ↔ VkabSurfValid s) → Q (rc, ()) m) := hQ
    clear hQ
    have hF3 : VkabHoldPost (¬ VkabSurfValid s → Q (3#64, ()) m) := fun hN =>
      hHold 3#64 (Or.inr rfl) (vkab_fail3_iff hN)
    rcases hS with ⟨⟨hid32, hk32, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR,
        hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hr1R, hr2R⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkab_bv32_zext64_toNat s.kind hk32
    have hscN := vkab_bv64_ofNat_toNat hsc64
    unfold Func.wp brep_vkab_check_surf_body
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply vkab_wp_load32 lk
          fsteps_nogrp; ftactic => apply vkab_wp_load64 lsc
          fsteps_nogrp
          · ftactic => exact hF3 fun h => by have := h.2.1; unfold vkabSurfTorus at this; omega
          · ftactic =>
              exact hF3 fun h => by
                have hsc0 : s.frameScale = 0 := by
                  have := congrArg BitVec.toNat hc; rw [hscN] at this; exact this
                have := h.2.2.1; omega
          · ftactic =>
              exact hF3 fun h => by
                have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
                rw [h1024] at hc
                have := h.2.2.2.1; unfold vkabFrameScaleMax at this; omega
          · ftactic =>
              rename_i _ hkOk hscNe0
              have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
              rw [h1024] at hc
              have hkLe : s.kind ≤ vkabSurfTorus := by unfold vkabSurfTorus; omega
              have hscLo : 1 ≤ s.frameScale := by
                have h0 : s.frameScale ≠ 0 := fun h0 => hscNe0 (by rw [h0]; rfl)
                omega
              have hscHi : s.frameScale ≤ vkabFrameScaleMax := by
                unfold vkabFrameScaleMax; omega
              clear lk lsc hscN hkOk hscNe0 hc h1024
              sym =>
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lcx
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lcy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lcz
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkab_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lr1
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lr2
                fsteps_nogrp
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail huzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hvxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hvyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hvzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hwxR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hwyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hwzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hr1R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3 fun h =>
                      vkab_bv64_shift_fail hr2R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add] at hc
                    exact hF3 fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add] at hc
                    exact hF3 fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add] at hc
                    exact hF3 fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc
                    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add] at hc
                    exact hF3 fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc
                    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add] at hc
                    exact hF3 fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc
                    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add] at hc
                    exact hF3 fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add,
                      vkab_bv64_ofInt_sub] at hc
                    exact hF3 fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i hcxO hcyO hczO huxO huyO huzO hvxO hvyO hvzO hwxO hwyO hwzO hr1O hr2O
                      huuE hvvE hwwE huvE hvwE hwuE
                    have hcxB : vkabInCoord s.cx :=
                      vkab_bv64_shift_ok hcxR (B := 16384) (by decide) hcxO
                    have hcyB : vkabInCoord s.cy :=
                      vkab_bv64_shift_ok hcyR (B := 16384) (by decide) hcyO
                    have hczB : vkabInCoord s.cz :=
                      vkab_bv64_shift_ok hczR (B := 16384) (by decide) hczO
                    have huxB : vkabInFrame s.ux :=
                      vkab_bv64_shift_ok huxR (B := 1024) (by decide) huxO
                    have huyB : vkabInFrame s.uy :=
                      vkab_bv64_shift_ok huyR (B := 1024) (by decide) huyO
                    have huzB : vkabInFrame s.uz :=
                      vkab_bv64_shift_ok huzR (B := 1024) (by decide) huzO
                    have hvxB : vkabInFrame s.vx :=
                      vkab_bv64_shift_ok hvxR (B := 1024) (by decide) hvxO
                    have hvyB : vkabInFrame s.vy :=
                      vkab_bv64_shift_ok hvyR (B := 1024) (by decide) hvyO
                    have hvzB : vkabInFrame s.vz :=
                      vkab_bv64_shift_ok hvzR (B := 1024) (by decide) hvzO
                    have hwxB : vkabInFrame s.wx :=
                      vkab_bv64_shift_ok hwxR (B := 1024) (by decide) hwxO
                    have hwyB : vkabInFrame s.wy :=
                      vkab_bv64_shift_ok hwyR (B := 1024) (by decide) hwyO
                    have hwzB : vkabInFrame s.wz :=
                      vkab_bv64_shift_ok hwzR (B := 1024) (by decide) hwzO
                    have hr1B : vkabInCoord s.r1 :=
                      vkab_bv64_shift_ok hr1R (B := 16384) (by decide) hr1O
                    have hr2B : vkabInCoord s.r2 :=
                      vkab_bv64_shift_ok hr2R (B := 16384) (by decide) hr2O
                    obtain ⟨huu, hvv, hww, huv, hvw, hwu, hdet⟩ :=
                      vkab_check_surf_orth_of_bv hscHi huxB huyB huzB hvxB hvyB hvzB
                        hwxB hwyB hwzB huuE hvvE hwwE huvE hvwE hwuE hc
                    have hCsOk : VkabHoldPost
                        (((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
                         (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
                         (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
                         Q (1#64, ()) m) := fun h1 h2 h3 =>
                      hHold 1#64 (Or.inl rfl) ⟨fun _ =>
                        ⟨hid32, hkLe, hscLo, hscHi, hcxB, hcyB, hczB, huxB, huyB, huzB,
                         hvxB, hvyB, hvzB, hwxB, hwyB, hwzB, hr1B, hr2B,
                         huu, hvv, hww, huv, hvw, hwu, hdet, h1, h2, h3⟩,
                        fun _ => rfl⟩
                    have hKindVal : ∀ k : Nat, k < 2 ^ 64 →
                        (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 k ↔
                         s.kind = k) := fun k hk64 => by
                      constructor
                      · intro h; have := congrArg BitVec.toNat h
                        rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this; exact this
                      · intro h; apply BitVec.eq_of_toNat_eq
                        rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact h
                    have hr1Le : (BitVec.ofInt 64 s.r1).sle (0 : BitVec 64) = true ↔ s.r1 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, vkab_bv64_ofInt_toInt hr1R]; rfl
                    have hr2Le : (BitVec.ofInt 64 s.r2).sle (0 : BitVec 64) = true ↔ s.r2 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, vkab_bv64_ofInt_toInt hr2R]; rfl
                    have hr2Ge : (BitVec.ofInt 64 s.r1).sle (BitVec.ofInt 64 s.r2) = true ↔
                        s.r1 ≤ s.r2 := by
                      rw [BitVec.sle_iff_toInt_le, vkab_bv64_ofInt_toInt hr1R,
                        vkab_bv64_ofInt_toInt hr2R]
                    clear lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lr1 lr2
                      hcxO hcyO hczO huxO huyO huzO hvxO hvyO hvzO hwxO hwyO hwzO hr1O hr2O
                      huuE hvvE hwwE huvE hvwE hwuE hc hcxR hcyR hczR huxR huyR huzR
                      hvxR hvyR hvzR hwxR hwyR hwzR hr1R hr2R hcxB hcyB hczB huxB huyB huzB
                      hvxB hvyB hvzB hwxB hwyB hwzB hr1B hr2B huu hvv hww huv hvw hwu hdet
                      hid32 hk32 hsc64 hkLe hscLo hscHi hNe0 _lid hHold hkZ
                    apply wp_join_group (ts := [])
                      (P := fun () ml => m = ml ∧
                        ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1))
                    · rintro _J1 ⟨⟩ _ ⟨rfl, hCylSph⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_join_group (ts := [])
                            (P := fun () ml => m = ml ∧
                              (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2))
                          · rintro _J2 ⟨⟩ _ ⟨rfl, hCone⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i hkt
                                  have hTor : s.kind = vkabSurfTorus :=
                                    (hKindVal 4 (by decide)).mp hkt
                                  exact hF3 fun h => by
                                    have :=
                                      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                        hTor).1
                                    have := hr2Le.mp hc; omega
                              · ftactic =>
                                  rename_i hkt _
                                  have hTor : s.kind = vkabSurfTorus :=
                                    (hKindVal 4 (by decide)).mp hkt
                                  exact hF3 fun h => by
                                    have :=
                                      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                        hTor).2
                                    have := hr2Ge.mp hc; omega
                              · ftactic =>
                                  rename_i hkt h2f
                                  have hTor : s.kind = vkabSurfTorus :=
                                    (hKindVal 4 (by decide)).mp hkt
                                  have h2p : 0 < s.r2 := by
                                    have := mt hr2Le.mpr (by rw [h2f]; decide); omega
                                  have hlt : s.r2 < s.r1 := by
                                    have := mt hr2Ge.mpr (by rw [hc]; decide); omega
                                  exact hCsOk hCylSph hCone (fun _ => ⟨h2p, hlt⟩)
                              · ftactic =>
                                  have hNt : s.kind ≠ vkabSurfTorus :=
                                    fun h => hc ((hKindVal 4 (by decide)).mpr h)
                                  exact hCsOk hCylSph hCone (fun h => absurd h hNt)
                          · intro _J2 _hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i hkc
                                  have hCo : s.kind = vkabSurfCone :=
                                    (hKindVal 2 (by decide)).mp hkc
                                  exact hF3 fun h => by
                                    have :=
                                      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                        hCo).1
                                    have := hr1Le.mp hc; omega
                              · ftactic =>
                                  rename_i hkc _
                                  have hCo : s.kind = vkabSurfCone :=
                                    (hKindVal 2 (by decide)).mp hkc
                                  exact hF3 fun h => by
                                    have :=
                                      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                        hCo).2
                                    have := hr2Le.mp hc; omega
                              · ftactic =>
                                  rename_i hkc h1f
                                  have h1p : 0 < s.r1 := by
                                    have := mt hr1Le.mpr (by rw [h1f]; decide); omega
                                  have h2p : 0 < s.r2 := by
                                    have := mt hr2Le.mpr (by rw [hc]; decide); omega
                                  exact ⟨rfl, fun _ => ⟨h1p, h2p⟩⟩
                              · ftactic =>
                                  have hNc : s.kind ≠ vkabSurfCone :=
                                    fun h => hc ((hKindVal 2 (by decide)).mpr h)
                                  exact ⟨rfl, fun h => absurd h hNc⟩
                    · intro _J1 _hJ1
                      apply wp_join_group (ts := [])
                        (P := fun () ml => m = ml ∧
                          (s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere))
                      · rintro _Jcs ⟨⟩ _ ⟨rfl, hcs⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hF3 fun h => by
                                have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcs
                                have := hr1Le.mp hc; omega
                          · ftactic =>
                              have h1p : 0 < s.r1 := by
                                have := mt hr1Le.mpr (by rw [hc]; decide); omega
                              exact ⟨rfl, fun _ => h1p⟩
                      · intro _Jcs _hJcs
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact ⟨rfl, Or.inl ((hKindVal 1 (by decide)).mp hc)⟩
                          · ftactic =>
                              exact ⟨rfl, Or.inr ((hKindVal 3 (by decide)).mp hc)⟩
                          · ftactic =>
                              rename_i hne1
                              exact ⟨rfl, fun h => h.elim
                                (fun h1 => absurd ((hKindVal 1 (by decide)).mpr h1) hne1)
                                (fun h3 => absurd ((hKindVal 3 (by decide)).mpr h3) hc)⟩

/-! ## 4. Exact Implicit Sign & 128-Bit Gradient WP Proofs (`7`–`8`) -/

private theorem vkab_surf_eval_raw_bv_bounds {s : VkabSurfModel} {px py pz : Int}
    (hs : VkabSurfValid s) (hx : vkabInCoord px) (hy : vkabInCoord py) (hz : vkabInCoord pz) :
    let dx := px - s.cx; let dy := py - s.cy; let dz := pz - s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let lz := dx * s.wx + dy * s.wy + dz * s.wz
    let sc : Int := (s.frameScale : Int)
    let sr1 := sc * s.r1; let sr2 := sc * s.r2
    vkabInI64 lx ∧ vkabInI64 ly ∧ vkabInI64 lz ∧
    vkabInI64 ((lx * lx + ly * ly) - sr1 * sr1) ∧
    vkabInI64 ((lx * lx + ly * ly + lz * lz) - sr1 * sr1) ∧
    vkabInI64 (lx * lx + ly * ly) ∧ vkabInI64 (lz * lz) ∧
    vkabInI64 (s.r1 * s.r1) ∧ vkabInI64 (s.r2 * s.r2) ∧
    vkabInI64 (4 * (sr1 * sr1)) ∧
    vkabInI64 (lx * lx + ly * ly + lz * lz + sr1 * sr1 - sr2 * sr2) := by
  have hb := vkab_surf_local_bounds hs hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr1, hr2, _⟩ := hs
  unfold vkabInCoord vkabCoordBound vkabInI64 at *
  dsimp only [vkabSurfLocalCoords] at hb ⊢
  obtain ⟨_, _, _, hlx, hly, hlz, hrho2, hlz2, hsr1, hsr2⟩ := hb
  have h1 := vkab_surf_in_range_prod hsr1 hsr1
  have h2 := vkab_surf_in_range_prod hsr2 hsr2
  have h3 := vkab_surf_in_range_prod hr1 hr1
  have h4 := vkab_surf_in_range_prod hr2 hr2
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem vkab_bv64_sign_of_slt {v : Int} (hv : vkabInI64 v) :
    (if (BitVec.ofInt 64 v).slt (0 : BitVec 64) then (0 : BitVec 64) - 1
     else if (0 : BitVec 64).slt (BitVec.ofInt 64 v) then (1 : BitVec 64) else 0) =
    BitVec.ofInt 64 (vkabIntSign v) := by
  dsimp only [vkabIntSign]
  have hlt : (BitVec.ofInt 64 v).slt (0 : BitVec 64) = true ↔ v < 0 := by
    rw [BitVec.slt_iff_toInt_lt, vkab_bv64_ofInt_toInt hv]; rfl
  have hgt : (0 : BitVec 64).slt (BitVec.ofInt 64 v) = true ↔ 0 < v := by
    rw [BitVec.slt_iff_toInt_lt, vkab_bv64_ofInt_toInt hv]; rfl
  rcases h1 : (BitVec.ofInt 64 v).slt (0 : BitVec 64)
  · rcases h2 : (0 : BitVec 64).slt (BitVec.ofInt 64 v)
    · have h1' : ¬ v < 0 := fun h => by have := hlt.mpr h; rw [h1] at this; cases this
      have h2' : ¬ 0 < v := fun h => by have := hgt.mpr h; rw [h2] at this; cases this
      simp only [Bool.false_eq_true, h1', h2', ↓reduceIte]; rfl
    · have h1' : ¬ v < 0 := fun h => by have := hlt.mpr h; rw [h1] at this; cases this
      have h2' : 0 < v := hgt.mp h2
      simp only [Bool.false_eq_true, h1', h2', ↓reduceIte]; rfl
  · have h1' : v < 0 := hlt.mp h1
    simp only [h1', ↓reduceIte]; rfl


private theorem vkab_bv64_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v)
  rw [vkab_bv64_ofInt_sub, Int.zero_sub]

private theorem vkab_bv64_local_dot (px py pz : BitVec 64) (cx cy cz ax ay az : Int) :
    (px - BitVec.ofInt 64 cx) * BitVec.ofInt 64 ax +
    (py - BitVec.ofInt 64 cy) * BitVec.ofInt 64 ay +
    (pz - BitVec.ofInt 64 cz) * BitVec.ofInt 64 az =
    BitVec.ofInt 64 ((px.toInt - cx) * ax + (py.toInt - cy) * ay + (pz.toInt - cz) * az) := by
  conv =>
    lhs
    rw [← BitVec.ofInt_toInt (x := px), ← BitVec.ofInt_toInt (x := py),
        ← BitVec.ofInt_toInt (x := pz)]
  simp only [vkab_bv64_ofInt_sub, vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add]

private theorem vkab_sign_if_group_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {Js : Cont [i64]} {vBv : BitVec 64} {vInt sgnRaw : Int}
    (hvEq : vBv = BitVec.ofInt 64 vInt) (hvR : vkabInI64 vInt)
    (hSgn : sgnRaw = vkabIntSign vInt)
    (hJs : ∀ sg : BitVec 64, sg = BitVec.ofInt 64 sgnRaw → Js (sg, ()) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _Js' => Blocks.cons (fun p => Expr.jump Js (Arg.var p.fst, ())) Blocks.nil)
        (fun Js' =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var vBv, Arg.imm 0, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.imm 0, Arg.imm 1, ()) } fun p =>
              Expr.jump Js'.fst (Arg.var p.fst, ()))
            (Expr.group (sig := [[i64]])
              (fun _Js2 => Blocks.cons (fun p => Expr.jump Js'.fst (Arg.var p.fst, ())) Blocks.nil)
              (fun Js2 =>
                Expr.let_ { sig := [i64, i64],
                            code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                            args := (Arg.var vBv, Arg.imm 0, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.jump Js2.fst (Arg.imm 1, ()))
                  (Expr.jump Js2.fst (Arg.imm 0, ())))))) m := by
  subst hvEq
  have hS := vkab_bv64_sign_of_slt hvR
  apply wp_join_group (ts := [i64])
    (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
  · rintro _Jp ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    exact hJs _ rfl
  · intro _Jp _hJp
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [hc] at hS; simp only [↓reduceIte] at hS
          exact ⟨rfl, by rw [hSgn, ← hS]⟩
      · ftactic =>
          have h1f := hc
          apply wp_join_group (ts := [i64])
            (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
          · rintro _Jp2 ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            sym => fsteps_nogrp; exact ⟨rfl, rfl⟩
          · intro _Jp2 _hJp2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [h1f, hc] at hS; simp only [Bool.false_eq_true, ↓reduceIte] at hS
                  exact ⟨rfl, by rw [hSgn, ← hS]⟩
              · ftactic =>
                  rw [h1f, hc] at hS; simp only [Bool.false_eq_true, ↓reduceIte] at hS
                  exact ⟨rfl, by rw [hSgn, ← hS]⟩

/-- 7. `brep_vkab_eval_surf_sign`: exact zero-`sqrt` implicit sign `{-1,0,+1}` across 5 surfaces. -/
public theorem vkab_eval_surf_sign_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkab_check_surf" vkabCheckSurfSpec)
    (hCmp : Γ.Has "brep_vkab_cmp_mul128" vkabCmpMul128Spec) :
    ∀ xs m Q X, vkabEvalSurfSignSpec xs m Q X →
      Func.wp Γ brep_vkab_eval_surf_sign.body xs m Q X := by
  dsimp [brep_vkab_eval_surf_sign, vkabEvalSurfSignSpec]
  rintro ⟨sPtr, px, py, pz, inw, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hNe0, s, hS, hQ⟩)
  · unfold Func.wp brep_vkab_eval_surf_sign_body
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hChk
        dsimp only [vals, Arg.val, vkabCheckSurfSpec]
        exact Or.inl ⟨rfl, by sym => fsteps_nogrp⟩
  · have hHold : VkabHoldPost (∀ r : BitVec 64,
        let ok := inw.toNat ≤ 1 ∧ VkabSurfValid s ∧
          vkabInCoord px.toInt ∧ vkabInCoord py.toInt ∧ vkabInCoord pz.toInt
        (ok → r = BitVec.ofInt 64 (vkabSurfEvalSign s px.toInt py.toInt pz.toInt inw.toNat)) →
        (¬ ok → r = BitVec.ofInt 64 vkabEvalErr) → Q (r, ()) m) := hQ
    clear hQ
    have hErr : VkabHoldPost (¬ (inw.toNat ≤ 1 ∧ VkabSurfValid s ∧
        vkabInCoord px.toInt ∧ vkabInCoord py.toInt ∧ vkabInCoord pz.toInt) →
        Q (2#64, ()) m) := fun hN => hHold 2#64 (fun h => absurd h hN) (fun _ => rfl)
    have hPxR : vkabInI64 px.toInt := ⟨px.le_toInt, px.toInt_lt⟩
    have hPyR : vkabInI64 py.toInt := ⟨py.le_toInt, py.toInt_lt⟩
    have hPzR : vkabInI64 pz.toInt := ⟨pz.le_toInt, pz.toInt_lt⟩
    have hS0 := hS
    rcases hS with ⟨⟨_, hk32, hsc64, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkab_bv32_zext64_toNat s.kind hk32
    unfold Func.wp brep_vkab_eval_surf_sign_body
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; exact hErr fun h => by omega
      · ftactic =>
          have hInwLe : inw.toNat ≤ 1 := by
            have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
          apply wp_call_of_spec; apply hChk
          dsimp only [vals, Arg.val, vkabCheckSurfSpec]
          refine Or.inr ⟨hNe0, s, hS0, fun rc hrc hIff => ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact hErr fun h => hc (hIff.mpr h.2.1)
            · ftactic =>
                rw [← BitVec.ofInt_toInt (x := px)] at hc
                exact hErr fun h =>
                  vkab_bv64_shift_fail hPxR (B := 16384) (by decide) hc h.2.2.1
            · ftactic =>
                rw [← BitVec.ofInt_toInt (x := py)] at hc
                exact hErr fun h =>
                  vkab_bv64_shift_fail hPyR (B := 16384) (by decide) hc h.2.2.2.1
            · ftactic =>
                rw [← BitVec.ofInt_toInt (x := pz)] at hc
                exact hErr fun h =>
                  vkab_bv64_shift_fail hPzR (B := 16384) (by decide) hc h.2.2.2.2
            · ftactic =>
                rename_i hRc1 hPxO hPyO
                have hPzO := hc
                have hVal : VkabSurfValid s := hIff.mp hRc1
                clear hrc hIff hS0 hRc1
                rw [← BitVec.ofInt_toInt (x := px)] at hPxO
                rw [← BitVec.ofInt_toInt (x := py)] at hPyO
                rw [← BitVec.ofInt_toInt (x := pz)] at hPzO
                have hPxB : vkabInCoord px.toInt :=
                  vkab_bv64_shift_ok hPxR (B := 16384) (by decide) hPxO
                have hPyB : vkabInCoord py.toInt :=
                  vkab_bv64_shift_ok hPyR (B := 16384) (by decide) hPyO
                have hPzB : vkabInCoord pz.toInt :=
                  vkab_bv64_shift_ok hPzR (B := 16384) (by decide) hPzO
                obtain ⟨hlxR, hlyR, hlzR, hcylR, hsphR, hrhoR, hlz2R, hr12R, hr22R,
                  h4srR, hqR⟩ := vkab_surf_eval_raw_bv_bounds hVal hPxB hPyB hPzB
                have hFin : VkabHoldPost (∀ r : BitVec 64,
                    r = BitVec.ofInt 64
                      (vkabSurfEvalSign s px.toInt py.toInt pz.toInt inw.toNat) →
                    Q (r, ()) m) := fun r hr =>
                  hHold r (fun _ => hr) (fun hN => absurd ⟨hInwLe, hVal, hPxB, hPyB, hPzB⟩ hN)
                have hKindEq : ∀ k : Nat, k < 2 ^ 64 →
                    (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 k ↔
                     s.kind = k) := fun k hk64 => by
                  constructor
                  · intro h; have := congrArg BitVec.toNat h
                    rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this; exact this
                  · intro h; apply BitVec.eq_of_toNat_eq
                    rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact h
                have hscEq : BitVec.ofNat 64 s.frameScale =
                    BitVec.ofInt 64 (s.frameScale : Int) := rfl
                have hLx := vkab_bv64_local_dot px py pz s.cx s.cy s.cz s.ux s.uy s.uz
                have hLy := vkab_bv64_local_dot px py pz s.cx s.cy s.cz s.vx s.vy s.vz
                have hLz := vkab_bv64_local_dot px py pz s.cx s.cy s.cz s.wx s.wy s.wz
                clear hErr hHold hPxO hPyO hPzO hPxR hPyR hPzR hPxB hPyB hPzB
                  hVal hNe0 hk32 hsc64 _lid hInwLe hkZ
                sym =>
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lcx
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lcy
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lcz
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lux
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 luy
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 luz
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lvx
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lvy
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lvz
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lwx
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lwy
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lwz
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lsc
                  fsteps_nogrp; ftactic => apply vkab_wp_load32 lk
                  fsteps_nogrp
                  ftactic =>
                    let sgnRaw := vkabIntSign (vkabSurfEvalRaw s px.toInt py.toInt pz.toInt)
                    apply wp_join_group (ts := [i64])
                      (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
                    · rintro _Js ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hnz : inw.toNat ≠ 0 := fun h0 =>
                              hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
                            dsimp only [vkabSurfEvalSign, sgnRaw]
                            simp only [hnz, ↓reduceIte, vkab_bv64_neg_ofInt]
                        · ftactic =>
                            have hz : inw.toNat = 0 := congrArg BitVec.toNat hc
                            dsimp only [vkabSurfEvalSign, sgnRaw]
                            simp only [hz, ↓reduceIte]
                    · intro _Js hJs
                      clear lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lsc lk hFin
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hk0 : s.kind = vkabSurfPlane := (hKindEq 0 (by decide)).mp hc
                            exact vkab_sign_if_group_wp hLz hlzR
                              (by dsimp only [sgnRaw, vkabSurfEvalRaw, vkabSurfLocalCoords]
                                  simp only [hk0, ↓reduceIte])
                              (fun sg hsg => hJs (sg, ()) m ⟨rfl, hsg⟩)
                        · ftactic =>
                            have hN0 : s.kind ≠ vkabSurfPlane :=
                              fun h => hc ((hKindEq 0 (by decide)).mpr h)
                            apply wp_join_group (ts := [i64])
                              (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
                            · rintro _J1 ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                              sym => fsteps_nogrp; exact ⟨rfl, rfl⟩
                            · intro _J1 hJ1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hk1 : s.kind = vkabSurfCylinder :=
                                      (hKindEq 1 (by decide)).mp hc
                                    sym =>
                                      fsteps_nogrp; ftactic => apply vkab_wp_load64 lr1
                                      fsteps_nogrp
                                      ftactic =>
                                        let lx := (px.toInt - s.cx) * s.ux +
                                          (py.toInt - s.cy) * s.uy + (pz.toInt - s.cz) * s.uz
                                        let ly := (px.toInt - s.cx) * s.vx +
                                          (py.toInt - s.cy) * s.vy + (pz.toInt - s.cz) * s.vz
                                        let sr1 := (s.frameScale : Int) * s.r1
                                        have hVE :
                                            ((px - BitVec.ofInt 64 s.cx) * BitVec.ofInt 64 s.ux +
                                             (py - BitVec.ofInt 64 s.cy) * BitVec.ofInt 64 s.uy +
                                             (pz - BitVec.ofInt 64 s.cz) * BitVec.ofInt 64 s.uz) *
                                            ((px - BitVec.ofInt 64 s.cx) * BitVec.ofInt 64 s.ux +
                                             (py - BitVec.ofInt 64 s.cy) * BitVec.ofInt 64 s.uy +
                                             (pz - BitVec.ofInt 64 s.cz) * BitVec.ofInt 64 s.uz) +
                                            ((px - BitVec.ofInt 64 s.cx) * BitVec.ofInt 64 s.vx +
                                             (py - BitVec.ofInt 64 s.cy) * BitVec.ofInt 64 s.vy +
                                             (pz - BitVec.ofInt 64 s.cz) * BitVec.ofInt 64 s.vz) *
                                            ((px - BitVec.ofInt 64 s.cx) * BitVec.ofInt 64 s.vx +
                                             (py - BitVec.ofInt 64 s.cy) * BitVec.ofInt 64 s.vy +
                                             (pz - BitVec.ofInt 64 s.cz) * BitVec.ofInt 64 s.vz) -
                                            BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 s.r1 *
                                            (BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 s.r1) =
                                            BitVec.ofInt 64 ((lx * lx + ly * ly) - sr1 * sr1) := by
                                          dsimp only [lx, ly, sr1]; rw [hLx, hLy, hscEq]
                                          simp only [vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add,
                                            vkab_bv64_ofInt_sub]
                                        exact vkab_sign_if_group_wp hVE hcylR
                                          (by dsimp only [sgnRaw, vkabSurfEvalRaw,
                                                vkabSurfLocalCoords, lx, ly, sr1]
                                              simp only [hk1, show vkabSurfCylinder ≠
                                                vkabSurfPlane by decide, ↓reduceIte])
                                          (fun sg hsg => hJ1 (sg, ()) m ⟨rfl, hsg⟩)
                                · ftactic =>
                                    have hN1 : s.kind ≠ vkabSurfCylinder :=
                                      fun h => hc ((hKindEq 1 (by decide)).mpr h)
                                    apply wp_join_group (ts := [i64])
                                      (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
                                    · rintro _J2 ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                      sym => fsteps_nogrp; exact ⟨rfl, rfl⟩
                                    · intro _J2 hJ2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hk2 : s.kind = vkabSurfCone :=
                                              (hKindEq 2 (by decide)).mp hc
                                            sym =>
                                              fsteps_nogrp; ftactic => apply vkab_wp_load64 lr1
                                              fsteps_nogrp; ftactic => apply vkab_wp_load64 lr1
                                              fsteps_nogrp; ftactic => apply vkab_wp_load64 lr2
                                              fsteps_nogrp; ftactic => apply vkab_wp_load64 lr2
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hCmp
                                                dsimp only [vals, Arg.val, vkabCmpMul128Spec]
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    rw [hLx, hLy, hLz]
                                                    simp only [vkab_bv64_ofInt_mul,
                                                      vkab_bv64_ofInt_add]
                                                    rw [vkab_bv64_ofInt_toInt hr22R,
                                                      vkab_bv64_ofInt_toInt hrhoR,
                                                      vkab_bv64_ofInt_toInt hr12R,
                                                      vkab_bv64_ofInt_toInt hlz2R]
                                                    dsimp only [sgnRaw, vkabCmpMul128,
                                                      vkabSurfEvalRaw, vkabSurfLocalCoords]
                                                    simp only [hk2,
                                                      show vkabSurfCone ≠ vkabSurfPlane by decide,
                                                      show vkabSurfCone ≠ vkabSurfCylinder by
                                                        decide, ↓reduceIte]
                                                    exact ⟨trivial, trivial⟩
                                        · ftactic =>
                                            have hN2 : s.kind ≠ vkabSurfCone :=
                                              fun h => hc ((hKindEq 2 (by decide)).mpr h)
                                            apply wp_join_group (ts := [i64])
                                              (P := fun (sg, ()) ml =>
                                                m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
                                            · rintro _J3 ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                              sym => fsteps_nogrp; exact ⟨rfl, rfl⟩
                                            · intro _J3 hJ3
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hk3 : s.kind = vkabSurfSphere :=
                                                      (hKindEq 3 (by decide)).mp hc
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic => apply vkab_wp_load64 lr1
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        let lx := (px.toInt - s.cx) * s.ux +
                                                          (py.toInt - s.cy) * s.uy +
                                                          (pz.toInt - s.cz) * s.uz
                                                        let ly := (px.toInt - s.cx) * s.vx +
                                                          (py.toInt - s.cy) * s.vy +
                                                          (pz.toInt - s.cz) * s.vz
                                                        let lz := (px.toInt - s.cx) * s.wx +
                                                          (py.toInt - s.cy) * s.wy +
                                                          (pz.toInt - s.cz) * s.wz
                                                        let sr1 := (s.frameScale : Int) * s.r1
                                                        have hVE :
                                                            ((px - BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.ux +
                                                              (py - BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.uy +
                                                              (pz - BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.uz) *
                                                            ((px - BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.ux +
                                                              (py - BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.uy +
                                                              (pz - BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.uz) +
                                                            ((px - BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.vx +
                                                              (py - BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.vy +
                                                              (pz - BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.vz) *
                                                            ((px - BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.vx +
                                                              (py - BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.vy +
                                                              (pz - BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.vz) +
                                                            ((px - BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.wx +
                                                              (py - BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.wy +
                                                              (pz - BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.wz) *
                                                            ((px - BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.wx +
                                                              (py - BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.wy +
                                                              (pz - BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.wz) -
                                                            BitVec.ofNat 64 s.frameScale *
                                                              BitVec.ofInt 64 s.r1 *
                                                            (BitVec.ofNat 64 s.frameScale *
                                                              BitVec.ofInt 64 s.r1) =
                                                            BitVec.ofInt 64
                                                              ((lx * lx + ly * ly + lz * lz) -
                                                                sr1 * sr1) := by
                                                          dsimp only [lx, ly, lz, sr1]
                                                          rw [hLx, hLy, hLz, hscEq]
                                                          simp only [vkab_bv64_ofInt_mul,
                                                            vkab_bv64_ofInt_add,
                                                            vkab_bv64_ofInt_sub]
                                                        exact vkab_sign_if_group_wp hVE hsphR
                                                          (by dsimp only [sgnRaw, vkabSurfEvalRaw,
                                                                vkabSurfLocalCoords, lx, ly, lz,
                                                                sr1]
                                                              simp only [hk3,
                                                                show vkabSurfSphere ≠
                                                                  vkabSurfPlane by decide,
                                                                show vkabSurfSphere ≠
                                                                  vkabSurfCylinder by decide,
                                                                show vkabSurfSphere ≠
                                                                  vkabSurfCone by decide,
                                                                ↓reduceIte])
                                                          (fun sg hsg =>
                                                            hJ3 (sg, ()) m ⟨rfl, hsg⟩)
                                                · ftactic =>
                                                    have hN3 : s.kind ≠ vkabSurfSphere :=
                                                      fun h => hc ((hKindEq 3 (by decide)).mpr h)
                                                    have h4Eq : (4 : BitVec 64) =
                                                        BitVec.ofInt 64 4 := rfl
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic => apply vkab_wp_load64 lr1
                                                      fsteps_nogrp
                                                      ftactic => apply vkab_wp_load64 lr2
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        apply wp_call_of_spec; apply hCmp
                                                        dsimp only [vals, Arg.val,
                                                          vkabCmpMul128Spec]
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            rw [hLx, hLy, hLz, hscEq, h4Eq]
                                                            simp only [vkab_bv64_ofInt_mul,
                                                              vkab_bv64_ofInt_add,
                                                              vkab_bv64_ofInt_sub]
                                                            rw [vkab_bv64_ofInt_toInt hqR,
                                                              vkab_bv64_ofInt_toInt h4srR,
                                                              vkab_bv64_ofInt_toInt hrhoR]
                                                            dsimp only [sgnRaw, vkabCmpMul128,
                                                              vkabSurfEvalRaw, vkabSurfLocalCoords]
                                                            simp only [hN0, hN1, hN2, hN3,
                                                              ↓reduceIte]
                                                            exact ⟨trivial, trivial⟩

#assert_std3 vkab_umul64_hi_wp
#assert_std3 vkab_mul128_hi_wp
#assert_std3 vkab_mul_u64_i64_hi_wp
#assert_std3 vkab_cmp_mul128_wp
#assert_std3 vkab_i128_add_mul64_wp
#assert_std3 vkab_check_surf_wp
#assert_std3 vkab_eval_surf_sign_wp

end LeanQbe.T.Examples.BRep.Proofs
