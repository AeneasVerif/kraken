/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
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
# FrameCalc V2.10 Core Exact 128-Bit, `isqrt64`, & Angle WP Proofs (`1`–`8`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for Fns `1`–`8` plus reusable
separation-logic & BitVec kit:
1. `vkce_umul64_hi_wp`
2. `vkce_mul128_hi_wp`
3. `vkce_cmp_mul128_wp`
4. `vkce_add_i128_wp`
5. `vkce_sub_i128_wp`
6. `vkce_isqrt64_wp`
7. `vkce_floor_div_wp`
8. `vkce_cmp_angle_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Tier-1 Load/Store, BitVec, & Separation-Logic Kit (`vkce*`) -/

/-- Opaque postcondition holder preventing `fsteps_nogrp` from eagerly applying `Q`. -/
public structure VkceHold (P : Prop) : Prop where
  val : P

public theorem vkce_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkce_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkce_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkce_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkce_wp_while_nat {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {init : Tup (Arg Val) ts}
    (I : Tup Val ts → Mem 64 → Prop) (V : Tup Val ts → Mem 64 → Nat)
    (hInit : I (vals init) m)
    (hStep : ∀ (J : Cont ts) (xs : Tup Val ts) (ml : Mem 64), I xs ml →
      (∀ ys ml', I ys ml' ∧ V ys ml' < V xs ml → J ys ml') →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) ml) :
    wp Γ Q X (Expr.group (sig := [ts]) bodies (fun Js => Expr.jump Js.1 init)) m :=
  LeanQbe.T.FC.Ext.wp_loop_inv I V
    (fun _ hJ => hJ (vals init) m hInit)
    (fun J xs ml hi ih => hStep J xs ml hi fun ys ml' ⟨hi', hlt⟩ => ih ys ml' hlt hi')

public theorem vkce_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem vkce_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkce_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkce_bv64_mul_off (base i : BitVec 64) (stride : Nat) :
    base + i * BitVec.ofNat 64 stride = base + BitVec.ofNat 64 (stride * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

public theorem vkce_bv64_ofInt_toInt {v : Int} (hv : vkceInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkce_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkce_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkce_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem vkce_bv64_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v)
  rw [vkce_bv64_ofInt_sub, Int.zero_sub]

public theorem vkce_bv64_ofInt_eq_iff {a b : Int} (ha : vkceInI64 a) (hb : vkceInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [vkce_bv64_ofInt_toInt ha, vkce_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem vkce_bv64_slt_iff {a b : Int} (ha : vkceInI64 a) (hb : vkceInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt, decide_eq_true_eq, vkce_bv64_ofInt_toInt ha, vkce_bv64_ofInt_toInt hb]

public theorem vkce_bv64_shift_le_iff {v : Int} (hv : vkceInI64 v) {B : Nat}
    (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkce_bv64_ofInt_toInt hv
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

public theorem vkce_bv64_shift_ok {v : Int} (hv : vkceInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [vkce_bv64_ofNat_toNat (by omega), vkce_bv64_ofNat_toNat (by omega)] at h
  exact (vkce_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem vkce_bv64_shift_fail {v : Int} (hv : vkceInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [vkce_bv64_ofNat_toNat (by omega), vkce_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((vkce_bv64_shift_le_iff hv hB).mpr hb) h

public theorem vkce_word64Slots_append (base : BitVec 64) (a b : Nat) :
    VkceWord64Slots base (a + b) =
      (VkceWord64Slots base a ⋆
       VkceWord64Slots (base + BitVec.ofNat 64 (8 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkceWord64Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkceWord64Slots]
    rw [ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * k) =
        base + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkce_word64Slots_one_store {p : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkceWord64Slots p 1 ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p v ⋆ R) (storeMem m i64 p v) := by
  simp only [VkceWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hR⟩ :=
    sep_iff.mp (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m)
  exact store_cell64 v (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩)

public theorem vkce_word64Slots_of_cell64 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkceWord64Slots p 1 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hC, hR⟩ := sep_iff.mp hm
  have h1 : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨v, hC⟩, hR⟩
  simp only [VkceWord64Slots]; fperm h1

/-! ## 2. Exact 128-Bit Arithmetic, `isqrt64`, Floor Div, & Angle WP Proofs (`1`–`9`) -/

/-- 1. `brep_vkce_umul64_hi`: exact unsigned 64×64 high word. -/
public theorem vkce_umul64_hi_wp (Γ : Env) :
    ∀ xs m Q X, vkceUmul64HiSpec xs m Q X → Func.wp Γ brep_vkce_umul64_hi.body xs m Q X := by
  dsimp [brep_vkce_umul64_hi, vkceUmul64HiSpec]
  rintro ⟨ua, ub, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkce_umul64_hi_body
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
      have ha0 := hmask ua; have ha1 := hshr ua
      have hb0 := hmask ub; have hb1 := hshr ub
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
      have ⟨hEq, hSumLt⟩ := vkce_umul64_hi_exact ua.toNat ub.toNat ua.isLt ub.isLt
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
          BitVec.ofNat 64 (vkceUmul64Hi ua.toNat ub.toNat) := by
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
        rw [Nat.mod_eq_of_lt (by omega :
              (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 +
              (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) % 2 ^ 32 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega :
              (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 +
              (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) % 2 ^ 32 +
              (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 64),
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

#assert_std3 vkce_umul64_hi_wp

/-- 2. `brep_vkce_mul128_hi`: exact signed 64×64 high word. -/
public theorem vkce_mul128_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkce_umul64_hi" vkceUmul64HiSpec) :
    ∀ xs m Q X, vkceMul128HiSpec xs m Q X → Func.wp Γ brep_vkce_mul128_hi.body xs m Q X := by
  dsimp [brep_vkce_mul128_hi, vkceMul128HiSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  have hEx := (vkce_mul128_hi_exact a b).1
  have h0eq : (0#64 : BitVec 64) = (0 : BitVec 64) := rfl
  unfold Func.wp brep_vkce_mul128_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, vkceUmul64HiSpec]
      let uhi := BitVec.ofNat 64 (vkceUmul64Hi a.toNat b.toNat)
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

#assert_std3 vkce_mul128_hi_wp

/-- 3. `brep_vkce_cmp_mul128`: exact 128-bit sign of `a * b - c * d`. -/
public theorem vkce_cmp_mul128_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkce_mul128_hi" vkceMul128HiSpec) :
    ∀ xs m Q X, vkceCmpMul128Spec xs m Q X → Func.wp Γ brep_vkce_cmp_mul128.body xs m Q X := by
  dsimp [brep_vkce_cmp_mul128, vkceCmpMul128Spec]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X hQ
  have hEx := vkce_cmp_mul128_exact a b c d
  unfold Func.wp brep_vkce_cmp_mul128_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulHi
      dsimp only [vals, Arg.val, vkceMul128HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMulHi
          dsimp only [vals, Arg.val, vkceMul128HiSpec]
          sym =>
            fsteps_nogrp
            · ftactic => rw [← hEx] at hQ; simp only [hc, ↓reduceIte] at hQ; exact hQ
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
                simp only [h1f, h2f, hnl, hgt, Bool.false_eq_true, ↓reduceIte] at hQ
                exact hQ
            · ftactic =>
                rename_i h1f h2f h3f
                have hnl : ¬ (a * b < c * d) := fun h =>
                  h3f (by rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                have hng : ¬ (c * d < a * b) := fun h =>
                  hc (by rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                rw [← hEx] at hQ
                simp only [h1f, h2f, hnl, hng, Bool.false_eq_true, ↓reduceIte] at hQ
                exact hQ

#assert_std3 vkce_cmp_mul128_wp

/-- 4. `brep_vkce_add_i128`: exact 128-bit in-place addition. -/
public theorem vkce_add_i128_wp (Γ : Env) :
    ∀ xs m Q X, vkceAddI128Spec xs m Q X → Func.wp Γ brep_vkce_add_i128.body xs m Q X := by
  dsimp [brep_vkce_add_i128, vkceAddI128Spec]
  rintro ⟨pAcc, lo, hi, ⟨⟩⟩ m Q X ⟨cur, R, hSum, hMem, hQ⟩
  obtain ⟨m1, m2, hu, hdj, ⟨hCurLo, hCurHi, hCells⟩, hR⟩ := sep_iff.mp hMem
  have hM : (cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
      (cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi) ⋆ R)) m := by
    have h0 : ((cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
        cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, hCells, hR⟩
    fperm h0
  have hLdLo : loadVal m i64 pAcc = some (BitVec.ofNat 64 cur.lo) := loadVal_cell64 hM
  have hEx := vkce_add_i128_exact cur lo hi hCurLo hCurHi hSum
  have hTargetRng := vkce_i128_ofInt_range hSum
  unfold Func.wp brep_vkce_add_i128_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (carry, ()) ml => ml = m ∧
          carry = BitVec.ofInt 64 (if (BitVec.ofNat 64 cur.lo + lo).toNat < lo.toNat then 1 else 0))
      · rintro _J ⟨carry, ⟨⟩⟩ ml ⟨rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i mFin hmFin
            rw [hEx.2, hEx.1] at hmFin
            let tgt := vkabI128OfInt
              (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))
            have hPair : ((cell64 pAcc (BitVec.ofNat 64 tgt.lo) ⋆
                cell64 (pAcc + 8#64) (BitVec.ofInt 64 tgt.hi)) ⋆ R) mFin := by fperm hmFin
            obtain ⟨ma, mb, hua, hdja, hC, hR'⟩ := sep_iff.mp hPair
            exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hTargetRng.1, hTargetRng.2, hC⟩, hR'⟩
      · intro _J _hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : (BitVec.ofNat 64 cur.lo + lo).toNat < lo.toNat := by
                rw [BitVec.toNat_add, vkce_bv64_ofNat_toNat hCurLo]; exact hc
              exact ⟨rfl, by rw [ite_eq_left hlt]; rfl⟩
          · ftactic =>
              have hnlt : ¬ (BitVec.ofNat 64 cur.lo + lo).toNat < lo.toNat := by
                rw [BitVec.toNat_add, vkce_bv64_ofNat_toNat hCurLo]; exact hc
              exact ⟨rfl, by rw [ite_eq_right hnlt]; rfl⟩

#assert_std3 vkce_add_i128_wp

/-- 5. `brep_vkce_sub_i128`: exact 128-bit in-place subtraction. -/
public theorem vkce_sub_i128_wp (Γ : Env) :
    ∀ xs m Q X, vkceSubI128Spec xs m Q X → Func.wp Γ brep_vkce_sub_i128.body xs m Q X := by
  dsimp [brep_vkce_sub_i128, vkceSubI128Spec]
  rintro ⟨pAcc, lo, hi, ⟨⟩⟩ m Q X ⟨cur, R, hDiff, hMem, hQ⟩
  obtain ⟨m1, m2, hu, hdj, ⟨hCurLo, hCurHi, hCells⟩, hR⟩ := sep_iff.mp hMem
  have hM : (cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
      (cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi) ⋆ R)) m := by
    have h0 : ((cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
        cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, hCells, hR⟩
    fperm h0
  have hLdLo : loadVal m i64 pAcc = some (BitVec.ofNat 64 cur.lo) := loadVal_cell64 hM
  have hEx := vkce_sub_i128_exact cur lo hi hCurLo hCurHi hDiff
  have hTargetRng := vkce_i128_ofInt_range hDiff
  unfold Func.wp brep_vkce_sub_i128_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (brw, ()) ml => ml = m ∧
          brw = BitVec.ofInt 64 (if (BitVec.ofNat 64 cur.lo).toNat < lo.toNat then 1 else 0))
      · rintro _J ⟨brw, ⟨⟩⟩ ml ⟨rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i mFin hmFin
            rw [hEx.1, hEx.2] at hmFin
            let tgt := vkabI128OfInt
              (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))
            have hPair : ((cell64 pAcc (BitVec.ofNat 64 tgt.lo) ⋆
                cell64 (pAcc + 8#64) (BitVec.ofInt 64 tgt.hi)) ⋆ R) mFin := by fperm hmFin
            obtain ⟨ma, mb, hua, hdja, hC, hR'⟩ := sep_iff.mp hPair
            exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hTargetRng.1, hTargetRng.2, hC⟩, hR'⟩
      · intro _J _hJ
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by simp [hc]⟩
          · ftactic => exact ⟨rfl, by simp [hc]⟩

#assert_std3 vkce_sub_i128_wp

/-- 6. `brep_vkce_isqrt64`: exact constant-time 32-step floor integer square root. -/
public theorem vkce_isqrt64_wp (Γ : Env) :
    ∀ xs m Q X, vkceIsqrt64Spec xs m Q X → Func.wp Γ brep_vkce_isqrt64.body xs m Q X := by
  dsimp [brep_vkce_isqrt64, vkceIsqrt64Spec]
  rintro ⟨n, ⟨⟩⟩ m Q X hQ
  generalize hTgt : vkceIsqrt64 n.toNat = tgt at hQ
  have hInitLoop : vkceIsqrt64Loop 32 0 n.toNat 4611686018427387904 = tgt := by
    rw [← hTgt]; rfl
  have hPow31 : (4 : Nat) ^ 31 = 4611686018427387904 := by decide
  unfold Func.wp brep_vkce_isqrt64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply vkce_wp_while_nat (ts := [i64, i64, i64, i64])
        (I := fun (res, rem, bit, k, ()) ml =>
          ml = m ∧ k.toNat ≤ 32 ∧
          bit.toNat = (if k.toNat < 32 then 4 ^ (31 - k.toNat) else 0) ∧
          res.toNat + bit.toNat < 2 ^ 64 ∧
          vkceIsqrt64Loop (32 - k.toNat) res.toNat rem.toNat bit.toNat = tgt)
        (V := fun (_, _, _, k, ()) _ => 32 - k.toNat)
      · exact ⟨rfl, by decide, by simp [hPow31], by decide, hInitLoop⟩
      · rintro _J ⟨res, rem, bit, k, ⟨⟩⟩ ml ⟨hml, hkLe, hBit, hAddLt, hLoop⟩ _ih
        have h32 : (32 : BitVec 64).toNat = 32 := rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < 32 := by rw [h32] at hc; exact hc
              have hSteps : 32 - k.toNat = (32 - (k.toNat + 1)) + 1 := by omega
              rw [hSteps] at hLoop
              dsimp only [vkceIsqrt64Loop, vkceIsqrt64Step] at hLoop
              have hT : (res + bit).toNat = res.toNat + bit.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hAddLt]
              have hShr1 : (res >>> (1 : Nat)).toNat = res.toNat / 2 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hShr2 : (bit >>> (2 : Nat)).toNat = bit.toNat / 4 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                vkce_bv64_add1_toNat (by omega)
              have hBit' : (bit >>> (2 : Nat)).toNat =
                  if (k + (1 : BitVec 64)).toNat < 32 then 4 ^ (31 - (k + (1 : BitVec 64)).toNat)
                  else 0 := by
                rw [hShr2, hk1, hBit, ite_eq_left hkLt]
                by_cases hk31 : k.toNat + 1 < 32
                · rw [ite_eq_left hk31]
                  have hExp : 31 - k.toNat = (31 - (k.toNat + 1)) + 1 := by omega
                  rw [hExp, Nat.pow_succ]
                  exact Nat.mul_div_left _ (by decide : 0 < 4)
                · rw [ite_eq_right hk31]
                  have hk31' : 31 - k.toNat = 0 := by omega
                  rw [hk31']
              apply wp_join_group (ts := [i64, i64])
                (P := fun (res', rem', ()) ml2 => ml2 = ml ∧
                  rem'.toNat = (if res.toNat + bit.toNat ≤ rem.toNat
                    then rem.toNat - (res.toNat + bit.toNat) else rem.toNat) ∧
                  res'.toNat = (if res.toNat + bit.toNat ≤ rem.toNat
                    then res.toNat / 2 + bit.toNat else res.toNat / 2))
              · rintro _J2 ⟨res', rem', ⟨⟩⟩ ml2 ⟨rfl, hRem', hRes'⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨⟨hml, by omega, hBit', ?_, ?_⟩, by omega⟩
                    · have hBitLe : bit.toNat ≤ 2 ^ 62 := by
                        rw [hBit, ite_eq_left hkLt]
                        have hPow : 4 ^ (31 - k.toNat) ≤ 4 ^ 31 :=
                          Nat.pow_le_pow_right (by decide) (by omega)
                        omega
                      have hResLt : res.toNat < 2 ^ 64 := res.isLt
                      rw [hShr2, hRes']
                      split <;> omega
                    · rw [hk1, hRes', hRem', hShr2]
                      split at hLoop <;> rename_i hCond
                      · simp only [hCond, ↓reduceIte]; exact hLoop
                      · simp only [hCond, ↓reduceIte]; exact hLoop
              · intro _J2 _hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hGe : res.toNat + bit.toNat ≤ rem.toNat := by
                        rw [Nat.mod_eq_of_lt hAddLt] at hc; exact hc
                      refine ⟨rfl, ?_, ?_⟩
                      · rw [ite_eq_left hGe,
                          BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hT]; exact hGe), hT]
                      · rw [ite_eq_left hGe, BitVec.toNat_add, hShr1,
                          Nat.mod_eq_of_lt (by omega : res.toNat / 2 + bit.toNat < 2 ^ 64)]
                  · ftactic =>
                      have hLt : ¬ (res.toNat + bit.toNat ≤ rem.toNat) := by
                        rw [Nat.mod_eq_of_lt hAddLt] at hc; omega
                      refine ⟨rfl, ?_, ?_⟩
                      · rw [ite_eq_right hLt]
                      · rw [ite_eq_right hLt, hShr1]
          · ftactic =>
              have hkEq : k.toNat = 32 := by rw [h32] at hc; omega
              rw [hkEq] at hLoop
              simp only [Nat.sub_self, vkceIsqrt64Loop] at hLoop
              have hEq : res = BitVec.ofNat 64 tgt := by
                apply BitVec.eq_of_toNat_eq
                rw [hLoop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hLoop]; exact res.isLt)]
              rw [hml, hEq]; exact hQ

#assert_std3 vkce_isqrt64_wp

/-- 7. `brep_vkce_floor_div`: exact signed floor division (0 `sdiv` traps). -/
public theorem vkce_floor_div_wp (Γ : Env) :
    ∀ xs m Q X, vkceFloorDivSpec xs m Q X → Func.wp Γ brep_vkce_floor_div.body xs m Q X := by
  dsimp [brep_vkce_floor_div, vkceFloorDivSpec]
  rintro ⟨num, den, ⟨⟩⟩ m Q X ⟨hDen1, hDen2, hNum1, hNum2, hQ⟩
  dsimp only at hDen1 hDen2 hNum1 hNum2 hQ
  change den.toNat ≤ 256 at hDen2
  have hDenNe : den ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
  unfold Func.wp brep_vkce_floor_div_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hGe : 0 ≤ num.toInt := by simpa [BitVec.sle] using hc
        have hNumNat : num.toNat = num.toInt.toNat := by
          rw [BitVec.toInt_eq_toNat_cond] at hGe ⊢
          split at hGe <;> omega
        have hEq : num / den = BitVec.ofInt 64 (vkceFloorDiv num.toInt den.toNat) := by
          apply BitVec.eq_of_toNat_eq
          unfold vkceFloorDiv; rw [ite_eq_left hGe, BitVec.toNat_udiv, hNumNat]
          have hDivLt : num.toInt.toNat / den.toNat < 2 ^ 64 := by
            have : num.toInt.toNat / den.toNat ≤ num.toInt.toNat := Nat.div_le_self _ _
            omega
          change num.toInt.toNat / den.toNat = (BitVec.ofNat 64 (num.toInt.toNat / den.toNat)).toNat
          rw [vkce_bv64_ofNat_toNat hDivLt]
        rw [hEq]; exact hQ
    · ftactic =>
        have hLt : num.toInt < 0 := by
          have : ¬ (0 ≤ num.toInt) := by simpa [BitVec.sle] using hc
          omega
        have hMag : ((0 : BitVec 64) - num).toNat = (-num.toInt).toNat := by
          have hNeg : (0 : BitVec 64) - num = BitVec.ofInt 64 (-num.toInt) := by
            have h1 := vkce_bv64_neg_ofInt num.toInt
            rwa [BitVec.ofInt_toInt] at h1
          rw [hNeg, show BitVec.ofInt 64 (-num.toInt) = BitVec.ofNat 64 (-num.toInt).toNat by
            have : Int.ofNat (-num.toInt).toNat = -num.toInt := Int.toNat_of_nonneg (by omega)
            rw [← this]; rfl]
          rw [vkce_bv64_ofNat_toNat (by omega)]
        have hTop : ((0 : BitVec 64) - num + den - (1 : BitVec 64)).toNat =
            (-num.toInt).toNat + den.toNat - 1 := by
          have hSum : ((0 : BitVec 64) - num + den).toNat = (-num.toInt).toNat + den.toNat := by
            rw [BitVec.toNat_add, hMag, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hSum]; simp; omega), hSum]; rfl
        have hEq : (0 : BitVec 64) - (((0 : BitVec 64) - num + den - (1 : BitVec 64)) / den) =
            BitVec.ofInt 64 (vkceFloorDiv num.toInt den.toNat) := by
          unfold vkceFloorDiv; rw [ite_eq_right (by omega : ¬ 0 ≤ num.toInt)]
          have hQNat : (((0 : BitVec 64) - num + den - (1 : BitVec 64)) / den).toNat =
              ((-num.toInt).toNat + den.toNat - 1) / den.toNat := by
            rw [BitVec.toNat_udiv, hTop]
          have hQEq : ((0 : BitVec 64) - num + den - (1 : BitVec 64)) / den =
              BitVec.ofInt 64 (Int.ofNat (((-num.toInt).toNat + den.toNat - 1) / den.toNat)) := by
            apply BitVec.eq_of_toNat_eq
            rw [hQNat]
            change ((-num.toInt).toNat + den.toNat - 1) / den.toNat =
              (BitVec.ofNat 64 (((-num.toInt).toNat + den.toNat - 1) / den.toNat)).toNat
            rw [vkce_bv64_ofNat_toNat (by
              have := Nat.div_le_self ((-num.toInt).toNat + den.toNat - 1) den.toNat
              omega)]
          rw [hQEq, vkce_bv64_neg_ofInt]
        rw [hEq]; exact hQ

#assert_std3 vkce_floor_div_wp

/-- 8. `brep_vkce_cmp_angle`: exact 128-bit CCW cyclic angle comparator. -/
public theorem vkce_cmp_angle_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkce_cmp_mul128" vkceCmpMul128Spec) :
    ∀ xs m Q X, vkceCmpAngleSpec xs m Q X → Func.wp Γ brep_vkce_cmp_angle.body xs m Q X := by
  dsimp [brep_vkce_cmp_angle, vkceCmpAngleSpec]
  rintro ⟨du1, dv1, du2, dv2, ⟨⟩⟩ m Q X hQ
  have hSlt : ∀ a b : BitVec 64, a.slt b = decide (a.toInt < b.toInt) :=
    fun a b => by simp [BitVec.slt]
  have h0eq : (0#64 : BitVec 64) = (0 : BitVec 64) := rfl
  unfold Func.wp brep_vkce_cmp_angle_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (h1, ()) ml => ml = m ∧ h1 = BitVec.ofNat 64 (vkceHalfPlane du1.toInt dv1.toInt))
      · rintro _J1 ⟨h1, ⟨⟩⟩ ml ⟨hml, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (h2, ()) ml2 => ml2 = m ∧
                h2 = BitVec.ofNat 64 (vkceHalfPlane du2.toInt dv2.toInt))
            · rintro _J2 ⟨h2, ⟨⟩⟩ ml2 ⟨rfl, rfl⟩
              have h1b : vkceHalfPlane du1.toInt dv1.toInt ≤ 1 := by
                unfold vkceHalfPlane; split <;> omega
              have h2b : vkceHalfPlane du2.toInt dv2.toInt ≤ 1 := by
                unfold vkceHalfPlane; split <;> omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hLt : vkceHalfPlane du1.toInt dv1.toInt <
                        vkceHalfPlane du2.toInt dv2.toInt := by omega
                    unfold vkceCmpAngle at hQ; rw [ite_eq_left hLt] at hQ; exact hQ
                · ftactic =>
                    rename_i h1f
                    have hN1 : ¬ vkceHalfPlane du1.toInt dv1.toInt <
                        vkceHalfPlane du2.toInt dv2.toInt := by omega
                    have hLt2 : vkceHalfPlane du2.toInt dv2.toInt <
                        vkceHalfPlane du1.toInt dv1.toInt := by omega
                    unfold vkceCmpAngle at hQ
                    rw [ite_eq_right hN1, ite_eq_left hLt2] at hQ; exact hQ
                · ftactic =>
                    rename_i h1f
                    have hN1 : ¬ vkceHalfPlane du1.toInt dv1.toInt <
                        vkceHalfPlane du2.toInt dv2.toInt := by omega
                    have hN2 : ¬ vkceHalfPlane du2.toInt dv2.toInt <
                        vkceHalfPlane du1.toInt dv1.toInt := by omega
                    apply wp_call_of_spec; apply hCmp
                    dsimp only [vals, Arg.val, vkceCmpMul128Spec]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        unfold vkceCmpAngle at hQ
                        rw [ite_eq_right hN1, ite_eq_right hN2, ← vkce_bv64_neg_ofInt] at hQ
                        exact hQ
            · intro _J2 _hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨hml, ?_⟩
                    unfold vkceHalfPlane
                    have hgt : 0 < dv2.toInt := by simpa [hSlt] using hc
                    simp [hgt]
                · ftactic =>
                    rename_i h1f h2t
                    refine ⟨hml, ?_⟩
                    unfold vkceHalfPlane
                    have hgt : 0 < du2.toInt := by simpa [hSlt] using hc
                    have heq : dv2.toInt = 0 := by rw [h2t]; rfl
                    simp [heq, hgt]
                · ftactic =>
                    rename_i h1f h2t
                    refine ⟨hml, ?_⟩
                    unfold vkceHalfPlane
                    have hng1 : ¬ 0 < dv2.toInt := by
                      intro h; have hs : (0 : BitVec 64).slt dv2 = true := by simp [hSlt, h]
                      rw [hs] at h1f; cases h1f
                    have hng2 : ¬ 0 < du2.toInt := by
                      intro h; have hs : (0 : BitVec 64).slt du2 = true := by simp [hSlt, h]
                      rw [hs] at hc; cases hc
                    simp [hng1, hng2]
                · ftactic =>
                    rename_i h1f
                    refine ⟨hml, ?_⟩
                    unfold vkceHalfPlane
                    have hng1 : ¬ 0 < dv2.toInt := by
                      intro h; have hs : (0 : BitVec 64).slt dv2 = true := by simp [hSlt, h]
                      rw [hs] at h1f; cases h1f
                    have hne : dv2.toInt ≠ 0 := by
                      intro h; apply hc; rw [← BitVec.ofInt_toInt (x := dv2), h]; rfl
                    simp [hng1, hne]
      · intro _J1 _hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine ⟨rfl, ?_⟩
              unfold vkceHalfPlane
              have hgt : 0 < dv1.toInt := by simpa [hSlt] using hc
              simp [hgt]
          · ftactic =>
              rename_i h1f h2t
              refine ⟨rfl, ?_⟩
              unfold vkceHalfPlane
              have hgt : 0 < du1.toInt := by simpa [hSlt] using hc
              have heq : dv1.toInt = 0 := by rw [h2t]; rfl
              simp [heq, hgt]
          · ftactic =>
              rename_i h1f h2t
              refine ⟨rfl, ?_⟩
              unfold vkceHalfPlane
              have hng1 : ¬ 0 < dv1.toInt := by
                intro h; have hs : (0 : BitVec 64).slt dv1 = true := by simp [hSlt, h]
                rw [hs] at h1f; cases h1f
              have hng2 : ¬ 0 < du1.toInt := by
                intro h; have hs : (0 : BitVec 64).slt du1 = true := by simp [hSlt, h]
                rw [hs] at hc; cases hc
              simp [hng1, hng2]
          · ftactic =>
              rename_i h1f
              refine ⟨rfl, ?_⟩
              unfold vkceHalfPlane
              have hng1 : ¬ 0 < dv1.toInt := by
                intro h; have hs : (0 : BitVec 64).slt dv1 = true := by simp [hSlt, h]
                rw [hs] at h1f; cases h1f
              have hne : dv1.toInt ≠ 0 := by
                intro h; apply hc; rw [← BitVec.ofInt_toInt (x := dv1), h]; rfl
              simp [hng1, hne]

#assert_std3 vkce_wp_load64
#assert_std3 vkce_wp_load32
#assert_std3 vkce_wp_store64
#assert_std3 vkce_wp_store64_arg
#assert_std3 vkce_wp_while_nat
#assert_std3 vkce_bv32_zext64_toNat
#assert_std3 vkce_bv64_ofNat_toNat
#assert_std3 vkce_bv64_add1_toNat
#assert_std3 vkce_bv64_mul_off
#assert_std3 vkce_bv64_ofInt_toInt
#assert_std3 vkce_bv64_ofInt_mul
#assert_std3 vkce_bv64_ofInt_add
#assert_std3 vkce_bv64_ofInt_sub
#assert_std3 vkce_bv64_neg_ofInt
#assert_std3 vkce_bv64_ofInt_eq_iff
#assert_std3 vkce_bv64_slt_iff
#assert_std3 vkce_bv64_shift_le_iff
#assert_std3 vkce_bv64_shift_ok
#assert_std3 vkce_bv64_shift_fail
#assert_std3 vkce_word64Slots_append
#assert_std3 vkce_word64Slots_one_store
#assert_std3 vkce_word64Slots_of_cell64
#assert_std3 vkce_cmp_angle_wp

end LeanQbe.T.Examples.BRep.Proofs
