/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolConicWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCurveWp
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
# FrameCalc V2.10 Core Arithmetic, `isqrt64`, Surface Validator, & Tol WP Proofs (`1`–`10`)
  (`BRep/Proofs/VKernelSsiTraceCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) 100% Tier-1 WP proofs for Fns `1`–`10`:
1. `vkst_umul64_hi_wp`
2. `vkst_mul128_hi_wp`
3. `vkst_add_i128_wp`
4. `vkst_sub_i128_wp`
5. `vkst_mul_i128_i64_wp`
6. `vkst_div_round_i128_wp`
7. `vkst_isqrt64_wp`
8. `vkst_floor_div_u64_wp`
9. `vkst_check_surf_wp`
10. `vkst_i128_abs_le_tol_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Tier-1 Load/Store, BitVec, & Separation-Logic Kit (`vkst*`) -/

/-- Opaque postcondition holder preventing `fsteps_nogrp` from eagerly applying `Q`. -/
public structure VkstHold (P : Prop) : Prop where
  val : P

public theorem vkst_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkst_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkst_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkst_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkst_wp_while_nat {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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

public theorem vkst_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem vkst_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkst_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkst_bv64_mul_off (base i : BitVec 64) (stride : Nat) :
    base + i * BitVec.ofNat 64 stride = base + BitVec.ofNat 64 (stride * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

public theorem vkst_bv64_ofInt_toInt {v : Int} (hv : vkstInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkst_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkst_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkst_bv64_ofInt_sub_eq (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem vkst_bv64_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v)
  rw [vkst_bv64_ofInt_sub_eq, Int.zero_sub]

public theorem vkst_bv64_ofInt_eq_iff {a b : Int} (ha : vkstInI64 a) (hb : vkstInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [vkst_bv64_ofInt_toInt ha, vkst_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem vkst_bv64_slt_iff {a b : Int} (ha : vkstInI64 a) (hb : vkstInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt, decide_eq_true_eq, vkst_bv64_ofInt_toInt ha, vkst_bv64_ofInt_toInt hb]

public theorem vkst_bv64_shift_le_iff {v : Int} (hv : vkstInI64 v) {B : Nat}
    (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkst_bv64_ofInt_toInt hv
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

public theorem vkst_bv64_shift_ok {v : Int} (hv : vkstInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat (by omega)] at h
  exact (vkst_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem vkst_bv64_shift_fail {v : Int} (hv : vkstInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((vkst_bv64_shift_le_iff hv hB).mpr hb) h

public theorem vkst_word64Slots_append (base : BitVec 64) (a b : Nat) :
    VkstWord64Slots base (a + b) =
      (VkstWord64Slots base a ⋆ VkstWord64Slots (base + BitVec.ofNat 64 (8 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkstWord64Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkstWord64Slots]
    rw [ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * k) =
        base + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_word64Slots_one_store {p : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstWord64Slots p 1 ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p v ⋆ R) (storeMem m i64 p v) := by
  simp only [VkstWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hR⟩ :=
    sep_iff.mp (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m)
  exact store_cell64 v (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩)

public theorem vkst_word64Slots_of_cell64 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkstWord64Slots p 1 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hC, hR⟩ := sep_iff.mp hm
  have h1 : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨v, hC⟩, hR⟩
  simp only [VkstWord64Slots]; fperm h1

public theorem vkst_word64Slots_of_i128At {p : BitVec 64} {v : VkabI128Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstI128At p v ⋆ R) m) :
    (VkstWord64Slots p 2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hC⟩, hR⟩ := sep_iff.mp hm
  have h0 : (cell64 p (BitVec.ofNat 64 v.lo) ⋆
      (cell64 (p + 8#64) (BitVec.ofInt 64 v.hi) ⋆ R)) m := by
    have := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩; fperm this
  have h1 := vkst_word64Slots_of_cell64 h0
  have h2 : (cell64 (p + 8#64) (BitVec.ofInt 64 v.hi) ⋆
      (VkstWord64Slots p 1 ⋆ R)) m := by fperm h1
  have h3 := vkst_word64Slots_of_cell64 h2
  have h4 : ((VkstWord64Slots p 1 ⋆ VkstWord64Slots (p + 8#64) 1) ⋆ R) m := by fperm h3
  have happ := vkst_word64Slots_append p 1 1
  rw [show p + BitVec.ofNat 64 (8 * 1) = p + 8#64 from rfl] at happ
  rw [← happ] at h4; exact h4

public theorem vkst_i128RoAt_of_i128At {p : BitVec 64} {v : VkabI128Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstI128At p v ⋆ R) m) :
    VkstI128RoAt p v m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlo, hhi, hC⟩, hR⟩ := sep_iff.mp hm
  have h0 : (cell64 p (BitVec.ofNat 64 v.lo) ⋆
      (cell64 (p + 8#64) (BitVec.ofInt 64 v.hi) ⋆ R)) m := by
    have := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩; fperm this
  exact ⟨hlo, hhi, loadVal_cell64 h0, loadVal_cell64 (fperm% h0 : (cell64 (p + 8#64) _ ⋆ _) m)⟩

#assert_std3 vkst_wp_load64
#assert_std3 vkst_wp_load32
#assert_std3 vkst_wp_store64
#assert_std3 vkst_wp_store64_arg
#assert_std3 vkst_wp_while_nat
#assert_std3 vkst_bv32_zext64_toNat
#assert_std3 vkst_bv64_ofNat_toNat
#assert_std3 vkst_bv64_add1_toNat
#assert_std3 vkst_bv64_mul_off
#assert_std3 vkst_bv64_ofInt_toInt
#assert_std3 vkst_bv64_ofInt_mul
#assert_std3 vkst_bv64_ofInt_add
#assert_std3 vkst_bv64_ofInt_sub_eq
#assert_std3 vkst_bv64_neg_ofInt
#assert_std3 vkst_bv64_ofInt_eq_iff
#assert_std3 vkst_bv64_slt_iff
#assert_std3 vkst_bv64_shift_le_iff
#assert_std3 vkst_bv64_shift_ok
#assert_std3 vkst_bv64_shift_fail
#assert_std3 vkst_word64Slots_append
#assert_std3 vkst_word64Slots_one_store
#assert_std3 vkst_word64Slots_of_cell64
#assert_std3 vkst_word64Slots_of_i128At
#assert_std3 vkst_i128RoAt_of_i128At

/-! ## 2. Exact 128-Bit Arithmetic WP Proofs (`1`–`6`) -/

/-- 1. `brep_vkst_umul64_hi`: exact unsigned 64×64 high word. -/
public theorem vkst_umul64_hi_wp (Γ : Env) :
    ∀ xs m Q X, vkstUmul64HiSpec xs m Q X → Func.wp Γ brep_vkst_umul64_hi.body xs m Q X := by
  dsimp [brep_vkst_umul64_hi, vkstUmul64HiSpec]
  rintro ⟨ua, ub, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkst_umul64_hi_body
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
      have hp01 : ((ua &&& 4294967295#64) * (ub >>> 32#64)).toNat =
          (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) := by
        rw [hmProd _ _ (by omega) (by omega), ha0, hb1]
      have hp10 : ((ua >>> 32#64) * (ub &&& 4294967295#64)).toNat =
          (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) := by
        rw [hmProd _ _ (by omega) (by omega), ha1, hb0]
      have hp11 : ((ua >>> 32#64) * (ub >>> 32#64)).toNat =
          (ua.toNat / 2 ^ 32) * (ub.toNat / 2 ^ 32) := by
        rw [hmProd _ _ (by omega) (by omega), ha1, hb1]
      have hEx := vkst_umul64_hi_exact ua.toNat ub.toNat ua.isLt ub.isLt
      have hMid :
          (((ua &&& 4294967295#64) * (ub &&& 4294967295#64)) >>> 32#64 +
           ((ua &&& 4294967295#64) * (ub >>> 32#64) &&& 4294967295#64) +
           ((ua >>> 32#64) * (ub &&& 4294967295#64) &&& 4294967295#64)).toNat =
          ((ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32)) / 2 ^ 32 +
          ((ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32)) % 2 ^ 32 +
          ((ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32)) % 2 ^ 32 := by
        have h1 : (((ua &&& 4294967295#64) * (ub &&& 4294967295#64)) >>> 32#64).toNat =
            ((ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32)) / 2 ^ 32 := by rw [hshr, hp00]
        have h2 : (((ua &&& 4294967295#64) * (ub >>> 32#64)) &&& 4294967295#64).toNat =
            ((ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32)) % 2 ^ 32 := by rw [hmask, hp01]
        have h3 : (((ua >>> 32#64) * (ub &&& 4294967295#64)) &&& 4294967295#64).toNat =
            ((ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32)) % 2 ^ 32 := by rw [hmask, hp10]
        have hb1' : ((ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32)) / 2 ^ 32 < 2 ^ 32 := by
          have := Nat.mul_lt_mul'' ha0L hb0L; omega
        have hb2' : ((ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32)) % 2 ^ 32 < 2 ^ 32 :=
          Nat.mod_lt _ (by decide)
        have hb3' : ((ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32)) % 2 ^ 32 < 2 ^ 32 :=
          Nat.mod_lt _ (by decide)
        rw [BitVec.toNat_add, BitVec.toNat_add, h1, h2, h3,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hFin :
          ((ua >>> 32#64) * (ub >>> 32#64) +
           ((ua &&& 4294967295#64) * (ub >>> 32#64)) >>> 32#64 +
           ((ua >>> 32#64) * (ub &&& 4294967295#64)) >>> 32#64 +
           (((ua &&& 4294967295#64) * (ub &&& 4294967295#64)) >>> 32#64 +
            ((ua &&& 4294967295#64) * (ub >>> 32#64) &&& 4294967295#64) +
            ((ua >>> 32#64) * (ub &&& 4294967295#64) &&& 4294967295#64)) >>> 32#64) =
          BitVec.ofNat 64 (vkstUmul64Hi ua.toNat ub.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          hp11, hshr, hp01, hshr, hp10, hshr, hMid]
        have hlt := hEx.2
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), hEx.1, vkst_bv64_ofNat_toNat (by rw [← hEx.1]; exact hlt)]
      dsimp only at hQ; exact hFin.symm ▸ hQ

#assert_std3 vkst_umul64_hi_wp

/-- 2. `brep_vkst_mul128_hi`: exact signed 64×64 high word. -/
public theorem vkst_mul128_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkst_umul64_hi" vkstUmul64HiSpec) :
    ∀ xs m Q X, vkstMul128HiSpec xs m Q X → Func.wp Γ brep_vkst_mul128_hi.body xs m Q X := by
  dsimp [brep_vkst_mul128_hi, vkstMul128HiSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  have hEx := vkst_mul128_hi_exact a b
  have h0eq : (0 : BitVec 64) = 0#64 := rfl
  unfold Func.wp brep_vkst_mul128_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, vkstUmul64HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (hi1, ()) ml => ml = m ∧
              hi1 = if a.slt 0#64 then BitVec.ofNat 64 (vkstUmul64Hi a.toNat b.toNat) - b
                    else BitVec.ofNat 64 (vkstUmul64Hi a.toNat b.toNat))
          · rintro _J1 ⟨hi1, ⟨⟩⟩ ml ⟨hml, rfl⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_join_group (ts := [i64])
                  (P := fun (hi2, ()) ml2 => ml2 = m ∧
                    hi2 = BitVec.ofInt 64 (vkstMul128Hi a.toInt b.toInt))
                · rintro _J2 ⟨hi2, ⟨⟩⟩ ml2 ⟨rfl, rfl⟩
                  sym => fsteps_nogrp
                · intro _J2 _hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [h0eq] at hc; exact ⟨hml, by rw [← hEx.1, hc]; rfl⟩
                    · ftactic => rw [h0eq] at hc; exact ⟨hml, by rw [← hEx.1, hc]; rfl⟩
          · intro _J1 _hJ1
            sym =>
              fsteps_nogrp
              · ftactic => rw [h0eq] at hc; exact ⟨rfl, by rw [hc]; rfl⟩
              · ftactic => rw [h0eq] at hc; exact ⟨rfl, by rw [hc]; rfl⟩

#assert_std3 vkst_mul128_hi_wp

/-- 3. `brep_vkst_add_i128`: exact 128-bit in-place addition. -/
public theorem vkst_add_i128_wp (Γ : Env) :
    ∀ xs m Q X, vkstAddI128Spec xs m Q X → Func.wp Γ brep_vkst_add_i128.body xs m Q X := by
  dsimp [brep_vkst_add_i128, vkstAddI128Spec]
  rintro ⟨pAcc, lo, hi, ⟨⟩⟩ m Q X ⟨cur, R, hSum, hMem, hQ⟩
  obtain ⟨m1, m2, hu, hdj, ⟨hCurLo, hCurHi, hCells⟩, hR⟩ := sep_iff.mp hMem
  have hM : (cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
      (cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi) ⋆ R)) m := by
    have h0 : ((cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
        cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, hCells, hR⟩
    fperm h0
  have hEx := vkst_add_i128_exact cur lo hi hCurLo hCurHi hSum
  have hTargetRng := vkst_i128_ofInt_range hSum
  unfold Func.wp brep_vkst_add_i128_body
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
                rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat hCurLo]; exact hc
              exact ⟨rfl, by rw [ite_eq_left hlt]; rfl⟩
          · ftactic =>
              have hnlt : ¬ (BitVec.ofNat 64 cur.lo + lo).toNat < lo.toNat := by
                rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat hCurLo]; exact hc
              exact ⟨rfl, by rw [ite_eq_right hnlt]; rfl⟩

#assert_std3 vkst_add_i128_wp

/-- 4. `brep_vkst_sub_i128`: exact 128-bit in-place subtraction. -/
public theorem vkst_sub_i128_wp (Γ : Env) :
    ∀ xs m Q X, vkstSubI128Spec xs m Q X → Func.wp Γ brep_vkst_sub_i128.body xs m Q X := by
  dsimp [brep_vkst_sub_i128, vkstSubI128Spec]
  rintro ⟨pAcc, lo, hi, ⟨⟩⟩ m Q X ⟨cur, R, hDiff, hMem, hQ⟩
  obtain ⟨m1, m2, hu, hdj, ⟨hCurLo, hCurHi, hCells⟩, hR⟩ := sep_iff.mp hMem
  have hM : (cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
      (cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi) ⋆ R)) m := by
    have h0 : ((cell64 pAcc (BitVec.ofNat 64 cur.lo) ⋆
        cell64 (pAcc + 8#64) (BitVec.ofInt 64 cur.hi)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, hCells, hR⟩
    fperm h0
  have hEx := vkst_sub_i128_exact cur lo hi hCurLo hCurHi hDiff
  have hTargetRng := vkst_i128_ofInt_range hDiff
  unfold Func.wp brep_vkst_sub_i128_body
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

#assert_std3 vkst_sub_i128_wp

/-- 5. `brep_vkst_mul_i128_i64`: exact signed 128-bit * signed 64-bit -> 128-bit. -/
public theorem vkst_mul_i128_i64_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkst_umul64_hi" vkstUmul64HiSpec) :
    ∀ xs m Q X, vkstMulI128I64Spec xs m Q X → Func.wp Γ brep_vkst_mul_i128_i64.body xs m Q X := by
  dsimp [brep_vkst_mul_i128_i64, vkstMulI128I64Spec]
  rintro ⟨pA, b, pOut, ⟨⟩⟩ m Q X ⟨a, R, hProd, ⟨haLo, haHi, hLdLo, hLdHi⟩, hSlots, hQ⟩
  dsimp only at hProd hLdLo hLdHi hSlots hQ
  have hEx := vkst_mul_i128_i64_exact a b haLo haHi hProd
  have hTgtRng := vkst_i128_ofInt_range hProd
  have hS1 : (VkstWord64Slots pOut 1 ⋆ (VkstWord64Slots (pOut + 8#64) 1 ⋆ R)) m := by
    have happ := vkst_word64Slots_append pOut 1 1
    rw [show pOut + BitVec.ofNat 64 (8 * 1) = pOut + 8#64 from rfl] at happ
    rw [happ] at hSlots; fperm hSlots
  have h0eq : (0 : BitVec 64) = 0#64 := rfl
  unfold Func.wp brep_vkst_mul_i128_i64_body
  sym =>
    fsteps_nogrp; ftactic => apply vkst_wp_load64 hLdLo
    fsteps_nogrp; ftactic => apply vkst_wp_load64 hLdHi
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, vkstUmul64HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (hiFin, ()) ml => m = ml ∧
              hiFin = BitVec.ofInt 64 (vkabI128OfInt (vkabI128Val a * b.toInt)).hi)
          · rintro _J ⟨hiFin, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            obtain ⟨hok1, hm1⟩ := vkst_word64Slots_one_store
              (BitVec.ofNat 64 a.lo * b) hS1
            have hS2 : (VkstWord64Slots (pOut + 8#64) 1 ⋆
                (cell64 pOut (BitVec.ofNat 64 a.lo * b) ⋆ R))
                (storeMem m i64 pOut (BitVec.ofNat 64 a.lo * b)) := by fperm hm1
            obtain ⟨hok2, hm2⟩ := vkst_word64Slots_one_store
              (BitVec.ofInt 64 (vkabI128OfInt (vkabI128Val a * b.toInt)).hi) hS2
            sym =>
              fsteps_nogrp; ftactic => apply vkst_wp_store64 hok1
              fsteps_nogrp; ftactic => apply vkst_wp_store64 hok2
              fsteps_nogrp
              ftactic =>
                rw [hEx.1] at hm2
                have hPair : ((cell64 pOut (BitVec.ofNat 64 (vkabI128OfInt (vkabI128Val a *
                  b.toInt)).lo) ⋆
                    cell64 (pOut + 8#64) (BitVec.ofInt 64 (vkabI128OfInt (vkabI128Val a *
                      b.toInt)).hi)) ⋆ R)
                    (storeMem (storeMem m i64 pOut (BitVec.ofNat 64 (vkabI128OfInt (vkabI128Val a *
                      b.toInt)).lo))
                      i64 (pOut + 8#64) (BitVec.ofInt 64 (vkabI128OfInt (vkabI128Val a *
                        b.toInt)).hi)) := by
                  fperm hm2
                obtain ⟨ma, mb, hua, hdja, hC, hR'⟩ := sep_iff.mp hPair
                rw [hEx.1]
                exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hTgtRng.1, hTgtRng.2, hC⟩, hR'⟩
          · intro _J _hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [h0eq] at hc
                  have hAlo : (BitVec.ofNat 64 a.lo).toNat = a.lo := vkst_bv64_ofNat_toNat haLo
                  exact ⟨rfl, by rw [← hEx.2, hc, hAlo]; rfl⟩
              · ftactic =>
                  rw [h0eq] at hc
                  have hAlo : (BitVec.ofNat 64 a.lo).toNat = a.lo := vkst_bv64_ofNat_toNat haLo
                  exact ⟨rfl, by rw [← hEx.2, hc, hAlo]; rfl⟩

#assert_std3 vkst_mul_i128_i64_wp

private theorem vkst_two_mul_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (1 : Nat) / 2 = 0 := rfl
    have h2 : (2 * n) / 2 = n := by omega
    have h3 : (2 * n + 1) / 2 = n := by omega
    rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false]

private theorem vkst_u128_shl1_add (hi lo : BitVec 64) (bit : Nat) (hbit : bit < 2)
    (hSmall : hi.toNat < 2 ^ 63) :
    (((hi <<< (1 : Nat)) ||| (lo >>> (63 : Nat))).toNat * 2 ^ 64 +
      ((lo <<< (1 : Nat)) ||| BitVec.ofNat 64 bit).toNat) =
    2 * (hi.toNat * 2 ^ 64 + lo.toNat) + bit := by
  have hloLt := lo.isLt
  have hhiShl : (hi <<< (1 : Nat)).toNat = 2 * hi.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hloTop : (lo >>> (63 : Nat)).toNat = lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hloShl : (lo <<< (1 : Nat)).toNat = (2 * lo.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  have hDisjHi : ((hi <<< (1 : Nat)) ||| (lo >>> (63 : Nat))).toNat =
      2 * hi.toNat + lo.toNat / 2 ^ 63 := by
    have hloT2 : (lo >>> (63 : Nat)).toNat < 2 := by rw [hloTop]; omega
    rw [BitVec.toNat_or, hhiShl, hloTop]
    have hbit0 : (2 * hi.toNat) ||| (lo.toNat / 2 ^ 63) = 2 * hi.toNat + lo.toNat / 2 ^ 63 := by
      have : lo.toNat / 2 ^ 63 = 0 ∨ lo.toNat / 2 ^ 63 = 1 := by omega
      rcases this with h0 | h1
      · rw [h0]; simp
      · rw [h1]; exact vkst_two_mul_or_one hi.toNat
    exact hbit0
  have hDisjLo : ((lo <<< (1 : Nat)) ||| BitVec.ofNat 64 bit).toNat =
      (2 * lo.toNat) % 2 ^ 64 + bit := by
    rw [BitVec.toNat_or, hloShl, vkst_bv64_ofNat_toNat (by omega)]
    have hEven : (2 * lo.toNat) % 2 ^ 64 = 2 * (lo.toNat % 2 ^ 63) := by omega
    rw [hEven]
    rcases (show bit = 0 ∨ bit = 1 by omega) with rfl | rfl
    · simp
    · exact vkst_two_mul_or_one (lo.toNat % 2 ^ 63)
  rw [hDisjHi, hDisjLo]; omega

private theorem vkst_u128_shl1_mod (hi lo : BitVec 64) :
    (((hi <<< (1 : Nat)) ||| (lo >>> (63 : Nat))).toNat * 2 ^ 64 +
      (lo <<< (1 : Nat)).toNat) =
    (2 * (hi.toNat * 2 ^ 64 + lo.toNat)) % 2 ^ 128 := by
  have hhiLt := hi.isLt; have hloLt := lo.isLt
  have hhiShl : (hi <<< (1 : Nat)).toNat = 2 * (hi.toNat % 2 ^ 63) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]; omega
  have hloTop : (lo >>> (63 : Nat)).toNat = lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hloShl : (lo <<< (1 : Nat)).toNat = (2 * lo.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  have hDisjHi : ((hi <<< (1 : Nat)) ||| (lo >>> (63 : Nat))).toNat =
      2 * (hi.toNat % 2 ^ 63) + lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_or, hhiShl, hloTop]
    rcases (show lo.toNat / 2 ^ 63 = 0 ∨ lo.toNat / 2 ^ 63 = 1 by omega) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; exact vkst_two_mul_or_one (hi.toNat % 2 ^ 63)
  rw [hDisjHi, hloShl]; omega

private theorem vkst_div_step_nat (u k : Nat) (hk : k < 128) :
    2 * (u / 2 ^ (128 - k)) + ((u * 2 ^ k) % 2 ^ 128) / 2 ^ 127 = u / 2 ^ (128 - (k + 1)) := by
  have hPow1 : 2 ^ 128 = 2 ^ (128 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hPow2 : 2 ^ 127 = 2 ^ (127 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hPow3 : 2 ^ (128 - k) = 2 * 2 ^ (127 - k) := by
    rw [show 128 - k = (127 - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hMod : (u * 2 ^ k) % 2 ^ 128 = (u % 2 ^ (128 - k)) * 2 ^ k := by
    rw [hPow1, Nat.mul_mod_mul_right]
  rw [hMod, hPow2, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
  have hdm := Nat.div_add_mod u (2 ^ (128 - k))
  have hSub : 128 - (k + 1) = 127 - k := by omega
  rw [hSub]
  have hPos := Nat.two_pow_pos (127 - k)
  have hSplit : u = u % 2 ^ (128 - k) + (2 * (u / 2 ^ (128 - k))) * 2 ^ (127 - k) := by
    rw [← hdm, hPow3]; grind
  conv => rhs; rw [hSplit]
  rw [Nat.add_mul_div_right _ _ hPos, Nat.add_comm]

private theorem vkst_u128_ge_of_hi_gt {aHi aLo bHi bLo : BitVec 64}
    (h : bHi.toNat < aHi.toNat) :
    bHi.toNat * 2 ^ 64 + bLo.toNat ≤ aHi.toNat * 2 ^ 64 + aLo.toNat := by
  have := aLo.isLt; have := bLo.isLt; omega

private theorem vkst_u128_lt_of_hi_lt {aHi aLo bHi bLo : BitVec 64}
    (h1 : ¬ bHi.toNat < aHi.toNat) (h2 : aHi ≠ bHi) :
    aHi.toNat * 2 ^ 64 + aLo.toNat < bHi.toNat * 2 ^ 64 + bLo.toNat := by
  have hne : aHi.toNat ≠ bHi.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
  have := aLo.isLt; have := bLo.isLt; omega

private theorem vkst_u128_sub_exact {aHi aLo bHi bLo brw : BitVec 64}
    (hGe : bHi.toNat * 2 ^ 64 + bLo.toNat ≤ aHi.toNat * 2 ^ 64 + aLo.toNat)
    (hBrw : brw.toNat = if aLo.toNat < bLo.toNat then 1 else 0) :
    (aHi - bHi - brw).toNat * 2 ^ 64 + (aLo - bLo).toNat =
      (aHi.toNat * 2 ^ 64 + aLo.toNat) - (bHi.toNat * 2 ^ 64 + bLo.toNat) := by
  have hlt1 := aLo.isLt; have hlt2 := bLo.isLt
  have hhiGe : bHi.toNat + brw.toNat ≤ aHi.toNat := by
    by_cases hlt : aLo.toNat < bLo.toNat
    · rw [hBrw, ite_eq_left hlt]; omega
    · rw [hBrw, ite_eq_right hlt]; omega
  have hSub1 : (aHi - bHi).toNat = aHi.toNat - bHi.toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
  have hSub2 : (aHi - bHi - brw).toNat = aHi.toNat - bHi.toNat - brw.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hSub1]; omega), hSub1]
  rw [hSub2]
  by_cases hlt : aLo.toNat < bLo.toNat
  · have hLoSub : (aLo - bLo).toNat = 2 ^ 64 + aLo.toNat - bLo.toNat := by
      rw [BitVec.toNat_sub]; omega
    rw [hLoSub, hBrw, ite_eq_left hlt]; omega
  · have hLoSub : (aLo - bLo).toNat = aLo.toNat - bLo.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
    rw [hLoSub, hBrw, ite_eq_right hlt]; omega

private theorem vkst_i128_neg_abs_eq (num : VkabI128Model) (c : BitVec 64)
    (hnLo : num.lo < 2 ^ 64) (hnHi : vkstInI64 num.hi) (hNegHi : num.hi < 0)
    (hSmall : -(2 ^ 126 : Int) < vkabI128Val num)
    (hC : c.toNat = if num.lo = 0 then 0 else 1) :
    ((0 : BitVec 64) - BitVec.ofInt 64 num.hi - c).toNat * 2 ^ 64 +
      ((0 : BitVec 64) - BitVec.ofNat 64 num.lo).toNat = (vkabI128Val num).natAbs := by
  have hValNeg : vkabI128Val num < 0 := by unfold vkabI128Val; omega
  have hLoN : ((0 : BitVec 64) - BitVec.ofNat 64 num.lo).toNat =
      if num.lo = 0 then 0 else 2 ^ 64 - num.lo := by
    rw [BitVec.toNat_sub, vkst_bv64_ofNat_toNat hnLo]
    by_cases h0 : num.lo = 0 <;> simp [h0] <;> omega
  have hHiBound : -num.hi < 2 ^ 63 := by unfold vkabI128Val at hSmall; omega
  have hNegH : ((0 : BitVec 64) - BitVec.ofInt 64 num.hi).toNat = (-num.hi).toNat := by
    rw [vkst_bv64_neg_ofInt, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  have hHiN : ((0 : BitVec 64) - BitVec.ofInt 64 num.hi - c).toNat =
      (-num.hi).toNat - if num.lo = 0 then 0 else 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hNegH, hC]; split <;> omega), hNegH, hC]
  rw [hHiN, hLoN]
  have hAbsI : ((vkabI128Val num).natAbs : Int) = -vkabI128Val num :=
    Int.ofNat_natAbs_of_nonpos (by omega)
  have hValDef : vkabI128Val num = num.hi * (2 ^ 64 : Int) + (num.lo : Int) := rfl
  by_cases h0 : num.lo = 0 <;> simp only [h0, ↓reduceIte] <;> omega

private theorem vkst_i128_pos_abs_eq (num : VkabI128Model)
    (hnLo : num.lo < 2 ^ 64) (hnHi : vkstInI64 num.hi) (hGeHi : 0 ≤ num.hi) :
    (BitVec.ofInt 64 num.hi).toNat * 2 ^ 64 + (BitVec.ofNat 64 num.lo).toNat =
      (vkabI128Val num).natAbs := by
  have hHiN : (BitVec.ofInt 64 num.hi).toNat = num.hi.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hHiN, vkst_bv64_ofNat_toNat hnLo]
  have hValNn : 0 ≤ vkabI128Val num := by unfold vkabI128Val; omega
  have hAbsI : ((vkabI128Val num).natAbs : Int) = vkabI128Val num :=
    Int.ofNat_natAbs_of_nonneg hValNn
  have hValDef : vkabI128Val num = num.hi * (2 ^ 64 : Int) + (num.lo : Int) := rfl
  omega

private theorem vkst_div_mod_unique {u d q r : Nat} (hd : 0 < d) (hr : r < d)
    (heq : q * d + r = u) : q = u / d ∧ r = u % d := by
  subst heq
  have h1 : (q * d + r) / d = q + r / d := by
    rw [Nat.mul_comm, Nat.mul_add_div hd]
  have h2 : (q * d + r) % d = r % d := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
  rw [Nat.div_eq_of_lt hr] at h1
  rw [Nat.mod_eq_of_lt hr] at h2
  omega

/-- 6. `brep_vkst_div_round_i128`: exact 128-step round-to-nearest signed 128-bit division. -/
public theorem vkst_div_round_i128_wp (Γ : Env) :
    ∀ xs m Q X, vkstDivRoundI128Spec xs m Q X → Func.wp Γ brep_vkst_div_round_i128.body xs m Q X :=
      by
  dsimp [brep_vkst_div_round_i128, vkstDivRoundI128Spec]
  rintro ⟨pNum, pDen, ⟨⟩⟩ m Q X
    ⟨num, den, ⟨hnLo, hnHi, lNlo, lNhi⟩, ⟨hdLo, hdHi, lDlo, lDhi⟩, hn1, hn2, hd1, hd2, hQ⟩
  dsimp only at lNlo lNhi lDlo lDhi hQ
  let nVal := vkabI128Val num
  let dVal := vkabI128Val den
  have hdPosNat : 0 < dVal.natAbs := by omega
  have hdNonneg : 0 ≤ den.hi := by unfold vkabI128Val at hd1; omega
  have hdValEq : (BitVec.ofInt 64 den.hi).toNat * 2 ^ 64 + (BitVec.ofNat 64 den.lo).toNat =
      dVal.natAbs := vkst_i128_pos_abs_eq den hdLo hdHi hdNonneg
  have hdLt126 : dVal.natAbs < 2 ^ 126 := by omega
  have huLt126 : nVal.natAbs < 2 ^ 126 := by omega
  have hHold : VkstHold (Q (BitVec.ofInt 64 (vkstDivRound128 nVal dVal), ()) m) := ⟨hQ⟩
  clear hQ
  generalize hdN : dVal.natAbs = dN at hdPosNat hdValEq hdLt126
  generalize huN : nVal.natAbs = uN at huLt126
  unfold Func.wp brep_vkst_div_round_i128_body
  sym =>
    fsteps_nogrp; ftactic => apply vkst_wp_load64 lNlo
    fsteps_nogrp; ftactic => apply vkst_wp_load64 lNhi
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64, i64, i64])
        (P := fun (neg, uLo, uHi, ()) ml => m = ml ∧
          neg = (if nVal < 0 then 1#64 else 0#64) ∧
          uHi.toNat * 2 ^ 64 + uLo.toNat = uN)
      · rintro _Jneg ⟨neg, uLo, uHi, ⟨⟩⟩ _ ⟨rfl, rfl, hUVal⟩
        sym =>
          fsteps_nogrp; ftactic => apply vkst_wp_load64 lDlo
          fsteps_nogrp; ftactic => apply vkst_wp_load64 lDhi
          fsteps_nogrp
          ftactic =>
            apply vkst_wp_while_nat (ts := [i64, i64, i64, i64, i64, i64, i64])
              (I := fun (uLoC, uHiC, qLo, qHi, rLo, rHi, k, ()) ml2 => m = ml2 ∧
                k.toNat ≤ 128 ∧
                uHiC.toNat * 2 ^ 64 + uLoC.toNat = (uN * 2 ^ k.toNat) % 2 ^ 128 ∧
                rHi.toNat * 2 ^ 64 + rLo.toNat < dN ∧
                (qHi.toNat * 2 ^ 64 + qLo.toNat) * dN +
                  (rHi.toNat * 2 ^ 64 + rLo.toNat) = uN / 2 ^ (128 - k.toNat))
              (V := fun (_, _, _, _, _, _, k, ()) _ => 128 - k.toNat)
            · refine ⟨rfl, by decide, ?_, ?_, ?_⟩
              · change uHi.toNat * 2 ^ 64 + uLo.toNat = (uN * 2 ^ 0) % 2 ^ 128
                rw [Nat.pow_zero, Nat.mul_one, hUVal, Nat.mod_eq_of_lt (by omega)]
              · simpa using hdPosNat
              · change (0 * 2 ^ 64 + 0) * dN + (0 * 2 ^ 64 + 0) = uN / 2 ^ (128 - 0)
                simp only [Nat.zero_add, Nat.zero_mul, Nat.sub_zero]
                exact (Nat.div_eq_of_lt (by omega)).symm
            · rintro _Jw ⟨uLoC, uHiC, qLo, qHi, rLo, rHi, k, ⟨⟩⟩ _
                ⟨rfl, hkLe, hUInv, hRInv, hQInv⟩ _ih
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hkLt : k.toNat < 128 := by
                      rw [show (128 : BitVec 64).toNat = 128 from rfl] at hc; exact hc
                    have hBit : (uHiC >>> (63 : Nat)).toNat =
                        ((uN * 2 ^ k.toNat) % 2 ^ 128) / 2 ^ 127 := by
                      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                      have := uLoC.isLt; omega
                    have hBitLt : (uHiC >>> (63 : Nat)).toNat < 2 := by
                      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                      have := uHiC.isLt; omega
                    have hU' :
                        (((uHiC <<< (1 : Nat)) ||| (uLoC >>> (63 : Nat))).toNat * 2 ^ 64 +
                          (uLoC <<< (1 : Nat)).toNat) =
                        (uN * 2 ^ (k.toNat + 1)) % 2 ^ 128 := by
                      rw [vkst_u128_shl1_mod, hUInv,
                        show uN * 2 ^ (k.toNat + 1) = 2 * (uN * 2 ^ k.toNat) by
                          rw [Nat.pow_succ]; grind]
                      have hMod2 : (2 * ((uN * 2 ^ k.toNat) % 2 ^ 128)) % 2 ^ 128 =
                          (2 * (uN * 2 ^ k.toNat)) % 2 ^ 128 := by
                        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                      exact hMod2
                    have hRSmall : rHi.toNat < 2 ^ 63 := by omega
                    have hQSmall : qHi.toNat < 2 ^ 63 := by
                      have : (qHi.toNat * 2 ^ 64 + qLo.toNat) * dN ≤ uN := by
                        have := Nat.div_le_self uN (2 ^ (128 - k.toNat)); omega
                      have : qHi.toNat * 2 ^ 64 + qLo.toNat ≤ uN :=
                        Nat.le_trans (Nat.le_mul_of_pos_right _ hdPosNat) this
                      omega
                    have hR1 :
                        (((rHi <<< (1 : Nat)) ||| (rLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                          ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat) =
                        2 * (rHi.toNat * 2 ^ 64 + rLo.toNat) + (uHiC >>> (63 : Nat)).toNat := by
                      have hBOf : uHiC >>> (63 : Nat) =
                          BitVec.ofNat 64 (uHiC >>> (63 : Nat)).toNat := by
                        apply BitVec.eq_of_toNat_eq; rw [vkst_bv64_ofNat_toNat (by omega)]
                      conv => lhs; rw [hBOf]
                      exact vkst_u128_shl1_add rHi rLo _ hBitLt hRSmall
                    have hQ1 :
                        (((qHi <<< (1 : Nat)) ||| (qLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                          (qLo <<< (1 : Nat)).toNat) =
                        2 * (qHi.toNat * 2 ^ 64 + qLo.toNat) := by
                      have h0 : (qLo <<< (1 : Nat)) ||| BitVec.ofNat 64 0 = qLo <<< (1 : Nat) := by
                        apply BitVec.eq_of_toNat_eq; simp
                      have h := vkst_u128_shl1_add qHi qLo 0 (by decide) hQSmall
                      rw [h0, Nat.add_zero] at h; exact h
                    have hStepDiv := vkst_div_step_nat uN k.toNat hkLt
                    have hEq1 :
                        (((qHi <<< (1 : Nat)) ||| (qLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                          (qLo <<< (1 : Nat)).toNat) * dN +
                        (((rHi <<< (1 : Nat)) ||| (rLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                          ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat) =
                        uN / 2 ^ (128 - (k.toNat + 1)) := by
                      rw [hR1, hQ1, hBit, ← hStepDiv]; grind
                    have hR1Lt2d :
                        ((rHi <<< (1 : Nat)) ||| (rLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                          ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat < 2 * dN := by
                      rw [hR1]; omega
                    have hQ1LoEven : ((qLo <<< (1 : Nat)) ||| (1 : BitVec 64)).toNat =
                        (qLo <<< (1 : Nat)).toNat + 1 := by
                      have hE : (qLo <<< (1 : Nat)).toNat = 2 * (qLo.toNat % 2 ^ 63) := by
                        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]; omega
                      rw [BitVec.toNat_or, hE, show (1 : BitVec 64).toNat = 1 from rfl]
                      exact vkst_two_mul_or_one (qLo.toNat % 2 ^ 63)
                    apply wp_join_group (ts := [i64, i64, i64])
                      (P := fun (qLo', rLo', rHi', ()) ml3 => m = ml3 ∧
                        rHi'.toNat * 2 ^ 64 + rLo'.toNat < dN ∧
                        (((qHi <<< (1 : Nat)) ||| (qLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                          qLo'.toNat) * dN +
                          (rHi'.toNat * 2 ^ 64 + rLo'.toNat) =
                          uN / 2 ^ (128 - (k.toNat + 1)))
                    · rintro _Js ⟨qLo', rLo', rHi', ⟨⟩⟩ _ ⟨rfl, hRL', hQL'⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hk1 := vkst_bv64_add1_toNat (x := k) (by omega)
                          refine ⟨⟨rfl, by omega, by rw [hk1]; exact hU', hRL',
                            by rw [hk1]; exact hQL'⟩, by omega⟩
                    · intro _Js _hJs
                      apply wp_join_group (ts := [])
                        (P := fun () mlc => m = mlc ∧
                          dN ≤ ((rHi <<< (1 : Nat)) ||| (rLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                            ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat)
                      · rintro _Jc ⟨⟩ _ ⟨rfl, hGe⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_join_group (ts := [i64])
                              (P := fun (brw, ()) mlb => m = mlb ∧
                                brw.toNat =
                                  if ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat <
                                      (BitVec.ofNat 64 den.lo).toNat then 1 else 0)
                            · rintro _Jb ⟨brw, ⟨⟩⟩ _ ⟨rfl, hBrw⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hRSub := vkst_u128_sub_exact (hdValEq.symm ▸ hGe) hBrw
                                  rw [hdValEq] at hRSub
                                  refine ⟨rfl, by rw [hRSub]; omega, ?_⟩
                                  rw [hRSub, hQ1LoEven]; grind
                            · intro _Jb _hJb
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hlt : ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat
                                      <
                                        (BitVec.ofNat 64 den.lo).toNat := by
                                      rw [vkst_bv64_ofNat_toNat hdLo]
                                      rw [Nat.mod_eq_of_lt hdLo] at hc; exact hc
                                    exact ⟨rfl, by rw [ite_eq_left hlt]; rfl⟩
                                · ftactic =>
                                    have hnlt : ¬ ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 :
                                      Nat))).toNat <
                                        (BitVec.ofNat 64 den.lo).toNat := by
                                      rw [vkst_bv64_ofNat_toNat hdLo]
                                      rw [Nat.mod_eq_of_lt hdLo] at hc; exact hc
                                    exact ⟨rfl, by rw [ite_eq_right hnlt]; rfl⟩
                      · intro _Jc _hJc
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hle := vkst_u128_ge_of_hi_gt
                                (aLo := (rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat)))
                                (bLo := BitVec.ofNat 64 den.lo) hc
                              rw [hdValEq] at hle; exact ⟨rfl, hle⟩
                          · ftactic =>
                              rename_i _ hEqHi
                              have hEqN := congrArg BitVec.toNat hEqHi
                              have hgeLo : (BitVec.ofNat 64 den.lo).toNat ≤
                                  ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat := by
                                rw [vkst_bv64_ofNat_toNat hdLo]
                                rw [Nat.mod_eq_of_lt hdLo] at hc; omega
                              exact ⟨rfl, by rw [← hdValEq, hEqN]; omega⟩
                          · ftactic =>
                              rename_i _ hEqHi
                              have hEqN := congrArg BitVec.toNat hEqHi
                              have hltLo : ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat <
                                  (BitVec.ofNat 64 den.lo).toNat := by
                                rw [vkst_bv64_ofNat_toNat hdLo]
                                rw [Nat.mod_eq_of_lt hdLo] at hc; omega
                              have hlt : ((rHi <<< (1 : Nat)) ||| (rLo >>> (63 : Nat))).toNat * 2 ^
                                64 +
                                  ((rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat))).toNat < dN := by
                                rw [← hdValEq, hEqN]; exact Nat.add_lt_add_left hltLo _
                              exact ⟨rfl, hlt, hEq1⟩
                          · ftactic =>
                              rename_i hNgt
                              have hlt := vkst_u128_lt_of_hi_lt
                                (aLo := (rLo <<< (1 : Nat)) ||| (uHiC >>> (63 : Nat)))
                                (bLo := BitVec.ofNat 64 den.lo) hNgt hc
                              rw [hdValEq] at hlt; exact ⟨rfl, hlt, hEq1⟩
                · ftactic =>
                    have hk128 : k.toNat = 128 := by
                      rw [show (128 : BitVec 64).toNat = 128 from rfl] at hc; omega
                    rw [hk128, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hQInv
                    obtain ⟨hQEq, hREq⟩ := vkst_div_mod_unique hdPosNat hRInv hQInv
                    have hCapCheck :
                        (qHi ≠ 0#64 ∨ vkstDivCap < qLo.toNat) ↔ vkstDivCap < uN / dN := by
                      constructor
                      · rintro (hhi | hlo)
                        · have : 0 < qHi.toNat := Classical.byContradiction fun h0 =>
                            hhi (BitVec.eq_of_toNat_eq (by simp; omega))
                          unfold vkstDivCap; omega
                        · unfold vkstDivCap at hlo ⊢; omega
                      · intro hgt
                        by_cases hhi : qHi = 0#64
                        · right; rw [hhi, show (0#64 : BitVec 64).toNat = 0 from rfl] at hQEq
                          unfold vkstDivCap at hgt ⊢; omega
                        · left; exact hhi
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [])
                          (P := fun () mlc => m = mlc ∧ vkstDivCap < uN / dN)
                        · rintro _Jov ⟨⟩ _ ⟨rfl, hOv⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hNeg : nVal < 0 := Classical.byContradiction fun hn => by
                                  rw [ite_eq_right hn] at hc; exact hc rfl
                                have hRes : vkstDivRound128 nVal dVal = -vkstDivSentinel := by
                                  unfold vkstDivRound128; rw [huN, hdN]; simp [hOv, hNeg]
                                rw [hRes] at hHold; exact hHold.val
                            · ftactic =>
                                have hNn : ¬ (nVal < 0) := fun hn => by
                                  rw [ite_eq_left hn] at hc; exact absurd hc (by decide)
                                have hRes : vkstDivRound128 nVal dVal = vkstDivSentinel := by
                                  unfold vkstDivRound128; rw [huN, hdN]; simp [hOv, hNn]
                                rw [hRes] at hHold; exact hHold.val
                        · intro _Jov _hJov
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨rfl, hCapCheck.mp (Or.inl hc)⟩
                            · ftactic =>
                                exact ⟨rfl, hCapCheck.mp (Or.inr
                                  (by rw [show (8388608 : BitVec 64).toNat =
                                    vkstDivCap from rfl] at hc; exact hc))⟩
                            · ftactic =>
                                rename_i hQhi0
                                have hNoOv : ¬ (vkstDivCap < uN / dN) := by
                                  intro hgt
                                  rcases hCapCheck.mpr hgt with hhi | hlo
                                  · exact hhi hQhi0
                                  · exact hc hlo
                                have hQloEq : qLo.toNat = uN / dN := by
                                  rw [hQhi0, show (0 : BitVec 64).toNat = 0 from rfl] at hQEq
                                  omega
                                have hR2 :
                                    (((rHi <<< (1 : Nat)) ||| (rLo >>> (63 : Nat))).toNat * 2 ^ 64 +
                                      (rLo <<< (1 : Nat)).toNat) = 2 * (uN % dN) := by
                                  have h0 : (rLo <<< (1 : Nat)) ||| BitVec.ofNat 64 0 =
                                      rLo <<< (1 : Nat) := by
                                    apply BitVec.eq_of_toNat_eq; simp
                                  have h := vkst_u128_shl1_add rHi rLo 0 (by decide) (by omega)
                                  rw [h0, Nat.add_zero, hREq] at h; exact h
                                apply wp_join_group (ts := [i64])
                                  (P := fun (qFin, ()) mlr => m = mlr ∧
                                    qFin.toNat =
                                      (if dN ≤ 2 * (uN % dN) then uN / dN + 1 else uN / dN))
                                · rintro _Jr ⟨qFin, ⟨⟩⟩ _ ⟨rfl, hQFin⟩
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hNeg : nVal < 0 := Classical.byContradiction fun hn =>
                                          by
                                          rw [ite_eq_right hn] at hc; exact hc rfl
                                        have hEqRes : (0 : BitVec 64) - qFin =
                                            BitVec.ofInt 64 (vkstDivRound128 nVal dVal) := by
                                          have h1 : qFin = BitVec.ofInt 64 (qFin.toNat : Int) := by
                                            apply BitVec.eq_of_toNat_eq
                                            rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega)
                                              (by have := qFin.isLt; omega)]
                                            exact Int.toNat_natCast _
                                          rw [h1, vkst_bv64_neg_ofInt]
                                          congr 1; unfold vkstDivRound128; rw [huN, hdN]
                                          simp only [hNoOv, hNeg, ↓reduceIte]; omega
                                        rw [hEqRes]; exact hHold.val
                                    · ftactic =>
                                        have hNn : ¬ (nVal < 0) := fun hn => by
                                          rw [ite_eq_left hn] at hc; exact absurd hc (by decide)
                                        have hEqRes : qFin =
                                            BitVec.ofInt 64 (vkstDivRound128 nVal dVal) := by
                                          apply BitVec.eq_of_toNat_eq
                                          unfold vkstDivRound128; rw [huN, hdN]
                                          simp only [hNoOv, hNn, ↓reduceIte]
                                          have hQFinLt : qFin.toNat < 2 ^ 64 := qFin.isLt
                                          rw [hQFin, BitVec.toNat_ofInt,
                                            Int.emod_eq_of_lt (by omega) (by omega),
                                            Int.toNat_natCast]
                                        rw [hEqRes]; exact hHold.val
                                · intro _Jr _hJr
                                  have hInc : dN ≤ 2 * (uN % dN) →
                                      (qLo + (1 : BitVec 64)).toNat =
                                        if dN ≤ 2 * (uN % dN) then uN / dN + 1 else uN / dN :=
                                          fun hGe => by
                                    rw [ite_eq_left hGe,
                                      vkst_bv64_add1_toNat (by unfold vkstDivCap at hNoOv; omega),
                                        hQloEq]
                                  apply wp_join_group (ts := [])
                                    (P := fun () mlr => m = mlr ∧ dN ≤ 2 * (uN % dN))
                                  · rintro _Jinc ⟨⟩ _ ⟨rfl, hGe⟩
                                    sym => fsteps_nogrp; ftactic => exact ⟨rfl, hInc hGe⟩
                                  · intro _Jinc _hJinc
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨rfl, by
                                            rw [← hR2, ← hdValEq]
                                            exact vkst_u128_ge_of_hi_gt hc⟩
                                      · ftactic =>
                                          rename_i _ hEqHi
                                          have hEqN := congrArg BitVec.toNat hEqHi
                                          have hgeLo : (BitVec.ofNat 64 den.lo).toNat ≤
                                              (rLo <<< (1 : Nat)).toNat := by
                                            rw [vkst_bv64_ofNat_toNat hdLo]; omega
                                          exact ⟨rfl, by rw [← hR2, ← hdValEq, hEqN]; omega⟩
                                      · ftactic =>
                                          rename_i _ hEqHi
                                          have hEqN := congrArg BitVec.toNat hEqHi
                                          have hltLo : (rLo <<< (1 : Nat)).toNat <
                                              (BitVec.ofNat 64 den.lo).toNat := by
                                            rw [vkst_bv64_ofNat_toNat hdLo]; omega
                                          have hLt : ¬ (dN ≤ 2 * (uN % dN)) := by
                                            rw [← hR2, ← hdValEq, hEqN]; omega
                                          exact ⟨rfl, by rw [ite_eq_right hLt, hQloEq]⟩
                                      · ftactic =>
                                          rename_i hNgt
                                          have hLt : ¬ (dN ≤ 2 * (uN % dN)) := by
                                            have := vkst_u128_lt_of_hi_lt (aLo := rLo <<< (1 : Nat))
                                              (bLo := BitVec.ofNat 64 den.lo) hNgt hc
                                            rw [hR2, hdValEq] at this; omega
                                          exact ⟨rfl, by rw [ite_eq_right hLt, hQloEq]⟩
      · intro _Jneg _hJneg
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNegHi : num.hi < 0 := (vkst_bv64_slt_iff hnHi ⟨by decide, by decide⟩).mp hc
              have hNegVal : nVal < 0 := by unfold nVal vkabI128Val; omega
              apply wp_join_group (ts := [i64])
                (P := fun (c, ()) mlc => m = mlc ∧ c.toNat = if num.lo = 0 then 0 else 1)
              · rintro _Jc ⟨c, ⟨⟩⟩ _ ⟨rfl, hC⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨rfl, by rw [ite_eq_left hNegVal]; rfl, ?_⟩
                    exact huN ▸ vkst_i128_neg_abs_eq num c hnLo hnHi hNegHi hn1 hC
              · intro _Jc _hJc
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hNe0 : num.lo ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                      exact ⟨rfl, by rw [ite_eq_right hNe0]; rfl⟩
                  · ftactic =>
                      have hEq0 : num.lo = 0 := by
                        have := congrArg BitVec.toNat hc
                        rw [vkst_bv64_ofNat_toNat hnLo] at this; exact this
                      exact ⟨rfl, by rw [ite_eq_left hEq0]; rfl⟩
          · ftactic =>
              have hGeHi : 0 ≤ num.hi := by
                have hSlt0 : (BitVec.ofInt 64 num.hi).slt (BitVec.ofInt 64 0) = true ↔ num.hi < 0 :=
                  vkst_bv64_slt_iff hnHi ⟨by decide, by decide⟩
                have hF : (BitVec.ofInt 64 num.hi).slt (BitVec.ofInt 64 0) = false := hc
                have := mt hSlt0.mpr (by rw [hF]; decide); omega
              have hNnVal : ¬ (nVal < 0) := by unfold nVal vkabI128Val; omega
              refine ⟨rfl, by rw [ite_eq_right hNnVal]; rfl, ?_⟩
              exact huN ▸ vkst_i128_pos_abs_eq num hnLo hnHi hGeHi

#assert_std3 vkst_div_round_i128_wp

/-! ## 3. `isqrt64`, `floor_div_u64`, `check_surf`, & `i128_abs_le_tol` WP Proofs (`7`–`10`) -/

/-- 7. `brep_vkst_isqrt64`: exact constant-time 32-step floor integer square root. -/
public theorem vkst_isqrt64_wp (Γ : Env) :
    ∀ xs m Q X, vkstIsqrt64Spec xs m Q X → Func.wp Γ brep_vkst_isqrt64.body xs m Q X := by
  dsimp [brep_vkst_isqrt64, vkstIsqrt64Spec]
  rintro ⟨n, ⟨⟩⟩ m Q X hQ
  generalize hTgt : vkstIsqrt64 n.toNat = tgt at hQ
  have hInitLoop : vkstIsqrt64Loop 32 0 n.toNat 4611686018427387904 = tgt := by
    rw [← hTgt]; rfl
  have hPow31 : (4 : Nat) ^ 31 = 4611686018427387904 := by decide
  unfold Func.wp brep_vkst_isqrt64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply vkst_wp_while_nat (ts := [i64, i64, i64, i64])
        (I := fun (res, rem, bit, k, ()) ml =>
          ml = m ∧ k.toNat ≤ 32 ∧
          bit.toNat = (if k.toNat < 32 then 4 ^ (31 - k.toNat) else 0) ∧
          res.toNat + bit.toNat < 2 ^ 64 ∧
          vkstIsqrt64Loop (32 - k.toNat) res.toNat rem.toNat bit.toNat = tgt)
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
              dsimp only [vkstIsqrt64Loop, vkstIsqrt64Step] at hLoop
              have hT : (res + bit).toNat = res.toNat + bit.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hAddLt]
              have hShr1 : (res >>> (1 : Nat)).toNat = res.toNat / 2 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hShr2 : (bit >>> (2 : Nat)).toNat = bit.toNat / 4 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                vkst_bv64_add1_toNat (by omega)
              have hBit' : (bit >>> (2 : Nat)).toNat =
                  if (k + (1 : BitVec 64)).toNat < 32 then 4 ^ (31 - (k + (1 : BitVec 64)).toNat)
                  else 0 := by
                rw [hShr2, hk1, hBit, ite_eq_left hkLt]
                by_cases hk31 : k.toNat + 1 < 32
                · rw [ite_eq_left hk31]
                  have hExp : 31 - k.toNat = (31 - (k.toNat + 1)) + 1 := by omega
                  rw [hExp, Nat.pow_succ]; exact Nat.mul_div_left _ (by decide : 0 < 4)
                · rw [ite_eq_right hk31]; have : 31 - k.toNat = 0 := by omega
                  rw [this]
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
                      have hResLt := res.isLt
                      rw [hShr2, hRes']; split <;> omega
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
                      refine ⟨rfl, by rw [ite_eq_right hLt], by rw [ite_eq_right hLt, hShr1]⟩
          · ftactic =>
              have hkEq : k.toNat = 32 := by rw [h32] at hc; omega
              rw [hkEq] at hLoop; simp only [Nat.sub_self, vkstIsqrt64Loop] at hLoop
              have hEq : res = BitVec.ofNat 64 tgt := by
                apply BitVec.eq_of_toNat_eq
                rw [hLoop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hLoop]; exact res.isLt)]
              rw [hml, hEq]; exact hQ

#assert_std3 vkst_isqrt64_wp

/-- 8. `brep_vkst_floor_div_u64`: exact signed floor division (0 `sdiv` traps). -/
public theorem vkst_floor_div_u64_wp (Γ : Env) :
    ∀ xs m Q X, vkstFloorDivU64Spec xs m Q X → Func.wp Γ brep_vkst_floor_div_u64.body xs m Q X := by
  dsimp [brep_vkst_floor_div_u64, vkstFloorDivU64Spec]
  rintro ⟨num, den, ⟨⟩⟩ m Q X ⟨hDen1, hDen2, hNum1, hNum2, hQ⟩
  dsimp only at hDen1 hDen2 hNum1 hNum2 hQ
  have hDenNe : den ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; simp at this; omega
  unfold Func.wp brep_vkst_floor_div_u64_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hGe : 0 ≤ num.toInt := by simpa [BitVec.sle] using hc
        have hNumNat : num.toNat = num.toInt.toNat := by
          have := num.isLt
          rw [BitVec.toInt_eq_toNat_cond] at hGe ⊢; split at hGe <;> omega
        have hEq : num / den = BitVec.ofInt 64 (vkstFloorDivU64 num.toInt den.toNat) := by
          apply BitVec.eq_of_toNat_eq
          unfold vkstFloorDivU64; rw [ite_eq_left hGe, BitVec.toNat_udiv, hNumNat]
          have hOfNat : Int.ofNat (num.toInt.toNat / den.toNat) =
              ((num.toInt.toNat / den.toNat : Nat) : Int) := rfl
          have hDivLe : num.toInt.toNat / den.toNat < 2 ^ 64 := by
            have := Nat.div_le_self num.toInt.toNat den.toNat; omega
          rw [hOfNat, BitVec.toNat_ofInt,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hDivLe)]
          exact (Int.toNat_natCast _).symm
        exact hEq.symm ▸ hQ
    · ftactic =>
        have hLt : num.toInt < 0 := by
          rw [show (0 : BitVec 64) = 0#64 from rfl] at hc
          have := mt (BitVec.sle_iff_toInt_le (x := 0#64) (y := num)).mpr (by rw [hc]; decide)
          simpa using this
        have hMag : ((0 : BitVec 64) - num).toNat = (-num.toInt).toNat := by
          rw [show (0 : BitVec 64) - num = BitVec.ofInt 64 (-num.toInt) by
            conv => lhs; rw [← BitVec.ofInt_toInt (x := num)]
            exact vkst_bv64_neg_ofInt num.toInt]
          rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
        have hAdd : ((0 : BitVec 64) - num + den - 1#64).toNat =
            (-num.toInt).toNat + den.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le, BitVec.toNat_add, hMag,
            Nat.mod_eq_of_lt (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl]
          rw [BitVec.le_def, BitVec.toNat_add, hMag, Nat.mod_eq_of_lt (by omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
        have hDiv : (((0 : BitVec 64) - num + den - 1#64) / den).toNat =
            ((-num.toInt).toNat + den.toNat - 1) / den.toNat := by
          rw [BitVec.toNat_udiv, hAdd]
        have hEq : (0 : BitVec 64) - ((0 : BitVec 64) - num + den - 1#64) / den =
            BitVec.ofInt 64 (vkstFloorDivU64 num.toInt den.toNat) := by
          unfold vkstFloorDivU64; rw [ite_eq_right (by omega : ¬ (0 ≤ num.toInt))]
          have hq : ((0 : BitVec 64) - num + den - 1#64) / den =
              BitVec.ofInt 64 ((((-num.toInt).toNat + den.toNat - 1) / den.toNat : Nat) : Int) := by
            apply BitVec.eq_of_toNat_eq
            rw [hDiv, BitVec.toNat_ofInt,
              Int.emod_eq_of_lt (by omega) (by
                have := Nat.div_le_self ((-num.toInt).toNat + den.toNat - 1) den.toNat; omega),
              Int.toNat_natCast]
          rw [hq, vkst_bv64_neg_ofInt]; rfl
        exact hEq.symm ▸ hQ

#assert_std3 vkst_floor_div_u64_wp

private theorem vkst_check_surf_orth_of_bv {s : VkabSurfModel}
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
  have hIn64 : ∀ {v B : Int}, -B ≤ v ∧ v ≤ B → B ≤ 2 ^ 62 → vkstInI64 v := fun h hB => by
    constructor <;> omega
  have hscB : -1024 ≤ scI ∧ scI ≤ 1024 := by dsimp only [scI]; omega
  have hs2B := vkcb_surf_prod_bound hscB hscB
  have hs3B := vkcb_surf_prod_bound hs2B hscB
  have hdot : ∀ a1 a2 a3 b1 b2 b3 : Int,
      vkabInFrame a1 → vkabInFrame a2 → vkabInFrame a3 →
      vkabInFrame b1 → vkabInFrame b2 → vkabInFrame b3 →
      -(3 * 1048576) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * 1048576 := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
    unfold vkabInFrame vkabFrameScaleMaxI at ha1 ha2 ha3 hb1 hb2 hb3
    have := vkcb_surf_prod_bound ha1 hb1; have := vkcb_surf_prod_bound ha2 hb2
    have := vkcb_surf_prod_bound ha3 hb3; omega
  have huuB := hdot _ _ _ _ _ _ huxB huyB huzB huxB huyB huzB
  have hvvB := hdot _ _ _ _ _ _ hvxB hvyB hvzB hvxB hvyB hvzB
  have hwwB := hdot _ _ _ _ _ _ hwxB hwyB hwzB hwxB hwyB hwzB
  have huvB := hdot _ _ _ _ _ _ huxB huyB huzB hvxB hvyB hvzB
  have hvwB := hdot _ _ _ _ _ _ hvxB hvyB hvzB hwxB hwyB hwzB
  have hwuB := hdot _ _ _ _ _ _ hwxB hwyB hwzB huxB huyB huzB
  have hdetB : -(6 * 1073741824) ≤
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ∧
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ≤ 6 * 1073741824 := by
    unfold vkabInFrame vkabFrameScaleMaxI at huxB huyB huzB hvxB hvyB hvzB hwxB hwyB hwzB
    have := vkcb_surf_prod_bound huyB hvzB; have := vkcb_surf_prod_bound huzB hvyB
    have := vkcb_surf_prod_bound huzB hvxB; have := vkcb_surf_prod_bound huxB hvzB
    have := vkcb_surf_prod_bound huxB hvyB; have := vkcb_surf_prod_bound huyB hvxB
    have := vkcb_surf_prod_bound (a := s.uy * s.vz - s.uz * s.vy) (A := 2 * 1048576) (by omega) hwxB
    have := vkcb_surf_prod_bound (a := s.uz * s.vx - s.ux * s.vz) (A := 2 * 1048576) (by omega) hwyB
    have := vkcb_surf_prod_bound (a := s.ux * s.vy - s.uy * s.vx) (A := 2 * 1048576) (by omega) hwzB
    omega
  rw [hscEq] at huuE hvvE hwwE hdetE
  rw [h0Eq] at huvE hvwE hwuE
  simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add] at huuE hvvE hwwE huvE hvwE hwuE
  simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add, vkst_bv64_ofInt_sub_eq] at hdetE
  exact
    ⟨(vkst_bv64_ofInt_eq_iff (hIn64 huuB (by decide)) (hIn64 hs2B (by decide))).mp huuE,
     (vkst_bv64_ofInt_eq_iff (hIn64 hvvB (by decide)) (hIn64 hs2B (by decide))).mp hvvE,
     (vkst_bv64_ofInt_eq_iff (hIn64 hwwB (by decide)) (hIn64 hs2B (by decide))).mp hwwE,
     (vkst_bv64_ofInt_eq_iff (hIn64 huvB (by decide)) ⟨by decide, by decide⟩).mp huvE,
     (vkst_bv64_ofInt_eq_iff (hIn64 hvwB (by decide)) ⟨by decide, by decide⟩).mp hvwE,
     (vkst_bv64_ofInt_eq_iff (hIn64 hwuB (by decide)) ⟨by decide, by decide⟩).mp hwuE,
     (vkst_bv64_ofInt_eq_iff (hIn64 hdetB (by decide)) (hIn64 hs3B (by decide))).mp hdetE⟩

private theorem vkst_check_surf_radii_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {s : VkabSurfModel}
    (hkZ : (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)).toNat = s.kind)
    (hr1R : vkstInI64 s.r1) (hr2R : vkstInI64 s.r2)
    (hF3 : VkstHold (¬ VkabSurfValid s → Q (3#64, ()) m))
    (hCsOk : VkstHold (
      ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
      (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
      (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
      Q (1#64, ()) m)) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                          args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                   Arg.imm 4, ()) } fun p =>
              Expr.jnz (Arg.var p.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 s.r2), Arg.imm 0, ()) } fun p1 =>
                 Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm 3, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sge i64 .bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 s.r2),
                                         Arg.var (BitVec.ofInt 64 s.r1), ()) } fun p2 =>
                    Expr.jnz (Arg.var p2.1) (Expr.ret (Arg.imm 3, ()))
                      (Expr.ret (Arg.imm 1, ()))))
                (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
            (fun Js2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                          args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                   Arg.imm 2, ()) } fun p =>
              Expr.jnz (Arg.var p.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 s.r1), Arg.imm 0, ()) } fun p1 =>
                 Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm 3, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 s.r2), Arg.imm 0, ()) } fun p2 =>
                    Expr.jnz (Arg.var p2.1) (Expr.ret (Arg.imm 3, ()))
                      (Expr.jump Js2.1 ())))
                (Expr.jump Js2.1 ()))) Blocks.nil)
        (fun Js1 =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 s.r1), Arg.imm 0, ()) } fun p =>
              Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 3, ()))
                (Expr.jump Js1.1 ())) Blocks.nil)
            (fun Jcs =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                          args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                   Arg.imm 1, ()) } fun p =>
              Expr.jnz (Arg.var p.1) (Expr.jump Jcs.1 ())
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                             args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                      Arg.imm 3, ()) } fun p2 =>
                 Expr.jnz (Arg.var p2.1) (Expr.jump Jcs.1 ())
                   (Expr.jump Js1.1 ()))))) m := by
  have hr1Le : (BitVec.ofInt 64 s.r1).sle (0 : BitVec 64) = true ↔ s.r1 ≤ 0 := by
    rw [BitVec.sle_iff_toInt_le, vkst_bv64_ofInt_toInt hr1R]; rfl
  have hr2Le : (BitVec.ofInt 64 s.r2).sle (0 : BitVec 64) = true ↔ s.r2 ≤ 0 := by
    rw [BitVec.sle_iff_toInt_le, vkst_bv64_ofInt_toInt hr2R]; rfl
  have hr2Ge : (BitVec.ofInt 64 s.r1).sle (BitVec.ofInt 64 s.r2) = true ↔ s.r1 ≤ s.r2 := by
    rw [BitVec.sle_iff_toInt_le, vkst_bv64_ofInt_toInt hr1R, vkst_bv64_ofInt_toInt hr2R]
  have hKindVal : ∀ n : Nat, n < 2 ^ 64 →
      ((BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 n) ↔ s.kind = n) := by
    intro n hn
    exact ⟨fun h => by have := congrArg BitVec.toNat h; rw [hkZ,
      vkst_bv64_ofNat_toNat hn] at this; exact this,
           fun h => BitVec.eq_of_toNat_eq (by rw [hkZ, vkst_bv64_ofNat_toNat hn, h])⟩
  apply wp_join_group (ts := [])
    (P := fun () ml => m = ml ∧ ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1))
  · rintro _J1 ⟨⟩ _ ⟨rfl, hCylSph⟩
    apply wp_join_group (ts := [])
      (P := fun () ml => m = ml ∧ (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2))
    · rintro _J2 ⟨⟩ _ ⟨rfl, hCone⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i hkt
            have hTor : s.kind = vkabSurfTorus := (hKindVal 4 (by decide)).mp hkt
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTor).1
              have := hr2Le.mp hc; omega
        · ftactic =>
            rename_i hkt _
            have hTor : s.kind = vkabSurfTorus := (hKindVal 4 (by decide)).mp hkt
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTor).2
              have := hr2Ge.mp hc; omega
        · ftactic =>
            rename_i hkt h2f
            have hTor : s.kind = vkabSurfTorus := (hKindVal 4 (by decide)).mp hkt
            have h2p : 0 < s.r2 := by have := mt hr2Le.mpr (by rw [h2f]; decide); omega
            have hlt : s.r2 < s.r1 := by have := mt hr2Ge.mpr (by rw [hc]; decide); omega
            exact hCsOk.val hCylSph hCone (fun _ => ⟨h2p, hlt⟩)
        · ftactic =>
            have hNt : s.kind ≠ vkabSurfTorus := fun h => hc ((hKindVal 4 (by decide)).mpr h)
            exact hCsOk.val hCylSph hCone (fun h => absurd h hNt)
    · intro _J2 _hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i hkc
            have hCo : s.kind = vkabSurfCone := (hKindVal 2 (by decide)).mp hkc
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCo).1
              have := hr1Le.mp hc; omega
        · ftactic =>
            rename_i hkc _
            have hCo : s.kind = vkabSurfCone := (hKindVal 2 (by decide)).mp hkc
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCo).2
              have := hr2Le.mp hc; omega
        · ftactic =>
            rename_i hkc h1f
            have h1p : 0 < s.r1 := by have := mt hr1Le.mpr (by rw [h1f]; decide); omega
            have h2p : 0 < s.r2 := by have := mt hr2Le.mpr (by rw [hc]; decide); omega
            exact ⟨rfl, fun _ => ⟨h1p, h2p⟩⟩
        · ftactic =>
            have hNc : s.kind ≠ vkabSurfCone := fun h => hc ((hKindVal 2 (by decide)).mpr h)
            exact ⟨rfl, fun h => absurd h hNc⟩
  · intro _J1 _hJ1
    apply wp_join_group (ts := [])
      (P := fun () ml => m = ml ∧ (s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere))
    · rintro _Jcs ⟨⟩ _ ⟨rfl, hcs⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hF3.val fun h => by
              have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcs
              have := hr1Le.mp hc; omega
        · ftactic =>
            have h1p : 0 < s.r1 := by have := mt hr1Le.mpr (by rw [hc]; decide); omega
            exact ⟨rfl, fun _ => h1p⟩
    · intro _Jcs _hJcs
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, Or.inl ((hKindVal 1 (by decide)).mp hc)⟩
        · ftactic => exact ⟨rfl, Or.inr ((hKindVal 3 (by decide)).mp hc)⟩
        · ftactic =>
            rename_i hne1
            exact ⟨rfl, fun h => h.elim
              (fun h1 => absurd ((hKindVal 1 (by decide)).mpr h1) hne1)
              (fun h3 => absurd ((hKindVal 3 (by decide)).mpr h3) hc)⟩

/-- 9. `brep_vkst_check_surf`: fail-closed validator for 128-byte `BrepVkabSurf`. -/
public theorem vkst_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, vkstCheckSurfSpec xs m Q X → Func.wp Γ brep_vkst_check_surf.body xs m Q X := by
  dsimp [brep_vkst_check_surf, vkstCheckSurfSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X hPre
  by_cases h0 : sPtr = 0#64
  · subst h0; simp only [↓reduceIte] at hPre
    unfold Func.wp brep_vkst_check_surf_body; sym => fsteps_nogrp
  · simp only [h0, ↓reduceIte] at hPre
    obtain ⟨s, hS, hQ⟩ := hPre
    have hHold : VkstHold (∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkstErrDegenerate) →
        (rc = 1#64 ↔ VkabSurfValid s) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : VkstHold (¬ VkabSurfValid s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (Or.inr rfl)
        (vkcb_fail_iff (k := 3) (by decide) (by decide) hN)⟩
    rcases hS with ⟨⟨hid32, hk32, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR,
        hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hr1R, hr2R⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkst_bv32_zext64_toNat s.kind hk32
    have hscN := vkst_bv64_ofNat_toNat hsc64
    unfold Func.wp brep_vkst_check_surf_body
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply vkst_wp_load32 lk
          fsteps_nogrp; ftactic => apply vkst_wp_load64 lsc
          fsteps_nogrp
          · ftactic =>
              exact hF3.val fun h => by have := h.2.1; unfold vkabSurfTorus at this; omega
          · ftactic =>
              exact hF3.val fun h => by
                have hsc0 : s.frameScale = 0 := by
                  have := congrArg BitVec.toNat hc; rw [hscN] at this; exact this
                have := h.2.2.1; omega
          · ftactic =>
              exact hF3.val fun h => by
                have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
                rw [h1024] at hc
                have := h.2.2.2.1; unfold vkabFrameScaleMax at this; omega
          · ftactic =>
              rename_i _ hkOk hscNe0
              have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
              rw [h1024] at hc
              have hkLe : s.kind ≤ vkabSurfTorus := by unfold vkabSurfTorus; omega
              have hscLo : 1 ≤ s.frameScale := by
                have hsc0 : s.frameScale ≠ 0 := fun hz => hscNe0 (by rw [hz]; rfl)
                omega
              have hscHi : s.frameScale ≤ vkabFrameScaleMax := by
                unfold vkabFrameScaleMax; omega
              clear lk lsc hscN hkOk hscNe0 hc h1024
              sym =>
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lcx
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lcy
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lcz
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkst_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkst_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lr1
                fsteps_nogrp; ftactic => apply vkst_wp_load64 lr2
                fsteps_nogrp
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail huzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail hvxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkst_bv64_shift_fail hvyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkst_bv64_shift_fail hvzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkst_bv64_shift_fail hwxR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkst_bv64_shift_fail hwyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkst_bv64_shift_fail hwzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkst_bv64_shift_fail hr1R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkst_bv64_shift_fail hr2R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add,
                      vkst_bv64_ofInt_sub_eq] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i hcxO hcyO hczO huxO huyO huzO hvxO hvyO hvzO hwxO hwyO hwzO
                      hr1O hr2O huuE hvvE hwwE huvE hvwE hwuE
                    have hcxB : vkabInCoord s.cx :=
                      vkst_bv64_shift_ok hcxR (B := 16384) (by decide) hcxO
                    have hcyB : vkabInCoord s.cy :=
                      vkst_bv64_shift_ok hcyR (B := 16384) (by decide) hcyO
                    have hczB : vkabInCoord s.cz :=
                      vkst_bv64_shift_ok hczR (B := 16384) (by decide) hczO
                    have huxB : vkabInFrame s.ux :=
                      vkst_bv64_shift_ok huxR (B := 1024) (by decide) huxO
                    have huyB : vkabInFrame s.uy :=
                      vkst_bv64_shift_ok huyR (B := 1024) (by decide) huyO
                    have huzB : vkabInFrame s.uz :=
                      vkst_bv64_shift_ok huzR (B := 1024) (by decide) huzO
                    have hvxB : vkabInFrame s.vx :=
                      vkst_bv64_shift_ok hvxR (B := 1024) (by decide) hvxO
                    have hvyB : vkabInFrame s.vy :=
                      vkst_bv64_shift_ok hvyR (B := 1024) (by decide) hvyO
                    have hvzB : vkabInFrame s.vz :=
                      vkst_bv64_shift_ok hvzR (B := 1024) (by decide) hvzO
                    have hwxB : vkabInFrame s.wx :=
                      vkst_bv64_shift_ok hwxR (B := 1024) (by decide) hwxO
                    have hwyB : vkabInFrame s.wy :=
                      vkst_bv64_shift_ok hwyR (B := 1024) (by decide) hwyO
                    have hwzB : vkabInFrame s.wz :=
                      vkst_bv64_shift_ok hwzR (B := 1024) (by decide) hwzO
                    have hr1B : vkabInCoord s.r1 :=
                      vkst_bv64_shift_ok hr1R (B := 16384) (by decide) hr1O
                    have hr2B : vkabInCoord s.r2 :=
                      vkst_bv64_shift_ok hr2R (B := 16384) (by decide) hr2O
                    have hOrth := vkst_check_surf_orth_of_bv hscHi huxB huyB huzB hvxB hvyB hvzB
                      hwxB hwyB hwzB huuE hvvE hwwE huvE hvwE hwuE hc
                    exact vkst_check_surf_radii_wp hkZ hr1R hr2R hF3
                      ⟨fun hCyl hCone hTor =>
                        hHold.val 1#64 (Or.inl rfl)
                          ⟨fun _ => ⟨hid32, hkLe, hscLo, hscHi, hcxB, hcyB, hczB,
                            huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB, hr1B, hr2B,
                            hOrth.1, hOrth.2.1, hOrth.2.2.1, hOrth.2.2.2.1, hOrth.2.2.2.2.1,
                            hOrth.2.2.2.2.2.1, hOrth.2.2.2.2.2.2, hCyl, hCone, hTor⟩,
                           fun _ => rfl⟩⟩

#assert_std3 vkst_check_surf_wp

/-- 10. `brep_vkst_i128_abs_le_tol`: exact 128-bit residual tolerance predicate. -/
public theorem vkst_i128_abs_le_tol_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkst_umul64_hi" vkstUmul64HiSpec) :
    ∀ xs m Q X, vkstI128AbsLeTolSpec xs m Q X → Func.wp Γ brep_vkst_i128_abs_le_tol.body xs m Q X :=
      by
  dsimp [brep_vkst_i128_abs_le_tol, vkstI128AbsLeTolSpec]
  rintro ⟨pVal, qScale, tolNum, tolDen, ⟨⟩⟩ m Q X
    ⟨v, ⟨hvLo, hvHi, lLo, lHi⟩, hv1, hv2, hqs1, hqs2, htn, htd1, htd2, hQ⟩
  dsimp only at hv1 hv2 hqs1 hqs2 htn htd1 htd2 hQ
  let val := vkabI128Val v
  have hRhsLt : tolNum.toNat * qScale.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul htn hqs2; dsimp only [vkstMaxTol] at this; omega
  have hRhsEq : (tolNum * qScale).toNat = tolNum.toNat * qScale.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hRhsLt]
  have hHold : VkstHold (Q (BitVec.ofNat 64
      (if vkstAbsLeTolB val qScale.toNat tolNum.toNat tolDen.toNat then 1 else 0), ()) m) := ⟨hQ⟩
  clear hQ
  unfold Func.wp brep_vkst_i128_abs_le_tol_body
  sym =>
    fsteps_nogrp; ftactic => apply vkst_wp_load64 lLo
    fsteps_nogrp; ftactic => apply vkst_wp_load64 lHi
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64, i64])
        (P := fun (alo, ahi, ()) ml => ml = m ∧ ahi.toNat * 2 ^ 64 + alo.toNat = val.natAbs)
      · rintro _Ja ⟨alo, ahi, ⟨⟩⟩ ml ⟨rfl, hAbs⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hAhiPos : 0 < ahi.toNat := Classical.byContradiction fun h0 =>
                hc (BitVec.eq_of_toNat_eq (by simp; omega))
              have hF : vkstAbsLeTolB val qScale.toNat tolNum.toNat tolDen.toNat = false := by
                unfold vkstAbsLeTolB; apply decide_eq_false
                have : 2 ^ 64 ≤ val.natAbs := by omega
                have : val.natAbs ≤ val.natAbs * tolDen.toNat := Nat.le_mul_of_pos_right _ htd1
                omega
              rw [hF] at hHold; exact hHold.val
          · ftactic =>
              rename_i hAhi0
              have hAloVal : alo.toNat = val.natAbs := by
                rw [hAhi0, show (0 : BitVec 64).toNat = 0 from rfl] at hAbs; omega
              have hGt : tolNum.toNat * qScale.toNat < val.natAbs := by
                rw [Nat.mod_eq_of_lt hRhsLt, hAloVal] at hc; exact hc
              have hF : vkstAbsLeTolB val qScale.toNat tolNum.toNat tolDen.toNat = false := by
                unfold vkstAbsLeTolB; apply decide_eq_false
                have : val.natAbs ≤ val.natAbs * tolDen.toNat := Nat.le_mul_of_pos_right _ htd1
                omega
              rw [hF] at hHold; exact hHold.val
          · ftactic =>
              rename_i hAhi0
              have hAloVal : alo.toNat = val.natAbs := by
                rw [hAhi0, show (0 : BitVec 64).toNat = 0 from rfl] at hAbs; omega
              apply wp_call_of_spec; apply hUmul
              dsimp only [vals, Arg.val, vkstUmul64HiSpec]
              have hUmLt : vkstUmul64Hi alo.toNat tolDen.toNat < 2 ^ 64 :=
                (vkst_umul64_hi_exact alo.toNat tolDen.toNat alo.isLt tolDen.isLt).1 ▸
                  (vkst_umul64_hi_exact alo.toNat tolDen.toNat alo.isLt tolDen.isLt).2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hHiPos : 0 < vkstUmul64Hi alo.toNat tolDen.toNat :=
                      Classical.byContradiction fun h0 =>
                        hc (BitVec.eq_of_toNat_eq (by
                          rw [vkst_bv64_ofNat_toNat hUmLt]; simp; omega))
                    have hF : vkstAbsLeTolB val qScale.toNat tolNum.toNat tolDen.toNat = false := by
                      unfold vkstAbsLeTolB; apply decide_eq_false
                      unfold vkstUmul64Hi at hHiPos
                      have : 2 ^ 64 ≤ alo.toNat * tolDen.toNat := by omega
                      rw [hAloVal] at this; omega
                    rw [hF] at hHold; exact hHold.val
                · ftactic =>
                    rename_i hUm0
                    have hNoWrap : alo.toNat * tolDen.toNat < 2 ^ 64 := by
                      have h0 : vkstUmul64Hi alo.toNat tolDen.toNat = 0 := by
                        have := congrArg BitVec.toNat hUm0
                        rw [vkst_bv64_ofNat_toNat hUmLt] at this; exact this
                      unfold vkstUmul64Hi at h0; omega
                    have hF : vkstAbsLeTolB val qScale.toNat tolNum.toNat tolDen.toNat = false := by
                      unfold vkstAbsLeTolB; apply decide_eq_false
                      rw [Nat.mod_eq_of_lt hRhsLt, Nat.mod_eq_of_lt hNoWrap, hAloVal] at hc; omega
                    rw [hF] at hHold; exact hHold.val
                · ftactic =>
                    rename_i hUm0
                    have hNoWrap : alo.toNat * tolDen.toNat < 2 ^ 64 := by
                      have h0 : vkstUmul64Hi alo.toNat tolDen.toNat = 0 := by
                        have := congrArg BitVec.toNat hUm0
                        rw [vkst_bv64_ofNat_toNat hUmLt] at this; exact this
                      unfold vkstUmul64Hi at h0; omega
                    have hT : vkstAbsLeTolB val qScale.toNat tolNum.toNat tolDen.toNat = true := by
                      unfold vkstAbsLeTolB; apply decide_eq_true
                      rw [Nat.mod_eq_of_lt hRhsLt, Nat.mod_eq_of_lt hNoWrap, hAloVal] at hc; omega
                    rw [hT] at hHold; exact hHold.val
      · intro _Ja _hJa
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNegHi : v.hi < 0 := (vkst_bv64_slt_iff hvHi ⟨by decide, by decide⟩).mp hc
              apply wp_join_group (ts := [i64])
                (P := fun (c, ()) mlc => mlc = m ∧ c.toNat = if v.lo = 0 then 0 else 1)
              · rintro _Jc ⟨c, ⟨⟩⟩ mlc ⟨rfl, hC⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨rfl, ?_⟩
                    have hLoN : ((0 : BitVec 64) - BitVec.ofNat 64 v.lo).toNat =
                        if v.lo = 0 then 0 else 2 ^ 64 - v.lo := by
                      rw [BitVec.toNat_sub, vkst_bv64_ofNat_toNat hvLo]
                      by_cases h0 : v.lo = 0 <;> simp [h0] <;> omega
                    have hHiN : ((0 : BitVec 64) - BitVec.ofInt 64 v.hi - c).toNat =
                        (-v.hi).toNat - if v.lo = 0 then 0 else 1 := by
                      have hNegH : ((0 : BitVec 64) - BitVec.ofInt 64 v.hi).toNat = (-v.hi).toNat :=
                        by
                        rw [vkst_bv64_neg_ofInt, BitVec.toNat_ofInt,
                          Int.emod_eq_of_lt (by omega) (by omega)]
                      rw [BitVec.toNat_sub_of_le (by
                          rw [BitVec.le_def, hNegH, hC]; split <;> omega),
                        hNegH, hC]
                    change ((0 : BitVec 64) - BitVec.ofInt 64 v.hi - c).toNat * 2 ^ 64 +
                        ((0 : BitVec 64) - BitVec.ofNat 64 v.lo).toNat = val.natAbs
                    rw [hHiN, hLoN]; unfold val vkabI128Val
                    by_cases h0 : v.lo = 0 <;> simp [h0] <;> omega
              · intro _Jc _hJc
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hNe0 : v.lo ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                      exact ⟨rfl, by rw [ite_eq_right hNe0]; rfl⟩
                  · ftactic =>
                      have hEq0 : v.lo = 0 := by
                        have := congrArg BitVec.toNat hc
                        rw [vkst_bv64_ofNat_toNat hvLo] at this; exact this
                      exact ⟨rfl, by rw [ite_eq_left hEq0]; rfl⟩
          · ftactic =>
              have hGeHi : 0 ≤ v.hi := by
                have hSlt0 : (BitVec.ofInt 64 v.hi).slt (BitVec.ofInt 64 0) = true ↔ v.hi < 0 :=
                  vkst_bv64_slt_iff hvHi ⟨by decide, by decide⟩
                have hF : (BitVec.ofInt 64 v.hi).slt (BitVec.ofInt 64 0) = false := hc
                have := mt hSlt0.mpr (by rw [hF]; decide); omega
              refine ⟨rfl, ?_⟩
              have hHiN : (BitVec.ofInt 64 v.hi).toNat = v.hi.toNat := by
                rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
              rw [hHiN, vkst_bv64_ofNat_toNat hvLo]; unfold val vkabI128Val; omega

#assert_std3 vkst_i128_abs_le_tol_wp

end LeanQbe.T.Examples.BRep.Proofs
