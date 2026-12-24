/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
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
# FrameCalc V2.10 Group-1 Core WP Proofs (`1`–`6`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, strict `vkCad3d*` / `VkCad3d*` prefix)
WP proofs for Group 1 core functions (`1`–`6`) plus shared Tier-1 separation-logic & BitVec kit:
1. `vkCad3d_umul64_hi_wp`
2. `vkCad3d_mul128_hi_wp`
3. `vkCad3d_cmp_mul128_wp`
4. `vkCad3d_check_surf_wp`
5. `vkCad3d_eval_surf_sign_q_wp`
6. `vkCad3d_classify_csg_q_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Tier-1 Load/Store, BitVec, & Array/Slot Separation-Logic Kit (`vkCad3d*`) -/

/-- Opaque postcondition holder preventing `fsteps_nogrp` from eagerly applying `Q`. -/
public structure VkCad3dHold (P : Prop) : Prop where
  val : P

public theorem vkCad3d_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkCad3d_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkCad3d_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkCad3d_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkCad3d_wp_store32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkCad3d_wp_store32_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v.val)) :
    wp Γ Q X (Expr.store (t := i32) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkCad3d_loadVal_cell32 {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell (t := i32) a v ⋆ R) m) : loadVal m i32 a = some v :=
  loadVal_cell (t := i32) (by decide) h

public theorem vkCad3d_store_cell32 {a : BitVec 64} {v0 : BitVec 32} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell (t := i32) a v0 ⋆ R) m) :
    storeOk m i32 a ∧ (cell (t := i32) a v ⋆ R) (storeMem m i32 a v) :=
  store_cell (t := i32) v (by decide) h

public theorem vkCad3d_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem vkCad3d_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkCad3d_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkCad3d_bv64_mul_off (base i : BitVec 64) (stride : Nat) :
    base + i * BitVec.ofNat 64 stride = base + BitVec.ofNat 64 (stride * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

public theorem vkCad3d_ptr_stride_succ (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 (s * k) + BitVec.ofNat 64 s =
      base + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

public theorem vkCad3d_bv64_ofInt_toInt {v : Int} (hv : vkCad3dInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkCad3d_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkCad3d_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkCad3d_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem vkCad3d_bv64_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v)
  rw [vkCad3d_bv64_ofInt_sub, Int.zero_sub]

public theorem vkCad3d_bv64_ofInt_eq_iff {a b : Int}
    (ha : vkCad3dInI64 a) (hb : vkCad3dInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [vkCad3d_bv64_ofInt_toInt ha, vkCad3d_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem vkCad3d_bv64_slt_iff {a b : Int} (ha : vkCad3dInI64 a) (hb : vkCad3dInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt, decide_eq_true_eq, vkCad3d_bv64_ofInt_toInt ha, vkCad3d_bv64_ofInt_toInt hb]

public theorem vkCad3d_bv64_slt_false {a b : Int} (ha : vkCad3dInI64 a) (hb : vkCad3dInI64 b)
    (h : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false) : ¬ a < b :=
  fun hlt => by rw [(vkCad3d_bv64_slt_iff ha hb).mpr hlt] at h; cases h

public theorem vkCad3d_bv64_sle_iff {a b : Int} (ha : vkCad3dInI64 a) (hb : vkCad3dInI64 b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle, decide_eq_true_eq, vkCad3d_bv64_ofInt_toInt ha, vkCad3d_bv64_ofInt_toInt hb]

public theorem vkCad3d_bv64_shift_le_iff {v : Int} (hv : vkCad3dInI64 v) {B : Nat}
    (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkCad3d_bv64_ofInt_toInt hv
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

public theorem vkCad3d_bv64_shift_ok {v : Int} (hv : vkCad3dInI64 v) {B : Nat}
    (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega)] at h
  exact (vkCad3d_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem vkCad3d_bv64_shift_fail {v : Int} (hv : vkCad3dInI64 v) {B : Nat}
    (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((vkCad3d_bv64_shift_le_iff hv hB).mpr hb) h

public theorem vkCad3d_fail_iff {P : Prop} {k : Nat} (hk : k ≠ 1) (hk64 : k < 2 ^ 64)
    (hN : ¬ P) : BitVec.ofNat 64 k = 1#64 ↔ P :=
  ⟨fun h => absurd (by have := congrArg BitVec.toNat h
                       rw [vkCad3d_bv64_ofNat_toNat hk64] at this; exact this) hk,
   fun h => absurd h hN⟩

public theorem vkCad3d_word64Slots_append (base : BitVec 64) (a b : Nat) :
    VkCad3dWord64Slots base (a + b) =
      (VkCad3dWord64Slots base a ⋆
       VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkCad3dWord64Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkCad3dWord64Slots]
    rw [ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * k) =
        base + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkCad3d_word64Slots_of_array64 {base : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base ws ⋆ R) m) :
    (VkCad3dWord64Slots base ws.length ⋆ R) m := by
  induction ws generalizing base m R with
  | nil => simpa [array64, VkCad3dWord64Slots] using hm
  | cons w rest ih =>
    simp only [array64, List.length_cons, VkCad3dWord64Slots] at hm ⊢
    have h1 := ih (base := base + 8#64) (R := cell64 base w ⋆ R)
      (by have h8 : (8 : BitVec 64) = 8#64 := rfl; rw [h8] at hm; fperm hm)
    obtain ⟨m1, m2, hu, hdj, hC, hRest⟩ := sep_iff.mp (fperm% h1 :
      (cell64 base w ⋆ (VkCad3dWord64Slots (base + 8#64) rest.length ⋆ R)) m)
    have hEx : ((fun mx => ∃ v : BitVec 64, cell64 base v mx) ⋆
        (VkCad3dWord64Slots (base + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hRest⟩
    fperm hEx

public theorem vkCad3d_word64Slots_join {base : BitVec 64} {ws : List (BitVec 64)} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆
      VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * ws.length)) rem ⋆ R) m) :
    (VkCad3dWord64Slots base (ws.length + rem) ⋆ R) m := by
  rw [vkCad3d_word64Slots_append]
  have h1 := vkCad3d_word64Slots_of_array64 (fperm% hm :
    (array64 base ws ⋆
      (VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * ws.length)) rem ⋆ R)) m)
  fperm h1

public theorem vkCad3d_word64Slots_one_store {p : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dWord64Slots p 1 ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p v ⋆ R) (storeMem m i64 p v) := by
  simp only [VkCad3dWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hR⟩ :=
    sep_iff.mp (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m)
  exact store_cell64 v (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩)

public theorem vkCad3d_array64_append (base : BitVec 64) (xs ys : List (BitVec 64)) :
    array64 base (xs ++ ys) =
      (array64 base xs ⋆ array64 (base + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, array64]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, array64]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    rw [h8, ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * rest.length) =
        base + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkCad3d_array64_load {base : BitVec 64} {ws : List (BitVec 64)}
    {i : Nat} (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  have hsp : ws = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by
    calc ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
      _ = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  rw [hsp, vkCad3d_array64_append, List.length_take_of_le (by omega)] at hm
  simp only [array64] at hm
  exact loadVal_cell64 (fperm% hm : (cell64 (base + BitVec.ofNat 64 (8 * i)) (ws[i]'hi) ⋆ _) m)

public theorem vkCad3d_word64Slots_store_at {base : BitVec 64} {ws : List (BitVec 64)}
    {rem : Nat} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆
           VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * ws.length)) (rem + 1) ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * ws.length)) ∧
    (array64 base (ws ++ [v]) ⋆
     VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * (ws.length + 1))) rem ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * ws.length)) v) := by
  simp only [VkCad3dWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w0, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w, cell64 (base + BitVec.ofNat 64 (8 * ws.length)) w mx) ⋆
     (array64 base ws ⋆
      VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * ws.length) + 8#64) rem ⋆ R)) m)
  obtain ⟨hOk, hSt⟩ := store_cell64 v (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)
  refine ⟨hOk, ?_⟩
  have hptr : base + BitVec.ofNat 64 (8 * ws.length) + 8#64 =
      base + BitVec.ofNat 64 (8 * (ws.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hptr] at hSt; rw [vkCad3d_array64_append]; simp only [array64]; fperm hSt

public theorem vkCad3d_gen_arr_append {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} (xs ys : List α) :
    F base (xs ++ ys) = (F base xs ⋆ F (base + BitVec.ofNat 64 (s * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
      funext m; simp only [List.nil_append, hN, List.length_nil, Nat.mul_zero, BitVec.add_zero]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
      funext m; simp only [List.cons_append, hC, List.length_cons]
      rw [ih (base := base + BitVec.ofNat 64 s)]
      have hptr : base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * rest.length) =
          base + BitVec.ofNat 64 (s * (rest.length + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
      rw [hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkCad3d_gen_arr_snoc {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} (xs : List α) (x : α) :
    F base (xs ++ [x]) = (F base xs ⋆ A (base + BitVec.ofNat 64 (s * xs.length)) x) := by
  rw [vkCad3d_gen_arr_append hN hC]; funext m; simp only [hC, hN]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkCad3d_gen_arr_focus {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} {xs : List α} {i : Nat} (hi : i < xs.length) :
    F base xs = (F base (xs.take i) ⋆ A (base + BitVec.ofNat 64 (s * i)) (xs[i]'hi) ⋆
      F (base + BitVec.ofNat 64 (s * (i + 1))) (xs.drop (i + 1))) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [congrArg (F base) hsp, vkCad3d_gen_arr_append hN hC, List.length_take_of_le (by omega), hC,
    vkCad3d_ptr_stride_succ base s i]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkCad3d_gen_arr_set {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    {base : BitVec 64} {xs : List α} {i : Nat} (hi : i < xs.length) (v : α) :
    F base (xs.set i v) = (F base (xs.take i) ⋆ A (base + BitVec.ofNat 64 (s * i)) v ⋆
      F (base + BitVec.ofNat 64 (s * (i + 1))) (xs.drop (i + 1))) := by
  have hT : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp); intro k hk1 _
    simp only [List.getElem_take, List.getElem_set_ne (by simp at hk1; omega : i ≠ k)]
  have hD : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp); intro k _ _
    simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + k)]
  rw [vkCad3d_gen_arr_focus hN hC (by simp; omega : i < (xs.set i v).length),
    hT, hD, List.getElem_set_self]

public theorem vkCad3d_gen_slots_add {s : Nat} {Sl : BitVec 64 → Mem 64 → Prop}
    {S : BitVec 64 → Nat → Mem 64 → Prop}
    (hZ : ∀ b, S b 0 = emp) (hS : ∀ b k, S b (k + 1) = (Sl b ⋆ S (b + BitVec.ofNat 64 s) k))
    {base : BitVec 64} (a b : Nat) :
    S base (a + b) = (S base a ⋆ S (base + BitVec.ofNat 64 (s * a)) b) := by
  induction a generalizing base with
  | zero =>
      funext m; simp only [Nat.zero_add, hZ, Nat.mul_zero, BitVec.add_zero]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
      funext m; rw [Nat.succ_add, hS, hS, ih (base := base + BitVec.ofNat 64 s)]
      have hptr : base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * k) =
          base + BitVec.ofNat 64 (s * (k + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
      rw [hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkCad3d_gen_slots_uncons {s : Nat} {Sl : BitVec 64 → Mem 64 → Prop}
    {S : BitVec 64 → Nat → Mem 64 → Prop}
    (hS : ∀ b k, S b (k + 1) = (Sl b ⋆ S (b + BitVec.ofNat 64 s) k))
    {base : BitVec 64} {k cap : Nat} (hk : k < cap) :
    S (base + BitVec.ofNat 64 (s * k)) (cap - k) = (Sl (base + BitVec.ofNat 64 (s * k)) ⋆
      S (base + BitVec.ofNat 64 (s * (k + 1))) (cap - (k + 1))) := by
  rw [show cap - k = (cap - (k + 1)) + 1 by omega, hS, vkCad3d_ptr_stride_succ base s k]

public theorem vkCad3d_gen_arr_slots_join {α : Type} {s : Nat}
    {A : BitVec 64 → α → Mem 64 → Prop} {F : BitVec 64 → List α → Mem 64 → Prop}
    {Sl : BitVec 64 → Mem 64 → Prop} {S : BitVec 64 → Nat → Mem 64 → Prop}
    (hN : ∀ b, F b [] = emp) (hC : ∀ b x r, F b (x :: r) = (A b x ⋆ F (b + BitVec.ofNat 64 s) r))
    (hZ : ∀ b, S b 0 = emp) (hS : ∀ b k, S b (k + 1) = (Sl b ⋆ S (b + BitVec.ofNat 64 s) k))
    (hAS : ∀ b x m, A b x m → Sl b m) {base : BitVec 64} {xs : List α} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (F base xs ⋆ S (base + BitVec.ofNat 64 (s * xs.length)) rem ⋆ R) m) :
    (S base (xs.length + rem) ⋆ R) m := by
  have hTo : ∀ (b : BitVec 64) (l : List α) (m' : Mem 64), F b l m' → S b l.length m' := by
    intro b l; induction l generalizing b with
    | nil => intro _ hm; rw [hN] at hm; rw [List.length_nil, hZ]; exact hm
    | cons x r ih =>
        intro _ hm; rw [hC] at hm; rw [List.length_cons, hS]
        obtain ⟨m1, m2, hu, hdj, hx, hr⟩ := sep_iff.mp hm
        exact sep_iff.mpr ⟨m1, m2, hu, hdj, hAS b x m1 hx, ih _ _ hr⟩
  rw [vkCad3d_gen_slots_add hZ hS]
  obtain ⟨m1, m2, hu, hdj, ha, hr⟩ := sep_iff.mp (fperm% h :
    (F base xs ⋆ (S (base + BitVec.ofNat 64 (s * xs.length)) rem ⋆ R)) m)
  have h1 := sep_iff.mpr ⟨m1, m2, hu, hdj, hTo base xs m1 ha, hr⟩; fperm h1

public theorem vkCad3d_sep_eq_weaken {P R : Mem 64 → Prop} {m mR : Mem 64}
    (hm : (P ⋆ Eq mR) m) (hR : R mR) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hR⟩

/-! ## 2. Exact 128-Bit Pure-GPR Arithmetic WP Proofs (`1`–`3`) -/

/-- 1. `brep_vkcad3d_umul64_hi`: exact unsigned 64×64 high 64 bits. -/
public theorem vkCad3d_umul64_hi_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dUmul64HiSpec xs m Q X → Func.wp Γ brep_vkcad3d_umul64_hi.body xs m Q X := by
  dsimp [brep_vkcad3d_umul64_hi, vkCad3dUmul64HiSpec]
  rintro ⟨ua, ub, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkcad3d_umul64_hi_body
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
      have hEx := vkCad3d_umul64_hi_exact ua.toNat ub.toNat ua.isLt ub.isLt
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
          BitVec.ofNat 64 (vkCad3dUmul64Hi ua.toNat ub.toNat) := by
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
        have hSumLt := hEx.2.2
        have hEq := hEx.2.1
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

/-- 2. `brep_vkcad3d_mul128_hi`: exact signed 64×64 high 64 bits (Hacker's Delight). -/
public theorem vkCad3d_mul128_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkcad3d_umul64_hi" vkCad3dUmul64HiSpec) :
    ∀ xs m Q X, vkCad3dMul128HiSpec xs m Q X → Func.wp Γ brep_vkcad3d_mul128_hi.body xs m Q X := by
  dsimp [brep_vkcad3d_mul128_hi, vkCad3dMul128HiSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  have hEx := (vkCad3d_mul128_hi_exact a b).1
  have h0eq : (0#64 : BitVec 64) = (0 : BitVec 64) := rfl
  unfold Func.wp brep_vkcad3d_mul128_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, vkCad3dUmul64HiSpec]
      let uhi := BitVec.ofNat 64 (vkCad3dUmul64Hi a.toNat b.toNat)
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

/-- 3. `brep_vkcad3d_cmp_mul128`: exact overflow-free 128-bit `sign(a*b - c*d)`. -/
public theorem vkCad3d_cmp_mul128_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkcad3d_mul128_hi" vkCad3dMul128HiSpec) :
    ∀ xs m Q X, vkCad3dCmpMul128Spec xs m Q X →
      Func.wp Γ brep_vkcad3d_cmp_mul128.body xs m Q X := by
  dsimp [brep_vkcad3d_cmp_mul128, vkCad3dCmpMul128Spec]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X hQ
  have hEx := vkCad3d_cmp_mul128_exact a b c d
  unfold Func.wp brep_vkcad3d_cmp_mul128_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulHi
      dsimp only [vals, Arg.val, vkCad3dMul128HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMulHi
          dsimp only [vals, Arg.val, vkCad3dMul128HiSpec]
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

/-! ## 3. Analytic Surface Validator & Scaled Rational Evaluator WP Proofs (`4`–`5`) -/

public theorem vkCad3d_surf_prod_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

private theorem vkCad3d_check_surf_orth_of_bv {s : VkabSurfModel}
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
  have hIn64 : ∀ {v B : Int}, -B ≤ v ∧ v ≤ B → B ≤ 2 ^ 62 → vkCad3dInI64 v := fun h hB => by
    unfold vkCad3dInI64; omega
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
  have hs2B := vkCad3d_surf_prod_bound hscB hscB
  have hs3B := vkCad3d_surf_prod_bound hs2B hscB
  have huuB : -(3 * 1048576) ≤ s.ux * s.ux + s.uy * s.uy + s.uz * s.uz ∧
      s.ux * s.ux + s.uy * s.uy + s.uz * s.uz ≤ 3 * 1048576 := by
    have := vkCad3d_surf_prod_bound huxB' huxB'
    have := vkCad3d_surf_prod_bound huyB' huyB'
    have := vkCad3d_surf_prod_bound huzB' huzB'; omega
  have hvvB : -(3 * 1048576) ≤ s.vx * s.vx + s.vy * s.vy + s.vz * s.vz ∧
      s.vx * s.vx + s.vy * s.vy + s.vz * s.vz ≤ 3 * 1048576 := by
    have := vkCad3d_surf_prod_bound hvxB' hvxB'
    have := vkCad3d_surf_prod_bound hvyB' hvyB'
    have := vkCad3d_surf_prod_bound hvzB' hvzB'; omega
  have hwwB : -(3 * 1048576) ≤ s.wx * s.wx + s.wy * s.wy + s.wz * s.wz ∧
      s.wx * s.wx + s.wy * s.wy + s.wz * s.wz ≤ 3 * 1048576 := by
    have := vkCad3d_surf_prod_bound hwxB' hwxB'
    have := vkCad3d_surf_prod_bound hwyB' hwyB'
    have := vkCad3d_surf_prod_bound hwzB' hwzB'; omega
  have huvB : -(3 * 1048576) ≤ s.ux * s.vx + s.uy * s.vy + s.uz * s.vz ∧
      s.ux * s.vx + s.uy * s.vy + s.uz * s.vz ≤ 3 * 1048576 := by
    have := vkCad3d_surf_prod_bound huxB' hvxB'
    have := vkCad3d_surf_prod_bound huyB' hvyB'
    have := vkCad3d_surf_prod_bound huzB' hvzB'; omega
  have hvwB : -(3 * 1048576) ≤ s.vx * s.wx + s.vy * s.wy + s.vz * s.wz ∧
      s.vx * s.wx + s.vy * s.wy + s.vz * s.wz ≤ 3 * 1048576 := by
    have := vkCad3d_surf_prod_bound hvxB' hwxB'
    have := vkCad3d_surf_prod_bound hvyB' hwyB'
    have := vkCad3d_surf_prod_bound hvzB' hwzB'; omega
  have hwuB : -(3 * 1048576) ≤ s.wx * s.ux + s.wy * s.uy + s.wz * s.uz ∧
      s.wx * s.ux + s.wy * s.uy + s.wz * s.uz ≤ 3 * 1048576 := by
    have := vkCad3d_surf_prod_bound hwxB' huxB'
    have := vkCad3d_surf_prod_bound hwyB' huyB'
    have := vkCad3d_surf_prod_bound hwzB' huzB'; omega
  have hdetB : -(6 * 1073741824) ≤
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ∧
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ≤ 6 * 1073741824 := by
    have h1 := vkCad3d_surf_prod_bound huyB' hvzB'
    have h2 := vkCad3d_surf_prod_bound huzB' hvyB'
    have h3 := vkCad3d_surf_prod_bound huzB' hvxB'
    have h4 := vkCad3d_surf_prod_bound huxB' hvzB'
    have h5 := vkCad3d_surf_prod_bound huxB' hvyB'
    have h6 := vkCad3d_surf_prod_bound huyB' hvxB'
    have ha := vkCad3d_surf_prod_bound (a := s.uy * s.vz - s.uz * s.vy)
      (A := 2 * 1048576) (by omega) hwxB'
    have hb := vkCad3d_surf_prod_bound (a := s.uz * s.vx - s.ux * s.vz)
      (A := 2 * 1048576) (by omega) hwyB'
    have hc' := vkCad3d_surf_prod_bound (a := s.ux * s.vy - s.uy * s.vx)
      (A := 2 * 1048576) (by omega) hwzB'
    omega
  rw [hscEq] at huuE hvvE hwwE hdetE
  rw [h0Eq] at huvE hvwE hwuE
  simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at huuE hvvE hwwE huvE hvwE hwuE
  simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_sub] at hdetE
  exact
    ⟨(vkCad3d_bv64_ofInt_eq_iff (hIn64 huuB (by decide)) (hIn64 hs2B (by decide))).mp huuE,
     (vkCad3d_bv64_ofInt_eq_iff (hIn64 hvvB (by decide)) (hIn64 hs2B (by decide))).mp hvvE,
     (vkCad3d_bv64_ofInt_eq_iff (hIn64 hwwB (by decide)) (hIn64 hs2B (by decide))).mp hwwE,
     (vkCad3d_bv64_ofInt_eq_iff (hIn64 huvB (by decide)) ⟨by decide, by decide⟩).mp huvE,
     (vkCad3d_bv64_ofInt_eq_iff (hIn64 hvwB (by decide)) ⟨by decide, by decide⟩).mp hvwE,
     (vkCad3d_bv64_ofInt_eq_iff (hIn64 hwuB (by decide)) ⟨by decide, by decide⟩).mp hwuE,
     (vkCad3d_bv64_ofInt_eq_iff (hIn64 hdetB (by decide)) (hIn64 hs3B (by decide))).mp hdetE⟩

/-- 4. `brep_vkcad3d_check_surf`: fail-closed validator for 128-byte `BrepVkabSurf`. -/
public theorem vkCad3d_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dCheckSurfSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_check_surf.body xs m Q X := by
  dsimp [brep_vkcad3d_check_surf, vkCad3dCheckSurfSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hNe0, s, hS, hQ⟩)
  · unfold Func.wp brep_vkcad3d_check_surf_body
    sym => fsteps_nogrp
  · have hHold : VkCad3dHold (∀ rc : BitVec 64,
        (rc = BitVec.ofNat 64 vkCad3dOk ∨ rc = BitVec.ofNat 64 vkCad3dErrDegenerate) →
        (rc = BitVec.ofNat 64 vkCad3dOk ↔ VkabSurfValid s) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : VkCad3dHold (¬ VkabSurfValid s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (Or.inr rfl)
        (vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN)⟩
    rcases hS with ⟨⟨hid32, hk32, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR,
        hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hr1R, hr2R⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkCad3d_bv32_zext64_toNat s.kind hk32
    have hscN := vkCad3d_bv64_ofNat_toNat hsc64
    unfold Func.wp brep_vkcad3d_check_surf_body
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply vkCad3d_wp_load32 lk
          fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lsc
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
                have h0 : s.frameScale ≠ 0 := fun h0 => hscNe0 (by rw [h0]; rfl)
                omega
              have hscHi : s.frameScale ≤ vkabFrameScaleMax := by
                unfold vkabFrameScaleMax; omega
              clear lk lsc hscN hkOk hscNe0 hc h1024
              sym =>
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcx
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcy
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcz
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lr1
                fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lr2
                fsteps_nogrp
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail huzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hvxR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hvyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hvzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hwxR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hwyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hwzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hr1R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkCad3d_bv64_shift_fail hr2R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                    exact hF3.val fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                    exact hF3.val fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                    exact hF3.val fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc
                    simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                    exact hF3.val fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc
                    simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                    exact hF3.val fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc
                    simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                    exact hF3.val fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
                      vkCad3d_bv64_ofInt_sub] at hc
                    exact hF3.val fun h => hc (congrArg (BitVec.ofInt 64)
                      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i hcxO hcyO hczO huxO huyO huzO hvxO hvyO hvzO hwxO hwyO hwzO
                      hr1O hr2O huuE hvvE hwwE huvE hvwE hwuE
                    have hcxB : vkabInCoord s.cx :=
                      vkCad3d_bv64_shift_ok hcxR (B := 16384) (by decide) hcxO
                    have hcyB : vkabInCoord s.cy :=
                      vkCad3d_bv64_shift_ok hcyR (B := 16384) (by decide) hcyO
                    have hczB : vkabInCoord s.cz :=
                      vkCad3d_bv64_shift_ok hczR (B := 16384) (by decide) hczO
                    have huxB : vkabInFrame s.ux :=
                      vkCad3d_bv64_shift_ok huxR (B := 1024) (by decide) huxO
                    have huyB : vkabInFrame s.uy :=
                      vkCad3d_bv64_shift_ok huyR (B := 1024) (by decide) huyO
                    have huzB : vkabInFrame s.uz :=
                      vkCad3d_bv64_shift_ok huzR (B := 1024) (by decide) huzO
                    have hvxB : vkabInFrame s.vx :=
                      vkCad3d_bv64_shift_ok hvxR (B := 1024) (by decide) hvxO
                    have hvyB : vkabInFrame s.vy :=
                      vkCad3d_bv64_shift_ok hvyR (B := 1024) (by decide) hvyO
                    have hvzB : vkabInFrame s.vz :=
                      vkCad3d_bv64_shift_ok hvzR (B := 1024) (by decide) hvzO
                    have hwxB : vkabInFrame s.wx :=
                      vkCad3d_bv64_shift_ok hwxR (B := 1024) (by decide) hwxO
                    have hwyB : vkabInFrame s.wy :=
                      vkCad3d_bv64_shift_ok hwyR (B := 1024) (by decide) hwyO
                    have hwzB : vkabInFrame s.wz :=
                      vkCad3d_bv64_shift_ok hwzR (B := 1024) (by decide) hwzO
                    have hr1B : vkabInCoord s.r1 :=
                      vkCad3d_bv64_shift_ok hr1R (B := 16384) (by decide) hr1O
                    have hr2B : vkabInCoord s.r2 :=
                      vkCad3d_bv64_shift_ok hr2R (B := 16384) (by decide) hr2O
                    obtain ⟨huu, hvv, hww, huv, hvw, hwu, hdet⟩ :=
                      vkCad3d_check_surf_orth_of_bv hscHi huxB huyB huzB hvxB hvyB hvzB
                        hwxB hwyB hwzB huuE hvvE hwwE huvE hvwE hwuE hc
                    have hCsOk : VkCad3dHold
                        (((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
                         (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
                         (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
                         Q (1#64, ()) m) :=
                      ⟨fun h1 h2 h3 => hHold.val 1#64 (Or.inl rfl) ⟨fun _ =>
                        ⟨hid32, hkLe, hscLo, hscHi, hcxB, hcyB, hczB, huxB, huyB, huzB,
                         hvxB, hvyB, hvzB, hwxB, hwyB, hwzB, hr1B, hr2B,
                         huu, hvv, hww, huv, hvw, hwu, hdet, h1, h2, h3⟩,
                        fun _ => rfl⟩⟩
                    have hKindVal : ∀ k : Nat, k < 2 ^ 64 →
                        (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 k ↔
                         s.kind = k) := fun k hk64 => by
                      constructor
                      · intro h; have := congrArg BitVec.toNat h
                        rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this; exact this
                      · intro h; apply BitVec.eq_of_toNat_eq
                        rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact h
                    have hr1Le : (BitVec.ofInt 64 s.r1).sle (0 : BitVec 64) = true ↔ s.r1 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, vkCad3d_bv64_ofInt_toInt hr1R]; rfl
                    have hr2Le : (BitVec.ofInt 64 s.r2).sle (0 : BitVec 64) = true ↔ s.r2 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, vkCad3d_bv64_ofInt_toInt hr2R]; rfl
                    have hr2Ge : (BitVec.ofInt 64 s.r1).sle (BitVec.ofInt 64 s.r2) = true ↔
                        s.r1 ≤ s.r2 := by
                      rw [BitVec.sle_iff_toInt_le, vkCad3d_bv64_ofInt_toInt hr1R,
                        vkCad3d_bv64_ofInt_toInt hr2R]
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
                                  exact hF3.val fun h => by
                                    have :=
                                      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                        hTor).1
                                    have := hr2Le.mp hc; omega
                              · ftactic =>
                                  rename_i hkt _
                                  have hTor : s.kind = vkabSurfTorus :=
                                    (hKindVal 4 (by decide)).mp hkt
                                  exact hF3.val fun h => by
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
                                  exact hCsOk.val hCylSph hCone (fun _ => ⟨h2p, hlt⟩)
                              · ftactic =>
                                  have hNt : s.kind ≠ vkabSurfTorus :=
                                    fun h => hc ((hKindVal 4 (by decide)).mpr h)
                                  exact hCsOk.val hCylSph hCone (fun h => absurd h hNt)
                          · intro _J2 _hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i hkc
                                  have hCo : s.kind = vkabSurfCone :=
                                    (hKindVal 2 (by decide)).mp hkc
                                  exact hF3.val fun h => by
                                    have :=
                                      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                        hCo).1
                                    have := hr1Le.mp hc; omega
                              · ftactic =>
                                  rename_i hkc _
                                  have hCo : s.kind = vkabSurfCone :=
                                    (hKindVal 2 (by decide)).mp hkc
                                  exact hF3.val fun h => by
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
                              exact hF3.val fun h => by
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

private theorem vkCad3d_bv64_sign_of_slt {v : Int} (hv : vkCad3dInI64 v) :
    (if (BitVec.ofInt 64 v).slt (0 : BitVec 64) then (0 : BitVec 64) - 1
     else if (0 : BitVec 64).slt (BitVec.ofInt 64 v) then (1 : BitVec 64) else 0) =
    BitVec.ofInt 64 (vkCad3dIntSign v) := by
  dsimp only [vkCad3dIntSign]
  have hlt : (BitVec.ofInt 64 v).slt (0 : BitVec 64) = true ↔ v < 0 := by
    rw [BitVec.slt_iff_toInt_lt, vkCad3d_bv64_ofInt_toInt hv]; rfl
  have hgt : (0 : BitVec 64).slt (BitVec.ofInt 64 v) = true ↔ 0 < v := by
    rw [BitVec.slt_iff_toInt_lt, vkCad3d_bv64_ofInt_toInt hv]; rfl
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

private theorem vkCad3d_sign_if_group_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {Js : Cont [i64]} {vBv : BitVec 64} {vInt sgnRaw : Int}
    (hvEq : vBv = BitVec.ofInt 64 vInt) (hvR : vkCad3dInI64 vInt)
    (hSgn : sgnRaw = vkCad3dIntSign vInt)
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
  have hS := vkCad3d_bv64_sign_of_slt hvR
  apply wp_join_group (ts := [i64])
    (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
  · rintro _Jp ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hJs _ rfl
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

public theorem vkCad3d_bv64_local_dot_q (px py pz qBv : BitVec 64)
    (cx cy cz ax ay az : Int) (hq : qBv.toNat < 2 ^ 63) :
    (px - qBv * BitVec.ofInt 64 cx) * BitVec.ofInt 64 ax +
    (py - qBv * BitVec.ofInt 64 cy) * BitVec.ofInt 64 ay +
    (pz - qBv * BitVec.ofInt 64 cz) * BitVec.ofInt 64 az =
    BitVec.ofInt 64 ((px.toInt - (qBv.toNat : Int) * cx) * ax +
      (py.toInt - (qBv.toNat : Int) * cy) * ay +
      (pz.toInt - (qBv.toNat : Int) * cz) * az) := by
  have hqEq : qBv = BitVec.ofInt 64 (qBv.toNat : Int) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  conv =>
    lhs
    rw [hqEq, ← BitVec.ofInt_toInt (x := px), ← BitVec.ofInt_toInt (x := py),
        ← BitVec.ofInt_toInt (x := pz)]
  simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]

public theorem vkCad3d_eval_q_shift_ok {x qBv : BitVec 64}
    (hq : qBv.toNat ≤ 4)
    (h : ¬ BitVec.toNat (16384 : BitVec 64) * qBv.toNat % 2 ^ 64 * BitVec.toNat (2 : BitVec 64) %
        2 ^ 64 < (x.toNat + BitVec.toNat (16384 : BitVec 64) * qBv.toNat) % 2 ^ 64) :
    vkCad3dInScaledQ qBv.toNat x.toInt := by
  have hB : 16384 * qBv.toNat < 2 ^ 60 := by omega
  have h16k : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  rw [h16k, h2, Nat.mod_eq_of_lt (by omega : 16384 * qBv.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * qBv.toNat * 2 < 2 ^ 64)] at h
  have hSh : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * (16384 * qBv.toNat))) <
      ((BitVec.ofInt 64 x.toInt).toNat +
        BitVec.toNat (BitVec.ofNat 64 (16384 * qBv.toNat))) % 2 ^ 64 := by
    rw [BitVec.ofInt_toInt, vkCad3d_bv64_ofNat_toNat (by omega),
      vkCad3d_bv64_ofNat_toNat (by omega)]; omega
  have hIn := vkCad3d_bv64_shift_ok ⟨x.le_toInt, x.toInt_lt⟩ hB hSh
  unfold vkCad3dInScaledQ vkCad3dCoordBound; omega

public theorem vkCad3d_eval_q_shift_fail {x qBv : BitVec 64}
    (hq : qBv.toNat ≤ 4)
    (h : BitVec.toNat (16384 : BitVec 64) * qBv.toNat % 2 ^ 64 * BitVec.toNat (2 : BitVec 64) %
        2 ^ 64 < (x.toNat + BitVec.toNat (16384 : BitVec 64) * qBv.toNat) % 2 ^ 64) :
    ¬ vkCad3dInScaledQ qBv.toNat x.toInt := by
  have hB : 16384 * qBv.toNat < 2 ^ 60 := by omega
  have h16k : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  rw [h16k, h2, Nat.mod_eq_of_lt (by omega : 16384 * qBv.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * qBv.toNat * 2 < 2 ^ 64)] at h
  have hSh : BitVec.toNat (BitVec.ofNat 64 (2 * (16384 * qBv.toNat))) <
      ((BitVec.ofInt 64 x.toInt).toNat +
        BitVec.toNat (BitVec.ofNat 64 (16384 * qBv.toNat))) % 2 ^ 64 := by
    rw [BitVec.ofInt_toInt, vkCad3d_bv64_ofNat_toNat (by omega),
      vkCad3d_bv64_ofNat_toNat (by omega)]; omega
  have hFail := vkCad3d_bv64_shift_fail ⟨x.le_toInt, x.toInt_lt⟩ hB hSh
  intro hOk; apply hFail; unfold vkCad3dInScaledQ vkCad3dCoordBound at hOk; omega

/-- 5. `brep_vkcad3d_eval_surf_sign_q`: exact sign at `(px/q, py/q, pz/q)` (`1 ≤ q ≤ 4`). -/
public theorem vkCad3d_eval_surf_sign_q_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcad3d_check_surf" vkCad3dCheckSurfSpec)
    (hCmp : Γ.Has "brep_vkcad3d_cmp_mul128" vkCad3dCmpMul128Spec) :
    ∀ xs m Q X, vkCad3dEvalSurfSignQSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_eval_surf_sign_q.body xs m Q X := by
  dsimp [brep_vkcad3d_eval_surf_sign_q, vkCad3dEvalSurfSignQSpec]
  rintro ⟨sPtr, px, py, pz, qBv, inwBv, ⟨⟩⟩ m Q X
    (⟨hBad, hQ0⟩ | ⟨hNe0, hqLo, hqHi, hInwLe, s, hS, hQ⟩)
  · unfold Func.wp brep_vkcad3d_eval_surf_sign_q_body
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i hqNe0 hqLe4
        dsimp only at hBad
        have h4 : (4 : BitVec 64).toNat = 4 := rfl
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        rw [h4] at hqLe4; rw [h1] at hc
        have hs0 : sPtr = 0#64 := by
          rcases hBad with h | h | h | h
          · exact h
          · exact absurd h hqNe0
          · have hqM : vkCad3dMaxQ = 4 := rfl; omega
          · omega
        apply wp_call_of_spec; apply hChk
        dsimp only [vals, Arg.val, vkCad3dCheckSurfSpec]
        exact Or.inl ⟨hs0, by sym => fsteps_nogrp⟩
  · have hHold : VkCad3dHold (∀ res : BitVec 64,
        (VkabSurfValid s ∧ vkCad3dInScaledQ qBv.toNat px.toInt ∧
         vkCad3dInScaledQ qBv.toNat py.toInt ∧ vkCad3dInScaledQ qBv.toNat pz.toInt →
         res = BitVec.ofInt 64
           (vkCad3dSurfEvalSignQ s px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat)) →
        (¬ (VkabSurfValid s ∧ vkCad3dInScaledQ qBv.toNat px.toInt ∧
         vkCad3dInScaledQ qBv.toNat py.toInt ∧ vkCad3dInScaledQ qBv.toNat pz.toInt) →
         res = BitVec.ofInt 64 vkCad3dEvalErr) → Q (res, ()) m) := ⟨hQ⟩
    clear hQ
    have hErr : VkCad3dHold (¬ (VkabSurfValid s ∧ vkCad3dInScaledQ qBv.toNat px.toInt ∧
        vkCad3dInScaledQ qBv.toNat py.toInt ∧ vkCad3dInScaledQ qBv.toNat pz.toInt) →
        Q (2#64, ()) m) := ⟨fun hN => hHold.val 2#64 (fun h => absurd h hN) (fun _ => rfl)⟩
    have hS0 := hS
    rcases hS with ⟨⟨_, hk32, hsc64, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkCad3d_bv32_zext64_toNat s.kind hk32
    have hq4 : qBv.toNat ≤ 4 := by unfold vkCad3dMaxQ at hqHi; exact hqHi
    have hqOfNat : qBv = BitVec.ofNat 64 qBv.toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt qBv.isLt])
    unfold Func.wp brep_vkcad3d_eval_surf_sign_q_body
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hChk
        dsimp only [vals, Arg.val, vkCad3dCheckSurfSpec]
        refine Or.inr ⟨hNe0, s, hS0, fun rc hrc hIff => ?_⟩
        sym =>
            fsteps_nogrp
            · ftactic => exact hErr.val fun h => hc (hIff.mpr h.1)
            · ftactic => exact hErr.val fun h => vkCad3d_eval_q_shift_fail hq4 hc h.2.1
            · ftactic => exact hErr.val fun h => vkCad3d_eval_q_shift_fail hq4 hc h.2.2.1
            · ftactic => exact hErr.val fun h => vkCad3d_eval_q_shift_fail hq4 hc h.2.2.2
            · ftactic =>
                rename_i hRc1 hPxO hPyO
                have hPzO := hc
                have hVal : VkabSurfValid s := hIff.mp hRc1
                have hPxB := vkCad3d_eval_q_shift_ok hq4 hPxO
                have hPyB := vkCad3d_eval_q_shift_ok hq4 hPyO
                have hPzB := vkCad3d_eval_q_shift_ok hq4 hPzO
                obtain ⟨_, _, _, hlxB, hlyB, hlzB, hrhoB, hlz2B, hcylR, hsphR,
                  hqR, h4srR⟩ := vkCad3d_surf_local_q_bounds hVal ⟨hqLo, hqHi⟩ hPxB hPyB hPzB
                have hlzR : vkCad3dInI64 (vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt
                    qBv.toNat).2.2 := by
                  unfold vkCad3dInI64 vkCad3dSurfLocalQ; dsimp only at hlzB ⊢; omega
                have hrhoR : vkCad3dInI64 ((vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt
                    qBv.toNat).1 * (vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt qBv.toNat).1 +
                    (vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt qBv.toNat).2.1 *
                    (vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt qBv.toNat).2.1) := by
                  unfold vkCad3dInI64 vkCad3dSurfLocalQ; dsimp only at hrhoB ⊢; omega
                have hlz2R : vkCad3dInI64 ((vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt
                    qBv.toNat).2.2 * (vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt
                    qBv.toNat).2.2) := by
                  unfold vkCad3dInI64 vkCad3dSurfLocalQ; dsimp only at hlz2B ⊢; omega
                dsimp only [vkCad3dSurfLocalQ] at hlzR hrhoR hlz2R hcylR hsphR hqR h4srR
                have hr12R : vkCad3dInI64 (s.r1 * s.r1) := by
                  have h := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  unfold vkabInCoord vkabCoordBound at h
                  have := vkCad3d_surf_prod_bound h h; unfold vkCad3dInI64; omega
                have hr22R : vkCad3dInI64 (s.r2 * s.r2) := by
                  have h := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  unfold vkabInCoord vkabCoordBound at h
                  have := vkCad3d_surf_prod_bound h h; unfold vkCad3dInI64; omega
                have hFin : VkCad3dHold (∀ r : BitVec 64,
                    r = BitVec.ofInt 64
                      (vkCad3dSurfEvalSignQ s px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat) →
                    Q (r, ()) m) :=
                  ⟨fun r hr => hHold.val r (fun _ => hr)
                    (fun hN => absurd ⟨hVal, hPxB, hPyB, hPzB⟩ hN)⟩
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
                have hqEqI : qBv = BitVec.ofInt 64 (qBv.toNat : Int) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega),
                    Int.toNat_natCast]
                have hqscEq : qBv * BitVec.ofNat 64 s.frameScale =
                    BitVec.ofInt 64 ((qBv.toNat : Int) * (s.frameScale : Int)) := by
                  rw [← vkCad3d_bv64_ofInt_mul, ← hqEqI, ← hscEq]
                have hLx := vkCad3d_bv64_local_dot_q px py pz qBv s.cx s.cy s.cz s.ux s.uy s.uz
                  (by omega)
                have hLy := vkCad3d_bv64_local_dot_q px py pz qBv s.cx s.cy s.cz s.vx s.vy s.vz
                  (by omega)
                have hLz := vkCad3d_bv64_local_dot_q px py pz qBv s.cx s.cy s.cz s.wx s.wy s.wz
                  (by omega)
                clear hErr hHold hPxO hPyO hPzO hPxB hPyB hPzB hrc hIff hS0 hRc1
                  hVal hNe0 hk32 hsc64 _lid hInwLe hkZ hqLo hqHi hq4 hqOfNat
                sym =>
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcx
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcy
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcz
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lux
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 luy
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 luz
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lvx
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lvy
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lvz
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwx
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwy
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwz
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lsc
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load32 lk
                  fsteps_nogrp
                  ftactic =>
                    let sgnRaw := vkCad3dIntSign
                      (vkCad3dSurfEvalRawQ s px.toInt py.toInt pz.toInt qBv.toNat)
                    apply wp_join_group (ts := [i64])
                      (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
                    · rintro _Js ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hnz : inwBv.toNat ≠ 0 := fun h0 =>
                              hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
                            exact hFin.val _ (by
                              dsimp only [vkCad3dSurfEvalSignQ, sgnRaw]
                              simp only [hnz, ↓reduceIte, vkCad3d_bv64_neg_ofInt])
                        · ftactic =>
                            have hz : inwBv.toNat = 0 := congrArg BitVec.toNat hc
                            exact hFin.val _ (by
                              dsimp only [vkCad3dSurfEvalSignQ, sgnRaw]
                              simp only [hz, ↓reduceIte])
                    · intro _Js hJs
                      clear lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lsc lk hFin
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hk0 : s.kind = vkabSurfPlane := (hKindEq 0 (by decide)).mp hc
                            exact vkCad3d_sign_if_group_wp hLz hlzR
                              (by dsimp only [sgnRaw, vkCad3dSurfEvalRawQ, vkCad3dSurfLocalQ]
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
                                      fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lr1
                                      fsteps_nogrp
                                      ftactic =>
                                        let loc :=
                                          vkCad3dSurfLocalQ s px.toInt py.toInt pz.toInt qBv.toNat
                                        let lx := loc.1; let ly := loc.2.1
                                        let qsr1 := (qBv.toNat : Int) * (s.frameScale : Int) * s.r1
                                        have hVE :
                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                BitVec.ofInt 64 s.ux +
                                             (py - qBv * BitVec.ofInt 64 s.cy) *
                                                BitVec.ofInt 64 s.uy +
                                             (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                BitVec.ofInt 64 s.uz) *
                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                BitVec.ofInt 64 s.ux +
                                             (py - qBv * BitVec.ofInt 64 s.cy) *
                                                BitVec.ofInt 64 s.uy +
                                             (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                BitVec.ofInt 64 s.uz) +
                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                BitVec.ofInt 64 s.vx +
                                             (py - qBv * BitVec.ofInt 64 s.cy) *
                                                BitVec.ofInt 64 s.vy +
                                             (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                BitVec.ofInt 64 s.vz) *
                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                BitVec.ofInt 64 s.vx +
                                             (py - qBv * BitVec.ofInt 64 s.cy) *
                                                BitVec.ofInt 64 s.vy +
                                             (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                BitVec.ofInt 64 s.vz) -
                                            qBv * BitVec.ofNat 64 s.frameScale *
                                              BitVec.ofInt 64 s.r1 *
                                            (qBv * BitVec.ofNat 64 s.frameScale *
                                              BitVec.ofInt 64 s.r1) =
                                            BitVec.ofInt 64
                                              ((lx * lx + ly * ly) - qsr1 * qsr1) := by
                                          dsimp only [lx, ly, loc, qsr1, vkCad3dSurfLocalQ]
                                          rw [hLx, hLy, hqscEq]
                                          simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
                                            vkCad3d_bv64_ofInt_sub]
                                        exact vkCad3d_sign_if_group_wp hVE hcylR
                                          (by dsimp only [sgnRaw, vkCad3dSurfEvalRawQ,
                                                vkCad3dSurfLocalQ, lx, ly, loc, qsr1]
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
                                              fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lr1
                                              fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lr1
                                              fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lr2
                                              fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lr2
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hCmp
                                                dsimp only [vals, Arg.val, vkCad3dCmpMul128Spec]
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    rw [hLx, hLy, hLz]
                                                    simp only [vkCad3d_bv64_ofInt_mul,
                                                      vkCad3d_bv64_ofInt_add]
                                                    have hR1 :
                                                        (BitVec.ofInt 64 (s.r2 * s.r2)).toInt =
                                                        s.r2 * s.r2 :=
                                                      vkCad3d_bv64_ofInt_toInt hr22R
                                                    have hR2 :
                                                        (BitVec.ofInt 64 (s.r1 * s.r1)).toInt =
                                                        s.r1 * s.r1 :=
                                                      vkCad3d_bv64_ofInt_toInt hr12R
                                                    rw [hR1, hR2,
                                                      vkCad3d_bv64_ofInt_toInt hrhoR,
                                                      vkCad3d_bv64_ofInt_toInt hlz2R]
                                                    dsimp only [sgnRaw, vkCad3dCmpMul128,
                                                      vkCad3dSurfEvalRawQ, vkCad3dSurfLocalQ]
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
                                                      ftactic => apply vkCad3d_wp_load64 lr1
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        let loc :=
                                                          vkCad3dSurfLocalQ s px.toInt py.toInt
                                                            pz.toInt qBv.toNat
                                                        let lx := loc.1; let ly := loc.2.1
                                                        let lz := loc.2.2
                                                        let qsr1 := (qBv.toNat : Int) *
                                                          (s.frameScale : Int) * s.r1
                                                        have hVE :
                                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.ux +
                                                              (py - qBv * BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.uy +
                                                              (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.uz) *
                                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.ux +
                                                              (py - qBv * BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.uy +
                                                              (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.uz) +
                                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.vx +
                                                              (py - qBv * BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.vy +
                                                              (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.vz) *
                                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.vx +
                                                              (py - qBv * BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.vy +
                                                              (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.vz) +
                                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.wx +
                                                              (py - qBv * BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.wy +
                                                              (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.wz) *
                                                            ((px - qBv * BitVec.ofInt 64 s.cx) *
                                                                BitVec.ofInt 64 s.wx +
                                                              (py - qBv * BitVec.ofInt 64 s.cy) *
                                                                BitVec.ofInt 64 s.wy +
                                                              (pz - qBv * BitVec.ofInt 64 s.cz) *
                                                                BitVec.ofInt 64 s.wz) -
                                                            qBv * BitVec.ofNat 64 s.frameScale *
                                                              BitVec.ofInt 64 s.r1 *
                                                            (qBv * BitVec.ofNat 64 s.frameScale *
                                                              BitVec.ofInt 64 s.r1) =
                                                            BitVec.ofInt 64
                                                              ((lx * lx + ly * ly + lz * lz) -
                                                                qsr1 * qsr1) := by
                                                          dsimp only [lx, ly, lz, loc, qsr1,
                                                            vkCad3dSurfLocalQ]
                                                          rw [hLx, hLy, hLz, hqscEq]
                                                          simp only [vkCad3d_bv64_ofInt_mul,
                                                            vkCad3d_bv64_ofInt_add,
                                                            vkCad3d_bv64_ofInt_sub]
                                                        exact vkCad3d_sign_if_group_wp hVE hsphR
                                                          (by dsimp only [sgnRaw,
                                                                vkCad3dSurfEvalRawQ,
                                                                vkCad3dSurfLocalQ, lx, ly, lz, loc,
                                                                qsr1]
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
                                                      ftactic => apply vkCad3d_wp_load64 lr1
                                                      fsteps_nogrp
                                                      ftactic => apply vkCad3d_wp_load64 lr2
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        apply wp_call_of_spec; apply hCmp
                                                        dsimp only [vals, Arg.val,
                                                          vkCad3dCmpMul128Spec]
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            rw [hLx, hLy, hLz, hqscEq, h4Eq]
                                                            simp only [vkCad3d_bv64_ofInt_mul,
                                                              vkCad3d_bv64_ofInt_add,
                                                              vkCad3d_bv64_ofInt_sub]
                                                            rw [vkCad3d_bv64_ofInt_toInt hqR,
                                                              vkCad3d_bv64_ofInt_toInt h4srR,
                                                              vkCad3d_bv64_ofInt_toInt hrhoR]
                                                            dsimp only [sgnRaw, vkCad3dCmpMul128,
                                                              vkCad3dSurfEvalRawQ,
                                                              vkCad3dSurfLocalQ]
                                                            simp only [hN0, hN1, hN2, hN3,
                                                              ↓reduceIte]
                                                            exact ⟨trivial, trivial⟩

#assert_std3 vkCad3d_wp_load64
#assert_std3 vkCad3d_wp_load32
#assert_std3 vkCad3d_wp_store64
#assert_std3 vkCad3d_wp_store64_arg
#assert_std3 vkCad3d_wp_store32
#assert_std3 vkCad3d_wp_store32_arg
#assert_std3 vkCad3d_loadVal_cell32
#assert_std3 vkCad3d_store_cell32
#assert_std3 vkCad3d_bv32_zext64_toNat
#assert_std3 vkCad3d_bv64_ofNat_toNat
#assert_std3 vkCad3d_bv64_add1_toNat
#assert_std3 vkCad3d_bv64_mul_off
#assert_std3 vkCad3d_ptr_stride_succ
#assert_std3 vkCad3d_bv64_ofInt_toInt
#assert_std3 vkCad3d_bv64_ofInt_mul
#assert_std3 vkCad3d_bv64_ofInt_add
#assert_std3 vkCad3d_bv64_ofInt_sub
#assert_std3 vkCad3d_bv64_neg_ofInt
#assert_std3 vkCad3d_bv64_ofInt_eq_iff
#assert_std3 vkCad3d_bv64_slt_iff
#assert_std3 vkCad3d_bv64_slt_false
#assert_std3 vkCad3d_bv64_sle_iff
#assert_std3 vkCad3d_bv64_shift_le_iff
#assert_std3 vkCad3d_bv64_shift_ok
#assert_std3 vkCad3d_bv64_shift_fail
#assert_std3 vkCad3d_fail_iff
#assert_std3 vkCad3d_word64Slots_append
#assert_std3 vkCad3d_word64Slots_of_array64
#assert_std3 vkCad3d_word64Slots_join
#assert_std3 vkCad3d_word64Slots_one_store
#assert_std3 vkCad3d_array64_append
#assert_std3 vkCad3d_array64_load
#assert_std3 vkCad3d_word64Slots_store_at
#assert_std3 vkCad3d_gen_arr_append
#assert_std3 vkCad3d_gen_arr_snoc
#assert_std3 vkCad3d_gen_arr_focus
#assert_std3 vkCad3d_gen_arr_set
#assert_std3 vkCad3d_gen_slots_add
#assert_std3 vkCad3d_gen_slots_uncons
#assert_std3 vkCad3d_gen_arr_slots_join
#assert_std3 vkCad3d_sep_eq_weaken
#assert_std3 vkCad3d_surf_prod_bound
#assert_std3 vkCad3d_bv64_local_dot_q
#assert_std3 vkCad3d_eval_q_shift_ok
#assert_std3 vkCad3d_eval_q_shift_fail
#assert_std3 vkCad3d_umul64_hi_wp
#assert_std3 vkCad3d_mul128_hi_wp
#assert_std3 vkCad3d_cmp_mul128_wp
#assert_std3 vkCad3d_check_surf_wp
#assert_std3 vkCad3d_eval_surf_sign_q_wp

end LeanQbe.T.Examples.BRep.Proofs
