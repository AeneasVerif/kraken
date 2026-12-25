/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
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
# FrameCalc V2.10 Core + Layer 1 WP Proofs (`1`–`6`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedBoolConicWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for Fns `1`–`6` plus shared
separation-logic & BitVec kit:
1. `vkcb_umul64_hi_wp`
2. `vkcb_mul128_hi_wp`
3. `vkcb_cmp_mul128_wp`
4. `vkcb_store_sub_mul128_wp`
5. `vkcb_check_surf_wp`
6. `vkcb_plane_quadric_conic_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Tier-1 Load/Store, BitVec, & Separation-Logic Kit (`vkcb*`) -/

/-- Opaque postcondition holder preventing `fsteps_nogrp` from eagerly applying `Q`. -/
public structure VkcbHold (P : Prop) : Prop where
  val : P

public theorem vkcb_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkcb_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkcb_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkcb_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkcb_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem vkcb_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkcb_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkcb_bv64_mul_off (base i : BitVec 64) (stride : Nat) :
    base + i * BitVec.ofNat 64 stride = base + BitVec.ofNat 64 (stride * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

public theorem vkcb_bv64_ofInt_toInt {v : Int} (hv : vkcbInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkcb_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkcb_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkcb_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem vkcb_bv64_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v)
  rw [vkcb_bv64_ofInt_sub, Int.zero_sub]

public theorem vkcb_bv64_ofInt_eq_iff {a b : Int} (ha : vkcbInI64 a) (hb : vkcbInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [vkcb_bv64_ofInt_toInt ha, vkcb_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem vkcb_bv64_slt_iff {a b : Int} (ha : vkcbInI64 a) (hb : vkcbInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt, decide_eq_true_eq, vkcb_bv64_ofInt_toInt ha, vkcb_bv64_ofInt_toInt hb]

public theorem vkcb_bv64_slt_false {a b : Int} (ha : vkcbInI64 a) (hb : vkcbInI64 b)
    (h : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false) : ¬ a < b :=
  fun hlt => by rw [(vkcb_bv64_slt_iff ha hb).mpr hlt] at h; cases h

public theorem vkcb_bv64_shift_le_iff {v : Int} (hv : vkcbInI64 v) {B : Nat}
    (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkcb_bv64_ofInt_toInt hv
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

public theorem vkcb_bv64_shift_ok {v : Int} (hv : vkcbInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [vkcb_bv64_ofNat_toNat (by omega), vkcb_bv64_ofNat_toNat (by omega)] at h
  exact (vkcb_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem vkcb_bv64_shift_fail {v : Int} (hv : vkcbInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [vkcb_bv64_ofNat_toNat (by omega), vkcb_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((vkcb_bv64_shift_le_iff hv hB).mpr hb) h

public theorem vkcb_fail_iff {P : Prop} {k : Nat} (hk : k ≠ 1) (hk64 : k < 2 ^ 64)
    (hN : ¬ P) : BitVec.ofNat 64 k = 1#64 ↔ P :=
  ⟨fun h => absurd (by have := congrArg BitVec.toNat h
                       rw [vkcb_bv64_ofNat_toNat hk64] at this; exact this) hk,
   fun h => absurd h hN⟩

public theorem vkcb_sep_eq_weaken {P R : Mem 64 → Prop} {m mR : Mem 64}
    (hm : (P ⋆ Eq mR) m) (hR : R mR) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hR⟩

public theorem vkcb_surfRoAt_of_eq {P : Mem 64 → Prop} {m mR : Mem 64}
    {p : BitVec 64} {s : VkabSurfModel}
    (hm : (P ⋆ Eq mR) m) (hS : VkcbSurfRoAt p s mR) : VkcbSurfRoAt p s m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hS with ⟨hIn, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  exact ⟨hIn, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15, loadVal_frame hEq l16⟩

public theorem vkcb_word64Slots_append (base : BitVec 64) (a b : Nat) :
    VkcbWord64Slots base (a + b) =
      (VkcbWord64Slots base a ⋆
       VkcbWord64Slots (base + BitVec.ofNat 64 (8 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkcbWord64Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkcbWord64Slots]
    rw [ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * k) =
        base + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkcb_word64Slots_one_store {p : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkcbWord64Slots p 1 ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p v ⋆ R) (storeMem m i64 p v) := by
  simp only [VkcbWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hR⟩ :=
    sep_iff.mp (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m)
  exact store_cell64 v (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩)

public theorem vkcb_word64Slots_of_cell64 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkcbWord64Slots p 1 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hC, hR⟩ := sep_iff.mp hm
  have h1 : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨v, hC⟩, hR⟩
  simp only [VkcbWord64Slots]; fperm h1

public theorem vkcb_word64Array_append (base : BitVec 64) (xs ys : List Nat) :
    VkcbWord64ArrayAt base (xs ++ ys) =
      (VkcbWord64ArrayAt base xs ⋆
       VkcbWord64ArrayAt (base + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkcbWord64ArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkcbWord64ArrayAt]
    rw [ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * rest.length) =
        base + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkcb_i64Array_append (base : BitVec 64) (xs ys : List Int) :
    VkcbI64ArrayAt base (xs ++ ys) =
      (VkcbI64ArrayAt base xs ⋆
       VkcbI64ArrayAt (base + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkcbI64ArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkcbI64ArrayAt]
    rw [ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * rest.length) =
        base + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkcb_word64Slots_of_i64Array {base : BitVec 64} {xs : List Int}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkcbI64ArrayAt base xs ⋆ R) m) :
    (VkcbWord64Slots base xs.length ⋆ R) m := by
  induction xs generalizing base m R with
  | nil => simpa [VkcbI64ArrayAt, VkcbWord64Slots] using hm
  | cons x rest ih =>
    simp only [VkcbI64ArrayAt, List.length_cons, VkcbWord64Slots] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, ⟨_, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
      ((fun mx => vkcbInI64 x ∧ cell64 base (BitVec.ofInt 64 x) mx) ⋆
       (VkcbI64ArrayAt (base + 8#64) rest ⋆ R)) m)
    have hSub := ih (base := base + 8#64) (R := R) hRest
    have hEx : ((fun mx => ∃ w : BitVec 64, cell64 base w mx) ⋆
        (VkcbWord64Slots (base + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨BitVec.ofInt 64 x, hC⟩, hSub⟩
    fperm hEx

public theorem vkcb_word64Slots_of_word64Array {base : BitVec 64} {xs : List Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkcbWord64ArrayAt base xs ⋆ R) m) :
    (VkcbWord64Slots base xs.length ⋆ R) m := by
  induction xs generalizing base m R with
  | nil => simpa [VkcbWord64ArrayAt, VkcbWord64Slots] using hm
  | cons x rest ih =>
    simp only [VkcbWord64ArrayAt, List.length_cons, VkcbWord64Slots] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, ⟨_, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
      ((fun mx => x < 2 ^ 64 ∧ cell64 base (BitVec.ofNat 64 x) mx) ⋆
       (VkcbWord64ArrayAt (base + 8#64) rest ⋆ R)) m)
    have hSub := ih (base := base + 8#64) (R := R) hRest
    have hEx : ((fun mx => ∃ w : BitVec 64, cell64 base w mx) ⋆
        (VkcbWord64Slots (base + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨BitVec.ofNat 64 x, hC⟩, hSub⟩
    fperm hEx

public theorem vkcb_word64Array_load {base : BitVec 64} {xs : List Nat}
    {i : Nat} (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkcbWord64ArrayAt base xs ⋆ R) m) :
    xs[i]'hi < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs[i]'hi)) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      _ = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  rw [hsp, vkcb_word64Array_append, List.length_take_of_le (by omega)] at hm
  simp only [VkcbWord64ArrayAt] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨hLt, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => xs[i]'hi < 2 ^ 64 ∧
        cell64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 (xs[i]'hi)) mx) ⋆ _) m)
  exact ⟨hLt, loadVal_cell64 (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)⟩

public theorem vkcb_word64Array_store_set {base : BitVec 64} {xs : List Nat}
    {i v : Nat} (hi : i < xs.length) (hv : v < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkcbWord64ArrayAt base xs ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * i)) ∧
    (VkcbWord64ArrayAt base (xs.set i v) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      _ = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  have hspSet : xs.set i v = xs.take i ++ (v :: xs.drop (i + 1)) := by
    clear hm hv; induction xs generalizing i with
    | nil => simp at hi
    | cons x r ih =>
      cases i with
      | zero => simp
      | succ k => simp [ih (by simp at hi; omega)]
  rw [hsp, vkcb_word64Array_append, List.length_take_of_le (by omega)] at hm
  simp only [VkcbWord64ArrayAt] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => xs[i]'hi < 2 ^ 64 ∧
        cell64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 (xs[i]'hi)) mx) ⋆
     (VkcbWord64ArrayAt base (xs.take i) ⋆
      VkcbWord64ArrayAt (base + BitVec.ofNat 64 (8 * i) + 8#64) (xs.drop (i + 1)) ⋆ R)) m)
  obtain ⟨hOk, hSt⟩ := store_cell64 (BitVec.ofNat 64 v) (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)
  refine ⟨hOk, ?_⟩
  rw [hspSet, vkcb_word64Array_append, List.length_take_of_le (by omega)]
  simp only [VkcbWord64ArrayAt]
  obtain ⟨m1', m2', hu', hdj', hC', hRest'⟩ := sep_iff.mp hSt
  have hWrap : ((fun mx => v < 2 ^ 64 ∧
      cell64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v) mx) ⋆
      (VkcbWord64ArrayAt base (xs.take i) ⋆
       VkcbWord64ArrayAt (base + BitVec.ofNat 64 (8 * i) + 8#64) (xs.drop (i + 1)) ⋆ R))
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) :=
    sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨hv, hC'⟩, hRest'⟩
  fperm hWrap

public theorem vkcb_word64Slots_store_nat_at {base : BitVec 64} {xs : List Nat} {rem v : Nat}
    (hv : v < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkcbWord64ArrayAt base xs ⋆
           VkcbWord64Slots (base + BitVec.ofNat 64 (8 * xs.length)) (rem + 1) ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * xs.length)) ∧
    (VkcbWord64ArrayAt base (xs ++ [v]) ⋆
     VkcbWord64Slots (base + BitVec.ofNat 64 (8 * (xs.length + 1))) rem ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)) := by
  simp only [VkcbWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w0, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w, cell64 (base + BitVec.ofNat 64 (8 * xs.length)) w mx) ⋆
     (VkcbWord64ArrayAt base xs ⋆
      VkcbWord64Slots (base + BitVec.ofNat 64 (8 * xs.length) + 8#64) rem ⋆ R)) m)
  obtain ⟨hOk, hSt⟩ := store_cell64 (BitVec.ofNat 64 v) (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)
  refine ⟨hOk, ?_⟩
  have hptr : base + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
      base + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hptr] at hSt
  rw [vkcb_word64Array_append]; simp only [VkcbWord64ArrayAt]
  obtain ⟨m1', m2', hu', hdj', hC', hRest'⟩ := sep_iff.mp hSt
  have hW : ((fun mx => v < 2 ^ 64 ∧
      cell64 (base + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v) mx) ⋆
      (VkcbWord64ArrayAt base xs ⋆
       VkcbWord64Slots (base + BitVec.ofNat 64 (8 * (xs.length + 1))) rem ⋆ R))
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)) :=
    sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨hv, hC'⟩, hRest'⟩
  fperm hW

public theorem vkcb_word64Slots_store_i64_at {base : BitVec 64} {xs : List Int} {rem : Nat}
    {v : Int} (hv : vkcbInI64 v) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkcbI64ArrayAt base xs ⋆
           VkcbWord64Slots (base + BitVec.ofNat 64 (8 * xs.length)) (rem + 1) ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * xs.length)) ∧
    (VkcbI64ArrayAt base (xs ++ [v]) ⋆
     VkcbWord64Slots (base + BitVec.ofNat 64 (8 * (xs.length + 1))) rem ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofInt 64 v)) := by
  simp only [VkcbWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w0, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w, cell64 (base + BitVec.ofNat 64 (8 * xs.length)) w mx) ⋆
     (VkcbI64ArrayAt base xs ⋆
      VkcbWord64Slots (base + BitVec.ofNat 64 (8 * xs.length) + 8#64) rem ⋆ R)) m)
  obtain ⟨hOk, hSt⟩ := store_cell64 (BitVec.ofInt 64 v) (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)
  refine ⟨hOk, ?_⟩
  have hptr : base + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
      base + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hptr] at hSt
  rw [vkcb_i64Array_append]; simp only [VkcbI64ArrayAt]
  obtain ⟨m1', m2', hu', hdj', hC', hRest'⟩ := sep_iff.mp hSt
  have hW : ((fun mx => vkcbInI64 v ∧
      cell64 (base + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofInt 64 v) mx) ⋆
      (VkcbI64ArrayAt base xs ⋆
       VkcbWord64Slots (base + BitVec.ofNat 64 (8 * (xs.length + 1))) rem ⋆ R))
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofInt 64 v)) :=
    sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨hv, hC'⟩, hRest'⟩
  fperm hW

/-! ## 2. Exact 128-Bit Pure-GPR Arithmetic WP Proofs (`1`–`4`) -/

/-- 1. `brep_vkcb_umul64_hi`: exact unsigned 64×64 high word. -/
public theorem vkcb_umul64_hi_wp (Γ : Env) :
    ∀ xs m Q X, vkcbUmul64HiSpec xs m Q X → Func.wp Γ brep_vkcb_umul64_hi.body xs m Q X := by
  dsimp [brep_vkcb_umul64_hi, vkcbUmul64HiSpec]
  rintro ⟨ua, ub, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkcb_umul64_hi_body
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
      have ⟨hEq, hSumLt⟩ := vkcb_umul64_hi_exact ua.toNat ub.toNat ua.isLt ub.isLt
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
          BitVec.ofNat 64 (vkcbUmul64Hi ua.toNat ub.toNat) := by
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

/-- 2. `brep_vkcb_mul128_hi`: exact signed 64×64 high word. -/
public theorem vkcb_mul128_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkcb_umul64_hi" vkcbUmul64HiSpec) :
    ∀ xs m Q X, vkcbMul128HiSpec xs m Q X → Func.wp Γ brep_vkcb_mul128_hi.body xs m Q X := by
  dsimp [brep_vkcb_mul128_hi, vkcbMul128HiSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  have hEx := (vkcb_mul128_hi_exact a b).1
  have h0eq : (0#64 : BitVec 64) = (0 : BitVec 64) := rfl
  unfold Func.wp brep_vkcb_mul128_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, vkcbUmul64HiSpec]
      let uhi := BitVec.ofNat 64 (vkcbUmul64Hi a.toNat b.toNat)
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

/-- 3. `brep_vkcb_cmp_mul128`: exact overflow-free 128-bit `sign(a*b - c*d)`. -/
public theorem vkcb_cmp_mul128_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkcb_mul128_hi" vkcbMul128HiSpec) :
    ∀ xs m Q X, vkcbCmpMul128Spec xs m Q X → Func.wp Γ brep_vkcb_cmp_mul128.body xs m Q X := by
  dsimp [brep_vkcb_cmp_mul128, vkcbCmpMul128Spec]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X hQ
  have hEx := vkcb_cmp_mul128_exact a b c d
  unfold Func.wp brep_vkcb_cmp_mul128_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulHi
      dsimp only [vals, Arg.val, vkcbMul128HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMulHi
          dsimp only [vals, Arg.val, vkcbMul128HiSpec]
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
                simp only [h1f, h2f, hnl, hgt, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
            · ftactic =>
                rename_i h1f h2f h3f
                have hnl : ¬ (a * b < c * d) := fun h =>
                  h3f (by rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                have hng : ¬ (c * d < a * b) := fun h =>
                  hc (by rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                rw [← hEx] at hQ
                simp only [h1f, h2f, hnl, hng, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ

private theorem vkcb_i128Slot_eq (p : BitVec 64) :
    VkcbI128Slot p =
      ((fun mx => ∃ w, cell64 p w mx) ⋆
       ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ emp)) := by
  funext m; rfl

/-- 4. `brep_vkcb_store_sub_mul128`: exact signed 128-bit `a*b - c*d` into `*out`. -/
public theorem vkcb_store_sub_mul128_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkcb_mul128_hi" vkcbMul128HiSpec) :
    ∀ xs m Q X, vkcbStoreSubMul128Spec xs m Q X →
      Func.wp Γ brep_vkcb_store_sub_mul128.body xs m Q X := by
  dsimp [brep_vkcb_store_sub_mul128, vkcbStoreSubMul128Spec]
  rintro ⟨outPtr, a, b, c, d, ⟨⟩⟩ m Q X ⟨R, hlo, hhi, hMem, hQ⟩
  have hHold : VkcbHold (∀ m',
      (VkcbI128At outPtr (vkabI128OfInt (a.toInt * b.toInt - c.toInt * d.toInt)) ⋆ R) m' →
        Q (1#64, ()) m') := ⟨hQ⟩
  clear hQ
  have ⟨hLoBv, hHiBv, hLoLt, hHiIn⟩ := vkcb_sub_mul128_exact a b c d hlo hhi
  unfold Func.wp brep_vkcb_store_sub_mul128_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulHi
      dsimp only [vals, Arg.val, vkcbMul128HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMulHi
          dsimp only [vals, Arg.val, vkcbMul128HiSpec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_join_group (ts := [i64])
                (P := fun (brw, ()) ml => m = ml ∧ brw = if a * b < c * d then 1#64 else 0#64)
              · rintro _J ⟨brw, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                have hMem' : ((fun mx => ∃ w, cell64 outPtr w mx) ⋆
                    ((fun mx => ∃ w, cell64 (outPtr + 8#64) w mx) ⋆ R)) m := by
                  rw [vkcb_i128Slot_eq] at hMem
                  fperm hMem
                obtain ⟨m1, m2, hu, hdj, ⟨w0, hC0⟩, hRest0⟩ := sep_iff.mp hMem'
                obtain ⟨hOk0, hSt0⟩ := store_cell64 (a * b - c * d)
                  (sep_iff.mpr ⟨m1, m2, hu, hdj, hC0, hRest0⟩)
                obtain ⟨m3, m4, hu2, hdj2, ⟨w1, hC1⟩, hRest1⟩ := sep_iff.mp (fperm% hSt0 :
                  ((fun mx => ∃ w, cell64 (outPtr + 8#64) w mx) ⋆
                   (cell64 outPtr (a * b - c * d) ⋆ R)) _)
                let hiVal := BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt) -
                  BitVec.ofInt 64 (vkcbMul128Hi c.toInt d.toInt) -
                  (if a * b < c * d then 1#64 else 0#64)
                obtain ⟨hOk1, hSt1⟩ := store_cell64 hiVal
                  (sep_iff.mpr ⟨m3, m4, hu2, hdj2, hC1, hRest1⟩)
                sym =>
                  fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOk0
                  fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOk1
                  fsteps_nogrp
                  ftactic =>
                    apply hHold.val
                    have hCell : ((cell64 outPtr (BitVec.ofNat 64
                        (vkabI128OfInt (a.toInt * b.toInt - c.toInt * d.toInt)).lo) ⋆
                      cell64 (outPtr + 8#64) (BitVec.ofInt 64
                        (vkabI128OfInt (a.toInt * b.toInt - c.toInt * d.toInt)).hi)) ⋆ R)
                        (storeMem (storeMem m i64 outPtr (a * b - c * d))
                          i64 (outPtr + 8#64) hiVal) := by
                      rw [← hLoBv, ← hHiBv]; fperm hSt1
                    obtain ⟨ma, mb, hua, hdja, hPair, hRb⟩ := sep_iff.mp hCell
                    exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hLoLt, hHiIn, hPair⟩, hRb⟩
              · intro _J _hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlt : a * b < c * d := by
                        rw [BitVec.lt_def, BitVec.toNat_mul, BitVec.toNat_mul]; exact hc
                      exact ⟨rfl, by simp [hlt]⟩
                  · ftactic =>
                      have hnl : ¬ (a * b < c * d) := fun h =>
                        hc (by rw [← BitVec.toNat_mul,
                          ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                      exact ⟨rfl, by simp [hnl]⟩

/-! ## 3. Analytic Surface Validator WP Proof (`5`) -/

public theorem vkcb_surf_prod_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

private theorem vkcb_check_surf_orth_of_bv {s : VkabSurfModel}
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
  have hIn64 : ∀ {v B : Int}, -B ≤ v ∧ v ≤ B → B ≤ 2 ^ 62 → vkcbInI64 v := fun h hB => by
    unfold vkcbInI64; omega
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
  simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add] at huuE hvvE hwwE huvE hvwE hwuE
  simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add, vkcb_bv64_ofInt_sub] at hdetE
  exact
    ⟨(vkcb_bv64_ofInt_eq_iff (hIn64 huuB (by decide)) (hIn64 hs2B (by decide))).mp huuE,
     (vkcb_bv64_ofInt_eq_iff (hIn64 hvvB (by decide)) (hIn64 hs2B (by decide))).mp hvvE,
     (vkcb_bv64_ofInt_eq_iff (hIn64 hwwB (by decide)) (hIn64 hs2B (by decide))).mp hwwE,
     (vkcb_bv64_ofInt_eq_iff (hIn64 huvB (by decide)) ⟨by decide, by decide⟩).mp huvE,
     (vkcb_bv64_ofInt_eq_iff (hIn64 hvwB (by decide)) ⟨by decide, by decide⟩).mp hvwE,
     (vkcb_bv64_ofInt_eq_iff (hIn64 hwuB (by decide)) ⟨by decide, by decide⟩).mp hwuE,
     (vkcb_bv64_ofInt_eq_iff (hIn64 hdetB (by decide)) (hIn64 hs3B (by decide))).mp hdetE⟩

/-- 5. `brep_vkcb_check_surf`: fail-closed validator for 128-byte `BrepVkabSurf`. -/
public theorem vkcb_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, vkcbCheckSurfSpec xs m Q X → Func.wp Γ brep_vkcb_check_surf.body xs m Q X := by
  dsimp [brep_vkcb_check_surf, vkcbCheckSurfSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hNe0, s, hS, hQ⟩)
  · unfold Func.wp brep_vkcb_check_surf_body; sym => fsteps_nogrp
  · have hHold : VkcbHold (∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
        (rc = 1#64 ↔ VkabSurfValid s) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : VkcbHold (¬ VkabSurfValid s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (Or.inr rfl)
        (vkcb_fail_iff (k := 3) (by decide) (by decide) hN)⟩
    rcases hS with ⟨⟨hid32, hk32, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR,
        hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hr1R, hr2R⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkcb_bv32_zext64_toNat s.kind hk32
    have hscN := vkcb_bv64_ofNat_toNat hsc64
    unfold Func.wp brep_vkcb_check_surf_body
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply vkcb_wp_load32 lk
          fsteps_nogrp; ftactic => apply vkcb_wp_load64 lsc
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
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcx
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcy
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcz
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr2
                fsteps_nogrp
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail huzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail hvxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail hvyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkcb_bv64_shift_fail hvzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkcb_bv64_shift_fail hwxR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkcb_bv64_shift_fail hwyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkcb_bv64_shift_fail hwzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkcb_bv64_shift_fail hr1R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkcb_bv64_shift_fail hr2R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add, vkcb_bv64_ofInt_sub] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i hcxO hcyO hczO huxO huyO huzO hvxO hvyO hvzO hwxO hwyO hwzO
                      hr1O hr2O huuE hvvE hwwE huvE hvwE hwuE
                    have hcxB : vkabInCoord s.cx := vkcb_bv64_shift_ok hcxR (B :=
                      16384) (by decide) hcxO
                    have hcyB : vkabInCoord s.cy := vkcb_bv64_shift_ok hcyR (B :=
                      16384) (by decide) hcyO
                    have hczB : vkabInCoord s.cz := vkcb_bv64_shift_ok hczR (B :=
                      16384) (by decide) hczO
                    have huxB : vkabInFrame s.ux := vkcb_bv64_shift_ok huxR (B :=
                      1024) (by decide) huxO
                    have huyB : vkabInFrame s.uy := vkcb_bv64_shift_ok huyR (B :=
                      1024) (by decide) huyO
                    have huzB : vkabInFrame s.uz := vkcb_bv64_shift_ok huzR (B :=
                      1024) (by decide) huzO
                    have hvxB : vkabInFrame s.vx := vkcb_bv64_shift_ok hvxR (B :=
                      1024) (by decide) hvxO
                    have hvyB : vkabInFrame s.vy := vkcb_bv64_shift_ok hvyR (B :=
                      1024) (by decide) hvyO
                    have hvzB : vkabInFrame s.vz := vkcb_bv64_shift_ok hvzR (B :=
                      1024) (by decide) hvzO
                    have hwxB : vkabInFrame s.wx := vkcb_bv64_shift_ok hwxR (B :=
                      1024) (by decide) hwxO
                    have hwyB : vkabInFrame s.wy := vkcb_bv64_shift_ok hwyR (B :=
                      1024) (by decide) hwyO
                    have hwzB : vkabInFrame s.wz := vkcb_bv64_shift_ok hwzR (B :=
                      1024) (by decide) hwzO
                    have hr1B : vkabInCoord s.r1 := vkcb_bv64_shift_ok hr1R (B :=
                      16384) (by decide) hr1O
                    have hr2B : vkabInCoord s.r2 := vkcb_bv64_shift_ok hr2R (B :=
                      16384) (by decide) hr2O
                    have hOrth := vkcb_check_surf_orth_of_bv hscHi huxB huyB huzB hvxB hvyB hvzB
                      hwxB hwyB hwzB huuE hvvE hwwE huvE hvwE hwuE hc
                    have h0I64 : vkcbInI64 0 := ⟨by decide, by decide⟩
                    have hr1Le : (BitVec.ofInt 64 s.r1).sle (0 : BitVec 64) = true ↔ s.r1 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, vkcb_bv64_ofInt_toInt hr1R]; rfl
                    have hr2Le : (BitVec.ofInt 64 s.r2).sle (0 : BitVec 64) = true ↔ s.r2 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, vkcb_bv64_ofInt_toInt hr2R]; rfl
                    have hr2Ge : (BitVec.ofInt 64 s.r1).sle (BitVec.ofInt 64 s.r2) = true ↔
                      s.r1 ≤ s.r2 := by
                      rw [BitVec.sle_iff_toInt_le, vkcb_bv64_ofInt_toInt hr1R,
                        vkcb_bv64_ofInt_toInt hr2R]
                    have hKindVal : ∀ n : Nat, n < 2 ^ 64 →
                        ((BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 n) ↔
                          s.kind = n) := by
                      intro n hn
                      exact ⟨fun h => by have := congrArg BitVec.toNat h; rw [hkZ,
                        vkcb_bv64_ofNat_toNat hn] at this; exact this,
                             fun h => BitVec.eq_of_toNat_eq (by rw [hkZ, vkcb_bv64_ofNat_toNat hn,
                               h])⟩
                    have hCsOk : VkcbHold (
                        ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
                        (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
                        (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
                        Q (1#64, ()) m) :=
                      ⟨fun h1 h2 h3 => hHold.val 1#64 (Or.inl rfl)
                        ⟨fun _ => ⟨hid32, hkLe, hscLo, hscHi, hcxB, hcyB, hczB,
                          huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB, hr1B, hr2B,
                          hOrth.1, hOrth.2.1, hOrth.2.2.1, hOrth.2.2.2.1,
                          hOrth.2.2.2.2.1, hOrth.2.2.2.2.2.1, hOrth.2.2.2.2.2.2, h1, h2, h3⟩,
                         fun _ => rfl⟩⟩
                    clear lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lr1 lr2
                      hcxO hcyO hczO huxO huyO huzO hvxO hvyO hvzO hwxO hwyO hwzO hr1O hr2O
                      huuE hvvE hwwE huvE hvwE hwuE hc hcxR hcyR hczR huxR huyR huzR
                      hvxR hvyR hvzR hwxR hwyR hwzR hr1R hr2R hcxB hcyB hczB huxB huyB huzB
                      hvxB hvyB hvzB hwxB hwyB hwzB hr1B hr2B hOrth hid32 hk32 hsc64 hkLe
                      hscLo hscHi hNe0 _lid hHold hkZ h0I64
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
                                    have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                      hTor).1
                                    have := hr2Le.mp hc; omega
                              · ftactic =>
                                  rename_i hkt _
                                  have hTor : s.kind = vkabSurfTorus :=
                                    (hKindVal 4 (by decide)).mp hkt
                                  exact hF3.val fun h => by
                                    have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
                                  have hNt : s.kind ≠ vkabSurfTorus := fun h =>
                                    hc ((hKindVal 4 (by decide)).mpr h)
                                  exact hCsOk.val hCylSph hCone (fun h => absurd h hNt)
                          · intro _J2 _hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i hkc
                                  have hCo : s.kind = vkabSurfCone :=
                                    (hKindVal 2 (by decide)).mp hkc
                                  exact hF3.val fun h => by
                                    have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      hCo).1
                                    have := hr1Le.mp hc; omega
                              · ftactic =>
                                  rename_i hkc _
                                  have hCo : s.kind = vkabSurfCone :=
                                    (hKindVal 2 (by decide)).mp hkc
                                  exact hF3.val fun h => by
                                    have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
                                  have hNc : s.kind ≠ vkabSurfCone := fun h =>
                                    hc ((hKindVal 2 (by decide)).mpr h)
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
                          · ftactic => exact ⟨rfl, Or.inl ((hKindVal 1 (by decide)).mp hc)⟩
                          · ftactic => exact ⟨rfl, Or.inr ((hKindVal 3 (by decide)).mp hc)⟩
                          · ftactic =>
                              rename_i hne1
                              exact ⟨rfl, fun h => h.elim
                                (fun h1 => absurd ((hKindVal 1 (by decide)).mpr h1) hne1)
                                (fun h3 => absurd ((hKindVal 3 (by decide)).mpr h3) hc)⟩

/-! ## 4. Layer 1: Exact Plane-Quadric Conic WP Proof (`6`) -/

private theorem vkcb_conic2DSlot_split (p : BitVec 64) :
    VkcbConic2DSlot p =
      (VkcbI128Slot p ⋆ VkcbI128Slot (p + 16#64) ⋆ VkcbI128Slot (p + 32#64) ⋆
       VkcbI128Slot (p + 48#64) ⋆ VkcbI128Slot (p + 64#64) ⋆ VkcbI128Slot (p + 80#64) ⋆
       VkcbWord64Slots (p + 96#64) 1 ⋆ VkcbWord64Slots (p + 104#64) 1 ⋆
       VkcbWord64Slots (p + 112#64) 1 ⋆ VkcbWord64Slots (p + 120#64) 1) := by
  have h16 : (16 : Nat) = 2 + (2 + (2 + (2 + (2 + (2 + (1 + (1 + (1 + 1)))))))) := rfl
  have hEq : VkcbConic2DSlot p = VkcbWord64Slots p 16 := rfl
  have hI : ∀ a : BitVec 64, VkcbI128Slot a = VkcbWord64Slots a 2 := fun _ => rfl
  rw [hEq, h16]
  simp only [hI]
  repeat rw [vkcb_word64Slots_append]
  have hp1 : p + BitVec.ofNat 64 (8 * 2) = p + 16#64 := by congr 1
  have hp2 : p + 16#64 + BitVec.ofNat 64 (8 * 2) = p + 32#64 := by rw [BitVec.add_assoc]; congr 1
  have hp3 : p + 32#64 + BitVec.ofNat 64 (8 * 2) = p + 48#64 := by rw [BitVec.add_assoc]; congr 1
  have hp4 : p + 48#64 + BitVec.ofNat 64 (8 * 2) = p + 64#64 := by rw [BitVec.add_assoc]; congr 1
  have hp5 : p + 64#64 + BitVec.ofNat 64 (8 * 2) = p + 80#64 := by rw [BitVec.add_assoc]; congr 1
  have hp6 : p + 80#64 + BitVec.ofNat 64 (8 * 2) = p + 96#64 := by rw [BitVec.add_assoc]; congr 1
  have hp7 : p + 96#64 + BitVec.ofNat 64 (8 * 1) = p + 104#64 := by rw [BitVec.add_assoc]; congr 1
  have hp8 : p + 104#64 + BitVec.ofNat 64 (8 * 1) = p + 112#64 := by rw [BitVec.add_assoc]; congr 1
  have hp9 : p + 112#64 + BitVec.ofNat 64 (8 * 1) = p + 120#64 := by rw [BitVec.add_assoc]; congr 1
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkcb_conic_dot_bounds {pl q : VkabSurfModel} (hV : VkcbPlaneQuadricValid pl q) :
    let dx := pl.cx - q.cx; let dy := pl.cy - q.cy; let dz := pl.cz - q.cz
    let ax := pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz
    let ay := pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz
    let az := pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz
    let bx := pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz
    let by_ := pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz
    let bz := pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz
    let cx := dx * q.ux + dy * q.uy + dz * q.uz
    let cy := dx * q.vx + dy * q.vy + dz * q.vz
    let cz := dx * q.wx + dy * q.wy + dz * q.wz
    let nx := pl.wx * q.ux + pl.wy * q.uy + pl.wz * q.uz
    let ny := pl.wx * q.vx + pl.wy * q.vy + pl.wz * q.vz
    let nz := pl.wx * q.wx + pl.wy * q.wy + pl.wz * q.wz
    let hs := dx * pl.wx + dy * pl.wy + dz * pl.wz
    (-32768 ≤ dx ∧ dx ≤ 32768) ∧ (-32768 ≤ dy ∧ dy ≤ 32768) ∧ (-32768 ≤ dz ∧ dz ≤ 32768) ∧
    (-(3 * 2 ^ 20) ≤ ax ∧ ax ≤ 3 * 2 ^ 20) ∧ (-(3 * 2 ^ 20) ≤ ay ∧ ay ≤ 3 * 2 ^ 20) ∧
    (-(3 * 2 ^ 20) ≤ az ∧ az ≤ 3 * 2 ^ 20) ∧ (-(3 * 2 ^ 20) ≤ bx ∧ bx ≤ 3 * 2 ^ 20) ∧
    (-(3 * 2 ^ 20) ≤ by_ ∧ by_ ≤ 3 * 2 ^ 20) ∧ (-(3 * 2 ^ 20) ≤ bz ∧ bz ≤ 3 * 2 ^ 20) ∧
    (-(3 * 2 ^ 25) ≤ cx ∧ cx ≤ 3 * 2 ^ 25) ∧ (-(3 * 2 ^ 25) ≤ cy ∧ cy ≤ 3 * 2 ^ 25) ∧
    (-(3 * 2 ^ 25) ≤ cz ∧ cz ≤ 3 * 2 ^ 25) ∧ (-(3 * 2 ^ 20) ≤ nx ∧ nx ≤ 3 * 2 ^ 20) ∧
    (-(3 * 2 ^ 20) ≤ ny ∧ ny ≤ 3 * 2 ^ 20) ∧ (-(3 * 2 ^ 20) ≤ nz ∧ nz ≤ 3 * 2 ^ 20) ∧
    (-(3 * 2 ^ 25) ≤ hs ∧ hs ≤ 3 * 2 ^ 25) := by
  rcases hV with ⟨hPl, _, hQ, _⟩
  rcases hPl with ⟨_, _, _, _, hpcx, hpcy, hpcz, hpux, hpuy, hpuz, hpvx, hpvy, hpvz,
    hpwx, hpwy, hpwz, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hQ with ⟨_, _, _, _, hqcx, hqcy, hqcz, hqux, hquy, hquz, hqvx, hqvy, hqvz,
    hqwx, hqwy, hqwz, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold vkabInCoord vkabInFrame vkabCoordBound vkabFrameScaleMaxI at *
  have hdx : -32768 ≤ pl.cx - q.cx ∧ pl.cx - q.cx ≤ 32768 := by omega
  have hdy : -32768 ≤ pl.cy - q.cy ∧ pl.cy - q.cy ≤ 32768 := by omega
  have hdz : -32768 ≤ pl.cz - q.cz ∧ pl.cz - q.cz ≤ 32768 := by omega
  have hFF : ∀ a1 a2 a3 b1 b2 b3 : Int,
      (-1024 ≤ a1 ∧ a1 ≤ 1024) → (-1024 ≤ a2 ∧ a2 ≤ 1024) → (-1024 ≤ a3 ∧ a3 ≤ 1024) →
      (-1024 ≤ b1 ∧ b1 ≤ 1024) → (-1024 ≤ b2 ∧ b2 ≤ 1024) → (-1024 ≤ b3 ∧ b3 ≤ 1024) →
      -(3 * 2 ^ 20) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * 2 ^ 20 := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
    have := vkcb_surf_prod_bound ha1 hb1; have := vkcb_surf_prod_bound ha2 hb2
    have := vkcb_surf_prod_bound ha3 hb3; omega
  have hDF : ∀ a1 a2 a3 b1 b2 b3 : Int,
      (-32768 ≤ a1 ∧ a1 ≤ 32768) → (-32768 ≤ a2 ∧ a2 ≤ 32768) → (-32768 ≤ a3 ∧ a3 ≤ 32768) →
      (-1024 ≤ b1 ∧ b1 ≤ 1024) → (-1024 ≤ b2 ∧ b2 ≤ 1024) → (-1024 ≤ b3 ∧ b3 ≤ 1024) →
      -(3 * 2 ^ 25) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * 2 ^ 25 := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
    have := vkcb_surf_prod_bound ha1 hb1; have := vkcb_surf_prod_bound ha2 hb2
    have := vkcb_surf_prod_bound ha3 hb3; omega
  exact ⟨hdx, hdy, hdz,
    hFF _ _ _ _ _ _ hpux hpuy hpuz hqux hquy hquz,
    hFF _ _ _ _ _ _ hpux hpuy hpuz hqvx hqvy hqvz,
    hFF _ _ _ _ _ _ hpux hpuy hpuz hqwx hqwy hqwz,
    hFF _ _ _ _ _ _ hpvx hpvy hpvz hqux hquy hquz,
    hFF _ _ _ _ _ _ hpvx hpvy hpvz hqvx hqvy hqvz,
    hFF _ _ _ _ _ _ hpvx hpvy hpvz hqwx hqwy hqwz,
    hDF _ _ _ _ _ _ hdx hdy hdz hqux hquy hquz,
    hDF _ _ _ _ _ _ hdx hdy hdz hqvx hqvy hqvz,
    hDF _ _ _ _ _ _ hdx hdy hdz hqwx hqwy hqwz,
    hFF _ _ _ _ _ _ hpwx hpwy hpwz hqux hquy hquz,
    hFF _ _ _ _ _ _ hpwx hpwy hpwz hqvx hqvy hqvz,
    hFF _ _ _ _ _ _ hpwx hpwy hpwz hqwx hqwy hqwz,
    hDF _ _ _ _ _ _ hdx hdy hdz hpwx hpwy hpwz⟩

private theorem vkcb_conic_in64_of_bound {v B : Int} (h : -B ≤ v ∧ v ≤ B) (hB : B ≤ 2 ^ 62) :
    vkcbInI64 v := by unfold vkcbInI64; omega

private theorem vkcb_bv64_two_mul (x : Int) :
    (2 : BitVec 64) * BitVec.ofInt 64 x = BitVec.ofInt 64 (2 * x) :=
  vkcb_bv64_ofInt_mul 2 x

private theorem vkcb_conic_store_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {va vb vc vd : Arg Val i64} {a b c d : Int} {R : Mem 64 → Prop}
    (hSub : Γ.Has "brep_vkcb_store_sub_mul128" vkcbStoreSubMul128Spec)
    (hva : va.val = BitVec.ofInt 64 a) (hvb : vb.val = BitVec.ofInt 64 b)
    (hvc : vc.val = BitVec.ofInt 64 c) (hvd : vd.val = BitVec.ofInt 64 d)
    (ha : vkcbInI64 a) (hb : vkcbInI64 b) (hc : vkcbInI64 c) (hd : vkcbInI64 d)
    (hlo : -(2 ^ 127 : Int) ≤ a * b - c * d) (hhi : a * b - c * d < 2 ^ 127)
    (hMem : (VkcbI128Slot p ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ m', (VkcbI128At p (vkabI128OfInt (a * b - c * d)) ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call "brep_vkcb_store_sub_mul128" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (Arg.var p, va, vb, vc, vd, ()) k) m := by
  apply wp_call_of_spec; apply hSub
  dsimp only [vals, vkcbStoreSubMul128Spec]
  rw [hva, hvb, hvc, hvd, vkcb_bv64_ofInt_toInt ha, vkcb_bv64_ofInt_toInt hb,
      vkcb_bv64_ofInt_toInt hc, vkcb_bv64_ofInt_toInt hd]
  exact ⟨R, hlo, hhi, hMem, fun m' hm' => hk m' hm'⟩

private theorem vkcb_conic_kind_lt (pl q : VkabSurfModel) :
    (vkcbPlaneQuadricConic pl q).kind < 2 ^ 64 := by
  unfold vkcbPlaneQuadricConic vkcbPlaneQuadricConicInts
    vkcbConicEmpty vkcbConicPoint vkcbConicLine vkcbConicPairOfLines
    vkcbConicCircle vkcbConicEllipse vkcbConicParabola vkcbConicHyperbola
  by_cases h1 : q.kind = vkabSurfCylinder
  · simp only [h1, ↓reduceIte]
    split <;> (try dsimp only) <;> (try split) <;> (try split) <;> decide
  · simp only [h1, ↓reduceIte]
    by_cases h2 : q.kind = vkabSurfCone
    · simp only [h2, ↓reduceIte]
      split <;> (try split) <;> (try split) <;> decide
    · simp only [h2, ↓reduceIte]
      split <;> (try split) <;> decide

private theorem vkcb_conic_disc_in64 (pl q : VkabSurfModel) :
    vkcbInI64 (vkcbPlaneQuadricConic pl q).discSgn := by
  unfold vkcbPlaneQuadricConic vkcbPlaneQuadricConicInts vkcbCmpMul128 vkcbIntSign vkcbInI64
  by_cases h1 : q.kind = vkabSurfCylinder
  · simp only [h1, ↓reduceIte]; split <;> (try dsimp only) <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : q.kind = vkabSurfCone
    · simp only [h2, ↓reduceIte]; split <;> (try split) <;> omega
    · simp only [h2, ↓reduceIte]; omega

private theorem vkcb_conic_apex_eq (pl q : VkabSurfModel) :
    (vkcbPlaneQuadricConic pl q).apexDist =
      (pl.cx - q.cx) * pl.wx + (pl.cy - q.cy) * pl.wy + (pl.cz - q.cz) * pl.wz := by
  unfold vkcbPlaneQuadricConic vkcbPlaneQuadricConicInts
  by_cases h1 : q.kind = vkabSurfCylinder
  · simp only [h1, ↓reduceIte]; split <;> rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : q.kind = vkabSurfCone
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]

private theorem vkcb_conic_flags_lt (pl q : VkabSurfModel) :
    (vkcbPlaneQuadricConic pl q).flags < 2 ^ 64 := by
  unfold vkcbPlaneQuadricConic
  dsimp only
  split <;> decide

private structure VkcbConicIn64
    (ax ay az bx by_ bz cx cy cz nx ny nz hs scq scp r1 r2 : Int) : Prop where
  r1s : vkcbInI64 (scq * r1)
  r1_2 : vkcbInI64 (r1 * r1)
  r2_2 : vkcbInI64 (r2 * r2)
  a2 : vkcbInI64 (ax * ax + ay * ay)
  ab2 : vkcbInI64 (2 * (ax * bx + ay * by_))
  b2 : vkcbInI64 (bx * bx + by_ * by_)
  ac2 : vkcbInI64 (2 * (ax * cx + ay * cy))
  bc2 : vkcbInI64 (2 * (bx * cx + by_ * cy))
  c2 : vkcbInI64 (cx * cx + cy * cy)
  az2 : vkcbInI64 (az * az)
  abz2 : vkcbInI64 (2 * (az * bz))
  bz2 : vkcbInI64 (bz * bz)
  acz2 : vkcbInI64 (2 * (az * cz))
  bcz2 : vkcbInI64 (2 * (bz * cz))
  cz2 : vkcbInI64 (cz * cz)
  a3 : vkcbInI64 (ax * ax + ay * ay + az * az)
  ab3 : vkcbInI64 (2 * (ax * bx + ay * by_ + az * bz))
  b3 : vkcbInI64 (bx * bx + by_ * by_ + bz * bz)
  ac3 : vkcbInI64 (2 * (ax * cx + ay * cy + az * cz))
  bc3 : vkcbInI64 (2 * (bx * cx + by_ * cy + bz * cz))
  c3 : vkcbInI64 (cx * cx + cy * cy + cz * cz)
  nxy2 : vkcbInI64 (nx * nx + ny * ny)
  nz2 : vkcbInI64 (nz * nz)
  nxI : vkcbInI64 nx
  nyI : vkcbInI64 ny
  nzI : vkcbInI64 nz
  hsI : vkcbInI64 hs
  hs2 : vkcbInI64 (hs * hs)
  pr1_2 : vkcbInI64 ((scp * r1) * (scp * r1))

private theorem vkcb_conic_all_in64
    {ax ay az bx by_ bz cx cy cz nx ny nz hs scq scp r1 r2 : Int}
    (hAx : -(3 * 2 ^ 20) ≤ ax ∧ ax ≤ 3 * 2 ^ 20) (hAy : -(3 * 2 ^ 20) ≤ ay ∧ ay ≤ 3 * 2 ^ 20)
    (hAz : -(3 * 2 ^ 20) ≤ az ∧ az ≤ 3 * 2 ^ 20) (hBx : -(3 * 2 ^ 20) ≤ bx ∧ bx ≤ 3 * 2 ^ 20)
    (hBy : -(3 * 2 ^ 20) ≤ by_ ∧ by_ ≤ 3 * 2 ^ 20) (hBz : -(3 * 2 ^ 20) ≤ bz ∧ bz ≤ 3 * 2 ^ 20)
    (hCx : -(3 * 2 ^ 25) ≤ cx ∧ cx ≤ 3 * 2 ^ 25) (hCy : -(3 * 2 ^ 25) ≤ cy ∧ cy ≤ 3 * 2 ^ 25)
    (hCz : -(3 * 2 ^ 25) ≤ cz ∧ cz ≤ 3 * 2 ^ 25) (hNx : -(3 * 2 ^ 20) ≤ nx ∧ nx ≤ 3 * 2 ^ 20)
    (hNy : -(3 * 2 ^ 20) ≤ ny ∧ ny ≤ 3 * 2 ^ 20) (hNz : -(3 * 2 ^ 20) ≤ nz ∧ nz ≤ 3 * 2 ^ 20)
    (hHs : -(3 * 2 ^ 25) ≤ hs ∧ hs ≤ 3 * 2 ^ 25)
    (hScq : -1024 ≤ scq ∧ scq ≤ 1024) (hScp : -1024 ≤ scp ∧ scp ≤ 1024)
    (hR1 : -16384 ≤ r1 ∧ r1 ≤ 16384) (hR2 : -16384 ≤ r2 ∧ r2 ≤ 16384) :
    VkcbConicIn64 ax ay az bx by_ bz cx cy cz nx ny nz hs scq scp r1 r2 := by
  have h1 := vkcb_surf_prod_bound hScq hR1; have h2 := vkcb_surf_prod_bound hScp hR1
  have h3 := vkcb_surf_prod_bound hR1 hR1; have h4 := vkcb_surf_prod_bound hR2 hR2
  have h5 := vkcb_surf_prod_bound h2 h2; have h6 := vkcb_surf_prod_bound hHs hHs
  have hAx2 := vkcb_surf_prod_bound hAx hAx; have hAy2 := vkcb_surf_prod_bound hAy hAy
  have hAz2 := vkcb_surf_prod_bound hAz hAz; have hBx2 := vkcb_surf_prod_bound hBx hBx
  have hBy2 := vkcb_surf_prod_bound hBy hBy; have hBz2 := vkcb_surf_prod_bound hBz hBz
  have hCx2 := vkcb_surf_prod_bound hCx hCx; have hCy2 := vkcb_surf_prod_bound hCy hCy
  have hCz2 := vkcb_surf_prod_bound hCz hCz; have hNx2 := vkcb_surf_prod_bound hNx hNx
  have hNy2 := vkcb_surf_prod_bound hNy hNy; have hNz2 := vkcb_surf_prod_bound hNz hNz
  have hABx := vkcb_surf_prod_bound hAx hBx; have hABy := vkcb_surf_prod_bound hAy hBy
  have hABz := vkcb_surf_prod_bound hAz hBz; have hACx := vkcb_surf_prod_bound hAx hCx
  have hACy := vkcb_surf_prod_bound hAy hCy; have hACz := vkcb_surf_prod_bound hAz hCz
  have hBCx := vkcb_surf_prod_bound hBx hCx; have hBCy := vkcb_surf_prod_bound hBy hCy
  have hBCz := vkcb_surf_prod_bound hBz hCz
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem vkcb_conic_cyl_unpack {pl q : VkabSurfModel} (hCyl : q.kind = vkabSurfCylinder)
    {ax ay bx by_ cx cy nx ny nz hs : Int}
    (hax : pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz = ax)
    (hay : pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz = ay)
    (hbx : pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz = bx)
    (hby : pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz = by_)
    (hcx : (pl.cx - q.cx) * q.ux + (pl.cy - q.cy) * q.uy + (pl.cz - q.cz) * q.uz = cx)
    (hcy : (pl.cx - q.cx) * q.vx + (pl.cy - q.cy) * q.vy + (pl.cz - q.cz) * q.vz = cy)
    (hnx : pl.wx * q.ux + pl.wy * q.uy + pl.wz * q.uz = nx)
    (hny : pl.wx * q.vx + pl.wy * q.vy + pl.wz * q.vz = ny)
    (hnz : pl.wx * q.wx + pl.wy * q.wy + pl.wz * q.wz = nz)
    (hhs : (pl.cx - q.cx) * pl.wx + (pl.cy - q.cy) * pl.wy + (pl.cz - q.cz) * pl.wz = hs) :
    let res := vkcbPlaneQuadricConic pl q
    let r1s := (q.frameScale : Int) * q.r1
    let pr1 := (pl.frameScale : Int) * q.r1
    res.a = vkabI128OfInt (1 * (ax * ax + ay * ay) - 0 * 0) ∧
    res.b = vkabI128OfInt (1 * (2 * (ax * bx + ay * by_)) - 0 * 0) ∧
    res.c = vkabI128OfInt (1 * (bx * bx + by_ * by_) - 0 * 0) ∧
    res.d = vkabI128OfInt (1 * (2 * (ax * cx + ay * cy)) - 0 * 0) ∧
    res.e = vkabI128OfInt (1 * (2 * (bx * cx + by_ * cy)) - 0 * 0) ∧
    res.f = vkabI128OfInt (1 * (cx * cx + cy * cy) - r1s * r1s) ∧
    res.kind = (if nz ≠ 0 then
                  if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse
                else if hs * hs < pr1 * pr1 then vkcbConicPairOfLines
                else if hs * hs = pr1 * pr1 then vkcbConicLine
                else vkcbConicEmpty) ∧
    res.discSgn = (if nz ≠ 0 then -1 else 0) := by
  unfold vkcbPlaneQuadricConic vkcbPlaneQuadricConicInts
  simp only [hCyl, ↓reduceIte, hax, hay, hbx, hby, hcx, hcy, hnx, hny, hnz, hhs,
    Int.one_mul, Int.mul_zero, Int.sub_zero]
  by_cases h0 : nz = 0 <;> simp [h0]

private theorem vkcb_conic_cone_unpack {pl q : VkabSurfModel} (hCone : q.kind = vkabSurfCone)
    {ax ay az bx by_ bz cx cy cz nx ny nz hs : Int}
    (hax : pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz = ax)
    (hay : pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz = ay)
    (haz : pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz = az)
    (hbx : pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz = bx)
    (hby : pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz = by_)
    (hbz : pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz = bz)
    (hcx : (pl.cx - q.cx) * q.ux + (pl.cy - q.cy) * q.uy + (pl.cz - q.cz) * q.uz = cx)
    (hcy : (pl.cx - q.cx) * q.vx + (pl.cy - q.cy) * q.vy + (pl.cz - q.cz) * q.vz = cy)
    (hcz : (pl.cx - q.cx) * q.wx + (pl.cy - q.cy) * q.wy + (pl.cz - q.cz) * q.wz = cz)
    (hnx : pl.wx * q.ux + pl.wy * q.uy + pl.wz * q.uz = nx)
    (hny : pl.wx * q.vx + pl.wy * q.vy + pl.wz * q.vz = ny)
    (hnz : pl.wx * q.wx + pl.wy * q.wy + pl.wz * q.wz = nz)
    (hhs : (pl.cx - q.cx) * pl.wx + (pl.cy - q.cy) * pl.wy + (pl.cz - q.cz) * pl.wz = hs) :
    let res := vkcbPlaneQuadricConic pl q
    let r1_2 := q.r1 * q.r1
    let r2_2 := q.r2 * q.r2
    let sig := vkcbCmpMul128 r2_2 (nz * nz) r1_2 (nx * nx + ny * ny)
    res.a = vkabI128OfInt (r2_2 * (ax * ax + ay * ay) - r1_2 * (az * az)) ∧
    res.b = vkabI128OfInt (r2_2 * (2 * (ax * bx + ay * by_)) - r1_2 * (2 * (az * bz))) ∧
    res.c = vkabI128OfInt (r2_2 * (bx * bx + by_ * by_) - r1_2 * (bz * bz)) ∧
    res.d = vkabI128OfInt (r2_2 * (2 * (ax * cx + ay * cy)) - r1_2 * (2 * (az * cz))) ∧
    res.e = vkabI128OfInt (r2_2 * (2 * (bx * cx + by_ * cy)) - r1_2 * (2 * (bz * cz))) ∧
    res.f = vkabI128OfInt (r2_2 * (cx * cx + cy * cy) - r1_2 * (cz * cz)) ∧
    res.kind = (if hs ≠ 0 then
                  if 0 < sig then
                    if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse
                  else if sig = 0 then vkcbConicParabola
                  else vkcbConicHyperbola
                else if 0 < sig then vkcbConicPoint
                else if sig = 0 then vkcbConicLine
                else vkcbConicPairOfLines) ∧
    res.discSgn = -sig := by
  unfold vkcbPlaneQuadricConic vkcbPlaneQuadricConicInts
  simp only [hCone, vkabSurfCylinder, vkabSurfCone, Nat.reduceEqDiff, ↓reduceIte,
    hax, hay, haz, hbx, hby, hbz, hcx, hcy, hcz, hnx, hny, hnz, hhs]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem vkcb_conic_sph_unpack {pl q : VkabSurfModel} (hSph : q.kind = vkabSurfSphere)
    {ax ay az bx by_ bz cx cy cz hs : Int}
    (hax : pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz = ax)
    (hay : pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz = ay)
    (haz : pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz = az)
    (hbx : pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz = bx)
    (hby : pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz = by_)
    (hbz : pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz = bz)
    (hcx : (pl.cx - q.cx) * q.ux + (pl.cy - q.cy) * q.uy + (pl.cz - q.cz) * q.uz = cx)
    (hcy : (pl.cx - q.cx) * q.vx + (pl.cy - q.cy) * q.vy + (pl.cz - q.cz) * q.vz = cy)
    (hcz : (pl.cx - q.cx) * q.wx + (pl.cy - q.cy) * q.wy + (pl.cz - q.cz) * q.wz = cz)
    (hhs : (pl.cx - q.cx) * pl.wx + (pl.cy - q.cy) * pl.wy + (pl.cz - q.cz) * pl.wz = hs) :
    let res := vkcbPlaneQuadricConic pl q
    let r1s := (q.frameScale : Int) * q.r1
    let pr1 := (pl.frameScale : Int) * q.r1
    res.a = vkabI128OfInt (1 * (ax * ax + ay * ay + az * az) - 0 * 0) ∧
    res.b = vkabI128OfInt (1 * (2 * (ax * bx + ay * by_ + az * bz)) - 0 * 0) ∧
    res.c = vkabI128OfInt (1 * (bx * bx + by_ * by_ + bz * bz) - 0 * 0) ∧
    res.d = vkabI128OfInt (1 * (2 * (ax * cx + ay * cy + az * cz)) - 0 * 0) ∧
    res.e = vkabI128OfInt (1 * (2 * (bx * cx + by_ * cy + bz * cz)) - 0 * 0) ∧
    res.f = vkabI128OfInt (1 * (cx * cx + cy * cy + cz * cz) - r1s * r1s) ∧
    res.kind = (if hs * hs < pr1 * pr1 then vkcbConicCircle
                else if hs * hs = pr1 * pr1 then vkcbConicPoint
                else vkcbConicEmpty) ∧
    res.discSgn = -1 := by
  unfold vkcbPlaneQuadricConic vkcbPlaneQuadricConicInts
  simp only [hSph, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere, Nat.reduceEqDiff, ↓reduceIte,
    hax, hay, haz, hbx, hby, hbz, hcx, hcy, hcz, hhs, Int.one_mul, Int.mul_zero, Int.sub_zero]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem vkcb_conic_i128_bounds {pl q : VkabSurfModel} (hV : VkcbPlaneQuadricValid pl q)
    {ax ay az bx by_ bz cx cy cz hs : Int}
    (hax : pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz = ax)
    (hay : pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz = ay)
    (haz : pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz = az)
    (hbx : pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz = bx)
    (hby : pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz = by_)
    (hbz : pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz = bz)
    (hcx : (pl.cx - q.cx) * q.ux + (pl.cy - q.cy) * q.uy + (pl.cz - q.cz) * q.uz = cx)
    (hcy : (pl.cx - q.cx) * q.vx + (pl.cy - q.cy) * q.vy + (pl.cz - q.cz) * q.vz = cy)
    (hcz : (pl.cx - q.cx) * q.wx + (pl.cy - q.cy) * q.wy + (pl.cz - q.cz) * q.wz = cz)
    (hhs : (pl.cx - q.cx) * pl.wx + (pl.cy - q.cy) * pl.wy + (pl.cz - q.cz) * pl.wz = hs) :
    let r1s := (q.frameScale : Int) * q.r1
    let r1_2 := q.r1 * q.r1
    let r2_2 := q.r2 * q.r2
    (q.kind = vkabSurfCylinder →
      (-(2 ^ 127 : Int) ≤ 1 * (ax * ax + ay * ay) - 0 * 0 ∧
        1 * (ax * ax + ay * ay) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (2 * (ax * bx + ay * by_)) - 0 * 0 ∧
        1 * (2 * (ax * bx + ay * by_)) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (bx * bx + by_ * by_) - 0 * 0 ∧
        1 * (bx * bx + by_ * by_) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (2 * (ax * cx + ay * cy)) - 0 * 0 ∧
        1 * (2 * (ax * cx + ay * cy)) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (2 * (bx * cx + by_ * cy)) - 0 * 0 ∧
        1 * (2 * (bx * cx + by_ * cy)) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (cx * cx + cy * cy) - r1s * r1s ∧
        1 * (cx * cx + cy * cy) - r1s * r1s < 2 ^ 127)) ∧
    (q.kind = vkabSurfCone →
      (-(2 ^ 127 : Int) ≤ r2_2 * (ax * ax + ay * ay) - r1_2 * (az * az) ∧
        r2_2 * (ax * ax + ay * ay) - r1_2 * (az * az) < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ r2_2 * (2 * (ax * bx + ay * by_)) - r1_2 * (2 * (az * bz)) ∧
        r2_2 * (2 * (ax * bx + ay * by_)) - r1_2 * (2 * (az * bz)) < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ r2_2 * (bx * bx + by_ * by_) - r1_2 * (bz * bz) ∧
        r2_2 * (bx * bx + by_ * by_) - r1_2 * (bz * bz) < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ r2_2 * (2 * (ax * cx + ay * cy)) - r1_2 * (2 * (az * cz)) ∧
        r2_2 * (2 * (ax * cx + ay * cy)) - r1_2 * (2 * (az * cz)) < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ r2_2 * (2 * (bx * cx + by_ * cy)) - r1_2 * (2 * (bz * cz)) ∧
        r2_2 * (2 * (bx * cx + by_ * cy)) - r1_2 * (2 * (bz * cz)) < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ r2_2 * (cx * cx + cy * cy) - r1_2 * (cz * cz) ∧
        r2_2 * (cx * cx + cy * cy) - r1_2 * (cz * cz) < 2 ^ 127)) ∧
    (q.kind = vkabSurfSphere →
      (-(2 ^ 127 : Int) ≤ 1 * (ax * ax + ay * ay + az * az) - 0 * 0 ∧
        1 * (ax * ax + ay * ay + az * az) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (2 * (ax * bx + ay * by_ + az * bz)) - 0 * 0 ∧
        1 * (2 * (ax * bx + ay * by_ + az * bz)) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (bx * bx + by_ * by_ + bz * bz) - 0 * 0 ∧
        1 * (bx * bx + by_ * by_ + bz * bz) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (2 * (ax * cx + ay * cy + az * cz)) - 0 * 0 ∧
        1 * (2 * (ax * cx + ay * cy + az * cz)) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (2 * (bx * cx + by_ * cy + bz * cz)) - 0 * 0 ∧
        1 * (2 * (bx * cx + by_ * cy + bz * cz)) - 0 * 0 < 2 ^ 127) ∧
      (-(2 ^ 127 : Int) ≤ 1 * (cx * cx + cy * cy + cz * cz) - r1s * r1s ∧
        1 * (cx * cx + cy * cy + cz * cz) - r1s * r1s < 2 ^ 127)) := by
  have hB := vkcb_conic_intermediate_bounds hV
  unfold vkcbPlaneQuadricConicInts at hB
  dsimp only at hB ⊢
  simp only [hax, hay, haz, hbx, hby, hbz, hcx, hcy, hcz, hhs,
    Int.one_mul, Int.mul_zero, Int.sub_zero] at hB ⊢
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · simp only [h1, ↓reduceIte] at hB
    split at hB <;> exact ⟨⟨hB.1, hB.2.1⟩, ⟨hB.2.2.1, hB.2.2.2.1⟩, ⟨hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩,
      ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩, ⟨hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  · simp only [h2, vkabSurfCylinder, vkabSurfCone, Nat.reduceEqDiff, ↓reduceIte] at hB
    exact ⟨⟨hB.1, hB.2.1⟩, ⟨hB.2.2.1, hB.2.2.2.1⟩, ⟨hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩,
      ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩, ⟨hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  · simp only [h3, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere, Nat.reduceEqDiff,
      ↓reduceIte] at hB
    exact ⟨⟨hB.1, hB.2.1⟩, ⟨hB.2.2.1, hB.2.2.2.1⟩, ⟨hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩,
      ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩, ⟨hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

private theorem vkcb_conic_finish_mem {outPtr : BitVec 64} {res : VkcbConic2DModel}
    {R : Mem 64 → Prop} {mR mFin : Mem 64}
    (hKlt : res.kind < 2 ^ 64) (hDsIn : vkcbInI64 res.discSgn)
    (hHsIn : vkcbInI64 res.apexDist) (hFlLt : res.flags < 2 ^ 64) (hRmR : R mR)
    (hSt120 : (cell64 (outPtr + 120#64) (BitVec.ofNat 64 res.flags) ⋆
      (VkcbI128At outPtr res.a ⋆ VkcbI128At (outPtr + 16#64) res.b ⋆
       VkcbI128At (outPtr + 32#64) res.c ⋆ VkcbI128At (outPtr + 48#64) res.d ⋆
       VkcbI128At (outPtr + 64#64) res.e ⋆ VkcbI128At (outPtr + 80#64) res.f ⋆
       cell64 (outPtr + 96#64) (BitVec.ofNat 64 res.kind) ⋆
       cell64 (outPtr + 104#64) (BitVec.ofInt 64 res.discSgn) ⋆
       cell64 (outPtr + 112#64) (BitVec.ofInt 64 res.apexDist) ⋆ Eq mR)) mFin) :
    (VkcbConic2DAt outPtr res ⋆ R) mFin := by
  have hFin := vkcb_sep_eq_weaken (fperm% hSt120 :
    ((VkcbI128At outPtr res.a ⋆ VkcbI128At (outPtr + 16#64) res.b ⋆
      VkcbI128At (outPtr + 32#64) res.c ⋆ VkcbI128At (outPtr + 48#64) res.d ⋆
      VkcbI128At (outPtr + 64#64) res.e ⋆ VkcbI128At (outPtr + 80#64) res.f ⋆
      cell64 (outPtr + 96#64) (BitVec.ofNat 64 res.kind) ⋆
      cell64 (outPtr + 104#64) (BitVec.ofInt 64 res.discSgn) ⋆
      cell64 (outPtr + 112#64) (BitVec.ofInt 64 res.apexDist) ⋆
      cell64 (outPtr + 120#64) (BitVec.ofNat 64 res.flags)) ⋆ Eq mR) mFin) hRmR
  obtain ⟨ma, mb, hua, hdja, hRec, hRb⟩ := sep_iff.mp hFin
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hKlt, hDsIn, hHsIn, hFlLt, hRec⟩, hRb⟩

private theorem vkcb_load64_of_eq_right {P : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64}
    (h : (P ⋆ Eq mR) m) (hl : loadVal mR i64 a = some v) : loadVal m i64 a = some v :=
  loadVal_frame (fperm% h : (Eq mR ⋆ P) m) hl

private theorem vkcb_wp_passthru1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64]}
    {body : Tup Cont [[i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil) body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkcb_wp_passthru2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64, i64]}
    {body : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64, i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private def vkcbConicPre6 (outPtr : BitVec 64) (res : VkcbConic2DModel) (mR : Mem 64) :
    Mem 64 → Prop :=
  VkcbI128At outPtr res.a ⋆ VkcbI128At (outPtr + 16#64) res.b ⋆
  VkcbI128At (outPtr + 32#64) res.c ⋆ VkcbI128At (outPtr + 48#64) res.d ⋆
  VkcbI128At (outPtr + 64#64) res.e ⋆ VkcbI128At (outPtr + 80#64) res.f ⋆
  VkcbWord64Slots (outPtr + 96#64) 1 ⋆ VkcbWord64Slots (outPtr + 104#64) 1 ⋆
  VkcbWord64Slots (outPtr + 112#64) 1 ⋆ VkcbWord64Slots (outPtr + 120#64) 1 ⋆ Eq mR

private theorem vkcb_conic_circ_ell_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J : Cont [i64]} {nx ny : Int} {kRes : Nat}
    (hnx : vkcbInI64 nx) (hny : vkcbInI64 ny)
    (hk : kRes = if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse)
    (hJ : J (BitVec.ofNat 64 kRes, ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                   args := (Arg.var (BitVec.ofInt 64 nx), Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 ny), Arg.imm 0, ()) } fun c2 =>
           Expr.jnz (Arg.var c2.1) (Expr.jump J (Arg.imm 4, ()))
             (Expr.jump J (Arg.imm 5, ())))
         (Expr.jump J (Arg.imm 5, ()))) m := by
  have h0 : vkcbInI64 0 := ⟨by decide, by decide⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hnxEq
        have h1 := (vkcb_bv64_ofInt_eq_iff hnx h0).mp hnxEq
        have h2 := (vkcb_bv64_ofInt_eq_iff hny h0).mp hc
        have hEq : kRes = 4 := by rw [hk]; simp only [h1, h2, and_self, ↓reduceIte]
        rw [hEq] at hJ; exact hJ
    · ftactic =>
        have h2 : ny ≠ 0 := fun e => hc ((vkcb_bv64_ofInt_eq_iff hny h0).mpr e)
        have hEq : kRes = 5 := by rw [hk]; simp only [h2, and_false, ↓reduceIte]
        rw [hEq] at hJ; exact hJ
    · ftactic =>
        have h1 : nx ≠ 0 := fun e => hc ((vkcb_bv64_ofInt_eq_iff hnx h0).mpr e)
        have hEq : kRes = 5 := by rw [hk]; simp only [h1, false_and, ↓reduceIte]
        rw [hEq] at hJ; exact hJ

private theorem vkcb_conic_cmp3_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J : Cont [i64]} {a b : Int} {kLt kEq kGt kRes : Nat}
    (ha : vkcbInI64 a) (hb : vkcbInI64 b)
    (hk : kRes = if a < b then kLt else if a = b then kEq else kGt)
    (hJ : J (BitVec.ofNat 64 kRes, ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                   args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
       fun c1 =>
       Expr.jnz (Arg.var c1.1) (Expr.jump J (Arg.imm (Int.ofNat kLt), ()))
         (.group (sig := [[i64]])
           (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil)
           (fun Js2 =>
             Expr.let_ { sig := [i64, i64],
                         code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                         args := (Arg.var (BitVec.ofInt 64 a),
                           Arg.var (BitVec.ofInt 64 b), ()) } fun c2 =>
             Expr.jnz (Arg.var c2.1) (Expr.jump Js2.1 (Arg.imm (Int.ofNat kEq), ()))
               (Expr.jump Js2.1 (Arg.imm (Int.ofNat kGt), ()))))) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt := (vkcb_bv64_slt_iff ha hb).mp hc
        have hEq : kRes = kLt := by rw [hk]; simp only [hlt, ↓reduceIte]
        rw [hEq, ← BitVec.ofInt_natCast] at hJ; exact hJ
    · ftactic =>
        have hnl := vkcb_bv64_slt_false ha hb hc
        apply vkcb_wp_passthru1 (P := fun (k, ()) ml => ml = m ∧ k = BitVec.ofNat 64 kRes)
          (by rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hJ)
        intro _Jk2 _hJk2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have heq := (vkcb_bv64_ofInt_eq_iff ha hb).mp hc
              exact ⟨rfl, by rw [hk]; simp only [hnl, ↓reduceIte]; simp only [heq, ↓reduceIte]; rfl⟩
          · ftactic =>
              have hne : a ≠ b := fun e => hc ((vkcb_bv64_ofInt_eq_iff ha hb).mpr e)
              exact ⟨rfl, by rw [hk]; simp only [hnl, hne, ↓reduceIte]; rfl⟩

private theorem vkcb_conic_cone_sig_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J : Cont [i64]} {hs sig nx ny : Int} {kRes : Nat}
    (hhs : vkcbInI64 hs) (hsig : vkcbInI64 sig) (hnx : vkcbInI64 nx) (hny : vkcbInI64 ny)
    (hk : kRes = if hs ≠ 0 then
        (if 0 < sig then (if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse)
         else if sig = 0 then vkcbConicParabola else vkcbConicHyperbola)
      else
        (if 0 < sig then vkcbConicPoint
         else if sig = 0 then vkcbConicLine else vkcbConicPairOfLines))
    (hJ : J (BitVec.ofNat 64 kRes, ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                   args := (Arg.var (BitVec.ofInt 64 hs), Arg.imm 0, ()) } fun c0 =>
       Expr.jnz (Arg.var c0.1)
         (.group (sig := [[i64]])
           (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil)
           (fun J1 =>
             Expr.let_ { sig := [i64, i64],
                         code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                         args := (Arg.var (BitVec.ofInt 64 sig), Arg.imm 0, ()) } fun c1 =>
             Expr.jnz (Arg.var c1.1)
               (.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun p => Expr.jump J1.1 (Arg.var p.1, ())) Blocks.nil)
                 (fun Jc =>
                   Expr.let_ { sig := [i64, i64],
                               code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                               args := (Arg.var (BitVec.ofInt 64 nx), Arg.imm 0, ()) } fun cx =>
                   Expr.jnz (Arg.var cx.1)
                     (Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var (BitVec.ofInt 64 ny), Arg.imm 0, ()) }
                       fun cy =>
                       Expr.jnz (Arg.var cy.1) (Expr.jump Jc.1 (Arg.imm 4, ()))
                         (Expr.jump Jc.1 (Arg.imm 5, ())))
                     (Expr.jump Jc.1 (Arg.imm 5, ()))))
               (.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun p => Expr.jump J1.1 (Arg.var p.1, ())) Blocks.nil)
                 (fun J2 =>
                   Expr.let_ { sig := [i64, i64],
                               code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                               args := (Arg.var (BitVec.ofInt 64 sig), Arg.imm 0, ()) } fun c2 =>
                   Expr.jnz (Arg.var c2.1) (Expr.jump J2.1 (Arg.imm 6, ()))
                     (Expr.jump J2.1 (Arg.imm 7, ()))))))
         (.group (sig := [[i64]])
           (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil)
           (fun J1 =>
             Expr.let_ { sig := [i64, i64],
                         code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                         args := (Arg.var (BitVec.ofInt 64 sig), Arg.imm 0, ()) } fun c1 =>
             Expr.jnz (Arg.var c1.1) (Expr.jump J1.1 (Arg.imm 1, ()))
               (.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun p => Expr.jump J1.1 (Arg.var p.1, ())) Blocks.nil)
                 (fun J2 =>
                   Expr.let_ { sig := [i64, i64],
                               code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                               args := (Arg.var (BitVec.ofInt 64 sig), Arg.imm 0, ()) } fun c2 =>
                   Expr.jnz (Arg.var c2.1) (Expr.jump J2.1 (Arg.imm 2, ()))
                     (Expr.jump J2.1 (Arg.imm 3, ()))))))) m := by
  have h0 : vkcbInI64 0 := ⟨by decide, by decide⟩
  have hJ' : ∀ xs ml, (match xs with | (kBv, ()) => ml = m ∧ kBv = BitVec.ofNat 64 kRes) →
      J xs ml := by rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hJ
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hhsI : hs ≠ 0 := fun e => hc ((vkcb_bv64_ofInt_eq_iff hhs h0).mpr e)
        apply vkcb_wp_passthru1 hJ'; intro _J1 _hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsigI := (vkcb_bv64_slt_iff h0 hsig).mp hc
              have hK1 : kRes = if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse := by
                rw [hk]; simp only [hhsI, not_false_eq_true, hsigI, ↓reduceIte]
              apply vkcb_wp_passthru1 _hJ1; intro _Jc _hJc
              exact vkcb_conic_circ_ell_wp hnx hny hK1 (_hJc _ _ ⟨rfl, rfl⟩)
          · ftactic =>
              have hsigI := vkcb_bv64_slt_false h0 hsig hc
              apply vkcb_wp_passthru1 _hJ1; intro _J2 _hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsig0 := (vkcb_bv64_ofInt_eq_iff hsig h0).mp hc
                    exact ⟨rfl, by rw [hk]; simp only [hhsI, not_false_eq_true, hsig0, ↓reduceIte]
                                   rfl⟩
                · ftactic =>
                    have hsig0 : sig ≠ 0 := fun e => hc ((vkcb_bv64_ofInt_eq_iff hsig h0).mpr e)
                    exact ⟨rfl, by rw [hk]; simp only [hhsI, not_false_eq_true, hsigI, hsig0,
                                     ↓reduceIte]; rfl⟩
    · ftactic =>
        have hhsI := (vkcb_bv64_ofInt_eq_iff hhs h0).mp hc
        apply vkcb_wp_passthru1 hJ'; intro _J1 _hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsigI := (vkcb_bv64_slt_iff h0 hsig).mp hc
              exact ⟨rfl, by rw [hk]; simp only [hhsI, not_true_eq_false, hsigI, ↓reduceIte]; rfl⟩
          · ftactic =>
              have hsigI := vkcb_bv64_slt_false h0 hsig hc
              apply vkcb_wp_passthru1 _hJ1; intro _J2 _hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsig0 := (vkcb_bv64_ofInt_eq_iff hsig h0).mp hc
                    exact ⟨rfl, by rw [hk]; simp only [hhsI, not_true_eq_false, hsig0,
                                     ↓reduceIte]; rfl⟩
                · ftactic =>
                    have hsig0 : sig ≠ 0 := fun e => hc ((vkcb_bv64_ofInt_eq_iff hsig h0).mpr e)
                    exact ⟨rfl, by rw [hk]; simp only [hhsI, not_true_eq_false, hsigI, hsig0,
                                     ↓reduceIte]; rfl⟩

private theorem vkcb_conic_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {dst : BitVec 64} {R : Mem 64 → Prop}
    (hSub : Γ.Has "brep_vkcb_store_sub_mul128" vkcbStoreSubMul128Spec)
    {a b c d : Int} {aArg bArg cArg dArg : Arg Val i64}
    (ha : vkcbInI64 a) (hb : vkcbInI64 b) (hc : vkcbInI64 c) (hd : vkcbInI64 d)
    (hLo : -(2 ^ 127 : Int) ≤ a * b - c * d) (hHi : a * b - c * d < 2 ^ 127)
    (hm : (VkcbI128Slot dst ⋆ R) m) {k : Tup Val [i64] → Expr Val Cont rs}
    (hA : Arg.val aArg = BitVec.ofInt 64 a := by
      simp only [Arg.val, lift2, vkcb_bv64_two_mul, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add];
      try rfl)
    (hB : Arg.val bArg = BitVec.ofInt 64 b := by
      simp only [Arg.val, lift2, vkcb_bv64_two_mul, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add];
      try rfl)
    (hC : Arg.val cArg = BitVec.ofInt 64 c := by
      simp only [Arg.val, lift2, vkcb_bv64_two_mul, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add];
      try rfl)
    (hD : Arg.val dArg = BitVec.ofInt 64 d := by
      simp only [Arg.val, lift2, vkcb_bv64_two_mul, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add];
      try rfl)
    (hk : ∀ m', (VkcbI128At dst (vkabI128OfInt (a * b - c * d)) ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) "brep_vkcb_store_sub_mul128"
      (Arg.var dst, aArg, bArg, cArg, dArg, ()) k) m :=
  vkcb_conic_store_one hSub hA hB hC hD ha hb hc hd hLo hHi hm hk

private def vkcbConicPre120 (outPtr : BitVec 64) (res : VkcbConic2DModel) (mR : Mem 64) :
    Mem 64 → Prop :=
  VkcbWord64Slots (outPtr + 120#64) 1 ⋆
  VkcbI128At outPtr res.a ⋆ VkcbI128At (outPtr + 16#64) res.b ⋆
  VkcbI128At (outPtr + 32#64) res.c ⋆ VkcbI128At (outPtr + 48#64) res.d ⋆
  VkcbI128At (outPtr + 64#64) res.e ⋆ VkcbI128At (outPtr + 80#64) res.f ⋆
  cell64 (outPtr + 96#64) (BitVec.ofNat 64 res.kind) ⋆
  cell64 (outPtr + 104#64) (BitVec.ofInt 64 res.discSgn) ⋆
  cell64 (outPtr + 112#64) (BitVec.ofInt 64 res.apexDist) ⋆ Eq mR

private theorem vkcb_conic_st10 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {dst : BitVec 64} {R : Mem 64 → Prop}
    (hSub : Γ.Has "brep_vkcb_store_sub_mul128" vkcbStoreSubMul128Spec)
    {b : Int} {bArg : Arg Val i64} (hb : vkcbInI64 b)
    (hLo : -(2 ^ 127 : Int) ≤ 1 * b - 0 * 0) (hHi : 1 * b - 0 * 0 < 2 ^ 127)
    (hm : (VkcbI128Slot dst ⋆ R) m) {k : Tup Val [i64] → Expr Val Cont rs}
    (hB : Arg.val bArg = BitVec.ofInt 64 b := by
      simp only [Arg.val, lift2, vkcb_bv64_two_mul, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add])
    (hk : ∀ m', (VkcbI128At dst (vkabI128OfInt (1 * b - 0 * 0)) ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) "brep_vkcb_store_sub_mul128"
      (Arg.var dst, Arg.imm 1, bArg, Arg.imm 0, Arg.imm 0, ()) k) m :=
  vkcb_conic_store_one (a := 1) (c := 0) (d := 0) hSub rfl hB rfl rfl
    ⟨by decide, by decide⟩ hb ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hLo hHi hm hk

private theorem vkcb_conic_pre6_of {outPtr : BitVec 64} {res : VkcbConic2DModel} {mR m6 : Mem 64}
    {a b c d e f : Int}
    (ha : res.a = vkabI128OfInt a) (hb : res.b = vkabI128OfInt b) (hc : res.c = vkabI128OfInt c)
    (hd : res.d = vkabI128OfInt d) (he : res.e = vkabI128OfInt e) (hf : res.f = vkabI128OfInt f)
    (hm6 : (VkcbI128At (outPtr + 80#64) (vkabI128OfInt f) ⋆
            (VkcbI128At (outPtr + 64#64) (vkabI128OfInt e) ⋆
            (VkcbI128At (outPtr + 48#64) (vkabI128OfInt d) ⋆
            (VkcbI128At (outPtr + 32#64) (vkabI128OfInt c) ⋆
            (VkcbI128At (outPtr + 16#64) (vkabI128OfInt b) ⋆
            (VkcbI128At outPtr (vkabI128OfInt a) ⋆
            (VkcbWord64Slots (outPtr + 96#64) 1 ⋆ (VkcbWord64Slots (outPtr + 104#64) 1 ⋆
            (VkcbWord64Slots (outPtr + 112#64) 1 ⋆ (VkcbWord64Slots (outPtr + 120#64) 1 ⋆
            Eq mR)))))))))) m6) :
    vkcbConicPre6 outPtr res mR m6 := by
  rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf] at hm6
  unfold vkcbConicPre6; fperm hm6

private theorem vkcb_conic_pre120_of {outPtr : BitVec 64} {res : VkcbConic2DModel}
    {mR m112 : Mem 64}
    (h : (cell64 (outPtr + 112#64) (BitVec.ofInt 64 res.apexDist) ⋆
          (cell64 (outPtr + 104#64) (BitVec.ofInt 64 res.discSgn) ⋆
          (cell64 (outPtr + 96#64) (BitVec.ofNat 64 res.kind) ⋆
          (VkcbI128At outPtr res.a ⋆ (VkcbI128At (outPtr + 16#64) res.b ⋆
          (VkcbI128At (outPtr + 32#64) res.c ⋆ (VkcbI128At (outPtr + 48#64) res.d ⋆
          (VkcbI128At (outPtr + 64#64) res.e ⋆ (VkcbI128At (outPtr + 80#64) res.f ⋆
          (VkcbWord64Slots (outPtr + 120#64) 1 ⋆ Eq mR)))))))))) m112) :
    vkcbConicPre120 outPtr res mR m112 := by
  unfold vkcbConicPre120; fperm h

private theorem vkcb_conic_3stores {outPtr : BitVec 64} {res : VkcbConic2DModel} {mR ml : Mem 64}
    (hMl : vkcbConicPre6 outPtr res mR ml) :
    let m96 := storeMem ml i64 (outPtr + 96#64) (BitVec.ofNat 64 res.kind)
    let m104 := storeMem m96 i64 (outPtr + 104#64) (BitVec.ofInt 64 res.discSgn)
    let m112 := storeMem m104 i64 (outPtr + 112#64) (BitVec.ofInt 64 res.apexDist)
    storeOk ml i64 (outPtr + 96#64) ∧ storeOk m96 i64 (outPtr + 104#64) ∧
    storeOk m104 i64 (outPtr + 112#64) ∧ vkcbConicPre120 outPtr res mR m112 := by
  dsimp only [vkcbConicPre6] at hMl
  obtain ⟨h96, s96⟩ := vkcb_word64Slots_one_store (BitVec.ofNat 64 res.kind)
    (fperm% hMl : (VkcbWord64Slots (outPtr + 96#64) 1 ⋆ _) ml)
  obtain ⟨h104, s104⟩ := vkcb_word64Slots_one_store (BitVec.ofInt 64 res.discSgn)
    (fperm% s96 : (VkcbWord64Slots (outPtr + 104#64) 1 ⋆ _) _)
  obtain ⟨h112, s112⟩ := vkcb_word64Slots_one_store (BitVec.ofInt 64 res.apexDist)
    (fperm% s104 : (VkcbWord64Slots (outPtr + 112#64) 1 ⋆ _) _)
  exact ⟨h96, h104, h112, vkcb_conic_pre120_of s112⟩

private theorem vkcb_conic_sph_of {k : Nat}
    (hQ : k = vkabSurfCylinder ∨ k = vkabSurfCone ∨ k = vkabSurfSphere)
    (hkZ : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k)
    (h1 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 1#64)
    (h2 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 2#64) : k = vkabSurfSphere := by
  rcases hQ with h | h | h
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [hkZ, h]; rfl)) h1
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [hkZ, h]; rfl)) h2
  · exact h

private theorem vkcb_conic_qkind_fail {k : Nat}
    (hkZ : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k)
    (h1 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 1#64)
    (h2 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 2#64)
    (h3 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 3#64) :
    ¬ (k = vkabSurfCylinder ∨ k = vkabSurfCone ∨ k = vkabSurfSphere) := fun hQ => by
  rcases hQ with h | h | h
  · exact h1 (BitVec.eq_of_toNat_eq (by rw [hkZ, h]; rfl))
  · exact h2 (BitVec.eq_of_toNat_eq (by rw [hkZ, h]; rfl))
  · exact h3 (BitVec.eq_of_toNat_eq (by rw [hkZ, h]; rfl))

private theorem vkcb_conic_fl_eq1 {pl q : VkabSurfModel}
    (hKlt : (vkcbPlaneQuadricConic pl q).kind < 2 ^ 64)
    (hc : BitVec.toNat (4#64) ≤ (vkcbPlaneQuadricConic pl q).kind % 2 ^ 64) :
    1#64 = BitVec.ofNat 64 (vkcbPlaneQuadricConic pl q).flags := by
  rw [Nat.mod_eq_of_lt hKlt] at hc
  have hge : 4 ≤ (vkcbPlaneQuadricConic pl q).kind := by
    have : BitVec.toNat (4#64) = 4 := rfl; omega
  dsimp [vkcbPlaneQuadricConic, vkcbConicCircle] at hge ⊢; simp [hge]

private theorem vkcb_conic_fl_eq0 {pl q : VkabSurfModel}
    (hKlt : (vkcbPlaneQuadricConic pl q).kind < 2 ^ 64)
    (hc : ¬ BitVec.toNat (4#64) ≤ (vkcbPlaneQuadricConic pl q).kind % 2 ^ 64) :
    0#64 = BitVec.ofNat 64 (vkcbPlaneQuadricConic pl q).flags := by
  rw [Nat.mod_eq_of_lt hKlt] at hc
  have hlt : ¬ 4 ≤ (vkcbPlaneQuadricConic pl q).kind := by
    have : BitVec.toNat (4#64) = 4 := rfl; omega
  dsimp [vkcbPlaneQuadricConic, vkcbConicCircle] at hlt ⊢; simp [hlt]

public theorem vkcb_wp_ld64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var base, .imm off, ()) }
      fun p => .load i64 (.var p.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, h, hk⟩

public theorem vkcb_wp_store64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base off v : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 (base + off)) (hk : wp Γ Q X k (storeMem m i64 (base + off) v)) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var base, .imm off, ()) }
      fun p => .store (t := i64) (.var v) (.var p.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨hok, hk⟩

public theorem vkcb_wp_sub_ld2_int {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p q o1 o2 : BitVec 64} {a b : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (h1 : loadVal m i64 (p + o1) = some (BitVec.ofInt 64 a))
    (h2 : loadVal m i64 (q + o2) = some (BitVec.ofInt 64 b))
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (a - b), ())) m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var p, .imm o1, ()) } fun pa =>
       .load i64 (.var pa.1) fun r1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var q, .imm o2, ()) } fun pb =>
       .load i64 (.var pb.1) fun r2 =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.var r1, .var r2, ()) } k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
  refine ⟨BitVec.ofInt 64 a, h1, BitVec.ofInt 64 b, h2, ?_⟩
  rwa [vkcb_bv64_ofInt_sub]

public theorem vkcb_wp_dot3_ld_int {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p q op1 op2 op3 oq1 oq2 oq3 : BitVec 64} {a1 a2 a3 b1 b2 b3 : Int}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hp1 : loadVal m i64 (p + op1) = some (BitVec.ofInt 64 a1))
    (hq1 : loadVal m i64 (q + oq1) = some (BitVec.ofInt 64 b1))
    (hp2 : loadVal m i64 (p + op2) = some (BitVec.ofInt 64 a2))
    (hq2 : loadVal m i64 (q + oq2) = some (BitVec.ofInt 64 b2))
    (hp3 : loadVal m i64 (p + op3) = some (BitVec.ofInt 64 a3))
    (hq3 : loadVal m i64 (q + oq3) = some (BitVec.ofInt 64 b3))
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (a1 * b1 + a2 * b2 + a3 * b3), ())) m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var p, .imm op1, ()) } fun pa1 =>
       .load i64 (.var pa1.1) fun x1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var q, .imm oq1, ()) } fun pb1 =>
       .load i64 (.var pb1.1) fun y1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var x1, .var y1, ()) } fun m1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p, .imm op2, ()) } fun pa2 =>
       .load i64 (.var pa2.1) fun x2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var q, .imm oq2, ()) } fun pb2 =>
       .load i64 (.var pb2.1) fun y2 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var x2, .var y2, ()) } fun m2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var m1.1, .var m2.1, ()) } fun s12 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p, .imm op3, ()) } fun pa3 =>
       .load i64 (.var pa3.1) fun x3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var q, .imm oq3, ()) } fun pb3 =>
       .load i64 (.var pb3.1) fun y3 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var x3, .var y3, ()) } fun m3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var s12.1, .var m3.1, ()) } k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
  refine ⟨_, hp1, _, hq1, _, hp2, _, hq2, _, hp3, _, hq3, ?_⟩
  simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]; exact hk

public theorem vkcb_wp_dot3_var_int {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {q oq1 oq2 oq3 : BitVec 64} {d1 d2 d3 b1 b2 b3 : Int}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hq1 : loadVal m i64 (q + oq1) = some (BitVec.ofInt 64 b1))
    (hq2 : loadVal m i64 (q + oq2) = some (BitVec.ofInt 64 b2))
    (hq3 : loadVal m i64 (q + oq3) = some (BitVec.ofInt 64 b3))
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (d1 * b1 + d2 * b2 + d3 * b3), ())) m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var q, .imm oq1, ()) } fun pb1 =>
       .load i64 (.var pb1.1) fun y1 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (.var (BitVec.ofInt 64 d1), .var y1, ()) }
         fun m1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var q, .imm oq2, ()) } fun pb2 =>
       .load i64 (.var pb2.1) fun y2 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (.var (BitVec.ofInt 64 d2), .var y2, ()) }
         fun m2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var m1.1, .var m2.1, ()) } fun s12 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var q, .imm oq3, ()) } fun pb3 =>
       .load i64 (.var pb3.1) fun y3 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (.var (BitVec.ofInt 64 d3), .var y3, ()) }
         fun m3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var s12.1, .var m3.1, ()) } k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
  refine ⟨_, hq1, _, hq2, _, hq3, ?_⟩
  simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]; exact hk

private theorem vkcb_wp_add64_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var a, .imm b, ()) } k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact hk

private theorem vkcb_wp_mul_int {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (a * b), ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.mul i64)
      (.var (BitVec.ofInt 64 a), .var (BitVec.ofInt 64 b), ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; rwa [vkcb_bv64_ofInt_mul]

private theorem vkcb_wp_add_int {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (a + b), ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.add i64)
      (.var (BitVec.ofInt 64 a), .var (BitVec.ofInt 64 b), ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; rwa [vkcb_bv64_ofInt_add]

private theorem vkcb_wp_mul2_int {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (2 * a), ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.mul i64) (.imm 2#64, .var (BitVec.ofInt 64 a), ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
  rw [show (2#64 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkcb_bv64_ofInt_mul]; exact hk

private theorem vkcb_frameScale_bnd {s : VkabSurfModel} (hV : VkabSurfValid s) :
    -(1024 : Int) ≤ (s.frameScale : Int) ∧ (s.frameScale : Int) ≤ 1024 := by
  have := hV.2.2.2.1; unfold vkabFrameScaleMax at this; omega

private theorem vkcb_cmpMul128_inI64 (a b c d : Int) :
    vkcbInI64 (vkcbCmpMul128 a b c d) := by
  dsimp [vkcbCmpMul128, vkcbIntSign, vkcbInI64]; split <;> (try split) <;> omega

private theorem vkcb_rot_step0 {A B C D E F W1 W2 W3 W4 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ W1 ⋆ W2 ⋆ W3 ⋆ W4) ⋆ R) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (W1 ⋆ (W2 ⋆ (W3 ⋆ (W4 ⋆ R)))))))))) m := by fperm h

private theorem vkcb_rot_step1 {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m) :
    (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m := by fperm h

private theorem vkcb_rot_step2 {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m) :
    (C ⋆ (B ⋆ (A ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m := by fperm h

private theorem vkcb_rot_step3 {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (B ⋆ (A ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m) :
    (D ⋆ (C ⋆ (B ⋆ (A ⋆ (E ⋆ (F ⋆ G)))))) m := by fperm h

private theorem vkcb_rot_step4 {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (C ⋆ (B ⋆ (A ⋆ (E ⋆ (F ⋆ G)))))) m) :
    (E ⋆ (D ⋆ (C ⋆ (B ⋆ (A ⋆ (F ⋆ G)))))) m := by fperm h

private theorem vkcb_rot_step5 {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (D ⋆ (C ⋆ (B ⋆ (A ⋆ (F ⋆ G)))))) m) :
    (F ⋆ (E ⋆ (D ⋆ (C ⋆ (B ⋆ (A ⋆ G)))))) m := by fperm h

private theorem vkcb_conic_pre120_store {outPtr : BitVec 64} {res : VkcbConic2DModel}
    {R : Mem 64 → Prop} {mR ml2 : Mem 64}
    (hK : res.kind < 2 ^ 64) (hD : vkcbInI64 res.discSgn) (hA : vkcbInI64 res.apexDist)
    (hF : res.flags < 2 ^ 64) (hRmR : R mR) (hPre120 : vkcbConicPre120 outPtr res mR ml2) :
    storeOk ml2 i64 (outPtr + 120#64) ∧
    (VkcbConic2DAt outPtr res ⋆ R)
      (storeMem ml2 i64 (outPtr + 120#64) (BitVec.ofNat 64 res.flags)) := by
  dsimp only [vkcbConicPre120] at hPre120
  obtain ⟨hOk, hSt⟩ := vkcb_word64Slots_one_store (BitVec.ofNat 64 res.flags)
    (fperm% hPre120 : (VkcbWord64Slots (outPtr + 120#64) 1 ⋆ _) ml2)
  exact ⟨hOk, vkcb_conic_finish_mem hK hD hA hF hRmR (fperm% hSt)⟩

private theorem vkcb_wp_jnz_eq_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x imm : BitVec 64} {t e : Expr Val Cont rs}
    (hT : x = imm → wp Γ Q X t m) (hF : x ≠ imm → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var x, .imm imm, ()))
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem vkcb_wp_jnz_ne_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x imm : BitVec 64} {t e : Expr Val Cont rs}
    (hT : x ≠ imm → wp Γ Q X t m) (hF : x = imm → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var x, .imm imm, ()))
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (by simpa using of_decide_eq_false h)⟩

private theorem vkcb_wp_jnz_eq_zext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {imm : BitVec 32} {t e : Expr Val Cont rs}
    (hT : x = BitVec.setWidth 64 imm → wp Γ Q X t m)
    (hF : x ≠ BitVec.setWidth 64 imm → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.zext 32 64) (.imm imm, ())) fun z =>
       .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var x, .var z.1, ())) fun p =>
       .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem vkcb_wp_jnz_uge_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x imm : BitVec 64} {t e : Expr Val Cont rs}
    (hT : imm.toNat ≤ x.toNat → wp Γ Q X t m) (hF : ¬ imm.toNat ≤ x.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl) (.var x, .imm imm, ()))
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (BitVec.ule_iff_le.mp h), fun h => hF (fun hle => by
    have := BitVec.ule_iff_le.mpr hle; rw [this] at h; exact nomatch h)⟩

private theorem vkcb_wp_sub0_bv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (0#64 - x, ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.sub i64) (.imm 0#64, .var x, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact hk

private theorem vkcb_wp_sub0_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (0#64 - x, ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.sub i64) (.imm 0#64, .imm x, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact hk

private theorem vkcb_jnz_eq_t {x y : BitVec 64}
    (h : (Arg.var (liftCmp (fun {_n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64
      (Arg.var x).val (Arg.imm y.toNat).val, ()).fst).val = true) : x = y := by
  have h1 : decide (x = BitVec.ofNat 64 y.toNat) = true := by
    simpa [Arg.val, liftCmp, CmpOp.evalBits] using h
  simpa using of_decide_eq_true h1

private theorem vkcb_jnz_ne_t {x y : BitVec 64}
    (h : (Arg.var (liftCmp (fun {_n} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64
      (Arg.var x).val (Arg.imm y.toNat).val, ()).fst).val = true) : x ≠ y := by
  have h1 : decide (x ≠ BitVec.ofNat 64 y.toNat) = true := by
    simpa [Arg.val, liftCmp, CmpOp.evalBits] using h
  simpa using of_decide_eq_true h1

private theorem vkcb_jnz_ne_f {x y : BitVec 64}
    (h : (Arg.var (liftCmp (fun {_n} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64
      (Arg.var x).val (Arg.imm y.toNat).val, ()).fst).val = false) : x = y := by
  have h1 : decide (x ≠ BitVec.ofNat 64 y.toNat) = false := by
    simpa [Arg.val, liftCmp, CmpOp.evalBits] using h
  simpa using of_decide_eq_false h1

/-- 6. `brep_vkcb_plane_quadric_conic`: exact biconditional total-correctness WP proof. -/
public theorem vkcb_plane_quadric_conic_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec)
    (hSub : Γ.Has "brep_vkcb_store_sub_mul128" vkcbStoreSubMul128Spec)
    (hCmp : Γ.Has "brep_vkcb_cmp_mul128" vkcbCmpMul128Spec) :
    ∀ xs m Q X, vkcbPlaneQuadricConicSpec xs m Q X →
      Func.wp Γ brep_vkcb_plane_quadric_conic.body xs m Q X := by
  dsimp [brep_vkcb_plane_quadric_conic, vkcbPlaneQuadricConicSpec]
  rintro ⟨plPtr, qPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hPlNe, hQNe, hOutNe, pl, q, R, mR, hRmR, hPlRo, hQRo, hMem0, hQ⟩)
  · change wp Γ Q X (brep_vkcb_plane_quadric_conic_body Val Cont (plPtr, qPtr, outPtr, ())) m
    rw [brep_vkcb_plane_quadric_conic_body.eq_def]
    rcases hNull with rfl | rfl | rfl
    · exact ⟨fun _ => hQ0, fun hc => nomatch hc⟩
    · exact ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun hc => nomatch hc⟩⟩
    · exact ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun hc => nomatch hc⟩⟩⟩
  have hHold : VkcbHold (∀ rc m',
      (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
      (rc = 1#64 ↔ VkcbPlaneQuadricValid pl q) →
      (if rc = 1#64 then (VkcbConic2DAt outPtr (vkcbPlaneQuadricConic pl q) ⋆ R) m'
       else m' = m) → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF3 : VkcbHold (¬ VkcbPlaneQuadricValid pl q → Q (3#64, ()) m) :=
    ⟨fun hN => hHold.val 3#64 m (Or.inr rfl)
      (vkcb_fail_iff (k := 3) (by decide) (by decide) hN) (by simp)⟩
  have hPlM := vkcb_surfRoAt_of_eq hMem0 hPlRo
  have hQM := vkcb_surfRoAt_of_eq hMem0 hQRo
  change wp Γ Q X (brep_vkcb_plane_quadric_conic_body Val Cont (plPtr, qPtr, outPtr, ())) m
  rw [brep_vkcb_plane_quadric_conic_body.eq_def]
  refine ⟨fun hc => absurd (vkcb_jnz_eq_t (y := 0#64) hc) hPlNe, fun _ =>
    ⟨fun hc => absurd (vkcb_jnz_eq_t (y := 0#64) hc) hQNe, fun _ =>
    ⟨fun hc => absurd (vkcb_jnz_eq_t (y := 0#64) hc) hOutNe, fun _ => ?_⟩⟩⟩
  refine ⟨fun r m1 => m = m1 ∧ (r.1 = 1#64 ↔ VkabSurfValid pl), fun _ _ _ _ => False,
    hChk _ _ _ _ (Or.inr ⟨hPlNe, pl, hPlM, fun rc1 _ hIff1 => ⟨rfl, hIff1⟩⟩),
    ?_, fun _ _ _ _ h => h.elim⟩
  rintro ⟨rc1, ⟨⟩⟩ m1 ⟨rfl, hIff1⟩
  refine ⟨fun hc => hF3.val fun hV => vkcb_jnz_ne_t (y := 1#64) hc (hIff1.mpr hV.1), fun hc => ?_⟩
  have hPlV : VkabSurfValid pl := hIff1.mp (vkcb_jnz_ne_f (y := 1#64) hc)
  refine ⟨fun r m2 => m = m2 ∧ (r.1 = 1#64 ↔ VkabSurfValid q), fun _ _ _ _ => False,
    hChk _ _ _ _ (Or.inr ⟨hQNe, q, hQM, fun rc2 _ hIff2 => ⟨rfl, hIff2⟩⟩),
    ?_, fun _ _ _ _ h => h.elim⟩
  rintro ⟨rc2, ⟨⟩⟩ m2 ⟨rfl, hIff2⟩
  refine ⟨fun hc => hF3.val fun hV => vkcb_jnz_ne_t (y := 1#64) hc (hIff2.mpr hV.2.2.1),
    fun hc => ?_⟩
  have hQV : VkabSurfValid q := hIff2.mp (vkcb_jnz_ne_f (y := 1#64) hc)
  rcases hPlM with ⟨⟨_, hpk32, _, _⟩, _, lpk, lpsc, lpcx, lpcy, lpcz,
    lpux, lpuy, lpuz, lpvx, lpvy, lpvz, lpwx, lpwy, lpwz, _, _⟩
  rcases hQM with ⟨⟨_, hqk32, _, _⟩, _, lqk, lqsc, lqcx, lqcy, lqcz,
    lqux, lquy, lquz, lqvx, lqvy, lqvz, lqwx, lqwy, lqwz, lqr1, lqr2⟩
  have hpkZ := vkcb_bv32_zext64_toNat pl.kind hpk32
  have hqkZ := vkcb_bv32_zext64_toNat q.kind hqk32
  refine ⟨_, lpk,
    fun hc => hF3.val fun hV =>
      vkcb_jnz_ne_t (y := 0#64) hc (BitVec.eq_of_toNat_eq (by
        dsimp only [Arg.val]; rw [hpkZ, hV.2.1]; rfl)),
    fun hc => ?_⟩
  have hPlKind : pl.kind = vkabSurfPlane := by
    have := congrArg BitVec.toNat (vkcb_jnz_ne_f (y := 0#64) hc)
    dsimp only [Arg.val] at this; rw [hpkZ] at this; exact this
  refine ⟨_, lqk, ?_⟩
  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
    (q.kind = vkabSurfCylinder ∨ q.kind = vkabSurfCone ∨ q.kind = vkabSurfSphere))
  rotate_left
  · intro _Jk _hJk
    refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => hF3.val fun hV =>
        vkcb_conic_qkind_fail hqkZ (vkcb_jnz_ne_t (y := 1#64) h1) (vkcb_jnz_ne_t (y := 2#64) h2)
          (vkcb_jnz_ne_t (y := 3#64) h3) hV.2.2.2,
      fun h3 => _hJk () m ⟨rfl, Or.inr (Or.inr (by
        have := congrArg BitVec.toNat (vkcb_jnz_ne_f (y := 3#64) h3)
        dsimp only [Arg.val] at this; rw [hqkZ] at this; exact this))⟩⟩,
      fun h2 => _hJk () m ⟨rfl, Or.inr (Or.inl (by
        have := congrArg BitVec.toNat (vkcb_jnz_ne_f (y := 2#64) h2)
        dsimp only [Arg.val] at this; rw [hqkZ] at this; exact this))⟩⟩,
      fun h1 => _hJk () m ⟨rfl, Or.inl (by
        have := congrArg BitVec.toNat (vkcb_jnz_ne_f (y := 1#64) h1)
        dsimp only [Arg.val] at this; rw [hqkZ] at this; exact this)⟩⟩
  rintro _Jk ⟨⟩ ml ⟨rfl, hQKind⟩
  have hValid : VkcbPlaneQuadricValid pl q := ⟨hPlV, hPlKind, hQV, hQKind⟩
  have hDot := vkcb_conic_dot_bounds hValid
  have h0I64 : vkcbInI64 0 := ⟨by decide, by decide⟩
  have h1I64 : vkcbInI64 1 := ⟨by decide, by decide⟩
  apply vkcb_wp_sub_ld2_int lpcx lqcx
  apply vkcb_wp_sub_ld2_int lpcy lqcy
  apply vkcb_wp_sub_ld2_int lpcz lqcz
  apply vkcb_wp_dot3_ld_int lpux lqux lpuy lquy lpuz lquz
  apply vkcb_wp_dot3_ld_int lpux lqvx lpuy lqvy lpuz lqvz
  apply vkcb_wp_dot3_ld_int lpux lqwx lpuy lqwy lpuz lqwz
  apply vkcb_wp_dot3_ld_int lpvx lqux lpvy lquy lpvz lquz
  apply vkcb_wp_dot3_ld_int lpvx lqvx lpvy lqvy lpvz lqvz
  apply vkcb_wp_dot3_ld_int lpvx lqwx lpvy lqwy lpvz lqwz
  apply vkcb_wp_dot3_var_int lqux lquy lquz
  apply vkcb_wp_dot3_var_int lqvx lqvy lqvz
  apply vkcb_wp_dot3_var_int lqwx lqwy lqwz
  apply vkcb_wp_dot3_ld_int lpwx lqux lpwy lquy lpwz lquz
  apply vkcb_wp_dot3_ld_int lpwx lqvx lpwy lqvy lpwz lqvz
  apply vkcb_wp_dot3_ld_int lpwx lqwx lpwy lqwy lpwz lqwz
  apply vkcb_wp_dot3_var_int lpwx lpwy lpwz
  dsimp only at hDot
  generalize hax : pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz = ax at hDot ⊢
  generalize hay : pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz = ay at hDot ⊢
  generalize haz : pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz = az at hDot ⊢
  generalize hbx : pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz = bx at hDot ⊢
  generalize hby : pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz = by_ at hDot ⊢
  generalize hbz : pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz = bz at hDot ⊢
  generalize hcx : (pl.cx - q.cx) * q.ux + (pl.cy - q.cy) * q.uy +
    (pl.cz - q.cz) * q.uz = cx at hDot ⊢
  generalize hcy : (pl.cx - q.cx) * q.vx + (pl.cy - q.cy) * q.vy +
    (pl.cz - q.cz) * q.vz = cy at hDot ⊢
  generalize hcz : (pl.cx - q.cx) * q.wx + (pl.cy - q.cy) * q.wy +
    (pl.cz - q.cz) * q.wz = cz at hDot ⊢
  generalize hnx : pl.wx * q.ux + pl.wy * q.uy + pl.wz * q.uz = nx at hDot ⊢
  generalize hny : pl.wx * q.vx + pl.wy * q.vy + pl.wz * q.vz = ny at hDot ⊢
  generalize hnz : pl.wx * q.wx + pl.wy * q.wy + pl.wz * q.wz = nz at hDot ⊢
  generalize hhs : (pl.cx - q.cx) * pl.wx + (pl.cy - q.cy) * pl.wy +
    (pl.cz - q.cz) * pl.wz = hs at hDot ⊢
  have hScqB := vkcb_frameScale_bnd hQV
  have hScpB := vkcb_frameScale_bnd hPlV
  rcases hDot with ⟨_, _, _, hAxB, hAyB, hAzB, hBxB, hByB, hBzB,
    hCxB, hCyB, hCzB, hNxB, hNyB, hNzB, hHsB⟩
  have hIn := vkcb_conic_all_in64 hAxB hAyB hAzB hBxB hByB hBzB hCxB
    hCyB hCzB hNxB hNyB hNzB hHsB hScqB hScpB
    hQV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hQV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIB := vkcb_conic_i128_bounds hValid hax hay haz hbx hby hbz
    hcx hcy hcz hhs
  let res := vkcbPlaneQuadricConic pl q
  let PJoin : Tup Val [i64, i64] → Mem 64 → Prop := fun (k, d, ()) ml =>
    k = BitVec.ofNat 64 res.kind ∧ d = BitVec.ofInt 64 res.discSgn ∧
    vkcbConicPre6 outPtr res mR ml
  apply wp_join_group (ts := [i64, i64]) (P := PJoin)
  · rintro _J ⟨kBv, dsBv, ⟨⟩⟩ ml ⟨rfl, rfl, hMl⟩
    have hKlt := vkcb_conic_kind_lt pl q
    have hFlLt := vkcb_conic_flags_lt pl q
    have hDsIn := vkcb_conic_disc_in64 pl q
    have hHsEq : res.apexDist = hs := (vkcb_conic_apex_eq pl q).trans hhs
    have hHsIn : vkcbInI64 res.apexDist := hHsEq ▸ hIn.hsI
    obtain ⟨hOk96, hOk104, hOk112, hPre⟩ := vkcb_conic_3stores hMl
    rw [← hHsEq]
    apply vkcb_wp_store64_off hOk96
    apply vkcb_wp_store64_off hOk104
    apply vkcb_wp_store64_off hOk112
    apply wp_join_group (ts := [i64]) (P := fun (fl, ()) ml2 =>
      vkcbConicPre120 outPtr res mR ml2 ∧ fl = BitVec.ofNat 64 res.flags)
    · rintro _Jf ⟨_, ⟨⟩⟩ ml2 ⟨hPre120, rfl⟩
      obtain ⟨hOk120, hFin⟩ := vkcb_conic_pre120_store hKlt hDsIn hHsIn hFlLt hRmR hPre120
      apply vkcb_wp_store64_off hOk120
      apply hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
      simp only [↓reduceIte]; exact hFin
    intro _Jf _hJf
    apply vkcb_wp_jnz_uge_imm
    · intro hc; exact _hJf (1#64, ()) _ ⟨hPre, vkcb_conic_fl_eq1 hKlt hc⟩
    · intro hc; exact _hJf (0#64, ()) _ ⟨hPre, vkcb_conic_fl_eq0 hKlt hc⟩
  intro _J _hJ
  rw [vkcb_conic2DSlot_split] at hMem0
  replace hMem0 := vkcb_rot_step0 hMem0
  have hscQ : BitVec.ofNat 64 q.frameScale = BitVec.ofInt 64 (q.frameScale : Int) := rfl
  have hscP : BitVec.ofNat 64 pl.frameScale = BitVec.ofInt 64 (pl.frameScale : Int) := rfl
  dsimp only [Arg.val]
  apply vkcb_wp_jnz_eq_zext
  · intro hc
    have hCyl : q.kind = vkabSurfCylinder := by
      have := congrArg BitVec.toNat hc; rw [hqkZ] at this; exact this
    have hU := vkcb_conic_cyl_unpack hCyl hax hay hbx hby hcx hcy hnx hny hnz hhs
    have hBc := hIB.1 hCyl
    apply vkcb_wp_ld64_off lqsc; apply vkcb_wp_ld64_off lqr1
    rw [hscQ]
    repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
      apply vkcb_wp_mul2_int)
    apply vkcb_conic_st10 hSub hIn.a2 hBc.1.1 hBc.1.2 hMem0
    intro m1 hm1
    repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
      apply vkcb_wp_mul2_int)
    apply vkcb_conic_st10 hSub hIn.ab2 hBc.2.1.1 hBc.2.1.2 (vkcb_rot_step1 hm1)
    intro m2 hm2
    repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
      apply vkcb_wp_mul2_int)
    apply vkcb_conic_st10 hSub hIn.b2 hBc.2.2.1.1 hBc.2.2.1.2 (vkcb_rot_step2 hm2)
    intro m3 hm3
    repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
      apply vkcb_wp_mul2_int)
    apply vkcb_conic_st10 hSub hIn.ac2 hBc.2.2.2.1.1 hBc.2.2.2.1.2 (vkcb_rot_step3 hm3)
    intro m4 hm4
    repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
      apply vkcb_wp_mul2_int)
    apply vkcb_conic_st10 hSub hIn.bc2 hBc.2.2.2.2.1.1 hBc.2.2.2.2.1.2 (vkcb_rot_step4 hm4)
    intro m5 hm5
    repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
      apply vkcb_wp_mul2_int)
    apply vkcb_conic_st hSub h1I64 hIn.c2 hIn.r1s hIn.r1s
      hBc.2.2.2.2.2.1 hBc.2.2.2.2.2.2 (vkcb_rot_step5 hm5)
    intro m6 hm6
    have hm6' := vkcb_conic_pre6_of hU.1 hU.2.1 hU.2.2.1 hU.2.2.2.1
      hU.2.2.2.2.1 hU.2.2.2.2.2.1 hm6
    have lpsc6 := vkcb_load64_of_eq_right hm6' hPlRo.2.2.2.1
    have lqr1_6 := vkcb_load64_of_eq_right hm6' hQRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkcb_wp_passthru2 _hJ; intro _Jc _hJc
    apply vkcb_wp_jnz_ne_imm
    · intro hc
      have hnzI : nz ≠ 0 := fun h0 => hc ((vkcb_bv64_ofInt_eq_iff hIn.nzI h0I64).mpr h0)
      apply vkcb_wp_sub0_imm
      apply wp_join_group (ts := [i64]) (P := fun (k, ()) ml =>
        ml = m6 ∧ k = BitVec.ofNat 64 res.kind)
      · rintro _Jk2 ⟨kBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
        have hDs : 0#64 - 1#64 = BitVec.ofInt 64 res.discSgn := by
          rw [hU.2.2.2.2.2.2.2]; simp [hnzI]
        exact _hJc (BitVec.ofNat 64 res.kind, 0#64 - 1#64, ()) m6 ⟨rfl, hDs, hm6'⟩
      intro _Jk2 _hJk2
      have hK1 : res.kind = if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse := by
        rw [hU.2.2.2.2.2.2.1]; simp [hnzI]
      exact vkcb_conic_circ_ell_wp hIn.nxI hIn.nyI hK1 (_hJk2 _ _ ⟨rfl, rfl⟩)
    · intro hc
      have hnzI := (vkcb_bv64_ofInt_eq_iff hIn.nzI h0I64).mp hc
      apply vkcb_wp_ld64_off lpsc6; apply vkcb_wp_ld64_off lqr1_6
      rw [hscP]
      repeat (first | apply vkcb_wp_mul_int | apply vkcb_wp_add_int)
      apply wp_join_group (ts := [i64]) (P := fun (k, ()) ml =>
        ml = m6 ∧ k = BitVec.ofNat 64 res.kind)
      · rintro _Jk2 ⟨kBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
        have hDs : 0#64 = BitVec.ofInt 64 res.discSgn := by
          rw [hU.2.2.2.2.2.2.2]; simp [hnzI]
        exact _hJc (BitVec.ofNat 64 res.kind, 0#64, ()) m6 ⟨rfl, hDs, hm6'⟩
      intro _Jk2 _hJk2
      have hK2 : res.kind = if hs * hs <
          ((pl.frameScale : Int) * q.r1) * ((pl.frameScale : Int) * q.r1) then 3
        else if hs * hs = ((pl.frameScale : Int) * q.r1) *
          ((pl.frameScale : Int) * q.r1) then 2 else 0 := by
        rw [hU.2.2.2.2.2.2.1]; simp [hnzI]
      exact vkcb_conic_cmp3_wp hIn.hs2 hIn.pr1_2 hK2 (_hJk2 _ _ ⟨rfl, rfl⟩)
  · intro hne1
    apply wp_join_group (ts := [i64, i64]) (P := PJoin)
    · intro _J2 xs ml hP; exact _hJ xs ml hP
    intro _J2 _hJ2
    apply vkcb_wp_jnz_eq_zext
    · intro hc
      have hCone : q.kind = vkabSurfCone := by
        have := congrArg BitVec.toNat hc; rw [hqkZ] at this; exact this
      have hU := vkcb_conic_cone_unpack hCone hax hay haz hbx hby hbz
        hcx hcy hcz hnx hny hnz hhs
      have hBc := hIB.2.1 hCone
      apply vkcb_wp_ld64_off lqr1; apply vkcb_wp_ld64_off lqr1
      apply vkcb_wp_mul_int
      apply vkcb_wp_ld64_off lqr2; apply vkcb_wp_ld64_off lqr2
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st hSub hIn.r2_2 hIn.a2 hIn.r1_2 hIn.az2 hBc.1.1 hBc.1.2 hMem0
      intro m1 hm1
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st hSub hIn.r2_2 hIn.ab2 hIn.r1_2 hIn.abz2 hBc.2.1.1 hBc.2.1.2
        (vkcb_rot_step1 hm1)
      intro m2 hm2
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st hSub hIn.r2_2 hIn.b2 hIn.r1_2 hIn.bz2 hBc.2.2.1.1 hBc.2.2.1.2
        (vkcb_rot_step2 hm2)
      intro m3 hm3
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st hSub hIn.r2_2 hIn.ac2 hIn.r1_2 hIn.acz2 hBc.2.2.2.1.1 hBc.2.2.2.1.2
        (vkcb_rot_step3 hm3)
      intro m4 hm4
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st hSub hIn.r2_2 hIn.bc2 hIn.r1_2 hIn.bcz2 hBc.2.2.2.2.1.1 hBc.2.2.2.2.1.2
        (vkcb_rot_step4 hm4)
      intro m5 hm5
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st hSub hIn.r2_2 hIn.c2 hIn.r1_2 hIn.cz2 hBc.2.2.2.2.2.1 hBc.2.2.2.2.2.2
        (vkcb_rot_step5 hm5)
      intro m6 hm6
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      have hm6' := vkcb_conic_pre6_of hU.1 hU.2.1 hU.2.2.1
        hU.2.2.2.1 hU.2.2.2.2.1 hU.2.2.2.2.2.1 hm6
      apply wp_call_of_spec; apply hCmp
      dsimp only [vals, Arg.val, vkcbCmpMul128Spec]
      rw [vkcb_bv64_ofInt_add, vkcb_bv64_ofInt_toInt hIn.r2_2, vkcb_bv64_ofInt_toInt hIn.nz2,
        vkcb_bv64_ofInt_toInt hIn.r1_2, vkcb_bv64_ofInt_toInt hIn.nxy2]
      have hSigIn0 := vkcb_cmpMul128_inI64 (q.r2 * q.r2) (nz * nz) (q.r1 * q.r1)
        (nx * nx + ny * ny)
      dsimp only at hU
      generalize hSigEq : vkcbCmpMul128 (q.r2 * q.r2) (nz * nz)
        (q.r1 * q.r1) (nx * nx + ny * ny) = sig at hSigIn0 hU ⊢
      apply vkcb_wp_sub0_bv
      apply wp_join_group (ts := [i64]) (P := fun (k, ()) ml =>
        ml = m6 ∧ k = BitVec.ofNat 64 res.kind)
      · rintro _Jk2 ⟨kBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
        exact _hJ2 (BitVec.ofNat 64 res.kind, 0#64 - BitVec.ofInt 64 sig, ()) m6
          ⟨rfl, hU.2.2.2.2.2.2.2.symm ▸ vkcb_bv64_neg_ofInt sig, hm6'⟩
      intro _Jk2 _hJk2
      exact vkcb_conic_cone_sig_wp hIn.hsI hSigIn0 hIn.nxI hIn.nyI hU.2.2.2.2.2.2.1
        (_hJk2 _ _ ⟨rfl, rfl⟩)
    · intro hc
      have hSph := vkcb_conic_sph_of hQKind hqkZ hne1 hc
      have hU := vkcb_conic_sph_unpack hSph hax hay haz hbx hby hbz hcx hcy hcz hhs
      have hBc := hIB.2.2 hSph
      apply vkcb_wp_ld64_off lqsc; apply vkcb_wp_ld64_off lqr1
      rw [hscQ]
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st10 hSub hIn.a3 hBc.1.1 hBc.1.2 hMem0
      intro m1 hm1
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st10 hSub hIn.ab3 hBc.2.1.1 hBc.2.1.2 (vkcb_rot_step1 hm1)
      intro m2 hm2
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st10 hSub hIn.b3 hBc.2.2.1.1 hBc.2.2.1.2 (vkcb_rot_step2 hm2)
      intro m3 hm3
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st10 hSub hIn.ac3 hBc.2.2.2.1.1 hBc.2.2.2.1.2 (vkcb_rot_step3 hm3)
      intro m4 hm4
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st10 hSub hIn.bc3 hBc.2.2.2.2.1.1 hBc.2.2.2.2.1.2 (vkcb_rot_step4 hm4)
      intro m5 hm5
      repeat (first | apply vkcb_wp_add64_vi | apply vkcb_wp_mul_int | apply vkcb_wp_add_int |
        apply vkcb_wp_mul2_int)
      apply vkcb_conic_st hSub h1I64 hIn.c3 hIn.r1s hIn.r1s
        hBc.2.2.2.2.2.1 hBc.2.2.2.2.2.2 (vkcb_rot_step5 hm5)
      intro m6 hm6
      have hm6' := vkcb_conic_pre6_of hU.1 hU.2.1 hU.2.2.1
        hU.2.2.2.1 hU.2.2.2.2.1 hU.2.2.2.2.2.1 hm6
      have lpsc6 := vkcb_load64_of_eq_right hm6' hPlRo.2.2.2.1
      have lqr1_6 := vkcb_load64_of_eq_right hm6' hQRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkcb_wp_sub0_imm
      apply vkcb_wp_ld64_off lpsc6; apply vkcb_wp_ld64_off lqr1_6
      rw [hscP]
      repeat (first | apply vkcb_wp_mul_int | apply vkcb_wp_add_int)
      apply wp_join_group (ts := [i64]) (P := fun (k, ()) ml =>
        ml = m6 ∧ k = BitVec.ofNat 64 res.kind)
      · rintro _Jk2 ⟨kBv, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
        exact _hJ2 (BitVec.ofNat 64 res.kind, 0#64 - 1#64, ())
          m6 ⟨rfl, by rw [hU.2.2.2.2.2.2.2]; rfl, hm6'⟩
      intro _Jk2 _hJk2
      exact vkcb_conic_cmp3_wp hIn.hs2 hIn.pr1_2 (by rw [hU.2.2.2.2.2.2.1]) (_hJk2 _ _ ⟨rfl, rfl⟩)

#assert_std3 vkcb_wp_load64
#assert_std3 vkcb_wp_load32
#assert_std3 vkcb_wp_store64
#assert_std3 vkcb_wp_store64_arg
#assert_std3 vkcb_bv32_zext64_toNat
#assert_std3 vkcb_bv64_ofNat_toNat
#assert_std3 vkcb_bv64_add1_toNat
#assert_std3 vkcb_bv64_mul_off
#assert_std3 vkcb_bv64_ofInt_toInt
#assert_std3 vkcb_bv64_ofInt_mul
#assert_std3 vkcb_bv64_ofInt_add
#assert_std3 vkcb_bv64_ofInt_sub
#assert_std3 vkcb_bv64_neg_ofInt
#assert_std3 vkcb_bv64_ofInt_eq_iff
#assert_std3 vkcb_bv64_slt_iff
#assert_std3 vkcb_bv64_slt_false
#assert_std3 vkcb_bv64_shift_le_iff
#assert_std3 vkcb_bv64_shift_ok
#assert_std3 vkcb_bv64_shift_fail
#assert_std3 vkcb_fail_iff
#assert_std3 vkcb_sep_eq_weaken
#assert_std3 vkcb_surfRoAt_of_eq
#assert_std3 vkcb_word64Slots_append
#assert_std3 vkcb_word64Slots_one_store
#assert_std3 vkcb_word64Slots_of_cell64
#assert_std3 vkcb_word64Array_append
#assert_std3 vkcb_i64Array_append
#assert_std3 vkcb_word64Slots_of_i64Array
#assert_std3 vkcb_word64Slots_of_word64Array
#assert_std3 vkcb_word64Array_load
#assert_std3 vkcb_word64Array_store_set
#assert_std3 vkcb_word64Slots_store_nat_at
#assert_std3 vkcb_word64Slots_store_i64_at
#assert_std3 vkcb_surf_prod_bound
#assert_std3 vkcb_umul64_hi_wp
#assert_std3 vkcb_mul128_hi_wp
#assert_std3 vkcb_cmp_mul128_wp
#assert_std3 vkcb_store_sub_mul128_wp
#assert_std3 vkcb_check_surf_wp
#assert_std3 vkcb_wp_ld64_off
#assert_std3 vkcb_wp_store64_off
#assert_std3 vkcb_wp_sub_ld2_int
#assert_std3 vkcb_wp_dot3_ld_int
#assert_std3 vkcb_wp_dot3_var_int
#assert_std3 vkcb_plane_quadric_conic_wp

end LeanQbe.T.Examples.BRep.Proofs
