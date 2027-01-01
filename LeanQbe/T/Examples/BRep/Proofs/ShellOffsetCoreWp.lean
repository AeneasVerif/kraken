/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellOffset
public import LeanQbe.T.Examples.BRep.Spec.ShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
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
# FrameCalc V2.10 Core Total-Correctness WP Proofs (`1`–`8`) for `NativeBRepShellOffset`
  (`BRep/Proofs/ShellOffsetCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 350` lines):
1. `shoff_gcd_u64_wp`
2. `shoff_gcd_abs_wp`
3. `shoff_isqrt_u64_wp`
4. `shoff_sdiv_pos_wp`
5. `shoff_umul64_hi_wp`
6. `shoff_mul128_hi_wp`
7. `shoff_check_surf_wp`
8. `shoff_check_draft_spec_wp`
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
open LeanQbe.T.Examples.BRep.Src.ShellOffset
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Load/Store, BitVec, & Separation-Logic Helpers (`shoff*`) -/

/-- Opaque wrapper preventing `fsteps_nogrp` from eagerly applying postconditions. -/
public structure ShoffHoldPost (P : Prop) : Prop where
  val : P

public theorem shoff_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem shoff_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem shoff_store_cell32 {a : BitVec 64} {v0 : BitVec 32} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell (t := i32) a v0 ⋆ R) m) :
    storeOk m i32 a ∧ (cell (t := i32) a v ⋆ R) (storeMem m i32 a v) :=
  store_cell (t := i32) v (by decide) h

public theorem shoff_wp_store64_cell {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a w0 v : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : (cell64 a w0 ⋆ R) m)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  obtain ⟨st, hm'⟩ := store_cell64 v h
  exact ⟨st, hk _ hm'⟩

public theorem shoff_wp_store32_cell {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {w0 v : BitVec 32} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : (cell (t := i32) a w0 ⋆ R) m)
    (hk : ∀ m', (cell (t := i32) a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := by
  obtain ⟨st, hm'⟩ := shoff_store_cell32 v h
  exact ⟨st, hk _ hm'⟩

public theorem shoff_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem shoff_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem shoff_bv64_ofInt_toInt {v : Int} (hv : vkabInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem shoff_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem shoff_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem shoff_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem shoff_bv64_ofInt_eq_iff {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [shoff_bv64_ofInt_toInt ha, shoff_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem shoff_bv64_ofInt_ofNat (n : Nat) :
    BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

public theorem shoff_bv64_shift_le_iff {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := shoff_bv64_ofInt_toInt hv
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
    · rw [Nat.mod_eq_of_lt hwrap]; exact ⟨fun _ => by omega, fun _ => by omega⟩
    · have hwle : 2 ^ 64 ≤ n + B := Nat.le_of_not_lt hwrap
      have hsubLt : n + B - 2 ^ 64 < B := by omega
      rw [Nat.mod_eq_sub_mod hwle,
          Nat.mod_eq_of_lt (Nat.lt_trans hsubLt (Nat.lt_trans hB (by decide)))]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

public theorem shoff_bv64_shift_ok {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega)] at h
  exact (shoff_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem shoff_bv64_shift_fail {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((shoff_bv64_shift_le_iff hv hB).mpr hb) h

public theorem shoff_in_range_prod {a b A B : Int} (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hA : 0 ≤ A := by omega
  have hB : 0 ≤ B := by omega
  have haA : a.natAbs ≤ A.toNat := by omega
  have hbB : b.natAbs ≤ B.toNat := by omega
  have hMul : (a * b).natAbs ≤ A.toNat * B.toNat := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul haA hbB
  have hAB : ((A.toNat * B.toNat : Nat) : Int) = A * B := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB]
  omega

public theorem shoff_in64_of_bound {v B : Int} (hv : -B ≤ v ∧ v ≤ B) (hB : B ≤ 2 ^ 62) :
    vkabInI64 v := by
  unfold vkabInI64; omega

public theorem shoff_bv64_dot3_eq_iff {a1 a2 a3 b1 b2 b3 rhs A B R : Int}
    (ha1 : -A ≤ a1 ∧ a1 ≤ A) (ha2 : -A ≤ a2 ∧ a2 ≤ A) (ha3 : -A ≤ a3 ∧ a3 ≤ A)
    (hb1 : -B ≤ b1 ∧ b1 ≤ B) (hb2 : -B ≤ b2 ∧ b2 ≤ B) (hb3 : -B ≤ b3 ∧ b3 ≤ B)
    (hr : -R ≤ rhs ∧ rhs ≤ R) (hAB : 3 * (A * B) ≤ 2 ^ 62) (hR : R ≤ 2 ^ 62) :
    BitVec.ofInt 64 a1 * BitVec.ofInt 64 b1 + BitVec.ofInt 64 a2 * BitVec.ofInt 64 b2 +
      BitVec.ofInt 64 a3 * BitVec.ofInt 64 b3 = BitVec.ofInt 64 rhs ↔
    a1 * b1 + a2 * b2 + a3 * b3 = rhs := by
  have p1 := shoff_in_range_prod ha1 hb1
  have p2 := shoff_in_range_prod ha2 hb2
  have p3 := shoff_in_range_prod ha3 hb3
  simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add]
  exact shoff_bv64_ofInt_eq_iff
    (shoff_in64_of_bound (B := 3 * (A * B)) (by omega) hAB)
    (shoff_in64_of_bound hr hR)

public theorem shoff_bv64_abs_eq {v : Int} (hv : -(2 ^ 63 : Int) < v ∧ v < 2 ^ 63) :
    (if BitVec.slt (BitVec.ofInt 64 v) 0#64 then 0#64 - BitVec.ofInt 64 v
     else BitVec.ofInt 64 v) = BitVec.ofNat 64 v.natAbs := by
  have hI : vkabInI64 v := by unfold vkabInI64; omega
  have hSlt : BitVec.slt (BitVec.ofInt 64 v) 0#64 = decide (v < 0) := by
    rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hI]; rfl
  rw [hSlt]
  by_cases hneg : v < 0
  · simp only [decide_eq_true hneg, ite_true]
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, shoff_bv64_ofInt_sub,
        show (0 : Int) - v = (v.natAbs : Int) by omega, shoff_bv64_ofInt_ofNat]
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ite_false]
    have hV : (v.natAbs : Int) = v := by omega
    rw [← shoff_bv64_ofInt_ofNat, hV]

public theorem shoff_bv64_resign_eq {v : Int} {q : Nat}
    (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) (_hq : q < 2 ^ 63) :
    (if BitVec.slt (BitVec.ofInt 64 v) 0#64 then 0#64 - BitVec.ofNat 64 q
     else BitVec.ofNat 64 q) = BitVec.ofInt 64 (if v < 0 then -(q : Int) else (q : Int)) := by
  have hI : vkabInI64 v := by unfold vkabInI64; omega
  have hSlt : BitVec.slt (BitVec.ofInt 64 v) 0#64 = decide (v < 0) := by
    rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hI]; rfl
  rw [hSlt]
  by_cases hneg : v < 0
  · simp only [hneg, decide_true, ite_true]
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ← shoff_bv64_ofInt_ofNat q,
        shoff_bv64_ofInt_sub, Int.zero_sub]
  · simp only [hneg, decide_false, Bool.false_eq_true, ite_false, shoff_bv64_ofInt_ofNat]

public theorem shoff_fail3_iff {P : Prop} (hN : ¬ P) : 3#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem shoff_fail5_iff {P : Prop} (hN : ¬ P) : 5#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem shoff_sep_weaken_l {P P' Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, P m0 → P' m0) : (P' ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, hw m1 h1, h2⟩

public theorem shoff_sep_weaken_r {P Q Q' : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, Q m0 → Q' m0) : (P ⋆ Q') m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, h1, hw m2 h2⟩

public theorem shoff_sep_ex_l {α : Type} {F : α → Mem 64 → Prop} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : ((fun mx => ∃ a, F a mx) ⋆ Q) m) : ∃ a, (F a ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, ⟨a, h1⟩, h2⟩ := sep_iff.mp h
  exact ⟨a, sep_iff.mpr ⟨m1, m2, u, d, h1, h2⟩⟩

public theorem shoff_w64 {a w : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a w ⋆ P) m) : ((fun mx => ∃ v, cell64 a v mx) ⋆ P) m :=
  shoff_sep_weaken_l h fun _ c => ⟨w, c⟩

public theorem shoff_w32 {a : BitVec 64} {w : BitVec 32} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) a w ⋆ P) m) : ((fun mx => ∃ v, cell (t := i32) a v mx) ⋆ P) m :=
  shoff_sep_weaken_l h fun _ c => ⟨w, c⟩

public theorem shoff_frame_surf {P R : Mem 64 → Prop} {p : BitVec 64} {s : VkabSurfModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → ShoffSurfRoAt p s mR) :
    ShoffSurfRoAt p s m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨hRng, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14,
    l15, l16⟩
  exact ⟨hRng, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15, loadVal_frame hEq l16⟩

public theorem shoff_frame_draft {P R : Mem 64 → Prop} {p : BitVec 64} {dr : ShoffDraftSpecModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → ShoffDraftSpecRoAt p dr mR) :
    ShoffDraftSpecRoAt p dr m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9,
    l0, l1, l2, l3, l4, l5, l6, l7, l8⟩
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8⟩

public theorem shoff_word64Slots_step (p c : BitVec 64) (n : Nat) :
    ShoffWord64Slots (p + c) (n + 1) =
      ((fun m => ∃ w : BitVec 64, cell64 (p + c) w m) ⋆
       ShoffWord64Slots (p + (c + 8#64)) n) := by
  simp only [ShoffWord64Slots, BitVec.add_assoc]

public theorem shoff_surfSlot_eq (p : BitVec 64) :
    ShoffSurfSlot p =
      ((fun m => ∃ w : BitVec 32, cell (t := i32) p w m) ⋆
       (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 32#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 40#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 48#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 56#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 64#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 72#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 80#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 88#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 96#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 104#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 112#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 120#64) w m)) := by
  unfold ShoffSurfSlot
  simp only [ShoffWord64Slots, BitVec.add_assoc]
  have h16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
  have h24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
  have h32 : (8#64 : BitVec 64) + 24#64 = 32#64 := rfl
  have h40 : (8#64 : BitVec 64) + 32#64 = 40#64 := rfl
  have h48 : (8#64 : BitVec 64) + 40#64 = 48#64 := rfl
  have h56 : (8#64 : BitVec 64) + 48#64 = 56#64 := rfl
  have h64 : (8#64 : BitVec 64) + 56#64 = 64#64 := rfl
  have h72 : (8#64 : BitVec 64) + 64#64 = 72#64 := rfl
  have h80 : (8#64 : BitVec 64) + 72#64 = 80#64 := rfl
  have h88 : (8#64 : BitVec 64) + 80#64 = 88#64 := rfl
  have h96 : (8#64 : BitVec 64) + 88#64 = 96#64 := rfl
  have h104 : (8#64 : BitVec 64) + 96#64 = 104#64 := rfl
  have h112 : (8#64 : BitVec 64) + 104#64 = 112#64 := rfl
  have h120 : (8#64 : BitVec 64) + 112#64 = 120#64 := rfl
  simp only [h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem shoff_surfAt_to_slot {p : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (h : ShoffSurfAt p s m) : ShoffSurfSlot p m := by
  rw [shoff_surfSlot_eq]
  rcases h with ⟨_, hC⟩
  have h1 := shoff_w32 (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h2 := shoff_w32 (fperm% h1 : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h3 := shoff_w64 (fperm% h2 : (cell64 (p + 8#64) _ ⋆ _) m)
  have h4 := shoff_w64 (fperm% h3 : (cell64 (p + 16#64) _ ⋆ _) m)
  have h5 := shoff_w64 (fperm% h4 : (cell64 (p + 24#64) _ ⋆ _) m)
  have h6 := shoff_w64 (fperm% h5 : (cell64 (p + 32#64) _ ⋆ _) m)
  have h7 := shoff_w64 (fperm% h6 : (cell64 (p + 40#64) _ ⋆ _) m)
  have h8 := shoff_w64 (fperm% h7 : (cell64 (p + 48#64) _ ⋆ _) m)
  have h9 := shoff_w64 (fperm% h8 : (cell64 (p + 56#64) _ ⋆ _) m)
  have h10 := shoff_w64 (fperm% h9 : (cell64 (p + 64#64) _ ⋆ _) m)
  have h11 := shoff_w64 (fperm% h10 : (cell64 (p + 72#64) _ ⋆ _) m)
  have h12 := shoff_w64 (fperm% h11 : (cell64 (p + 80#64) _ ⋆ _) m)
  have h13 := shoff_w64 (fperm% h12 : (cell64 (p + 88#64) _ ⋆ _) m)
  have h14 := shoff_w64 (fperm% h13 : (cell64 (p + 96#64) _ ⋆ _) m)
  have h15 := shoff_w64 (fperm% h14 : (cell64 (p + 104#64) _ ⋆ _) m)
  have h16 := shoff_w64 (fperm% h15 : (cell64 (p + 112#64) _ ⋆ _) m)
  have h17 := shoff_w64 (fperm% h16 : (cell64 (p + 120#64) _ ⋆ _) m)
  fperm h17

/-! ## 2. Arithmetic & Validation WP Proofs (`1`–`8`) -/

/-- 1. `brep_shoff_gcd_u64`: exact Euclidean GCD on `u64`. -/
public theorem shoff_gcd_u64_wp (Γ : Env) :
    ∀ xs m Q X, shoffGcdU64Spec xs m Q X → Func.wp Γ brep_shoff_gcd_u64.body xs m Q X := by
  dsimp only [brep_shoff_gcd_u64, shoffGcdU64Spec]
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, brep_shoff_gcd_u64_body]
  floop_inv
    (inv := fun (a, b, ()) ml => ml = m ∧ Nat.gcd a.toNat b.toNat = Nat.gcd a0.toNat b0.toNat)
    (μ := fun (_, b, ()) => b.toNat)
  · fjump; exact ⟨rfl, rfl⟩
  rename_i hIH hGcd
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hbPos : 0 < b.toNat := by
        cases Nat.eq_zero_or_pos b.toNat with
        | inl hz => exfalso; exact (by assumption : b ≠ 0#64) (BitVec.eq_of_toNat_eq hz)
        | inr hp => exact hp
      have hrEq : (a - (a / b) * b).toNat = a.toNat % b.toNat := by
        have hq : (a / b).toNat = a.toNat / b.toNat := BitVec.toNat_udiv
        have hqb : (a.toNat / b.toNat) * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
        have hmul : ((a / b) * b).toNat = (a.toNat / b.toNat) * b.toNat := by
          rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqb a.isLt)]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hmul ▸ hqb)), hmul, Nat.mul_comm]
        have hdm := Nat.div_add_mod a.toNat b.toNat; omega
      exact hrEq ▸ Nat.mod_lt a.toNat hbPos
  · ftactic =>
      have hbPos : 0 < b.toNat := by
        cases Nat.eq_zero_or_pos b.toNat with
        | inl hz => exfalso; exact (by assumption : b ≠ 0#64) (BitVec.eq_of_toNat_eq hz)
        | inr hp => exact hp
      have hrEq : (a - (a / b) * b).toNat = a.toNat % b.toNat := by
        have hq : (a / b).toNat = a.toNat / b.toNat := BitVec.toNat_udiv
        have hqb : (a.toNat / b.toNat) * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
        have hmul : ((a / b) * b).toNat = (a.toNat / b.toNat) * b.toNat := by
          rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqb a.isLt)]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hmul ▸ hqb)), hmul, Nat.mul_comm]
        have hdm := Nat.div_add_mod a.toNat b.toNat; omega
      refine ⟨rfl, ?_⟩
      rw [hrEq, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hGcd
  ftactic =>
  have hb0 : b = 0#64 := by assumption
  subst hb0
  have hEq : a = BitVec.ofNat 64 (Nat.gcd a0.toNat b0.toNat) := by
    rw [← hGcd, show (0#64).toNat = 0 from rfl, Nat.gcd_zero_right]
    simp [BitVec.ofNat_toNat]
  rw [hEq]; exact hQ

/-- 2. `brep_shoff_gcd_abs`: exact `gcd(a, |b|)` for `b ≠ -2^63`. -/
public theorem shoff_gcd_abs_wp (Γ : Env)
    (hGcd : Γ.Has "brep_shoff_gcd_u64" shoffGcdU64Spec) :
    ∀ xs m Q X, shoffGcdAbsSpec xs m Q X → Func.wp Γ brep_shoff_gcd_abs.body xs m Q X := by
  dsimp only [brep_shoff_gcd_abs, shoffGcdAbsSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨hbNe, hQ⟩
  dsimp only at hbNe hQ
  have hbLo : -(2 ^ 63 : Int) < b.toInt := by have := b.le_toInt; omega
  have hbHi : b.toInt < 2 ^ 63 := b.toInt_lt
  have hAbs : (if BitVec.slt b 0 then 0 - b else b) = BitVec.ofNat 64 b.toInt.natAbs := by
    simpa [BitVec.ofInt_toInt] using shoff_bv64_abs_eq (v := b.toInt) ⟨hbLo, hbHi⟩
  unfold Func.wp brep_shoff_gcd_abs_body
  apply wp_join_group (ts := [i64])
    (P := fun (ab, ()) ml => ml = m ∧ ab = BitVec.ofNat 64 b.toInt.natAbs)
  · rintro _J ⟨ab, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    apply wp_call_of_spec; apply hGcd
    dsimp only [vals, Arg.val, shoffGcdU64Spec]
    rw [shoff_bv64_ofNat_toNat (by omega)]; exact hQ
  · intro _J _hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc' : b.slt 0#64 = true := hc
          exact ⟨rfl, by simpa [hc'] using hAbs⟩
      · ftactic =>
          have hc' : b.slt 0#64 = false := hc
          exact ⟨rfl, by simpa [hc'] using hAbs⟩

/-- 3. `brep_shoff_isqrt_u64`: exact integer square root for `n < 2^32`. -/
public theorem shoff_isqrt_u64_wp (Γ : Env) :
    ∀ xs m Q X, shoffIsqrtU64Spec xs m Q X → Func.wp Γ brep_shoff_isqrt_u64.body xs m Q X := by
  dsimp only [brep_shoff_isqrt_u64]
  rintro ⟨n, ⟨⟩⟩ m Q X ⟨hnLt, hQ⟩
  dsimp only at hnLt hQ
  have hSpec := shoff_isqrt_spec hnLt
  dsimp only [Func.wp, brep_shoff_isqrt_u64_body]
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hn0 : n = 0#64 := by assumption
      subst hn0; exact hQ
  · ftactic =>
      floop_inv
        (inv := fun (lo, hi, ()) ml =>
          ml = m ∧ lo.toNat < hi.toNat ∧ hi.toNat ≤ 65536 ∧
          lo.toNat * lo.toNat ≤ n.toNat ∧ n.toNat < hi.toNat * hi.toNat)
        (μ := fun (lo, hi, ()) => hi.toNat - lo.toNat)
      · fjump
        exact ⟨rfl, by decide, by decide, by simp, by change n.toNat < 65536 * 65536; omega⟩
      rename_i hIH hLt hHiLe hLoSq hHiSq
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hStep : lo.toNat + 1 < hi.toNat := by
            have h1 : (lo + 1#64).toNat = lo.toNat + 1 := by
              rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by decide),
                  Nat.mod_eq_of_lt (by omega)]
            have := (by assumption : (lo + 1#64).toNat < hi.toNat); omega
          have hMid : ((lo + hi) >>> (1 : Nat)).toNat = (lo.toNat + hi.toNat) / 2 := by
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
                Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
          have hMidLe : (lo.toNat + hi.toNat) / 2 ≤ 65536 := by omega
          have hMidSqLt : ((lo.toNat + hi.toNat) / 2) * ((lo.toNat + hi.toNat) / 2) < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul hMidLe hMidLe) (by decide)
          apply wp_join_group (ts := [i64, i64])
            (P := fun (lo', hi', ()) ml =>
              ml = m ∧ hi'.toNat - lo'.toNat < hi.toNat - lo.toNat ∧
              lo'.toNat < hi'.toNat ∧ hi'.toNat ≤ 65536 ∧
              lo'.toNat * lo'.toNat ≤ n.toNat ∧ n.toNat < hi'.toNat * hi'.toNat)
          · rintro _J ⟨lo', hi', ⟨⟩⟩ ml ⟨rfl, hDec, hL', hH', hLS', hHS'⟩
            dsimp only [Blocks.get]
            exact hIH (lo', hi', ()) ml hDec ⟨rfl, hL', hH', hLS', hHS'⟩
          · intro _J _hJ
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hLe : ((lo.toNat + hi.toNat) / 2) * ((lo.toNat + hi.toNat) / 2) ≤ n.toNat := by
                  rw [hMid, Nat.mod_eq_of_lt hMidSqLt] at hc; exact hc
                exact ⟨rfl, by rw [hMid]; omega, by rw [hMid]; omega, hHiLe,
                  by rw [hMid]; exact hLe, hHiSq⟩
            · ftactic =>
                have hGt : n.toNat < ((lo.toNat + hi.toNat) / 2) * ((lo.toNat + hi.toNat) / 2) := by
                  rw [hMid, Nat.mod_eq_of_lt hMidSqLt] at hc; omega
                exact ⟨rfl, by rw [hMid]; omega, by rw [hMid]; omega, by rw [hMid]; omega,
                  hLoSq, by rw [hMid]; exact hGt⟩
      · ftactic =>
          have hEq1 : hi.toNat = lo.toNat + 1 := by
            have h1 : (lo + 1#64).toNat = lo.toNat + 1 := by
              rw [BitVec.toNat_add]; simp; omega
            have : ¬ (lo + 1#64).toNat < hi.toNat := by assumption
            omega
          have hLoEq : lo.toNat = shoffIsqrt n.toNat := by
            have h1 : lo.toNat * lo.toNat ≤ n.toNat := hLoSq
            have h2 : n.toNat < (lo.toNat + 1) * (lo.toNat + 1) := hEq1 ▸ hHiSq
            have h3 := hSpec.1; have h4 := hSpec.2
            have hLe : ∀ a b : Nat, a * a < b * b → a < b := fun a b h => by
              apply Classical.byContradiction; intro hge
              have : b ≤ a := by omega
              exact Nat.not_le.mpr h (Nat.mul_le_mul this this)
            have := hLe lo.toNat (shoffIsqrt n.toNat + 1) (by omega)
            have := hLe (shoffIsqrt n.toNat) (lo.toNat + 1) (by omega)
            omega
          have hBv : lo = BitVec.ofNat 64 (shoffIsqrt n.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [hLoEq, shoff_bv64_ofNat_toNat (by omega)]
          rw [hBv]; exact hQ

/-- 4. `brep_shoff_sdiv_pos`: exact signed magnitude division by positive `d`. -/
public theorem shoff_sdiv_pos_wp (Γ : Env) :
    ∀ xs m Q X, shoffSDivPosSpec xs m Q X → Func.wp Γ brep_shoff_sdiv_pos.body xs m Q X := by
  dsimp only [brep_shoff_sdiv_pos]
  rintro ⟨v, d, ⟨⟩⟩ m Q X ⟨hvLo, hvHi, hdPos, hQ⟩
  dsimp only at hvLo hvHi hdPos hQ
  have hAbs : (if BitVec.slt v 0 then 0 - v else v) = BitVec.ofNat 64 v.toInt.natAbs := by
    simpa [BitVec.ofInt_toInt] using shoff_bv64_abs_eq (v := v.toInt) ⟨by omega, by omega⟩
  have hvAbsLt : v.toInt.natAbs < 2 ^ 63 := by omega
  have hDiv : BitVec.ofNat 64 v.toInt.natAbs / d = BitVec.ofNat 64 (v.toInt.natAbs / d.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have hResign : (if BitVec.slt v 0#64 then 0#64 - BitVec.ofNat 64 (v.toInt.natAbs / d.toNat)
      else BitVec.ofNat 64 (v.toInt.natAbs / d.toNat)) =
      BitVec.ofInt 64 (shoffSDivPos v.toInt d.toNat) := by
    have hqLt : v.toInt.natAbs / d.toNat < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    simpa [BitVec.ofInt_toInt, shoffSDivPos] using
      shoff_bv64_resign_eq (v := v.toInt) (q := v.toInt.natAbs / d.toNat) ⟨hvLo, hvHi⟩ hqLt
  unfold Func.wp brep_shoff_sdiv_pos_body
  apply wp_join_group (ts := [i64])
    (P := fun (av, ()) ml => ml = m ∧ av = BitVec.ofNat 64 v.toInt.natAbs)
  · rintro _J ⟨av, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h0 : v.slt 0#64 = true := hc
          have hEq : (0 : BitVec 64) - BitVec.ofNat 64 v.toInt.natAbs / d =
              BitVec.ofInt 64 (shoffSDivPos v.toInt d.toNat) := by
            rw [show (0 : BitVec 64) = 0#64 from rfl, hDiv]; simpa [h0] using hResign
          rw [hEq]; exact hQ
      · ftactic =>
          have h0 : v.slt 0#64 = false := hc
          have hEq : BitVec.ofNat 64 v.toInt.natAbs / d =
              BitVec.ofInt 64 (shoffSDivPos v.toInt d.toNat) := by
            rw [hDiv]; simpa [h0] using hResign
          rw [hEq]; exact hQ
  · intro _J _hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h0 : v.slt 0#64 = true := hc
          exact ⟨rfl, by simpa [h0] using hAbs⟩
      · ftactic =>
          have h0 : v.slt 0#64 = false := hc
          exact ⟨rfl, by simpa [h0] using hAbs⟩

/-- 5. `brep_shoff_umul64_hi`: exact unsigned 64×64 high 64 bits. -/
public theorem shoff_umul64_hi_wp (Γ : Env) :
    ∀ xs m Q X, shoffUmul64HiSpec xs m Q X → Func.wp Γ brep_shoff_umul64_hi.body xs m Q X := by
  dsimp [brep_shoff_umul64_hi, shoffUmul64HiSpec]
  rintro ⟨ua, ub, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_shoff_umul64_hi_body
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
      have ha0 := hmask ua; have ha1 := hshr ua; have hb0 := hmask ub; have hb1 := hshr ub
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
        have hSumLt := hEx.2; have hEq := hEx.1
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

/-- 6. `brep_shoff_mul128_hi`: exact signed 64×64 high 64 bits (Hacker's Delight). -/
public theorem shoff_mul128_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_shoff_umul64_hi" shoffUmul64HiSpec) :
    ∀ xs m Q X, shoffMul128HiSpec xs m Q X → Func.wp Γ brep_shoff_mul128_hi.body xs m Q X := by
  dsimp [brep_shoff_mul128_hi, shoffMul128HiSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  have hEx := (vkab_mul128_hi_exact a b).1
  have h0eq : (0#64 : BitVec 64) = (0 : BitVec 64) := rfl
  unfold Func.wp brep_shoff_mul128_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hUmul
      dsimp only [vals, Arg.val, shoffUmul64HiSpec]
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

/-- 7. `brep_shoff_check_surf`: exact `VkabSurfValid` decider. -/
public theorem shoff_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, shoffCheckSurfSpec xs m Q X → Func.wp Γ brep_shoff_check_surf.body xs m Q X := by
  dsimp only [brep_shoff_check_surf, shoffCheckSurfSpec]
  rintro ⟨p, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨s, hNe, hS, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_check_surf_body]; sym => fsteps_nogrp
  · dsimp only at hNe hS hQ
    have hHold : ShoffHoldPost (∀ rc, (rc = 1#64 ↔ VkabSurfValid s) →
        (rc ≠ 1#64 → rc = 3#64) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : ShoffHoldPost (¬ VkabSurfValid s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (shoff_fail3_iff hN) (fun _ => rfl)⟩
    rcases hS with ⟨⟨hidR, hkR, hscR, hcxR, hcyR, hczR, huxR, huyR, huzR,
      hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hr1R, hr2R⟩,
      _, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    dsimp only [Func.wp, brep_shoff_check_surf_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply shoff_wp_load32 lk
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lsc
          fsteps_nogrp
          · ftactic =>
              rw [Nat.mod_eq_of_lt hkR, Nat.mod_eq_of_lt (by omega : s.kind < 2 ^ 64)] at hc
              exact hF3.val fun h => by have := h.2.1; unfold vkabSurfTorus at this; omega
          · ftactic =>
              have hsc0 : s.frameScale = 0 := by
                have := congrArg BitVec.toNat hc
                rw [shoff_bv64_ofNat_toNat hscR] at this; exact this
              exact hF3.val fun h => by have := h.2.2.1; omega
          · ftactic =>
              have h1024 : BitVec.toNat (1024 : BitVec 64) = 1024 := rfl
              rw [h1024, Nat.mod_eq_of_lt hscR] at hc
              exact hF3.val fun h => by
                have := h.2.2.2.1; unfold vkabFrameScaleMax at this; omega
          · ftactic =>
              rename_i hkLe hscNe0
              have h1024 : BitVec.toNat (1024 : BitVec 64) = 1024 := rfl
              rw [Nat.mod_eq_of_lt hkR, Nat.mod_eq_of_lt (by omega : s.kind < 2 ^ 64)] at hkLe
              have hk4 : s.kind ≤ 4 := by omega
              have hsc1 : 1 ≤ s.frameScale := by
                have h0 : s.frameScale ≠ 0 := fun h0 =>
                  hscNe0 (by
                    apply BitVec.eq_of_toNat_eq; rw [shoff_bv64_ofNat_toNat hscR]; exact h0)
                omega
              have hsc2 : s.frameScale ≤ 1024 := by
                rw [h1024, Nat.mod_eq_of_lt hscR] at hc; omega
              clear lk lsc hscNe0 hc
              sym =>
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lcx
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lcy
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lcz
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lux
                fsteps_nogrp; ftactic => apply shoff_wp_load64 luy
                fsteps_nogrp; ftactic => apply shoff_wp_load64 luz
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lvx
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lvy
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lvz
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lwy
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lwz
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lr1
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lr2
                fsteps_nogrp
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail huzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hvxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hvyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hvzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hwxR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hwyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hwzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hr1R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      shoff_bv64_shift_fail hr2R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add,
                      shoff_bv64_ofInt_sub] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i bcx bcy bcz bux buy buz bvx bvy bvz bwx bwy bwz br1 br2
                      huu hvv hww huv hvw hwu
                    have hcxB := shoff_bv64_shift_ok hcxR (B := 16384) (by decide) bcx
                    have hcyB := shoff_bv64_shift_ok hcyR (B := 16384) (by decide) bcy
                    have hczB := shoff_bv64_shift_ok hczR (B := 16384) (by decide) bcz
                    have huxB := shoff_bv64_shift_ok huxR (B := 1024) (by decide) bux
                    have huyB := shoff_bv64_shift_ok huyR (B := 1024) (by decide) buy
                    have huzB := shoff_bv64_shift_ok huzR (B := 1024) (by decide) buz
                    have hvxB := shoff_bv64_shift_ok hvxR (B := 1024) (by decide) bvx
                    have hvyB := shoff_bv64_shift_ok hvyR (B := 1024) (by decide) bvy
                    have hvzB := shoff_bv64_shift_ok hvzR (B := 1024) (by decide) bvz
                    have hwxB := shoff_bv64_shift_ok hwxR (B := 1024) (by decide) bwx
                    have hwyB := shoff_bv64_shift_ok hwyR (B := 1024) (by decide) bwy
                    have hwzB := shoff_bv64_shift_ok hwzR (B := 1024) (by decide) bwz
                    have hr1B := shoff_bv64_shift_ok hr1R (B := 16384) (by decide) br1
                    have hr2B := shoff_bv64_shift_ok hr2R (B := 16384) (by decide) br2
                    have hscI : -(1024 : Int) ≤ (s.frameScale : Int) ∧
                        (s.frameScale : Int) ≤ 1024 := by omega
                    have hs2B := shoff_in_range_prod hscI hscI
                    have hs3B := shoff_in_range_prod hs2B hscI
                    have h0B : -(1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1 := by omega
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                        BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    have fUU := (shoff_bv64_dot3_eq_iff huxB huyB huzB huxB huyB huzB hs2B
                      (by decide) (by decide)).mp
                      (by rw [hscEq] at huu; rw [← shoff_bv64_ofInt_mul]; exact huu)
                    have fVV := (shoff_bv64_dot3_eq_iff hvxB hvyB hvzB hvxB hvyB hvzB hs2B
                      (by decide) (by decide)).mp
                      (by rw [hscEq] at hvv; rw [← shoff_bv64_ofInt_mul]; exact hvv)
                    have fWW := (shoff_bv64_dot3_eq_iff hwxB hwyB hwzB hwxB hwyB hwzB hs2B
                      (by decide) (by decide)).mp
                      (by rw [hscEq] at hww; rw [← shoff_bv64_ofInt_mul]; exact hww)
                    have fUV := (shoff_bv64_dot3_eq_iff huxB huyB huzB hvxB hvyB hvzB h0B
                      (by decide) (by decide)).mp (by simpa using huv)
                    have fVW := (shoff_bv64_dot3_eq_iff hvxB hvyB hvzB hwxB hwyB hwzB h0B
                      (by decide) (by decide)).mp (by simpa using hvw)
                    have fWU := (shoff_bv64_dot3_eq_iff hwxB hwyB hwzB huxB huyB huzB h0B
                      (by decide) (by decide)).mp (by simpa using hwu)
                    have fDet : (s.uy * s.vz - s.uz * s.vy) * s.wx +
                        (s.uz * s.vx - s.ux * s.vz) * s.wy + (s.ux * s.vy - s.uy * s.vx) * s.wz =
                        (s.frameScale : Int) * (s.frameScale : Int) * (s.frameScale : Int) := by
                      have h1 := shoff_in_range_prod huyB hvzB
                      have h2 := shoff_in_range_prod huzB hvyB
                      have h3 := shoff_in_range_prod huzB hvxB
                      have h4 := shoff_in_range_prod huxB hvzB
                      have h5 := shoff_in_range_prod huxB hvyB
                      have h6 := shoff_in_range_prod huyB hvxB
                      unfold vkabFrameScaleMaxI at h1 h2 h3 h4 h5 h6
                      have ha := shoff_in_range_prod (a := s.uy * s.vz - s.uz * s.vy)
                        (A := 2 * 1048576) (by omega) hwxB
                      have hb := shoff_in_range_prod (a := s.uz * s.vx - s.ux * s.vz)
                        (A := 2 * 1048576) (by omega) hwyB
                      have hc' := shoff_in_range_prod (a := s.ux * s.vy - s.uy * s.vx)
                        (A := 2 * 1048576) (by omega) hwzB
                      unfold vkabFrameScaleMaxI at ha hb hc'
                      have hD := hc; rw [hscEq] at hD
                      simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add,
                        shoff_bv64_ofInt_sub] at hD
                      exact (shoff_bv64_ofInt_eq_iff
                        (shoff_in64_of_bound (B := 6 * 1073741824) (by omega) (by decide))
                        (shoff_in64_of_bound hs3B (by decide))).mp hD
                    have hCsOk : ShoffHoldPost
                        (((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
                         (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
                         (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
                         Q (1#64, ()) m) := ⟨fun h1 h2 h3 =>
                      hHold.val 1#64 ⟨fun _ =>
                        ⟨hidR, by unfold vkabSurfTorus; omega, hsc1, hsc2, hcxB, hcyB, hczB,
                         huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB, hr1B, hr2B,
                         fUU, fVV, fWW, fUV, fVW, fWU, fDet, h1, h2, h3⟩,
                        fun _ => rfl⟩ (fun h => absurd rfl h)⟩
                    have hkZ := shoff_bv32_zext64_toNat s.kind hkR
                    have hKindVal : ∀ k : Nat, k < 2 ^ 64 →
                        (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 k ↔
                         s.kind = k) := fun k hk64 => by
                      constructor
                      · intro h; have := congrArg BitVec.toNat h
                        rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this; exact this
                      · intro h; apply BitVec.eq_of_toNat_eq
                        rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact h
                    have hr1Le : (BitVec.ofInt 64 s.r1).sle (0 : BitVec 64) = true ↔ s.r1 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, shoff_bv64_ofInt_toInt hr1R]; rfl
                    have hr2Le : (BitVec.ofInt 64 s.r2).sle (0 : BitVec 64) = true ↔ s.r2 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, shoff_bv64_ofInt_toInt hr2R]; rfl
                    have hr2Ge : (BitVec.ofInt 64 s.r1).sle (BitVec.ofInt 64 s.r2) = true ↔
                        s.r1 ≤ s.r2 := by
                      rw [BitVec.sle_iff_toInt_le, shoff_bv64_ofInt_toInt hr1R,
                          shoff_bv64_ofInt_toInt hr2R]
                    clear lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lr1 lr2
                      bcx bcy bcz bux buy buz bvx bvy bvz bwx bwy bwz br1 br2
                      huu hvv hww huv hvw hwu hc hcxR hcyR hczR huxR huyR huzR
                      hvxR hvyR hvzR hwxR hwyR hwzR hr1R hr2R hcxB hcyB hczB huxB huyB huzB
                      hvxB hvyB hvzB hwxB hwyB hwzB hr1B hr2B fUU fVV fWW fUV fVW fWU fDet
                      hidR hkR hscR hkLe hk4 hsc1 hsc2 hNe hHold hkZ hscI hs2B hs3B h0B hscEq h1024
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

/-- 8. `brep_shoff_check_draft_spec`: exact `ShoffDraftSpecValid` decider. -/
public theorem shoff_check_draft_spec_wp (Γ : Env) :
    ∀ xs m Q X, shoffCheckDraftSpecSpec xs m Q X →
      Func.wp Γ brep_shoff_check_draft_spec.body xs m Q X := by
  dsimp only [brep_shoff_check_draft_spec, shoffCheckDraftSpecSpec]
  rintro ⟨p, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨dr, hNe, hD, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_check_draft_spec_body]; sym => fsteps_nogrp
  · dsimp only at hNe hD hQ
    have hHold : ShoffHoldPost (∀ rc, (rc = 1#64 ↔ ShoffDraftSpecValid dr) →
        (rc ≠ 1#64 → rc = 3#64) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : ShoffHoldPost (¬ ShoffDraftSpecValid dr → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (shoff_fail3_iff hN) (fun _ => rfl)⟩
    rcases hD with ⟨hpxR, hpyR, hpzR, hdxR, hdyR, hdzR, hpsR, hdnR, hddR,
      lpx, lpy, lpz, ldx, ldy, ldz, lps, ldn, ldd⟩
    dsimp only [Func.wp, brep_shoff_check_draft_spec_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lpx
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lpy
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lpz
          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldx
          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldy
          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldz
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lps
          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldd
          fsteps_nogrp
          · ftactic => exact hF3.val fun h =>
              shoff_bv64_shift_fail hpxR (B := 16384) (by decide) hc h.1
          · ftactic => exact hF3.val fun h =>
              shoff_bv64_shift_fail hpyR (B := 16384) (by decide) hc h.2.1
          · ftactic => exact hF3.val fun h =>
              shoff_bv64_shift_fail hpzR (B := 16384) (by decide) hc h.2.2.1
          · ftactic => exact hF3.val fun h =>
              shoff_bv64_shift_fail hdxR (B := 1024) (by decide) hc h.2.2.2.1
          · ftactic => exact hF3.val fun h =>
              shoff_bv64_shift_fail hdyR (B := 1024) (by decide) hc h.2.2.2.2.1
          · ftactic => exact hF3.val fun h =>
              shoff_bv64_shift_fail hdzR (B := 1024) (by decide) hc h.2.2.2.2.2.1
          · ftactic =>
              have h0 : dr.pullS = 0 := by
                have := congrArg BitVec.toNat hc
                rw [shoff_bv64_ofNat_toNat hpsR] at this; exact this
              exact hF3.val fun h => by have := h.2.2.2.2.2.2.1; omega
          · ftactic =>
              have h1024 : BitVec.toNat (1024 : BitVec 64) = 1024 := rfl
              rw [h1024, Nat.mod_eq_of_lt hpsR] at hc
              exact hF3.val fun h => by
                have := h.2.2.2.2.2.2.2.1; unfold vkabFrameScaleMax at this; omega
          · ftactic =>
              rename_i bpx bpy bpz bdx bdy bdz hpsNe hpsLe
              have h1024 : BitVec.toNat (1024 : BitVec 64) = 1024 := rfl
              have hdxB := shoff_bv64_shift_ok hdxR (B := 1024) (by decide) bdx
              have hdyB := shoff_bv64_shift_ok hdyR (B := 1024) (by decide) bdy
              have hdzB := shoff_bv64_shift_ok hdzR (B := 1024) (by decide) bdz
              have hps1 : 1 ≤ dr.pullS := by
                have h0 : dr.pullS ≠ 0 := fun h0 =>
                  hpsNe (by apply BitVec.eq_of_toNat_eq; rw [shoff_bv64_ofNat_toNat hpsR]; exact h0)
                omega
              have hps2 : dr.pullS ≤ 1024 := by rw [h1024, Nat.mod_eq_of_lt hpsR] at hpsLe; omega
              have hps2B : -(1048576 : Int) ≤ (dr.pullS : Int) * (dr.pullS : Int) ∧
                  (dr.pullS : Int) * (dr.pullS : Int) ≤ 1048576 :=
                shoff_in_range_prod (A := 1024) (B := 1024) (by omega) (by omega)
              have hps2Bv : BitVec.ofNat 64 dr.pullS * BitVec.ofNat 64 dr.pullS =
                  BitVec.ofInt 64 ((dr.pullS : Int) * (dr.pullS : Int)) := by
                rw [← shoff_bv64_ofInt_ofNat, shoff_bv64_ofInt_mul]
              have hPP := shoff_bv64_dot3_eq_iff hdxB hdyB hdzB hdxB hdyB hdzB hps2B
                (by decide) (by decide)
              rw [hps2Bv] at hc
              exact hF3.val fun h => hc (hPP.mpr h.2.2.2.2.2.2.2.2.1)
          · ftactic =>
              exact hF3.val fun h =>
                shoff_bv64_shift_fail hdnR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
          · ftactic =>
              have h0 : dr.dNum = 0 :=
                (shoff_bv64_ofInt_eq_iff hdnR ⟨by decide, by decide⟩).mp hc
              exact hF3.val fun h => h.2.2.2.2.2.2.2.2.2.2.1 h0
          · ftactic =>
              have hlt : dr.dDen < 1 := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hddR] at hc; simpa using hc
              exact hF3.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.1; omega
          · ftactic =>
              have hgt : 1024 < dr.dDen := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hddR] at hc; simpa using hc
              exact hF3.val fun h => by
                have := h.2.2.2.2.2.2.2.2.2.2.2.2; unfold shoffDraftBound at this; omega
          · ftactic =>
              rename_i bpx bpy bpz bdx bdy bdz hpsNe hpsLe ePP bdn hdnNe hddLo
              have h1024 : BitVec.toNat (1024 : BitVec 64) = 1024 := rfl
              have hpxB := shoff_bv64_shift_ok hpxR (B := 16384) (by decide) bpx
              have hpyB := shoff_bv64_shift_ok hpyR (B := 16384) (by decide) bpy
              have hpzB := shoff_bv64_shift_ok hpzR (B := 16384) (by decide) bpz
              have hdxB := shoff_bv64_shift_ok hdxR (B := 1024) (by decide) bdx
              have hdyB := shoff_bv64_shift_ok hdyR (B := 1024) (by decide) bdy
              have hdzB := shoff_bv64_shift_ok hdzR (B := 1024) (by decide) bdz
              have hps1 : 1 ≤ dr.pullS := by
                have h0 : dr.pullS ≠ 0 := fun h0 =>
                  hpsNe (by apply BitVec.eq_of_toNat_eq; rw [shoff_bv64_ofNat_toNat hpsR]; exact h0)
                omega
              have hps2 : dr.pullS ≤ 1024 := by rw [h1024, Nat.mod_eq_of_lt hpsR] at hpsLe; omega
              have hps2B : -(1048576 : Int) ≤ (dr.pullS : Int) * (dr.pullS : Int) ∧
                  (dr.pullS : Int) * (dr.pullS : Int) ≤ 1048576 :=
                shoff_in_range_prod (A := 1024) (B := 1024) (by omega) (by omega)
              have hps2Bv : BitVec.ofNat 64 dr.pullS * BitVec.ofNat 64 dr.pullS =
                  BitVec.ofInt 64 ((dr.pullS : Int) * (dr.pullS : Int)) := by
                rw [← shoff_bv64_ofInt_ofNat, shoff_bv64_ofInt_mul]
              have hPP := shoff_bv64_dot3_eq_iff hdxB hdyB hdzB hdxB hdyB hdzB hps2B
                (by decide) (by decide)
              rw [hps2Bv] at ePP
              have fPP := hPP.mp ePP
              have hdnB : shoffInDraft dr.dNum :=
                shoff_bv64_shift_ok hdnR (B := 1024) (by decide) bdn
              have hdnNe' : dr.dNum ≠ 0 := fun h0 =>
                hdnNe ((shoff_bv64_ofInt_eq_iff hdnR ⟨by decide, by decide⟩).mpr h0)
              have hdd1 : 1 ≤ dr.dDen := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hddR] at hddLo
                simp at hddLo; exact hddLo
              have hdd2 : dr.dDen ≤ 1024 := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hddR] at hc
                simp at hc; exact hc
              have hVal : ShoffDraftSpecValid dr :=
                ⟨hpxB, hpyB, hpzB, hdxB, hdyB, hdzB, hps1, hps2, fPP, hdnB, hdnNe', hdd1, hdd2⟩
              exact hHold.val 1#64 ⟨fun _ => hVal, fun _ => rfl⟩ (fun h => absurd rfl h)

#assert_std3 shoff_wp_load64
#assert_std3 shoff_wp_load32
#assert_std3 shoff_store_cell32
#assert_std3 shoff_wp_store64_cell
#assert_std3 shoff_wp_store32_cell
#assert_std3 shoff_bv32_zext64_toNat
#assert_std3 shoff_bv64_ofNat_toNat
#assert_std3 shoff_bv64_ofInt_toInt
#assert_std3 shoff_bv64_ofInt_mul
#assert_std3 shoff_bv64_ofInt_add
#assert_std3 shoff_bv64_ofInt_sub
#assert_std3 shoff_bv64_ofInt_eq_iff
#assert_std3 shoff_bv64_ofInt_ofNat
#assert_std3 shoff_bv64_shift_le_iff
#assert_std3 shoff_bv64_shift_ok
#assert_std3 shoff_bv64_shift_fail
#assert_std3 shoff_in_range_prod
#assert_std3 shoff_in64_of_bound
#assert_std3 shoff_bv64_dot3_eq_iff
#assert_std3 shoff_bv64_abs_eq
#assert_std3 shoff_bv64_resign_eq
#assert_std3 shoff_fail3_iff
#assert_std3 shoff_fail5_iff
#assert_std3 shoff_sep_weaken_l
#assert_std3 shoff_sep_weaken_r
#assert_std3 shoff_sep_ex_l
#assert_std3 shoff_w64
#assert_std3 shoff_w32
#assert_std3 shoff_frame_surf
#assert_std3 shoff_frame_draft
#assert_std3 shoff_word64Slots_step
#assert_std3 shoff_surfSlot_eq
#assert_std3 shoff_surfAt_to_slot
#assert_std3 shoff_gcd_u64_wp
#assert_std3 shoff_gcd_abs_wp
#assert_std3 shoff_isqrt_u64_wp
#assert_std3 shoff_sdiv_pos_wp
#assert_std3 shoff_umul64_hi_wp
#assert_std3 shoff_mul128_hi_wp
#assert_std3 shoff_check_surf_wp
#assert_std3 shoff_check_draft_spec_wp

end LeanQbe.T.Examples.BRep.Proofs
