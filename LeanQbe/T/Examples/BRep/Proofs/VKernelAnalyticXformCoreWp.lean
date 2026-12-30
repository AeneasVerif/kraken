/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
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
# FrameCalc V2.10 Core Total-Correctness WP Proofs (`1`–`9`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 350` lines) Tier-1 total-
correctness WP proofs for Functions `1`–`9`:
1. `vkax_gcd_u64_wp`
2. `vkax_isqrt_u64_wp`
3. `vkax_mat_det_sign_wp`
4. `vkax_check_rigid_mat_wp` (**[EXPORT 1]**)
5. `vkax_check_surf_wp`
6. `vkax_sdiv_pos_wp`
7. `vkax_xform_step_pt_wp`
8. `vkax_xform_dir3_wp`
9. `vkax_xform_surf_wp` (**[EXPORT 2]**)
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Load/Store, BitVec, & Separation-Logic Helpers (`vkax*`) -/

/-- Opaque wrapper preventing `fsteps_nogrp` from eagerly applying postconditions. -/
public structure VkaxHoldPost (P : Prop) : Prop where
  val : P

public theorem vkax_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkax_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkax_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkax_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkax_wp_store32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkax_wp_store32_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v.val)) :
    wp Γ Q X (Expr.store (t := i32) v (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkax_store_cell32 {a : BitVec 64} {v0 : BitVec 32} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell (t := i32) a v0 ⋆ R) m) :
    storeOk m i32 a ∧ (cell (t := i32) a v ⋆ R) (storeMem m i32 a v) :=
  store_cell (t := i32) v (by decide) h

public theorem vkax_wp_store64_cell {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a w0 v : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : (cell64 a w0 ⋆ R) m)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  obtain ⟨st, hm'⟩ := store_cell64 v h
  exact ⟨st, hk _ hm'⟩

public theorem vkax_wp_store32_cell {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {w0 v : BitVec 32} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : (cell (t := i32) a w0 ⋆ R) m)
    (hk : ∀ m', (cell (t := i32) a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := by
  obtain ⟨st, hm'⟩ := vkax_store_cell32 v h
  exact ⟨st, hk _ hm'⟩

public theorem vkax_wp_add64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k) m :=
  hk

public theorem vkax_wp_mul64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k) m :=
  hk

public theorem vkax_wp_cmp64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {o : CmpOp} {a b : Arg Val i64} {hp : Ty.bool = i64.mask}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (o.evalBits a.val b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 .bool hp, args :=
      (a, b, ()) } k) m :=
  hk

public theorem vkax_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem vkax_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkax_bv64_ofInt_toInt {v : Int} (hv : vkabInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkax_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkax_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkax_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem vkax_bv64_ofInt_eq_iff {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [vkax_bv64_ofInt_toInt ha, vkax_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem vkax_bv64_ofInt_ofNat (n : Nat) :
    BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

public theorem vkax_bv64_shift_le_iff {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkax_bv64_ofInt_toInt hv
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

public theorem vkax_bv64_ugt_shift_iff {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
    (BitVec.ult (BitVec.ofNat 64 (2 * B)) (BitVec.ofInt 64 v + BitVec.ofNat 64 B) = false) ↔
    (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_add,
      vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
      Nat.not_lt]
  exact vkax_bv64_shift_le_iff hv hB

public theorem vkax_bv64_shift_ok {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega)] at h
  exact (vkax_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem vkax_bv64_shift_fail {v : Int} (hv : vkabInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((vkax_bv64_shift_le_iff hv hB).mpr hb) h

public theorem vkax_bv64_abs_eq {v : Int} (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) :
    (if BitVec.slt (BitVec.ofInt 64 v) 0#64 then 0#64 - BitVec.ofInt 64 v
     else BitVec.ofInt 64 v) = BitVec.ofNat 64 v.natAbs := by
  have hI : vkabInI64 v := by unfold vkabInI64; omega
  have hSlt : BitVec.slt (BitVec.ofInt 64 v) 0#64 = decide (v < 0) := by
    rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hI]; rfl
  rw [hSlt]
  by_cases hneg : v < 0
  · simp only [decide_eq_true hneg, ite_true]
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, vkax_bv64_ofInt_sub,
        show (0 : Int) - v = (v.natAbs : Int) by omega, vkax_bv64_ofInt_ofNat]
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ite_false]
    have hV : (v.natAbs : Int) = v := by omega
    rw [← vkax_bv64_ofInt_ofNat, hV]

public theorem vkax_bv64_resign_eq {v : Int} {q : Nat} (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62)
    (_hq : q < 2 ^ 62) :
    (if BitVec.slt (BitVec.ofInt 64 v) 0#64 then 0#64 - BitVec.ofNat 64 q
     else BitVec.ofNat 64 q) = BitVec.ofInt 64 (if v < 0 then -(q : Int) else (q : Int)) := by
  have hI : vkabInI64 v := by unfold vkabInI64; omega
  have hSlt : BitVec.slt (BitVec.ofInt 64 v) 0#64 = decide (v < 0) := by
    rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hI]; rfl
  rw [hSlt]
  by_cases hneg : v < 0
  · simp only [hneg, decide_true, ite_true]
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ← vkax_bv64_ofInt_ofNat q,
        vkax_bv64_ofInt_sub, Int.zero_sub]
  · simp only [hneg, decide_false, Bool.false_eq_true, ite_false, vkax_bv64_ofInt_ofNat]

public theorem vkax_bv64_exact_div_iff {a d : Nat} (ha : a < 2 ^ 62) (hd : 0 < d) (hdM : d <
  2 ^ 62) :
    (BitVec.ofNat 64 a / BitVec.ofNat 64 d) * BitVec.ofNat 64 d = BitVec.ofNat 64 a ↔
    (a / d) * d = a := by
  have hq : (BitVec.ofNat 64 a / BitVec.ofNat 64 d).toNat = a / d := by
    rw [BitVec.toNat_udiv, vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega)]
  have hle : (a / d) * d ≤ a := Nat.div_mul_le_self a d
  have hmul : ((BitVec.ofNat 64 a / BitVec.ofNat 64 d) * BitVec.ofNat 64 d).toNat = (a / d) * d :=
    by
    rw [BitVec.toNat_mul, hq, vkax_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rw [hmul, vkax_bv64_ofNat_toNat (by omega)] at this; exact this
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [hmul, vkax_bv64_ofNat_toNat (by omega)]; exact h

public theorem vkax_fail3_iff {P : Prop} (hN : ¬ P) : 3#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem vkax_fail5_iff {P : Prop} (hN : ¬ P) : 5#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem vkax_fail6_iff {P : Prop} (hN : ¬ P) : 6#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem vkax_frame_mat3 {P R : Mem 64 → Prop} {p : BitVec 64} {mat : VkaxMat3Model}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkaxMat3RoAt p mat mR) :
    VkaxMat3RoAt p mat m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12⟩

public theorem vkax_frame_stepVec3 {P R : Mem 64 → Prop} {p : BitVec 64} {v : VkabStepVec3Model}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkaxStepVec3RoAt p v mR) :
    VkaxStepVec3RoAt p v m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨a1, a2, a3, l0, l1, l2⟩
  exact ⟨a1, a2, a3, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2⟩

public theorem vkax_frame_surf {P R : Mem 64 → Prop} {p : BitVec 64} {s : VkabSurfModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkaxSurfRoAt p s mR) :
    VkaxSurfRoAt p s m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨hRng, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15,
    l16⟩
  exact ⟨hRng, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15,
    loadVal_frame hEq l16⟩

public theorem vkax_word64Slots_3_eq (p : BitVec 64) :
    VkaxWord64Slots p 3 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m)) := by
  simp only [VkaxWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkax_sep_weaken_l {P P' Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, P m0 → P' m0) : (P' ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, hw m1 h1, h2⟩

private theorem vkax_sep_weaken_r {P Q Q' : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, Q m0 → Q' m0) : (P ⋆ Q') m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, h1, hw m2 h2⟩

private theorem vkax_w64 {a w : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a w ⋆ P) m) : ((fun mx => ∃ v, cell64 a v mx) ⋆ P) m :=
  vkax_sep_weaken_l h fun _ c => ⟨w, c⟩

private theorem vkax_w32 {a : BitVec 64} {w : BitVec 32} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) a w ⋆ P) m) : ((fun mx => ∃ v, cell (t := i32) a v mx) ⋆ P) m :=
  vkax_sep_weaken_l h fun _ c => ⟨w, c⟩

public theorem vkax_stepVec3At_to_slots {p : BitVec 64} {v : VkabStepVec3Model} {m : Mem 64}
    (h : VkaxStepVec3At p v m) : VkaxWord64Slots p 3 m := by
  rw [vkax_word64Slots_3_eq]
  rcases h with ⟨_, _, _, hC⟩
  have h1 := vkax_w64 (fperm% hC : (cell64 p _ ⋆ _) m)
  have h2 := vkax_w64 (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m)
  have h3 := vkax_w64 (fperm% h2 : (cell64 (p + 16#64) _ ⋆ _) m)
  fperm h3

private theorem vkax_word64Slots_step (p c : BitVec 64) (n : Nat) :
    VkaxWord64Slots (p + c) (n + 1) =
      ((fun m => ∃ w : BitVec 64, cell64 (p + c) w m) ⋆
       VkaxWord64Slots (p + (c + 8#64)) n) := by
  simp only [VkaxWord64Slots, BitVec.add_assoc]

public theorem vkax_surfSlot_eq (p : BitVec 64) :
    VkaxSurfSlot p =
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
  unfold VkaxSurfSlot
  rw [vkax_word64Slots_step p 8#64 14, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  rw [vkax_word64Slots_step p 16#64 13, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
  rw [vkax_word64Slots_step p 24#64 12, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl]
  rw [vkax_word64Slots_step p 32#64 11, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
  rw [vkax_word64Slots_step p 40#64 10, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl]
  rw [vkax_word64Slots_step p 48#64 9, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
  rw [vkax_word64Slots_step p 56#64 8, show (56#64 : BitVec 64) + 8#64 = 64#64 from rfl]
  rw [vkax_word64Slots_step p 64#64 7, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl]
  rw [vkax_word64Slots_step p 72#64 6, show (72#64 : BitVec 64) + 8#64 = 80#64 from rfl]
  rw [vkax_word64Slots_step p 80#64 5, show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl]
  rw [vkax_word64Slots_step p 88#64 4, show (88#64 : BitVec 64) + 8#64 = 96#64 from rfl]
  rw [vkax_word64Slots_step p 96#64 3, show (96#64 : BitVec 64) + 8#64 = 104#64 from rfl]
  rw [vkax_word64Slots_step p 104#64 2, show (104#64 : BitVec 64) + 8#64 = 112#64 from rfl]
  rw [vkax_word64Slots_step p 112#64 1, show (112#64 : BitVec 64) + 8#64 = 120#64 from rfl]
  rw [vkax_word64Slots_step p 120#64 0]; simp only [VkaxWord64Slots]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_surfAt_to_slot {p : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (h : VkaxSurfAt p s m) : VkaxSurfSlot p m := by
  rw [vkax_surfSlot_eq]
  rcases h with ⟨_, hC⟩
  have h := vkax_w32 (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h := vkax_w32 (fperm% h : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 8#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 16#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 24#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 32#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 40#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 48#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 56#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 64#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 72#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 80#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 88#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 96#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 104#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 112#64) _ ⋆ _) m)
  have h := vkax_w64 (fperm% h : (cell64 (p + 120#64) _ ⋆ _) m)
  fperm h

private theorem vkax_sep_ex_l {α : Type} {F : α → Mem 64 → Prop} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : ((fun mx => ∃ a, F a mx) ⋆ Q) m) : ∃ a, (F a ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, ⟨a, h1⟩, h2⟩ := sep_iff.mp h
  exact ⟨a, sep_iff.mpr ⟨m1, m2, u, d, h1, h2⟩⟩

public theorem vkax_surfSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxSurfSlot p ⋆ R) m) :
    ∃ (w0 w1 : BitVec 32)
      (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : BitVec 64),
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell64 (p + 8#64) q0 ⋆ cell64 (p + 16#64) q1 ⋆ cell64 (p + 24#64) q2 ⋆
       cell64 (p + 32#64) q3 ⋆ cell64 (p + 40#64) q4 ⋆ cell64 (p + 48#64) q5 ⋆
       cell64 (p + 56#64) q6 ⋆ cell64 (p + 64#64) q7 ⋆ cell64 (p + 72#64) q8 ⋆
       cell64 (p + 80#64) q9 ⋆ cell64 (p + 88#64) q10 ⋆ cell64 (p + 96#64) q11 ⋆
       cell64 (p + 104#64) q12 ⋆ cell64 (p + 112#64) q13 ⋆ cell64 (p + 120#64) q14 ⋆ R) m := by
  rw [vkax_surfSlot_eq] at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆ _) m)
  obtain ⟨q0, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨q1, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨q2, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨q3, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ _) m)
  obtain ⟨q4, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆ _) m)
  obtain ⟨q5, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 48#64) w mx) ⋆ _) m)
  obtain ⟨q6, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 56#64) w mx) ⋆ _) m)
  obtain ⟨q7, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 64#64) w mx) ⋆ _) m)
  obtain ⟨q8, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 72#64) w mx) ⋆ _) m)
  obtain ⟨q9, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 80#64) w mx) ⋆ _) m)
  obtain ⟨q10, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 88#64) w mx) ⋆ _) m)
  obtain ⟨q11, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 96#64) w mx) ⋆ _) m)
  obtain ⟨q12, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 104#64) w mx) ⋆ _) m)
  obtain ⟨q13, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 112#64) w mx) ⋆ _) m)
  obtain ⟨q14, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 120#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, by fperm h⟩

/-! ## 2. Arithmetic & Validator WP Proofs (`1`–`6`) -/

/-- 1. `brep_vkax_gcd_u64`: exact Euclidean GCD. -/
public theorem vkax_gcd_u64_wp (Γ : Env) :
    ∀ xs m Q X, vkaxGcdU64Spec xs m Q X → Func.wp Γ brep_vkax_gcd_u64.body xs m Q X := by
  dsimp only [brep_vkax_gcd_u64]
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, brep_vkax_gcd_u64_body]
  floop_inv
    (inv := fun (a, b, ()) ml =>
      ml = m ∧ Nat.gcd a.toNat b.toNat = Nat.gcd a0.toNat b0.toNat)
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

/-- 1b. `brep_vkax_gcd_abs`: exact Euclidean GCD of `u64 a` and `|b|`. -/
public theorem vkax_gcd_abs_wp (Γ : Env)
    (hGcd : Γ.Has "brep_vkax_gcd_u64" vkaxGcdU64Spec) :
    ∀ xs m Q X, vkaxGcdAbsSpec xs m Q X → Func.wp Γ brep_vkax_gcd_abs.body xs m Q X := by
  dsimp only [brep_vkax_gcd_abs, vkaxGcdAbsSpec]
  rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨hbLo, hbHi, hQ⟩
  dsimp only at hbLo hbHi hQ
  have hAbs : (if BitVec.slt b 0 then 0 - b else b) = BitVec.ofNat 64 b.toInt.natAbs := by
    simpa [BitVec.ofInt_toInt] using vkax_bv64_abs_eq (v := b.toInt) ⟨hbLo, hbHi⟩
  unfold Func.wp brep_vkax_gcd_abs_body
  apply wp_join_group (ts := [i64])
    (P := fun (ab, ()) ml => ml = m ∧ ab = BitVec.ofNat 64 b.toInt.natAbs)
  · rintro _J ⟨ab, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    apply wp_call_of_spec; apply hGcd
    dsimp only [vals, Arg.val, vkaxGcdU64Spec]
    rw [vkax_bv64_ofNat_toNat (by omega)]; exact hQ
  · intro _J _hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc' : b.slt 0#64 = true := hc
          exact ⟨rfl, by simpa [hc'] using hAbs⟩
      · ftactic =>
          have hc' : b.slt 0#64 = false := hc
          exact ⟨rfl, by simpa [hc'] using hAbs⟩

/-- 2. `brep_vkax_isqrt_u64`: exact integer square root for `n < 2^32`. -/
public theorem vkax_isqrt_u64_wp (Γ : Env) :
    ∀ xs m Q X, vkaxIsqrtU64Spec xs m Q X → Func.wp Γ brep_vkax_isqrt_u64.body xs m Q X := by
  dsimp only [brep_vkax_isqrt_u64]
  rintro ⟨n, ⟨⟩⟩ m Q X ⟨hnLt, hQ⟩
  dsimp only at hnLt hQ
  have hSpec := vkax_isqrt_spec hnLt
  dsimp only [Func.wp, brep_vkax_isqrt_u64_body]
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
        exact ⟨rfl, by decide, by decide, by simp,
          by change n.toNat < 65536 * 65536; omega⟩
      rename_i hIH hLt hHiLe hLoSq hHiSq
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hStep : lo.toNat + 1 < hi.toNat := by
            have h1 : (lo + 1#64).toNat = lo.toNat + 1 := by
              rw [BitVec.toNat_add, vkax_bv64_ofNat_toNat (by decide), Nat.mod_eq_of_lt (by omega)]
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
          have hLoEq : lo.toNat = vkaxIsqrt n.toNat := by
            have h1 : lo.toNat * lo.toNat ≤ n.toNat := hLoSq
            have h2 : n.toNat < (lo.toNat + 1) * (lo.toNat + 1) := hEq1 ▸ hHiSq
            have h3 := hSpec.1; have h4 := hSpec.2
            have hLe : ∀ a b : Nat, a * a < b * b → a < b := fun a b h => by
              apply Classical.byContradiction; intro hge
              have : b ≤ a := by omega
              exact Nat.not_le.mpr h (Nat.mul_le_mul this this)
            have := hLe lo.toNat (vkaxIsqrt n.toNat + 1) (by omega)
            have := hLe (vkaxIsqrt n.toNat) (lo.toNat + 1) (by omega)
            omega
          have hBv : lo = BitVec.ofNat 64 (vkaxIsqrt n.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [hLoEq, vkax_bv64_ofNat_toNat (by omega)]
          rw [hBv]; exact hQ

/-- 6. `brep_vkax_sdiv_pos`: exact signed magnitude division by positive `d`. -/
public theorem vkax_sdiv_pos_wp (Γ : Env) :
    ∀ xs m Q X, vkaxSDivPosSpec xs m Q X → Func.wp Γ brep_vkax_sdiv_pos.body xs m Q X := by
  dsimp only [brep_vkax_sdiv_pos]
  rintro ⟨v, d, ⟨⟩⟩ m Q X ⟨hvLo, hvHi, hdPos, hQ⟩
  dsimp only at hvLo hvHi hdPos hQ
  have hAbs : (if BitVec.slt v 0 then 0 - v else v) = BitVec.ofNat 64 v.toInt.natAbs := by
    have h0 := vkax_bv64_abs_eq (v := v.toInt) ⟨hvLo, hvHi⟩
    simpa [BitVec.ofInt_toInt] using h0
  have hvNat : v.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hQLe : v.toInt.natAbs / d.toNat ≤ 2 ^ 62 :=
    Nat.le_trans (Nat.div_le_self v.toInt.natAbs d.toNat) hvNat
  have hDiv : BitVec.ofNat 64 v.toInt.natAbs / d = BitVec.ofNat 64 (v.toInt.natAbs / d.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega)]
  dsimp only [Func.wp, brep_vkax_sdiv_pos_body]
  apply wp_join_group (ts := [i64]) (P := fun (av, ()) ml =>
    ml = m ∧ av = BitVec.ofNat 64 v.toInt.natAbs)
  · rintro _J ⟨av, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : v.toInt < 0 := by
          have := hc; rw [BitVec.slt_eq_decide] at this; simpa using this
        have hRes : (0 : BitVec 64) - (BitVec.ofNat 64 v.toInt.natAbs / d) =
            BitVec.ofInt 64 (vkaxSDivPos v.toInt d.toNat) := by
          rw [hDiv, show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
              ← vkax_bv64_ofInt_ofNat, vkax_bv64_ofInt_sub, Int.zero_sub]
          simp [vkaxSDivPos, hlt]
        rw [hRes]; exact hQ
    · ftactic =>
        have hge : ¬ v.toInt < 0 := by
          have := hc; rw [BitVec.slt_eq_decide] at this; simpa using this
        have hRes : BitVec.ofNat 64 v.toInt.natAbs / d =
            BitVec.ofInt 64 (vkaxSDivPos v.toInt d.toNat) := by
          rw [hDiv, ← vkax_bv64_ofInt_ofNat]
          simp [vkaxSDivPos, hge]
        rw [hRes]; exact hQ
  · intro _J _hJ
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hc' : v.slt 0#64 = true := hc
        have h1 : (0 : BitVec 64) - v = BitVec.ofNat 64 v.toInt.natAbs := by
          simpa [hc'] using hAbs
        exact ⟨rfl, h1⟩
    · ftactic =>
        have hc' : v.slt 0#64 = false := hc
        have h1 : v = BitVec.ofNat 64 v.toInt.natAbs := by
          simpa [hc'] using hAbs
        exact ⟨rfl, h1⟩

/-- 4. **[EXPORT 1]** `brep_vkax_check_rigid_mat`: total-correctness orthogonal matrix check. -/
public theorem vkax_check_rigid_mat_wp (Γ : Env)
    (hDet : Γ.Has "brep_vkax_mat_det_sign" vkaxMatDetSignSpec) :
    ∀ xs m Q X, vkaxCheckRigidMatSpec xs m Q X →
      Func.wp Γ brep_vkax_check_rigid_mat.body xs m Q X := by
  dsimp only [brep_vkax_check_rigid_mat, vkaxCheckRigidMatSpec]
  rintro ⟨matPtr, outPtr, ⟨⟩⟩ m Q X (⟨hNull, hQ0⟩ | ⟨mat, R, hMNe, hONe, hMem, hR, hQ⟩)
  · dsimp only [Func.wp, brep_vkax_check_rigid_mat_body]
    rcases hNull with rfl | rfl
    · sym => fsteps_nogrp
    · sym => fsteps_nogrp
  · dsimp only at hMNe hONe hMem hR hQ
    have hHold : VkaxHoldPost (∀ rc m',
        (rc = 1#64 ↔ VkaxRigidMatOk mat) →
        (rc = 1#64 → (cell64 outPtr (BitVec.ofInt 64 (vkaxMatDetSign mat)) ⋆ R) m') →
        (rc ≠ 1#64 → ((fun m0 => ∃ w, cell64 outPtr w m0) ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hMatRo : VkaxMat3RoAt matPtr mat m := vkax_frame_mat3 hMem hR
    dsimp only [Func.wp, brep_vkax_check_rigid_mat_body]
    sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hDet
      dsimp only [vals, Arg.val, vkaxMatDetSignSpec]
      right; refine ⟨mat, hMNe, hMatRo, fun ds hOkD hBadD => ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hds0 : ds = 0#64 := hc
            have hNotOk : ¬ VkaxRigidMatOk mat := fun hOk => by
              have h1 := hOkD hOk
              have ⟨hds1, _⟩ := vkax_rigid_mat_det_sign hOk
              rw [hds0] at h1
              rcases hds1 with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
            exact hHold.val 3#64 m (vkax_fail3_iff hNotOk)
              (fun h => absurd h (by decide)) (fun _ => hMem)
        · ftactic =>
            have hdsNe : ds ≠ 0#64 := hc
            have hOk : VkaxRigidMatOk mat := Classical.byContradiction fun hBad =>
              hdsNe (hBadD hBad)
            have hdsEq : ds = BitVec.ofInt 64 (vkaxMatDetSign mat) := hOkD hOk
            subst hdsEq
            obtain ⟨w0, hmC⟩ := vkax_sep_ex_l hMem
            obtain ⟨st, hm'⟩ := store_cell64 (BitVec.ofInt 64 (vkaxMatDetSign mat)) hmC
            apply vkax_wp_store64 st
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hHold.val 1#64 _ (⟨fun _ => hOk, fun _ => rfl⟩)
                  (fun _ => hm') (fun h => absurd rfl h)

/-! ## 3. Matrix & Surface Validators (`3` & `5`) -/

private theorem vkax_in64_of_bound {v B : Int} (h : -B ≤ v ∧ v ≤ B) (hB : B ≤ 2 ^ 62) :
    vkabInI64 v := by unfold vkabInI64; omega

private theorem vkax_in_range_prod {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

private theorem vkax_bv64_dot3_eq_iff {a1 a2 a3 b1 b2 b3 rhs : Int} {A B R : Int}
    (ha1 : -A ≤ a1 ∧ a1 ≤ A) (ha2 : -A ≤ a2 ∧ a2 ≤ A) (ha3 : -A ≤ a3 ∧ a3 ≤ A)
    (hb1 : -B ≤ b1 ∧ b1 ≤ B) (hb2 : -B ≤ b2 ∧ b2 ≤ B) (hb3 : -B ≤ b3 ∧ b3 ≤ B)
    (hr : -R ≤ rhs ∧ rhs ≤ R) (hAB : 3 * (A * B) ≤ 2 ^ 62) (hR : R ≤ 2 ^ 62) :
    BitVec.ofInt 64 a1 * BitVec.ofInt 64 b1 + BitVec.ofInt 64 a2 * BitVec.ofInt 64 b2 +
      BitVec.ofInt 64 a3 * BitVec.ofInt 64 b3 = BitVec.ofInt 64 rhs ↔
    a1 * b1 + a2 * b2 + a3 * b3 = rhs := by
  have p1 := vkax_in_range_prod ha1 hb1
  have p2 := vkax_in_range_prod ha2 hb2
  have p3 := vkax_in_range_prod ha3 hb3
  simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add]
  exact vkax_bv64_ofInt_eq_iff
    (vkax_in64_of_bound (B := 3 * (A * B)) (by omega) hAB)
    (vkax_in64_of_bound hr hR)

private theorem vkax_mat_det_in62 {mat : VkaxMat3Model}
    (h00 : vkaxInMatEntry mat.m00) (h01 : vkaxInMatEntry mat.m01) (h02 : vkaxInMatEntry mat.m02)
    (h10 : vkaxInMatEntry mat.m10) (h11 : vkaxInMatEntry mat.m11) (h12 : vkaxInMatEntry mat.m12)
    (h20 : vkaxInMatEntry mat.m20) (h21 : vkaxInMatEntry mat.m21) (h22 : vkaxInMatEntry mat.m22) :
    vkabInI64 (vkaxMatDet mat) := by
  unfold vkaxInMatEntry vkaxMatEntryBound at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have c0a := vkax_in_range_prod h11 h22; have c0b := vkax_in_range_prod h12 h21
  have c1a := vkax_in_range_prod h10 h22; have c1b := vkax_in_range_prod h12 h20
  have c2a := vkax_in_range_prod h10 h21; have c2b := vkax_in_range_prod h11 h20
  have p0 := vkax_in_range_prod h00 (b := mat.m11 * mat.m22 - mat.m12 * mat.m21)
    (B := 2 * 1048576) (by omega)
  have p1 := vkax_in_range_prod h01 (b := mat.m10 * mat.m22 - mat.m12 * mat.m20)
    (B := 2 * 1048576) (by omega)
  have p2 := vkax_in_range_prod h02 (b := mat.m10 * mat.m21 - mat.m11 * mat.m20)
    (B := 2 * 1048576) (by omega)
  unfold vkaxMatDet vkabInI64; omega

private theorem vkax_s3_in62 {s : Int} (hs : 1 ≤ s ∧ s ≤ 1024) :
    vkabInI64 (s * s * s) ∧ vkabInI64 (-(s * s * s)) := by
  have hsB : -1024 ≤ s ∧ s ≤ 1024 := by omega
  have hs2 := vkax_in_range_prod hsB hsB
  have hs3 := vkax_in_range_prod hs2 hsB
  exact ⟨vkax_in64_of_bound hs3 (by decide), vkax_in64_of_bound (B := 1024 * 1024 * 1024)
    (by omega) (by decide)⟩

/-- 3. `brep_vkax_mat_det_sign`: exact `+1`/`-1`/`0` orthogonal matrix classifier. -/
public theorem vkax_mat_det_sign_wp (Γ : Env) :
    ∀ xs m Q X, vkaxMatDetSignSpec xs m Q X →
      Func.wp Γ brep_vkax_mat_det_sign.body xs m Q X := by
  dsimp only [brep_vkax_mat_det_sign, vkaxMatDetSignSpec]
  rintro ⟨matPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨mat, hNe0, hM, hQ⟩)
  · dsimp only [Func.wp, brep_vkax_mat_det_sign_body]
    sym => fsteps_nogrp
  · dsimp only at hNe0 hM hQ
    have hHold : VkaxHoldPost (∀ res,
        (VkaxRigidMatOk mat → res = BitVec.ofInt 64 (vkaxMatDetSign mat)) →
        (¬ VkaxRigidMatOk mat → res = 0#64) → Q (res, ()) m) := ⟨hQ⟩
    clear hQ
    have hF0 : VkaxHoldPost (¬ VkaxRigidMatOk mat → Q (0#64, ()) m) :=
      ⟨fun hN => hHold.val 0#64 (fun hOk => absurd hOk hN) (fun _ => rfl)⟩
    rcases hM with ⟨h00R, h01R, h02R, h10R, h11R, h12R, h20R, h21R, h22R, hsR, htxR, htyR, htzR,
      l00, l01, l02, l10, l11, l12, l20, l21, l22, ls, ltx, lty, ltz⟩
    have l00' : loadVal m i64 (matPtr + 0#64 * 8) = some (BitVec.ofInt 64 mat.m00) := by
      simpa using l00
    dsimp only [Func.wp, brep_vkax_mat_det_sign_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply vkax_wp_load64 ls
          fsteps_nogrp
          · ftactic =>
              have hlt : mat.s < 1 := by
                have := hc; rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hsR] at this
                simpa using this
              exact hF0.val fun h => by have := h.1; omega
          · ftactic =>
              have hgt : 1024 < mat.s := by
                have := hc; rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hsR] at this
                simpa using this
              exact hF0.val fun h => by have := h.2.1; unfold vkaxMatScaleMax at this; omega
          · ftactic =>
              rename_i _ hs1
              have hsLo : 1 ≤ mat.s := by
                rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hsR] at hs1; simp at hs1; exact hs1
              have hsHi : mat.s ≤ 1024 := by
                rw [BitVec.slt_eq_decide, vkax_bv64_ofInt_toInt hsR] at hc; simp at hc; exact hc
              clear ls hs1 hc
              sym =>
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l00'
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l01
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l02
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l10
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l11
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l12
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l20
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l21
                fsteps_nogrp; ftactic => apply vkax_wp_load64 l22
                fsteps_nogrp; ftactic => apply vkax_wp_load64 ltx
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lty
                fsteps_nogrp; ftactic => apply vkax_wp_load64 ltz
                fsteps_nogrp
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h00R (B := 1024) (by decide) hc h.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h01R (B := 1024) (by decide) hc h.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h02R (B := 1024) (by decide) hc h.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h10R (B := 1024) (by decide) hc h.2.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h11R (B := 1024) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h12R (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h20R (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h21R (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail h22R (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail htxR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF0.val fun h =>
                  vkax_bv64_shift_fail htyR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF0.val fun h =>
                      vkax_bv64_shift_fail htzR (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF0.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF0.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF0.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF0.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF0.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF0.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz
                      hc0 hc1 hc2 hd01 hd02 hd12
                    have h00 := vkax_bv64_shift_ok h00R (B := 1024) (by decide) b00
                    have h01 := vkax_bv64_shift_ok h01R (B := 1024) (by decide) b01
                    have h02 := vkax_bv64_shift_ok h02R (B := 1024) (by decide) b02
                    have h10 := vkax_bv64_shift_ok h10R (B := 1024) (by decide) b10
                    have h11 := vkax_bv64_shift_ok h11R (B := 1024) (by decide) b11
                    have h12 := vkax_bv64_shift_ok h12R (B := 1024) (by decide) b12
                    have h20 := vkax_bv64_shift_ok h20R (B := 1024) (by decide) b20
                    have h21 := vkax_bv64_shift_ok h21R (B := 1024) (by decide) b21
                    have h22 := vkax_bv64_shift_ok h22R (B := 1024) (by decide) b22
                    have htx := vkax_bv64_shift_ok htxR (B := 16384) (by decide) btx
                    have hty := vkax_bv64_shift_ok htyR (B := 16384) (by decide) bty
                    have htz := vkax_bv64_shift_ok htzR (B := 16384) (by decide) btz
                    have hs2B := vkax_in_range_prod (a := mat.s) (b := mat.s)
                      (A := 1024) (B := 1024) (by omega) (by omega)
                    have h0B : -(1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1 := by omega
                    have hEq0 : mat.m00 * mat.m00 + mat.m10 * mat.m10 + mat.m20 * mat.m20 = mat.s *
                      mat.s :=
                      (vkax_bv64_dot3_eq_iff h00 h10 h20 h00 h10 h20 hs2B (by decide)
                        (by decide)).mp
                        (by simpa [vkax_bv64_ofInt_mul] using hc0)
                    have hEq1 : mat.m01 * mat.m01 + mat.m11 * mat.m11 + mat.m21 * mat.m21 = mat.s *
                      mat.s :=
                      (vkax_bv64_dot3_eq_iff h01 h11 h21 h01 h11 h21 hs2B (by decide)
                        (by decide)).mp
                        (by simpa [vkax_bv64_ofInt_mul] using hc1)
                    have hEq2 : mat.m02 * mat.m02 + mat.m12 * mat.m12 + mat.m22 * mat.m22 = mat.s *
                      mat.s :=
                      (vkax_bv64_dot3_eq_iff h02 h12 h22 h02 h12 h22 hs2B (by decide)
                        (by decide)).mp
                        (by simpa [vkax_bv64_ofInt_mul] using hc2)
                    have hD01 : mat.m00 * mat.m01 + mat.m10 * mat.m11 + mat.m20 * mat.m21 = 0 :=
                      (vkax_bv64_dot3_eq_iff h00 h10 h20 h01 h11 h21 h0B (by decide) (by decide)).mp
                        (by simpa using hd01)
                    have hD02 : mat.m00 * mat.m02 + mat.m10 * mat.m12 + mat.m20 * mat.m22 = 0 :=
                      (vkax_bv64_dot3_eq_iff h00 h10 h20 h02 h12 h22 h0B (by decide) (by decide)).mp
                        (by simpa using hd02)
                    have hD12 : mat.m01 * mat.m02 + mat.m11 * mat.m12 + mat.m21 * mat.m22 = 0 :=
                      (vkax_bv64_dot3_eq_iff h01 h11 h21 h02 h12 h22 h0B (by decide) (by decide)).mp
                        (by simpa using hd12)
                    have hDetR := vkax_mat_det_in62 h00 h01 h02 h10 h11 h12 h20 h21 h22
                    have ⟨hs3R, hns3R⟩ := vkax_s3_in62 ⟨hsLo, hsHi⟩
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add, vkax_bv64_ofInt_sub] at hc
                    have hDetEq : vkaxMatDet mat = mat.s * mat.s * mat.s :=
                      (vkax_bv64_ofInt_eq_iff hDetR hs3R).mp hc
                    have hOk : VkaxRigidMatOk mat :=
                      ⟨hsLo, hsHi, h00, h01, h02, h10, h11, h12, h20, h21, h22,
                       htx, hty, htz, hEq0, hEq1, hEq2, hD01, hD02, hD12, Or.inl hDetEq⟩
                    exact hHold.val 1#64 (fun _ => by simp [vkaxMatDetSign, hDetEq])
                      (fun hN => absurd hOk hN)
                · ftactic =>
                    rename_i b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz
                      hc0 hc1 hc2 hd01 hd02 hd12 hNePos
                    have h00 := vkax_bv64_shift_ok h00R (B := 1024) (by decide) b00
                    have h01 := vkax_bv64_shift_ok h01R (B := 1024) (by decide) b01
                    have h02 := vkax_bv64_shift_ok h02R (B := 1024) (by decide) b02
                    have h10 := vkax_bv64_shift_ok h10R (B := 1024) (by decide) b10
                    have h11 := vkax_bv64_shift_ok h11R (B := 1024) (by decide) b11
                    have h12 := vkax_bv64_shift_ok h12R (B := 1024) (by decide) b12
                    have h20 := vkax_bv64_shift_ok h20R (B := 1024) (by decide) b20
                    have h21 := vkax_bv64_shift_ok h21R (B := 1024) (by decide) b21
                    have h22 := vkax_bv64_shift_ok h22R (B := 1024) (by decide) b22
                    have htx := vkax_bv64_shift_ok htxR (B := 16384) (by decide) btx
                    have hty := vkax_bv64_shift_ok htyR (B := 16384) (by decide) bty
                    have htz := vkax_bv64_shift_ok htzR (B := 16384) (by decide) btz
                    have hs2B := vkax_in_range_prod (a := mat.s) (b := mat.s)
                      (A := 1024) (B := 1024) (by omega) (by omega)
                    have h0B : -(1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1 := by omega
                    have hEq0 : mat.m00 * mat.m00 + mat.m10 * mat.m10 + mat.m20 * mat.m20 = mat.s *
                      mat.s :=
                      (vkax_bv64_dot3_eq_iff h00 h10 h20 h00 h10 h20 hs2B (by decide)
                        (by decide)).mp
                        (by simpa [vkax_bv64_ofInt_mul] using hc0)
                    have hEq1 : mat.m01 * mat.m01 + mat.m11 * mat.m11 + mat.m21 * mat.m21 = mat.s *
                      mat.s :=
                      (vkax_bv64_dot3_eq_iff h01 h11 h21 h01 h11 h21 hs2B (by decide)
                        (by decide)).mp
                        (by simpa [vkax_bv64_ofInt_mul] using hc1)
                    have hEq2 : mat.m02 * mat.m02 + mat.m12 * mat.m12 + mat.m22 * mat.m22 = mat.s *
                      mat.s :=
                      (vkax_bv64_dot3_eq_iff h02 h12 h22 h02 h12 h22 hs2B (by decide)
                        (by decide)).mp
                        (by simpa [vkax_bv64_ofInt_mul] using hc2)
                    have hD01 : mat.m00 * mat.m01 + mat.m10 * mat.m11 + mat.m20 * mat.m21 = 0 :=
                      (vkax_bv64_dot3_eq_iff h00 h10 h20 h01 h11 h21 h0B (by decide) (by decide)).mp
                        (by simpa using hd01)
                    have hD02 : mat.m00 * mat.m02 + mat.m10 * mat.m12 + mat.m20 * mat.m22 = 0 :=
                      (vkax_bv64_dot3_eq_iff h00 h10 h20 h02 h12 h22 h0B (by decide) (by decide)).mp
                        (by simpa using hd02)
                    have hD12 : mat.m01 * mat.m02 + mat.m11 * mat.m12 + mat.m21 * mat.m22 = 0 :=
                      (vkax_bv64_dot3_eq_iff h01 h11 h21 h02 h12 h22 h0B (by decide) (by decide)).mp
                        (by simpa using hd12)
                    have hDetR := vkax_mat_det_in62 h00 h01 h02 h10 h11 h12 h20 h21 h22
                    have ⟨hs3R, hns3R⟩ := vkax_s3_in62 ⟨hsLo, hsHi⟩
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add, vkax_bv64_ofInt_sub,
                      Int.zero_sub] at hc hNePos
                    have hDetNeg : vkaxMatDet mat = -(mat.s * mat.s * mat.s) :=
                      (vkax_bv64_ofInt_eq_iff hDetR hns3R).mp hc
                    have hNeP : vkaxMatDet mat ≠ mat.s * mat.s * mat.s := fun heq =>
                      hNePos (congrArg (BitVec.ofInt 64) heq)
                    have hOk : VkaxRigidMatOk mat :=
                      ⟨hsLo, hsHi, h00, h01, h02, h10, h11, h12, h20, h21, h22,
                       htx, hty, htz, hEq0, hEq1, hEq2, hD01, hD02, hD12, Or.inr hDetNeg⟩
                    exact hHold.val ((0 : BitVec 64) - 1#64)
                      (fun _ => by
                        have hNe : -(mat.s * mat.s * mat.s) ≠ mat.s * mat.s * mat.s := by
                          have h1 : 0 < mat.s * mat.s := Int.mul_pos (by omega) (by omega)
                          have h2 : 0 < mat.s * mat.s * mat.s := Int.mul_pos h1 (by omega)
                          omega
                        rw [vkaxMatDetSign, hDetNeg]
                        simp only [hNe, ite_false, ite_true]; rfl)
                      (fun hN => absurd hOk hN)
                · ftactic =>
                    rename_i hNePos
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add, vkax_bv64_ofInt_sub,
                      Int.zero_sub] at hc hNePos
                    exact hF0.val fun h => by
                      rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with hp | hn
                      · exact hNePos (congrArg (BitVec.ofInt 64) hp)
                      · exact hc (congrArg (BitVec.ofInt 64) hn)

/-- 5. `brep_vkax_check_surf`: exact `VkabSurfValid` biconditional validator. -/
public theorem vkax_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, vkaxCheckSurfSpec xs m Q X → Func.wp Γ brep_vkax_check_surf.body xs m Q X := by
  dsimp only [brep_vkax_check_surf, vkaxCheckSurfSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨s, hNe0, hS, hQ⟩)
  · dsimp only [Func.wp, brep_vkax_check_surf_body]
    sym => fsteps_nogrp
  · have hHold : VkaxHoldPost (∀ rc, (rc = 1#64 ↔ VkabSurfValid s) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : VkaxHoldPost (¬ VkabSurfValid s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (vkax_fail3_iff hN)⟩
    rcases hS with ⟨⟨hid32, hk32, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR,
        hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hr1R, hr2R⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkax_bv32_zext64_toNat s.kind hk32
    have hscN := vkax_bv64_ofNat_toNat hsc64
    dsimp only [Func.wp, brep_vkax_check_surf_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply vkax_wp_load32 lk
          fsteps_nogrp; ftactic => apply vkax_wp_load64 lsc
          fsteps_nogrp
          · ftactic => exact hF3.val fun h => by have := h.2.1; unfold vkabSurfTorus at this; omega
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
              have hscHi : s.frameScale ≤ vkabFrameScaleMax := by unfold vkabFrameScaleMax; omega
              clear lk lsc hscN hkOk hscNe0 hc h1024
              sym =>
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lcx
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lcy
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lcz
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkax_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkax_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lr1
                fsteps_nogrp; ftactic => apply vkax_wp_load64 lr2
                fsteps_nogrp
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail huzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail hvxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail hvyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail hvzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                  vkax_bv64_shift_fail hwxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkax_bv64_shift_fail hwyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkax_bv64_shift_fail hwzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkax_bv64_shift_fail hr1R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkax_bv64_shift_fail hr2R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rw [show BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) from rfl] at hc
                    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add, vkax_bv64_ofInt_sub] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i bcx bcy bcz bux buy buz bvx bvy bvz bwx bwy bwz br1 br2
                      huu hvv hww huv hvw hwu
                    have hcx := vkax_bv64_shift_ok hcxR (B := 16384) (by decide) bcx
                    have hcy := vkax_bv64_shift_ok hcyR (B := 16384) (by decide) bcy
                    have hcz := vkax_bv64_shift_ok hczR (B := 16384) (by decide) bcz
                    have hux := vkax_bv64_shift_ok huxR (B := 1024) (by decide) bux
                    have huy := vkax_bv64_shift_ok huyR (B := 1024) (by decide) buy
                    have huz := vkax_bv64_shift_ok huzR (B := 1024) (by decide) buz
                    have hvx := vkax_bv64_shift_ok hvxR (B := 1024) (by decide) bvx
                    have hvy := vkax_bv64_shift_ok hvyR (B := 1024) (by decide) bvy
                    have hvz := vkax_bv64_shift_ok hvzR (B := 1024) (by decide) bvz
                    have hwx := vkax_bv64_shift_ok hwxR (B := 1024) (by decide) bwx
                    have hwy := vkax_bv64_shift_ok hwyR (B := 1024) (by decide) bwy
                    have hwz := vkax_bv64_shift_ok hwzR (B := 1024) (by decide) bwz
                    have hr1 := vkax_bv64_shift_ok hr1R (B := 16384) (by decide) br1
                    have hr2 := vkax_bv64_shift_ok hr2R (B := 16384) (by decide) br2
                    have hscI : -(1024 : Int) ≤ (s.frameScale : Int) ∧
                      (s.frameScale : Int) ≤ 1024 := by omega
                    have hs2B := vkax_in_range_prod hscI hscI
                    have hs3B := vkax_in_range_prod hs2B hscI
                    have h0B : -(1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1 := by omega
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    have hUU := (vkax_bv64_dot3_eq_iff hux huy huz hux huy huz hs2B (by decide)
                      (by decide)).mp
                      (by rw [hscEq] at huu; rw [← vkax_bv64_ofInt_mul]; exact huu)
                    have hVV := (vkax_bv64_dot3_eq_iff hvx hvy hvz hvx hvy hvz hs2B (by decide)
                      (by decide)).mp
                      (by rw [hscEq] at hvv; rw [← vkax_bv64_ofInt_mul]; exact hvv)
                    have hWW := (vkax_bv64_dot3_eq_iff hwx hwy hwz hwx hwy hwz hs2B (by decide)
                      (by decide)).mp
                      (by rw [hscEq] at hww; rw [← vkax_bv64_ofInt_mul]; exact hww)
                    have hUV := (vkax_bv64_dot3_eq_iff hux huy huz hvx hvy hvz h0B (by decide)
                      (by decide)).mp
                      (by simpa using huv)
                    have hVW := (vkax_bv64_dot3_eq_iff hvx hvy hvz hwx hwy hwz h0B (by decide)
                      (by decide)).mp
                      (by simpa using hvw)
                    have hWU := (vkax_bv64_dot3_eq_iff hwx hwy hwz hux huy huz h0B (by decide)
                      (by decide)).mp
                      (by simpa using hwu)
                    have hDetEq : (s.uy * s.vz - s.uz * s.vy) * s.wx +
                        (s.uz * s.vx - s.ux * s.vz) * s.wy + (s.ux * s.vy - s.uy * s.vx) * s.wz =
                        (s.frameScale : Int) * (s.frameScale : Int) * (s.frameScale : Int) := by
                      have h1 := vkax_in_range_prod huy hvz; have h2 := vkax_in_range_prod huz hvy
                      have h3 := vkax_in_range_prod huz hvx; have h4 := vkax_in_range_prod hux hvz
                      have h5 := vkax_in_range_prod hux hvy; have h6 := vkax_in_range_prod huy hvx
                      have ha := vkax_in_range_prod (a := s.uy * s.vz - s.uz * s.vy) (A :=
                        2 * 1048576) (by omega) hwx
                      have hb := vkax_in_range_prod (a := s.uz * s.vx - s.ux * s.vz) (A :=
                        2 * 1048576) (by omega) hwy
                      have hc' := vkax_in_range_prod (a := s.ux * s.vy - s.uy * s.vx) (A :=
                        2 * 1048576) (by omega) hwz
                      have hD := hc
                      rw [hscEq] at hD
                      simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add,
                        vkax_bv64_ofInt_sub] at hD
                      exact (vkax_bv64_ofInt_eq_iff (vkax_in64_of_bound (B :=
                        6 * 1073741824) (by omega) (by decide))
                        (vkax_in64_of_bound hs3B (by decide))).mp hD
                    have hCsOk : VkaxHoldPost
                        (((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
                         (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
                         (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
                         Q (1#64, ()) m) := ⟨fun h1 h2 h3 =>
                      hHold.val 1#64 ⟨fun _ =>
                        ⟨hid32, hkLe, hscLo, hscHi, hcx, hcy, hcz, hux, huy, huz,
                         hvx, hvy, hvz, hwx, hwy, hwz, hr1, hr2,
                         hUU, hVV, hWW, hUV, hVW, hWU, hDetEq, h1, h2, h3⟩,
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
                      rw [BitVec.sle_iff_toInt_le, vkax_bv64_ofInt_toInt hr1R]; rfl
                    have hr2Le : (BitVec.ofInt 64 s.r2).sle (0 : BitVec 64) = true ↔ s.r2 ≤ 0 := by
                      rw [BitVec.sle_iff_toInt_le, vkax_bv64_ofInt_toInt hr2R]; rfl
                    have hr2Ge : (BitVec.ofInt 64 s.r1).sle (BitVec.ofInt 64 s.r2) = true ↔
                        s.r1 ≤ s.r2 := by
                      rw [BitVec.sle_iff_toInt_le, vkax_bv64_ofInt_toInt hr1R,
                        vkax_bv64_ofInt_toInt hr2R]
                    clear lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lr1 lr2
                      bcx bcy bcz bux buy buz bvx bvy bvz bwx bwy bwz br1 br2
                      huu hvv hww huv hvw hwu hc hcxR hcyR hczR huxR huyR huzR
                      hvxR hvyR hvzR hwxR hwyR hwzR hr1R hr2R hcx hcy hcz hux huy huz
                      hvx hvy hvz hwx hwy hwz hr1 hr2 hUU hVV hWW hUV hVW hWU hDetEq
                      hid32 hk32 hsc64 hkLe hscLo hscHi hNe0 _lid hHold hkZ hscI hs2B hs3B h0B hscEq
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

/-! ## 4. Analytic Point, Direction, & Surface Transform WP Proofs (`7`–`9`) -/

public theorem vkax_bv64_abs_true {v : Int} (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62)
    (hc : (BitVec.ofInt 64 v).slt 0 = true) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofNat 64 v.natAbs := by
  have h := vkax_bv64_abs_eq hv
  have hc' : (BitVec.ofInt 64 v).slt 0#64 = true := hc
  simpa [hc'] using h

public theorem vkax_bv64_abs_false {v : Int} (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62)
    (hc : (BitVec.ofInt 64 v).slt 0 = false) :
    BitVec.ofInt 64 v = BitVec.ofNat 64 v.natAbs := by
  have h := vkax_bv64_abs_eq hv
  have hc' : (BitVec.ofInt 64 v).slt 0#64 = false := hc
  simpa [hc'] using h

public theorem vkax_bv64_resign_true {v : Int} {q : Nat}
    (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) (hq : q < 2 ^ 62)
    (hc : (BitVec.ofInt 64 v).slt 0 = true) :
    (0 : BitVec 64) - BitVec.ofNat 64 q =
      BitVec.ofInt 64 (if v < 0 then -(q : Int) else (q : Int)) := by
  have h := vkax_bv64_resign_eq hv hq
  have hc' : (BitVec.ofInt 64 v).slt 0#64 = true := hc
  simpa [hc'] using h

public theorem vkax_bv64_resign_false {v : Int} {q : Nat}
    (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) (hq : q < 2 ^ 62)
    (hc : (BitVec.ofInt 64 v).slt 0 = false) :
    BitVec.ofNat 64 q =
      BitVec.ofInt 64 (if v < 0 then -(q : Int) else (q : Int)) := by
  have h := vkax_bv64_resign_eq hv hq
  have hc' : (BitVec.ofInt 64 v).slt 0#64 = false := hc
  simpa [hc'] using h

public theorem vkax_bv64_udiv_ofNat {a d : Nat} (ha : a < 2 ^ 62) (hd : d < 2 ^ 62) :
    BitVec.ofNat 64 a / BitVec.ofNat 64 d = BitVec.ofNat 64 (a / d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
      vkax_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self a d) (by omega))]

public theorem vkax_mat_mul_vec_bound {mat : VkaxMat3Model} (hM : VkaxRigidMatOk mat)
    {x y z B : Int} (hx : -B ≤ x ∧ x ≤ B) (hy : -B ≤ y ∧ y ≤ B) (hz : -B ≤ z ∧ z ≤ B) :
    let (nx, ny, nz) := vkaxMatMulVec mat x y z;
    -(3 * 1024 * B) ≤ nx ∧ nx ≤ 3 * 1024 * B ∧
    -(3 * 1024 * B) ≤ ny ∧ ny ≤ 3 * 1024 * B ∧
    -(3 * 1024 * B) ≤ nz ∧ nz ≤ 3 * 1024 * B := by
  rcases hM with ⟨_, _, h00, h01, h02, h10, h11, h12, h20, h21, h22, _⟩
  unfold vkaxInMatEntry vkaxMatEntryBound at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have p00 := vkax_in_range_prod h00 hx
  have p01 := vkax_in_range_prod h01 hy
  have p02 := vkax_in_range_prod h02 hz
  have p10 := vkax_in_range_prod h10 hx
  have p11 := vkax_in_range_prod h11 hy
  have p12 := vkax_in_range_prod h12 hz
  have p20 := vkax_in_range_prod h20 hx
  have p21 := vkax_in_range_prod h21 hy
  have p22 := vkax_in_range_prod h22 hz
  dsimp only [vkaxMatMulVec]; omega

public theorem vkax_word64Slots_3_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxWord64Slots p 3 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  rw [vkax_word64Slots_3_eq] at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, by fperm h⟩

public theorem vkax_stepVec3_of_stores {p : BitVec 64} {v : VkabStepVec3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hx : vkabInI64 v.xS) (hy : vkabInI64 v.yS) (hz : vkabInI64 v.zS)
    (h : (cell64 p (BitVec.ofInt 64 v.xS) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.yS) ⋆
          cell64 (p + 16#64) (BitVec.ofInt 64 v.zS) ⋆ R) m) :
    (VkaxStepVec3At p v ⋆ R) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp
    (fperm% h : ((cell64 p (BitVec.ofInt 64 v.xS) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.yS) ⋆
      cell64 (p + 16#64) (BitVec.ofInt 64 v.zS)) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨hx, hy, hz, h1⟩, h2⟩

public theorem vkax_surfAt_of_stores {p : BitVec 64} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hRng : VkaxSurfInRange s)
    (h : (cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
          cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
          cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
          cell64 (p + 16#64) (BitVec.ofInt 64 s.cx) ⋆
          cell64 (p + 24#64) (BitVec.ofInt 64 s.cy) ⋆
          cell64 (p + 32#64) (BitVec.ofInt 64 s.cz) ⋆
          cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
          cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
          cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
          cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
          cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
          cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
          cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
          cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
          cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
          cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
          cell64 (p + 120#64) (BitVec.ofInt 64 s.r2) ⋆ R) m) :
    (VkaxSurfAt p s ⋆ R) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp
    (fperm% h : ((cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
      cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
      cell64 (p + 16#64) (BitVec.ofInt 64 s.cx) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 s.cy) ⋆
      cell64 (p + 32#64) (BitVec.ofInt 64 s.cz) ⋆ cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
      cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆ cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
      cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆ cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
      cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆ cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
      cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆ cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
      cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆ cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) ⋆
        R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨hRng, h1⟩, h2⟩

public theorem vkax_bv64_toNat_add_shift {a b : BitVec 64} {B : Nat} :
    (a.toNat + b.toNat + B) % 2 ^ 64 = ((a + b).toNat + B) % 2 ^ 64 := by
  rw [BitVec.toNat_add]; omega

public theorem vkax_bv64_toNat_add_mul_shift {a b c : BitVec 64} {B : Nat} :
    (a.toNat + b.toNat * c.toNat + B) % 2 ^ 64 = ((a + b * c).toNat + B) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul]
  have h1 : (a.toNat + b.toNat * c.toNat % 2 ^ 64) % 2 ^ 64 =
    (a.toNat + b.toNat * c.toNat) % 2 ^ 64 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
  rw [h1]; omega

public theorem vkax_sdiv_pos_bound {v : Int} {d : Nat} {B : Int}
    (hv : -B ≤ v ∧ v ≤ B) (hB : 0 ≤ B) :
    -B ≤ vkaxSDivPos v d ∧ vkaxSDivPos v d ≤ B := by
  have hdiv : v.natAbs / d ≤ v.natAbs := Nat.div_le_self v.natAbs d
  have hnn : (0 : Int) ≤ ((v.natAbs / d : Nat) : Int) := Int.natCast_nonneg _
  unfold vkaxSDivPos; split <;> omega

public theorem vkax_surf_valid_ranges {s : VkabSurfModel} (h : VkabSurfValid s) :
    VkaxSurfInRange s := by
  dsimp only [VkabSurfValid, vkabInCoord, vkabInFrame, vkabSurfTorus, vkabFrameScaleMax,
    vkabFrameScaleMaxI, vkabCoordBound] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, _⟩
  dsimp only [VkaxSurfInRange, vkabInI64]; omega

public theorem vkax_sdiv_pos_exact_iff {v s : Int}
    (hv : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) (hsLo : 1 ≤ s) (hsHi : s ≤ 2 ^ 20) :
    BitVec.ofInt 64 (vkaxSDivPos v s.natAbs) * BitVec.ofInt 64 s = BitVec.ofInt 64 v ↔
    (v.natAbs / s.natAbs) * s.natAbs = v.natAbs := by
  have hdiv : v.natAbs / s.natAbs ≤ v.natAbs := Nat.div_le_self v.natAbs s.natAbs
  have hle : (v.natAbs / s.natAbs) * s.natAbs ≤ v.natAbs := Nat.div_mul_le_self v.natAbs s.natAbs
  have hsEq : (s.natAbs : Int) = s := Int.natAbs_of_nonneg (by omega)
  have hpm : ((v.natAbs / s.natAbs : Nat) : Int) * s =
      (((v.natAbs / s.natAbs) * s.natAbs : Nat) : Int) := by
    have h1 := Int.natCast_mul (v.natAbs / s.natAbs) s.natAbs
    rw [hsEq] at h1; exact h1.symm
  have hpR : vkabInI64 (vkaxSDivPos v s.natAbs * s) := by
    unfold vkaxSDivPos vkabInI64; split
    · rw [Int.neg_mul, hpm]; omega
    · rw [hpm]; omega
  rw [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_eq_iff hpR (by unfold vkabInI64; omega)]
  unfold vkaxSDivPos; split
  · rw [Int.neg_mul, hpm]; omega
  · rw [hpm]; omega

private theorem vkax_step_pt_out_in64 {mat : VkaxMat3Model} {pt : VkabStepVec3Model} {cs : Int}
    (hMatOk : VkaxRigidMatOk mat) (hcsLo : 1 ≤ cs) (hcsHi : cs ≤ (vkabMaxScaleMul : Int))
    (hpxB : vkaxInStepCoord pt.xS) (hpyB : vkaxInStepCoord pt.yS) (hpzB : vkaxInStepCoord pt.zS) :
    vkabInI64 (vkaxXformStepPt mat pt cs).xS ∧
    vkabInI64 (vkaxXformStepPt mat pt cs).yS ∧
    vkabInI64 (vkaxXformStepPt mat pt cs).zS := by
  have hnB := vkax_mat_mul_vec_bound hMatOk hpxB hpyB hpzB
  dsimp only [vkaxMatMulVec, vkaxStepCoordBound] at hnB
  have hcsB : -1000000 ≤ cs ∧ cs ≤ 1000000 := by
    have hhi : cs ≤ 1000000 := hcsHi; omega
  have htx := vkax_in_range_prod (hMatOk.2.2.2.2.2.2.2.2.2.2.2.1 : -16384 ≤ mat.tx ∧
    mat.tx ≤ 16384) hcsB
  have hty := vkax_in_range_prod (hMatOk.2.2.2.2.2.2.2.2.2.2.2.2.1 : -16384 ≤ mat.ty ∧
    mat.ty ≤ 16384) hcsB
  have htz := vkax_in_range_prod (hMatOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : -16384 ≤ mat.tz ∧
    mat.tz ≤ 16384) hcsB
  have htx' : -(16384 * 1000000 : Int) ≤ mat.tx * cs ∧ mat.tx * cs ≤ 16384 * 1000000 := htx
  have hty' : -(16384 * 1000000 : Int) ≤ mat.ty * cs ∧ mat.ty * cs ≤ 16384 * 1000000 := hty
  have htz' : -(16384 * 1000000 : Int) ≤ mat.tz * cs ∧ mat.tz * cs ≤ 16384 * 1000000 := htz
  have hx := vkax_sdiv_pos_bound (v := mat.m00 * pt.xS + mat.m01 * pt.yS + mat.m02 * pt.zS)
    (d := mat.s.natAbs) (B := 2 ^ 62) (by omega) (by decide)
  have hy := vkax_sdiv_pos_bound (v := mat.m10 * pt.xS + mat.m11 * pt.yS + mat.m12 * pt.zS)
    (d := mat.s.natAbs) (B := 2 ^ 62) (by omega) (by decide)
  have hz := vkax_sdiv_pos_bound (v := mat.m20 * pt.xS + mat.m21 * pt.yS + mat.m22 * pt.zS)
    (d := mat.s.natAbs) (B := 2 ^ 62) (by omega) (by decide)
  dsimp only [vkaxXformStepPt, vkaxMatMulVec, vkabInI64]; omega

/-- 7. `brep_vkax_xform_step_pt`: total-correctness scaled 3D STEP point transform. -/
public theorem vkax_xform_step_pt_wp (Γ : Env)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec) :
    ∀ xs m Q X, vkaxXformStepPtSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_step_pt.body xs m Q X := by
  dsimp only [brep_vkax_xform_step_pt, vkaxXformStepPtSpec]
  rintro ⟨matPtr, inPtr, cs, outPtr, ⟨⟩⟩ m Q X ⟨mat, pt, R, hMatOk, hcsLo, hcsHi, hMem, hR, hQ⟩
  dsimp only at hcsLo hcsHi hMem hR hQ
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ VkaxXformStepPtOk mat pt cs.toInt) →
      (rc = 1#64 → (VkaxStepVec3At outPtr (vkaxXformStepPt mat pt cs.toInt) ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxWord64Slots outPtr 3 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF3 : VkaxHoldPost (¬ VkaxXformStepPtOk mat pt cs.toInt → Q (3#64, ()) m) :=
    ⟨fun hN => hHold.val 3#64 m (vkax_fail3_iff hN) (fun h => absurd h (by decide)) (fun _ => hMem)⟩
  have hMatRo := vkax_frame_mat3 hMem (fun mR hr => (hR mR hr).1)
  have hPtRo := vkax_frame_stepVec3 hMem (fun mR hr => (hR mR hr).2)
  rcases hMatRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    l00, l01, l02, l10, l11, l12, l20, l21, l22, ls, ltx, lty, ltz⟩
  have l00' : loadVal m i64 (matPtr + 0#64 * 8) = some (BitVec.ofInt 64 mat.m00) := by
    simpa using l00
  rcases hPtRo with ⟨hpxR, hpyR, hpzR, lpx, lpy, lpz⟩
  have hsEq : BitVec.ofInt 64 mat.s = BitVec.ofNat 64 mat.s.natAbs := by
    have hsP := hMatOk.1; rw [← vkax_bv64_ofInt_ofNat, Int.natAbs_of_nonneg (by omega)]
  have hsI : (mat.s.natAbs : Int) = mat.s := Int.natAbs_of_nonneg (by have := hMatOk.1; omega)
  have hcsEq : cs = BitVec.ofInt 64 cs.toInt := BitVec.ofInt_toInt.symm
  unfold Func.wp brep_vkax_xform_step_pt_body
  sym =>
    fsteps_nogrp; ftactic => apply vkax_wp_load64 lpx
    fsteps_nogrp; ftactic => apply vkax_wp_load64 lpy
    fsteps_nogrp; ftactic => apply vkax_wp_load64 lpz
    fsteps_nogrp
    · ftactic => exact hF3.val fun h =>
      vkax_bv64_shift_fail hpxR (B := 16384000000) (by decide) hc h.1
    · ftactic => exact hF3.val fun h =>
      vkax_bv64_shift_fail hpyR (B := 16384000000) (by decide) hc h.2.1
    · ftactic => exact hF3.val fun h =>
      vkax_bv64_shift_fail hpzR (B := 16384000000) (by decide) hc h.2.2.1
    · ftactic =>
        rename_i bpx bpy
        have hpxB : vkaxInStepCoord pt.xS :=
          vkax_bv64_shift_ok hpxR (B := 16384000000) (by decide) bpx
        have hpyB : vkaxInStepCoord pt.yS :=
          vkax_bv64_shift_ok hpyR (B := 16384000000) (by decide) bpy
        have hpzB : vkaxInStepCoord pt.zS :=
          vkax_bv64_shift_ok hpzR (B := 16384000000) (by decide) hc
        have hnB := vkax_mat_mul_vec_bound hMatOk hpxB hpyB hpzB
        dsimp only [vkaxMatMulVec] at hnB
        let nx : Int := mat.m00 * pt.xS + mat.m01 * pt.yS + mat.m02 * pt.zS
        let ny : Int := mat.m10 * pt.xS + mat.m11 * pt.yS + mat.m12 * pt.zS
        let nz : Int := mat.m20 * pt.xS + mat.m21 * pt.yS + mat.m22 * pt.zS
        have hnx62 : -(2 ^ 62 : Int) ≤ nx ∧ nx < 2 ^ 62 := by
          unfold vkaxStepCoordBound at hnB; omega
        have hny62 : -(2 ^ 62 : Int) ≤ ny ∧ ny < 2 ^ 62 := by
          unfold vkaxStepCoordBound at hnB; omega
        have hnz62 : -(2 ^ 62 : Int) ≤ nz ∧ nz < 2 ^ 62 := by
          unfold vkaxStepCoordBound at hnB; omega
        have hsPos : 0 < mat.s.natAbs := by have := hMatOk.1; omega
        have hsLo : 1 ≤ mat.s := hMatOk.1
        have hsHi : mat.s ≤ 2 ^ 20 := by have := hMatOk.2.1; unfold vkaxMatScaleMax at this; omega
        have hsToNat : (BitVec.ofInt 64 mat.s).toNat = mat.s.natAbs := by
          rw [hsEq, vkax_bv64_ofNat_toNat (by omega)]
        sym =>
          fsteps_nogrp; ftactic => apply vkax_wp_load64 ls
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l00'
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l01
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l02
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l10
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l11
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l12
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l20
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l21
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l22
          fsteps_nogrp
          ftactic =>
            simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add]
            apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
            rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), hsToNat]
            refine ⟨hnx62.1, hnx62.2, hsPos, ?_⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hF3.val fun h =>
                    hc ((vkax_sdiv_pos_exact_iff hnx62 hsLo hsHi).mpr h.2.2.2.1)
              · ftactic =>
                  have hDx : (nx.natAbs / mat.s.natAbs) * mat.s.natAbs = nx.natAbs :=
                    (vkax_sdiv_pos_exact_iff hnx62 hsLo hsHi).mp hc
                  apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
                  rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), hsToNat]
                  refine ⟨hny62.1, hny62.2, hsPos, ?_⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hF3.val fun h =>
                          hc ((vkax_sdiv_pos_exact_iff hny62 hsLo hsHi).mpr h.2.2.2.2.1)
                    · ftactic =>
                        have hDy : (ny.natAbs / mat.s.natAbs) * mat.s.natAbs = ny.natAbs :=
                          (vkax_sdiv_pos_exact_iff hny62 hsLo hsHi).mp hc
                        apply wp_call_of_spec; apply hSDiv
                        dsimp only [vals, Arg.val, vkaxSDivPosSpec]
                        rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), hsToNat]
                        refine ⟨hnz62.1, hnz62.2, hsPos, ?_⟩
                        apply vkax_wp_mul64; apply vkax_wp_cmp64
                        dsimp only [CmpOp.evalBits, Arg.val]
                        rw [wp_jnz]; refine ⟨fun hNeZ => ?_, fun hEqZ => ?_⟩
                        · dsimp only [Arg.val] at hNeZ
                          exact hF3.val fun h => by
                            have hEq := (vkax_sdiv_pos_exact_iff hnz62 hsLo hsHi).mpr h.2.2.2.2.2.1
                            rw [decide_eq_true_iff] at hNeZ; exact hNeZ hEq
                        · dsimp only [Arg.val] at hEqZ
                          have hEqZ' : BitVec.ofInt 64 (vkaxSDivPos nz mat.s.natAbs) *
                            BitVec.ofInt 64 mat.s =
                              BitVec.ofInt 64 nz := by
                            rw [decide_eq_false_iff_not, Classical.not_not] at hEqZ; exact hEqZ
                          have hDz : (nz.natAbs / mat.s.natAbs) * mat.s.natAbs = nz.natAbs :=
                            (vkax_sdiv_pos_exact_iff hnz62 hsLo hsHi).mp hEqZ'
                          obtain ⟨hoxR, hoyR, hozR⟩ :=
                            vkax_step_pt_out_in64 hMatOk hcsLo hcsHi hpxB hpyB hpzB
                          have hoxV : BitVec.ofInt 64 (vkaxSDivPos nx mat.s.natAbs) +
                            BitVec.ofInt 64 mat.tx * cs =
                              BitVec.ofInt 64 (vkaxXformStepPt mat pt cs.toInt).xS := by
                            dsimp only [vkaxXformStepPt, vkaxMatMulVec]
                            rw [← vkax_bv64_ofInt_add, ← vkax_bv64_ofInt_mul, ← hcsEq]
                          have hoyV : BitVec.ofInt 64 (vkaxSDivPos ny mat.s.natAbs) +
                            BitVec.ofInt 64 mat.ty * cs =
                              BitVec.ofInt 64 (vkaxXformStepPt mat pt cs.toInt).yS := by
                            dsimp only [vkaxXformStepPt, vkaxMatMulVec]
                            rw [← vkax_bv64_ofInt_add, ← vkax_bv64_ofInt_mul, ← hcsEq]
                          have hozV : BitVec.ofInt 64 (vkaxSDivPos nz mat.s.natAbs) +
                            BitVec.ofInt 64 mat.tz * cs =
                              BitVec.ofInt 64 (vkaxXformStepPt mat pt cs.toInt).zS := by
                            dsimp only [vkaxXformStepPt, vkaxMatMulVec]
                            rw [← vkax_bv64_ofInt_add, ← vkax_bv64_ofInt_mul, ← hcsEq]
                          apply vkax_wp_add64; dsimp only [Arg.val]
                          rw [show (matPtr + 80 : BitVec 64) = matPtr + 80#64 from rfl]
                          apply vkax_wp_load64 ltx
                          apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
                          dsimp only [Arg.val]
                          rw [show (matPtr + 88 : BitVec 64) = matPtr + 88#64 from rfl]
                          apply vkax_wp_load64 lty
                          apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64
                          dsimp only [Arg.val]
                          rw [show (matPtr + 96 : BitVec 64) = matPtr + 96#64 from rfl]
                          apply vkax_wp_load64 ltz
                          apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
                          rw [hoxV, hoyV, hozV]
                          apply vkax_wp_add64; apply vkax_wp_cmp64
                          dsimp only [CmpOp.evalBits, Arg.val]
                          rw [wp_jnz]; refine ⟨fun hT => ?_, fun hFx => ?_⟩
                          · dsimp only [Arg.val] at hT
                            exact hF3.val fun h => by
                              have h0 := (vkax_bv64_ugt_shift_iff hoxR (B :=
                                16384000000) (by decide)).mpr h.2.2.2.2.2.2.1
                              change BitVec.ult (BitVec.ofNat 64 (2 * 16384000000))
                                (BitVec.ofInt 64 (vkaxXformStepPt mat pt cs.toInt).xS +
                                  BitVec.ofNat 64 16384000000) = true at hT
                              rw [h0] at hT; exact Bool.false_ne_true hT
                          · dsimp only [Arg.val] at hFx
                            have hoxB : vkaxInStepCoord (vkaxXformStepPt mat pt cs.toInt).xS :=
                              (vkax_bv64_ugt_shift_iff hoxR (B := 16384000000) (by decide)).mp hFx
                            apply vkax_wp_add64; apply vkax_wp_cmp64
                            dsimp only [CmpOp.evalBits, Arg.val]
                            rw [wp_jnz]; refine ⟨fun hT => ?_, fun hFy => ?_⟩
                            · dsimp only [Arg.val] at hT
                              exact hF3.val fun h => by
                                have h0 := (vkax_bv64_ugt_shift_iff hoyR (B :=
                                  16384000000) (by decide)).mpr h.2.2.2.2.2.2.2.1
                                change BitVec.ult (BitVec.ofNat 64 (2 * 16384000000))
                                  (BitVec.ofInt 64 (vkaxXformStepPt mat pt cs.toInt).yS +
                                    BitVec.ofNat 64 16384000000) = true at hT
                                rw [h0] at hT; exact Bool.false_ne_true hT
                            · dsimp only [Arg.val] at hFy
                              have hoyB : vkaxInStepCoord (vkaxXformStepPt mat pt cs.toInt).yS :=
                                (vkax_bv64_ugt_shift_iff hoyR (B := 16384000000) (by decide)).mp hFy
                              apply vkax_wp_add64; apply vkax_wp_cmp64
                              dsimp only [CmpOp.evalBits, Arg.val]
                              rw [wp_jnz]; refine ⟨fun hT => ?_, fun hFz => ?_⟩
                              · dsimp only [Arg.val] at hT
                                exact hF3.val fun h => by
                                  have h0 := (vkax_bv64_ugt_shift_iff hozR (B :=
                                    16384000000) (by decide)).mpr h.2.2.2.2.2.2.2.2
                                  change BitVec.ult (BitVec.ofNat 64 (2 * 16384000000))
                                    (BitVec.ofInt 64 (vkaxXformStepPt mat pt cs.toInt).zS +
                                      BitVec.ofNat 64 16384000000) = true at hT
                                  rw [h0] at hT; exact Bool.false_ne_true hT
                              · dsimp only [Arg.val] at hFz
                                have hozB : vkaxInStepCoord (vkaxXformStepPt mat pt cs.toInt).zS :=
                                  (vkax_bv64_ugt_shift_iff hozR (B :=
                                    16384000000) (by decide)).mp hFz
                                have hOk : VkaxXformStepPtOk mat pt cs.toInt :=
                                  ⟨hpxB, hpyB, hpzB, hDx, hDy, hDz, hoxB, hoyB, hozB⟩
                                obtain ⟨w0, w1, w2, hmC⟩ := vkax_word64Slots_3_unpack hMem
                                refine vkax_wp_store64_cell (fperm% hmC : (cell64 outPtr w0 ⋆
                                  _) m) fun m1 hm1 => ?_
                                apply vkax_wp_add64; dsimp only [Arg.val]
                                rw [show (outPtr + 8 : BitVec 64) = outPtr + 8#64 from rfl]
                                refine vkax_wp_store64_cell (fperm% hm1 : (cell64 (outPtr +
                                  8#64) w1 ⋆ _) m1) fun m2 hm2 => ?_
                                apply vkax_wp_add64; dsimp only [Arg.val]
                                rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
                                refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (outPtr +
                                  16#64) w2 ⋆ _) m2) fun m3 hm3 => ?_
                                exact hHold.val 1#64 m3 ⟨fun _ => hOk, fun _ => rfl⟩
                                  (fun _ => vkax_stepVec3_of_stores hoxR hoyR hozR (by fperm hm3))
                                  (fun h => absurd rfl h)

/-- 8. `brep_vkax_xform_dir3`: total-correctness direction transform with GCD reduction. -/
public theorem vkax_xform_dir3_wp (Γ : Env)
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec) :
    ∀ xs m Q X, vkaxXformDir3Spec xs m Q X →
      Func.wp Γ brep_vkax_xform_dir3.body xs m Q X := by
  dsimp only [brep_vkax_xform_dir3, vkaxXformDir3Spec]
  rintro ⟨matPtr, inPtr, fl, outPtr, ⟨⟩⟩ m Q X ⟨mat, d, R, hMatOk, hfl, hMem, hR, hQ⟩
  dsimp only at hfl hMem hR hQ
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ VkaxXformDir3Ok mat d fl.toInt) →
      (rc = 1#64 → (VkaxStepVec3At outPtr (vkaxXformDir3 mat d fl.toInt) ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxWord64Slots outPtr 3 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF3 : VkaxHoldPost (¬ VkaxXformDir3Ok mat d fl.toInt → Q (3#64, ()) m) :=
    ⟨fun hN => hHold.val 3#64 m (vkax_fail3_iff hN) (fun h => absurd h (by decide)) (fun _ => hMem)⟩
  have hMatRo := vkax_frame_mat3 hMem (fun mR hr => (hR mR hr).1)
  have hDRo := vkax_frame_stepVec3 hMem (fun mR hr => (hR mR hr).2)
  rcases hMatRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    l00, l01, l02, l10, l11, l12, l20, l21, l22, _, _, _, _⟩
  have l00' : loadVal m i64 (matPtr + 0#64 * 8) = some (BitVec.ofInt 64 mat.m00) := by
    simpa using l00
  rcases hDRo with ⟨hdxR, hdyR, hdzR, ldx, ldy, ldz⟩
  unfold Func.wp brep_vkax_xform_dir3_body
  sym =>
    fsteps_nogrp; ftactic => apply vkax_wp_load64 ldx
    fsteps_nogrp; ftactic => apply vkax_wp_load64 ldy
    fsteps_nogrp; ftactic => apply vkax_wp_load64 ldz
    fsteps_nogrp
    · ftactic => exact hF3.val fun h =>
      vkax_bv64_shift_fail hdxR (B := 1073741824) (by decide) hc h.1
    · ftactic => exact hF3.val fun h =>
      vkax_bv64_shift_fail hdyR (B := 1073741824) (by decide) hc h.2.1
    · ftactic => exact hF3.val fun h =>
      vkax_bv64_shift_fail hdzR (B := 1073741824) (by decide) hc h.2.2.1
    · ftactic =>
        rename_i bdx bdy
        have hdxB : vkaxInStepDir d.xS := vkax_bv64_shift_ok hdxR (B := 1073741824) (by decide) bdx
        have hdyB : vkaxInStepDir d.yS := vkax_bv64_shift_ok hdyR (B := 1073741824) (by decide) bdy
        have hdzB : vkaxInStepDir d.zS := vkax_bv64_shift_ok hdzR (B := 1073741824) (by decide) hc
        have hnB := vkax_mat_mul_vec_bound hMatOk hdxB hdyB hdzB
        dsimp only [vkaxMatMulVec] at hnB
        let nx0 : Int := mat.m00 * d.xS + mat.m01 * d.yS + mat.m02 * d.zS
        let ny0 : Int := mat.m10 * d.xS + mat.m11 * d.yS + mat.m12 * d.zS
        let nz0 : Int := mat.m20 * d.xS + mat.m21 * d.yS + mat.m22 * d.zS
        let nx : Int := if fl.toInt < 0 then -nx0 else nx0
        let ny : Int := if fl.toInt < 0 then -ny0 else ny0
        let nz : Int := if fl.toInt < 0 then -nz0 else nz0
        have hnx62 : -(2 ^ 62 : Int) ≤ nx ∧ nx < 2 ^ 62 := by
          unfold vkaxStepDirBound at hnB; dsimp only [nx]; split <;> omega
        have hny62 : -(2 ^ 62 : Int) ≤ ny ∧ ny < 2 ^ 62 := by
          unfold vkaxStepDirBound at hnB; dsimp only [ny]; split <;> omega
        have hnz62 : -(2 ^ 62 : Int) ≤ nz ∧ nz < 2 ^ 62 := by
          unfold vkaxStepDirBound at hnB; dsimp only [nz]; split <;> omega
        sym =>
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l00'
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l01
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l02
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l10
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l11
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l12
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l20
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l21
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l22
          fsteps_nogrp
          ftactic =>
            simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add]
            apply wp_join_group (ts := [i64, i64, i64])
              (P := fun (vx, vy, vz, ()) ml => m = ml ∧
                vx = BitVec.ofInt 64 nx ∧ vy = BitVec.ofInt 64 ny ∧ vz = BitVec.ofInt 64 nz)
            · rintro _J0 ⟨vx, vy, vz, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
              apply wp_call_of_spec; apply hGcdAbs
              dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
              rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega)]
              refine ⟨hnx62.1, hnx62.2, ?_⟩
              rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_left]
              apply wp_call_of_spec; apply hGcdAbs
              dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
              rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega),
                vkax_bv64_ofNat_toNat (by omega)]
              refine ⟨hny62.1, hny62.2, ?_⟩
              have hGxyLt : Nat.gcd nx.natAbs ny.natAbs < 2 ^ 64 := by
                by_cases hx0 : nx.natAbs = 0
                · rw [hx0, Nat.gcd_zero_left]; omega
                · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by omega)
              apply wp_call_of_spec; apply hGcdAbs
              dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
              rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), vkax_bv64_ofNat_toNat hGxyLt]
              refine ⟨hnz62.1, hnz62.2, ?_⟩
              rw [Nat.gcd_assoc]
              let g : Nat := Nat.gcd nx.natAbs (Nat.gcd ny.natAbs nz.natAbs)
              have hgLt : g < 2 ^ 64 := by
                by_cases hx0 : nx.natAbs = 0
                · dsimp only [g]; rw [hx0, Nat.gcd_zero_left]
                  by_cases hy0 : ny.natAbs = 0
                  · rw [hy0, Nat.gcd_zero_left]; omega
                  · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by omega)
                · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by omega)
              let res := vkaxXformDir3 mat d fl.toInt
              have hResEq : res =
                  (if 1 < g then
                    { xS := vkaxSDivPos nx g, yS := vkaxSDivPos ny g, zS := vkaxSDivPos nz g }
                   else { xS := nx, yS := ny, zS := nz }) := by
                dsimp only [res, vkaxXformDir3, vkaxMatMulVec, g, nx, ny, nz, nx0, ny0, nz0]
                by_cases hflN : fl.toInt < 0
                · simp only [hflN, ite_true]
                · simp only [hflN, ite_false]
              have hResR : vkabInI64 res.xS ∧ vkabInI64 res.yS ∧ vkabInI64 res.zS := by
                rw [hResEq]
                by_cases hgt : 1 < g
                · simp only [hgt, ite_true]
                  have h1 := vkax_sdiv_pos_bound (v := nx) (d := g) (B :=
                    2 ^ 62) (by omega) (by decide)
                  have h2 := vkax_sdiv_pos_bound (v := ny) (d := g) (B :=
                    2 ^ 62) (by omega) (by decide)
                  have h3 := vkax_sdiv_pos_bound (v := nz) (d := g) (B :=
                    2 ^ 62) (by omega) (by decide)
                  exact ⟨by unfold vkabInI64; omega, by unfold vkabInI64; omega,
                    by unfold vkabInI64; omega⟩
                · simp only [hgt, ite_false]
                  exact ⟨by unfold vkabInI64; omega, by unfold vkabInI64; omega,
                    by unfold vkabInI64; omega⟩
              apply wp_join_group (ts := [i64, i64, i64])
                (P := fun (rx, ry, rz, ()) ml => m = ml ∧
                  rx = BitVec.ofInt 64 res.xS ∧ ry = BitVec.ofInt 64 res.yS ∧
                  rz = BitVec.ofInt 64 res.zS)
              · rintro _J4 ⟨rx, ry, rz, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hF3.val fun h =>
                    vkax_bv64_shift_fail hResR.1 (B := 1073741824) (by decide) hc h.2.2.2.1
                  · ftactic => exact hF3.val fun h =>
                    vkax_bv64_shift_fail hResR.2.1 (B := 1073741824) (by decide) hc h.2.2.2.2.1
                  · ftactic => exact hF3.val fun h =>
                    vkax_bv64_shift_fail hResR.2.2 (B := 1073741824) (by decide) hc h.2.2.2.2.2
                  · ftactic =>
                      rename_i brx bry
                      have hrxB := vkax_bv64_shift_ok hResR.1 (B := 1073741824) (by decide) brx
                      have hryB := vkax_bv64_shift_ok hResR.2.1 (B := 1073741824) (by decide) bry
                      have hrzB := vkax_bv64_shift_ok hResR.2.2 (B := 1073741824) (by decide) hc
                      have hOk : VkaxXformDir3Ok mat d fl.toInt :=
                        ⟨hdxB, hdyB, hdzB, hrxB, hryB, hrzB⟩
                      obtain ⟨w0, w1, w2, hmC⟩ := vkax_word64Slots_3_unpack hMem
                      clear hR hF3 hMatOk hfl l00 l00' l01 l02 l10 l11 l12 l20 l21 l22 hdxR hdyR
                        hdzR
                        ldx ldy ldz bdx bdy hdxB hdyB hdzB hnB brx bry hc hrxB hryB hrzB
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i hmF
                          exact hHold.val 1#64 _ ⟨fun _ => hOk, fun _ => rfl⟩
                            (fun _ => vkax_stepVec3_of_stores hResR.1 hResR.2.1 hResR.2.2
                              (by fperm hmF))
                            (fun h => absurd rfl h)
              · intro _J4 _hJ4
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hgGt : 1 < g := by
                        have hmod : g % 2 ^ 64 = g := Nat.mod_eq_of_lt hgLt
                        change 1 < g % 2 ^ 64 at hc; omega
                      apply wp_call_of_spec; apply hSDiv
                      dsimp only [vals, Arg.val, vkaxSDivPosSpec]
                      rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega),
                        vkax_bv64_ofNat_toNat hgLt]
                      refine ⟨hnx62.1, hnx62.2, by omega, ?_⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hSDiv
                          dsimp only [vals, Arg.val, vkaxSDivPosSpec]
                          rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega),
                            vkax_bv64_ofNat_toNat hgLt]
                          refine ⟨hny62.1, hny62.2, by omega, ?_⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hSDiv
                              dsimp only [vals, Arg.val, vkaxSDivPosSpec]
                              rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega),
                                vkax_bv64_ofNat_toNat hgLt]
                              refine ⟨hnz62.1, hnz62.2, by omega, ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                                    (rw [hResEq]; simp only [hgGt, ite_true])
                  · ftactic =>
                      have hgLe : ¬ 1 < g := by
                        have hmod : g % 2 ^ 64 = g := Nat.mod_eq_of_lt hgLt
                        change ¬ 1 < g % 2 ^ 64 at hc; omega
                      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                        (rw [hResEq]; simp only [hgLe, ite_false])
            · intro _J0 _hJ0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hlt : fl.toInt < 0 := by
                      have := hc; rw [BitVec.slt_eq_decide] at this; simpa using this
                    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                      (dsimp only [nx, ny, nz]; simp only [hlt, ite_true]
                       rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                           vkax_bv64_ofInt_sub, Int.zero_sub]) <;> rfl
                · ftactic =>
                    have hge : ¬ fl.toInt < 0 := by
                      have := hc; rw [BitVec.slt_eq_decide] at this; simpa using this
                    refine ⟨rfl, ?_, ?_,
                      ?_⟩ <;> (dsimp only [nx, ny, nz]; simp only [hge, ite_false]; rfl)

/-! ## 5. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_load64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_load32
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_store64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_store64_arg
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_store32
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_store32_arg
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_store_cell32
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_store64_cell
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_store32_cell
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_add64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_mul64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_cmp64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv32_zext64_toNat
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ofNat_toNat
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ofInt_toInt
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ofInt_mul
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ofInt_add
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ofInt_sub
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ofInt_eq_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ofInt_ofNat
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_shift_le_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_ugt_shift_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_shift_ok
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_shift_fail
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_abs_eq
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_resign_eq
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_exact_div_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_fail3_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_fail5_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_fail6_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_mat3
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_stepVec3
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_surf
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_3_eq
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepVec3At_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfSlot_eq
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfAt_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfSlot_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_abs_true
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_abs_false
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_resign_true
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_resign_false
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_udiv_ofNat
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_mat_mul_vec_bound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_3_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepVec3_of_stores
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfAt_of_stores
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_toNat_add_shift
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_toNat_add_mul_shift
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_sdiv_pos_bound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surf_valid_ranges
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_sdiv_pos_exact_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_gcd_u64_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_gcd_abs_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_isqrt_u64_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_mat_det_sign_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_check_rigid_mat_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_check_surf_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_sdiv_pos_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_step_pt_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_dir3_wp

end LeanQbe.T.Examples.BRep.Proofs
